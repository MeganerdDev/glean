/-!
# a step, written once

a law of the primitive changes a register by what the register itself does not say, or lets two registers change places. so every
step has a way back, and the way back is the same step read from its end. a step is written forward and no other way. its way back
is made from it (`St.back`), a step that would lose anything is refused (`St.ok`), and one theorem stands for all of them
(`returns`). what the numbers of a run have to be for it (`St.sound`) is printed with the c, and counted where the c runs.

a borrowing that is a braid, a reading and the braid's way back is strung (`St.strung`). what it was lent is nothing again by its form
(`strung_nothing`), so the run is asked only what is left (`St.left`), and that is enough for every way back (`returns_left`).

the theorem does not ask what an expression is worth, only what it reads. so it holds for the machine's own arithmetic, whatever
a division rounds to and wherever a product goes round.
-/

namespace glean

/-! ### registers -/

/-- a register holds the `m` whole numbers from `lo` on and goes round -/
structure Ring where
  lo : Int
  m : Int
deriving DecidableEq, Repr, Inhabited

def Ring.fit (t : Ring) (v : Int) : Int := t.lo + (v - t.lo) % t.m

/-- the changes that have a way back whatever they are changed by -/
inductive Act where
  | add | sub | flip | turn
deriving DecidableEq, Repr, Inhabited

def Act.back : Act → Act | .add => .sub | .sub => .add | .flip => .flip | .turn => .turn
def Act.on (t : Ring) : Act → Int → Int → Int
  | .add, v, e => t.fit (v + e) | .sub, v, e => t.fit (v - e) | .turn, v, _ => t.fit (-v)
  | .flip, v, e => t.lo + ((v - t.lo).toNat ^^^ (e % t.m).toNat : Nat)
def Act.may (t : Ring) : Act → Bool | .flip => t.m == (2 ^ t.m.toNat.log2 : Nat) | _ => decide (0 < t.m)

theorem fit_fit (t : Ring) (v : Int) : t.fit (t.fit v) = t.fit v := by
  have h : t.lo + (v - t.lo) % t.m - t.lo = (v - t.lo) % t.m := by omega
  unfold Ring.fit; rw [h, Int.emod_emod]
theorem fit_in (t : Ring) (v : Int) (a : t.lo ≤ v) (b : v < t.lo + t.m) : t.fit v = v := by
  unfold Ring.fit; rw [Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem act_returns (t : Ring) (o : Act) (v e : Int) (m : o.may t = true) (h : t.fit v = v) : o.back.on t (o.on t v e) e = v := by
  cases o with
  | add =>
      have q : t.lo + (v + e - t.lo) % t.m - e - t.lo = (v + e - t.lo) % t.m - e := by omega
      simp only [Act.back, Act.on]; rw [show t.fit (t.fit (v + e) - e) = t.fit v by unfold Ring.fit; rw [q, Int.emod_sub_emod]; congr 2; omega, h]
  | sub =>
      have q : t.lo + (v - e - t.lo) % t.m + e - t.lo = (v - e - t.lo) % t.m + e := by omega
      simp only [Act.back, Act.on]; rw [show t.fit (t.fit (v - e) + e) = t.fit v by unfold Ring.fit; rw [q, Int.emod_add_emod]; congr 2; omega, h]
  | turn =>
      have q : -(t.lo + (-v - t.lo) % t.m) - t.lo = (-t.lo - t.lo) - (-v - t.lo) % t.m := by omega
      simp only [Act.back, Act.on]; rw [show t.fit (-t.fit (-v)) = t.fit v by unfold Ring.fit; rw [q, Int.sub_emod_emod]; congr 2; omega, h]
  | flip =>
      simp only [Act.may, beq_iff_eq] at m; simp only [Act.back, Act.on]
      generalize t.m.toNat.log2 = k at m
      have p : 0 < t.m := by rw [m]; exact_mod_cast Nat.two_pow_pos k
      have a := Int.emod_nonneg (v - t.lo) (by omega : t.m ≠ 0)
      have b := Int.emod_lt_of_pos (v - t.lo) p
      unfold Ring.fit at h
      have c : (v - t.lo).toNat = (v - t.lo : Int) := by omega
      have d : (t.lo + (((v - t.lo).toNat ^^^ (e % t.m).toNat : Nat) : Int) - t.lo).toNat = (v - t.lo).toNat ^^^ (e % t.m).toNat := by omega
      rw [d, Nat.xor_assoc, Nat.xor_self, Nat.xor_zero, c]; omega
theorem act_fits (t : Ring) (o : Act) (v e : Int) (m : o.may t = true) (h : t.fit v = v) : t.fit (o.on t v e) = o.on t v e := by
  cases o with
  | add | sub | turn => exact fit_fit t _
  | flip =>
      simp only [Act.may, beq_iff_eq] at m; simp only [Act.on]
      generalize t.m.toNat.log2 = k at m
      have p : 0 < t.m := by rw [m]; exact_mod_cast Nat.two_pow_pos k
      have a := Int.emod_nonneg (v - t.lo) (by omega : t.m ≠ 0)
      have b := Int.emod_lt_of_pos (v - t.lo) p
      have a' := Int.emod_nonneg e (by omega : t.m ≠ 0)
      have b' := Int.emod_lt_of_pos e p
      unfold Ring.fit at h
      have q : ((2 ^ k : Nat) : Int) = t.m := m.symm
      have c : (v - t.lo).toNat < 2 ^ k := by omega
      have d : (e % t.m).toNat < 2 ^ k := by omega
      have f := Nat.xor_lt_two_pow c d
      exact fit_in t _ (by omega) (by omega)

/-! ### what may be read -/

/-- a number, a name, a register of the world, or a table: one a look has made, or one that is always there, as `+` is -/
inductive Ex where
  | num (n : Int)
  | var (x : String)
  | at (a : String) (i : List Ex)
  | seen (f : String) (i : List Ex)
deriving Repr, Inhabited, BEq

abbrev World := String → List Int → Int
abbrev Names := String → Int
abbrev Tables := String → List Int → Int

mutual
def Ex.val (r : Names) (t : Tables) (w : World) : Ex → Int
  | .num n => n | .var x => r x | .at a i => w a (vals r t w i) | .seen f i => t f (vals r t w i)
def vals (r : Names) (t : Tables) (w : World) : List Ex → List Int
  | [] => [] | e :: l => e.val r t w :: vals r t w l
end
mutual
def Ex.reads : Ex → List String | .num _ | .var _ => [] | .at a i => a :: readss i | .seen _ i => readss i
def readss : List Ex → List String | [] => [] | e :: l => e.reads ++ readss l
end
mutual
def Ex.names : Ex → List String | .num _ => [] | .var x => [x] | .at _ i | .seen _ i => namess i
def namess : List Ex → List String | [] => [] | e :: l => e.names ++ namess l
end
mutual
def Ex.sees : Ex → List String | .num _ | .var _ => [] | .at _ i => seess i | .seen f i => f :: seess i
def seess : List Ex → List String | [] => [] | e :: l => e.sees ++ seess l
end

mutual
/-- an expression is worth what it reads, and nothing else -/
theorem val_same (r r' : Names) (t t' : Tables) (w w' : World) : (e : Ex) → (∀ a ∈ e.reads, w' a = w a) → (∀ x ∈ e.names, r' x = r x) → (∀ f ∈ e.sees, t' f = t f) →
    e.val r' t' w' = e.val r t w
  | .num _, _, _, _ => rfl
  | .var x, _, n, _ => n x (by simp [Ex.names])
  | .at a i, h, n, s => by simp only [Ex.reads, Ex.names, Ex.sees, List.mem_cons] at h n s; simp only [Ex.val]; rw [vals_same r r' t t' w w' i (fun a m => h a (.inr m)) n s, h a (.inl rfl)]
  | .seen f i, h, n, s => by simp only [Ex.reads, Ex.names, Ex.sees, List.mem_cons] at h n s; simp only [Ex.val]; rw [vals_same r r' t t' w w' i h n (fun a m => s a (.inr m)), s f (.inl rfl)]
theorem vals_same (r r' : Names) (t t' : Tables) (w w' : World) : (l : List Ex) → (∀ a ∈ readss l, w' a = w a) → (∀ x ∈ namess l, r' x = r x) → (∀ f ∈ seess l, t' f = t f) →
    vals r' t' w' l = vals r t w l
  | [], _, _, _ => rfl
  | e :: l, h, n, s => by
      simp only [readss, namess, seess, List.mem_append] at h n s; simp only [vals]
      rw [val_same r r' t t' w w' e (fun a m => h a (.inl m)) (fun a m => n a (.inl m)) (fun a m => s a (.inl m)), vals_same r r' t t' w w' l (fun a m => h a (.inr m)) (fun a m => n a (.inr m)) (fun a m => s a (.inr m))]
end

/-- two places are apart where they give two different numbers in one position -/
def differ : List Ex → List Ex → Bool
  | .num m :: i, .num n :: j => m != n || differ i j | _ :: i, _ :: j => differ i j | _, _ => false
theorem differ_vals (r : Names) (t t' : Tables) (w w' : World) : (i j : List Ex) → differ i j = true → vals r t w i ≠ vals r t' w' j
  | [], _, h | _ :: _, [], h => by simp [differ] at h
  | x :: i, y :: j, h => by
      intro e; simp only [vals, List.cons.injEq] at e
      cases x with
      | num m => cases y with
        | num n => simp only [differ, Bool.or_eq_true, bne_iff_ne, ne_eq] at h; exact h.elim (fun q => q e.1) (fun q => differ_vals r t t' w w' i j q e.2)
        | _ => exact differ_vals r t t' w w' i j h e.2
      | _ => cases y <;> exact differ_vals r t t' w w' i j h e.2
mutual
/-- whether an expression never looks at one place of a register -/
def Ex.clear (a : String) (i : List Ex) : Ex → Bool | .num _ | .var _ => true | .at b j => clears a i j && (b != a || differ i j) | .seen _ j => clears a i j
def clears (a : String) (i : List Ex) : List Ex → Bool | [] => true | e :: l => e.clear a i && clears a i l
end

/-- the world with one place of one register changed -/
def World.put (w : World) (a : String) (i : List Int) (v : Int) : World := fun b => if b = a then fun j => if j = i then v else w a j else w b
theorem put_same (w : World) (a i v) : (w.put a i v) a i = v := by simp [World.put]
theorem put_other (w : World) (a i v b) (h : b ≠ a) : (w.put a i v) b = w b := by simp [World.put, h]
theorem put_near (w : World) (a i v j) (h : j ≠ i) : (w.put a i v) a j = w a j := by simp [World.put, h]
theorem put_put (w : World) (a i u v) : (w.put a i u).put a i v = w.put a i v := by funext b j; simp only [World.put]; grind
theorem put_back (w : World) (a i) : w.put a i (w a i) = w := by
  funext b j; by_cases e : b = a
  · subst e; by_cases d : j = i <;> simp [World.put, d]
  · rw [put_other _ _ _ _ _ e]
theorem put_comm (w : World) (a i u b j v) (h : a ≠ b) : (w.put a i u).put b j v = (w.put b j v).put a i u := by funext c k; simp only [World.put]; grind

mutual
theorem val_clear (r : Names) (t : Tables) (w : World) (a i v) : (e : Ex) → e.clear a i = true → e.val r t (w.put a (vals r t w i) v) = e.val r t w
  | .num _, _ | .var _, _ => rfl
  | .at b j, h => by
      simp only [Ex.clear, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h; simp only [Ex.val]; rw [vals_clear r t w a i v j h.1]
      by_cases e : b = a
      · subst e; exact put_near _ _ _ _ _ (fun q => (differ_vals r t t w w i j (h.2.resolve_left (fun n => n rfl))) q.symm)
      · rw [put_other _ _ _ _ _ e]
  | .seen f j, h => by simp only [Ex.clear] at h; simp only [Ex.val]; rw [vals_clear r t w a i v j h]
theorem vals_clear (r : Names) (t : Tables) (w : World) (a i v) : (l : List Ex) → clears a i l = true → vals r t (w.put a (vals r t w i) v) l = vals r t w l
  | [], _ => rfl
  | e :: l, h => by simp only [clears, Bool.and_eq_true] at h; simp only [vals]; rw [val_clear r t w a i v e h.1, vals_clear r t w a i v l h.2]
end
/-- two that have changed places twice stand where they stood -/
theorem swap_back (w : World) (a p b q) : let v := (w.put a p (w b q)).put b q (w a p); (v.put a p (v b q)).put b q (v a p) = w := by
  intro v; funext c k; by_cases ab : a = b
  · subst ab; by_cases ca : c = a
    · subst ca; by_cases pq : p = q
      · subst pq; by_cases kp : k = p <;> simp [v, World.put, kp]
      · by_cases kq : k = q
        · subst kq; simp [v, World.put, pq]
        · by_cases kp : k = p <;> simp [v, World.put, pq, kq, kp]
    · simp [v, World.put, ca]
  · have ba : ¬ b = a := fun e => ab e.symm
    by_cases ca : c = a
    · subst ca; by_cases kp : k = p <;> simp [v, World.put, ab, kp]
    · by_cases cb : c = b
      · subst cb; by_cases kq : k = q <;> simp [v, World.put, ab, ba, kq]
      · simp [v, World.put, ca, cb]
def Names.put (r : Names) (x : String) (v : Int) : Names := fun y => if y = x then v else r y
def Names.puts (r : Names) : List String → List Int → Names
  | x :: xs, v :: vs => (r.put x v).puts xs vs | x :: xs, [] => (r.put x 0).puts xs [] | [], _ => r

/-! ### the world a law is about -/

/-- a register: its name, the numbers it goes round in, and, where it is a stamp, what it says before it is struck and the clock
that strikes it, with the names of its places -/
structure Reg where
  name : String
  ring : Ring
  index : List String
  clock : Option (Int × Ex)
  type : String
  place : String
deriving Repr, Inhabited
abbrev Decl := List Reg
def Decl.reg (D : Decl) (a : String) : Reg := (D.find? (·.name == a)).getD ⟨a, ⟨0, 1⟩, [], none, "", ""⟩
def Decl.fits (D : Decl) (w : World) : Prop := ∀ a i, (D.reg a).ring.fit (w a i) = w a i
/-- what the clock of a stamp says at one of its places -/
def Decl.now (D : Decl) (r : Names) (t : Tables) (w : World) (a : String) (i : List Int) : Int :=
  match (D.reg a).clock with | some (_, e) => e.val (r.puts (D.reg a).index i) t w | none => 0
def Decl.before (D : Decl) (a : String) : Int := match (D.reg a).clock with | some (z, _) => z | none => 0
def Decl.clocked (D : Decl) (a : String) : Bool := (D.reg a).clock.isSome
def Decl.reads (D : Decl) (a : String) : List String := match (D.reg a).clock with | some (_, e) => e.reads | none => []
def Decl.names (D : Decl) (a : String) : List String := match (D.reg a).clock with | some (_, e) => e.names.filter (!(D.reg a).index.contains ·) | none => []
def Decl.sees (D : Decl) (a : String) : List String := match (D.reg a).clock with | some (_, e) => e.sees | none => []

/-! ### the boundary of a nested world

A cursor has one place for a scalar or two for the children of a split.
Only the cursor passes the boundary. Its size counts the declared registers.
A register written with one address and no extent is of the nest: it has a
place at every address. The cursor reaches it and does not hold it.
The generated C checks the actual layout against the same count.
-/
abbrev Layout := List (Reg × List String)

def Reg.octets (r : Reg) : Nat :=
  match r.type with
  | "int8_t" | "uint8_t" => 1
  | "int16_t" | "uint16_t" => 2
  | "int32_t" | "uint32_t" => 4
  | "int64_t" | "uint64_t" => 8
  | _ => 0

def cursorField (field : Reg × List String) : Bool :=
  field.1.index.length == 1 && field.1.octets != 0 &&
    (field.2 == ["1"] || field.2 == ["2"])

/-- a register of the nest: one address, a machine word, and no extent -/
def nestField (field : Reg × List String) : Bool :=
  field.1.index.length == 1 && field.1.octets != 0 && field.2 == []

def cursorBytes (fields : Layout) : Nat :=
  ((fields.filter cursorField).map fun (r, sizes) => r.octets * (if sizes == ["2"] then 2 else 1)).sum

def cursorFits (fields : Layout) : Bool :=
  fields.any cursorField && fields.all (fun f => cursorField f || nestField f) && decide (cursorBytes fields ≤ 4096)

/-- An accepted cursor fits the boundary. Every register is a scalar, a child pair, or of the nest. -/
theorem cursor_bound (fields : Layout) (ok : cursorFits fields = true) :
    cursorBytes fields ≤ 4096 ∧
    ∀ f ∈ fields, f.1.index.length = 1 ∧ (f.2 = ["1"] ∨ f.2 = ["2"] ∨ f.2 = []) := by
  simp only [cursorFits, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  refine ⟨ok.2, ?_⟩
  intro f mem
  have h := ok.1.2 f mem
  simp only [cursorField, nestField, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq] at h
  rcases h with h | h
  · exact ⟨h.1.1, by rcases h.2 with e | e <;> simp [e]⟩
  · exact ⟨h.1.1, by simp [h.2]⟩

/-! ### what may be done -/

inductive St where
  | skip
  | act (o : Act) (a : String) (i : List Ex) (e : Ex)                              -- a[i] += e, -= e, ^= e, or a[i] = -a[i]
  | swap (a : String) (i : List Ex) (b : String) (j : List Ex)                     -- a[i] and b[j] change places
  | trade (a : String) (i : List Ex) (m : Ex) (b : String) (j : List Ex) (n : Ex)  -- a[i] mod m and b[j] mod n change places
  | seq (s t : St)
  | when (c : Ex) (s : St)
  | let (x : String) (e : Ex) (s : St)
  | each (up : Bool) (x : String) (n : Ex) (s : St)
  | once (out : Bool) (a : String) (i : List Ex) (c : Ex) (s : St)                 -- the first time c holds, the stamp a[i] is struck and s is done
  | given (f : String) (args : List Ex) (reads makes : List String) (s : St)       -- with the tables a look makes of what it is handed
  | lend (a : String) (n : Nat) (s : St)                                           -- n places of a that are nothing before and nothing afterwards
deriving Repr, Inhabited

/-- the same step from its end -/
def St.back : St → St
  | .skip => .skip | .act o a i e => .act o.back a i e | .swap a i b j => .swap a i b j | .trade a i m b j n => .trade a i n b j m
  | .seq s t => .seq t.back s.back | .when c s => .when c s.back | .let x e s => .let x e s.back | .each u x n s => .each (!u) x n s.back
  | .once o a i c s => .once (!o) a i c s.back | .given f l rs ts s => .given f l rs ts s.back | .lend a n s => .lend a n s.back
theorem act_back_back (o : Act) : o.back.back = o := by cases o <;> rfl
/-- and the way back of the way back is the step -/
theorem back_back (s : St) : s.back.back = s := by induction s <;> simp_all [St.back, act_back_back]

def St.writes : St → List String
  | .skip => [] | .act _ a _ _ => [a] | .swap a _ b _ | .trade a _ _ b _ _ => [a, b] | .seq s t => s.writes ++ t.writes
  | .when _ s | .let _ _ s | .each _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.writes | .once _ a _ _ s => a :: s.writes

def apart (l m : List String) : Bool := l.all fun a => !m.contains a
theorem apart_not {l m : List String} (h : apart l m = true) {a} (p : a ∈ m) : a ∉ l := by
  intro q; have := List.all_eq_true.mp h a q; simp_all

/-- whether what a look was handed stands while a step is done: nothing it was handed is changed but a stamp, which reads as unstruck
until its moment is over, and no clock is moved -/
def St.still (D : Decl) (R : List String) : St → Bool
  | .skip => true
  | .act _ a _ _ => !R.contains a && R.all fun b => !(D.reads b).contains a
  | .swap a _ b _ | .trade a _ _ b _ _ => !R.contains a && !R.contains b && R.all fun c => !(D.reads c).contains a && !(D.reads c).contains b
  | .seq s t => s.still D R && t.still D R | .when _ s | .lend _ _ s => s.still D R
  | .let x _ s | .each _ x _ s => s.still D R && R.all fun b => !(D.names b).contains x
  | .once _ a _ _ s => s.still D R && R.all fun b => !(D.reads b).contains a
  | .given _ _ _ ts s => s.still D R && R.all fun b => apart (D.sees b) ts

/-- whether nothing is lost -/
def St.ok (D : Decl) : St → Bool
  | .skip => true
  | .act o a i e => o.may (D.reg a).ring && !(readss i).contains a && e.clear a i
  | .swap a i b j => decide ((D.reg a).ring = (D.reg b).ring) && !(readss i ++ readss j).contains a && !(readss i ++ readss j).contains b
  | .trade a i m b j n => a != b && !(readss i ++ readss j ++ m.reads ++ n.reads).contains a && !(readss i ++ readss j ++ m.reads ++ n.reads).contains b
  | .seq s t => s.ok D && t.ok D | .lend _ _ s => s.ok D
  | .when c s => s.ok D && apart s.writes c.reads
  | .let _ e s => s.ok D && apart s.writes e.reads
  | .each _ _ n s => s.ok D && apart s.writes n.reads
  | .once _ a i _ s => s.ok D && D.clocked a && !s.writes.contains a && !(readss i ++ D.reads a).contains a && apart s.writes (readss i ++ D.reads a)
  | .given _ l R ts s => s.ok D && apart s.writes (readss l) && s.still D R && R.all fun b => apart (D.sees b) ts

/-- `n` rounds from the first, or from the last -/
def rounds (f : Int → World → World) : Bool → Nat → World → World
  | _, 0, w => w
  | true, n + 1, w => f n (rounds f true n w)
  | false, n + 1, w => rounds f false n (f n w)

/-- something that is so of every round, where the rounds before it have left the world -/
def all_rounds (P : Int → World → Prop) (f : Int → World → World) : Bool → Nat → World → Prop
  | _, 0, _ => True
  | true, n + 1, w => all_rounds P f true n w ∧ P n (rounds f true n w)
  | false, n + 1, w => P n w ∧ all_rounds P f false n (f n w)

def rests (x m y n : Int) : Int × Int := (x / m * n + y % n, y / n * m + x % m)
theorem rests_return (x m y n : Int) (hm : 0 < m) (hn : 0 < n) : rests (rests x m y n).1 n (rests x m y n).2 m = (x, y) := by
  have q : ∀ a b k : Int, 0 ≤ b → b < k → (a * k + b) / k = a ∧ (a * k + b) % k = b := by
    intro a b k h g; have z : k ≠ 0 := by omega
    exact ⟨by rw [Int.add_comm, Int.add_mul_ediv_right _ _ z, Int.ediv_eq_zero_of_lt h g]; omega, by rw [Int.add_comm, Int.add_mul_emod_self_right, Int.emod_eq_of_lt h g]⟩
  have a := q (x / m) (y % n) n (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hn)
  have b := q (y / n) (x % m) m (Int.emod_nonneg _ (by omega)) (Int.emod_lt_of_pos _ hm)
  unfold rests; ext
  · simp only [a.1, b.2]; have := Int.mul_ediv_add_emod x m; rw [Int.mul_comm] at this; exact this
  · simp only [b.1, a.2]; have := Int.mul_ediv_add_emod y n; rw [Int.mul_comm] at this; exact this

/-- a look: from its arguments and what it is handed, tables -/
abbrev Looks := String → List Int → World → Tables
/-- what a look is handed: the registers it names and no other. a stamp that its part of the step strikes reads as if this very moment had
not struck it yet -/
def handed (D : Decl) (r : Names) (t : Tables) (w : World) (R S : List String) : World := fun a i =>
  if a ∈ R then if a ∈ S ∧ D.clocked a = true ∧ w a i = D.now r t w a i then D.before a else w a i else 0
def Tables.with (t : Tables) (ts : List String) (u : Tables) : Tables := fun f => if f ∈ ts then u f else t f

def St.run (D : Decl) (L : Looks) (r : Names) (t : Tables) : St → World → World
  | .skip, w => w
  | .act o a i e, w => let p := vals r t w i; w.put a p (o.on (D.reg a).ring (w a p) (e.val r t w))
  | .swap a i b j, w => let p := vals r t w i; let q := vals r t w j; (w.put a p (w b q)).put b q (w a p)
  | .trade a i m b j n, w => let p := vals r t w i; let q := vals r t w j; let z := rests (w a p) (m.val r t w) (w b q) (n.val r t w); (w.put a p z.1).put b q z.2
  | .seq s u, w => u.run D L r t (s.run D L r t w)
  | .when c s, w => if c.val r t w ≠ 0 then s.run D L r t w else w
  | .let x e s, w => s.run D L (r.put x (e.val r t w)) t w
  | .each u x n s, w => rounds (fun k v => s.run D L (r.put x k) t v) u (n.val r t w).toNat w
  | .once true a i c s, w => let p := vals r t w i; if w a p = D.before a ∧ c.val r t w ≠ 0 then s.run D L r t (w.put a p (D.now r t w a p)) else w
  | .once false a i _ s, w => let p := vals r t w i; if w a p = D.now r t w a p then (s.run D L r t w).put a p (D.before a) else w
  | .given f l R ts s, w => s.run D L r (t.with ts (L f (vals r t w l) (handed D r t w R s.writes))) w
  | .lend _ _ s, w => s.run D L r t w

/-- what the numbers of a run have to be: what two registers trade is counted in ones and stays in the numbers they hold, a stamp is struck by a
moment it can say, that is not the one it says, and what was lent is nothing again. a law may also undo another. a strike is undone where there
was a reason for it, and where none is undone there was none -/
def St.sound (D : Decl) (L : Looks) (r : Names) (t : Tables) : St → World → Prop
  | .skip, _ | .act .., _ | .swap .., _ => True
  | .trade a i m b j n, w => let p := vals r t w i; let q := vals r t w j; let z := rests (w a p) (m.val r t w) (w b q) (n.val r t w)
      0 < m.val r t w ∧ 0 < n.val r t w ∧ (D.reg a).ring.fit z.1 = z.1 ∧ (D.reg b).ring.fit z.2 = z.2
  | .seq s u, w => s.sound D L r t w ∧ u.sound D L r t (s.run D L r t w)
  | .when c s, w => c.val r t w ≠ 0 → s.sound D L r t w
  | .let x e s, w => s.sound D L (r.put x (e.val r t w)) t w
  | .each u x n s, w => all_rounds (fun k v => s.sound D L (r.put x k) t v) (fun k v => s.run D L (r.put x k) t v) u (n.val r t w).toNat w
  | .once true a i c s, w => let p := vals r t w i; let now := D.now r t w a p
      now ≠ D.before a ∧ w a p ≠ now ∧ (D.reg a).ring.fit now = now ∧ (w a p = D.before a ∧ c.val r t w ≠ 0 → s.sound D L r t (w.put a p now))
  | .once false a i c s, w => let p := vals r t w i; let now := D.now r t w a p
      now ≠ D.before a ∧ (D.reg a).ring.fit (D.before a) = D.before a ∧ (w a p = now → s.sound D L r t w ∧ c.val r t ((s.run D L r t w).put a p (D.before a)) ≠ 0) ∧ (w a p ≠ now → ¬ (w a p = D.before a ∧ c.val r t w ≠ 0))
  | .given f l R ts s, w => s.sound D L r (t.with ts (L f (vals r t w l) (handed D r t w R s.writes))) w
  | .lend a n s, w => (∀ k : Nat, k < n → w a [(k : Int)] = 0) ∧ s.sound D L r t w ∧ ∀ k : Nat, k < n → s.run D L r t w a [(k : Int)] = 0

/-! ### the way back -/

theorem rounds_keep {P : World → Prop} (f : Int → World → World) (h : ∀ k w, P w → P (f k w)) (u : Bool) (n : Nat) (w : World) (p : P w) : P (rounds f u n w) := by
  induction n generalizing w with
  | zero => cases u <;> exact p
  | succ n ih => cases u
                 · exact ih _ (h _ _ p)
                 · exact h _ _ (ih _ p)

/-- what every round keeps, all of them keep, where the numbers are what they have to be -/
theorem rounds_keep' {P : World → Prop} {Q : Int → World → Prop} (f : Int → World → World) (h : ∀ k w, Q k w → P w → P (f k w)) (u : Bool) (n : Nat) (w : World) (q : all_rounds Q f u n w) (p : P w) : P (rounds f u n w) := by
  induction n generalizing w with
  | zero => cases u <;> exact p
  | succ n ih => cases u
                 · exact ih _ q.2 (h _ _ q.1 p)
                 · exact h _ _ q.2 (ih _ q.1 p)
/-- rounds are undone from the last, or from the first where they were taken from the last -/
theorem rounds_back {P : World → Prop} {Q : Int → World → Prop} (f g : Int → World → World) (keep : ∀ k w, Q k w → P w → P (f k w)) (h : ∀ k w, Q k w → P w → g k (f k w) = w) (u : Bool) (n : Nat) (w : World)
    (q : all_rounds Q f u n w) (p : P w) : rounds g (!u) n (rounds f u n w) = w := by
  induction n generalizing w with
  | zero => cases u <;> rfl
  | succ n ih => cases u
                 · simp only [rounds, Bool.not_false]; have := ih _ q.2 (keep _ _ q.1 p); rw [Bool.not_false] at this; rw [this]; exact h _ _ q.1 p
                 · simp only [rounds, Bool.not_true]; rw [h _ _ q.2 (rounds_keep' f keep true n w q.1 p)]; exact ih _ q.1 p

/-- a step changes what it writes and nothing else -/
theorem run_keeps (D : Decl) (L : Looks) (a : String) (s : St) : a ∉ s.writes → ∀ r t w, s.run D L r t w a = w a := by
  induction s with
  | skip => intros; rfl
  | act o b i e => intro h r t w; simp only [St.writes, List.mem_singleton] at h; exact put_other _ _ _ _ _ h
  | swap b i c j | trade b i m c j n =>
      intro h r t w; simp only [St.writes, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      simp only [St.run]; rw [put_other _ _ _ _ _ h.2, put_other _ _ _ _ _ h.1]
  | seq s u hs hu => intro h r t w; simp only [St.writes, List.mem_append, not_or] at h; simp only [St.run]; rw [hu h.2, hs h.1]
  | when c s hs => intro h r t w; simp only [St.writes] at h; simp only [St.run]; split <;> simp_all
  | «let» x e s hs => intro h r t w; simp only [St.writes] at h; exact hs h _ _ _
  | each u x n s hs =>
      intro h r t w; simp only [St.writes] at h; simp only [St.run]
      exact rounds_keep (P := fun v => v a = w a) _ (fun k v p => by rw [hs h]; exact p) u _ w rfl
  | once o b i c s hs =>
      intro h r t w; simp only [St.writes, List.mem_cons, not_or] at h
      cases o <;> simp only [St.run] <;> split <;> simp_all [put_other]
  | given f l R ts s hs => intro h r t w; simp only [St.writes] at h; exact hs h _ _ _
  | lend b n s hs => intro h r t w; exact hs h _ _ _

/-- what a step does not write is worth afterwards what it was worth before -/
theorem val_run (D : Decl) (L : Looks) (r r' : Names) (t t' : Tables) (s : St) (w : World) (e : Ex) (h : apart s.writes e.reads = true) :
    e.val r t (s.run D L r' t' w) = e.val r t w :=
  val_same r r t t w _ e (fun _ p => run_keeps D L _ s (apart_not h p) r' t' w) (fun _ _ => rfl) (fun _ _ => rfl)
theorem vals_run (D : Decl) (L : Looks) (r r' : Names) (t t' : Tables) (s : St) (w : World) (l : List Ex) (h : apart s.writes (readss l) = true) :
    vals r t (s.run D L r' t' w) l = vals r t w l :=
  vals_same r r t t w _ l (fun _ p => run_keeps D L _ s (apart_not h p) r' t' w) (fun _ _ => rfl) (fun _ _ => rfl)
theorem val_put (r : Names) (t : Tables) (w : World) (a i v) (e : Ex) (h : a ∉ e.reads) : e.val r t (w.put a i v) = e.val r t w :=
  val_same r r t t w _ e (fun _ p => put_other _ _ _ _ _ (fun q => h (q ▸ p))) (fun _ _ => rfl) (fun _ _ => rfl)
theorem vals_put (r : Names) (t : Tables) (w : World) (a i v) (l : List Ex) (h : a ∉ readss l) : vals r t (w.put a i v) l = vals r t w l :=
  vals_same r r t t w _ l (fun _ p => put_other _ _ _ _ _ (fun q => h (q ▸ p))) (fun _ _ => rfl) (fun _ _ => rfl)

theorem puts_same (r r' : Names) (xs : List String) (vs : List Int) (x : String) (h : x ∉ xs → r' x = r x) : r'.puts xs vs x = r.puts xs vs x := by
  induction xs generalizing r r' vs with
  | nil => exact h (by simp)
  | cons y ys ih =>
      have g : ∀ v, x ∉ ys → (r'.put y v) x = (r.put y v) x := by
        intro v q; by_cases e : x = y
        · simp [Names.put, e]
        · simp only [Names.put, ite_eq_right e]; exact h (by simp [e, q])
      cases vs <;> exact ih _ _ _ (g _)
/-- a clock says the same while nothing it reads is changed -/
theorem now_same (D : Decl) (r r' : Names) (t t' : Tables) (w w' : World) (a i) (h : ∀ b ∈ D.reads a, w' b = w b) (n : ∀ x ∈ D.names a, r' x = r x) (s : ∀ f ∈ D.sees a, t' f = t f) :
    D.now r' t' w' a i = D.now r t w a i := by
  unfold Decl.now; unfold Decl.reads at h; unfold Decl.names at n; unfold Decl.sees at s
  cases k : (D.reg a).clock with
  | none => rfl
  | some c => simp only [k] at h n s ⊢; exact val_same _ _ _ _ _ _ _ h (fun x m => puts_same _ _ _ _ _ (fun q => n x (by simp [m, q]))) s

theorem put_fits (D : Decl) (w : World) (a i v) (h : D.fits w) (g : (D.reg a).ring.fit v = v) : D.fits (w.put a i v) := by
  intro b j; by_cases e : b = a
  · subst e; by_cases d : j = i
    · subst d; rw [put_same]; exact g
    · rw [put_near _ _ _ _ _ d]; exact h _ _
  · rw [put_other _ _ _ _ _ e]; exact h _ _

/-- a step leaves every register in its numbers -/
theorem run_fits (D : Decl) (L : Looks) (s : St) : s.ok D = true → ∀ r t w, D.fits w → s.sound D L r t w → D.fits (s.run D L r t w) := by
  induction s with
  | skip => intro _ r t w f _; exact f
  | act o a i e => intro h r t w f _; simp only [St.ok, Bool.and_eq_true] at h; exact put_fits D _ _ _ _ f (act_fits _ _ _ _ h.1.1 (f _ _))
  | swap a i b j =>
      intro h r t w f _; simp only [St.ok, Bool.and_eq_true, decide_eq_true_eq] at h
      exact put_fits D _ _ _ _ (put_fits D _ _ _ _ f (by rw [h.1.1]; exact f _ _)) (by rw [← h.1.1]; exact f _ _)
  | trade a i m b j n => intro h r t w f p; exact put_fits D _ _ _ _ (put_fits D _ _ _ _ f p.2.2.1) p.2.2.2
  | seq s u hs hu => intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h; exact hu h.2 _ _ _ (hs h.1 _ _ _ f p.1) p.2
  | when c s hs => intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h; simp only [St.run]; split
                   · next q => exact hs h.1 _ _ _ f (p q)
                   · exact f
  | «let» x e s hs => intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h; exact hs h.1 _ _ _ f p
  | each u x n s hs =>
      intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h; simp only [St.run]
      exact rounds_keep' (P := D.fits) _ (fun k v q g => hs h.1 _ _ _ g q) u _ w p f
  | once o a i c s hs =>
      intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h; cases o
      · obtain ⟨_, g, p, _⟩ := p; simp only [St.run]; split
        · next q => exact put_fits D _ _ _ _ (hs h.1.1.1.1 _ _ _ f (p q).1) g
        · exact f
      · obtain ⟨_, _, g, p⟩ := p; simp only [St.run]; split
        · next q => exact hs h.1.1.1.1 _ _ _ (put_fits D _ _ _ _ f g) (p q)
        · exact f
  | given f l R ts s hs => intro h r t w g p; simp only [St.ok, Bool.and_eq_true] at h; exact hs h.1.1.1 _ _ _ g p
  | lend a n s hs => intro h r t w f p; exact hs h _ _ _ f p.2.1

theorem writes_back (s : St) (a : String) : a ∈ s.back.writes ↔ a ∈ s.writes := by
  induction s with
  | seq s t hs ht => simp only [St.back, St.writes, List.mem_append, hs, ht]; exact Or.comm
  | when _ _ h | «let» _ _ _ h | each _ _ _ _ h | given _ _ _ _ _ h | lend _ _ _ h => exact h
  | once _ b _ _ _ h => simp only [St.back, St.writes, List.mem_cons, h]
  | _ => exact Iff.rfl

/-- and no clock is moved by it -/
theorem still_reads (D : Decl) (R : List String) (s : St) : s.still D R = true → ∀ a ∈ s.writes, ∀ b ∈ R, a ∉ D.reads b := by
  have list : ∀ {l : List String} {a : String}, (!l.contains a) = true → a ∉ l := by intro l a h; simpa using h
  induction s with
  | skip => intro _ a m; simp [St.writes] at m
  | act o c i e => intro h a m b n; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h; simp only [St.writes, List.mem_singleton] at m; subst m; exact list (h.2 b n)
  | swap c i d j | trade c i m' d j n' =>
      intro h a m b n; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h; simp only [St.writes, List.mem_cons, List.not_mem_nil, or_false] at m
      rcases m with rfl | rfl
      · exact list (h.2 b n).1
      · exact list (h.2 b n).2
  | seq s u hs hu => intro h a m; simp only [St.still, Bool.and_eq_true] at h; simp only [St.writes, List.mem_append] at m; exact m.elim (hs h.1 a) (hu h.2 a)
  | when c s hs | lend b n s hs => intro h; simp only [St.still] at h; exact hs h
  | «let» x e s hs | each u x k s hs | given f l R' ts s hs => intro h; simp only [St.still, Bool.and_eq_true] at h; exact hs h.1
  | once o c i k s hs =>
      intro h a m b n; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h; simp only [St.writes, List.mem_cons] at m
      rcases m with rfl | m
      · exact list (h.2 b n)
      · exact hs h.1 a m b n

/-- what a look was handed stands while its part of the step is done -/
theorem handed_still (D : Decl) (L : Looks) (R S : List String) (s : St) : s.ok D = true → s.still D R = true → (∀ a ∈ s.writes, a ∈ S) → ∀ r r' t t' w, (∀ a ∈ R, ∀ x ∈ D.names a, r' x = r x) → (∀ a ∈ R, ∀ f ∈ D.sees a, t' f = t f) →
    s.sound D L r' t' w → handed D r t (s.run D L r' t' w) R S = handed D r t w R S := by
  have put : ∀ r t (w : World) a i v, a ∉ R → (∀ b ∈ R, a ∉ D.reads b) → handed D r t (w.put a i v) R S = handed D r t w R S := by
    intro r t w a i v h g; funext b j; unfold handed; split
    · next m =>
        have ne : b ≠ a := fun e => h (e ▸ m)
        rw [put_other _ _ _ _ _ ne, now_same D r r t t w (w.put a i v) b j (fun c p => put_other _ _ _ _ _ (fun e => g b m (e ▸ p))) (fun _ _ => rfl) (fun _ _ => rfl)]
    · rfl
  have list : ∀ {l : List String} {a : String}, (!l.contains a) = true → a ∉ l := by intro l a h; simpa using h
  induction s with
  | skip => intros; rfl
  | act o a i e => intro _ h _ r r' t t' w _ _ _; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h; exact put _ _ _ _ _ _ (list h.1) (fun b m => list (h.2 b m))
  | swap a i b j | trade a i m b j n =>
      intro _ h _ r r' t t' w _ _ _; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h; simp only [St.run]
      rw [put _ _ _ _ _ _ (list h.1.2) (fun c m => list (h.2 c m).2), put _ _ _ _ _ _ (list h.1.1) (fun c m => list (h.2 c m).1)]
  | seq s u hs hu => intro o' h g r r' t t' w n f p; simp only [St.still, St.ok, Bool.and_eq_true] at h o'; simp only [St.run]; rw [hu o'.2 h.2 (fun a m => g a (by simp [St.writes, m])) _ _ _ _ _ n f p.2, hs o'.1 h.1 (fun a m => g a (by simp [St.writes, m])) _ _ _ _ _ n f p.1]
  | when c s hs => intro o' h g r r' t t' w n f p; simp only [St.still] at h; simp only [St.ok, Bool.and_eq_true] at o'; simp only [St.run]; split
                   · next q => exact hs o'.1 h g _ _ _ _ _ n f (p q)
                   · rfl
  | «let» x e s hs =>
      intro o' h g r r' t t' w n f p; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h; simp only [St.ok, Bool.and_eq_true] at o'
      exact hs o'.1 h.1 g _ _ _ _ _ (fun a m y q => by rw [Names.put, ite_eq_right (fun e : y = x => list (h.2 a m) (e ▸ q))]; exact n a m y q) f p
  | each u x k s hs =>
      intro o' h g r r' t t' w n f p; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h; simp only [St.ok, Bool.and_eq_true] at o'; simp only [St.run]
      exact rounds_keep' (P := fun v => handed D r t v R S = handed D r t w R S) _ (fun k v q e => by
        rw [hs o'.1 h.1 g _ _ _ _ _ (fun a m y q => by rw [Names.put, ite_eq_right (fun e : y = x => list (h.2 a m) (e ▸ q))]; exact n a m y q) f q]; exact e) u _ w p rfl
  | once o a i c s hs =>
      intro o' h g r r' t t' w n f p; have near := still_reads D R s (by simp only [St.still, Bool.and_eq_true] at h; exact h.1)
      simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h; simp only [St.ok, Bool.and_eq_true] at o'
      -- what a stamp says now, and what it said before, are the same to a look whose part strikes it
      have same : ∀ (v : World), D.now r' t' w a (vals r' t' w i) ≠ D.before a → (∀ b ∈ R, ∀ j, D.now r t v b j = D.now r t w b j) →
          handed D r t (v.put a (vals r' t' w i) (D.now r' t' w a (vals r' t' w i))) R S = handed D r t (v.put a (vals r' t' w i) (D.before a)) R S := by
        intro v nz near; funext b j; unfold handed; split
        · next m =>
            have clk : ∀ z j, D.now r t (v.put a (vals r' t' w i) z) b j = D.now r t v b j := fun z j =>
              now_same D r r t t v _ b j (fun c p => put_other _ _ _ _ _ (fun e => list (h.2 b m) (e ▸ p))) (fun _ _ => rfl) (fun _ _ => rfl)
            rw [clk, clk]
            by_cases e : b = a
            · subst e
              by_cases d : j = vals r' t' w i
              · subst d; have z := now_same D r r' t t' w w b (vals r' t' w i) (fun _ _ => rfl) (n b m) (f b m)
                have c : D.clocked b = true := by
                  cases k : (D.reg b).clock with
                  | none => exact absurd (by simp [Decl.now, Decl.before, k]) nz
                  | some _ => simp [Decl.clocked, k]
                rw [put_same, put_same, near b m, z, ite_eq_left ⟨g b (by simp [St.writes]), c, rfl⟩]; split <;> rfl
              · rw [put_near _ _ _ _ _ d, put_near _ _ _ _ _ d]
            · rw [put_other _ _ _ _ _ e, put_other _ _ _ _ _ e]
        · rfl
      cases o
      · obtain ⟨nz, _, p, _⟩ := p; simp only [St.run]; split
        · next q =>
            have still := hs o'.1.1.1.1 h.1 (fun b m => g b (by simp [St.writes, m])) r r' t t' w n f (p q).1
            rw [← same _ nz (fun b m j => now_same D r r t t w _ b j (fun c k => run_keeps D L c s (fun e => near c e b m k) _ _ _) (fun _ _ => rfl) (fun _ _ => rfl)), ← q,
              ← run_keeps D L a s (list o'.1.1.2) r' t' w, put_back]; exact still
        · rfl
      · obtain ⟨nz, _, _, p⟩ := p; simp only [St.run]; split
        · next q =>
            rw [hs o'.1.1.1.1 h.1 (fun b m => g b (by simp [St.writes, m])) _ _ _ _ _ n f (p q), same w nz (fun _ _ _ => rfl), ← q.1, put_back]
        · rfl
  | given g l S ts s hs =>
      intro o' h g r r' t t' w n f p; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h; simp only [St.ok, Bool.and_eq_true] at o'
      exact hs o'.1.1.1 h.1 g _ _ _ _ _ n (fun a m y q => by
        have z : y ∉ ts := fun z => apart_not (h.2 a m) z q
        simp only [Tables.with, ite_eq_right z]; exact f a m y q) p
  | lend a n s hs => intro o' h g r r' t t' w n f p; exact hs o' h g _ _ _ _ _ n f p.2.1

/-- **the way back is the step from its end.** it stands for every step that is written, and none of them is proved again -/
theorem returns (D : Decl) (L : Looks) (s : St) : s.ok D = true → ∀ r t w, D.fits w → s.sound D L r t w → s.back.run D L r t (s.run D L r t w) = w := by
  have no : ∀ {l : List String} {a : String}, (!l.contains a) = true → a ∉ l := by intro l a h; simpa using h
  induction s with
  | skip => intros; rfl
  | act o a i e =>
      intro h r t w f _; simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.back, St.run]; rw [vals_put _ _ _ _ _ _ i (no h.1.2), val_clear _ _ _ _ _ _ e h.2, put_same, put_put, act_returns _ _ _ _ h.1.1 (f _ _), put_back]
  | swap a i b j =>
      intro h r t w f _; simp only [St.ok, Bool.and_eq_true] at h; have ga := no h.1.2; have gb := no h.2; simp only [List.mem_append, not_or] at ga gb
      simp only [St.back, St.run]
      rw [vals_put _ _ _ _ _ _ i gb.1, vals_put _ _ _ _ _ _ i ga.1, vals_put _ _ _ _ _ _ j gb.2, vals_put _ _ _ _ _ _ j ga.2]
      exact swap_back w a _ b _
  | trade a i m b j n =>
      intro h r t w f p; simp only [St.ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at h; have ab := h.1.1; have ga := no h.1.2; have gb := no h.2; simp only [List.mem_append, not_or] at ga gb
      have ba : ¬ b = a := fun e => ab e.symm
      have q := rests_return (w a (vals r t w i)) (m.val r t w) (w b (vals r t w j)) (n.val r t w) p.1 p.2.1
      simp only [St.back, St.run]
      rw [vals_put _ _ _ _ _ _ i gb.1.1.1, vals_put _ _ _ _ _ _ i ga.1.1.1, vals_put _ _ _ _ _ _ j gb.1.1.2, vals_put _ _ _ _ _ _ j ga.1.1.2, val_put _ _ _ _ _ _ m gb.1.2, val_put _ _ _ _ _ _ m ga.1.2,
        val_put _ _ _ _ _ _ n gb.2, val_put _ _ _ _ _ _ n ga.2, put_same, put_other _ b _ _ a ab, put_same, q]
      dsimp only; rw [put_comm _ b _ _ a _ _ ba, put_put, put_put, put_back, put_back]
  | seq s u hs hu =>
      intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h; simp only [St.back, St.run]
      rw [hu h.2 _ _ _ (run_fits D L s h.1 _ _ _ f p.1) p.2, hs h.1 _ _ _ f p.1]
  | when c s hs =>
      intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h; simp only [St.back, St.run]
      by_cases k : c.val r t w ≠ 0
      · rw [ite_eq_left k, val_run D L r r t t s w c h.2, ite_eq_left k]; exact hs h.1 _ _ _ f (p k)
      · rw [ite_eq_right k, ite_eq_right k]
  | «let» x e s hs => intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h; simp only [St.back, St.run]; rw [val_run D L r _ t t s w e h.2]; exact hs h.1 _ _ _ f p
  | each u x n s hs =>
      intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h
      have same : n.val r t (rounds (fun k v => s.run D L (r.put x k) t v) u (n.val r t w).toNat w) = n.val r t w :=
        rounds_keep (P := fun z => n.val r t z = n.val r t w) _ (fun k z q => by rw [val_run D L r _ t t s z n h.2]; exact q) u _ w rfl
      simp only [St.back, St.run, same]
      exact rounds_back (P := D.fits) (Q := fun k v => s.sound D L (r.put x k) t v) (fun k v => s.run D L (r.put x k) t v) (fun k v => s.back.run D L (r.put x k) t v)
        (fun k v q g => run_fits D L s h.1 _ _ _ g q) (fun k v q g => hs h.1 _ _ _ g q) u _ w p f
  | once o a i c s hs =>
      intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h
      obtain ⟨⟨⟨⟨so, _⟩, aw⟩, ai⟩, wi⟩ := h; have aw := no aw; have ai := no ai; simp only [List.mem_append, not_or] at ai
      have wi' : apart s.writes (readss i) = true := by simp only [apart, List.all_eq_true] at wi ⊢; intro x m; have := no (wi x m); simp_all
      have wn : ∀ b ∈ D.reads a, b ∉ s.writes := fun b m => apart_not wi (List.mem_append.mpr (.inr m))
      -- the moment is found again, whatever the stamp says and whatever its part of the step has done
      have moment : ∀ v v', (∀ b, b ∉ s.writes → b ≠ a → v' b = v b) → D.now r t v' a (vals r t w i) = D.now r t v a (vals r t w i) := fun v v' k =>
        now_same D r r t t v v' a _ (fun b m => k b (wn b m) (fun e => ai.2 (e ▸ m))) (fun _ _ => rfl) (fun _ _ => rfl)
      cases o
      · obtain ⟨_, _, p, miss⟩ := p; simp only [St.back, St.run, Bool.not_false]
        by_cases k : w a (vals r t w i) = D.now r t w a (vals r t w i)
        · have z := moment w ((s.run D L r t w).put a (vals r t w i) (D.before a)) (fun b m e => by rw [put_other _ _ _ _ _ e, run_keeps D L b s m])
          rw [ite_eq_left k, vals_put _ _ _ _ _ _ i ai.1, vals_run D L r r t t s _ i wi', put_same, z, ite_eq_left ⟨rfl, (p k).2⟩, put_put, ← k, ← run_keeps D L a s aw r t w, put_back]
          exact hs so _ _ _ f (p k).1
        · rw [ite_eq_right k, ite_eq_right (miss k)]
      · obtain ⟨_, fresh, g, p⟩ := p; simp only [St.back, St.run, Bool.not_true]
        by_cases k : w a (vals r t w i) = D.before a ∧ c.val r t w ≠ 0
        · have z := moment w (s.run D L r t (w.put a (vals r t w i) (D.now r t w a (vals r t w i)))) (fun b m e => by rw [run_keeps D L b s m, put_other _ _ _ _ _ e])
          rw [ite_eq_left k, vals_run D L r r t t s _ i wi', vals_put _ _ _ _ _ _ i ai.1, run_keeps D L a s aw, put_same, z, ite_eq_left rfl]
          rw [hs so _ _ _ (put_fits D w a _ _ f g) (p k), put_put, ← k.1, put_back]
        · rw [ite_eq_right k, ite_eq_right fresh]
  | given g l R ts s hs =>
      intro h r t w f p; simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.back, St.run]
      have same : ∀ w, handed D r t w R s.back.writes = handed D r t w R s.writes := by intro w; funext b j; simp only [handed, writes_back]
      have a := handed_still D L R s.writes s h.1.1.1 h.1.2 (fun _ m => m) r r t (t.with ts (L g (vals r t w l) (handed D r t w R s.writes))) w (fun _ _ _ _ => rfl) (fun b m y q => by
        have z : y ∉ ts := fun z => apart_not (List.all_eq_true.mp h.2 b m) z q
        rw [Tables.with, ite_eq_right z]) p
      rw [vals_run D L r _ t _ s w l h.1.1.2, same, a]; exact hs h.1.1.1 _ _ _ f p
  | lend a n s hs => intro h r t w f p; exact hs h _ _ _ f p.2.1

/-! ### a law said of other registers -/

/-- builtin operators and exact words that `St.named` must never rename -/
def builtinOps : List String :=
  ["*", "/", "%", "+", "-", "<<", ">>", "<", "<=", ">", ">=", "==", "!=", "&", "^", "|", "&&", "||", "!", "~", "?",
   "mulq", "divq", "sqrtq", "log2q", "hypq", "rootq",
   "addf", "subf", "mulf", "divf", "remf", "cmpf", "fmaf", "addd", "subd", "muld", "divd", "remd", "cmpd", "fmad",
   "sqrtd", "ftod", "dtof", "itof", "ltof", "itod", "ltod", "ftoi", "ftol", "dtoi", "dtol",
   "addl", "subl", "mull", "shll", "shrl", "mulhi64", "mod_add", "mod_sub",
   "rotl32", "rotr32", "rotl64", "rotr64", "clz32", "clz64", "ctz32", "ctz64", "popc32", "popc64"]

def isBuiltinOp (f : String) : Bool := builtinOps.contains f

mutual
/-- rename registers, user tables, and free variables while preserving builtin ops and shadowed bound variables -/
def Ex.namedB (bound : List String) (g : String → String) : Ex → Ex
  | .num n => .num n
  | .var x => .var (if bound.contains x then x else g x)
  | .at a i => .at (g a) (namedsB bound g i)
  | .seen f i => .seen (if isBuiltinOp f then f else g f) (namedsB bound g i)
def namedsB (bound : List String) (g : String → String) : List Ex → List Ex
  | [] => [] | e :: l => e.namedB bound g :: namedsB bound g l
end
def Ex.named (g : String → String) (e : Ex) : Ex := e.namedB [] g
def nameds (g : String → String) (l : List Ex) : List Ex := namedsB [] g l

/-- the same step with other names for its registers, tables, looks, and free variables.
    builtin operators are never renamed, and `let`/`each` bound variables shadow `g` so renaming never captures binders -/
def St.namedB (bound : List String) (g : String → String) : St → St
  | .skip => .skip
  | .act o a i e => .act o (g a) (namedsB bound g i) (e.namedB bound g)
  | .swap a i b j => .swap (g a) (namedsB bound g i) (g b) (namedsB bound g j)
  | .trade a i m b j n => .trade (g a) (namedsB bound g i) (m.namedB bound g) (g b) (namedsB bound g j) (n.namedB bound g)
  | .seq s t => .seq (s.namedB bound g) (t.namedB bound g)
  | .when c s => .when (c.namedB bound g) (s.namedB bound g)
  | .let x e s => .let x (e.namedB bound g) (s.namedB (x :: bound) g)
  | .each u x n s => .each u x (n.namedB bound g) (s.namedB (x :: bound) g)
  | .once o a i c s => .once o (g a) (namedsB bound g i) (c.namedB bound g) (s.namedB bound g)
  | .given f l R ts s => .given (g f) (namedsB bound g l) (R.map g) (ts.map g) (s.namedB bound g)
  | .lend a n s => .lend (g a) n (s.namedB bound g)

def St.named (g : String → String) (s : St) : St := s.namedB [] g

theorem namedB_back (bound : List String) (g : String → String) (s : St) :
    (s.namedB bound g).back = s.back.namedB bound g := by
  induction s generalizing bound <;> simp_all [St.namedB, St.back]

theorem named_back (g : String → String) (s : St) : (s.named g).back = s.back.named g :=
  namedB_back [] g s

mutual
theorem namedB_reads (bound : List String) (g : String → String) : (e : Ex) → (e.namedB bound g).reads = e.reads.map g
  | .num _ | .var _ => rfl
  | .at a i => by simp only [Ex.namedB, Ex.reads, List.map_cons, namedsB_reads bound g i]
  | .seen f i => by simp only [Ex.namedB, Ex.reads, namedsB_reads bound g i]
theorem namedsB_reads (bound : List String) (g : String → String) : (l : List Ex) → readss (namedsB bound g l) = (readss l).map g
  | [] => rfl
  | e :: l => by simp only [namedsB, readss, List.map_append, namedB_reads bound g e, namedsB_reads bound g l]
end

theorem namedB_writes (bound : List String) (g : String → String) (s : St) :
    (s.namedB bound g).writes = s.writes.map g := by
  induction s generalizing bound with
  | skip => rfl
  | act _ _ _ _ => rfl
  | swap _ _ _ _ | trade _ _ _ _ _ _ => rfl
  | seq s t hs ht => simp only [St.namedB, St.writes, List.map_append, hs, ht]
  | when _ s hs | «let» _ _ s hs | each _ _ _ s hs | given _ _ _ _ s hs | lend _ _ s hs => exact hs _
  | once _ _ _ _ s hs => simp only [St.namedB, St.writes, List.map_cons, hs]

theorem namedB_differ (bound : List String) (g : String → String) :
    (i j : List Ex) → differ i j = true → differ (namedsB bound g i) (namedsB bound g j) = true
  | [], _, h | _ :: _, [], h => by simp [differ] at h
  | x :: i, y :: j, h => by
      cases x with
      | num m => cases y with
        | num n =>
            simp only [differ, Bool.or_eq_true] at h
            simp only [namedsB, Ex.namedB, differ, Bool.or_eq_true]
            exact h.elim Or.inl (fun q => Or.inr (namedB_differ bound g i j q))
        | _ => exact namedB_differ bound g i j h
      | _ => cases y <;> exact namedB_differ bound g i j h

theorem contains_map_inj {g : String → String} (hinj : ∀ x y, g x = g y → x = y) (l : List String) (a : String) :
    (l.map g).contains (g a) = l.contains a := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [List.map_cons, List.contains_cons, ih]
      by_cases h : x = a
      · subst h; simp
      · have hne : g x ≠ g a := fun e => h (hinj x a e)
        have hb1 : (g a == g x) = false := beq_false_of_ne (Ne.symm hne)
        have hb2 : (a == x) = false := beq_false_of_ne (Ne.symm h)
        simp [hb1, hb2]

theorem apart_map_inj {g : String → String} (hinj : ∀ x y, g x = g y → x = y) (l m : List String) :
    apart (l.map g) (m.map g) = apart l m := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
      simp only [apart, List.map_cons, List.all_cons, contains_map_inj hinj]
      simpa [apart] using congrArg ((!(m.contains x)) && ·) ih

mutual
theorem namedB_clear (bound : List String) (g : String → String) (hinj : ∀ x y, g x = g y → x = y) (a : String) (i : List Ex) :
    (e : Ex) → e.clear a i = true → (e.namedB bound g).clear (g a) (namedsB bound g i) = true
  | .num _, _ | .var _, _ => rfl
  | .at b j, h => by
      simp only [Ex.clear, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq] at h
      simp only [Ex.namedB, Ex.clear, Bool.and_eq_true, Bool.or_eq_true, bne_iff_ne, ne_eq]
      refine ⟨namedsB_clear bound g hinj a i j h.1, h.2.elim (fun hne => Or.inl fun e => hne (hinj b a e)) (fun hd => Or.inr (namedB_differ bound g i j hd))⟩
  | .seen _ j, h => by
      simp only [Ex.clear] at h
      simp only [Ex.namedB, Ex.clear]
      exact namedsB_clear bound g hinj a i j h
theorem namedsB_clear (bound : List String) (g : String → String) (hinj : ∀ x y, g x = g y → x = y) (a : String) (i : List Ex) :
    (l : List Ex) → clears a i l = true → clears (g a) (namedsB bound g i) (namedsB bound g l) = true
  | [], _ => rfl
  | e :: l, h => by
      simp only [clears, Bool.and_eq_true] at h
      simp only [namedsB, clears, Bool.and_eq_true]
      exact ⟨namedB_clear bound g hinj a i e h.1, namedsB_clear bound g hinj a i l h.2⟩
end

theorem namedB_still (D D' : Decl) (g : String → String) (hinj : ∀ x y, g x = g y → x = y)
    (hreads : ∀ a, D'.reads (g a) = (D.reads a).map g)
    (hnames : ∀ a, D'.names (g a) = D.names a)
    (hsees : ∀ a, D'.sees (g a) = (D.sees a).map g)
    (bound : List String) (R : List String) (s : St) :
    s.still D R = true → (s.namedB bound g).still D' (R.map g) = true := by
  induction s generalizing bound with
  | skip => intro _; rfl
  | act _ a _ _ =>
      intro h; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h
      simp only [St.namedB, St.still, Bool.and_eq_true, List.all_eq_true, List.mem_map, contains_map_inj hinj]
      refine ⟨h.1, ?_⟩
      rintro _ ⟨b, mb, rfl⟩
      rw [hreads b, contains_map_inj hinj]
      exact h.2 b mb
  | swap a _ b _ | trade a _ _ b _ _ =>
      intro h; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h
      simp only [St.namedB, St.still, Bool.and_eq_true, List.all_eq_true, List.mem_map, contains_map_inj hinj]
      refine ⟨⟨h.1.1, h.1.2⟩, ?_⟩
      rintro _ ⟨c, mc, rfl⟩
      rw [hreads c, contains_map_inj hinj, contains_map_inj hinj]
      exact h.2 c mc
  | seq s t hs ht =>
      intro h; simp only [St.still, Bool.and_eq_true] at h
      simp only [St.namedB, St.still, Bool.and_eq_true]
      exact ⟨hs bound h.1, ht bound h.2⟩
  | when _ s hs | lend _ _ s hs => intro h; exact hs bound h
  | «let» x _ s hs | each _ x _ s hs =>
      intro h; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h
      simp only [St.namedB, St.still, Bool.and_eq_true, List.all_eq_true, List.mem_map]
      refine ⟨hs (x :: bound) h.1, ?_⟩
      rintro _ ⟨b, mb, rfl⟩
      rw [hnames b]
      exact h.2 b mb
  | once _ a _ _ s hs =>
      intro h; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h
      simp only [St.namedB, St.still, Bool.and_eq_true, List.all_eq_true, List.mem_map]
      refine ⟨hs bound h.1, ?_⟩
      rintro _ ⟨b, mb, rfl⟩
      rw [hreads b, contains_map_inj hinj]
      exact h.2 b mb
  | given _ _ _ ts s hs =>
      intro h; simp only [St.still, Bool.and_eq_true, List.all_eq_true] at h
      simp only [St.namedB, St.still, Bool.and_eq_true, List.all_eq_true, List.mem_map]
      refine ⟨hs bound h.1, ?_⟩
      rintro _ ⟨b, mb, rfl⟩
      rw [hsees b, apart_map_inj hinj]
      exact h.2 b mb

/-- renaming by an injective map preserving register rings and clock structure preserves `St.ok` -/
theorem namedB_ok (D D' : Decl) (g : String → String) (hinj : ∀ x y, g x = g y → x = y)
    (hring : ∀ a, (D'.reg (g a)).ring = (D.reg a).ring)
    (hclk : ∀ a, D'.clocked (g a) = D.clocked a)
    (hreads : ∀ a, D'.reads (g a) = (D.reads a).map g)
    (hnames : ∀ a, D'.names (g a) = D.names a)
    (hsees : ∀ a, D'.sees (g a) = (D.sees a).map g)
    (bound : List String) (s : St) :
    s.ok D = true → (s.namedB bound g).ok D' = true := by
  induction s generalizing bound with
  | skip => intro _; rfl
  | act o a i e =>
      intro h; simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.namedB, St.ok, Bool.and_eq_true, hring, namedsB_reads, contains_map_inj hinj]
      exact ⟨⟨h.1.1, h.1.2⟩, namedB_clear bound g hinj a i e h.2⟩
  | swap a i b j =>
      intro h; simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.namedB, St.ok, Bool.and_eq_true, hring, namedsB_reads, ← List.map_append, contains_map_inj hinj]
      exact h
  | trade a i m b j n =>
      intro h; simp only [St.ok, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
      simp only [St.namedB, St.ok, Bool.and_eq_true, bne_iff_ne, ne_eq, namedsB_reads, namedB_reads, ← List.map_append, contains_map_inj hinj]
      exact ⟨⟨fun e => h.1.1 (hinj a b e), h.1.2⟩, h.2⟩
  | seq s t hs ht =>
      intro h; simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.namedB, St.ok, Bool.and_eq_true]
      exact ⟨hs bound h.1, ht bound h.2⟩
  | lend _ _ s hs => intro h; exact hs bound h
  | when c s hs =>
      intro h; simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.namedB, St.ok, Bool.and_eq_true, namedB_writes, namedB_reads, apart_map_inj hinj]
      exact ⟨hs bound h.1, h.2⟩
  | «let» x e s hs =>
      intro h; simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.namedB, St.ok, Bool.and_eq_true, namedB_writes, namedB_reads, apart_map_inj hinj]
      exact ⟨hs (x :: bound) h.1, h.2⟩
  | each _ x n s hs =>
      intro h; simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.namedB, St.ok, Bool.and_eq_true, namedB_writes, namedB_reads, apart_map_inj hinj]
      exact ⟨hs (x :: bound) h.1, h.2⟩
  | once _ a i _ s hs =>
      intro h; simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.namedB, St.ok, Bool.and_eq_true, hclk, hreads, namedB_writes, namedsB_reads, ← List.map_append, contains_map_inj hinj, apart_map_inj hinj]
      exact ⟨⟨⟨⟨hs bound h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  | given _ l R ts s hs =>
      intro h; simp only [St.ok, Bool.and_eq_true, List.all_eq_true] at h
      simp only [St.namedB, St.ok, Bool.and_eq_true, List.all_eq_true, List.mem_map, namedB_writes, namedsB_reads, apart_map_inj hinj]
      refine ⟨⟨⟨hs bound h.1.1.1, h.1.1.2⟩, namedB_still D D' g hinj hreads hnames hsees bound R s h.1.2⟩, ?_⟩
      rintro _ ⟨b, mb, rfl⟩
      rw [hsees b, apart_map_inj hinj]
      exact h.2 b mb

theorem named_ok (D D' : Decl) (g : String → String) (hinj : ∀ x y, g x = g y → x = y)
    (hring : ∀ a, (D'.reg (g a)).ring = (D.reg a).ring)
    (hclk : ∀ a, D'.clocked (g a) = D.clocked a)
    (hreads : ∀ a, D'.reads (g a) = (D.reads a).map g)
    (hnames : ∀ a, D'.names (g a) = D.names a)
    (hsees : ∀ a, D'.sees (g a) = (D.sees a).map g)
    (s : St) (ok : s.ok D = true) : (s.named g).ok D' = true :=
  namedB_ok D D' g hinj hring hclk hreads hnames hsees [] s ok

/-- a renamed step that preserves rings and clocks returns on every sound run -/
theorem named_returns (D D' : Decl) (L : Looks) (g : String → String) (hinj : ∀ x y, g x = g y → x = y)
    (hring : ∀ a, (D'.reg (g a)).ring = (D.reg a).ring)
    (hclk : ∀ a, D'.clocked (g a) = D.clocked a)
    (hreads : ∀ a, D'.reads (g a) = (D.reads a).map g)
    (hnames : ∀ a, D'.names (g a) = D.names a)
    (hsees : ∀ a, D'.sees (g a) = (D.sees a).map g)
    (s : St) (ok : s.ok D = true) (r : Names) (t : Tables) (w : World) (fits : D'.fits w) (snd : (s.named g).sound D' L r t w) :
    (s.back.named g).run D' L r t ((s.named g).run D' L r t w) = w := by
  rw [← named_back]
  exact returns D' L (s.named g) (named_ok D D' g hinj hring hclk hreads hnames hsees s ok) r t w fits snd


/-! ### what is lent comes back

a borrowing is strung when it is a braid, a reading and the braid's way back, and the reading writes nothing the braid reads or
writes. what was lent is then nothing again by the form of the step, and the numbers of a run are asked nothing (`strung_nothing`).
what is left to a run after that (`St.left`) is enough for every way back (`returns_left`). -/

section
mutual
/-- whether two expressions are written alike -/
def Ex.same : Ex → Ex → Bool
  | .num n, .num m => n == m
  | .var x, .var y => x == y
  | .at a i, .at b j => a == b && sames i j
  | .seen f i, .seen g j => f == g && sames i j
  | _, _ => false
def sames : List Ex → List Ex → Bool
  | [], [] => true
  | e :: l, f :: m => e.same f && sames l m
  | _, _ => false
end
mutual
theorem same_eq : (e f : Ex) → e.same f = true → e = f
  | .num n, .num m, h => by simp [Ex.same] at h; simp [h]
  | .var x, .var y, h => by simp [Ex.same] at h; simp [h]
  | .at a i, .at b j, h => by simp [Ex.same] at h; simp [h.1, sames_eq i j h.2]
  | .seen f i, .seen g j, h => by simp [Ex.same] at h; simp [h.1, sames_eq i j h.2]
  | .num _, .var _, h | .num _, .at _ _, h | .num _, .seen _ _, h | .var _, .num _, h | .var _, .at _ _, h | .var _, .seen _ _, h
  | .at _ _, .num _, h | .at _ _, .var _, h | .at _ _, .seen _ _, h | .seen _ _, .num _, h | .seen _ _, .var _, h | .seen _ _, .at _ _, h => by simp [Ex.same] at h
theorem sames_eq : (l m : List Ex) → sames l m = true → l = m
  | [], [], _ => rfl
  | e :: l, f :: m, h => by simp [sames] at h; simp [same_eq e f h.1, sames_eq l m h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [sames] at h
end
mutual
theorem same_refl : (e : Ex) → e.same e = true
  | .num _ | .var _ => by simp [Ex.same]
  | .at _ i | .seen _ i => by simp [Ex.same, sames_refl i]
theorem sames_refl : (l : List Ex) → sames l l = true
  | [] => rfl
  | e :: l => by simp [sames, same_refl e, sames_refl l]
end
local instance : DecidableEq Ex := fun e f => if h : e.same f = true then isTrue (same_eq e f h) else isFalse fun q => h (q ▸ same_refl e)
deriving instance DecidableEq for St
end

/-- the registers a step is worked out from, besides the ones it writes -/
def St.reads (D : Decl) : St → List String
  | .skip => []
  | .act _ _ i e => readss i ++ e.reads
  | .swap _ i _ j => readss i ++ readss j
  | .trade _ i m _ j n => readss i ++ readss j ++ m.reads ++ n.reads
  | .seq s t => s.reads D ++ t.reads D
  | .when c s => c.reads ++ s.reads D
  | .let _ e s => e.reads ++ s.reads D
  | .each _ _ n s => n.reads ++ s.reads D
  | .once _ a i c s => readss i ++ c.reads ++ D.reads a ++ s.reads D
  | .given _ l R _ s => readss l ++ R ++ R.flatMap D.reads ++ s.reads D
  | .lend _ _ s => s.reads D

theorem put_agree (F : List String) (w w' : World) (a : String) (p : List Int) (v : Int) (h : ∀ b ∈ F, w' b = w b) :
    ∀ b ∈ F, (w'.put a p v) b = (w.put a p v) b := by
  intro b m
  by_cases e : b = a
  · subst e; funext j; simp [World.put, h b m]
  · rw [put_other _ _ _ _ _ e, put_other _ _ _ _ _ e]; exact h b m

theorem rounds_same (F : List String) (f : Int → World → World) (h : ∀ k w w', (∀ a ∈ F, w' a = w a) → ∀ a ∈ F, f k w' a = f k w a) (u : Bool) (n : Nat) :
    ∀ w w', (∀ a ∈ F, w' a = w a) → ∀ a ∈ F, rounds f u n w' a = rounds f u n w a := by
  cases u with
  | true => induction n with
    | zero => intro w w' g; simpa [rounds] using g
    | succ n ih => intro w w' g; simp only [rounds]; exact h n _ _ (ih w w' g)
  | false => induction n with
    | zero => intro w w' g; simpa [rounds] using g
    | succ n ih => intro w w' g; simp only [rounds]; exact ih _ _ (h n w w' g)

/-- a step is worked out from what it reads and what it writes, and from nothing else -/
theorem run_same (D : Decl) (L : Looks) (F : List String) (s : St) : (∀ a ∈ s.reads D ++ s.writes, a ∈ F) →
    ∀ r t w w', (∀ a ∈ F, w' a = w a) → ∀ a ∈ F, s.run D L r t w' a = s.run D L r t w a := by
  induction s with
  | skip => intro _ r t w w' h; simpa [St.run] using h
  | act o a i e =>
      intro sub r t w w' h
      have hi := vals_same r r t t w w' i (fun b m => h b (sub b (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have he := val_same r r t t w w' e (fun b m => h b (sub b (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have ha := h a (sub a (by simp [St.writes]))
      simp only [St.run, hi, he, ha]
      exact put_agree F w w' a _ _ h
  | swap a i b j =>
      intro sub r t w w' h
      have hi := vals_same r r t t w w' i (fun c m => h c (sub c (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have hj := vals_same r r t t w w' j (fun c m => h c (sub c (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have ha := h a (sub a (by simp [St.writes])); have hb := h b (sub b (by simp [St.writes]))
      simp only [St.run, hi, hj, ha, hb]
      exact put_agree F _ _ b _ _ (put_agree F w w' a _ _ h)
  | trade a i m b j n =>
      intro sub r t w w' h
      have hi := vals_same r r t t w w' i (fun c q => h c (sub c (by simp [St.reads, St.writes, q]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have hj := vals_same r r t t w w' j (fun c q => h c (sub c (by simp [St.reads, St.writes, q]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have hm := val_same r r t t w w' m (fun c q => h c (sub c (by simp [St.reads, St.writes, q]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have hn := val_same r r t t w w' n (fun c q => h c (sub c (by simp [St.reads, St.writes, q]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have ha := h a (sub a (by simp [St.writes])); have hb := h b (sub b (by simp [St.writes]))
      simp only [St.run, hi, hj, hm, hn, ha, hb]
      exact put_agree F _ _ b _ _ (put_agree F w w' a _ _ h)
  | seq s u hs hu =>
      intro sub r t w w' h
      simp only [St.run]
      refine hu (fun a m => sub a ?_) r t _ _ (hs (fun a m => sub a ?_) r t w w' h)
      · rcases List.mem_append.mp m with m | m <;> simp [St.reads, St.writes, m]
      · rcases List.mem_append.mp m with m | m <;> simp [St.reads, St.writes, m]
  | when c s hs =>
      intro sub r t w w' h
      have hc := val_same r r t t w w' c (fun b m => h b (sub b (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have ih := hs (fun a m => sub a (by rcases List.mem_append.mp m with m | m <;> simp [St.reads, St.writes, m])) r t w w' h
      simp only [St.run, hc]; split
      · exact ih
      · exact h
  | «let» x e s hs =>
      intro sub r t w w' h
      have he := val_same r r t t w w' e (fun b m => h b (sub b (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      simp only [St.run, he]
      exact hs (fun a m => sub a (by rcases List.mem_append.mp m with m | m <;> simp [St.reads, St.writes, m])) _ t w w' h
  | each u x n s hs =>
      intro sub r t w w' h
      have hn := val_same r r t t w w' n (fun b m => h b (sub b (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      simp only [St.run, hn]
      exact rounds_same F (fun k v => s.run D L (r.put x k) t v) (fun k v v' g => hs (fun a m => sub a (by rcases List.mem_append.mp m with m | m <;> simp [St.reads, St.writes, m])) (r.put x k) t v v' g) u _ w w' h
  | once o a i c s hs =>
      intro sub r t w w' h
      have hi := vals_same r r t t w w' i (fun b m => h b (sub b (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have hc := val_same r r t t w w' c (fun b m => h b (sub b (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have ha := h a (sub a (by simp [St.writes]))
      have hnow : ∀ p, D.now r t w' a p = D.now r t w a p := fun p => now_same D r r t t w w' a p (fun b m => h b (sub b (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have ih := hs (fun b m => sub b (by rcases List.mem_append.mp m with m | m <;> simp [St.reads, St.writes, m]))
      cases o with
      | true =>
          simp only [St.run, hi, hc, ha, hnow]; split
          · exact ih r t _ _ (put_agree F w w' a _ _ h)
          · exact h
      | false =>
          simp only [St.run, hi, ha, hnow]; split
          · exact put_agree F _ _ a _ _ (ih r t w w' h)
          · exact h
  | given f l R ts s hs =>
      intro sub r t w w' h
      have hl := vals_same r r t t w w' l (fun b m => h b (sub b (by simp [St.reads, St.writes, m]))) (fun _ _ => rfl) (fun _ _ => rfl)
      have hh : handed D r t w' R s.writes = handed D r t w R s.writes := by
        funext a i; unfold handed
        by_cases m : a ∈ R
        · have e : w' a = w a := h a (sub a (by simp [St.reads, St.writes, m]))
          have nw := now_same D r r t t w w' a i (fun b q => h b (sub b (by simp only [St.reads, St.writes, List.mem_append, List.mem_flatMap]; exact Or.inl (Or.inl (Or.inr ⟨a, m, q⟩))))) (fun _ _ => rfl) (fun _ _ => rfl)
          simp [m, e, nw]
        · simp [m]
      simp only [St.run, hl, hh]
      exact hs (fun a m => sub a (by rcases List.mem_append.mp m with m | m <;> simp [St.reads, St.writes, m])) r _ w w' h
  | lend a n s hs =>
      intro sub r t w w' h
      exact hs sub r t w w' h

theorem reads_back (D : Decl) (s : St) (a : String) : a ∈ s.back.reads D ↔ a ∈ s.reads D := by
  induction s with
  | trade _ i m _ j n => simp only [St.back, St.reads, List.mem_append]; constructor <;> (intro h; rcases h with ((h | h) | h) | h <;> simp [h])
  | seq s t hs ht => simp only [St.back, St.reads, List.mem_append, hs, ht]; exact Or.comm
  | when _ _ h | «let» _ _ _ h | each _ _ _ _ h | once _ _ _ _ _ h | given _ _ _ _ _ h => simp only [St.back, St.reads, List.mem_append, h]
  | lend _ _ _ h => exact h
  | _ => exact Iff.rfl

/-- the steps of a block, one after another -/
def St.flat : St → List St
  | .skip => [] | .seq s t => s.flat ++ t.flat | s => [s]
/-- steps one after another, as one step -/
def St.all : List St → St | [] => .skip | s :: l => .seq s (St.all l)
def runs (D : Decl) (L : Looks) (r : Names) (t : Tables) : List St → World → World
  | [], w => w | s :: l, w => runs D L r t l (s.run D L r t w)
def sounds (D : Decl) (L : Looks) (r : Names) (t : Tables) : List St → World → Prop
  | [], _ => True | s :: l, w => s.sound D L r t w ∧ sounds D L r t l (s.run D L r t w)

theorem runs_append (D : Decl) (L : Looks) (r : Names) (t : Tables) (l m : List St) (w : World) : runs D L r t (l ++ m) w = runs D L r t m (runs D L r t l w) := by
  induction l generalizing w with
  | nil => rfl
  | cons s l ih => simp only [List.cons_append, runs, ih]
theorem sounds_append (D : Decl) (L : Looks) (r : Names) (t : Tables) (l m : List St) (w : World) :
    sounds D L r t (l ++ m) w ↔ sounds D L r t l w ∧ sounds D L r t m (runs D L r t l w) := by
  induction l generalizing w with
  | nil => simp [sounds, runs]
  | cons s l ih => simp only [List.cons_append, sounds, runs, ih, and_assoc]
theorem run_flat (D : Decl) (L : Looks) (r : Names) (t : Tables) (s : St) (w : World) : s.run D L r t w = runs D L r t s.flat w := by
  induction s generalizing w with
  | skip => rfl
  | seq s u hs hu => simp only [St.run, St.flat, runs_append, hs, hu]
  | _ => rfl
theorem sound_flat (D : Decl) (L : Looks) (r : Names) (t : Tables) (s : St) (w : World) : s.sound D L r t w → sounds D L r t s.flat w := by
  induction s generalizing w with
  | skip => intro _; trivial
  | seq s u hs hu => intro h; simp only [St.sound] at h; simp only [St.flat, sounds_append]; exact ⟨hs w h.1, by rw [← run_flat]; exact hu _ h.2⟩
  | _ => intro h; exact ⟨h, trivial⟩
theorem ok_flat (D : Decl) (s : St) : s.ok D = true → ∀ x ∈ s.flat, x.ok D = true := by
  induction s with
  | skip => intro _ x m; simp [St.flat] at m
  | seq s u hs hu => intro h x m; simp only [St.ok, Bool.and_eq_true] at h; simp only [St.flat, List.mem_append] at m; exact m.elim (hs h.1 x) (hu h.2 x)
  | _ => intro h x m; simp only [St.flat, List.mem_singleton] at m; exact m ▸ h
/-- the way back of a block is its steps from the last to the first, each from its end -/
theorem flat_back (s : St) : s.back.flat = s.flat.reverse.map St.back := by
  induction s with
  | skip => rfl
  | seq s u hs hu => simp only [St.back, St.flat, hs, hu, List.reverse_append, List.map_append]
  | _ => rfl
theorem run_all (D : Decl) (L : Looks) (r : Names) (t : Tables) (l : List St) (w : World) : (St.all l).run D L r t w = runs D L r t l w := by
  induction l generalizing w with
  | nil => rfl
  | cons s l ih => simp only [St.all, St.run, runs, ih]
theorem sound_all (D : Decl) (L : Looks) (r : Names) (t : Tables) (l : List St) (w : World) : sounds D L r t l w → (St.all l).sound D L r t w := by
  induction l generalizing w with
  | nil => intro _; trivial
  | cons s l ih => intro h; exact ⟨h.1, ih _ h.2⟩
theorem ok_all (D : Decl) (l : List St) : (∀ x ∈ l, x.ok D = true) → (St.all l).ok D = true := by
  induction l with
  | nil => intro _; rfl
  | cons s l ih => intro h; simp only [St.all, St.ok, Bool.and_eq_true]; exact ⟨h s (by simp), ih fun x m => h x (by simp [m])⟩
theorem back_all (D : Decl) (L : Looks) (r : Names) (t : Tables) (l : List St) (w : World) : (St.all l).back.run D L r t w = runs D L r t (l.reverse.map St.back) w := by
  induction l generalizing w with
  | nil => rfl
  | cons s l ih => simp only [St.all, St.back, St.run, List.reverse_cons, List.map_append, List.map_cons, List.map_nil, runs_append, runs, ih]
theorem runs_keeps (D : Decl) (L : Looks) (a : String) (l : List St) : (∀ x ∈ l, a ∉ x.writes) → ∀ r t w, runs D L r t l w a = w a := by
  induction l with
  | nil => intros; rfl
  | cons s l ih => intro h r t w; simp only [runs]; rw [ih (fun x m => h x (by simp [m])), run_keeps D L a s (h s (by simp))]
theorem runs_same (D : Decl) (L : Looks) (F : List String) (l : List St) : (∀ x ∈ l, ∀ a ∈ x.reads D ++ x.writes, a ∈ F) →
    ∀ r t w w', (∀ a ∈ F, w' a = w a) → ∀ a ∈ F, runs D L r t l w' a = runs D L r t l w a := by
  induction l with
  | nil => intro _ r t w w' h; exact h
  | cons s l ih => intro sub r t w w' h; simp only [runs]; exact ih (fun x m => sub x (by simp [m])) r t _ _ (run_same D L F s (sub s (by simp)) r t w w' h)

/-- the registers a row of steps reads or writes -/
def marks (D : Decl) (l : List St) : List String := l.flatMap fun x => x.reads D ++ x.writes

/-- whether the first `k` steps of a row are a braid, the last `k` its way back, and the steps between them a reading that writes
nothing the braid reads or writes and leaves `a` alone -/
def strung_at (D : Decl) (a : String) (l : List St) (k : Nat) : Bool :=
  decide ((l.drop k).drop ((l.drop k).length - k) = (l.take k).reverse.map St.back) &&
    ((l.drop k).take ((l.drop k).length - k)).all fun x => apart x.writes (marks D (l.take k)) && !x.writes.contains a

/-- structural size of a step, used as fuel for compositional preservation checks -/
def St.size : St → Nat
  | .skip | .act .. | .swap .. | .trade .. => 1
  | .seq s t => 1 + s.size + t.size
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => 1 + s.size

/-- compositional, fuel-bounded check that a flat row of steps leaves register `a` unchanged.
    Certifies non-writing steps, sequential braids, nested braids, and control-flow wrappers
    (`when`, `let`, `each`, `given`, `once`, `lend`). When `allowEmpty = false` (inside an outer
    conjugation's middle), inner conjugations must bracket a non-empty reading (`0 < m`). -/
def preservesList (D : Decl) : Nat → String → Bool → List St → Bool
  | 0, _, _, _ => false
  | fuel + 1, a, allowEmpty, l =>
      (l.all fun x => !x.writes.contains a) ||
      match l with
      | [] => true
      | x :: xs =>
          let xOk : Bool :=
            (!x.writes.contains a) ||
            match x with
            | .when _ s | .let _ _ s | .each _ _ _ s | .given _ _ _ _ s | .lend _ _ s =>
                preservesList D fuel a allowEmpty s.flat
            | .once _ b _ _ s => b != a && preservesList D fuel a allowEmpty s.flat
            | .seq s t => preservesList D fuel a allowEmpty (s.flat ++ t.flat)
            | _ => false
          (xOk && preservesList D fuel a allowEmpty xs) ||
          (List.range (l.length / 2)).any fun k0 =>
            let k := k0 + 1
            let bs := l.take k
            let bsBack := bs.reverse.map St.back
            let rem := l.drop k
            decide (k ≤ rem.length) &&
            let maxM := rem.length - k
            (List.range (maxM + 1)).any fun m =>
              (allowEmpty || decide (0 < m)) &&
              let mid := rem.take m
              let afterMid := rem.drop m
              let suf := afterMid.take k
              let tail := afterMid.drop k
              decide (suf = bsBack) &&
              ((marks D bs).all fun c =>
                (mid.all fun y => !y.writes.contains c) || preservesList D fuel c false mid) &&
              ((marks D bs).contains a || preservesList D fuel a allowEmpty mid) &&
              preservesList D fuel a allowEmpty tail

/-- whether a step leaves register `a` unchanged by its compositional syntactic form -/
def St.preserves (D : Decl) (a : String) (s : St) : Bool :=
  preservesList D (s.size * 2 + 2) a true s.flat

/-- whether a borrowing of `a` is strung -/
def St.strung (D : Decl) (a : String) (s : St) : Bool := s.preserves D a

theorem runs_fits (D : Decl) (L : Looks) (l : List St) :
    (∀ x ∈ l, x.ok D = true) → ∀ r t w, D.fits w → sounds D L r t l w → D.fits (runs D L r t l w) := by
  induction l with
  | nil => intro _ _ _ _ f _; exact f
  | cons s l ih =>
      intro ok r t w f snd
      exact ih (fun x m => ok x (by simp [m])) r t _ (run_fits D L s (ok s (by simp)) r t w f snd.1) snd.2

theorem strung_core_pres (D : Decl) (L : Looks) (a : String) (bs rs : List St) :
    (∀ x ∈ bs, x.ok D = true) →
    (∀ r t w, D.fits w → sounds D L r t (bs ++ (rs ++ bs.reverse.map St.back)) w →
      (∀ c ∈ marks D bs, runs D L r t rs (runs D L r t bs w) c = runs D L r t bs w c) ∧
      (a ∉ marks D bs → runs D L r t rs (runs D L r t bs w) a = runs D L r t bs w a)) →
    ∀ r t w, D.fits w → sounds D L r t (bs ++ (rs ++ bs.reverse.map St.back)) w →
      runs D L r t (bs ++ (rs ++ bs.reverse.map St.back)) w a = w a := by
  intro ok hpres r t w fits snd
  have ⟨same, hmid_a⟩ := hpres r t w fits snd
  rw [sounds_append] at snd
  rw [runs_append, runs_append]
  have ret : runs D L r t (bs.reverse.map St.back) (runs D L r t bs w) = w := by
    have := returns D L (St.all bs) (ok_all D bs ok) r t w fits (sound_all D L r t bs w snd.1)
    rwa [back_all, run_all] at this
  have foot : ∀ x ∈ bs.reverse.map St.back, ∀ c ∈ x.reads D ++ x.writes, c ∈ marks D bs := by
    intro x m c q
    simp only [List.mem_map, List.mem_reverse] at m
    obtain ⟨y, my, rfl⟩ := m
    simp only [marks, List.mem_flatMap]
    refine ⟨y, my, ?_⟩
    rcases List.mem_append.mp q with q | q
    · exact List.mem_append.mpr (Or.inl ((reads_back D y c).mp q))
    · exact List.mem_append.mpr (Or.inr ((writes_back y c).mp q))
  have loc := runs_same D L (marks D bs) (bs.reverse.map St.back) foot r t (runs D L r t bs w) (runs D L r t rs (runs D L r t bs w)) same
  by_cases m : a ∈ marks D bs
  · rw [loc a m, ret]
  · have nb : ∀ x ∈ bs, a ∉ x.writes := fun x mx q => m (by simp only [marks, List.mem_flatMap]; exact ⟨x, mx, List.mem_append.mpr (Or.inr q)⟩)
    have nbb : ∀ x ∈ bs.reverse.map St.back, a ∉ x.writes := by
      intro x mx q; simp only [List.mem_map, List.mem_reverse] at mx; obtain ⟨y, my, rfl⟩ := mx; exact nb y my ((writes_back y a).mp q)
    rw [runs_keeps D L a _ nbb, hmid_a m, runs_keeps D L a bs nb]

theorem strung_core (D : Decl) (L : Looks) (a : String) (bs rs : List St) : (∀ x ∈ bs, x.ok D = true) →
    (∀ x ∈ rs, apart x.writes (marks D bs) = true ∧ a ∉ x.writes) →
    ∀ r t w, D.fits w → sounds D L r t (bs ++ (rs ++ bs.reverse.map St.back)) w → runs D L r t (bs ++ (rs ++ bs.reverse.map St.back)) w a = w a :=
  fun ok hr => strung_core_pres D L a bs rs ok (fun r t _ _ _ =>
    ⟨fun c m => runs_keeps D L c rs (fun x mx => apart_not (hr x mx).1 m) r t _,
     fun _ => runs_keeps D L a rs (fun x mx => (hr x mx).2) r t _⟩)

theorem preservesList_keeps (D : Decl) (L : Looks) :
    ∀ (fuel : Nat) (a : String) (allowEmpty : Bool) (l : List St),
      (∀ x ∈ l, x.ok D = true) →
      preservesList D fuel a allowEmpty l = true →
      ∀ r t w, D.fits w → sounds D L r t l w → runs D L r t l w a = w a := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ h; simp [preservesList] at h
  | succ fuel ih =>
      intro a allowEmpty l ok h r t w fits snd
      unfold preservesList at h
      simp only [Bool.or_eq_true] at h
      rcases h with hfree | h
      · exact runs_keeps D L a l (fun x mx => by have := List.all_eq_true.mp hfree x mx; simpa using this) r t w
      · cases l with
        | nil => rfl
        | cons x xs =>
            dsimp only at h
            simp only [Bool.or_eq_true] at h
            rcases h with hsplit | hconj
            · simp only [Bool.and_eq_true] at hsplit
              obtain ⟨hxOk, hxsOk⟩ := hsplit
              have okx : x.ok D = true := ok x (by simp)
              have okxs : ∀ y ∈ xs, y.ok D = true := fun y my => ok y (by simp [my])
              have hxRun : x.run D L r t w a = w a := by
                simp only [Bool.or_eq_true] at hxOk
                rcases hxOk with hnw | hxOk
                · exact run_keeps D L a x (by simpa using hnw) r t w
                · cases x with
                  | skip | act _ _ _ _ | swap _ _ _ _ | trade _ _ _ _ _ _ => simp at hxOk
                  | seq s1 s2 =>
                      have fl : (St.seq s1 s2).flat = s1.flat ++ s2.flat := rfl
                      rw [run_flat, fl]
                      exact ih a allowEmpty (s1.flat ++ s2.flat) (by rw [← fl]; exact ok_flat D _ okx) hxOk r t w fits (by rw [← fl]; exact sound_flat D L r t _ w snd.1)
                  | when c s =>
                      simp only [St.ok, Bool.and_eq_true] at okx
                      simp only [St.run]
                      split
                      · next hc =>
                          rw [run_flat]
                          exact ih a allowEmpty s.flat (ok_flat D s okx.1) hxOk r t w fits (sound_flat D L r t s w (snd.1 hc))
                      · rfl
                  | «let» y e s =>
                      simp only [St.ok, Bool.and_eq_true] at okx
                      simp only [St.run]
                      rw [run_flat]
                      exact ih a allowEmpty s.flat (ok_flat D s okx.1) hxOk (r.put y (e.val r t w)) t w fits (sound_flat D L (r.put y (e.val r t w)) t s w snd.1)
                  | each u y n s =>
                      simp only [St.ok, Bool.and_eq_true] at okx
                      simp only [St.run]
                      have hkeep : D.fits (rounds (fun k v => s.run D L (r.put y k) t v) u (n.val r t w).toNat w) ∧
                          rounds (fun k v => s.run D L (r.put y k) t v) u (n.val r t w).toNat w a = w a :=
                        rounds_keep' (P := fun v => D.fits v ∧ v a = w a) _ (fun k v q ⟨fv, hv⟩ =>
                          ⟨run_fits D L s okx.1 (r.put y k) t v fv q,
                           by rw [run_flat, ih a allowEmpty s.flat (ok_flat D s okx.1) hxOk (r.put y k) t v fv (sound_flat D L (r.put y k) t s v q), hv]⟩)
                          u (n.val r t w).toNat w snd.1 ⟨fits, rfl⟩
                      exact hkeep.2
                  | once o b i c s =>
                      simp only [St.ok, Bool.and_eq_true] at okx
                      simp only [Bool.and_eq_true, bne_iff_ne, ne_eq] at hxOk
                      obtain ⟨hba, hsOk⟩ := hxOk
                      have hab : a ≠ b := fun e => hba e.symm
                      cases o with
                      | true =>
                          obtain ⟨_, _, hfit, hsnd⟩ := snd.1
                          simp only [St.run]
                          split
                          · next hcond =>
                              rw [run_flat, ih a allowEmpty s.flat (ok_flat D s okx.1.1.1.1) hsOk r t _ (put_fits D w b _ _ fits hfit) (sound_flat D L r t s _ (hsnd hcond)), put_other _ _ _ _ _ hab]
                          · rfl
                      | false =>
                          obtain ⟨_, _, hsnd, _⟩ := snd.1
                          simp only [St.run]
                          split
                          · next hcond =>
                              rw [put_other _ _ _ _ _ hab, run_flat, ih a allowEmpty s.flat (ok_flat D s okx.1.1.1.1) hsOk r t w fits (sound_flat D L r t s w (hsnd hcond).1)]
                          · rfl
                  | given f args R ts s =>
                      simp only [St.ok, Bool.and_eq_true] at okx
                      simp only [St.run]
                      rw [run_flat]
                      exact ih a allowEmpty s.flat (ok_flat D s okx.1.1.1) hxOk r _ w fits (sound_flat D L r _ s w snd.1)
                  | lend b n s =>
                      simp only [St.ok] at okx
                      simp only [St.run]
                      rw [run_flat]
                      exact ih a allowEmpty s.flat (ok_flat D s okx) hxOk r t w fits (sound_flat D L r t s w snd.1.2.1)
              simp only [runs]
              rw [ih a allowEmpty xs okxs hxsOk r t (x.run D L r t w) (run_fits D L x okx r t w fits snd.1) snd.2, hxRun]
            · simp only [List.any_eq_true] at hconj
              obtain ⟨k0, _, hk⟩ := hconj
              simp only [Bool.and_eq_true, List.any_eq_true] at hk
              obtain ⟨_, m, _, hm⟩ := hk
              simp only [decide_eq_true_eq, List.all_eq_true, Bool.or_eq_true] at hm
              have hsuf := hm.2.1.1.1
              have hmarks := hm.2.1.1.2
              have hmidA := hm.2.1.2
              have htail := hm.2.2
              let l0 := x :: xs
              let k := k0 + 1
              let bs := l0.take k
              let rem := l0.drop k
              let mid := rem.take m
              let afterMid := rem.drop m
              let suf := afterMid.take k
              let tail := afterMid.drop k
              have hl : l0 = (bs ++ (mid ++ bs.reverse.map St.back)) ++ tail := by
                have h1 : suf = bs.reverse.map St.back := hsuf
                rw [← h1]
                simp only [bs, mid, suf, tail, afterMid, rem, List.append_assoc, List.take_append_drop]
              have ok' : ∀ y ∈ (bs ++ (mid ++ bs.reverse.map St.back)) ++ tail, y.ok D = true := by
                intro y my; exact ok y (by change y ∈ l0; rw [hl]; exact my)
              have okBs : ∀ y ∈ bs, y.ok D = true := fun y my => ok' y (by simp [my])
              have okMid : ∀ y ∈ mid, y.ok D = true := fun y my => ok' y (by simp [my])
              have okTail : ∀ y ∈ tail, y.ok D = true := fun y my => ok' y (by simp [my])
              have okConj : ∀ y ∈ bs ++ (mid ++ bs.reverse.map St.back), y.ok D = true :=
                fun y my => ok' y (List.mem_append_left tail my)
              have snd' : sounds D L r t ((bs ++ (mid ++ bs.reverse.map St.back)) ++ tail) w := by
                rw [← hl]; exact snd
              rw [sounds_append] at snd'
              have hconjRun : runs D L r t (bs ++ (mid ++ bs.reverse.map St.back)) w a = w a := by
                refine strung_core_pres D L a bs mid okBs ?_ r t w fits snd'.1
                intro r' t' w' fits' sndC
                rw [sounds_append, sounds_append] at sndC
                have fits1 : D.fits (runs D L r' t' bs w') := runs_fits D L bs okBs r' t' w' fits' sndC.1
                constructor
                · intro c hc
                  rcases hmarks c hc with hnw | hpr
                  · exact runs_keeps D L c mid (fun y my => by have := hnw y my; simpa using this) r' t' _
                  · exact ih c false mid okMid hpr r' t' _ fits1 sndC.2.1
                · intro hnotm
                  have hpr : preservesList D fuel a allowEmpty mid = true := by
                    rcases hmidA with hmem | hpr
                    · exact absurd (by simpa [bs, l0, k] using hmem) hnotm
                    · exact hpr
                  exact ih a allowEmpty mid okMid hpr r' t' _ fits1 sndC.2.1
              change runs D L r t l0 w a = w a
              rw [hl, runs_append]
              have fitsConj : D.fits (runs D L r t (bs ++ (mid ++ bs.reverse.map St.back)) w) :=
                runs_fits D L _ okConj r t w fits snd'.1
              rw [ih a allowEmpty tail okTail htail r t _ fitsConj snd'.2, hconjRun]

/-- a step certified by `St.preserves` leaves register `a` as it found it -/
theorem preserves_keeps (D : Decl) (L : Looks) (a : String) (s : St) : s.ok D = true → s.preserves D a = true →
    ∀ r t w, D.fits w → s.sound D L r t w → s.run D L r t w a = w a := by
  intro ok h r t w fits snd
  rw [run_flat]
  exact preservesList_keeps D L (s.size * 2 + 2) a true s.flat (ok_flat D s ok) h r t w fits (sound_flat D L r t s w snd)

/-- a strung borrowing leaves what it was lent as it found it -/
theorem strung_keeps (D : Decl) (L : Looks) (a : String) (s : St) : s.ok D = true → s.strung D a = true →
    ∀ r t w, D.fits w → s.sound D L r t w → s.run D L r t w a = w a :=
  preserves_keeps D L a s

/-- what a strung borrowing was lent is nothing again, whatever the numbers are -/
theorem strung_nothing (D : Decl) (L : Looks) (a : String) (n : Nat) (s : St) (ok : s.ok D = true) (h : s.strung D a = true) (r : Names) (t : Tables) (w : World)
    (fits : D.fits w) (z : ∀ k : Nat, k < n → w a [(k : Int)] = 0) (snd : s.sound D L r t w) : ∀ k : Nat, k < n → s.run D L r t w a [(k : Int)] = 0 :=
  fun k q => by rw [strung_keeps D L a s ok h r t w fits snd]; exact z k q

/-- what is left to the numbers of a run: all that `sound` asks, less what a strung borrowing settles by its form -/
def St.left (D : Decl) (L : Looks) (r : Names) (t : Tables) : St → World → Prop
  | .skip, _ | .act .., _ | .swap .., _ => True
  | .trade a i m b j n, w => let p := vals r t w i; let q := vals r t w j; let z := rests (w a p) (m.val r t w) (w b q) (n.val r t w)
      0 < m.val r t w ∧ 0 < n.val r t w ∧ (D.reg a).ring.fit z.1 = z.1 ∧ (D.reg b).ring.fit z.2 = z.2
  | .seq s u, w => s.left D L r t w ∧ u.left D L r t (s.run D L r t w)
  | .when c s, w => c.val r t w ≠ 0 → s.left D L r t w
  | .let x e s, w => s.left D L (r.put x (e.val r t w)) t w
  | .each u x n s, w => all_rounds (fun k v => s.left D L (r.put x k) t v) (fun k v => s.run D L (r.put x k) t v) u (n.val r t w).toNat w
  | .once true a i c s, w => let p := vals r t w i; let now := D.now r t w a p
      now ≠ D.before a ∧ w a p ≠ now ∧ (D.reg a).ring.fit now = now ∧ (w a p = D.before a ∧ c.val r t w ≠ 0 → s.left D L r t (w.put a p now))
  | .once false a i c s, w => let p := vals r t w i; let now := D.now r t w a p
      now ≠ D.before a ∧ (D.reg a).ring.fit (D.before a) = D.before a ∧ (w a p = now → s.left D L r t w ∧ c.val r t ((s.run D L r t w).put a p (D.before a)) ≠ 0) ∧ (w a p ≠ now → ¬ (w a p = D.before a ∧ c.val r t w ≠ 0))
  | .given f l R ts s, w => s.left D L r (t.with ts (L f (vals r t w l) (handed D r t w R s.writes))) w
  | .lend a n s, w => (∀ k : Nat, k < n → w a [(k : Int)] = 0) ∧ s.left D L r t w ∧ (s.strung D a = true ∨ ∀ k : Nat, k < n → s.run D L r t w a [(k : Int)] = 0)

theorem all_rounds_imp {I : World → Prop} {P Q : Int → World → Prop} (f : Int → World → World) (imp : ∀ k w, I w → P k w → Q k w) (keep : ∀ k w, I w → Q k w → I (f k w)) (u : Bool) (n : Nat) :
    ∀ w, I w → all_rounds P f u n w → all_rounds Q f u n w ∧ I (rounds f u n w) := by
  cases u with
  | true => induction n with
    | zero => intro w i _; exact ⟨trivial, i⟩
    | succ n ih =>
        intro w i h; simp only [all_rounds, rounds] at h ⊢
        obtain ⟨q, j⟩ := ih w i h.1
        have g := imp n _ j h.2
        exact ⟨⟨q, g⟩, keep n _ j g⟩
  | false => induction n with
    | zero => intro w i _; exact ⟨trivial, i⟩
    | succ n ih =>
        intro w i h; simp only [all_rounds, rounds] at h ⊢
        have g := imp n w i h.1
        obtain ⟨q, j⟩ := ih _ (keep n w i g) h.2
        exact ⟨⟨g, q⟩, j⟩

/-- what is left to a run is all that its way back needs -/
theorem left_sound (D : Decl) (L : Looks) (s : St) : s.ok D = true → ∀ r t w, D.fits w → s.left D L r t w → s.sound D L r t w := by
  induction s with
  | skip | act _ _ _ _ | swap _ _ _ _ => intros; trivial
  | trade a i m b j n => intro _ r t w _ h; exact h
  | seq s u hs hu =>
      intro ok r t w fits h
      simp only [St.ok, Bool.and_eq_true] at ok
      have a := hs ok.1 r t w fits h.1
      exact ⟨a, hu ok.2 r t _ (run_fits D L s ok.1 r t w fits a) h.2⟩
  | when c s hs => intro ok r t w fits h; simp only [St.ok, Bool.and_eq_true] at ok; exact fun q => hs ok.1 r t w fits (h q)
  | «let» x e s hs => intro ok r t w fits h; simp only [St.ok, Bool.and_eq_true] at ok; exact hs ok.1 _ t w fits h
  | each u x n s hs =>
      intro ok r t w fits h; simp only [St.ok, Bool.and_eq_true] at ok
      exact (all_rounds_imp (I := D.fits) _ (fun k v f p => hs ok.1 (r.put x k) t v f p) (fun k v f q => run_fits D L s ok.1 (r.put x k) t v f q) u _ w fits h).1
  | once o a i c s hs =>
      intro ok r t w fits h; simp only [St.ok, Bool.and_eq_true] at ok
      cases o with
      | true => exact ⟨h.1, h.2.1, h.2.2.1, fun q => hs ok.1.1.1.1 r t _ (put_fits D w a _ _ fits h.2.2.1) (h.2.2.2 q)⟩
      | false => exact ⟨h.1, h.2.1, fun q => ⟨hs ok.1.1.1.1 r t w fits (h.2.2.1 q).1, (h.2.2.1 q).2⟩, h.2.2.2⟩
  | given f l R ts s hs => intro ok r t w fits h; simp only [St.ok, Bool.and_eq_true] at ok; exact hs ok.1.1.1 r _ w fits h
  | lend a n s hs =>
      intro ok r t w fits h; simp only [St.ok] at ok
      have snd := hs ok r t w fits h.2.1
      exact ⟨h.1, snd, h.2.2.elim (fun g => strung_nothing D L a n s ok g r t w fits h.1 snd) id⟩

/-- every way back, from what is left to the run -/
theorem returns_left (D : Decl) (L : Looks) (s : St) (ok : s.ok D = true) (r : Names) (t : Tables) (w : World) (fits : D.fits w) (h : s.left D L r t w) :
    s.back.run D L r t (s.run D L r t w) = w := returns D L s ok r t w fits (left_sound D L s ok r t w fits h)

/-! ### scoped external writes, declaration well-formedness, and shifted-ring borrow safety -/

/-- registers externally modified by a step: excludes locally borrowed wires that `St.preserves` restores -/
def St.extWrites (D : Decl) : St → List String
  | .skip => []
  | .act _ a _ _ => [a]
  | .swap a _ b _ | .trade a _ _ b _ _ => [a, b]
  | .seq s t => s.extWrites D ++ t.extWrites D
  | .when _ s | .let _ _ s | .each _ _ _ s | .given _ _ _ _ s => s.extWrites D
  | .once _ a _ _ s => a :: s.extWrites D
  | .lend a _ s => if s.preserves D a then (s.extWrites D).filter (· != a) else s.extWrites D

theorem extWrites_sub (D : Decl) (s : St) (a : String) : a ∈ s.extWrites D → a ∈ s.writes := by
  induction s with
  | skip => intro h; simp [St.extWrites] at h
  | act _ _ _ _ | swap _ _ _ _ | trade _ _ _ _ _ _ => intro h; exact h
  | seq s t hs ht =>
      intro h; simp only [St.extWrites, St.writes, List.mem_append] at h ⊢
      exact h.elim (fun p => Or.inl (hs p)) (fun p => Or.inr (ht p))
  | when _ _ hs | «let» _ _ _ hs | each _ _ _ _ hs | given _ _ _ _ _ hs => exact hs
  | once _ _ _ _ _ hs =>
      intro h; simp only [St.extWrites, St.writes, List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun p => Or.inr (hs p))
  | lend b _ s hs =>
      intro h; simp only [St.extWrites] at h
      split at h
      · exact hs (List.mem_filter.mp h).1
      · exact hs h

/-- a step leaves unchanged any register not in its externally observable writes `St.extWrites` -/
theorem run_keeps_ext (D : Decl) (L : Looks) (a : String) (s : St) :
    s.ok D = true → a ∉ s.extWrites D →
    ∀ r t w, D.fits w → s.sound D L r t w → s.run D L r t w a = w a := by
  induction s with
  | skip => intros; rfl
  | act _ b _ _ =>
      intro _ h r t w _ _; simp only [St.extWrites, List.mem_singleton] at h
      exact put_other _ _ _ _ _ h
  | swap b _ c _ | trade b _ _ c _ _ =>
      intro _ h r t w _ _; simp only [St.extWrites, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
      simp only [St.run]; rw [put_other _ _ _ _ _ h.2, put_other _ _ _ _ _ h.1]
  | seq s u hs hu =>
      intro ok h r t w fits snd
      simp only [St.ok, Bool.and_eq_true] at ok
      simp only [St.extWrites, List.mem_append, not_or] at h
      simp only [St.run]
      rw [hu ok.2 h.2 r t _ (run_fits D L s ok.1 r t w fits snd.1) snd.2, hs ok.1 h.1 r t w fits snd.1]
  | when c s hs =>
      intro ok h r t w fits snd
      simp only [St.ok, Bool.and_eq_true] at ok
      simp only [St.run]
      split
      · next hc => exact hs ok.1 h r t w fits (snd hc)
      · rfl
  | «let» x e s hs =>
      intro ok h r t w fits snd
      simp only [St.ok, Bool.and_eq_true] at ok
      exact hs ok.1 h _ t w fits snd
  | each u x n s hs =>
      intro ok h r t w fits snd
      simp only [St.ok, Bool.and_eq_true] at ok
      simp only [St.run]
      have hkeep : D.fits (rounds (fun k v => s.run D L (r.put x k) t v) u (n.val r t w).toNat w) ∧
          rounds (fun k v => s.run D L (r.put x k) t v) u (n.val r t w).toNat w a = w a :=
        rounds_keep' (P := fun v => D.fits v ∧ v a = w a) _ (fun k v q ⟨fv, hv⟩ =>
          ⟨run_fits D L s ok.1 (r.put x k) t v fv q,
           by rw [hs ok.1 h (r.put x k) t v fv q, hv]⟩)
          u (n.val r t w).toNat w snd ⟨fits, rfl⟩
      exact hkeep.2
  | once o b i c s hs =>
      intro ok h r t w fits snd
      simp only [St.ok, Bool.and_eq_true] at ok
      simp only [St.extWrites, List.mem_cons, not_or] at h
      cases o with
      | true =>
          obtain ⟨_, _, hfit, hsnd⟩ := snd
          simp only [St.run]
          split
          · next hc => rw [hs ok.1.1.1.1 h.2 r t _ (put_fits D w b _ _ fits hfit) (hsnd hc), put_other _ _ _ _ _ h.1]
          · rfl
      | false =>
          obtain ⟨_, _, hsnd, _⟩ := snd
          simp only [St.run]
          split
          · next hc => rw [put_other _ _ _ _ _ h.1, hs ok.1.1.1.1 h.2 r t w fits (hsnd hc).1]
          · rfl
  | given _ _ _ _ s hs =>
      intro ok h r t w fits snd
      simp only [St.ok, Bool.and_eq_true] at ok
      exact hs ok.1.1.1 h r _ w fits snd
  | lend b _ s hs =>
      intro ok h r t w fits snd
      simp only [St.ok] at ok
      simp only [St.extWrites] at h
      split at h
      · next hpres =>
          by_cases hab : a = b
          · subst hab; exact preserves_keeps D L a s ok hpres r t w fits snd.2.1
          · have hnot : a ∉ s.extWrites D := fun m => h (List.mem_filter.mpr ⟨m, bne_iff_ne.mpr hab⟩)
            exact hs ok hnot r t w fits snd.2.1
      · exact hs ok h r t w fits snd.2.1

def noDupNames : List String → Bool
  | [] => true
  | x :: xs => !xs.contains x && noDupNames xs

/-- a declaration list is well-formed when register names are unique and every ring has positive modulus -/
def Decl.wf (D : Decl) : Bool :=
  noDupNames (D.map (·.name)) && D.all fun r => decide (0 < r.ring.m)

/-- whether register `a` is explicitly declared in `D` -/
def Decl.has (D : Decl) (a : String) : Bool := D.any (·.name == a)

/-- every register read, written, or lent by `s` is explicitly declared in `D` -/
def St.declared (D : Decl) (s : St) : Bool :=
  (s.reads D ++ s.writes).all D.has

theorem find_unique_mem (D : Decl) (hnd : noDupNames (D.map (·.name)) = true) (r : Reg) (hr : r ∈ D) :
    D.find? (·.name == r.name) = some r := by
  induction D with
  | nil => cases hr
  | cons d ds ih =>
      simp only [List.map_cons, noDupNames, Bool.and_eq_true] at hnd
      simp only [List.find?]
      rcases List.mem_cons.mp hr with rfl | hr'
      · simp
      · have hne : d.name ≠ r.name := by
          intro e
          have hmem : d.name ∈ ds.map (·.name) := List.mem_map.mpr ⟨r, hr', e.symm⟩
          have hnc : d.name ∉ ds.map (·.name) := by simpa using hnd.1
          exact hnc hmem
        have hb : (d.name == r.name) = false := beq_false_of_ne hne
        simp only [hb]
        exact ih hnd.2 hr'

/-- in a well-formed declaration list, `D.reg r.name` returns the exact declared `r` without shadowing -/
theorem wf_reg_mem (D : Decl) (hwf : D.wf = true) (r : Reg) (hr : r ∈ D) : D.reg r.name = r := by
  simp only [Decl.wf, Bool.and_eq_true] at hwf
  simp only [Decl.reg, find_unique_mem D hwf.1 r hr, Option.getD_some]

/-- every declared register in a well-formed `D` has positive modulus -/
theorem wf_reg_pos (D : Decl) (hwf : D.wf = true) (r : Reg) (hr : r ∈ D) : 0 < (D.reg r.name).ring.m := by
  rw [wf_reg_mem D hwf r hr]
  simp only [Decl.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  exact hwf.2 r hr

/-- whether `0` belongs to the ring `[lo, lo + m)`, required for borrowed `lent` wires to be both zero and in-ring -/
def Ring.hasZero (t : Ring) : Bool := decide (t.lo ≤ 0) && decide (0 < t.lo + t.m)

theorem hasZero_fit (t : Ring) (h : t.hasZero = true) : t.fit 0 = 0 := by
  simp only [Ring.hasZero, Bool.and_eq_true, decide_eq_true_eq] at h
  exact fit_in t 0 h.1 h.2

theorem fit_zero_iff_hasZero (t : Ring) (hm : 0 < t.m) : t.fit 0 = 0 ↔ t.hasZero = true := by
  constructor
  · intro h
    have a := Int.emod_nonneg (0 - t.lo) (by omega : t.m ≠ 0)
    have b := Int.emod_lt_of_pos (0 - t.lo) hm
    unfold Ring.fit at h
    simp only [Ring.hasZero, Bool.and_eq_true, decide_eq_true_eq]
    omega
  · exact hasZero_fit t

/-- a non-empty `lend` on a shifted ring excluding `0` is unsatisfiable under `D.fits` -/
theorem lend_shifted_unsat (D : Decl) (L : Looks) (a : String) (n : Nat) (s : St)
    (hn : 0 < n) (hm : 0 < (D.reg a).ring.m) (hno : (D.reg a).ring.hasZero = false)
    (r : Names) (t : Tables) (w : World) (fits : D.fits w) (snd : (St.lend a n s).sound D L r t w) : False := by
  have hz : w a [(0 : Int)] = 0 := snd.1 0 hn
  have hfit0 : (D.reg a).ring.fit 0 = 0 := by have := fits a [(0 : Int)]; rwa [hz] at this
  have hhas : (D.reg a).ring.hasZero = true := (fit_zero_iff_hasZero (D.reg a).ring hm).mp hfit0
  rw [hno] at hhas
  cases hhas

/-- whether every non-empty `lend` in `s` targets a ring containing `0` -/
def St.lendZeroOk (D : Decl) : St → Bool
  | .skip | .act .. | .swap .. | .trade .. => true
  | .seq s t => s.lendZeroOk D && t.lendZeroOk D
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s => s.lendZeroOk D
  | .lend a n s => (decide (n == 0) || (D.reg a).ring.hasZero) && s.lendZeroOk D

/-! ### kernel regression witnesses (`by decide +kernel`) -/

section regression_witnesses
private def regDecl : Decl :=
  [⟨"a", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩,
   ⟨"b", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩,
   ⟨"t", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩,
   ⟨"shifted", ⟨1, 10⟩, ["k"], none, "int32_t", ""⟩]

private def regStep : St :=
  .each true "a" (.num 16)
    (.let "b" (.seen "+" [.at "b" [.var "a"], .seen "*" [.var "a", .num 3]])
      (.act .add "a" [.var "a"] (.seen "^" [.var "b", .seen "mull" [.var "a", .num 7]])))

private def swapAB (x : String) : String :=
  if x == "a" then "b" else if x == "b" then "a" else x

/-- `St.named` preserves builtin ops (`+`, `*`, `^`, `mull`), shadows `let`/`each` binders, and preserves `St.ok` -/
theorem named_preserves_builtin_and_shadow :
    regStep.ok regDecl = true ∧
    (regStep.named swapAB).ok regDecl = true ∧
    (regStep.named (fun s => "p_" ++ s)) =
      .each true "a" (.num 16)
        (.let "b" (.seen "+" [.at "p_b" [.var "a"], .seen "*" [.var "a", .num 3]])
          (.act .add "p_a" [.var "a"] (.seen "^" [.var "b", .seen "mull" [.var "a", .num 7]]))) := by
  decide +kernel

private def strungLendStep : St :=
  .lend "t" 1 (.seq (.act .flip "t" [.num 0] (.at "a" [.num 0]))
    (.seq (.act .flip "b" [.num 0] (.at "t" [.num 0]))
      (.act .flip "t" [.num 0] (.at "a" [.num 0]))))

/-- `St.extWrites` erases strung local scratch wire `t` while retaining external write `b` -/
theorem extWrites_erases_strung_lend :
    strungLendStep.extWrites regDecl = ["b"] ∧
    regDecl.wf = true ∧
    (regDecl.reg "t").ring.hasZero = true ∧
    (regDecl.reg "shifted").ring.hasZero = false := by
  decide +kernel
end regression_witnesses

/-! ### generalized 2d / strided cross-iteration independence (`St.stridedIndep`) -/

/-- arithmetic & bit-shift table semantics for 2d/strided affine lane injectivity -/
def StridedTables (t : Tables) : Prop :=
  (∀ a b : Int, t "+" [a, b] = a + b) ∧
  (∀ a b : Int, t "-" [a, b] = a - b) ∧
  (∀ a b : Int, t "*" [a, b] = a * b) ∧
  (∀ a s : Int, 0 ≤ s → t "<<" [a, s] = a * (2 ^ s.toNat : Int))

/-- extract `(stride, base)` with `stride ≠ 0` and `x`/`W`-invariant `base` such that
    `e` evaluates to `stride * x + base` under `StridedTables` -/
def Ex.laneAffine (x : String) (bound W : List String) : Ex → Option (Int × Ex)
  | .var y => if y == x then some (1, .num 0) else none
  | .seen f args =>
      match args with
      | [e1, e2] =>
          if f == "+" then
            let inv2 := apart (x :: bound) e2.names && apart W e2.reads
            let inv1 := apart (x :: bound) e1.names && apart W e1.reads
            match e1.laneAffine x bound W with
            | some (s, b1) => if inv2 then some (s, if b1.same (.num 0) then e2 else .seen "+" [b1, e2]) else none
            | none =>
                match e2.laneAffine x bound W with
                | some (s, b2) => if inv1 then some (s, if b2.same (.num 0) then e1 else .seen "+" [e1, b2]) else none
                | none => none
          else if f == "-" then
            let inv2 := apart (x :: bound) e2.names && apart W e2.reads
            let inv1 := apart (x :: bound) e1.names && apart W e1.reads
            match e1.laneAffine x bound W with
            | some (s, b1) => if inv2 then some (s, .seen "-" [b1, e2]) else none
            | none =>
                match e2.laneAffine x bound W with
                | some (s, b2) => if inv1 then some (-s, .seen "-" [e1, b2]) else none
                | none => none
          else if f == "*" then
            match e1 with
            | .num c =>
                if c == 0 then none
                else match e2.laneAffine x bound W with
                | some (s, b) => some (c * s, if b.same (.num 0) then .num 0 else .seen "*" [.num c, b])
                | none => none
            | _ =>
                match e2 with
                | .num c =>
                    if c == 0 then none
                    else match e1.laneAffine x bound W with
                    | some (s, b) => some (s * c, if b.same (.num 0) then .num 0 else .seen "*" [b, .num c])
                    | none => none
                | _ => none
          else if f == "<<" then
            match e2 with
            | .num sh =>
                if decide (0 ≤ sh) && decide (sh < 63) then
                  match e1.laneAffine x bound W with
                  | some (s, b) => some (s * (2 ^ sh.toNat : Int), if b.same (.num 0) then .num 0 else .seen "<<" [b, .num sh])
                  | none => none
                else none
            | _ => none
          else none
      | _ => none
  | _ => none

theorem apart_append_right (l m₁ m₂ : List String) :
    apart l (m₁ ++ m₂) = (apart l m₁ && apart l m₂) := by
  apply Bool.eq_iff_iff.mpr
  simp only [apart, Bool.and_eq_true, List.all_eq_true, List.contains_append, Bool.not_or]
  exact ⟨fun h => ⟨fun a ha => (h a ha).1, fun a ha => (h a ha).2⟩, fun ⟨h1, h2⟩ a ha => ⟨h1 a ha, h2 a ha⟩⟩

theorem apart_cons_names (x : String) (bound : List String) (e : Ex) (h : apart (x :: bound) e.names = true)
    (r r' : Names) (hr : ∀ y, y ∉ x :: bound → r' y = r y) (k : Int) :
    ∀ y ∈ e.names, (r'.put x k) y = r y := by
  intro y hy
  have hnot : y ∉ x :: bound := by
    intro hm
    exact apart_not h hy hm
  have hne : y ≠ x := fun q => hnot (by simp [q])
  simp only [Names.put, ite_eq_right hne]
  exact hr y hnot

theorem val_inv_same (x : String) (bound W : List String) (e : Ex)
    (hn : apart (x :: bound) e.names = true) (hrd : apart W e.reads = true)
    (r r' : Names) (t : Tables) (w w' : World) (k : Int)
    (hr : ∀ y, y ∉ x :: bound → r' y = r y) (hw : ∀ c, c ∉ W → w' c = w c) :
    e.val (r'.put x k) t w' = e.val r t w :=
  val_same r (r'.put x k) t t w w' e
    (fun c hc => hw c (fun hm => apart_not hrd hc hm))
    (apart_cons_names x bound e hn r r' hr k)
    (fun _ _ => rfl)

theorem laneAffine_spec (x : String) (bound W : List String) :
    ∀ (e : Ex) (s : Int) (b : Ex), e.laneAffine x bound W = some (s, b) →
      s ≠ 0 ∧ apart (x :: bound) b.names = true ∧ apart W b.reads = true ∧
      ∀ (r r' : Names) (t : Tables) (w w' : World) (k : Int),
        StridedTables t →
        (∀ y, y ∉ x :: bound → r' y = r y) →
        (∀ c, c ∉ W → w' c = w c) →
        e.val (r'.put x k) t w' = s * k + b.val r t w := by
  intro e
  match e with
  | .num _ | .at _ _ => intro s b h; simp [Ex.laneAffine] at h
  | .var y =>
      intro s b h
      simp only [Ex.laneAffine] at h
      split at h
      · next hy =>
          cases h
          simp only [beq_iff_eq] at hy; subst hy
          refine ⟨by omega, by simp [Ex.names, apart], by simp [Ex.reads, apart], ?_⟩
          intro r r' t w w' k _ _ _
          simp [Ex.val, Names.put]
      · cases h
  | .seen f args =>
      intro s b h
      match args with
      | [e1, e2] =>
          unfold Ex.laneAffine at h
          dsimp only at h
          by_cases hf1 : f = "+"
          · subst hf1; simp only [beq_self_eq_true, ↓reduceIte] at h
            cases h1 : e1.laneAffine x bound W with
            | some sb1 =>
                rcases sb1 with ⟨s1, b1⟩
                have ih1 := laneAffine_spec x bound W e1 s1 b1 h1
                simp only [h1] at h
                split at h
                · next hinv2 =>
                    cases h
                    simp only [Bool.and_eq_true] at hinv2
                    refine ⟨ih1.1, ?_, ?_, ?_⟩
                    · split
                      · exact hinv2.1
                      · simp only [Ex.names, namess, List.append_nil, apart_append_right, Bool.and_eq_true]
                        exact ⟨ih1.2.1, hinv2.1⟩
                    · split
                      · exact hinv2.2
                      · simp only [Ex.reads, readss, List.append_nil, apart_append_right, Bool.and_eq_true]
                        exact ⟨ih1.2.2.1, hinv2.2⟩
                    · intro r r' t w w' k ht hr hw
                      simp only [Ex.val, vals, ht.1]
                      rw [ih1.2.2.2 r r' t w w' k ht hr hw, val_inv_same x bound W e2 hinv2.1 hinv2.2 r r' t w w' k hr hw]
                      split
                      · next hz =>
                          have h0 : b1 = .num 0 := same_eq b1 (.num 0) hz
                          subst h0; simp [Ex.val]
                      · simp only [Ex.val, vals, ht.1]; omega
                · cases h
            | none =>
                simp only [h1] at h
                cases h2 : e2.laneAffine x bound W with
                | some sb2 =>
                    rcases sb2 with ⟨s2, b2⟩
                    have ih2 := laneAffine_spec x bound W e2 s2 b2 h2
                    simp only [h2] at h
                    split at h
                    · next hinv1 =>
                        cases h
                        simp only [Bool.and_eq_true] at hinv1
                        refine ⟨ih2.1, ?_, ?_, ?_⟩
                        · split
                          · exact hinv1.1
                          · simp only [Ex.names, namess, List.append_nil, apart_append_right, Bool.and_eq_true]
                            exact ⟨hinv1.1, ih2.2.1⟩
                        · split
                          · exact hinv1.2
                          · simp only [Ex.reads, readss, List.append_nil, apart_append_right, Bool.and_eq_true]
                            exact ⟨hinv1.2, ih2.2.2.1⟩
                        · intro r r' t w w' k ht hr hw
                          simp only [Ex.val, vals, ht.1]
                          rw [val_inv_same x bound W e1 hinv1.1 hinv1.2 r r' t w w' k hr hw, ih2.2.2.2 r r' t w w' k ht hr hw]
                          split
                          · next hz =>
                              have h0 : b2 = .num 0 := same_eq b2 (.num 0) hz
                              subst h0; simp [Ex.val]; omega
                          · simp only [Ex.val, vals, ht.1]; omega
                    · cases h
                | none => simp only [h2] at h; cases h
          · simp only [beq_false_of_ne hf1, Bool.false_eq_true, ↓reduceIte] at h
            by_cases hf2 : f = "-"
            · subst hf2; simp only [beq_self_eq_true, ↓reduceIte] at h
              cases h1 : e1.laneAffine x bound W with
              | some sb1 =>
                  rcases sb1 with ⟨s1, b1⟩
                  have ih1 := laneAffine_spec x bound W e1 s1 b1 h1
                  simp only [h1] at h
                  split at h
                  · next hinv2 =>
                      cases h
                      simp only [Bool.and_eq_true] at hinv2
                      refine ⟨ih1.1, ?_, ?_, ?_⟩
                      · simp only [Ex.names, namess, List.append_nil, apart_append_right, Bool.and_eq_true]
                        exact ⟨ih1.2.1, hinv2.1⟩
                      · simp only [Ex.reads, readss, List.append_nil, apart_append_right, Bool.and_eq_true]
                        exact ⟨ih1.2.2.1, hinv2.2⟩
                      · intro r r' t w w' k ht hr hw
                        simp only [Ex.val, vals, ht.2.1]
                        rw [ih1.2.2.2 r r' t w w' k ht hr hw, val_inv_same x bound W e2 hinv2.1 hinv2.2 r r' t w w' k hr hw]
                        omega
                  · cases h
              | none =>
                  simp only [h1] at h
                  cases h2 : e2.laneAffine x bound W with
                  | some sb2 =>
                      rcases sb2 with ⟨s2, b2⟩
                      have ih2 := laneAffine_spec x bound W e2 s2 b2 h2
                      simp only [h2] at h
                      split at h
                      · next hinv1 =>
                          cases h
                          simp only [Bool.and_eq_true] at hinv1
                          refine ⟨by omega, ?_, ?_, ?_⟩
                          · simp only [Ex.names, namess, List.append_nil, apart_append_right, Bool.and_eq_true]
                            exact ⟨hinv1.1, ih2.2.1⟩
                          · simp only [Ex.reads, readss, List.append_nil, apart_append_right, Bool.and_eq_true]
                            exact ⟨hinv1.2, ih2.2.2.1⟩
                          · intro r r' t w w' k ht hr hw
                            simp only [Ex.val, vals, ht.2.1]
                            rw [val_inv_same x bound W e1 hinv1.1 hinv1.2 r r' t w w' k hr hw, ih2.2.2.2 r r' t w w' k ht hr hw]
                            rw [Int.neg_mul]; omega
                      · cases h
                  | none => simp only [h2] at h; cases h
            · simp only [beq_false_of_ne hf2, Bool.false_eq_true, ↓reduceIte] at h
              by_cases hf3 : f = "*"
              · subst hf3; simp only [beq_self_eq_true, ↓reduceIte] at h
                cases h1num : e1 with
                | num c =>
                    simp only [h1num] at h
                    split at h
                    · cases h
                    · next hc =>
                        have hcne : c ≠ 0 := by simpa using hc
                        cases h2 : e2.laneAffine x bound W with
                        | some sb2 =>
                            rcases sb2 with ⟨s2, b2⟩
                            have ih2 := laneAffine_spec x bound W e2 s2 b2 h2
                            simp only [h2] at h; cases h
                            refine ⟨Int.mul_ne_zero hcne ih2.1, ?_, ?_, ?_⟩
                            · split
                              · simp [Ex.names, apart]
                              · simp only [Ex.names, namess, List.nil_append, List.append_nil]
                                exact ih2.2.1
                            · split
                              · simp [Ex.reads, apart]
                              · simp only [Ex.reads, readss, List.nil_append, List.append_nil]
                                exact ih2.2.2.1
                            · intro r r' t w w' k ht hr hw
                              simp only [Ex.val, vals, ht.2.2.1]
                              rw [ih2.2.2.2 r r' t w w' k ht hr hw]
                              split
                              · next hz =>
                                  have h0 : b2 = .num 0 := same_eq b2 (.num 0) hz
                                  subst h0; simp [Ex.val, Int.mul_assoc]
                              · simp only [Ex.val, vals, ht.2.2.1, Int.mul_add, Int.mul_assoc]
                        | none => simp only [h2] at h; cases h
                | _ =>
                    rw [← h1num]
                    have hnotnum : ∀ c, e1 ≠ .num c := by intro c hc; rw [hc] at h1num; cases h1num
                    cases e2 with
                    | num c =>
                        have h' : (if (c == 0) = true then none
                            else match e1.laneAffine x bound W with
                            | some (s, b) => some (s * c, if b.same (Ex.num 0) = true then Ex.num 0 else Ex.seen "*" [b, Ex.num c])
                            | none => none) = some (s, b) := by
                          cases h1num' : e1 <;> simp only [h1num'] at h hnotnum ⊢
                          · exact absurd rfl (hnotnum _)
                          all_goals exact h
                        split at h'
                        · cases h'
                        · next hc =>
                            have hcne : c ≠ 0 := by simpa using hc
                            cases h1 : e1.laneAffine x bound W with
                            | some sb1 =>
                                rcases sb1 with ⟨s1, b1⟩
                                have ih1 := laneAffine_spec x bound W e1 s1 b1 h1
                                simp only [h1] at h'; cases h'
                                refine ⟨Int.mul_ne_zero ih1.1 hcne, ?_, ?_, ?_⟩
                                · split
                                  · simp [Ex.names, apart]
                                  · simp only [Ex.names, namess, List.append_nil]
                                    exact ih1.2.1
                                · split
                                  · simp [Ex.reads, apart]
                                  · simp only [Ex.reads, readss, List.append_nil]
                                    exact ih1.2.2.1
                                · intro r r' t w w' k ht hr hw
                                  simp only [Ex.val, vals, ht.2.2.1]
                                  rw [ih1.2.2.2 r r' t w w' k ht hr hw]
                                  split
                                  · next hz =>
                                      have h0 : b1 = .num 0 := same_eq b1 (.num 0) hz
                                      subst h0
                                      simp only [Ex.val, Int.add_zero]
                                      rw [Int.mul_assoc, Int.mul_comm k c, ← Int.mul_assoc]
                                  · simp only [Ex.val, vals, ht.2.2.1, Int.add_mul]
                                    rw [Int.mul_assoc, Int.mul_comm k c, ← Int.mul_assoc]
                            | none => simp only [h1] at h'; cases h'
                    | _ =>
                        cases h1num' : e1 <;> simp only [h1num'] at h hnotnum
                        · exact absurd rfl (hnotnum _)
                        all_goals cases h
              · simp only [beq_false_of_ne hf3, Bool.false_eq_true, ↓reduceIte] at h
                by_cases hf4 : f = "<<"
                · subst hf4; simp only [beq_self_eq_true, ↓reduceIte] at h
                  match e2 with
                  | .num sh =>
                      dsimp only at h
                      split at h
                      · next hsh =>
                          have hsh0 : 0 ≤ sh := by
                            simp only [Bool.and_eq_true, decide_eq_true_eq] at hsh
                            exact hsh.1
                          cases h1 : e1.laneAffine x bound W with
                          | some sb1 =>
                              rcases sb1 with ⟨s1, b1⟩
                              have ih1 := laneAffine_spec x bound W e1 s1 b1 h1
                              simp only [h1] at h; cases h
                              have hpow : (2 ^ sh.toNat : Int) ≠ 0 := by
                                have hp : (0 : Int) < (2 ^ sh.toNat : Int) := by exact_mod_cast Nat.two_pow_pos sh.toNat
                                omega
                              refine ⟨Int.mul_ne_zero ih1.1 hpow, ?_, ?_, ?_⟩
                              · split
                                · simp [Ex.names, apart]
                                · simp only [Ex.names, namess, List.append_nil]
                                  exact ih1.2.1
                              · split
                                · simp [Ex.reads, apart]
                                · simp only [Ex.reads, readss, List.append_nil]
                                  exact ih1.2.2.1
                              · intro r r' t w w' k ht hr hw
                                simp only [Ex.val, vals, ht.2.2.2 _ _ hsh0]
                                rw [ih1.2.2.2 r r' t w w' k ht hr hw]
                                split
                                · next hz =>
                                    have h0 : b1 = .num 0 := same_eq b1 (.num 0) hz
                                    subst h0
                                    simp only [Ex.val, Int.add_zero]
                                    rw [Int.mul_assoc, Int.mul_comm k _, ← Int.mul_assoc]
                                · simp only [Ex.val, vals, ht.2.2.2 _ _ hsh0, Int.add_mul]
                                  rw [Int.mul_assoc, Int.mul_comm k _, ← Int.mul_assoc]
                          | none => simp only [h1] at h; cases h
                      · cases h
                  | .var _ | .at _ _ | .seen _ _ => simp at h
                · simp only [beq_false_of_ne hf4, Bool.false_eq_true, ↓reduceIte] at h
                  cases h
      | [] | [_] | _ :: _ :: _ :: _ => simp [Ex.laneAffine] at h

/-- strict lane injectivity: any affine/strided coordinate expression maps distinct iterations `k1 ≠ k2`
    to distinct integer indices -/
theorem laneAffine_inj (x : String) (bound W : List String) (e : Ex) (s : Int) (b : Ex)
    (h : e.laneAffine x bound W = some (s, b))
    (r r1 r2 : Names) (t : Tables) (ht : StridedTables t) (w w1 w2 : World)
    (hr1 : ∀ y, y ∉ x :: bound → r1 y = r y) (hr2 : ∀ y, y ∉ x :: bound → r2 y = r y)
    (hw1 : ∀ c, c ∉ W → w1 c = w c) (hw2 : ∀ c, c ∉ W → w2 c = w c)
    (k1 k2 : Int) (hne : k1 ≠ k2) :
    e.val (r1.put x k1) t w1 ≠ e.val (r2.put x k2) t w2 := by
  have sp := laneAffine_spec x bound W e s b h
  rw [sp.2.2.2 r r1 t w w1 k1 ht hr1 hw1, sp.2.2.2 r r2 t w w2 k2 ht hr2 hw2]
  intro heq
  have hm : s * k1 = s * k2 := by omega
  exact hne (Int.eq_of_mul_eq_mul_left sp.1 hm)

abbrev LaneDesc := Nat × Int × Ex

def LaneDesc.eq (d1 d2 : LaneDesc) : Bool :=
  d1.1 == d2.1 && d1.2.1 == d2.2.1 && d1.2.2.same d2.2.2

theorem laneDesc_eq_true {d1 d2 : LaneDesc} (h : LaneDesc.eq d1 d2 = true) : d1 = d2 := by
  rcases d1 with ⟨p1, s1, b1⟩; rcases d2 with ⟨p2, s2, b2⟩
  simp only [LaneDesc.eq, Bool.and_eq_true, beq_iff_eq] at h
  rw [h.1.1, h.1.2, same_eq b1 b2 h.2]

/-- locate the first coordinate `pos` in a multi-dimensional index list `i` that is strided-affine in `x` -/
def findLaneCoord (x : String) (bound W : List String) (pos : Nat) : List Ex → Option LaneDesc
  | [] => none
  | e :: es =>
      match e.laneAffine x bound W with
      | some (s, b) => some (pos, s, b)
      | none => findLaneCoord x bound W (pos + 1) es

def bindLane (a : String) (i : List Ex) (x : String) (bound W : List String)
    (acc : List (String × LaneDesc)) : Option (List (String × LaneDesc)) :=
  match findLaneCoord x bound W 0 i with
  | none => none
  | some d =>
      match acc.lookup a with
      | none => some ((a, d) :: acc)
      | some d' => if LaneDesc.eq d d' then some acc else none

/-- collect a unique 2d/strided lane descriptor `(pos, stride, base)` for every external register written by `s` -/
def St.collectLanes (D : Decl) (x : String) (bound W locals : List String)
    (acc : List (String × LaneDesc)) : St → Option (List (String × LaneDesc))
  | .skip => some acc
  | .act _ a i _ =>
      if locals.contains a then some acc else bindLane a i x bound W acc
  | .swap a i b j | .trade a i _ b j _ =>
      let s1 := if locals.contains a then some acc else bindLane a i x bound W acc
      s1.bind fun acc1 => if locals.contains b then some acc1 else bindLane b j x bound W acc1
  | .seq s u => (s.collectLanes D x bound W locals acc).bind (u.collectLanes D x bound W locals)
  | .when _ s => s.collectLanes D x bound W locals acc
  | .let y _ s | .each _ y _ s => if y == x then none else s.collectLanes D x (y :: bound) W locals acc
  | .once _ a i _ s =>
      let s1 := if locals.contains a then some acc else bindLane a i x bound W acc
      s1.bind (s.collectLanes D x bound W locals)
  | .given .. => none
  | .lend a _ s =>
      if s.preserves D a then s.collectLanes D x bound W (a :: locals) acc else none

/-- check that `i` has coordinate `pos` matching `(stride, base)` -/
def matchLaneAt (x : String) (bound W : List String) (d : LaneDesc) : List Ex → Bool
  | i =>
      match i[d.1]? with
      | some e =>
          match e.laneAffine x bound W with
          | some (s, b) => s == d.2.1 && b.same d.2.2
          | none => false
      | none => false

mutual
/-- whether every read of any written register `a ∈ W` in `e` stays strictly inside `x`'s lane `lanes[a]` -/
def Ex.stridedOnly (x : String) (bound W WB : List String) (lanes : List (String × LaneDesc)) : Ex → Bool
  | .num _ | .var _ => true
  | .at a i => stridedOnlys x bound W WB lanes i &&
      (!W.contains a || match lanes.lookup a with
        | some d => matchLaneAt x bound WB d i
        | none => false)
  | .seen _ i => stridedOnlys x bound W WB lanes i
def stridedOnlys (x : String) (bound W WB : List String) (lanes : List (String × LaneDesc)) : List Ex → Bool
  | [] => true
  | e :: l => e.stridedOnly x bound W WB lanes && stridedOnlys x bound W WB lanes l
end

/-- whether every read and write in `s` confines all written registers `W` to `x`'s strided lane `lanes` -/
def St.stridedConfined (D : Decl) (x : String) (bound W WB : List String) (lanes : List (String × LaneDesc)) : St → Bool
  | .skip => true
  | .act _ a i e =>
      (!W.contains a || match lanes.lookup a with | some d => matchLaneAt x bound WB d i | none => false) &&
      stridedOnlys x bound W WB lanes i && e.stridedOnly x bound W WB lanes
  | .swap a i b j =>
      (!W.contains a || match lanes.lookup a with | some d => matchLaneAt x bound WB d i | none => false) &&
      (!W.contains b || match lanes.lookup b with | some d => matchLaneAt x bound WB d j | none => false) &&
      stridedOnlys x bound W WB lanes i && stridedOnlys x bound W WB lanes j
  | .trade a i m b j n =>
      (!W.contains a || match lanes.lookup a with | some d => matchLaneAt x bound WB d i | none => false) &&
      (!W.contains b || match lanes.lookup b with | some d => matchLaneAt x bound WB d j | none => false) &&
      stridedOnlys x bound W WB lanes i && stridedOnlys x bound W WB lanes j &&
      m.stridedOnly x bound W WB lanes && n.stridedOnly x bound W WB lanes
  | .seq s u => s.stridedConfined D x bound W WB lanes && u.stridedConfined D x bound W WB lanes
  | .when c s => c.stridedOnly x bound W WB lanes && s.stridedConfined D x bound W WB lanes
  | .let y e s => y != x && e.stridedOnly x bound W WB lanes && s.stridedConfined D x (y :: bound) W WB lanes
  | .each _ y n s => y != x && n.stridedOnly x bound W WB lanes && s.stridedConfined D x (y :: bound) W WB lanes
  | .once _ a i c s =>
      let clkOk := match (D.reg a).clock with
        | none => true
        | some (_, ce) => apart WB ce.reads
      let aOk := !W.contains a || match lanes.lookup a with | some d => matchLaneAt x bound WB d i | none => false
      clkOk && aOk && stridedOnlys x bound W WB lanes i && c.stridedOnly x bound W WB lanes && s.stridedConfined D x bound W WB lanes
  | .given .. => false
  | .lend a _ s => s.preserves D a && s.stridedConfined D x bound W WB lanes

def St.lendNames : St → List String
  | .skip | .act .. | .swap .. | .trade .. => []
  | .seq s t => s.lendNames ++ t.lendNames
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s => s.lendNames
  | .lend a _ s => a :: s.lendNames

/-- generalized 2d / strided / bit-shifted cross-iteration independence certificate for `each u x n { s }`.
    certifies `1D` strided (`a * x + b`, `(x << k) + b`, `N - 1 - x`), `2D`/`nD` multi-index inner & outer loops
    (`grid[y, x]`), and loop-local strung `borrow` wires with zero false positives -/
def St.stridedIndep (D : Decl) (x : String) (s : St) : Bool :=
  let W := s.extWrites D
  let B := s.lendNames
  let WB := W ++ B
  if W.any fun a => B.contains a then false
  else match s.collectLanes D x [] WB [] [] with
  | none => false
  | some lanes =>
      (lanes.all fun p => p.2.2.1 != 0) &&
      (W.all fun a => (lanes.lookup a).isSome) &&
      s.stridedConfined D x [] W WB lanes

/-- whether cell `(a, p)` lies in iteration `k`'s exclusive strided lane slice -/
def InLane (lanes : List (String × LaneDesc)) (r : Names) (t : Tables) (w0 : World) (k : Int) (a : String) (p : List Int) : Prop :=
  match lanes.lookup a with
  | some (pos, stride, base) => p[pos]? = some (stride * k + base.val r t w0)
  | none => False

theorem lookup_mem_snd {α : Type} {l : List (String × α)} {a : String} {v : α}
    (h : l.lookup a = some v) : (a, v) ∈ l := by
  induction l with
  | nil => simp [List.lookup] at h
  | cons hd tl ih =>
      rcases hd with ⟨k, u⟩
      simp only [List.lookup] at h
      split at h
      · next hk =>
          cases h
          simp only [beq_iff_eq] at hk; subst hk
          exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (ih h)

theorem inLane_disjoint (lanes : List (String × LaneDesc)) (hsnz : lanes.all (fun p => p.2.2.1 != 0) = true)
    (r : Names) (t : Tables) (w0 : World) (k1 k2 : Int) (hne : k1 ≠ k2) (a : String) (p : List Int) :
    InLane lanes r t w0 k1 a p → ¬ InLane lanes r t w0 k2 a p := by
  intro h1 h2
  unfold InLane at h1 h2
  cases hl : lanes.lookup a with
  | none => simp [hl] at h1
  | some d =>
      rcases d with ⟨pos, stride, base⟩
      simp only [hl] at h1 h2
      have hmem := lookup_mem_snd hl
      have hnz : stride ≠ 0 := by
        have := List.all_eq_true.mp hsnz (a, (pos, stride, base)) hmem
        simpa using this
      rw [h1] at h2
      injection h2 with heq
      have hm : stride * k1 = stride * k2 := by omega
      exact hne (Int.eq_of_mul_eq_mul_left hnz hm)

theorem vals_getElem?_map (r : Names) (t : Tables) (w : World) (i : List Ex) (pos : Nat) (e : Ex)
    (h : i[pos]? = some e) : (vals r t w i)[pos]? = some (e.val r t w) := by
  induction i generalizing pos with
  | nil => simp at h
  | cons hd tl ih =>
      cases pos with
      | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at h; subst h; rfl
      | succ p => simp only [List.getElem?_cons_succ] at h; exact ih p h

theorem matchLaneAt_inLane (x : String) (bound WB : List String) (lanes : List (String × LaneDesc))
    (a : String) (d : LaneDesc) (hl : lanes.lookup a = some d) (i : List Ex)
    (hm : matchLaneAt x bound WB d i = true)
    (r r' : Names) (t : Tables) (ht : StridedTables t) (w0 w : World) (k : Int)
    (hr : ∀ y, y ∉ x :: bound → r' y = r y) (hw : ∀ c, c ∉ WB → w c = w0 c) :
    InLane lanes r t w0 k a (vals (r'.put x k) t w i) := by
  rcases d with ⟨pos, stride, base⟩
  simp only [matchLaneAt] at hm
  cases hi : i[pos]? with
  | none => simp [hi] at hm
  | some e =>
      simp only [hi] at hm
      cases ha : e.laneAffine x bound WB with
      | none => simp [ha] at hm
      | some sb =>
          rcases sb with ⟨s', b'⟩
          simp only [ha, Bool.and_eq_true, beq_iff_eq] at hm
          have hs : s' = stride := hm.1
          have hb : b' = base := same_eq b' base hm.2
          subst hs; subst hb
          simp only [InLane, hl]
          rw [vals_getElem?_map _ _ _ i pos e hi]
          have sp := laneAffine_spec x bound WB e s' b' ha
          rw [sp.2.2.2 r r' t w0 w k ht hr hw]

theorem strided_writes_only_lane (D : Decl) (L : Looks) (x : String) (W B : List String)
    (lanes : List (String × LaneDesc)) (t : Tables) (ht : StridedTables t)
    (r : Names) (w0 : World) (k : Int) :
    ∀ (s : St) (bound locals : List String) (r' : Names) (w : World),
      s.ok D = true →
      (∀ c ∈ s.extWrites D, c ∈ W ∨ c ∈ locals) →
      (∀ c ∈ locals, c ∈ B) →
      (∀ c ∈ s.lendNames, c ∈ B) →
      s.stridedConfined D x bound W (W ++ B) lanes = true →
      (∀ y, y ∉ x :: bound → r' y = r y) →
      (∀ c, c ∉ W ++ B → w c = w0 c) →
      D.fits w →
      s.sound D L (r'.put x k) t w →
      ∀ a p, a ∉ locals → ¬ InLane lanes r t w0 k a p → s.run D L (r'.put x k) t w a p = w a p := by
  intro s
  induction s with
  | skip => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _; rfl
  | act o b i e =>
      intro bound locals r' w _ hsub _ _ hconf hr hw _ _ a p haloc hnot
      simp only [St.stridedConfined, Bool.and_eq_true] at hconf
      simp only [St.run]
      by_cases hab : a = b
      · subst hab
        have haW : a ∈ W := (hsub a (by simp [St.extWrites])).resolve_right haloc
        have hbl : (match lanes.lookup a with | some d => matchLaneAt x bound (W ++ B) d i | none => false) = true := by
          have := hconf.1.1
          simp only [Bool.or_eq_true] at this
          exact this.resolve_left (by simp [haW])
        cases hl : lanes.lookup a with
        | none => simp [hl] at hbl
        | some d =>
            rw [hl] at hbl
            have hin := matchLaneAt_inLane x bound (W ++ B) lanes a d hl i hbl r r' t ht w0 w k hr hw
            rw [put_near _ _ _ _ _ (fun q => hnot (by rw [q]; exact hin))]
      · rw [put_other _ _ _ _ _ hab]
  | swap b i c j =>
      intro bound locals r' w _ hsub _ _ hconf hr hw _ _ a p haloc hnot
      simp only [St.stridedConfined, Bool.and_eq_true, Bool.or_eq_true] at hconf
      have hput : ∀ (u : World) (reg : String) (idx : List Ex) (val : Int) (hmem : reg ∈ W ∨ reg ∈ locals)
          (hmatch : (!W.contains reg) = true ∨ (match lanes.lookup reg with | some d => matchLaneAt x bound (W ++ B) d idx | none => false) = true),
          (u.put reg (vals (r'.put x k) t w idx) val) a p = u a p := by
        intro u reg idx val hmem hmatch
        by_cases hEq : a = reg
        · subst hEq
          have haW : a ∈ W := hmem.resolve_right haloc
          have hbl := hmatch.resolve_left (by simp [haW])
          cases hl : lanes.lookup a with
          | none => simp [hl] at hbl
          | some d =>
              rw [hl] at hbl
              have hin := matchLaneAt_inLane x bound (W ++ B) lanes a d hl idx hbl r r' t ht w0 w k hr hw
              rw [put_near _ _ _ _ _ (fun q => hnot (by rw [q]; exact hin))]
        · rw [put_other _ _ _ _ _ hEq]
      simp only [St.run]
      rw [hput _ c j _ (hsub c (by simp [St.extWrites])) hconf.1.1.2,
          hput _ b i _ (hsub b (by simp [St.extWrites])) hconf.1.1.1]
  | trade b i m c j n =>
      intro bound locals r' w _ hsub _ _ hconf hr hw _ _ a p haloc hnot
      simp only [St.stridedConfined, Bool.and_eq_true, Bool.or_eq_true] at hconf
      have hput : ∀ (u : World) (reg : String) (idx : List Ex) (val : Int) (hmem : reg ∈ W ∨ reg ∈ locals)
          (hmatch : (!W.contains reg) = true ∨ (match lanes.lookup reg with | some d => matchLaneAt x bound (W ++ B) d idx | none => false) = true),
          (u.put reg (vals (r'.put x k) t w idx) val) a p = u a p := by
        intro u reg idx val hmem hmatch
        by_cases hEq : a = reg
        · subst hEq
          have haW : a ∈ W := hmem.resolve_right haloc
          have hbl := hmatch.resolve_left (by simp [haW])
          cases hl : lanes.lookup a with
          | none => simp [hl] at hbl
          | some d =>
              rw [hl] at hbl
              have hin := matchLaneAt_inLane x bound (W ++ B) lanes a d hl idx hbl r r' t ht w0 w k hr hw
              rw [put_near _ _ _ _ _ (fun q => hnot (by rw [q]; exact hin))]
        · rw [put_other _ _ _ _ _ hEq]
      simp only [St.run]
      rw [hput _ c j _ (hsub c (by simp [St.extWrites])) hconf.1.1.1.1.2,
          hput _ b i _ (hsub b (by simp [St.extWrites])) hconf.1.1.1.1.1]
  | seq s u hs hu =>
      intro bound locals r' w ok hsub hloc hln hconf hr hw fits snd
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true] at ok hconf
      have hsubS : ∀ c ∈ s.extWrites D, c ∈ W ∨ c ∈ locals := fun c mc => hsub c (by simp [St.extWrites, mc])
      have hsubU : ∀ c ∈ u.extWrites D, c ∈ W ∨ c ∈ locals := fun c mc => hsub c (by simp [St.extWrites, mc])
      have hlnS : ∀ c ∈ s.lendNames, c ∈ B := fun c mc => hln c (by simp [St.lendNames, mc])
      have hlnU : ∀ c ∈ u.lendNames, c ∈ B := fun c mc => hln c (by simp [St.lendNames, mc])
      have hw1 : ∀ c, c ∉ W ++ B → s.run D L (r'.put x k) t w c = w0 c := fun c hc => by
        have hnotS : c ∉ s.extWrites D := fun m => by
          rcases hsubS c m with hW | hL
          · exact hc (List.mem_append_left B hW)
          · exact hc (List.mem_append_right W (hloc c hL))
        rw [run_keeps_ext D L c s ok.1 hnotS _ t w fits snd.1, hw c hc]
      intro a p haloc hnot
      simp only [St.run]
      rw [hu bound locals r' _ ok.2 hsubU hloc hlnU hconf.2 hr hw1 (run_fits D L s ok.1 _ t w fits snd.1) snd.2 a p haloc hnot,
          hs bound locals r' w ok.1 hsubS hloc hlnS hconf.1 hr hw fits snd.1 a p haloc hnot]
  | when c s hs =>
      intro bound locals r' w ok hsub hloc hln hconf hr hw fits snd a p haloc hnot
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true] at ok hconf
      simp only [St.run]
      split
      · next hc => exact hs bound locals r' w ok.1 hsub hloc hln hconf.2 hr hw fits (snd hc) a p haloc hnot
      · rfl
  | «let» y e s hs =>
      intro bound locals r' w ok hsub hloc hln hconf hr hw fits snd a p haloc hnot
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok hconf
      have hyx : y ≠ x := hconf.1.1
      have hput : (r'.put x k).put y (e.val (r'.put x k) t w) = (r'.put y (e.val (r'.put x k) t w)).put x k := by
        funext z
        by_cases hzx : z = x
        · subst hzx; simp [Names.put, Ne.symm hyx]
        · by_cases hzy : z = y
          · subst hzy; simp [Names.put, hzx]
          · simp [Names.put, hzx, hzy]
      have hr' : ∀ z, z ∉ x :: y :: bound → (r'.put y (e.val (r'.put x k) t w)) z = r z := by
        intro z hz
        simp only [List.mem_cons, not_or] at hz
        simp only [Names.put, ite_eq_right hz.2.1]
        exact hr z (by simp [hz.1, hz.2.2])
      simp only [St.sound] at snd
      simp only [St.run, hput]
      rw [hput] at snd
      exact hs (y :: bound) locals _ w ok.1 hsub hloc hln hconf.2 hr' hw fits snd a p haloc hnot
  | each u y n s hs =>
      intro bound locals r' w ok hsub hloc hln hconf hr hw fits snd a p haloc hnot
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok hconf
      have hyx : y ≠ x := hconf.1.1
      have hkeep :
          (∀ c, c ∉ W ++ B → rounds (fun j v => s.run D L ((r'.put x k).put y j) t v) u (n.val (r'.put x k) t w).toNat w c = w0 c) ∧
          D.fits (rounds (fun j v => s.run D L ((r'.put x k).put y j) t v) u (n.val (r'.put x k) t w).toNat w) ∧
          rounds (fun j v => s.run D L ((r'.put x k).put y j) t v) u (n.val (r'.put x k) t w).toNat w a p = w a p :=
        rounds_keep' (P := fun v => (∀ c, c ∉ W ++ B → v c = w0 c) ∧ D.fits v ∧ v a p = w a p) _ (fun j v q ⟨hwv, fv, hv⟩ => by
          have hput : (r'.put x k).put y j = (r'.put y j).put x k := by
            funext z
            by_cases hzx : z = x
            · subst hzx; simp [Names.put, Ne.symm hyx]
            · by_cases hzy : z = y
              · subst hzy; simp [Names.put, hzx]
              · simp [Names.put, hzx, hzy]
          have hr' : ∀ z, z ∉ x :: y :: bound → (r'.put y j) z = r z := by
            intro z hz
            simp only [List.mem_cons, not_or] at hz
            simp only [Names.put, ite_eq_right hz.2.1]
            exact hr z (by simp [hz.1, hz.2.2])
          refine ⟨fun c hc => by
                    have hnotS : c ∉ s.extWrites D := fun m => by
                      rcases hsub c m with hW | hL
                      · exact hc (List.mem_append_left B hW)
                      · exact hc (List.mem_append_right W (hloc c hL))
                    rw [run_keeps_ext D L c s ok.1 hnotS _ t v fv q, hwv c hc],
                  run_fits D L s ok.1 _ t v fv q, ?_⟩
          rw [hput] at q ⊢
          rw [hs (y :: bound) locals (r'.put y j) v ok.1 hsub hloc hln hconf.2 hr' hwv fv q a p haloc hnot, hv])
          u (n.val (r'.put x k) t w).toNat w snd ⟨hw, fits, rfl⟩
      exact hkeep.2.2
  | once o b i c s hs =>
      intro bound locals r' w ok hsub hloc hln hconf hr hw fits snd a p haloc hnot
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true] at ok hconf
      have hbM : b ∈ W ∨ b ∈ locals := hsub b (by simp [St.extWrites])
      have hsubS : ∀ d ∈ s.extWrites D, d ∈ W ∨ d ∈ locals := fun d md => hsub d (by simp [St.extWrites, md])
      have hputB : ∀ (u : World) (val : Int), (u.put b (vals (r'.put x k) t w i) val) a p = u a p := by
        intro u val
        by_cases hab : a = b
        · subst hab
          have haW : a ∈ W := hbM.resolve_right haloc
          have hbl : (match lanes.lookup a with | some d => matchLaneAt x bound (W ++ B) d i | none => false) = true := by
            have := hconf.1.1.1.2
            simp only [Bool.or_eq_true] at this
            exact this.resolve_left (by simp [haW])
          cases hl : lanes.lookup a with
          | none => simp [hl] at hbl
          | some d =>
              rw [hl] at hbl
              have hin := matchLaneAt_inLane x bound (W ++ B) lanes a d hl i hbl r r' t ht w0 w k hr hw
              rw [put_near _ _ _ _ _ (fun q => hnot (by rw [q]; exact hin))]
        · rw [put_other _ _ _ _ _ hab]
      cases o with
      | true =>
          obtain ⟨_, _, hfit, hsnd⟩ := snd
          simp only [St.run]
          split
          · next hcond =>
              have hw' : ∀ e, e ∉ W ++ B → (w.put b (vals (r'.put x k) t w i) (D.now (r'.put x k) t w b (vals (r'.put x k) t w i))) e = w0 e := by
                intro e he
                have heb : e ≠ b := fun q => by
                  subst q
                  rcases hbM with hW | hL
                  · exact he (List.mem_append_left B hW)
                  · exact he (List.mem_append_right W (hloc e hL))
                rw [put_other _ _ _ _ _ heb, hw e he]
              rw [hs bound locals r' _ ok.1.1.1.1 hsubS hloc hln hconf.2 hr hw' (put_fits D w b _ _ fits hfit) (hsnd hcond) a p haloc hnot, hputB]
          · rfl
      | false =>
          obtain ⟨_, _, hsnd, _⟩ := snd
          simp only [St.run]
          split
          · next hcond =>
              rw [hputB, hs bound locals r' w ok.1.1.1.1 hsubS hloc hln hconf.2 hr hw fits (hsnd hcond).1 a p haloc hnot]
          · rfl
  | given _ _ _ _ _ _ => intro _ _ _ _ _ _ _ _ hconf; simp [St.stridedConfined] at hconf
  | lend b _ s hs =>
      intro bound locals r' w ok hsub hloc hln hconf hr hw fits snd a p haloc hnot
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true] at ok hconf
      simp only [St.run]
      by_cases hab : a = b
      · subst hab; rw [preserves_keeps D L a s ok hconf.1 _ t w fits snd.2.1]
      · have hsubS : ∀ c ∈ s.extWrites D, c ∈ W ∨ c ∈ b :: locals := by
          intro c hc
          by_cases hcb : c = b
          · exact Or.inr (by simp [hcb])
          · rcases hsub c (by simp [St.extWrites, hconf.1, hc, hcb]) with hW | hL
            · exact Or.inl hW
            · exact Or.inr (by simp [hL])
        have hlocS : ∀ c ∈ b :: locals, c ∈ B := by
          intro c hc
          rcases List.mem_cons.mp hc with rfl | hc'
          · exact hln c (by simp [St.lendNames])
          · exact hloc c hc'
        have hlnS : ∀ c ∈ s.lendNames, c ∈ B := fun c mc => hln c (by simp [St.lendNames, mc])
        exact hs bound (b :: locals) r' w ok hsubS hlocS hlnS hconf.2 hr hw fits snd.2.1 a p (by simp [hab, haloc]) hnot

/-- lane-agreement relation: `w1` and `w2` agree on all read-only/local cells outside `W` and on iteration `k`'s lane of `W` -/
def LaneAgree (W : List String) (lanes : List (String × LaneDesc)) (r : Names) (t : Tables) (w0 : World) (k : Int)
    (w1 w2 : World) : Prop :=
  ∀ a p, (a ∉ W ∨ InLane lanes r t w0 k a p) → w1 a p = w2 a p

mutual
theorem ex_stridedOnly_agree (x : String) (bound W B : List String) (lanes : List (String × LaneDesc))
    (r r' : Names) (t : Tables) (ht : StridedTables t) (w0 w1 w2 : World) (k : Int)
    (hr : ∀ y, y ∉ x :: bound → r' y = r y)
    (hw1 : ∀ c, c ∉ W ++ B → w1 c = w0 c)
    (hagree : LaneAgree W lanes r t w0 k w1 w2) :
    (e : Ex) → e.stridedOnly x bound W (W ++ B) lanes = true →
      e.val (r'.put x k) t w1 = e.val (r'.put x k) t w2
  | .num _, _ | .var _, _ => rfl
  | .at a i, h => by
      simp only [Ex.stridedOnly, Bool.and_eq_true, Bool.or_eq_true] at h
      simp only [Ex.val]
      rw [ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree i h.1]
      by_cases haW : a ∈ W
      · have hm := h.2.resolve_left (by simp [haW])
        cases hl : lanes.lookup a with
        | none => simp [hl] at hm
        | some d =>
            rw [hl] at hm
            have hin := matchLaneAt_inLane x bound (W ++ B) lanes a d hl i hm r r' t ht w0 w1 k hr hw1
            rw [ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree i h.1] at hin
            exact hagree a _ (Or.inr hin)
      · exact hagree a _ (Or.inl haW)
  | .seen f i, h => by
      simp only [Ex.stridedOnly] at h
      simp only [Ex.val]
      rw [ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree i h]
theorem ex_stridedOnlys_agree (x : String) (bound W B : List String) (lanes : List (String × LaneDesc))
    (r r' : Names) (t : Tables) (ht : StridedTables t) (w0 w1 w2 : World) (k : Int)
    (hr : ∀ y, y ∉ x :: bound → r' y = r y)
    (hw1 : ∀ c, c ∉ W ++ B → w1 c = w0 c)
    (hagree : LaneAgree W lanes r t w0 k w1 w2) :
    (l : List Ex) → stridedOnlys x bound W (W ++ B) lanes l = true →
      vals (r'.put x k) t w1 l = vals (r'.put x k) t w2 l
  | [], _ => rfl
  | e :: l, h => by
      simp only [stridedOnlys, Bool.and_eq_true] at h
      simp only [vals]
      rw [ex_stridedOnly_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree e h.1,
          ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree l h.2]
end

theorem put_laneAgree (W : List String) (lanes : List (String × LaneDesc)) (r : Names) (t : Tables) (w0 : World) (k : Int)
    (w1 w2 : World) (b : String) (p : List Int) (v : Int) (h : LaneAgree W lanes r t w0 k w1 w2) :
    LaneAgree W lanes r t w0 k (w1.put b p v) (w2.put b p v) := by
  intro a q hq
  by_cases hab : a = b
  · subst hab
    by_cases hqp : q = p
    · subst hqp; simp [World.put]
    · rw [put_near _ _ _ _ _ hqp, put_near _ _ _ _ _ hqp]; exact h a q hq
  · rw [put_other _ _ _ _ _ hab, put_other _ _ _ _ _ hab]; exact h a q hq

theorem strided_reads_only_lane (D : Decl) (L : Looks) (x : String) (W B : List String)
    (lanes : List (String × LaneDesc)) (t : Tables) (ht : StridedTables t)
    (r : Names) (w0 : World) (k : Int) :
    ∀ (s : St) (bound locals : List String) (r' : Names) (w1 w2 : World),
      s.ok D = true →
      (∀ c ∈ s.extWrites D, c ∈ W ∨ c ∈ locals) →
      (∀ c ∈ locals, c ∈ B) →
      (∀ c ∈ s.lendNames, c ∈ B) →
      s.stridedConfined D x bound W (W ++ B) lanes = true →
      (∀ y, y ∉ x :: bound → r' y = r y) →
      (∀ c, c ∉ W ++ B → w1 c = w0 c) →
      D.fits w1 →
      s.sound D L (r'.put x k) t w1 →
      LaneAgree W lanes r t w0 k w1 w2 →
      LaneAgree W lanes r t w0 k (s.run D L (r'.put x k) t w1) (s.run D L (r'.put x k) t w2) := by
  intro s
  induction s with
  | skip => intro _ _ _ _ _ _ _ _ _ _ _ _ _ _ hagree; exact hagree
  | act o b i e =>
      intro bound locals r' w1 w2 _ _ _ _ hconf hr hw1 _ _ hagree
      simp only [St.stridedConfined, Bool.and_eq_true] at hconf
      have hi := ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree i hconf.1.2
      have he := ex_stridedOnly_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree e hconf.2
      have hwb : w1 b (vals (r'.put x k) t w1 i) = w2 b (vals (r'.put x k) t w1 i) := by
        by_cases hbW : b ∈ W
        · have hm : (match lanes.lookup b with | some d => matchLaneAt x bound (W ++ B) d i | none => false) = true := by
            have := hconf.1.1; simp only [Bool.or_eq_true] at this; exact this.resolve_left (by simp [hbW])
          cases hl : lanes.lookup b with
          | none => simp [hl] at hm
          | some d =>
              rw [hl] at hm
              exact hagree b _ (Or.inr (matchLaneAt_inLane x bound (W ++ B) lanes b d hl i hm r r' t ht w0 w1 k hr hw1))
        · exact hagree b _ (Or.inl hbW)
      simp only [St.run, ← hi, he, hwb]
      exact put_laneAgree W lanes r t w0 k w1 w2 b _ _ hagree
  | swap b i c j =>
      intro bound locals r' w1 w2 _ _ _ _ hconf hr hw1 _ _ hagree
      simp only [St.stridedConfined, Bool.and_eq_true] at hconf
      have hi := ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree i hconf.1.2
      have hj := ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree j hconf.2
      have hcell : ∀ (reg : String) (idx : List Ex)
          (hcond : (!W.contains reg || match lanes.lookup reg with | some d => matchLaneAt x bound (W ++ B) d idx | none => false) = true),
          w1 reg (vals (r'.put x k) t w1 idx) = w2 reg (vals (r'.put x k) t w1 idx) := by
        intro reg idx hcond
        by_cases hW : reg ∈ W
        · simp only [Bool.or_eq_true] at hcond
          have hm := hcond.resolve_left (by simp [hW])
          cases hl : lanes.lookup reg with
          | none => simp [hl] at hm
          | some d =>
              rw [hl] at hm
              exact hagree reg _ (Or.inr (matchLaneAt_inLane x bound (W ++ B) lanes reg d hl idx hm r r' t ht w0 w1 k hr hw1))
        · exact hagree reg _ (Or.inl hW)
      have hwb := hcell b i hconf.1.1.1
      have hwc := hcell c j hconf.1.1.2
      simp only [St.run, ← hi, ← hj, hwb, hwc]
      exact put_laneAgree W lanes r t w0 k _ _ c _ _ (put_laneAgree W lanes r t w0 k w1 w2 b _ _ hagree)
  | trade b i m c j n =>
      intro bound locals r' w1 w2 _ _ _ _ hconf hr hw1 _ _ hagree
      simp only [St.stridedConfined, Bool.and_eq_true] at hconf
      have hi := ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree i hconf.1.1.1.2
      have hj := ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree j hconf.1.1.2
      have hm := ex_stridedOnly_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree m hconf.1.2
      have hn := ex_stridedOnly_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree n hconf.2
      have hcell : ∀ (reg : String) (idx : List Ex)
          (hcond : (!W.contains reg || match lanes.lookup reg with | some d => matchLaneAt x bound (W ++ B) d idx | none => false) = true),
          w1 reg (vals (r'.put x k) t w1 idx) = w2 reg (vals (r'.put x k) t w1 idx) := by
        intro reg idx hcond
        by_cases hW : reg ∈ W
        · simp only [Bool.or_eq_true] at hcond
          have hmt := hcond.resolve_left (by simp [hW])
          cases hl : lanes.lookup reg with
          | none => simp [hl] at hmt
          | some d =>
              rw [hl] at hmt
              exact hagree reg _ (Or.inr (matchLaneAt_inLane x bound (W ++ B) lanes reg d hl idx hmt r r' t ht w0 w1 k hr hw1))
        · exact hagree reg _ (Or.inl hW)
      have hwb := hcell b i hconf.1.1.1.1.1
      have hwc := hcell c j hconf.1.1.1.1.2
      simp only [St.run, ← hi, ← hj, hm, hn, hwb, hwc]
      exact put_laneAgree W lanes r t w0 k _ _ c _ _ (put_laneAgree W lanes r t w0 k w1 w2 b _ _ hagree)
  | seq s u hs hu =>
      intro bound locals r' w1 w2 ok hsub hloc hln hconf hr hw1 fits snd hagree
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true] at ok hconf
      have hsubS : ∀ c ∈ s.extWrites D, c ∈ W ∨ c ∈ locals := fun c mc => hsub c (by simp [St.extWrites, mc])
      have hsubU : ∀ c ∈ u.extWrites D, c ∈ W ∨ c ∈ locals := fun c mc => hsub c (by simp [St.extWrites, mc])
      have hlnS : ∀ c ∈ s.lendNames, c ∈ B := fun c mc => hln c (by simp [St.lendNames, mc])
      have hlnU : ∀ c ∈ u.lendNames, c ∈ B := fun c mc => hln c (by simp [St.lendNames, mc])
      have hw1' : ∀ c, c ∉ W ++ B → s.run D L (r'.put x k) t w1 c = w0 c := fun c hc => by
        have hnotS : c ∉ s.extWrites D := fun m => by
          rcases hsubS c m with hW | hL
          · exact hc (List.mem_append_left B hW)
          · exact hc (List.mem_append_right W (hloc c hL))
        rw [run_keeps_ext D L c s ok.1 hnotS _ t w1 fits snd.1, hw1 c hc]
      simp only [St.run]
      exact hu bound locals r' _ _ ok.2 hsubU hloc hlnU hconf.2 hr hw1' (run_fits D L s ok.1 _ t w1 fits snd.1) snd.2
        (hs bound locals r' w1 w2 ok.1 hsubS hloc hlnS hconf.1 hr hw1 fits snd.1 hagree)
  | when c s hs =>
      intro bound locals r' w1 w2 ok hsub hloc hln hconf hr hw1 fits snd hagree
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true] at ok hconf
      have hc := ex_stridedOnly_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree c hconf.1
      simp only [St.run, hc]
      split
      · next hcond => exact hs bound locals r' w1 w2 ok.1 hsub hloc hln hconf.2 hr hw1 fits (snd (hc ▸ hcond)) hagree
      · exact hagree
  | «let» y e s hs =>
      intro bound locals r' w1 w2 ok hsub hloc hln hconf hr hw1 fits snd hagree
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok hconf
      have hyx : y ≠ x := hconf.1.1
      have he := ex_stridedOnly_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree e hconf.1.2
      have hput : (r'.put x k).put y (e.val (r'.put x k) t w1) = (r'.put y (e.val (r'.put x k) t w1)).put x k := by
        funext z
        by_cases hzx : z = x
        · subst hzx; simp [Names.put, Ne.symm hyx]
        · by_cases hzy : z = y
          · subst hzy; simp [Names.put, hzx]
          · simp [Names.put, hzx, hzy]
      have hr' : ∀ z, z ∉ x :: y :: bound → (r'.put y (e.val (r'.put x k) t w1)) z = r z := by
        intro z hz
        simp only [List.mem_cons, not_or] at hz
        simp only [Names.put, ite_eq_right hz.2.1]
        exact hr z (by simp [hz.1, hz.2.2])
      simp only [St.sound] at snd
      simp only [St.run, ← he, hput]
      rw [hput] at snd
      exact hs (y :: bound) locals _ w1 w2 ok.1 hsub hloc hln hconf.2 hr' hw1 fits snd hagree
  | each u y n s hs =>
      intro bound locals r' w1 w2 ok hsub hloc hln hconf hr hw1 fits snd hagree
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true, bne_iff_ne, ne_eq] at ok hconf
      have hyx : y ≠ x := hconf.1.1
      have hn := ex_stridedOnly_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree n hconf.1.2
      simp only [St.run, ← hn]
      have hstep : ∀ (j : Int) (v1 v2 : World),
          (∀ c, c ∉ W ++ B → v1 c = w0 c) → D.fits v1 → s.sound D L ((r'.put x k).put y j) t v1 →
          LaneAgree W lanes r t w0 k v1 v2 →
          (∀ c, c ∉ W ++ B → s.run D L ((r'.put x k).put y j) t v1 c = w0 c) ∧
          D.fits (s.run D L ((r'.put x k).put y j) t v1) ∧
          LaneAgree W lanes r t w0 k (s.run D L ((r'.put x k).put y j) t v1) (s.run D L ((r'.put x k).put y j) t v2) := by
        intro j v1 v2 hwv fv q hag
        have hput : (r'.put x k).put y j = (r'.put y j).put x k := by
          funext z
          by_cases hzx : z = x
          · subst hzx; simp [Names.put, Ne.symm hyx]
          · by_cases hzy : z = y
            · subst hzy; simp [Names.put, hzx]
            · simp [Names.put, hzx, hzy]
        have hr' : ∀ z, z ∉ x :: y :: bound → (r'.put y j) z = r z := by
          intro z hz
          simp only [List.mem_cons, not_or] at hz
          simp only [Names.put, ite_eq_right hz.2.1]
          exact hr z (by simp [hz.1, hz.2.2])
        refine ⟨fun c hc => by
                  have hnotS : c ∉ s.extWrites D := fun m => by
                    rcases hsub c m with hW | hL
                    · exact hc (List.mem_append_left B hW)
                    · exact hc (List.mem_append_right W (hloc c hL))
                  rw [run_keeps_ext D L c s ok.1 hnotS _ t v1 fv q, hwv c hc],
                run_fits D L s ok.1 _ t v1 fv q, ?_⟩
        rw [hput] at q ⊢
        exact hs (y :: bound) locals (r'.put y j) v1 v2 ok.1 hsub hloc hln hconf.2 hr' hwv fv q hag
      have hrounds : ∀ (m : Nat) (v1 v2 : World),
          (∀ c, c ∉ W ++ B → v1 c = w0 c) → D.fits v1 →
          all_rounds (fun j v => s.sound D L ((r'.put x k).put y j) t v) (fun j v => s.run D L ((r'.put x k).put y j) t v) u m v1 →
          LaneAgree W lanes r t w0 k v1 v2 →
          (∀ c, c ∉ W ++ B → rounds (fun j v => s.run D L ((r'.put x k).put y j) t v) u m v1 c = w0 c) ∧
          D.fits (rounds (fun j v => s.run D L ((r'.put x k).put y j) t v) u m v1) ∧
          LaneAgree W lanes r t w0 k
            (rounds (fun j v => s.run D L ((r'.put x k).put y j) t v) u m v1)
            (rounds (fun j v => s.run D L ((r'.put x k).put y j) t v) u m v2) := by
        intro m
        cases u with
        | true =>
            induction m with
            | zero => intro v1 v2 hwv fv _ hag; exact ⟨hwv, fv, hag⟩
            | succ m ih =>
                intro v1 v2 hwv fv q hag
                simp only [all_rounds, rounds] at q ⊢
                obtain ⟨hw', f', hag'⟩ := ih v1 v2 hwv fv q.1 hag
                exact hstep m _ _ hw' f' q.2 hag'
        | false =>
            induction m with
            | zero => intro v1 v2 hwv fv _ hag; exact ⟨hwv, fv, hag⟩
            | succ m ih =>
                intro v1 v2 hwv fv q hag
                simp only [all_rounds, rounds] at q ⊢
                obtain ⟨hw', f', hag'⟩ := hstep m v1 v2 hwv fv q.1 hag
                exact ih _ _ hw' f' q.2 hag'
      exact (hrounds (n.val (r'.put x k) t w1).toNat w1 w2 hw1 fits snd hagree).2.2
  | once o b i c s hs =>
      intro bound locals r' w1 w2 ok hsub hloc hln hconf hr hw1 fits snd hagree
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true] at ok hconf
      have hbM : b ∈ W ∨ b ∈ locals := hsub b (by simp [St.extWrites])
      have hsubS : ∀ d ∈ s.extWrites D, d ∈ W ∨ d ∈ locals := fun d md => hsub d (by simp [St.extWrites, md])
      have hi := ex_stridedOnlys_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree i hconf.1.1.2
      have hc := ex_stridedOnly_agree x bound W B lanes r r' t ht w0 w1 w2 k hr hw1 hagree c hconf.1.2
      have hwb : w1 b (vals (r'.put x k) t w1 i) = w2 b (vals (r'.put x k) t w1 i) := by
        by_cases hbW : b ∈ W
        · have hm : (match lanes.lookup b with | some d => matchLaneAt x bound (W ++ B) d i | none => false) = true := by
            have := hconf.1.1.1.2; simp only [Bool.or_eq_true] at this; exact this.resolve_left (by simp [hbW])
          cases hl : lanes.lookup b with
          | none => simp [hl] at hm
          | some d =>
              rw [hl] at hm
              exact hagree b _ (Or.inr (matchLaneAt_inLane x bound (W ++ B) lanes b d hl i hm r r' t ht w0 w1 k hr hw1))
        · exact hagree b _ (Or.inl hbW)
      have hnow : ∀ p, D.now (r'.put x k) t w1 b p = D.now (r'.put x k) t w2 b p := by
        intro p
        apply now_same D _ _ t t w2 w1 b p
        · intro reg hreg
          have hclk := hconf.1.1.1.1
          unfold Decl.reads at hreg
          cases hk : (D.reg b).clock with
          | none => simp [hk] at hreg
          | some cp =>
              simp only [hk] at hclk hreg
              have hnotWB : reg ∉ W ++ B := fun hm => apart_not hclk hreg hm
              have hnotW : reg ∉ W := fun hm => hnotWB (List.mem_append_left B hm)
              funext q; exact hagree reg q (Or.inl hnotW)
        · intro _ _; rfl
        · intro _ _; rfl
      cases o with
      | true =>
          obtain ⟨_, _, hfit, hsnd⟩ := snd
          simp only [St.run, ← hi, ← hc, ← hwb, ← hnow]
          split
          · next hcond =>
              have hw1' : ∀ e, e ∉ W ++ B → (w1.put b (vals (r'.put x k) t w1 i) (D.now (r'.put x k) t w1 b (vals (r'.put x k) t w1 i))) e = w0 e := by
                intro e he
                have heb : e ≠ b := fun q => by
                  subst q
                  rcases hbM with hW | hL
                  · exact he (List.mem_append_left B hW)
                  · exact he (List.mem_append_right W (hloc e hL))
                rw [put_other _ _ _ _ _ heb, hw1 e he]
              exact hs bound locals r' _ _ ok.1.1.1.1 hsubS hloc hln hconf.2 hr hw1' (put_fits D w1 b _ _ fits hfit) (hsnd hcond)
                (put_laneAgree W lanes r t w0 k w1 w2 b _ _ hagree)
          · exact hagree
      | false =>
          obtain ⟨_, _, hsnd, _⟩ := snd
          simp only [St.run, ← hi, ← hwb, ← hnow]
          split
          · next hcond =>
              exact put_laneAgree W lanes r t w0 k _ _ b _ _
                (hs bound locals r' w1 w2 ok.1.1.1.1 hsubS hloc hln hconf.2 hr hw1 fits (hsnd hcond).1 hagree)
          · exact hagree
  | given _ _ _ _ _ _ => intro _ _ _ _ _ _ _ _ _ hconf; simp [St.stridedConfined] at hconf
  | lend b _ s hs =>
      intro bound locals r' w1 w2 ok hsub hloc hln hconf hr hw1 fits snd hagree
      simp only [St.ok, St.stridedConfined, Bool.and_eq_true] at ok hconf
      have hsubS : ∀ c ∈ s.extWrites D, c ∈ W ∨ c ∈ b :: locals := by
        intro c hc
        by_cases hcb : c = b
        · exact Or.inr (by simp [hcb])
        · rcases hsub c (by simp [St.extWrites, hconf.1, hc, hcb]) with hW | hL
          · exact Or.inl hW
          · exact Or.inr (by simp [hL])
      have hlocS : ∀ c ∈ b :: locals, c ∈ B := by
        intro c hc
        rcases List.mem_cons.mp hc with rfl | hc'
        · exact hln c (by simp [St.lendNames])
        · exact hloc c hc'
      have hlnS : ∀ c ∈ s.lendNames, c ∈ B := fun c mc => hln c (by simp [St.lendNames, mc])
      exact hs bound (b :: locals) r' w1 w2 ok hsubS hlocS hlnS hconf.2 hr hw1 fits snd.2.1 hagree

/-- **generalized 2d/strided commutation.** any step certified by `St.stridedIndep D x` commutes across distinct
    iterations `k1 ≠ k2` (including 2d/strided/bit-shifted indexing and locally strung `borrow` wires) -/
theorem stridedIndep_comm (D : Decl) (L : Looks) (x : String) (s : St)
    (ok : s.ok D = true) (hind : s.stridedIndep D x = true)
    (r : Names) (t : Tables) (ht : StridedTables t) (w : World) (fits : D.fits w)
    (k1 k2 : Int) (hne : k1 ≠ k2)
    (snd1 : s.sound D L (r.put x k1) t w)
    (snd2 : s.sound D L (r.put x k2) t w)
    (snd12 : s.sound D L (r.put x k2) t (s.run D L (r.put x k1) t w))
    (snd21 : s.sound D L (r.put x k1) t (s.run D L (r.put x k2) t w)) :
    s.run D L (r.put x k2) t (s.run D L (r.put x k1) t w) =
    s.run D L (r.put x k1) t (s.run D L (r.put x k2) t w) := by
  unfold St.stridedIndep at hind
  dsimp only at hind
  split at hind
  · cases hind
  · cases hcol : s.collectLanes D x [] (s.extWrites D ++ s.lendNames) [] [] with
    | none => rw [hcol] at hind; cases hind
    | some lanes =>
        rw [hcol] at hind
        simp only [Bool.and_eq_true] at hind
        obtain ⟨⟨hsnz, _⟩, hconf⟩ := hind
        let W := s.extWrites D
        let B := s.lendNames
        let w1 := s.run D L (r.put x k1) t w
        let w2 := s.run D L (r.put x k2) t w
        have hsub : ∀ c ∈ s.extWrites D, c ∈ W ∨ c ∈ ([] : List String) := fun c hc => Or.inl hc
        have hloc : ∀ c ∈ ([] : List String), c ∈ B := fun _ hc => nomatch hc
        have hln : ∀ c ∈ s.lendNames, c ∈ B := fun _ hc => hc
        have hw1_out : ∀ c, c ∉ W ++ B → w1 c = w c := fun c hc =>
          run_keeps_ext D L c s ok (fun m => hc (List.mem_append_left B m)) _ t w fits snd1
        have hw2_out : ∀ c, c ∉ W ++ B → w2 c = w c := fun c hc =>
          run_keeps_ext D L c s ok (fun m => hc (List.mem_append_left B m)) _ t w fits snd2
        have hdisj12 := inLane_disjoint lanes hsnz r t w k1 k2 hne
        have hdisj21 := inLane_disjoint lanes hsnz r t w k2 k1 (Ne.symm hne)
        have hlag1 : LaneAgree W lanes r t w k1 w w2 := by
          intro a p hp
          rcases hp with haW | hin1
          · exact (congrFun (run_keeps_ext D L a s ok haW _ t w fits snd2) p).symm
          · exact (strided_writes_only_lane D L x W B lanes t ht r w k2 s [] [] r w ok hsub hloc hln hconf
              (fun _ _ => rfl) (fun _ _ => rfl) fits snd2 a p (by simp) (hdisj12 a p hin1)).symm
        have hlag2 : LaneAgree W lanes r t w k2 w w1 := by
          intro a p hp
          rcases hp with haW | hin2
          · exact (congrFun (run_keeps_ext D L a s ok haW _ t w fits snd1) p).symm
          · exact (strided_writes_only_lane D L x W B lanes t ht r w k1 s [] [] r w ok hsub hloc hln hconf
              (fun _ _ => rfl) (fun _ _ => rfl) fits snd1 a p (by simp) (hdisj21 a p hin2)).symm
        have hread1 := strided_reads_only_lane D L x W B lanes t ht r w k1 s [] [] r w w2 ok hsub hloc hln hconf
          (fun _ _ => rfl) (fun _ _ => rfl) fits snd1 hlag1
        have hread2 := strided_reads_only_lane D L x W B lanes t ht r w k2 s [] [] r w w1 ok hsub hloc hln hconf
          (fun _ _ => rfl) (fun _ _ => rfl) fits snd2 hlag2
        funext a p
        by_cases h1 : InLane lanes r t w k1 a p
        · have hnot2 := hdisj12 a p h1
          have hw12 : s.run D L (r.put x k2) t w1 a p = w1 a p :=
            strided_writes_only_lane D L x W B lanes t ht r w k2 s [] [] r w1 ok hsub hloc hln hconf
              (fun _ _ => rfl) hw1_out (run_fits D L s ok _ t w fits snd1) snd12 a p (by simp) hnot2
          rw [hw12]; exact hread1 a p (Or.inr h1)
        · by_cases h2 : InLane lanes r t w k2 a p
          · have hw21 : s.run D L (r.put x k1) t w2 a p = w2 a p :=
              strided_writes_only_lane D L x W B lanes t ht r w k1 s [] [] r w2 ok hsub hloc hln hconf
                (fun _ _ => rfl) hw2_out (run_fits D L s ok _ t w fits snd2) snd21 a p (by simp) h1
            rw [hw21]; exact (hread2 a p (Or.inr h2)).symm
          · have hw12 : s.run D L (r.put x k2) t w1 a p = w1 a p :=
              strided_writes_only_lane D L x W B lanes t ht r w k2 s [] [] r w1 ok hsub hloc hln hconf
                (fun _ _ => rfl) hw1_out (run_fits D L s ok _ t w fits snd1) snd12 a p (by simp) h2
            have hw21 : s.run D L (r.put x k1) t w2 a p = w2 a p :=
              strided_writes_only_lane D L x W B lanes t ht r w k1 s [] [] r w2 ok hsub hloc hln hconf
                (fun _ _ => rfl) hw2_out (run_fits D L s ok _ t w fits snd2) snd21 a p (by simp) h1
            have hw1a : w1 a p = w a p :=
              strided_writes_only_lane D L x W B lanes t ht r w k1 s [] [] r w ok hsub hloc hln hconf
                (fun _ _ => rfl) (fun _ _ => rfl) fits snd1 a p (by simp) h1
            have hw2a : w2 a p = w a p :=
              strided_writes_only_lane D L x W B lanes t ht r w k2 s [] [] r w ok hsub hloc hln hconf
                (fun _ _ => rfl) (fun _ _ => rfl) fits snd2 a p (by simp) h2
            rw [hw12, hw21, hw1a, hw2a]

/-- if every pair of iterations commutes on all reachable worlds, reverse `rounds` equals forward `rounds` -/
theorem rounds_stridedIndep_rev (D : Decl) (L : Looks) (x : String) (s : St)
    (ok : s.ok D = true) (hind : s.stridedIndep D x = true)
    (r : Names) (t : Tables) (ht : StridedTables t)
    (hsnd : ∀ k v, D.fits v → s.sound D L (r.put x k) t v) :
    ∀ (n : Nat) (w : World), D.fits w →
      rounds (fun k v => s.run D L (r.put x k) t v) false n w =
      rounds (fun k v => s.run D L (r.put x k) t v) true n w := by
  let f : Int → World → World := fun k v => s.run D L (r.put x k) t v
  have hfit : ∀ k v, D.fits v → D.fits (f k v) := fun k v fv =>
    run_fits D L s ok (r.put x k) t v fv (hsnd k v fv)
  have hcomm : ∀ j k v, D.fits v → j ≠ k → f j (f k v) = f k (f j v) := fun j k v fv hne =>
    stridedIndep_comm D L x s ok hind r t ht v fv k j (Ne.symm hne)
      (hsnd k v fv) (hsnd j v fv) (hsnd j _ (hfit k v fv)) (hsnd k _ (hfit j v fv))
  have hshift : ∀ (n : Nat) (m : Int) (v : World), D.fits v →
      (∀ i : Nat, i < n → (i : Int) ≠ m) →
      rounds f true n (f m v) = f m (rounds f true n v) := by
    intro n
    induction n with
    | zero => intro _ _ _ _; rfl
    | succ n ih =>
        intro m v fv hne
        simp only [rounds]
        rw [ih m v fv (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
        have fr : D.fits (rounds f true n v) := rounds_keep f hfit true n v fv
        exact hcomm n m _ fr (hne n (Nat.lt_succ_self n))
  intro n
  induction n with
  | zero => intro _ _; rfl
  | succ n ih =>
      intro w fw
      simp only [rounds]
      rw [ih (f n w) (hfit n w fw)]
      exact hshift n n w fw (fun i hi => by omega)

/-! ### `St.stridedIndep` kernel witnesses (positive 2d/strided controls & negative controls) -/

section strided_indep_witnesses
private def sDecl : Decl :=
  [⟨"u", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", ""⟩,
   ⟨"v", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", ""⟩,
   ⟨"g", ⟨-2^31, 2^32⟩, ["y", "x"], none, "int32_t", ""⟩,
   ⟨"h", ⟨-2^31, 2^32⟩, ["y", "x"], none, "int32_t", ""⟩,
   ⟨"t", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩]

/-- positive: 2d multi-index `g[y, x] += h[y, x]` is certified strided-independent on BOTH outer `y` and inner `x` -/
theorem stridedIndep_2d_both_axes :
    let body : St := .act .add "g" [.var "y", .var "x"] (.at "h" [.var "y", .var "x"])
    let outerBody : St := .each true "x" (.num 128) body
    body.stridedIndep sDecl "x" = true ∧ outerBody.stridedIndep sDecl "y" = true := by
  decide +kernel

/-- positive: bit-shifted 2d row/col strided stencils `u[(y << 7) + x]` (inner `x`), `u[y * 128 + col]` (column `y`),
    checkerboard `u[2 * i + 1]`, and reversed `u[127 - i]` are all certified -/
theorem stridedIndep_affine_and_shift :
    let rowStep : St := .act .add "u" [.seen "+" [.seen "<<" [.var "y", .num 7], .var "x"]]
      (.at "v" [.seen "+" [.seen "<<" [.var "y", .num 7], .var "x"]])
    let colStep : St := .act .add "u" [.seen "+" [.seen "*" [.var "y", .num 128], .var "col"]]
      (.at "v" [.seen "+" [.seen "*" [.var "y", .num 128], .var "col"]])
    let oddStep : St := .act .add "u" [.seen "+" [.seen "*" [.num 2, .var "i"], .num 1]]
      (.at "v" [.seen "*" [.num 2, .var "i"]])
    let revStep : St := .act .add "u" [.seen "-" [.num 127, .var "i"]] (.at "v" [.var "i"])
    rowStep.stridedIndep sDecl "x" = true ∧
    colStep.stridedIndep sDecl "y" = true ∧
    oddStep.stridedIndep sDecl "i" = true ∧
    revStep.stridedIndep sDecl "i" = true := by
  decide +kernel

/-- positive: strided 2d lane with compositional strung `borrow t[2]` scratch wire is certified -/
theorem stridedIndep_strung_borrow :
    let idx := Ex.seen "+" [.seen "<<" [.var "y", .num 7], .var "x"]
    let body : St := .lend "t" 2
      (.seq (.act .flip "t" [.num 0] (.at "v" [idx]))
      (.seq (.act .add "u" [idx] (.at "t" [.num 0]))
            (.act .flip "t" [.num 0] (.at "v" [idx]))))
    body.stridedIndep sDecl "x" = true := by
  decide +kernel

/-- negative controls: loop-carried, strided loop-carried, zero-stride, data-dependent base, and non-invariant inner index
    are strictly refused (zero false positives) -/
theorem stridedIndep_negative_controls :
    let lc : St := .seq (.act .add "u" [.var "i"] (.at "v" [.var "i"]))
                        (.act .add "v" [.seen "+" [.var "i", .num 1]] (.at "u" [.var "i"]))
    let slc : St := .seq (.act .add "u" [.seen "*" [.num 2, .var "i"]] (.at "v" [.seen "*" [.num 2, .var "i"]]))
                         (.act .add "v" [.seen "+" [.seen "*" [.num 2, .var "i"], .num 2]] (.at "u" [.seen "*" [.num 2, .var "i"]]))
    let zstride : St := .act .add "u" [.seen "+" [.seen "*" [.num 0, .var "i"], .num 5]] (.num 1)
    let depBase : St := .seq (.act .add "u" [.seen "+" [.at "v" [.num 0], .var "i"]] (.num 1))
                             (.act .add "v" [.var "i"] (.num 1))
    let outerLinear : St := .each true "x" (.num 128)
      (.act .add "u" [.seen "+" [.seen "*" [.var "y", .num 128], .var "x"]] (.num 1))
    lc.stridedIndep sDecl "i" = false ∧
    slc.stridedIndep sDecl "i" = false ∧
    zstride.stridedIndep sDecl "i" = false ∧
    depBase.stridedIndep sDecl "i" = false ∧
    outerLinear.stridedIndep sDecl "y" = false := by
  decide +kernel

/-- hardening edge cases: negative/oversized shifts (`sh < 0` or `sh ≥ 63`), shadowed loop/let vars matching `x`,
    and cross-lane same-register swap are refused; benign inner shadowing `let s = 4; each s < s` (`s ≠ x`) is accepted -/
theorem stridedIndep_hardening_edges :
    let negShift : St := .act .add "u" [.seen "<<" [.var "i", .num (-1)]] (.num 1)
    let bigShift63 : St := .act .add "u" [.seen "<<" [.var "i", .num 63]] (.num 1)
    let bigShift64 : St := .act .add "u" [.seen "<<" [.var "i", .num 64]] (.num 1)
    let shadowEach : St := .each true "i" (.num 4) (.act .add "u" [.var "i"] (.num 1))
    let shadowLet : St := .let "i" (.num 4) (.act .add "u" [.var "i"] (.num 1))
    let crossSwap : St := .swap "u" [.var "i"] "u" [.seen "+" [.var "i", .num 1]]
    let benignInner : St := .let "s" (.num 4) (.each true "s" (.var "s") (.act .add "u" [.var "i"] (.var "s")))
    negShift.stridedIndep sDecl "i" = false ∧
    bigShift63.stridedIndep sDecl "i" = false ∧
    bigShift64.stridedIndep sDecl "i" = false ∧
    shadowEach.stridedIndep sDecl "i" = false ∧
    shadowLet.stridedIndep sDecl "i" = false ∧
    crossSwap.stridedIndep sDecl "i" = false ∧
    benignInner.stridedIndep sDecl "i" = true := by
  decide +kernel
end strided_indep_witnesses

/-! ### canonical in-ring resting origin (`Reg.origin` / `Decl.originWorld`) for offset closed rings -/

/-- canonical in-ring rest element of a register: `0` when `0 ∈ [lo, lo + m)`, and `lo` for offset rings
    like `10 ..< 20`, `100 ..< 197`, or `-200 ..< -50` that exclude `0` -/
def Reg.origin (r : Reg) : Int :=
  if r.ring.lo ≤ 0 ∧ 0 < r.ring.lo + r.ring.m then 0 else r.ring.lo

/-- canonical resting world of a declaration list: every register starts at its in-ring `Reg.origin` -/
def Decl.originWorld (D : Decl) : World := fun a _ => (D.reg a).origin

/-- every register's canonical origin lies strictly inside its declared ring `[lo, lo + m)` whenever `0 < m` -/
theorem origin_in_ring (r : Reg) (hm : 0 < r.ring.m) :
    r.ring.lo ≤ r.origin ∧ r.origin < r.ring.lo + r.ring.m := by
  unfold Reg.origin
  split
  · next h => exact h
  · omega

/-- any register whose ring contains `0` has `origin = 0` (100% backward-compatible with standard rings) -/
theorem origin_eq_zero (r : Reg) (hlo : r.ring.lo ≤ 0) (hhi : 0 < r.ring.lo + r.ring.m) :
    r.origin = 0 := by
  simp [Reg.origin, hlo, hhi]

/-- any offset ring excluding `0` (`hasZero = false`) has `origin = r.ring.lo` -/
theorem origin_eq_lo (r : Reg) (hno : r.ring.hasZero = false) : r.origin = r.ring.lo := by
  unfold Reg.origin
  have hn : ¬ (r.ring.lo ≤ 0 ∧ 0 < r.ring.lo + r.ring.m) := by
    intro ⟨h1, h2⟩
    have hz : r.ring.hasZero = true := by simp [Ring.hasZero, h1, h2]
    rw [hno] at hz; cases hz
  simp [hn]

theorem origin_fits (r : Reg) (hm : 0 < r.ring.m) : r.ring.fit r.origin = r.origin :=
  let ⟨h1, h2⟩ := origin_in_ring r hm
  fit_in r.ring r.origin h1 h2

/-- in a well-formed declaration list, every register name (declared or default) has positive modulus -/
theorem wf_all_reg_pos (D : Decl) (hwf : D.wf = true) (a : String) : 0 < (D.reg a).ring.m := by
  simp only [Decl.wf, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hwf
  unfold Decl.reg
  cases hf : D.find? (·.name == a) with
  | none => simp
  | some r => exact hwf.2 r (List.mem_of_find?_eq_some hf)

/-- `D.originWorld` fits every declared ring (including offset closed rings `10..<20`, `100..<197`, `-200..<-50`) -/
theorem originWorld_fits (D : Decl) (hwf : D.wf = true) : D.fits D.originWorld := fun a _ =>
  origin_fits (D.reg a) (wf_all_reg_pos D hwf a)

/-- starting from `D.originWorld`, every sound step keeps every register strictly inside `[lo, lo + m)` -/
theorem originWorld_in_ring (D : Decl) (L : Looks) (s : St)
    (hwf : D.wf = true) (ok : s.ok D = true) (r : Names) (t : Tables)
    (snd : s.sound D L r t D.originWorld) (a : String) (i : List Int) :
    (D.reg a).ring.lo ≤ s.run D L r t D.originWorld a i ∧
    s.run D L r t D.originWorld a i < (D.reg a).ring.lo + (D.reg a).ring.m := by
  have hfit := run_fits D L s ok r t D.originWorld (originWorld_fits D hwf) snd a i
  have hm := wf_all_reg_pos D hwf a
  have ha := Int.emod_nonneg (s.run D L r t D.originWorld a i - (D.reg a).ring.lo) (by omega : (D.reg a).ring.m ≠ 0)
  have hb := Int.emod_lt_of_pos (s.run D L r t D.originWorld a i - (D.reg a).ring.lo) hm
  unfold Ring.fit at hfit
  omega

/-- **offset-ring reversibility.** starting from `D.originWorld`, every sound step returns bit-identically
    to `D.originWorld` under `s.back` (covering offset closed rings `10..<20`, `100..<197`, `-200..<-50`) -/
theorem originWorld_returns (D : Decl) (L : Looks) (s : St)
    (hwf : D.wf = true) (ok : s.ok D = true) (r : Names) (t : Tables)
    (snd : s.sound D L r t D.originWorld) :
    s.back.run D L r t (s.run D L r t D.originWorld) = D.originWorld :=
  returns D L s ok r t D.originWorld (originWorld_fits D hwf) snd

/-- `originWorld_returns` from `St.left` (with strung-borrow check elision) -/
theorem originWorld_returns_left (D : Decl) (L : Looks) (s : St)
    (hwf : D.wf = true) (ok : s.ok D = true) (r : Names) (t : Tables)
    (hl : s.left D L r t D.originWorld) :
    s.back.run D L r t (s.run D L r t D.originWorld) = D.originWorld :=
  returns_left D L s ok r t D.originWorld (originWorld_fits D hwf) hl

section offset_ring_witnesses
private def r10_20 : Reg := ⟨"a", ⟨10, 10⟩, ["k"], none, "int32_t", ""⟩
private def r100_197 : Reg := ⟨"b", ⟨100, 97⟩, ["k"], none, "int32_t", ""⟩
private def rNeg : Reg := ⟨"c", ⟨-200, 150⟩, ["k"], none, "int32_t", ""⟩
private def rStd : Reg := ⟨"d", ⟨-8, 16⟩, ["k"], none, "int32_t", ""⟩

/-- concrete kernel verification of `Reg.origin` & `Act.turn`/`Act.add` round-trip on `10..<20`, `100..<197`, `-200..<-50`, `-8..<8` -/
theorem offset_rings_origin_witness :
    r10_20.origin = 10 ∧
    r100_197.origin = 100 ∧
    rNeg.origin = -200 ∧
    rStd.origin = 0 ∧
    Act.turn.on r10_20.ring (Act.turn.on r10_20.ring r10_20.origin 0) 0 = 10 ∧
    Act.turn.on r100_197.ring (Act.turn.on r100_197.ring r100_197.origin 0) 0 = 100 ∧
    Act.turn.on rNeg.ring (Act.turn.on rNeg.ring rNeg.origin 0) 0 = -200 ∧
    Act.sub.on r100_197.ring (Act.add.on r100_197.ring r100_197.origin 43) 43 = 100 := by
  decide +kernel
end offset_ring_witnesses

/-! ### compositional multi-wire `lent` braid algebra & nested borrow commutation -/

/-- fuel monotonicity of `preservesList`: more fuel never rejects a previously certified step -/
theorem preservesList_mono (D : Decl) :
    ∀ (f1 f2 : Nat) (a : String) (allowEmpty : Bool) (l : List St),
      f1 ≤ f2 → preservesList D f1 a allowEmpty l = true → preservesList D f2 a allowEmpty l = true := by
  intro f1
  induction f1 with
  | zero => intro _ _ _ _ _ h; simp [preservesList] at h
  | succ f1 ih =>
      intro f2 a allowEmpty l hle h
      cases f2 with
      | zero => omega
      | succ f2 =>
          have hle' : f1 ≤ f2 := Nat.le_of_succ_le_succ hle
          unfold preservesList at h ⊢
          simp only [Bool.or_eq_true] at h ⊢
          rcases h with hfree | h
          · exact Or.inl hfree
          · right
            cases l with
            | nil => exact h
            | cons x xs =>
                dsimp only at h ⊢
                simp only [Bool.or_eq_true] at h ⊢
                rcases h with hsplit | hconj
                · left
                  simp only [Bool.and_eq_true, Bool.or_eq_true] at hsplit ⊢
                  refine ⟨?_, ih f2 a allowEmpty xs hle' hsplit.2⟩
                  rcases hsplit.1 with hnw | hx
                  · exact Or.inl hnw
                  · right
                    cases x with
                    | skip | act _ _ _ _ | swap _ _ _ _ | trade _ _ _ _ _ _ => exact hx
                    | when _ s | «let» _ _ s | each _ _ _ s | given _ _ _ _ s | lend _ _ s =>
                        exact ih f2 a allowEmpty s.flat hle' hx
                    | once _ b _ _ s =>
                        simp only [Bool.and_eq_true] at hx ⊢
                        exact ⟨hx.1, ih f2 a allowEmpty s.flat hle' hx.2⟩
                    | seq s t =>
                        exact ih f2 a allowEmpty (s.flat ++ t.flat) hle' hx
                · right
                  simp only [List.any_eq_true] at hconj ⊢
                  obtain ⟨k0, hk0mem, hk⟩ := hconj
                  refine ⟨k0, hk0mem, ?_⟩
                  simp only [Bool.and_eq_true, List.any_eq_true] at hk ⊢
                  obtain ⟨hrem, m, hmmem, hm⟩ := hk
                  refine ⟨hrem, m, hmmem, ?_⟩
                  simp only [Bool.or_eq_true, List.all_eq_true] at hm ⊢
                  refine ⟨hm.1, ⟨⟨⟨hm.2.1.1.1, fun c hc => ?_⟩, ?_⟩, ih f2 a allowEmpty _ hle' hm.2.2⟩⟩
                  · rcases hm.2.1.1.2 c hc with hnw | hpr
                    · exact Or.inl hnw
                    · exact Or.inr (ih f2 c false _ hle' hpr)
                  · rcases hm.2.1.2 with hmem | hpr
                    · exact Or.inl hmem
                    · exact Or.inr (ih f2 a allowEmpty _ hle' hpr)

/-- a step that preserves `a` continues to preserve `a` when wrapped in `borrow b[m] { ... }` -/
theorem preserves_lend_other (D : Decl) (a b : String) (m : Nat) (s : St)
    (h : s.preserves D a = true) : (St.lend b m s).preserves D a = true := by
  unfold St.preserves at h ⊢
  have hge : s.size * 2 + 2 ≤ (1 + s.size) * 2 + 1 := by omega
  change preservesList D (((1 + s.size) * 2 + 1) + 1) a true [St.lend b m s] = true
  rw [preservesList]; simp only [Bool.or_eq_true, Bool.and_eq_true]
  right; left
  refine ⟨Or.inr (preservesList_mono D _ _ a true s.flat hge h), ?_⟩
  rw [preservesList]; simp

/-- `St.preserves` is closed under `when`, `let`, and `each` wrappers -/
theorem preserves_when (D : Decl) (a : String) (c : Ex) (s : St)
    (h : s.preserves D a = true) : (St.when c s).preserves D a = true := by
  unfold St.preserves at h ⊢
  have hge : s.size * 2 + 2 ≤ (1 + s.size) * 2 + 1 := by omega
  change preservesList D (((1 + s.size) * 2 + 1) + 1) a true [St.when c s] = true
  rw [preservesList]; simp only [Bool.or_eq_true, Bool.and_eq_true]
  right; left
  refine ⟨Or.inr (preservesList_mono D _ _ a true s.flat hge h), ?_⟩
  rw [preservesList]; simp

theorem preserves_let (D : Decl) (a x : String) (e : Ex) (s : St)
    (h : s.preserves D a = true) : (St.let x e s).preserves D a = true := by
  unfold St.preserves at h ⊢
  have hge : s.size * 2 + 2 ≤ (1 + s.size) * 2 + 1 := by omega
  change preservesList D (((1 + s.size) * 2 + 1) + 1) a true [St.let x e s] = true
  rw [preservesList]; simp only [Bool.or_eq_true, Bool.and_eq_true]
  right; left
  refine ⟨Or.inr (preservesList_mono D _ _ a true s.flat hge h), ?_⟩
  rw [preservesList]; simp

theorem preserves_each (D : Decl) (a : String) (u : Bool) (x : String) (n : Ex) (s : St)
    (h : s.preserves D a = true) : (St.each u x n s).preserves D a = true := by
  unfold St.preserves at h ⊢
  have hge : s.size * 2 + 2 ≤ (1 + s.size) * 2 + 1 := by omega
  change preservesList D (((1 + s.size) * 2 + 1) + 1) a true [St.each u x n s] = true
  rw [preservesList]; simp only [Bool.or_eq_true, Bool.and_eq_true]
  right; left
  refine ⟨Or.inr (preservesList_mono D _ _ a true s.flat hge h), ?_⟩
  rw [preservesList]; simp

/-- **disjoint borrow commutation (`St.run`).** nested borrows `borrow a[n] { borrow b[m] { s } }` and
    `borrow b[m] { borrow a[n] { s } }` have bit-identical `St.run` semantics -/
theorem lend_swap_comm (D : Decl) (L : Looks) (r : Names) (t : Tables)
    (a b : String) (n m : Nat) (s : St) (w : World) :
    (St.lend a n (St.lend b m s)).run D L r t w = (St.lend b m (St.lend a n s)).run D L r t w := rfl

theorem lend_swap_ok (D : Decl) (a b : String) (n m : Nat) (s : St) :
    (St.lend a n (St.lend b m s)).ok D = (St.lend b m (St.lend a n s)).ok D := rfl

theorem lend_swap_sound (D : Decl) (L : Looks) (r : Names) (t : Tables)
    (a b : String) (n m : Nat) (s : St) (w : World) :
    (St.lend a n (St.lend b m s)).sound D L r t w ↔ (St.lend b m (St.lend a n s)).sound D L r t w := by
  simp only [St.sound, St.run]
  exact ⟨fun ⟨ha, ⟨hb, hs, hrb⟩, hra⟩ => ⟨hb, ⟨ha, hs, hra⟩, hrb⟩,
         fun ⟨hb, ⟨ha, hs, hra⟩, hrb⟩ => ⟨ha, ⟨hb, hs, hrb⟩, hra⟩⟩

/-- **sequential strung borrows.** consecutive `borrow a[n] { s1 }; borrow a[n] { s2 }` with strung bodies
    require zero runtime exit asks, satisfy `St.left` and `St.sound`, and restore `a` to `0` -/
theorem strung_seq_borrow (D : Decl) (L : Looks) (a : String) (n : Nat) (s1 s2 : St)
    (ok1 : s1.ok D = true) (ok2 : s2.ok D = true)
    (h1 : s1.strung D a = true) (h2 : s2.strung D a = true)
    (r : Names) (t : Tables) (w : World) (fits : D.fits w)
    (hz : ∀ k : Nat, k < n → w a [(k : Int)] = 0)
    (hl1 : s1.left D L r t w) (hl2 : s2.left D L r t (s1.run D L r t w)) :
    (St.seq (St.lend a n s1) (St.lend a n s2)).left D L r t w ∧
    (St.seq (St.lend a n s1) (St.lend a n s2)).sound D L r t w ∧
    (∀ k : Nat, k < n → (St.seq (St.lend a n s1) (St.lend a n s2)).run D L r t w a [(k : Int)] = 0) := by
  have hs1 : s1.sound D L r t w := left_sound D L s1 ok1 r t w fits hl1
  have hz1 : ∀ k : Nat, k < n → s1.run D L r t w a [(k : Int)] = 0 :=
    strung_nothing D L a n s1 ok1 h1 r t w fits hz hs1
  have fits1 : D.fits (s1.run D L r t w) := run_fits D L s1 ok1 r t w fits hs1
  have hs2 : s2.sound D L r t (s1.run D L r t w) := left_sound D L s2 ok2 r t _ fits1 hl2
  have hz2 : ∀ k : Nat, k < n → s2.run D L r t (s1.run D L r t w) a [(k : Int)] = 0 :=
    strung_nothing D L a n s2 ok2 h2 r t _ fits1 hz1 hs2
  exact ⟨⟨⟨hz, hl1, Or.inl h1⟩, ⟨hz1, hl2, Or.inl h2⟩⟩,
         ⟨⟨hz, hs1, hz1⟩, ⟨hz1, hs2, hz2⟩⟩,
         hz2⟩

/-- **nested multi-wire zero-ask elision.** when `s` is strung in both `a` and `b`, BOTH borrow orderings
    `borrow a[n] { borrow b[m] { s } }` and `borrow b[m] { borrow a[n] { s } }` elide all runtime exit asks,
    satisfy `St.left` and `St.sound`, and restore both `a` and `b` to `0` -/
theorem lend_zero_ask_elision (D : Decl) (L : Looks) (a b : String) (n m : Nat) (s : St)
    (ok : s.ok D = true) (ha : s.strung D a = true) (hb : s.strung D b = true)
    (r : Names) (t : Tables) (w : World) (fits : D.fits w)
    (hza : ∀ k : Nat, k < n → w a [(k : Int)] = 0)
    (hzb : ∀ j : Nat, j < m → w b [(j : Int)] = 0)
    (hls : s.left D L r t w) :
    (St.lend a n (St.lend b m s)).left D L r t w ∧
    (St.lend a n (St.lend b m s)).sound D L r t w ∧
    (St.lend b m (St.lend a n s)).left D L r t w ∧
    (∀ k : Nat, k < n → (St.lend a n (St.lend b m s)).run D L r t w a [(k : Int)] = 0) ∧
    (∀ j : Nat, j < m → (St.lend a n (St.lend b m s)).run D L r t w b [(j : Int)] = 0) := by
  have hs : s.sound D L r t w := left_sound D L s ok r t w fits hls
  have hra := strung_nothing D L a n s ok ha r t w fits hza hs
  have hrb := strung_nothing D L b m s ok hb r t w fits hzb hs
  have ha' : (St.lend b m s).strung D a = true := preserves_lend_other D a b m s ha
  have hb' : (St.lend a n s).strung D b = true := preserves_lend_other D b a n s hb
  exact ⟨⟨hza, ⟨hzb, hls, Or.inl hb⟩, Or.inl ha'⟩,
         ⟨hza, ⟨hzb, hs, hrb⟩, hra⟩,
         ⟨hzb, ⟨hza, hls, Or.inl ha⟩, Or.inl hb'⟩,
         hra, hrb⟩

/-- **looped multi-wire zero-ask elision.** an `each` loop wrapping nested multi-wire strung borrows
    `each u x N { borrow a[n] { borrow b[m] { s } } }` requires zero runtime exit asks across all iterations
    and returns bit-identically under `St.back` -/
theorem each_lend_zero_ask_elision (D : Decl) (L : Looks) (u : Bool) (x a b : String)
    (N : Ex) (n m : Nat) (s : St)
    (ok : (St.each u x N (St.lend a n (St.lend b m s))).ok D = true)
    (ha : s.strung D a = true) (hb : s.strung D b = true)
    (r : Names) (t : Tables) (w : World) (fits : D.fits w)
    (hza : ∀ k : Nat, k < n → w a [(k : Int)] = 0)
    (hzb : ∀ j : Nat, j < m → w b [(j : Int)] = 0)
    (hl : ∀ (k : Int) (v : World), D.fits v → s.left D L (r.put x k) t v) :
    (St.each u x N (St.lend a n (St.lend b m s))).left D L r t w ∧
    (St.each u x N (St.lend a n (St.lend b m s))).back.run D L r t
      ((St.each u x N (St.lend a n (St.lend b m s))).run D L r t w) = w := by
  have oks : s.ok D = true := by simp only [St.ok, Bool.and_eq_true] at ok; exact ok.1
  let body := St.lend a n (St.lend b m s)
  have hstep : ∀ (k : Int) (v : World),
      (D.fits v ∧ (∀ i : Nat, i < n → v a [(i : Int)] = 0) ∧ (∀ j : Nat, j < m → v b [(j : Int)] = 0)) →
      body.left D L (r.put x k) t v ∧
      (D.fits (body.run D L (r.put x k) t v) ∧
       (∀ i : Nat, i < n → body.run D L (r.put x k) t v a [(i : Int)] = 0) ∧
       (∀ j : Nat, j < m → body.run D L (r.put x k) t v b [(j : Int)] = 0)) := by
    intro k v ⟨fv, za, zb⟩
    have el := lend_zero_ask_elision D L a b n m s oks ha hb (r.put x k) t v fv za zb (hl k v fv)
    exact ⟨el.1, ⟨run_fits D L body oks (r.put x k) t v fv el.2.1, el.2.2.2.1, el.2.2.2.2⟩⟩
  have hrounds : ∀ (cnt : Nat) (v : World),
      (D.fits v ∧ (∀ i : Nat, i < n → v a [(i : Int)] = 0) ∧ (∀ j : Nat, j < m → v b [(j : Int)] = 0)) →
      all_rounds (fun k z => body.left D L (r.put x k) t z) (fun k z => body.run D L (r.put x k) t z) u cnt v ∧
      (D.fits (rounds (fun k z => body.run D L (r.put x k) t z) u cnt v) ∧
       (∀ i : Nat, i < n → rounds (fun k z => body.run D L (r.put x k) t z) u cnt v a [(i : Int)] = 0) ∧
       (∀ j : Nat, j < m → rounds (fun k z => body.run D L (r.put x k) t z) u cnt v b [(j : Int)] = 0)) := by
    intro cnt
    cases u with
    | true =>
        induction cnt with
        | zero => intro v hv; exact ⟨trivial, hv⟩
        | succ cnt ih =>
            intro v hv
            obtain ⟨hr, hv'⟩ := ih v hv
            obtain ⟨hlk, hv''⟩ := hstep cnt _ hv'
            exact ⟨⟨hr, hlk⟩, hv''⟩
    | false =>
        induction cnt with
        | zero => intro v hv; exact ⟨trivial, hv⟩
        | succ cnt ih =>
            intro v hv
            obtain ⟨hlk, hv'⟩ := hstep cnt v hv
            obtain ⟨hr, hv''⟩ := ih _ hv'
            exact ⟨⟨hlk, hr⟩, hv''⟩
  have hleft : (St.each u x N body).left D L r t w := (hrounds (N.val r t w).toNat w ⟨fits, hza, hzb⟩).1
  exact ⟨hleft, returns_left D L (St.each u x N body) ok r t w fits hleft⟩

/-- **multi-wire `St.stridedIndep` commutation.** a 2d/strided loop body with nested multi-wire borrows
    `borrow a[n] { borrow b[m] { s } }` certified by `St.stridedIndep` commutes across distinct lanes `k1 ≠ k2`
    and restores both wires `a` and `b` -/
theorem stridedIndep_multi_borrow_comm (D : Decl) (L : Looks) (x a b : String) (n m : Nat) (s : St)
    (ok : s.ok D = true) (hind : (St.lend a n (St.lend b m s)).stridedIndep D x = true)
    (ha : s.strung D a = true) (hb : s.strung D b = true)
    (r : Names) (t : Tables) (ht : StridedTables t) (w : World) (fits : D.fits w)
    (k1 k2 : Int) (hne : k1 ≠ k2)
    (snd1 : (St.lend a n (St.lend b m s)).sound D L (r.put x k1) t w)
    (snd2 : (St.lend a n (St.lend b m s)).sound D L (r.put x k2) t w)
    (snd12 : (St.lend a n (St.lend b m s)).sound D L (r.put x k2) t ((St.lend a n (St.lend b m s)).run D L (r.put x k1) t w))
    (snd21 : (St.lend a n (St.lend b m s)).sound D L (r.put x k1) t ((St.lend a n (St.lend b m s)).run D L (r.put x k2) t w)) :
    (St.lend a n (St.lend b m s)).run D L (r.put x k2) t ((St.lend a n (St.lend b m s)).run D L (r.put x k1) t w) =
    (St.lend a n (St.lend b m s)).run D L (r.put x k1) t ((St.lend a n (St.lend b m s)).run D L (r.put x k2) t w) ∧
    (St.lend a n (St.lend b m s)).run D L (r.put x k1) t w a = w a ∧
    (St.lend a n (St.lend b m s)).run D L (r.put x k1) t w b = w b := by
  have okL : (St.lend a n (St.lend b m s)).ok D = true := ok
  refine ⟨stridedIndep_comm D L x (St.lend a n (St.lend b m s)) okL hind r t ht w fits k1 k2 hne snd1 snd2 snd12 snd21,
          preserves_keeps D L a s ok ha (r.put x k1) t w fits snd1.2.1.2.1,
          preserves_keeps D L b s ok hb (r.put x k1) t w fits snd1.2.1.2.1⟩

section multi_borrow_witnesses
private def mbDecl : Decl :=
  [⟨"u", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩,
   ⟨"v", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩,
   ⟨"g", ⟨0, 2^64⟩, ["y", "x"], none, "uint64_t", ""⟩,
   ⟨"h", ⟨0, 2^64⟩, ["y", "x"], none, "uint64_t", ""⟩,
   ⟨"t1", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩,
   ⟨"t2", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩]

/-- kernel witness: 2d bit-shifted `(y << 7) + x` AND 2d multi-index `g[y, x]` loops with 2 concurrent nested
    `borrow t1[2] { borrow t2[2] { ... } }` wires certify `strung` (fwd & back), `extWrites` erasure, and `stridedIndep` -/
theorem stridedIndep_multi_borrow :
    let idx := Ex.seen "+" [.seen "<<" [.var "y", .num 7], .var "x"]
    let innerLin : St :=
      .seq (.act .flip "t1" [.num 0] (.at "v" [idx]))
      (.seq (.act .flip "t2" [.num 0] (.seen "+" [.at "t1" [.num 0], .at "v" [idx]]))
      (.seq (.act .flip "u" [idx] (.at "t2" [.num 0]))
      (.seq (.act .flip "t2" [.num 0] (.seen "+" [.at "t1" [.num 0], .at "v" [idx]]))
      (.seq (.act .flip "u" [idx] (.at "t1" [.num 0]))
            (.act .flip "t1" [.num 0] (.at "v" [idx]))))))
    let mbLin : St := .lend "t1" 2 (.lend "t2" 2 innerLin)
    let inner2D : St :=
      .seq (.act .flip "t1" [.num 0] (.at "h" [.var "y", .var "x"]))
      (.seq (.act .flip "t2" [.num 0] (.seen "^" [.at "t1" [.num 0], .var "x"]))
      (.seq (.act .flip "g" [.var "y", .var "x"] (.at "t2" [.num 0]))
      (.seq (.act .flip "t2" [.num 0] (.seen "^" [.at "t1" [.num 0], .var "x"]))
            (.act .flip "t1" [.num 0] (.at "h" [.var "y", .var "x"])))))
    let mb2D : St := .lend "t1" 2 (.lend "t2" 2 inner2D)
    innerLin.strung mbDecl "t1" = true ∧
    innerLin.strung mbDecl "t2" = true ∧
    innerLin.back.strung mbDecl "t1" = true ∧
    innerLin.back.strung mbDecl "t2" = true ∧
    (St.lend "t2" 2 innerLin).strung mbDecl "t1" = true ∧
    mbLin.extWrites mbDecl = ["u", "u"] ∧
    mbLin.stridedIndep mbDecl "x" = true ∧
    mb2D.stridedIndep mbDecl "x" = true ∧
    (St.each true "x" (.num 128) mb2D).stridedIndep mbDecl "y" = true := by
  decide +kernel
end multi_borrow_witnesses

/-! ### Tiled / blocked `rounds` soundness & 2-color red-black wave partition proofs (Round 8) -/

/-- splitting `rounds f true (a + b) w` into the prefix `0..a-1` followed by shifted `a..a+b-1` -/
theorem rounds_add_split (f : Int → World → World) (a b : Nat) (w : World) :
    rounds f true (a + b) w =
    rounds (fun j v => f ((a : Int) + j) v) true b (rounds f true a w) := by
  induction b with
  | zero => simp [rounds]
  | succ b ih =>
      rw [Nat.add_succ]
      simp only [rounds, ih, Int.natCast_add]

/-- **exact `K × B` loop tiling (`rounds_tile_split`).** for any trip count `K * B` (e.g. `B = 8` SIMD,
    `B = 32` CUDA warp, `B = 64`/`256` thread block), flat `rounds` equals `K` outer tiles of `B` inner lanes -/
theorem rounds_tile_split (f : Int → World → World) (K B : Nat) (w : World) :
    rounds f true (K * B) w =
    rounds (fun t v => rounds (fun j z => f (t * (B : Int) + j) z) true B v) true K w := by
  induction K with
  | zero => simp [rounds]
  | succ K ih =>
      rw [Nat.succ_mul, rounds_add_split]
      simp only [rounds, ih, Int.natCast_mul]

/-- private helper: shifting an independent step past `n` indexed commuting rounds -/
theorem rounds_comm_shift_inv (P : World → Prop) (f : Int → World → World)
    (hfit : ∀ k v, P v → P (f k v))
    (hcomm : ∀ j k v, P v → j ≠ k → f j (f k v) = f k (f j v))
    (idx : Int → Int) (n : Nat) (m : Int) (w : World) (hw : P w)
    (hne : ∀ i : Nat, i < n → idx i ≠ m) :
    rounds (fun i v => f (idx i) v) true n (f m w) =
    f m (rounds (fun i v => f (idx i) v) true n w) := by
  induction n with
  | zero => rfl
  | succ n ih =>
      simp only [rounds]
      rw [ih (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
      have hp : P (rounds (fun i v => f (idx i) v) true n w) := by
        clear ih hne
        induction n with
        | zero => exact hw
        | succ n ihn => exact hfit _ _ ihn
      exact hcomm (idx n) m _ hp (hne n (Nat.lt_succ_self n))

/-- two disjoint blocks of commuting rounds can be executed in either order -/
theorem rounds_comm_swap_blocks (P : World → Prop) (f : Int → World → World)
    (hfit : ∀ k v, P v → P (f k v))
    (hcomm : ∀ j k v, P v → j ≠ k → f j (f k v) = f k (f j v))
    (idx1 idx2 : Int → Int) (n1 n2 : Nat) (w : World) (hw : P w)
    (hdisj : ∀ i j : Nat, i < n1 → j < n2 → idx1 i ≠ idx2 j) :
    rounds (fun j v => f (idx2 j) v) true n2 (rounds (fun i v => f (idx1 i) v) true n1 w) =
    rounds (fun i v => f (idx1 i) v) true n1 (rounds (fun j v => f (idx2 j) v) true n2 w) := by
  induction n2 with
  | zero => rfl
  | succ n2 ih =>
      simp only [rounds]
      rw [ih (fun i j hi hj => hdisj i j hi (Nat.lt_succ_of_lt hj))]
      have hp : P (rounds (fun j v => f (idx2 j) v) true n2 w) := by
        clear ih hdisj
        induction n2 with
        | zero => exact hw
        | succ k ihk => exact hfit _ _ ihk
      exact (rounds_comm_shift_inv P f hfit hcomm idx1 n1 (idx2 n2) _ hp
        (fun i hi => hdisj i n2 hi (Nat.lt_succ_self n2))).symm

/-- any injective indexed family of commuting rounds is bit-identical forward (`true`) and backward (`false`) -/
theorem rounds_comm_rev (P : World → Prop) (f : Int → World → World)
    (hfit : ∀ k v, P v → P (f k v))
    (hcomm : ∀ j k v, P v → j ≠ k → f j (f k v) = f k (f j v))
    (idx : Int → Int) (n : Nat) (w : World) (hw : P w)
    (hinj : ∀ i j : Nat, i < n → j < n → i ≠ j → idx i ≠ idx j) :
    rounds (fun i v => f (idx i) v) false n w =
    rounds (fun i v => f (idx i) v) true n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
      simp only [rounds]
      rw [ih (f (idx n) w) (hfit _ _ hw)
            (fun i j hi hj hne => hinj i j (Nat.lt_succ_of_lt hi) (Nat.lt_succ_of_lt hj) hne)]
      exact rounds_comm_shift_inv P f hfit hcomm idx n (idx n) w hw
        (fun i hi => hinj i n (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self n) (by omega))

/-- invariant preservation across `rounds` -/
private theorem rounds_pres (P : World → Prop) (g : Int → World → World)
    (hg : ∀ k v, P v → P (g k v)) (u : Bool) (n : Nat) (w : World) (hw : P w) :
    P (rounds g u n w) := by
  cases u with
  | true =>
      induction n with
      | zero => exact hw
      | succ n ih => exact hg _ _ ih
  | false =>
      induction n generalizing w with
      | zero => exact hw
      | succ n ih => exact ih _ (hg _ _ hw)

/-- pure-kernel injectivity of tiled index `a * B + b` for `0 ≤ b < B` -/
private theorem tile_idx_inj (B : Nat) (a1 a2 : Int) (b1 b2 : Nat)
    (hb1 : b1 < B) (hb2 : b2 < B)
    (heq : a1 * (B : Int) + (b1 : Int) = a2 * (B : Int) + (b2 : Int)) :
    a1 = a2 ∧ b1 = b2 := by
  have hBne : (B : Int) ≠ 0 := by omega
  have hdiv : ∀ (a : Int) (b : Nat), b < B → (a * (B : Int) + (b : Int)) / (B : Int) = a := by
    intro a b hb
    rw [Int.add_comm, Int.add_mul_ediv_right _ _ hBne, Int.ediv_eq_zero_of_lt (by omega) (by omega)]
    omega
  have ha : a1 = a2 := by
    have := congrArg (fun z => z / (B : Int)) heq
    rw [hdiv a1 b1 hb1, hdiv a2 b2 hb2] at this
    exact this
  subst ha
  exact ⟨rfl, by omega⟩

/-- **2d schedule transposition theorem.** for any injective 2d index schedule `idx : Int → Int → Int` over
    `K × B`, executing outer `K` × inner `B` is bit-identical to transposed outer `B` × inner `K` -/
theorem rounds_comm_transpose (P : World → Prop) (f : Int → World → World)
    (hfit : ∀ k v, P v → P (f k v))
    (hcomm : ∀ j k v, P v → j ≠ k → f j (f k v) = f k (f j v))
    (idx : Int → Int → Int) (K B : Nat) (w : World) (hw : P w)
    (hinj : ∀ a1 a2 b1 b2 : Nat, a1 < K → a2 < K → b1 < B → b2 < B →
      (a1 ≠ a2 ∨ b1 ≠ b2) → idx a1 b1 ≠ idx a2 b2) :
    rounds (fun a v => rounds (fun b z => f (idx a b) z) true B v) true K w =
    rounds (fun b v => rounds (fun a z => f (idx a b) z) true K v) true B w := by
  induction K generalizing w with
  | zero =>
      simp only [rounds]
      clear hinj
      induction B with
      | zero => rfl
      | succ b ihb => simp only [rounds]; exact ihb
  | succ K ihK =>
      simp only [rounds]
      rw [ihK w hw (fun a1 a2 b1 b2 ha1 ha2 hb1 hb2 hne =>
            hinj a1 a2 b1 b2 (Nat.lt_succ_of_lt ha1) (Nat.lt_succ_of_lt ha2) hb1 hb2 hne)]
      have hcolKeep : ∀ (c : Int) (u : World), P u →
          P (rounds (fun a z => f (idx a c) z) true K u) :=
        fun c u hu => rounds_pres P (fun a z => f (idx a c) z) (fun a z hz => hfit _ _ hz) true K u hu
      have hcol : ∀ (m : Nat) (v : World), m ≤ B → P v →
          rounds (fun b z => f (idx K b) z) true m
            (rounds (fun b z => rounds (fun a u => f (idx a b) u) true K z) true m v) =
          rounds (fun b z => f (idx K b) (rounds (fun a u => f (idx a b) u) true K z)) true m v := by
        intro m
        induction m with
        | zero => intro _ _ _; rfl
        | succ m ihm =>
            intro v hm hv
            have hm' : m ≤ B := Nat.le_of_succ_le hm
            have hmLt : m < B := hm
            simp only [rounds]
            have hprefKeep : P (rounds (fun b z => rounds (fun a u => f (idx a b) u) true K z) true m v) :=
              rounds_pres P (fun b z => rounds (fun a u => f (idx a b) u) true K z) hcolKeep true m v hv
            have hswap := rounds_comm_swap_blocks P f hfit hcomm
              (fun a => idx a m) (fun b => idx K b) K m
              (rounds (fun b z => rounds (fun a u => f (idx a b) u) true K z) true m v) hprefKeep
              (fun a b ha hb => hinj a K m b (Nat.lt_succ_of_lt ha) (Nat.lt_succ_self K) hmLt
                (Nat.lt_of_lt_of_le hb hm') (Or.inl (by omega)))
            rw [hswap, ihm v hm' hv]
      exact hcol B w (Nat.le_refl B) hw

/-- **tiled & reverse-tiled soundness for `St.stridedIndep` (`rounds_tile_rev_eq`).**
    for a `St.stridedIndep`-certified loop body of trip count `K * B`, flat execution, forward `K × B` tiling,
    reverse-tile execution (`false` outer), and reverse-lane execution (`false` inner) are all bit-identical -/
theorem rounds_tile_rev_eq (D : Decl) (L : Looks) (x : String) (s : St)
    (ok : s.ok D = true) (hind : s.stridedIndep D x = true)
    (r : Names) (t : Tables) (ht : StridedTables t)
    (hsnd : ∀ k v, D.fits v → s.sound D L (r.put x k) t v)
    (K B : Nat) (w : World) (fw : D.fits w) :
    let f : Int → World → World := fun k v => s.run D L (r.put x k) t v
    rounds f true (K * B) w =
      rounds (fun tl v => rounds (fun j z => f (tl * (B : Int) + j) z) true B v) true K w ∧
    rounds f true (K * B) w =
      rounds (fun tl v => rounds (fun j z => f (tl * (B : Int) + j) z) false B v) true K w ∧
    rounds f true (K * B) w =
      rounds (fun tl v => rounds (fun j z => f (tl * (B : Int) + j) z) true B v) false K w := by
  intro f
  have hfit : ∀ k v, D.fits v → D.fits (f k v) := fun k v fv =>
    run_fits D L s ok (r.put x k) t v fv (hsnd k v fv)
  have hcomm : ∀ j k v, D.fits v → j ≠ k → f j (f k v) = f k (f j v) := fun j k v fv hne =>
    stridedIndep_comm D L x s ok hind r t ht v fv k j (Ne.symm hne)
      (hsnd k v fv) (hsnd j v fv) (hsnd j _ (hfit k v fv)) (hsnd k _ (hfit j v fv))
  have hflat : rounds f true (K * B) w =
      rounds (fun tl v => rounds (fun j z => f (tl * (B : Int) + j) z) true B v) true K w :=
    rounds_tile_split f K B w
  have htileFit : ∀ (tl : Int) (v : World), D.fits v →
      D.fits (rounds (fun j z => f (tl * (B : Int) + j) z) true B v) :=
    fun tl v fv => rounds_pres D.fits (fun j z => f (tl * (B : Int) + j) z) (fun j z hz => hfit _ _ hz) true B v fv
  have hinnerRev : ∀ (m : Nat) (v : World), D.fits v →
      rounds (fun tl z => rounds (fun j u => f (tl * (B : Int) + j) u) false B z) true m v =
      rounds (fun tl z => rounds (fun j u => f (tl * (B : Int) + j) u) true B z) true m v := by
    intro m
    induction m with
    | zero => intro _ _; rfl
    | succ m ihm =>
        intro v fv
        simp only [rounds]
        rw [ihm v fv]
        have fprev : D.fits (rounds (fun tl z => rounds (fun j u => f (tl * (B : Int) + j) u) true B z) true m v) :=
          rounds_pres D.fits (fun tl z => rounds (fun j u => f (tl * (B : Int) + j) u) true B z) htileFit true m v fv
        exact rounds_comm_rev D.fits f hfit hcomm (fun j => (m : Int) * (B : Int) + j) B _ fprev
          (fun i j _ _ hne => by omega)
  have houterRev :
      rounds (fun tl z => rounds (fun j u => f (tl * (B : Int) + j) u) true B z) false K w =
      rounds (fun tl z => rounds (fun j u => f (tl * (B : Int) + j) u) true B z) true K w := by
    let g : Int → World → World := fun tl v => rounds (fun j z => f (tl * (B : Int) + j) z) true B v
    have hgcomm : ∀ t1 t2 : Int, ∀ v, D.fits v → t1 ≠ t2 → g t1 (g t2 v) = g t2 (g t1 v) := by
      intro t1 t2 v fv hne
      exact (rounds_comm_swap_blocks D.fits f hfit hcomm
        (fun j => t2 * (B : Int) + j) (fun j => t1 * (B : Int) + j) B B v fv
        (fun i j hi hj heq => hne (tile_idx_inj B t2 t1 i j hi hj heq).1.symm))
    exact rounds_comm_rev D.fits g htileFit hgcomm (fun tl => tl) K w fw (fun _ _ _ _ hne => by omega)
  exact ⟨hflat, by rw [hflat, hinnerRev K w fw], by rw [hflat, houterRev]⟩

/-- **strided / warp-interleaved `rounds` soundness (`rounds_stride_split`).**
    for any `St.stridedIndep`-certified loop body of trip count `K * B`, executing in grid-stride /
    warp-interleaved order `outer j < B { inner t < K { body(t * B + j) } }` is bit-identical to the flat loop -/
theorem rounds_stride_split (D : Decl) (L : Looks) (x : String) (s : St)
    (ok : s.ok D = true) (hind : s.stridedIndep D x = true)
    (r : Names) (t : Tables) (ht : StridedTables t)
    (hsnd : ∀ k v, D.fits v → s.sound D L (r.put x k) t v)
    (K B : Nat) (w : World) (fw : D.fits w) :
    let f : Int → World → World := fun k v => s.run D L (r.put x k) t v
    rounds f true (K * B) w =
    rounds (fun j v => rounds (fun tl z => f (tl * (B : Int) + j) z) true K v) true B w := by
  intro f
  have hfit : ∀ k v, D.fits v → D.fits (f k v) := fun k v fv =>
    run_fits D L s ok (r.put x k) t v fv (hsnd k v fv)
  have hcomm : ∀ j k v, D.fits v → j ≠ k → f j (f k v) = f k (f j v) := fun j k v fv hne =>
    stridedIndep_comm D L x s ok hind r t ht v fv k j (Ne.symm hne)
      (hsnd k v fv) (hsnd j v fv) (hsnd j _ (hfit k v fv)) (hsnd k _ (hfit j v fv))
  rw [rounds_tile_split f K B w]
  exact rounds_comm_transpose D.fits f hfit hcomm (fun tl j => tl * (B : Int) + j) K B w fw
    (fun a1 a2 b1 b2 _ _ hb1 hb2 hne heq => by
      have ⟨ha, hb⟩ := tile_idx_inj B a1 a2 b1 b2 hb1 hb2 heq
      rcases hne with h | h <;> omega)

/-- **2-color red-black / checkerboard parallel split (`rounds_even_odd_split`).**
    for any `St.stridedIndep` loop of trip count `2 * N`, executing all even lanes `2*i` then all odd lanes
    `2*i+1` (or odd then even) is bit-identical to sequential `0..2N-1`, and each color half commutes internally -/
theorem rounds_even_odd_split (D : Decl) (L : Looks) (x : String) (s : St)
    (ok : s.ok D = true) (hind : s.stridedIndep D x = true)
    (r : Names) (t : Tables) (ht : StridedTables t)
    (hsnd : ∀ k v, D.fits v → s.sound D L (r.put x k) t v)
    (N : Nat) (w : World) (fw : D.fits w) :
    let f : Int → World → World := fun k v => s.run D L (r.put x k) t v
    let evenPass := fun v => rounds (fun i z => f (2 * i) z) true N v
    let oddPass  := fun v => rounds (fun i z => f (2 * i + 1) z) true N v
    rounds f true (2 * N) w = oddPass (evenPass w) ∧
    rounds f true (2 * N) w = evenPass (oddPass w) ∧
    rounds (fun i z => f (2 * i) z) false N w = evenPass w ∧
    rounds (fun i z => f (2 * i + 1) z) false N w = oddPass w := by
  intro f evenPass oddPass
  have hfit : ∀ k v, D.fits v → D.fits (f k v) := fun k v fv =>
    run_fits D L s ok (r.put x k) t v fv (hsnd k v fv)
  have hcomm : ∀ j k v, D.fits v → j ≠ k → f j (f k v) = f k (f j v) := fun j k v fv hne =>
    stridedIndep_comm D L x s ok hind r t ht v fv k j (Ne.symm hne)
      (hsnd k v fv) (hsnd j v fv) (hsnd j _ (hfit k v fv)) (hsnd k _ (hfit j v fv))
  have hmul : 2 * N = N * 2 := Nat.mul_comm 2 N
  have hstr := rounds_stride_split D L x s ok hind r t ht hsnd N 2 w fw
  rw [← hmul] at hstr
  have heq_eo : rounds f true (2 * N) w = oddPass (evenPass w) := by
    rw [hstr]
    dsimp only [f, evenPass, oddPass]
    simp only [rounds, Int.natCast_zero, Int.natCast_one, Int.add_zero]
    have h1 : (fun tl z => s.run D L (r.put x (tl * ((2 : Nat) : Int))) t z) =
              (fun i z => s.run D L (r.put x (2 * i)) t z) := by
      funext i z; rw [show ((2 : Nat) : Int) = 2 from rfl, Int.mul_comm]
    have h2 : (fun tl z => s.run D L (r.put x (tl * ((2 : Nat) : Int) + 1)) t z) =
              (fun i z => s.run D L (r.put x (2 * i + 1)) t z) := by
      funext i z; rw [show ((2 : Nat) : Int) = 2 from rfl, Int.mul_comm]
    rw [h1, h2]
  have heq_oe : oddPass (evenPass w) = evenPass (oddPass w) :=
    rounds_comm_swap_blocks D.fits f hfit hcomm (fun i => 2 * i) (fun i => 2 * i + 1) N N w fw
      (fun i j _ _ => by omega)
  have hevenRev : rounds (fun i z => f (2 * i) z) false N w = evenPass w :=
    rounds_comm_rev D.fits f hfit hcomm (fun i => 2 * i) N w fw (fun _ _ _ _ hne => by omega)
  have hoddRev : rounds (fun i z => f (2 * i + 1) z) false N w = oddPass w :=
    rounds_comm_rev D.fits f hfit hcomm (fun i => 2 * i + 1) N w fw (fun _ _ _ _ hne => by omega)
  exact ⟨heq_eo, by rw [heq_eo, heq_oe], hevenRev, hoddRev⟩

/-- **2-color dependent red-black symplectic wave theorem (`rounds_rb_half_comm`).**
    even when red (`sRed`) and black (`sBlack`) sweeps depend on each other's neighbor cells (so red and black
    do not commute across colors), certifying `stridedIndep` on each half guarantees full intra-color
    parallelism (forward == reverse within red, forward == reverse within black) AND exact `St.back` reversibility
    of the composite 2-color wave step `seq (each true i N sRed) (each true i N sBlack)` -/
theorem rounds_rb_half_comm (D : Decl) (L : Looks) (x : String) (N : Ex) (sRed sBlack : St)
    (okR : (St.each true x N sRed).ok D = true) (okB : (St.each true x N sBlack).ok D = true)
    (hRed : sRed.stridedIndep D x = true) (hBlack : sBlack.stridedIndep D x = true)
    (r : Names) (t : Tables) (ht : StridedTables t) (w : World) (fw : D.fits w)
    (hsndR : ∀ k v, D.fits v → sRed.sound D L (r.put x k) t v)
    (hsndB : ∀ k v, D.fits v → sBlack.sound D L (r.put x k) t v) :
    let n := (N.val r t w).toNat
    let w1 := (St.each true x N sRed).run D L r t w
    let wave := St.seq (St.each true x N sRed) (St.each true x N sBlack)
    rounds (fun k v => sRed.run D L (r.put x k) t v) false n w =
      rounds (fun k v => sRed.run D L (r.put x k) t v) true n w ∧
    rounds (fun k v => sBlack.run D L (r.put x k) t v) false n w1 =
      rounds (fun k v => sBlack.run D L (r.put x k) t v) true n w1 ∧
    wave.back.run D L r t (wave.run D L r t w) = w := by
  intro n w1 wave
  have okRs : sRed.ok D = true := by simp only [St.ok, Bool.and_eq_true] at okR; exact okR.1
  have okBs : sBlack.ok D = true := by simp only [St.ok, Bool.and_eq_true] at okB; exact okB.1
  have hsndAll : ∀ (st : St) (okS : st.ok D = true)
      (hs : ∀ k v, D.fits v → st.sound D L (r.put x k) t v) (m : Nat) (v : World),
      D.fits v → all_rounds (fun k z => st.sound D L (r.put x k) t z)
        (fun k z => st.run D L (r.put x k) t z) true m v := by
    intro st okS hs m v fv
    induction m with
    | zero => trivial
    | succ m ihm =>
        refine ⟨ihm, hs m _ ?_⟩
        exact rounds_pres D.fits (fun k z => st.run D L (r.put x k) t z)
          (fun k z hz => run_fits D L st okS (r.put x k) t z hz (hs k z hz)) true m v fv
  have hsoundR : (St.each true x N sRed).sound D L r t w := hsndAll sRed okRs hsndR n w fw
  have fw1 : D.fits w1 := run_fits D L (St.each true x N sRed) okR r t w fw hsoundR
  have hsoundB : (St.each true x N sBlack).sound D L r t w1 :=
    hsndAll sBlack okBs hsndB (N.val r t w1).toNat w1 fw1
  have hwaveOk : wave.ok D = true := by
    show ((St.each true x N sRed).ok D && (St.each true x N sBlack).ok D) = true
    rw [okR, okB]; rfl
  have hwaveSound : wave.sound D L r t w := ⟨hsoundR, hsoundB⟩
  exact ⟨rounds_stridedIndep_rev D L x sRed okRs hRed r t ht hsndR n w fw,
         rounds_stridedIndep_rev D L x sBlack okBs hBlack r t ht hsndB n w1 fw1,
         returns D L wave hwaveOk r t w fw hwaveSound⟩

section tiled_rb_witnesses
private def trbDecl : Decl :=
  [⟨"h", ⟨-2^63, 2^64⟩, ["k"], none, "int64_t", ""⟩,
   ⟨"p", ⟨-2^63, 2^64⟩, ["k"], none, "int64_t", ""⟩,
   ⟨"g", ⟨-2^63, 2^64⟩, ["y", "x"], none, "int64_t", ""⟩,
   ⟨"q", ⟨-2^63, 2^64⟩, ["y", "x"], none, "int64_t", ""⟩]

/-- kernel witness: tiled `256×64` (`t*64+j`, `(t<<6)+j`), tiled `512×32` (`t*32+j`, `(t<<5)+j`),
    1d 2-color red-black symplectic stencil (`2*i` / `2*i+1`), and 2d checkerboard `(y, 2*k + (y & 1))`
    are all certified `St.stridedIndep` -/
theorem stridedIndep_tiled_rb_witness :
    let idx64Mul := Ex.seen "+" [.seen "*" [.var "t", .num 64], .var "j"]
    let idx64Sh  := Ex.seen "+" [.seen "<<" [.var "t", .num 6], .var "j"]
    let idx32Sh  := Ex.seen "+" [.seen "<<" [.var "t", .num 5], .var "j"]
    let tile64Mul : St := .act .add "h" [idx64Mul] (.at "p" [idx64Mul])
    let tile64Sh  : St := .act .add "h" [idx64Sh] (.at "p" [idx64Sh])
    let tile32Sh  : St := .act .add "h" [idx32Sh] (.at "p" [idx32Sh])
    let rbRed1D   : St := .act .add "h" [.seen "*" [.num 2, .var "i"]] (.at "p" [.seen "*" [.num 2, .var "i"]])
    let rbBlack1D : St := .act .add "p" [.seen "+" [.seen "*" [.num 2, .var "i"], .num 1]]
      (.seen ">>" [.seen "+" [.at "h" [.seen "*" [.num 2, .var "i"]],
                              .at "h" [.seen "+" [.seen "*" [.num 2, .var "i"], .num 2]]], .num 2])
    let cb2D : St := .act .add "g" [.var "y", .seen "+" [.seen "*" [.num 2, .var "k"], .seen "&" [.var "y", .num 1]]]
      (.at "q" [.var "y", .seen "+" [.seen "*" [.num 2, .var "k"], .seen "&" [.var "y", .num 1]]])
    tile64Mul.stridedIndep trbDecl "j" = true ∧
    tile64Mul.stridedIndep trbDecl "t" = true ∧
    tile64Sh.stridedIndep trbDecl "j" = true ∧
    tile64Sh.stridedIndep trbDecl "t" = true ∧
    tile32Sh.stridedIndep trbDecl "j" = true ∧
    tile32Sh.stridedIndep trbDecl "t" = true ∧
    rbRed1D.stridedIndep trbDecl "i" = true ∧
    rbBlack1D.stridedIndep trbDecl "i" = true ∧
    cb2D.stridedIndep trbDecl "k" = true ∧
    (St.each true "k" (.num 64) cb2D).stridedIndep trbDecl "y" = true := by
  decide +kernel
end tiled_rb_witnesses

/-! ### Tiling, red-black, offset-ring borrow & control-flow edge-case hardening (Round 9) -/

/-- **zero trip-count edge cases (`rounds_zero_edge_cases`).**
    exact identity behavior for `rounds`, `K × B` tiling, transposed striding, and 2-color even/odd splits
    whenever `K = 0`, `B = 0`, or `N = 0` -/
theorem rounds_zero_edge_cases (f : Int → World → World) (K B : Nat) (w : World) :
    rounds f true 0 w = w ∧
    rounds f false 0 w = w ∧
    rounds f true (0 * B) w = w ∧
    rounds (fun t v => rounds (fun j z => f (t * (B : Int) + j) z) true B v) true 0 w = w ∧
    rounds f true (K * 0) w = w ∧
    rounds (fun t v => rounds (fun j z => f (t * (0 : Int) + j) z) true 0 v) true K w = w ∧
    rounds (fun j v => rounds (fun t z => f (t * (0 : Int) + j) z) true K v) true 0 w = w ∧
    rounds (fun j v => rounds (fun t z => f (t * (B : Int) + j) z) true 0 v) true B w = w ∧
    rounds f true (2 * 0) w = w ∧
    rounds (fun i z => f (2 * i + 1) z) true 0 (rounds (fun i z => f (2 * i) z) true 0 w) = w := by
  have hId : ∀ m : Nat, rounds (fun _ v => v) true m w = w := by
    intro m; induction m with
    | zero => rfl
    | succ m ih => exact ih
  refine ⟨rfl, rfl, by simp [rounds], rfl, by simp [rounds], by simpa [rounds] using hId K, rfl, by simpa [rounds] using hId B, rfl, rfl⟩

/-- **zero & negative trip-count loop hardening (`each_nonpos_trip_id`).**
    any `St.each u x N s` whose bound evaluates to `≤ 0` (e.g. `0`, `-1`, `-100`) is an exact identity on
    `St.run`, `St.back.run`, `St.sound`, and `St.left` -/
theorem each_nonpos_trip_id (D : Decl) (L : Looks) (u : Bool) (x : String) (N : Ex) (s : St)
    (r : Names) (t : Tables) (w : World) (hnp : N.val r t w ≤ 0) :
    (St.each u x N s).run D L r t w = w ∧
    (St.each u x N s).back.run D L r t w = w ∧
    (St.each u x N s).sound D L r t w ∧
    (St.each u x N s).left D L r t w := by
  have hz : (N.val r t w).toNat = 0 := by omega
  cases u <;> simp only [St.run, St.back, St.sound, St.left, hz, rounds, all_rounds, and_self]

/-- **offset closed-ring `borrow` guard (`lend_offset_ring_guard`).**
    (1) any sound non-empty `borrow a[n] { s }` from `D.originWorld` forces `(D.reg a).ring.hasZero = true` and
        `(D.reg a).origin = 0` (rejecting offset closed rings like `10..<20`, `100..<197`, `-200..<0` as `lent` targets);
    (2) whenever `(D.reg a).ring.hasZero = true` and `s` is strung in `a`, `borrow a[n] { s }` from `D.originWorld`
        elides all runtime asks (`St.left`), is `St.sound`, keeps every register (including offset closed rings `b ≠ a`)
        in-ring, leaves untouched offset-ring registers `b ∉ s.writes` bit-identical to `(D.reg b).origin`, restores `a` to `0`,
        and returns bit-identically to `D.originWorld` under `St.back` -/
theorem lend_offset_ring_guard (D : Decl) (L : Looks) (a : String) (n : Nat) (s : St)
    (hwf : D.wf = true) (ok : s.ok D = true) (r : Names) (t : Tables) :
    (0 < n → (St.lend a n s).sound D L r t D.originWorld →
      (D.reg a).ring.hasZero = true ∧ (D.reg a).origin = 0) ∧
    ((D.reg a).ring.hasZero = true → s.strung D a = true → s.left D L r t D.originWorld →
      (St.lend a n s).left D L r t D.originWorld ∧
      (St.lend a n s).sound D L r t D.originWorld ∧
      (St.lend a n s).back.run D L r t ((St.lend a n s).run D L r t D.originWorld) = D.originWorld ∧
      (∀ k : Nat, k < n → (St.lend a n s).run D L r t D.originWorld a [(k : Int)] = 0) ∧
      (∀ b i, (D.reg b).ring.lo ≤ (St.lend a n s).run D L r t D.originWorld b i ∧
              (St.lend a n s).run D L r t D.originWorld b i < (D.reg b).ring.lo + (D.reg b).ring.m) ∧
      (∀ b, b ∉ s.writes → ∀ i, (St.lend a n s).run D L r t D.originWorld b i = (D.reg b).origin)) := by
  have hfits : D.fits D.originWorld := originWorld_fits D hwf
  constructor
  · intro hn hsnd
    have hpos : 0 < (D.reg a).ring.m := wf_all_reg_pos D hwf a
    have hhas : (D.reg a).ring.hasZero = true := by
      cases h : (D.reg a).ring.hasZero with
      | true => rfl
      | false => exact False.elim (lend_shifted_unsat D L a n s hn hpos h r t D.originWorld hfits hsnd)
    have horig : (D.reg a).origin = 0 := by
      simp only [Ring.hasZero, Bool.and_eq_true, decide_eq_true_eq] at hhas
      exact origin_eq_zero (D.reg a) hhas.1 hhas.2
    exact ⟨hhas, horig⟩
  · intro hhas hstr hl
    have horig : (D.reg a).origin = 0 := by
      simp only [Ring.hasZero, Bool.and_eq_true, decide_eq_true_eq] at hhas
      exact origin_eq_zero (D.reg a) hhas.1 hhas.2
    have hza : ∀ k : Nat, k < n → D.originWorld a [(k : Int)] = 0 := fun _ _ => horig
    have hsnd : s.sound D L r t D.originWorld := left_sound D L s ok r t D.originWorld hfits hl
    have hra : ∀ k : Nat, k < n → s.run D L r t D.originWorld a [(k : Int)] = 0 :=
      strung_nothing D L a n s ok hstr r t D.originWorld hfits hza hsnd
    have hlLend : (St.lend a n s).left D L r t D.originWorld := ⟨hza, hl, Or.inl hstr⟩
    have hsLend : (St.lend a n s).sound D L r t D.originWorld := ⟨hza, hsnd, hra⟩
    have okLend : (St.lend a n s).ok D = true := ok
    refine ⟨hlLend, hsLend,
      originWorld_returns_left D L (St.lend a n s) hwf okLend r t hlLend,
      hra,
      fun b i => originWorld_in_ring D L (St.lend a n s) hwf okLend r t hsLend b i,
      fun b hnw i => by
        change s.run D L r t D.originWorld b i = D.originWorld b i
        exact congrFun (run_keeps D L b s hnw r t D.originWorld) i⟩

/-- `St.preserves` is closed under `St.once` when the clocked register `b ≠ a` (completing all control-flow wrappers) -/
theorem preserves_once (D : Decl) (a b : String) (out : Bool) (i : List Ex) (c : Ex) (s : St)
    (hne : b ≠ a) (h : s.preserves D a = true) : (St.once out b i c s).preserves D a = true := by
  unfold St.preserves at h ⊢
  have hge : s.size * 2 + 2 ≤ (1 + s.size) * 2 + 1 := by omega
  have hba : (b != a) = true := bne_iff_ne.mpr hne
  change preservesList D (((1 + s.size) * 2 + 1) + 1) a true [St.once out b i c s] = true
  rw [preservesList]; simp only [Bool.or_eq_true, Bool.and_eq_true]
  right; left
  refine ⟨Or.inr ⟨hba, preservesList_mono D _ _ a true s.flat hge h⟩, ?_⟩
  rw [preservesList]; simp

/-- **nested `borrow` inside `when` (`lend_under_when_returns`).**
    both taken (`c ≠ 0`) and skipped (`c = 0`) branches of `when c { borrow a[n] { s } }` with strung `s`
    elide all runtime asks (`St.left`), satisfy `St.sound`, keep `a[0..n-1] = 0`, and return under `St.back` -/
theorem lend_under_when_returns (D : Decl) (L : Looks) (c : Ex) (a : String) (n : Nat) (s : St)
    (ok : (St.when c (St.lend a n s)).ok D = true) (hstr : s.strung D a = true)
    (r : Names) (t : Tables) (w : World) (fits : D.fits w)
    (hza : ∀ k : Nat, k < n → w a [(k : Int)] = 0)
    (hl : c.val r t w ≠ 0 → s.left D L r t w) :
    (St.when c (St.lend a n s)).left D L r t w ∧
    (St.when c (St.lend a n s)).sound D L r t w ∧
    (∀ k : Nat, k < n → (St.when c (St.lend a n s)).run D L r t w a [(k : Int)] = 0) ∧
    (St.when c (St.lend a n s)).back.run D L r t ((St.when c (St.lend a n s)).run D L r t w) = w := by
  have oks : s.ok D = true := by simp only [St.ok, Bool.and_eq_true] at ok; exact ok.1
  have hleft : (St.when c (St.lend a n s)).left D L r t w := fun hc => ⟨hza, hl hc, Or.inl hstr⟩
  have hsnd : (St.when c (St.lend a n s)).sound D L r t w := left_sound D L _ ok r t w fits hleft
  have hzero : ∀ k : Nat, k < n → (St.when c (St.lend a n s)).run D L r t w a [(k : Int)] = 0 := by
    intro k hk
    simp only [St.run]
    split
    · rename_i hc
      exact strung_nothing D L a n s oks hstr r t w fits hza (left_sound D L s oks r t w fits (hl hc)) k hk
    · exact hza k hk
  exact ⟨hleft, hsnd, hzero, returns_left D L _ ok r t w fits hleft⟩

/-- **nested `borrow` inside `let` (`lend_under_let_returns`).**
    `let x = e; borrow a[n] { s }` with strung `s` elides all runtime asks (`St.left`), satisfies `St.sound`,
    restores `a[0..n-1] = 0`, and returns bit-identically under `St.back` -/
theorem lend_under_let_returns (D : Decl) (L : Looks) (x : String) (e : Ex) (a : String) (n : Nat) (s : St)
    (ok : (St.let x e (St.lend a n s)).ok D = true) (hstr : s.strung D a = true)
    (r : Names) (t : Tables) (w : World) (fits : D.fits w)
    (hza : ∀ k : Nat, k < n → w a [(k : Int)] = 0)
    (hl : s.left D L (r.put x (e.val r t w)) t w) :
    (St.let x e (St.lend a n s)).left D L r t w ∧
    (St.let x e (St.lend a n s)).sound D L r t w ∧
    (∀ k : Nat, k < n → (St.let x e (St.lend a n s)).run D L r t w a [(k : Int)] = 0) ∧
    (St.let x e (St.lend a n s)).back.run D L r t ((St.let x e (St.lend a n s)).run D L r t w) = w := by
  have oks : s.ok D = true := by simp only [St.ok, Bool.and_eq_true] at ok; exact ok.1
  have hleft : (St.let x e (St.lend a n s)).left D L r t w := ⟨hza, hl, Or.inl hstr⟩
  have hsnd : (St.let x e (St.lend a n s)).sound D L r t w := left_sound D L _ ok r t w fits hleft
  have hzero : ∀ k : Nat, k < n → (St.let x e (St.lend a n s)).run D L r t w a [(k : Int)] = 0 :=
    strung_nothing D L a n s oks hstr (r.put x (e.val r t w)) t w fits hza
      (left_sound D L s oks (r.put x (e.val r t w)) t w fits hl)
  exact ⟨hleft, hsnd, hzero, returns_left D L _ ok r t w fits hleft⟩

/-- **nested `borrow` inside `once` (`lend_under_once_returns`).**
    `once b[i] when c { borrow a[n] { s } }` with `b ≠ a` and strung `s` certifies `(once ...).strung D a = true`,
    elides all runtime borrow asks (`St.left`), restores `a[0..n-1] = 0`, and returns bit-identically under `St.back` -/
theorem lend_under_once_returns (D : Decl) (L : Looks) (b : String) (i : List Ex) (c : Ex)
    (a : String) (n : Nat) (s : St)
    (hne : b ≠ a) (ok : (St.once true b i c (St.lend a n s)).ok D = true)
    (hstr : s.strung D a = true)
    (r : Names) (t : Tables) (w : World) (fits : D.fits w)
    (hza : ∀ k : Nat, k < n → w a [(k : Int)] = 0)
    (hclk : let p := vals r t w i; let now := D.now r t w b p
            now ≠ D.before b ∧ w b p ≠ now ∧ (D.reg b).ring.fit now = now)
    (hl : let p := vals r t w i; let now := D.now r t w b p
          w b p = D.before b ∧ c.val r t w ≠ 0 → s.left D L r t (w.put b p now)) :
    (St.once true b i c (St.lend a n s)).strung D a = true ∧
    (St.once true b i c (St.lend a n s)).left D L r t w ∧
    (∀ k : Nat, k < n → (St.once true b i c (St.lend a n s)).run D L r t w a [(k : Int)] = 0) ∧
    (St.once true b i c (St.lend a n s)).back.run D L r t
      ((St.once true b i c (St.lend a n s)).run D L r t w) = w := by
  have hstrOuter : (St.once true b i c (St.lend a n s)).strung D a = true :=
    preserves_once D a b true i c (St.lend a n s) hne (preserves_lend_other D a a n s hstr)
  have hleft : (St.once true b i c (St.lend a n s)).left D L r t w := by
    refine ⟨hclk.1, hclk.2.1, hclk.2.2, fun htrig => ?_⟩
    have hza' : ∀ k : Nat, k < n → (w.put b (vals r t w i) (D.now r t w b (vals r t w i))) a [(k : Int)] = 0 := by
      intro k hk
      simp only [World.put, hne.symm, ite_false]
      exact hza k hk
    exact ⟨hza', hl htrig, Or.inl hstr⟩
  have hsnd : (St.once true b i c (St.lend a n s)).sound D L r t w := left_sound D L _ ok r t w fits hleft
  have hzero : ∀ k : Nat, k < n → (St.once true b i c (St.lend a n s)).run D L r t w a [(k : Int)] = 0 :=
    strung_nothing D L a n _ ok hstrOuter r t w fits hza hsnd
  exact ⟨hstrOuter, hleft, hzero, returns_left D L _ ok r t w fits hleft⟩

section hardening_r09_witnesses
private def r09Decl : Decl :=
  [⟨"off10", ⟨10, 10⟩, ["k"], none, "int32_t", ""⟩,
   ⟨"off100", ⟨100, 97⟩, ["k"], none, "int32_t", ""⟩,
   ⟨"clk", ⟨0, 2^32⟩, ["k"], some ⟨0, Ex.num 1⟩, "uint32_t", ""⟩,
   ⟨"t1", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩,
   ⟨"t2", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩]

/-- kernel regression witness: `St.lendZeroOk` rejects offset rings as `lent` targets while accepting `t1`/`t2`
    alongside offset-ring updates, and `St.preserves`/`St.strung` certifies `lend` nested inside `once`, `when`, and `let` -/
theorem hardening_r09_witness :
    let body : St :=
      .seq (.act .flip "t1" [.num 0] (.at "off10" [.var "k"]))
      (.seq (.act .add "off100" [.var "k"] (.at "t1" [.num 0]))
            (.act .flip "t1" [.num 0] (.at "off10" [.var "k"])))
    let nested : St := .once true "clk" [.var "k"] (.num 1)
      (.when (.seen "==" [.seen "&" [.var "k", .num 1], .num 0])
        (.let "z" (.at "off10" [.var "k"])
          (.lend "t1" 1 body)))
    let badLend : St := .lend "off10" 1 .skip
    r09Decl.wf = true ∧
    (r09Decl.reg "off10").origin = 10 ∧
    (r09Decl.reg "off100").origin = 100 ∧
    (r09Decl.reg "t1").origin = 0 ∧
    badLend.lendZeroOk r09Decl = false ∧
    nested.lendZeroOk r09Decl = true ∧
    nested.strung r09Decl "t1" = true ∧
    body.strung r09Decl "t1" = true ∧
    nested.back.strung r09Decl "t1" = true := by
  decide +kernel
end hardening_r09_witnesses

/-! ### World extension (`extends`) monotonicity & shared immutable `N4` slab commutation (Round 13) -/

/-- all register names whose declarations (`D.reg`) are consulted by `s` (writes, stamps, and `given` handed sets) -/
def St.declRefs : St → List String
  | .skip => []
  | .act _ a _ _ => [a]
  | .swap a _ b _ | .trade a _ _ b _ _ => [a, b]
  | .seq s u => s.declRefs ++ u.declRefs
  | .when _ s | .let _ _ s | .each _ _ _ s | .lend _ _ s => s.declRefs
  | .once _ a _ _ s => a :: s.declRefs
  | .given _ _ R _ s => R ++ s.declRefs

theorem writes_sub_declRefs : ∀ (s : St) {a : String}, a ∈ s.writes → a ∈ s.declRefs
  | .skip, _, h => h
  | .act _ _ _ _, _, h => h
  | .swap _ _ _ _, _, h => h
  | .trade _ _ _ _ _ _, _, h => h
  | .seq s u, _, h => by
      simp only [St.writes, St.declRefs, List.mem_append] at h ⊢
      exact h.elim (Or.inl ∘ writes_sub_declRefs s) (Or.inr ∘ writes_sub_declRefs u)
  | .when _ s, _, h | .let _ _ s, _, h | .each _ _ _ s, _, h | .lend _ _ s, _, h =>
      writes_sub_declRefs s h
  | .once _ _ _ _ s, _, h => by
      simp only [St.writes, St.declRefs, List.mem_cons] at h ⊢
      exact h.elim Or.inl (Or.inr ∘ writes_sub_declRefs s)
  | .given _ _ _ _ s, _, h => by
      simp only [St.writes, St.declRefs, List.mem_append] at h ⊢
      exact Or.inr (writes_sub_declRefs s h)

private theorem find_append_left {α : Type} (p : α → Bool) :
    ∀ (l1 l2 : List α), (∃ x ∈ l1, p x = true) → (l1 ++ l2).find? p = l1.find? p
  | [], _, ⟨_, h, _⟩ => by cases h
  | x :: xs, l2, hex => by
      simp only [List.cons_append, List.find?]
      cases hpx : p x
      · simp only
        apply find_append_left p xs l2
        obtain ⟨y, hy, hpy⟩ := hex
        simp only [List.mem_cons] at hy
        rcases hy with rfl | hmem
        · rw [hpx] at hpy; cases hpy
        · exact ⟨y, hmem, hpy⟩
      · rfl

private theorem find_append_none_right {α : Type} (p : α → Bool) :
    ∀ (l1 l2 : List α), (∀ y ∈ l2, p y = false) → (l1 ++ l2).find? p = l1.find? p
  | [], l2, h => by
      simp only [List.nil_append, List.find?]
      induction l2 with
      | nil => rfl
      | cons y ys ih =>
          simp only [List.find?, h y (by simp)]
          exact ih (fun z hz => h z (by simp [hz]))
  | x :: xs, l2, h => by
      simp only [List.cons_append, List.find?]
      cases p x
      · exact find_append_none_right p xs l2 h
      · rfl

/-- **`Decl` extension lookup preservation (`extends_reg_eq`).**
    every register declared in base `D1` resolves identically in `D1 ++ D2` -/
theorem extends_reg_eq (D1 D2 : Decl) (a : String) (h : a ∈ D1.map (·.name)) :
    (D1 ++ D2).reg a = D1.reg a := by
  unfold Decl.reg
  rw [List.mem_map] at h
  obtain ⟨r, hr, hname⟩ := h
  rw [find_append_left _ D1 D2 ⟨r, hr, by simp [hname]⟩]

/-- any register name absent from extension `D2` resolves identically in `D1 ++ D2` and `D1` -/
theorem extends_reg_eq_disj (D1 D2 : Decl) (a : String) (h : a ∉ D2.map (·.name)) :
    (D1 ++ D2).reg a = D1.reg a := by
  unfold Decl.reg
  rw [find_append_none_right _ D1 D2]
  intro r hr
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro heq
  exact h (List.mem_map.mpr ⟨r, hr, heq⟩)

private theorem noDupNames_append :
    ∀ (l1 l2 : List String), noDupNames l1 = true → noDupNames l2 = true →
      (∀ x ∈ l1, x ∉ l2) → noDupNames (l1 ++ l2) = true
  | [], l2, _, h2, _ => h2
  | x :: xs, l2, h1, h2, hdisj => by
      simp only [List.cons_append, noDupNames, Bool.and_eq_true] at h1 ⊢
      have hx1 : x ∉ xs := by simpa using h1.1
      have hx2 : x ∉ l2 := hdisj x (by simp)
      refine ⟨by simp [hx1, hx2],
              noDupNames_append xs l2 h1.2 h2 (fun y hy => hdisj y (by simp [hy]))⟩

/-- extending a well-formed base `D1` with a disjoint well-formed extension `D2` yields a well-formed `D1 ++ D2` -/
theorem extends_wf (D1 D2 : Decl) (h1 : D1.wf = true) (h2 : D2.wf = true)
    (hdisj : apart (D1.map (·.name)) (D2.map (·.name)) = true) :
    (D1 ++ D2).wf = true := by
  unfold Decl.wf at h1 h2 ⊢
  simp only [Bool.and_eq_true, List.all_eq_true, List.map_append, List.mem_append] at h1 h2 ⊢
  refine ⟨noDupNames_append _ _ h1.1 h2.1 (fun x hx hx2 => apart_not hdisj hx2 hx), ?_⟩
  intro r hr
  exact hr.elim (h1.2 r) (h2.2 r)

private theorem list_all_ext {α : Type} {f g : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, f x = g x) → l.all f = l.all g
  | [], _ => rfl
  | x :: xs, h => by
      simp only [List.all_cons, h x (by simp), list_all_ext xs (fun y hy => h y (by simp [hy]))]

private theorem extends_still (D1 D2 : Decl) (R : List String) (s : St)
    (hR : apart R (D2.map (·.name)) = true) :
    s.still (D1 ++ D2) R = s.still D1 R := by
  have hreg : ∀ b ∈ R, (D1 ++ D2).reg b = D1.reg b := fun b hb =>
    extends_reg_eq_disj D1 D2 b (fun hm => apart_not hR hm hb)
  have hreads : ∀ b ∈ R, (D1 ++ D2).reads b = D1.reads b := fun b hb => by
    unfold Decl.reads; rw [hreg b hb]
  have hnames : ∀ b ∈ R, (D1 ++ D2).names b = D1.names b := fun b hb => by
    unfold Decl.names; rw [hreg b hb]
  have hsees : ∀ b ∈ R, (D1 ++ D2).sees b = D1.sees b := fun b hb => by
    unfold Decl.sees; rw [hreg b hb]
  induction s with
  | skip => rfl
  | act _ a _ _ =>
      simp only [St.still]; congr 1
      exact list_all_ext R (fun b hb => by rw [hreads b hb])
  | swap a _ b _ | trade a _ _ b _ _ =>
      simp only [St.still]; congr 1
      exact list_all_ext R (fun c hc => by rw [hreads c hc])
  | seq s u ihs ihu => simp only [St.still, ihs, ihu]
  | when _ s ih | lend _ _ s ih => simp only [St.still, ih]
  | «let» _ _ s ih | each _ _ _ s ih =>
      simp only [St.still, ih]; congr 1
      exact list_all_ext R (fun b hb => by rw [hnames b hb])
  | once _ _ _ _ s ih =>
      simp only [St.still, ih]; congr 1
      exact list_all_ext R (fun b hb => by rw [hreads b hb])
  | given _ _ _ _ s ih =>
      simp only [St.still, ih]; congr 1
      exact list_all_ext R (fun b hb => by rw [hsees b hb])

/-- **`Decl` extension `St.ok` monotonicity (`extends_ok`).**
    any step `s` whose declaration references are disjoint from fresh extension `D2` preserves `St.ok` identically -/
theorem extends_ok (D1 D2 : Decl) (s : St)
    (hdisj : apart s.declRefs (D2.map (·.name)) = true) :
    s.ok (D1 ++ D2) = s.ok D1 := by
  have hreg : ∀ a ∈ s.declRefs, (D1 ++ D2).reg a = D1.reg a := fun a ha =>
    extends_reg_eq_disj D1 D2 a (fun hm => apart_not hdisj hm ha)
  induction s with
  | skip => rfl
  | act o a i e =>
      simp only [St.ok, hreg a (by simp [St.declRefs])]
  | swap a i b j =>
      simp only [St.ok, hreg a (by simp [St.declRefs]), hreg b (by simp [St.declRefs])]
  | trade _ _ _ _ _ _ => rfl
  | seq s u ihs ihu =>
      have hs : apart s.declRefs (D2.map (·.name)) = true := by
        simp only [apart, St.declRefs, List.all_append, Bool.and_eq_true] at hdisj; exact hdisj.1
      have hu : apart u.declRefs (D2.map (·.name)) = true := by
        simp only [apart, St.declRefs, List.all_append, Bool.and_eq_true] at hdisj; exact hdisj.2
      simp only [St.ok, ihs hs (fun a ha => hreg a (by simp [St.declRefs, ha])),
                 ihu hu (fun a ha => hreg a (by simp [St.declRefs, ha]))]
  | when _ s ih | «let» _ _ s ih | each _ _ _ s ih | lend _ _ s ih =>
      simp only [St.ok, ih hdisj hreg]
  | once _ a i _ s ih =>
      have ha : (D1 ++ D2).reg a = D1.reg a := hreg a (by simp [St.declRefs])
      have hs : apart s.declRefs (D2.map (·.name)) = true := by
        simp only [apart, St.declRefs, List.all_cons, Bool.and_eq_true] at hdisj; exact hdisj.2
      have hclk : (D1 ++ D2).clocked a = D1.clocked a := by unfold Decl.clocked; rw [ha]
      have hrd : (D1 ++ D2).reads a = D1.reads a := by unfold Decl.reads; rw [ha]
      simp only [St.ok, ih hs (fun b hb => hreg b (by simp [St.declRefs, hb])), hclk, hrd]
  | given _ l R ts s ih =>
      have hR : apart R (D2.map (·.name)) = true := by
        simp only [apart, St.declRefs, List.all_append, Bool.and_eq_true] at hdisj; exact hdisj.1
      have hs : apart s.declRefs (D2.map (·.name)) = true := by
        simp only [apart, St.declRefs, List.all_append, Bool.and_eq_true] at hdisj; exact hdisj.2
      have hsees : ∀ b ∈ R, (D1 ++ D2).sees b = D1.sees b := fun b hb => by
        unfold Decl.sees; rw [hreg b (by simp [St.declRefs, hb])]
      simp only [St.ok, ih hs (fun b hb => hreg b (by simp [St.declRefs, hb])), extends_still D1 D2 R s hR]
      congr 1
      exact list_all_ext R (fun b hb => by rw [hsees b hb])

/-- **`Decl` extension `St.run` equivalence & fresh-register preservation (`extends_run_eq`).**
    running a base step `s` on extended world `D1 ++ D2` yields the bit-identical world as running on `D1`,
    and leaves every fresh register `b ∈ D2` untouched -/
theorem extends_run_eq (D1 D2 : Decl) (L : Looks) (s : St)
    (hdisj : apart s.declRefs (D2.map (·.name)) = true) :
    (∀ r t w, s.run (D1 ++ D2) L r t w = s.run D1 L r t w) ∧
    (∀ r t w b, b ∈ D2.map (·.name) → s.run (D1 ++ D2) L r t w b = w b) := by
  have hrun : ∀ s : St, apart s.declRefs (D2.map (·.name)) = true →
      ∀ r t w, s.run (D1 ++ D2) L r t w = s.run D1 L r t w := by
    intro s
    induction s with
    | skip => intro _ _ _ _; rfl
    | act o a i e =>
        intro hd r t w
        have ha : (D1 ++ D2).reg a = D1.reg a :=
          extends_reg_eq_disj D1 D2 a (fun hm => apart_not hd hm (by simp [St.declRefs]))
        simp only [St.run, ha]
    | swap _ _ _ _ | trade _ _ _ _ _ _ => intro _ _ _ _; rfl
    | seq s u ihs ihu =>
        intro hd r t w
        simp only [apart, St.declRefs, List.all_append, Bool.and_eq_true] at hd
        simp only [St.run, ihs hd.1, ihu hd.2]
    | when c s ih =>
        intro hd r t w
        simp only [St.run, ih hd]
    | «let» x e s ih =>
        intro hd r t w
        simp only [St.run, ih hd]
    | each u x n s ih =>
        intro hd r t w
        simp only [St.run]
        have hf : (fun k v => s.run (D1 ++ D2) L (r.put x k) t v) = (fun k v => s.run D1 L (r.put x k) t v) := by
          funext k v; exact ih hd (r.put x k) t v
        rw [hf]
    | once out a i c s ih =>
        intro hd r t w
        have ha : (D1 ++ D2).reg a = D1.reg a :=
          extends_reg_eq_disj D1 D2 a (fun hm => apart_not hd hm (by simp [St.declRefs]))
        simp only [apart, St.declRefs, List.all_cons, Bool.and_eq_true] at hd
        have hbef : (D1 ++ D2).before a = D1.before a := by unfold Decl.before; rw [ha]
        have hnow : ∀ p, (D1 ++ D2).now r t w a p = D1.now r t w a p := fun p => by unfold Decl.now; rw [ha]
        cases out <;> simp only [St.run, hbef, hnow, ih hd.2]
    | given f l R ts s ih =>
        intro hd r t w
        simp only [apart, St.declRefs, List.all_append, Bool.and_eq_true] at hd
        have hhand : handed (D1 ++ D2) r t w R s.writes = handed D1 r t w R s.writes := by
          funext a i
          unfold handed
          by_cases haR : a ∈ R
          · have ha : (D1 ++ D2).reg a = D1.reg a :=
              extends_reg_eq_disj D1 D2 a (fun hm => apart_not hd.1 hm haR)
            have hclk : (D1 ++ D2).clocked a = D1.clocked a := by unfold Decl.clocked; rw [ha]
            have hbef : (D1 ++ D2).before a = D1.before a := by unfold Decl.before; rw [ha]
            have hnow : (D1 ++ D2).now r t w a i = D1.now r t w a i := by unfold Decl.now; rw [ha]
            simp only [haR, ↓reduceIte, hclk, hbef, hnow]
          · simp only [haR, ↓reduceIte]
        simp only [St.run, hhand, ih hd.2]
    | lend a n s ih =>
        intro hd r t w
        simp only [St.run, ih hd]
  refine ⟨hrun s hdisj, fun r t w b hb => ?_⟩
  have hnw : b ∉ s.writes := fun hw => apart_not hdisj hb (writes_sub_declRefs s hw)
  exact run_keeps (D1 ++ D2) L b s hnw r t w

/-- **`Decl` extension `St.sound` equivalence (`extends_sound_iff`).** -/
theorem extends_sound_iff (D1 D2 : Decl) (L : Looks) (s : St)
    (hdisj : apart s.declRefs (D2.map (·.name)) = true) :
    ∀ r t w, s.sound (D1 ++ D2) L r t w ↔ s.sound D1 L r t w := by
  induction s with
  | skip | act _ _ _ _ | swap _ _ _ _ => intro _ _ _; rfl
  | trade a i m b j n =>
      intro r t w
      have ha : (D1 ++ D2).reg a = D1.reg a :=
        extends_reg_eq_disj D1 D2 a (fun hm => apart_not hdisj hm (by simp [St.declRefs]))
      have hb : (D1 ++ D2).reg b = D1.reg b :=
        extends_reg_eq_disj D1 D2 b (fun hm => apart_not hdisj hm (by simp [St.declRefs]))
      simp only [St.sound, ha, hb]
  | seq s u ihs ihu =>
      intro r t w
      simp only [apart, St.declRefs, List.all_append, Bool.and_eq_true] at hdisj
      simp only [St.sound, (extends_run_eq D1 D2 L s hdisj.1).1, ihs hdisj.1, ihu hdisj.2]
  | when c s ih =>
      intro r t w
      simp only [St.sound, ih hdisj]
  | «let» x e s ih =>
      intro r t w
      simp only [St.sound, ih hdisj]
  | each u x n s ih =>
      intro r t w
      simp only [St.sound]
      have hf : (fun k v => s.run (D1 ++ D2) L (r.put x k) t v) = (fun k v => s.run D1 L (r.put x k) t v) := by
        funext k v; exact (extends_run_eq D1 D2 L s hdisj).1 (r.put x k) t v
      rw [hf]
      have hall : ∀ (m : Nat) (v : World),
          all_rounds (fun k z => s.sound (D1 ++ D2) L (r.put x k) t z) (fun k z => s.run D1 L (r.put x k) t z) u m v ↔
          all_rounds (fun k z => s.sound D1 L (r.put x k) t z) (fun k z => s.run D1 L (r.put x k) t z) u m v := by
        intro m
        cases u with
        | true =>
            induction m with
            | zero => intro _; rfl
            | succ m ihm => intro v; simp only [all_rounds]; rw [ihm v, ih hdisj]
        | false =>
            induction m with
            | zero => intro _; rfl
            | succ m ihm => intro v; simp only [all_rounds]; rw [ihm _, ih hdisj]
      exact hall (n.val r t w).toNat w
  | once out a i c s ih =>
      intro r t w
      have ha : (D1 ++ D2).reg a = D1.reg a :=
        extends_reg_eq_disj D1 D2 a (fun hm => apart_not hdisj hm (by simp [St.declRefs]))
      simp only [apart, St.declRefs, List.all_cons, Bool.and_eq_true] at hdisj
      have hbef : (D1 ++ D2).before a = D1.before a := by unfold Decl.before; rw [ha]
      have hnow : ∀ p, (D1 ++ D2).now r t w a p = D1.now r t w a p := fun p => by unfold Decl.now; rw [ha]
      cases out <;> simp only [St.sound, ha, hbef, hnow, (extends_run_eq D1 D2 L s hdisj.2).1, ih hdisj.2]
  | given f l R ts s ih =>
      intro r t w
      simp only [apart, St.declRefs, List.all_append, Bool.and_eq_true] at hdisj
      have hhand : handed (D1 ++ D2) r t w R s.writes = handed D1 r t w R s.writes := by
        funext a i; unfold handed
        by_cases haR : a ∈ R
        · have ha : (D1 ++ D2).reg a = D1.reg a :=
            extends_reg_eq_disj D1 D2 a (fun hm => apart_not hdisj.1 hm haR)
          have hclk : (D1 ++ D2).clocked a = D1.clocked a := by unfold Decl.clocked; rw [ha]
          have hbef : (D1 ++ D2).before a = D1.before a := by unfold Decl.before; rw [ha]
          have hnow : (D1 ++ D2).now r t w a i = D1.now r t w a i := by unfold Decl.now; rw [ha]
          simp only [haR, ↓reduceIte, hclk, hbef, hnow]
        · simp only [haR, ↓reduceIte]
      simp only [St.sound, hhand, ih hdisj.2]
  | lend a n s ih =>
      intro r t w
      simp only [St.sound, (extends_run_eq D1 D2 L s hdisj).1, ih hdisj]

/-- **`Decl` extension reversibility (`extends_returns`).**
    every sound base step `s` (`s.ok D1 = true`) returns bit-identically on `D1 ++ D2` (including from
    `(D1 ++ D2).originWorld`) while leaving every fresh extension register `b ∈ D2` untouched -/
theorem extends_returns (D1 D2 : Decl) (L : Looks) (s : St)
    (ok1 : s.ok D1 = true) (hdisj : apart s.declRefs (D2.map (·.name)) = true)
    (r : Names) (t : Tables) (w : World) (fits : (D1 ++ D2).fits w) (snd1 : s.sound D1 L r t w) :
    s.back.run (D1 ++ D2) L r t (s.run (D1 ++ D2) L r t w) = w ∧
    (∀ b ∈ D2.map (·.name), s.run (D1 ++ D2) L r t w b = w b) := by
  have okExt : s.ok (D1 ++ D2) = true := by rw [extends_ok D1 D2 s hdisj]; exact ok1
  have sndExt : s.sound (D1 ++ D2) L r t w := (extends_sound_iff D1 D2 L s hdisj r t w).mpr snd1
  exact ⟨returns (D1 ++ D2) L s okExt r t w fits sndExt,
         fun b hb => (extends_run_eq D1 D2 L s hdisj).2 r t w b hb⟩

/-- **`Decl` extension origin-world reversibility (`extends_originWorld_returns`).** -/
theorem extends_originWorld_returns (D1 D2 : Decl) (L : Looks) (s : St)
    (h1 : D1.wf = true) (h2 : D2.wf = true) (hD : apart (D1.map (·.name)) (D2.map (·.name)) = true)
    (ok1 : s.ok D1 = true) (hdisj : apart s.declRefs (D2.map (·.name)) = true)
    (r : Names) (t : Tables) (snd1 : s.sound D1 L r t (D1 ++ D2).originWorld) :
    s.back.run (D1 ++ D2) L r t (s.run (D1 ++ D2) L r t (D1 ++ D2).originWorld) = (D1 ++ D2).originWorld :=
  (extends_returns D1 D2 L s ok1 hdisj r t (D1 ++ D2).originWorld
    (originWorld_fits (D1 ++ D2) (extends_wf D1 D2 h1 h2 hD)) snd1).1

/-! #### Shared Immutable `N4` Master-Slab Preservation & Multi-World Commutation -/

/-- **shared immutable `N4` slab preservation (`shared_slab_invariant`).**
    any two steps `s1`, `s2` with write sets disjoint from shared slab `S` preserve every register `a ∈ S`
    bit-identically across `s1`, `s2`, `s1; s2`, and `s2; s1` -/
theorem shared_slab_invariant (D : Decl) (L : Looks) (S : List String) (s1 s2 : St)
    (h1 : apart s1.writes S = true) (h2 : apart s2.writes S = true)
    (r : Names) (t : Tables) (w : World) :
    ∀ a ∈ S,
      s1.run D L r t w a = w a ∧
      s2.run D L r t w a = w a ∧
      (St.seq s1 s2).run D L r t w a = w a ∧
      (St.seq s2 s1).run D L r t w a = w a := by
  intro a ha
  have hn1 : a ∉ s1.writes := apart_not h1 ha
  have hn2 : a ∉ s2.writes := apart_not h2 ha
  have hr1 : s1.run D L r t w a = w a := run_keeps D L a s1 hn1 r t w
  have hr2 : s2.run D L r t w a = w a := run_keeps D L a s2 hn2 r t w
  refine ⟨hr1, hr2, ?_, ?_⟩
  · simp only [St.run]; rw [run_keeps D L a s2 hn2 r t _, hr1]
  · simp only [St.run]; rw [run_keeps D L a s1 hn1 r t _, hr2]

/-- **shared immutable `N4` master-slab multi-world commutation (`shared_multi_world_comm`).**
    two steps `s1`, `s2` sharing an immutable `N4` master slab `S` (`apart s1.writes S`, `apart s2.writes S`)
    whose mutable write/read footprints are mutually disjoint commute bit-identically (`s2 ∘ s1 = s1 ∘ s2`)
    while leaving the shared `N4` slab `S` untouched -/
theorem shared_multi_world_comm (D : Decl) (L : Looks) (S : List String) (s1 s2 : St)
    (hS1 : apart s1.writes S = true) (hS2 : apart s2.writes S = true)
    (hww : apart s1.writes s2.writes = true)
    (hwr12 : apart s1.writes (s2.reads D) = true)
    (hwr21 : apart s2.writes (s1.reads D) = true)
    (r : Names) (t : Tables) (w : World) :
    s2.run D L r t (s1.run D L r t w) = s1.run D L r t (s2.run D L r t w) ∧
    (∀ a ∈ S, s2.run D L r t (s1.run D L r t w) a = w a) := by
  have hcomm : s2.run D L r t (s1.run D L r t w) = s1.run D L r t (s2.run D L r t w) := by
    funext a
    by_cases h1 : a ∈ s1.writes
    · have hn2 : a ∉ s2.writes := fun h2 => apart_not hww h2 h1
      rw [run_keeps D L a s2 hn2 r t (s1.run D L r t w)]
      have hsame : ∀ b ∈ s1.reads D ++ s1.writes, s2.run D L r t w b = w b := by
        intro b hb
        simp only [List.mem_append] at hb
        have hnb : b ∉ s2.writes := hb.elim (apart_not hwr21) (fun hb1 hb2 => apart_not hww hb2 hb1)
        exact run_keeps D L b s2 hnb r t w
      exact (run_same D L (s1.reads D ++ s1.writes) s1 (fun _ hx => hx) r t w (s2.run D L r t w) hsame a
        (List.mem_append.mpr (Or.inr h1))).symm
    · by_cases h2 : a ∈ s2.writes
      · rw [run_keeps D L a s1 h1 r t (s2.run D L r t w)]
        have hsame : ∀ b ∈ s2.reads D ++ s2.writes, s1.run D L r t w b = w b := by
          intro b hb
          simp only [List.mem_append] at hb
          have hnb : b ∉ s1.writes := hb.elim (apart_not hwr12) (apart_not hww)
          exact run_keeps D L b s1 hnb r t w
        exact run_same D L (s2.reads D ++ s2.writes) s2 (fun _ hx => hx) r t w (s1.run D L r t w) hsame a
          (List.mem_append.mpr (Or.inr h2))
      · rw [run_keeps D L a s2 h2 r t _, run_keeps D L a s1 h1 r t _,
            run_keeps D L a s1 h1 r t _, run_keeps D L a s2 h2 r t _]
  exact ⟨hcomm, fun a ha => (shared_slab_invariant D L S s1 s2 hS1 hS2 r t w a ha).2.2.1⟩

section extends_shared_witnesses
private def baseN4Decl : Decl :=
  [⟨"slab_k", ⟨0, 2^64⟩, ["k"], none, "uint64_t", ""⟩,
   ⟨"base_h", ⟨-2^63, 2^64⟩, ["k"], none, "int64_t", ""⟩]

private def extADecl : Decl :=
  [⟨"ext_a", ⟨-2^63, 2^64⟩, ["k"], none, "int64_t", ""⟩]

private def extBDecl : Decl :=
  [⟨"ext_b", ⟨-2^63, 2^64⟩, ["k"], none, "int64_t", ""⟩]

/-- kernel witness: `extends` monotonicity + two extended worlds reading a shared immutable `N4` slab `["slab_k"]` -/
theorem extends_shared_witness :
    let D := (baseN4Decl ++ extADecl) ++ extBDecl
    let S := ["slab_k"]
    let sBase : St := .act .add "base_h" [.var "k"] (.at "slab_k" [.var "k"])
    let sA    : St := .act .add "ext_a"  [.var "k"] (.seen "^" [.at "slab_k" [.var "k"], .var "k"])
    let sB    : St := .act .add "ext_b"  [.var "k"] (.seen "+" [.at "slab_k" [.var "k"], .num 7])
    baseN4Decl.wf = true ∧
    extADecl.wf = true ∧
    extBDecl.wf = true ∧
    apart (baseN4Decl.map (·.name)) (extADecl.map (·.name)) = true ∧
    sBase.ok baseN4Decl = true ∧
    apart sBase.declRefs (extADecl.map (·.name)) = true ∧
    sBase.ok (baseN4Decl ++ extADecl) = true ∧
    apart sA.writes S = true ∧
    apart sB.writes S = true ∧
    apart sA.writes sB.writes = true ∧
    apart sA.writes (sB.reads D) = true ∧
    apart sB.writes (sA.reads D) = true := by
  decide +kernel
end extends_shared_witnesses

/-! ### `soa` 2D transpose bijection & point-wise multi-stage chain fusion (Round 14) -/

/-- transpose a 2D logical coordinate `(y, x)` to `(x, y)` -/
def soaSwap (p : Nat × Nat) : Nat × Nat := (p.2, p.1)

/-- AoS row-major flat offset `y * W + x` on `[0, H) × [0, W)` -/
def aosFlat (W y x : Nat) : Nat := y * W + x

/-- inverse of `aosFlat W` -/
def aosUnflat (W idx : Nat) : Nat × Nat := (idx / W, idx % W)

/-- SoA column-major (transposed) flat offset `x * H + y` on `[0, H) × [0, W)` -/
def soaFlat (H y x : Nat) : Nat := x * H + y

/-- inverse of `soaFlat H` -/
def soaUnflat (H idx : Nat) : Nat × Nat := (idx % H, idx / H)

/-- flat AoS `[H][W]` index → flat SoA `[W][H]` index permutation -/
def aosToSoa (H W idx : Nat) : Nat := soaFlat H (aosUnflat W idx).1 (aosUnflat W idx).2

/-- flat SoA `[W][H]` index → flat AoS `[H][W]` index inverse permutation -/
def soaToAos (H W idx : Nat) : Nat := aosFlat W (soaUnflat H idx).1 (soaUnflat H idx).2

/-- **`soa` transpose involution (`soa_transpose_invol`).**
    swapping 2D axes twice is the identity, and `soaFlat H (y, x) = aosFlat H (soaSwap (y, x))` -/
theorem soa_transpose_invol (p : Nat × Nat) (H : Nat) :
    soaSwap (soaSwap p) = p ∧
    soaFlat H p.1 p.2 = aosFlat H (soaSwap p).1 (soaSwap p).2 := by
  cases p with
  | mk y x => exact ⟨rfl, rfl⟩

private theorem nat_mul_add_lt {a b A B : Nat} (ha : a < A) (hb : b < B) : a * B + b < A * B := by
  have h1 : (a + 1) * B ≤ A * B := Nat.mul_le_mul_right B ha
  rw [Nat.add_mul, Nat.one_mul] at h1
  omega

/-- **`soa` & `aos` 2D flat bijections (`soa_flat_bijection`).**
    `(y, x) ↦ y * W + x` and `(y, x) ↦ x * H + y` are exact bijections `[0, H) × [0, W) ↔ [0, H * W)` -/
theorem soa_flat_bijection (H W : Nat) (hH : 0 < H) (hW : 0 < W) :
    (∀ y x, y < H → x < W → aosFlat W y x < H * W ∧ aosUnflat W (aosFlat W y x) = (y, x)) ∧
    (∀ idx, idx < H * W → (aosUnflat W idx).1 < H ∧ (aosUnflat W idx).2 < W ∧
      aosFlat W (aosUnflat W idx).1 (aosUnflat W idx).2 = idx) ∧
    (∀ y x, y < H → x < W → soaFlat H y x < H * W ∧ soaUnflat H (soaFlat H y x) = (y, x)) ∧
    (∀ idx, idx < H * W → (soaUnflat H idx).1 < H ∧ (soaUnflat H idx).2 < W ∧
      soaFlat H (soaUnflat H idx).1 (soaUnflat H idx).2 = idx) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro y x hy hx
    refine ⟨nat_mul_add_lt hy hx, ?_⟩
    unfold aosUnflat aosFlat
    have hdiv : (y * W + x) / W = y := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hW, Nat.div_eq_of_lt hx, Nat.zero_add]
    have hmod : (y * W + x) % W = x := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hx]
    rw [hdiv, hmod]
  · intro idx hidx
    unfold aosUnflat aosFlat
    refine ⟨Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; exact hidx), Nat.mod_lt idx hW, ?_⟩
    have := Nat.div_add_mod idx W
    rw [Nat.mul_comm] at this
    exact this
  · intro y x hy hx
    refine ⟨by rw [Nat.mul_comm]; exact nat_mul_add_lt hx hy, ?_⟩
    unfold soaUnflat soaFlat
    have hdiv : (x * H + y) / H = x := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ hH, Nat.div_eq_of_lt hy, Nat.zero_add]
    have hmod : (x * H + y) % H = y := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hy]
    rw [hdiv, hmod]
  · intro idx hidx
    unfold soaUnflat soaFlat
    refine ⟨Nat.mod_lt idx hH, Nat.div_lt_of_lt_mul hidx, ?_⟩
    have := Nat.div_add_mod idx H
    rw [Nat.mul_comm] at this
    exact this

/-- **AoS ↔ SoA flat-index permutation bijection (`soa_aos_perm_bijection`).**
    certifies coalesced SoA GPU launches and canonical logical-offset `standing()` hash parity -/
theorem soa_aos_perm_bijection (H W idx : Nat) (hH : 0 < H) (hW : 0 < W) (hidx : idx < H * W) :
    aosToSoa H W idx < H * W ∧
    soaToAos H W idx < H * W ∧
    soaToAos H W (aosToSoa H W idx) = idx ∧
    aosToSoa H W (soaToAos H W idx) = idx := by
  have ⟨hAF, hAU, hSF, hSU⟩ := soa_flat_bijection H W hH hW
  have ⟨hy1, hx1, hback1⟩ := hAU idx hidx
  have ⟨hy2, hx2, hback2⟩ := hSU idx hidx
  refine ⟨(hSF _ _ hy1 hx1).1, (hAF _ _ hy2 hx2).1, ?_, ?_⟩
  · unfold soaToAos aosToSoa
    rw [(hSF _ _ hy1 hx1).2]
    exact hback1
  · unfold aosToSoa soaToAos
    rw [(hAF _ _ hy2 hx2).2]
    exact hback2

/-! #### Point-wise multi-stage dependent chain fusion (`rounds_pointwise_chain_fuse`) -/

private theorem rounds_cross_shift (P : World → Prop) (f g : Int → World → World)
    (hg : ∀ k v, P v → P (g k v))
    (hcross : ∀ j k v, P v → j ≠ k → g j (f k v) = f k (g j v))
    (u : Bool) (n : Nat) (m : Int) (w : World) (hw : P w)
    (hne : ∀ i : Nat, i < n → (i : Int) ≠ m) :
    rounds g u n (f m w) = f m (rounds g u n w) := by
  cases u with
  | true =>
      induction n with
      | zero => rfl
      | succ n ih =>
          simp only [rounds]
          rw [ih (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
          have hp : P (rounds g true n w) := rounds_pres P g hg true n w hw
          exact hcross n m _ hp (hne n (Nat.lt_succ_self n))
  | false =>
      induction n generalizing w with
      | zero => rfl
      | succ n ih =>
          simp only [rounds]
          rw [hcross n m w hw (hne n (Nat.lt_succ_self n))]
          exact ih (g n w) (hg n w hw) (fun i hi => hne i (Nat.lt_succ_of_lt hi))

/-- **two-stage point-wise loop fusion (`rounds_pointwise_pair_fuse`).**
    two consecutive `rounds` loops `f` then `g` that commute across distinct lanes `j ≠ k`
    (allowing arbitrary intra-lane RAW/WAR/WAW on lane `k`!) fuse into a single loop `fun k v => g k (f k v)` -/
theorem rounds_pointwise_pair_fuse (P : World → Prop) (f g : Int → World → World)
    (hf : ∀ k v, P v → P (f k v)) (hg : ∀ k v, P v → P (g k v))
    (hcross : ∀ j k v, P v → j ≠ k → g j (f k v) = f k (g j v))
    (u : Bool) (n : Nat) (w : World) (hw : P w) :
    rounds g u n (rounds f u n w) = rounds (fun k v => g k (f k v)) u n w := by
  cases u with
  | true =>
      induction n with
      | zero => rfl
      | succ n ih =>
          simp only [rounds]
          have hpf : P (rounds f true n w) := rounds_pres P f hf true n w hw
          rw [rounds_cross_shift P f g hg hcross true n n _ hpf (fun i hi => by omega), ih]
  | false =>
      induction n generalizing w with
      | zero => rfl
      | succ n ih =>
          simp only [rounds]
          have hcross' : ∀ j k v, P v → j ≠ k → f j (g k v) = g k (f j v) :=
            fun j k v pv hne => (hcross k j v pv (Ne.symm hne)).symm
          rw [← rounds_cross_shift P g f hf hcross' false n n (f n w) (hf n w hw) (fun i hi => by omega)]
          exact ih (g n (f n w)) (hg n _ (hf n w hw))

/-- sequential execution of `k` separate `rounds` loops `fs = [f_1, ..., f_k]` -/
def roundsChain (fs : List (Int → World → World)) (u : Bool) (n : Nat) (w : World) : World :=
  fs.foldl (fun v f => rounds f u n v) w

/-- sequential composition of `k` stages inside a single lane `k` -/
def stageCompose (fs : List (Int → World → World)) (k : Int) (w : World) : World :=
  fs.foldl (fun v f => f k v) w

/-- **multi-stage point-wise dependent chain fusion (`rounds_pointwise_chain_fuse`).**
    ANY `k` consecutive lane-local loops `fs = [f_1, ..., f_k]` that commute across distinct lanes `j ≠ k`
    (permitting arbitrary intra-lane RAW/WAR/WAW chains like multi-stage symplectic leapfrog!) collapse into
    ONE fused loop `rounds (stageCompose fs) u n w` with bit-identical semantics (both `u = true` and `u = false`) -/
theorem rounds_pointwise_chain_fuse (P : World → Prop) (fs : List (Int → World → World))
    (hfit : ∀ f ∈ fs, ∀ k v, P v → P (f k v))
    (hcross : ∀ f ∈ fs, ∀ g ∈ fs, ∀ j k v, P v → j ≠ k → g j (f k v) = f k (g j v))
    (u : Bool) (n : Nat) (w : World) (hw : P w) :
    roundsChain fs u n w = rounds (stageCompose fs) u n w := by
  have haux : ∀ (gs : List (Int → World → World)) (acc : Int → World → World),
      (∀ k v, P v → P (acc k v)) →
      (∀ g ∈ gs, ∀ k v, P v → P (g k v)) →
      (∀ g ∈ gs, ∀ j k v, P v → j ≠ k → g j (acc k v) = acc k (g j v)) →
      (∀ f ∈ gs, ∀ g ∈ gs, ∀ j k v, P v → j ≠ k → g j (f k v) = f k (g j v)) →
      gs.foldl (fun v f => rounds f u n v) (rounds acc u n w) =
      rounds (fun k v => gs.foldl (fun z f => f k z) (acc k v)) u n w := by
    intro gs
    induction gs with
    | nil => intro _ _ _ _ _; rfl
    | cons f rest ih =>
        intro acc hacc hgs haccCross hgsCross
        simp only [List.foldl_cons]
        have hf : ∀ k v, P v → P (f k v) := hgs f (by simp)
        have hfAcc : ∀ j k v, P v → j ≠ k → f j (acc k v) = acc k (f j v) := haccCross f (by simp)
        rw [rounds_pointwise_pair_fuse P acc f hacc hf hfAcc u n w hw]
        apply ih (fun k v => f k (acc k v))
        · intro k v pv; exact hf k _ (hacc k v pv)
        · intro g hg; exact hgs g (by simp [hg])
        · intro g hg j k v pv hne
          rw [hgsCross f (by simp) g (by simp [hg]) j k _ (hacc k v pv) hne,
              haccCross g (by simp [hg]) j k v pv hne]
        · intro a ha b hb; exact hgsCross a (by simp [ha]) b (by simp [hb])
  have hid : ∀ m : Nat, rounds (fun _ v => v) u m w = w := by
    intro m
    cases u with
    | true =>
        induction m with
        | zero => rfl
        | succ m ihm => exact ihm
    | false =>
        induction m with
        | zero => rfl
        | succ m ihm => exact ihm
  unfold roundsChain stageCompose
  have h := haux fs (fun _ v => v) (fun _ _ pv => pv) hfit (fun _ _ _ _ _ _ _ => rfl) hcross
  rw [hid n] at h
  exact h

/-- sequential composition of a list of steps `ss` -/
def St.seqAll (ss : List St) : St := ss.foldl St.seq .skip

/-- `k` consecutive `St.each u x N` loops over `ss = [s_1, ..., s_k]` -/
def St.eachChain (u : Bool) (x : String) (N : Ex) (ss : List St) : St :=
  St.seqAll (ss.map (St.each u x N))

/-- **`St.each` multi-stage point-wise fusion (`each_pointwise_chain_fuse`).**
    collapses `k` consecutive `each u x N { s_1 }; ...; each u x N { s_k }` statements whose bodies
    preserve `N.reads` and commute across distinct lanes `j ≠ k` into ONE fused `each u x N { s_1; ...; s_k }` -/
theorem each_pointwise_chain_fuse (D : Decl) (L : Looks) (u : Bool) (x : String) (N : Ex) (ss : List St)
    (r : Names) (t : Tables) (w : World) (fw : D.fits w)
    (hN : ∀ s ∈ ss, apart s.writes N.reads = true)
    (hfit : ∀ s ∈ ss, ∀ k v, D.fits v → D.fits (s.run D L (r.put x k) t v))
    (hcross : ∀ s1 ∈ ss, ∀ s2 ∈ ss, ∀ j k v, D.fits v → j ≠ k →
      s2.run D L (r.put x j) t (s1.run D L (r.put x k) t v) =
      s1.run D L (r.put x k) t (s2.run D L (r.put x j) t v)) :
    (St.eachChain u x N ss).run D L r t w = (St.each u x N (St.seqAll ss)).run D L r t w := by
  have hseqRun : ∀ (ls : List St) (init : St) (r' : Names) (v : World),
      (ls.foldl St.seq init).run D L r' t v = ls.foldl (fun z s => s.run D L r' t z) (init.run D L r' t v) := by
    intro ls
    induction ls with
    | nil => intro _ _ _; rfl
    | cons a rest ih => intro init r' v; simp only [List.foldl_cons, ih, St.run]
  have hNval : ∀ (ls : List St) (v : World), (∀ s ∈ ls, apart s.writes N.reads = true) →
      N.val r t (ls.foldl (fun z s => (St.each u x N s).run D L r t z) v) = N.val r t v := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons s rest ih =>
        intro v hls
        simp only [List.foldl_cons]
        have hsN : apart s.writes N.reads = true := hls s (by simp)
        have hstepN : N.val r t ((St.each u x N s).run D L r t v) = N.val r t v := by
          apply val_same r r t t v _ N _ (fun _ _ => rfl) (fun _ _ => rfl)
          intro a ha
          exact run_keeps D L a (St.each u x N s) (apart_not hsN ha) r t v
        rw [ih _ (fun z hz => hls z (by simp [hz])), hstepN]
  have hchain : ∀ (ls : List St) (v : World), (∀ s ∈ ls, apart s.writes N.reads = true) →
      ls.foldl (fun z s => (St.each u x N s).run D L r t z) v =
      roundsChain (ls.map fun s k z => s.run D L (r.put x k) t z) u (N.val r t v).toNat v := by
    intro ls
    induction ls with
    | nil => intro _ _; rfl
    | cons s rest ih =>
        intro v hls
        simp only [List.foldl_cons, roundsChain, List.map_cons]
        have hsN : apart s.writes N.reads = true := hls s (by simp)
        have hstepN : N.val r t ((St.each u x N s).run D L r t v) = N.val r t v := by
          apply val_same r r t t v _ N _ (fun _ _ => rfl) (fun _ _ => rfl)
          intro a ha
          exact run_keeps D L a (St.each u x N s) (apart_not hsN ha) r t v
        rw [ih _ (fun z hz => hls z (by simp [hz])), hstepN]
        rfl
  have hlhs : (St.eachChain u x N ss).run D L r t w =
      roundsChain (ss.map fun s k z => s.run D L (r.put x k) t z) u (N.val r t w).toNat w := by
    unfold St.eachChain St.seqAll
    rw [hseqRun, List.foldl_map]
    exact hchain ss w hN
  have hrhs : (St.each u x N (St.seqAll ss)).run D L r t w =
      rounds (stageCompose (ss.map fun s k z => s.run D L (r.put x k) t z)) u (N.val r t w).toNat w := by
    simp only [St.run]
    congr 1
    funext k z
    unfold St.seqAll stageCompose
    rw [hseqRun, List.foldl_map]
    rfl
  rw [hlhs, hrhs]
  apply rounds_pointwise_chain_fuse D.fits (ss.map fun s k z => s.run D L (r.put x k) t z)
  · intro f hf
    rw [List.mem_map] at hf
    obtain ⟨s, hs, rfl⟩ := hf
    exact hfit s hs
  · intro f hf g hg
    rw [List.mem_map] at hf hg
    obtain ⟨s1, hs1, rfl⟩ := hf
    obtain ⟨s2, hs2, rfl⟩ := hg
    exact hcross s1 hs1 s2 hs2
  · exact fw

section soa_fusion_witnesses
private def soaDecl : Decl :=
  [⟨"q", ⟨-2^63, 2^64⟩, ["y", "x"], none, "int64_t", ""⟩,
   ⟨"p", ⟨-2^63, 2^64⟩, ["y", "x"], none, "int64_t", ""⟩]

/-- kernel witness: `128×128` SoA/AoS bijection + 4-stage dependent symplectic wave chain
    (`p += q; q += p; p ^= q; q += p >> 2`) certified `St.stridedIndep` on BOTH `x` and `y`! -/
theorem soa_pointwise_fusion_witness :
    let s1 : St := .act .add "p" [.var "y", .var "x"] (.at "q" [.var "y", .var "x"])
    let s2 : St := .act .add "q" [.var "y", .var "x"] (.at "p" [.var "y", .var "x"])
    let s3 : St := .act .flip "p" [.var "y", .var "x"] (.seen "^" [.at "q" [.var "y", .var "x"], .var "x"])
    let s4 : St := .act .add "q" [.var "y", .var "x"] (.seen ">>" [.at "p" [.var "y", .var "x"], .num 2])
    let fused : St := St.seqAll [s1, s2, s3, s4]
    aosToSoa 128 128 (aosFlat 128 17 93) = soaFlat 128 17 93 ∧
    soaToAos 128 128 (aosToSoa 128 128 12345) = 12345 ∧
    aosToSoa 128 128 (soaToAos 128 128 12345) = 12345 ∧
    fused.stridedIndep soaDecl "x" = true ∧
    (St.each true "x" (.num 128) fused).stridedIndep soaDecl "y" = true := by
  decide +kernel
end soa_fusion_witnesses

/-! ### Mid-campaign hardening: `extends` + offset rings, degenerate `soa`, & chain fusion edges (Round 15) -/

private theorem find_append_right {α : Type} (p : α → Bool) :
    ∀ (l1 l2 : List α), (∀ x ∈ l1, p x = false) → (l1 ++ l2).find? p = l2.find? p
  | [], _, _ => rfl
  | x :: xs, l2, h => by
      simp only [List.cons_append, List.find?, h x (by simp)]
      exact find_append_right p xs l2 (fun y hy => h y (by simp [hy]))

/-- any fresh register absent from base `D1` resolves via extension `D2` in `D1 ++ D2` -/
theorem extends_reg_eq_right (D1 D2 : Decl) (b : String) (h : b ∉ D1.map (·.name)) :
    (D1 ++ D2).reg b = D2.reg b := by
  unfold Decl.reg
  rw [find_append_right _ D1 D2]
  intro r hr
  simp only [beq_eq_false_iff_ne, ne_eq]
  intro heq
  exact h (List.mem_map.mpr ⟨r, hr, heq⟩)

/-- **`extends` + offset closed-ring origin-world preservation (`extends_originWorld_disj`).**
    extending well-formed `D1` with disjoint well-formed offset-ring registers `D2` preserves `D1.originWorld`
    on every `a ∈ D1`, initializes every fresh `b ∈ D2` to `(D2.reg b).origin`, satisfies `(D1 ++ D2).fits`,
    and guarantees bit-exact `St.back` reversibility for every sound step on `D1 ++ D2` -/
theorem extends_originWorld_disj (D1 D2 : Decl)
    (h1 : D1.wf = true) (h2 : D2.wf = true)
    (hdisj : apart (D1.map (·.name)) (D2.map (·.name)) = true) :
    (∀ a ∈ D1.map (·.name), ∀ i, (D1 ++ D2).originWorld a i = D1.originWorld a i) ∧
    (∀ b ∈ D2.map (·.name), ∀ i, (D1 ++ D2).originWorld b i = (D2.reg b).origin) ∧
    (D1 ++ D2).fits (D1 ++ D2).originWorld ∧
    (∀ (L : Looks) (s : St) (r : Names) (t : Tables),
      s.ok (D1 ++ D2) = true → s.sound (D1 ++ D2) L r t (D1 ++ D2).originWorld →
      s.back.run (D1 ++ D2) L r t (s.run (D1 ++ D2) L r t (D1 ++ D2).originWorld) = (D1 ++ D2).originWorld) := by
  have hwf : (D1 ++ D2).wf = true := extends_wf D1 D2 h1 h2 hdisj
  have hfits : (D1 ++ D2).fits (D1 ++ D2).originWorld := originWorld_fits (D1 ++ D2) hwf
  refine ⟨?_, ?_, hfits, ?_⟩
  · intro a ha i
    unfold Decl.originWorld
    rw [extends_reg_eq D1 D2 a ha]
  · intro b hb i
    unfold Decl.originWorld
    rw [extends_reg_eq_right D1 D2 b (apart_not hdisj hb)]
  · intro L s r t ok snd
    exact originWorld_returns (D1 ++ D2) L s hwf ok r t snd

/-- **degenerate `soa` strip identity (`soa_row_col_id`).**
    for `1 × W` row strips and `H × 1` column strips, `aosToSoa` and `soaToAos` are exact identities -/
theorem soa_row_col_id (H W k : Nat) :
    (k < W → aosToSoa 1 W k = k ∧ soaToAos 1 W k = k ∧ aosFlat W 0 k = k ∧ soaFlat 1 0 k = k) ∧
    (k < H → aosToSoa H 1 k = k ∧ soaToAos H 1 k = k ∧ aosFlat 1 k 0 = k ∧ soaFlat H k 0 = k) := by
  constructor
  · intro hk
    have hdiv : k / W = 0 := Nat.div_eq_of_lt hk
    have hmod : k % W = k := Nat.mod_eq_of_lt hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [aosToSoa, soaFlat, aosUnflat, hdiv, hmod, Nat.mul_one, Nat.add_zero]
    · simp only [soaToAos, aosFlat, soaUnflat, Nat.mod_one, Nat.div_one, Nat.zero_mul, Nat.zero_add]
    · simp only [aosFlat, Nat.zero_mul, Nat.zero_add]
    · simp only [soaFlat, Nat.mul_one, Nat.add_zero]
  · intro hk
    have hdiv : k / H = 0 := Nat.div_eq_of_lt hk
    have hmod : k % H = k := Nat.mod_eq_of_lt hk
    refine ⟨?_, ?_, ?_, ?_⟩
    · simp only [aosToSoa, soaFlat, aosUnflat, Nat.div_one, Nat.mod_one, Nat.zero_mul, Nat.zero_add]
    · simp only [soaToAos, aosFlat, soaUnflat, hdiv, hmod, Nat.mul_one, Nat.add_zero]
    · simp only [aosFlat, Nat.mul_one, Nat.add_zero]
    · simp only [soaFlat, Nat.zero_mul, Nat.zero_add]

/-- **empty stage-list fusion edge case (`each_chain_empty`).** -/
theorem each_chain_empty (D : Decl) (L : Looks) (u : Bool) (x : String) (N : Ex)
    (r : Names) (t : Tables) (w : World) :
    (St.eachChain u x N []).run D L r t w = w ∧
    (St.each u x N (St.seqAll [])).run D L r t w = w := by
  have hid : ∀ m : Nat, rounds (fun _ v => v) u m w = w := by
    intro m
    cases u with
    | true => induction m with | zero => rfl | succ m ih => exact ih
    | false => induction m with | zero => rfl | succ m ih => exact ih
  exact ⟨rfl, hid (N.val r t w).toNat⟩

/-- **single-stage fusion edge case (`each_chain_singleton`).** -/
theorem each_chain_singleton (D : Decl) (L : Looks) (u : Bool) (x : String) (N : Ex) (s : St)
    (r : Names) (t : Tables) (w : World) :
    (St.eachChain u x N [s]).run D L r t w = (St.each u x N s).run D L r t w ∧
    (St.each u x N (St.seqAll [s])).run D L r t w = (St.each u x N s).run D L r t w := by
  exact ⟨rfl, rfl⟩

/-- **non-positive trip-count chain fusion edge case (`each_chain_nonpos`).**
    whenever `N.val r t w ≤ 0` (covering `0`, `-1`, `-100`), both the unfused `St.eachChain` and fused
    `St.each u x N (St.seqAll ss)` (and `St.eachChain.back`) are exact identities `= w` -/
theorem each_chain_nonpos (D : Decl) (L : Looks) (u : Bool) (x : String) (N : Ex) (ss : List St)
    (r : Names) (t : Tables) (w : World) (hnp : N.val r t w ≤ 0) :
    (St.eachChain u x N ss).run D L r t w = w ∧
    (St.each u x N (St.seqAll ss)).run D L r t w = w ∧
    (St.eachChain u x N ss).back.run D L r t w = w := by
  have hz : (N.val r t w).toNat = 0 := by omega
  have hmap : ∀ (ls : List St) (init : St), init.run D L r t w = w →
      ((ls.map (St.each u x N)).foldl St.seq init).run D L r t w = w := by
    intro ls
    induction ls with
    | nil => intro init hi; exact hi
    | cons s rest ih =>
        intro init hi
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        simp only [St.run, hi, hz, rounds]
  have hmapBack : ∀ (ls : List St) (init : St), init.back.run D L r t w = w →
      ((ls.map (St.each u x N)).foldl St.seq init).back.run D L r t w = w := by
    intro ls
    induction ls with
    | nil => intro init hi; exact hi
    | cons s rest ih =>
        intro init hi
        simp only [List.map_cons, List.foldl_cons]
        apply ih
        simp only [St.back, St.run, hz, rounds, hi]
  refine ⟨hmap ss .skip rfl, (each_nonpos_trip_id D L u x N (St.seqAll ss) r t w hnp).1, hmapBack ss .skip rfl⟩

section hardening_r15_witnesses
private def baseR15 : Decl :=
  [⟨"h", ⟨-2^63, 2^64⟩, ["k"], none, "int64_t", ""⟩,
   ⟨"p", ⟨-2^63, 2^64⟩, ["k"], none, "int64_t", ""⟩]

private def extOffR15 : Decl :=
  [⟨"r107", ⟨10, 97⟩, ["k"], none, "int32_t", ""⟩,
   ⟨"rneg", ⟨-200, 150⟩, ["k"], none, "int32_t", ""⟩]

/-- kernel regression witness: `extends` with offset closed rings (`10..<107`, `-200..<-50`),
    degenerate `1×16384` & `16384×1` `soa` strips, and empty/singleton chain shapes -/
theorem hardening_r15_witness :
    baseR15.wf = true ∧
    extOffR15.wf = true ∧
    apart (baseR15.map (·.name)) (extOffR15.map (·.name)) = true ∧
    ((baseR15 ++ extOffR15).reg "h").origin = 0 ∧
    ((baseR15 ++ extOffR15).reg "r107").origin = 10 ∧
    ((baseR15 ++ extOffR15).reg "rneg").origin = -200 ∧
    Act.turn.on ((baseR15 ++ extOffR15).reg "r107").ring
      (Act.turn.on ((baseR15 ++ extOffR15).reg "r107").ring 10 0) 0 = 10 ∧
    Act.turn.on ((baseR15 ++ extOffR15).reg "rneg").ring
      (Act.turn.on ((baseR15 ++ extOffR15).reg "rneg").ring (-200) 0) 0 = -200 ∧
    aosToSoa 1 16384 0 = 0 ∧ aosToSoa 1 16384 8191 = 8191 ∧ aosToSoa 1 16384 16383 = 16383 ∧
    soaToAos 1 16384 16383 = 16383 ∧
    aosToSoa 16384 1 0 = 0 ∧ aosToSoa 16384 1 8191 = 8191 ∧ aosToSoa 16384 1 16383 = 16383 ∧
    soaToAos 16384 1 16383 = 16383 := by
  decide +kernel
end hardening_r15_witnesses

end glean

#print axioms glean.cursor_bound
#print axioms glean.returns
#print axioms glean.back_back
#print axioms glean.run_fits
#print axioms glean.handed_still
#print axioms glean.rests_return
#print axioms glean.run_same
#print axioms glean.flat_back
#print axioms glean.named_back
#print axioms glean.named_ok
#print axioms glean.named_returns
#print axioms glean.preserves_keeps
#print axioms glean.strung_nothing
#print axioms glean.left_sound
#print axioms glean.returns_left
#print axioms glean.run_keeps_ext
#print axioms glean.wf_reg_mem
#print axioms glean.lend_shifted_unsat
#print axioms glean.named_preserves_builtin_and_shadow
#print axioms glean.extWrites_erases_strung_lend
#print axioms glean.laneAffine_inj
#print axioms glean.stridedIndep_comm
#print axioms glean.rounds_stridedIndep_rev
#print axioms glean.stridedIndep_2d_both_axes
#print axioms glean.stridedIndep_affine_and_shift
#print axioms glean.stridedIndep_strung_borrow
#print axioms glean.stridedIndep_negative_controls
#print axioms glean.stridedIndep_hardening_edges
#print axioms glean.origin_in_ring
#print axioms glean.origin_eq_zero
#print axioms glean.origin_eq_lo
#print axioms glean.originWorld_fits
#print axioms glean.originWorld_in_ring
#print axioms glean.originWorld_returns
#print axioms glean.originWorld_returns_left
#print axioms glean.offset_rings_origin_witness
#print axioms glean.preservesList_mono
#print axioms glean.preserves_lend_other
#print axioms glean.preserves_when
#print axioms glean.preserves_let
#print axioms glean.preserves_each
#print axioms glean.lend_swap_comm
#print axioms glean.lend_swap_ok
#print axioms glean.lend_swap_sound
#print axioms glean.strung_seq_borrow
#print axioms glean.lend_zero_ask_elision
#print axioms glean.each_lend_zero_ask_elision
#print axioms glean.stridedIndep_multi_borrow_comm
#print axioms glean.stridedIndep_multi_borrow
#print axioms glean.rounds_add_split
#print axioms glean.rounds_tile_split
#print axioms glean.rounds_comm_shift_inv
#print axioms glean.rounds_comm_swap_blocks
#print axioms glean.rounds_comm_rev
#print axioms glean.rounds_comm_transpose
#print axioms glean.rounds_tile_rev_eq
#print axioms glean.rounds_stride_split
#print axioms glean.rounds_even_odd_split
#print axioms glean.rounds_rb_half_comm
#print axioms glean.stridedIndep_tiled_rb_witness
#print axioms glean.rounds_zero_edge_cases
#print axioms glean.each_nonpos_trip_id
#print axioms glean.lend_offset_ring_guard
#print axioms glean.preserves_once
#print axioms glean.lend_under_when_returns
#print axioms glean.lend_under_let_returns
#print axioms glean.lend_under_once_returns
#print axioms glean.hardening_r09_witness
#print axioms glean.extends_reg_eq
#print axioms glean.extends_reg_eq_disj
#print axioms glean.extends_wf
#print axioms glean.extends_ok
#print axioms glean.extends_run_eq
#print axioms glean.extends_sound_iff
#print axioms glean.extends_returns
#print axioms glean.extends_originWorld_returns
#print axioms glean.shared_slab_invariant
#print axioms glean.shared_multi_world_comm
#print axioms glean.extends_shared_witness
#print axioms glean.soa_transpose_invol
#print axioms glean.soa_flat_bijection
#print axioms glean.soa_aos_perm_bijection
#print axioms glean.rounds_pointwise_pair_fuse
#print axioms glean.rounds_pointwise_chain_fuse
#print axioms glean.each_pointwise_chain_fuse
#print axioms glean.soa_pointwise_fusion_witness
#print axioms glean.extends_reg_eq_right
#print axioms glean.extends_originWorld_disj
#print axioms glean.soa_row_col_id
#print axioms glean.each_chain_empty
#print axioms glean.each_chain_singleton
#print axioms glean.each_chain_nonpos
#print axioms glean.hardening_r15_witness
