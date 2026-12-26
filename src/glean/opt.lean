import glean.step

/-!
# proof-carrying reversible optimizer and n3a abstract domain

every rewrite in `glean.opt` is defined on the kernel's `Ex` and `St` ast and proved sound in lean 4.35.0:
  - wave o1: groupoid cancellation (`St.cancel`), ring simplification (`Ex.opt`), 3-adic lane loop fusion (`St.fuseLoops`),
    borrow merging (`St.fuseBorrows`), time-invariant rotor lifting (`St.liftRotor`), and division-free barrett modulo (`barrett_mod_exact`).
  - wave o2: n3a known-bits and outward-safe interval analysis (`Ex.absVal`, `abs_sound`, `trade_fit_static`) plus roofline classification.
-/

namespace glean

/-! ### safe euclidean trade, constant unrolling, static positive literals, and cross-iteration independence -/

/-- safe euclidean quotient identity avoiding `(x - x % m)` signed underflow at `INT64_MIN`. -/
theorem rests_safe_ediv (x m : Int) (hm : 0 < m) : (x - x % m) / m = x / m := by
  have h1 : x - x % m = m * (x / m) := by
    have := Int.mul_ediv_add_emod x m; omega
  rw [h1, Int.mul_ediv_cancel_left _ (by omega)]

/-- exact euclidean bounds for any signed integer and power-of-two divisor `2^k`. -/
theorem rests_pow2_bounds (x : Int) (k : Nat) :
    x / (2 ^ k : Int) * (2 ^ k : Int) + x % (2 ^ k : Int) = x ∧
    0 ≤ x % (2 ^ k : Int) ∧ x % (2 ^ k : Int) < (2 ^ k : Int) := by
  have hp : (0 : Int) < (2 ^ k : Int) := by
    have : 0 < (2 ^ k : Nat) := Nat.two_pow_pos k
    exact_mod_cast this
  refine ⟨?_, Int.emod_nonneg x (by omega), Int.emod_lt_of_pos x hp⟩
  have h := Int.mul_ediv_add_emod x (2 ^ k : Int)
  rw [Int.mul_comm] at h; exact h

/-- literal positive integer expressions need no runtime `m > 0` check. -/
def Ex.posLit : Ex → Bool
  | .num k => decide (0 < k)
  | _ => false

theorem posLit_pos (r : Names) (t : Tables) (w : World) (e : Ex) (h : e.posLit = true) :
    0 < e.val r t w := by
  cases e with
  | num k => simpa [Ex.posLit, Ex.val] using h
  | _ => simp [Ex.posLit] at h

/-- small constant loops unfold identically forward and backward. -/
theorem rounds_unroll_up (f : Int → World → World) (n : Nat) (w : World) :
    rounds f true (n + 1) w = f n (rounds f true n w) := rfl

theorem rounds_unroll_down (f : Int → World → World) (n : Nat) (w : World) :
    rounds f false (n + 1) w = rounds f false n (f n w) := rfl

/-- standard addition/subtraction table semantics for affine index offsets `x + c`, `x - c`. -/
def ArithTables (t : Tables) : Prop :=
  (∀ a b : Int, t "+" [a, b] = a + b) ∧ (∀ a b : Int, t "-" [a, b] = a - b)

/-- recognize loop-index coordinate `x`, `x + c`, `c + x`, or `x - c`. -/
def idxOffset (x : String) : Ex → Option Int
  | .var y => if y == x then some 0 else none
  | .seen "+" [.var y, .num c] => if y == x then some c else none
  | .seen "+" [.num c, .var y] => if y == x then some c else none
  | .seen "-" [.var y, .num c] => if y == x then some (-c) else none
  | _ => none

theorem idxOffset_val (x : String) (e : Ex) (c : Int) (h : idxOffset x e = some c)
    (r : Names) (t : Tables) (ht : ArithTables t) (w : World) (k : Int) :
    e.val (r.put x k) t w = k + c := by
  unfold idxOffset at h
  split at h
  · split at h
    · rename_i y hy; cases h; simp only [beq_iff_eq] at hy; subst hy; simp [Ex.val, Names.put]
    · cases h
  · split at h
    · rename_i y c' hy; cases h; simp only [beq_iff_eq] at hy; subst hy
      simp [Ex.val, vals, Names.put, ht.1]
    · cases h
  · split at h
    · rename_i c' y hy; cases h; simp only [beq_iff_eq] at hy; subst hy
      simp [Ex.val, vals, Names.put, ht.1]; omega
    · cases h
  · split at h
    · rename_i y c' hy; cases h; simp only [beq_iff_eq] at hy; subst hy
      simp [Ex.val, vals, Names.put, ht.2]; omega
    · cases h
  · cases h

theorem idxOffset_inj (x : String) (e : Ex) (c : Int) (h : idxOffset x e = some c)
    (r : Names) (t : Tables) (ht : ArithTables t) (w1 w2 : World) (k1 k2 : Int) (hne : k1 ≠ k2) :
    e.val (r.put x k1) t w1 ≠ e.val (r.put x k2) t w2 := by
  rw [idxOffset_val x e c h r t ht w1 k1, idxOffset_val x e c h r t ht w2 k2]
  omega

/-- insert/verify a unique affine offset per written register. -/
def bindOff (a : String) (e0 : Ex) (x : String) (acc : List (String × Int)) : Option (List (String × Int)) :=
  match idxOffset x e0 with
  | none => none
  | some c =>
    match acc.lookup a with
    | none => some ((a, c) :: acc)
    | some c' => if c == c' then some acc else none

/-- registers written by `s`, excluding locally borrowed scratch wires (`lend a n`). -/
def St.sharedWrites : St → List String
  | .skip => []
  | .act _ a _ _ => [a]
  | .swap a _ b _ | .trade a _ _ b _ _ => [a, b]
  | .seq s t => s.sharedWrites ++ t.sharedWrites
  | .when _ s | .let _ _ s | .each _ _ _ s | .given _ _ _ _ s => s.sharedWrites
  | .once _ a _ _ s => a :: s.sharedWrites
  | .lend a _ s => s.sharedWrites.filter (· != a)

/-- collect unique affine first-coordinate offsets for every non-local register written by `s`. -/
def St.collectOffs (x : String) (locals : List String) (acc : List (String × Int)) : St → Option (List (String × Int))
  | .skip => some acc
  | .act _ a i _ =>
      if locals.contains a then some acc
      else match i with | e0 :: _ => bindOff a e0 x acc | [] => none
  | .swap a i b j | .trade a i _ b j _ =>
      let stepA := if locals.contains a then some acc else match i with | e0 :: _ => bindOff a e0 x acc | [] => none
      stepA.bind fun acc1 =>
        if locals.contains b then some acc1 else match j with | f0 :: _ => bindOff b f0 x acc1 | [] => none
  | .seq s u => (s.collectOffs x locals acc).bind (u.collectOffs x locals)
  | .when _ s => s.collectOffs x locals acc
  | .let y _ s | .each _ y _ s => if y == x then none else s.collectOffs x locals acc
  | .once _ a i _ s =>
      let stepA := if locals.contains a then some acc else match i with | e0 :: _ => bindOff a e0 x acc | [] => none
      stepA.bind (s.collectOffs x locals)
  | .given .. => none
  | .lend a _ s => s.collectOffs x (a :: locals) acc

mutual
/-- whether `e` reads every written register `a ∈ W` strictly at its unique offset `offs[a]`. -/
def Ex.laneOnly (x : String) (W : List String) (offs : List (String × Int)) : Ex → Bool
  | .num _ | .var _ => true
  | .at a i => laneOnlys x W offs i &&
      (!W.contains a || match i, offs.lookup a with
        | e0 :: _, some c => idxOffset x e0 == some c
        | _, _ => false)
  | .seen _ i => laneOnlys x W offs i
def laneOnlys (x : String) (W : List String) (offs : List (String × Int)) : List Ex → Bool
  | [] => true
  | e :: l => e.laneOnly x W offs && laneOnlys x W offs l
end

/-- whether every read and write in `s` confines written registers to lane `x + offs[a]`. -/
def St.laneConfined (D : Decl) (x : String) (W : List String) (offs : List (String × Int)) : St → Bool
  | .skip => true
  | .act _ _ i e => laneOnlys x W offs i && e.laneOnly x W offs
  | .swap _ i _ j => laneOnlys x W offs i && laneOnlys x W offs j
  | .trade _ i m _ j n => laneOnlys x W offs i && laneOnlys x W offs j && m.laneOnly x W offs && n.laneOnly x W offs
  | .seq s u => s.laneConfined D x W offs && u.laneConfined D x W offs
  | .when c s => c.laneOnly x W offs && s.laneConfined D x W offs
  | .let y e s => y != x && e.laneOnly x W offs && s.laneConfined D x W offs
  | .each _ y n s => y != x && n.laneOnly x W offs && s.laneConfined D x W offs
  | .once _ a i c s =>
    let clkOk := match (D.reg a).clock with
      | none => true
      | some (_, ce) => ce.reads.all fun b => !W.contains b
    clkOk && laneOnlys x W offs i && c.laneOnly x W offs && s.laneConfined D x W offs
  | .given .. => false
  | .lend _ _ s => s.laneConfined D x W offs

/-- all locally borrowed wire names inside `s`. -/
def St.borrowedNames : St → List String
  | .skip | .act .. | .swap .. | .trade .. => []
  | .seq s t => s.borrowedNames ++ t.borrowedNames
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s => s.borrowedNames
  | .lend a _ s => a :: s.borrowedNames

/-- decidable cross-iteration independence certificate for `each x < n { s }`.
    when `true`, every iteration `k` touches written registers strictly at disjoint coordinates
    `k + c_a` (with locally borrowed wires strictly disjoint from shared written registers),
    so SIMD vectorization and parallel GPU execution are sound. -/
def St.indep (D : Decl) (x : String) (s : St) : Bool :=
  let W := s.sharedWrites
  let B := s.borrowedNames
  if W.any fun a => B.contains a then false
  else match s.collectOffs x [] [] with
  | none => false
  | some offs => s.laneConfined D x W offs

/-- if every pair of iterations commutes, reverse `rounds` equals forward `rounds` identically. -/
theorem rounds_comm_shift (f : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → f j (f k w) = f k (f j w)) :
    ∀ n : Nat, ∀ m : Int, ∀ w : World,
      (∀ i : Nat, i < n → (i : Int) ≠ m) →
      rounds f true n (f m w) = f m (rounds f true n w) := by
  intro n
  induction n with
  | zero => intro m w _; rfl
  | succ n ih =>
    intro m w hne
    simp only [rounds]
    rw [ih m w (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
    exact hcomm n m _ (hne n (Nat.lt_succ_self n))

theorem rounds_rev_eq_fwd (f : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → f j (f k w) = f k (f j w)) (n : Nat) (w : World) :
    rounds f false n w = rounds f true n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [rounds]
    rw [ih (f n w)]
    exact rounds_comm_shift f hcomm n n w (fun i hi => by omega)

/-- mandatory negative control: a loop-carried dependence `each i < 63 { a[i] += b[i]; b[i+1] += a[i] }`
    is strictly refused by `St.indep`. -/
theorem indep_refuses_loop_carried :
    let D : Decl := [
      ⟨"a", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->a[$i]"⟩,
      ⟨"b", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->b[$i]"⟩
    ]
    let body : St := .seq (.act .add "a" [.var "i"] (.at "b" [.var "i"]))
                          (.act .add "b" [.seen "+" [.var "i", .num 1]] (.at "a" [.var "i"]))
    body.indep D "i" = false := by
  decide

/-- positive control: wave stencil `pace[i+1] += (height[i] - 2*height[i+1] + height[i+2]) >> 2`
    is certified independent by `St.indep`. -/
theorem indep_certifies_wave_stencil :
    let D : Decl := [
      ⟨"height", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->height[$i]"⟩,
      ⟨"pace",   ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->pace[$i]"⟩
    ]
    let body : St := .act .add "pace" [.seen "+" [.var "i", .num 1]]
      (.seen ">>" [.seen "+" [.seen "-" [.at "height" [.var "i"], .seen "*" [.num 2, .at "height" [.seen "+" [.var "i", .num 1]]]], .at "height" [.seen "+" [.var "i", .num 2]]], .num 2])
    body.indep D "i" = true := by
  decide

/-- positive control: parallel lane using thread-local `borrow t[2]` scratch wire is certified
    independent by `St.indep` (unlocks pure-glean register-only SIMD & CUDA kernels). -/
theorem indep_certifies_borrowed_lane :
    let D : Decl := [
      ⟨"a", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->a[$i]"⟩,
      ⟨"b", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->b[$i]"⟩,
      ⟨"t", ⟨0, 2^64⟩, ["k"], none, "uint64_t", "t[$k]"⟩
    ]
    let body : St := .lend "t" 2
      (.seq (.act .flip "t" [.num 0] (.at "a" [.var "i"]))
      (.seq (.act .flip "b" [.var "i"] (.at "t" [.num 0]))
            (.act .flip "t" [.num 0] (.at "a" [.var "i"]))))
    body.indep D "i" = true := by
  decide

/-- negative control: `St.indep` refuses a borrowed wire whose name shadows a shared written register. -/
theorem indep_refuses_borrowed_shadow :
    let D : Decl := [
      ⟨"a", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->a[$i]"⟩
    ]
    let body : St := .seq
      (.act .flip "a" [.var "i"] (.num 1))
      (.lend "a" 2 (.act .flip "a" [.num 0] (.num 2)))
    body.indep D "i" = false := by
  decide

/-- decidable recognizer for pure additive rotor steps (`each i < n { a[i] += e }` with `a` absent from `e`). -/
def St.isRotorStep (D : Decl) : St → Bool
  | .skip => true
  | .act .add a i e | .act .sub a i e =>
    let r := (D.reg a).ring
    decide (r.m == (2 ^ r.m.toNat.log2 : Nat)) && !(readss i ++ e.reads).contains a
  | .seq s u => s.isRotorStep D && u.isRotorStep D && apart s.writes (u.reads D) && apart u.writes (s.reads D)
  | .each _ _ n s => s.isRotorStep D && apart s.writes n.reads
  | _ => false

/-- a step whose writes are apart from `sh` leaves every shared immutable `N4` slab untouched -/
theorem run_keeps_shared (D : Decl) (L : Looks) (sh : List String) (s : St)
    (h : apart s.writes sh = true) (a : String) (ha : a ∈ sh) (r : Names) (t : Tables) (w : World) :
    s.run D L r t w a = w a :=
  run_keeps D L a s (apart_not h ha) r t w

/-! ### standard arithmetic table semantics -/

/-- standard integer semantics for built-in operators used by expression optimization and abstract interpretation. -/
def StdTables (t : Tables) : Prop :=
  (∀ a b : Int, t "+" [a, b] = a + b) ∧
  (∀ a b : Int, t "-" [a, b] = a - b) ∧
  (∀ a b : Int, t "*" [a, b] = a * b) ∧
  (∀ a : Int, t "-" [a] = -a)

theorem StdTables.arith {t : Tables} (h : StdTables t) : ArithTables t := ⟨h.1, h.2.1⟩

/-- extended integer, bitwise, shift, comparison, and ternary table semantics for expression optimization (`Ex.opt`). -/
structure BitTables (t : Tables) : Prop where
  std     : StdTables t
  xorR0   : ∀ a : Int, t "^" [a, 0] = a
  xorL0   : ∀ a : Int, t "^" [0, a] = a
  xorSelf : ∀ a : Int, t "^" [a, a] = 0
  andR0   : ∀ a : Int, t "&" [a, 0] = 0
  andL0   : ∀ a : Int, t "&" [0, a] = 0
  andSelf : ∀ a : Int, t "&" [a, a] = a
  orR0    : ∀ a : Int, t "|" [a, 0] = a
  orL0    : ∀ a : Int, t "|" [0, a] = a
  orSelf  : ∀ a : Int, t "|" [a, a] = a
  shl0    : ∀ a : Int, t "<<" [a, 0] = a
  shr0    : ∀ a : Int, t ">>" [a, 0] = a
  andFold : ∀ a b : Int, 0 ≤ a → 0 ≤ b → a < 2 ^ 63 → b < 2 ^ 63 → t "&" [a, b] = Int.ofNat (a.toNat &&& b.toNat)
  orFold  : ∀ a b : Int, 0 ≤ a → 0 ≤ b → a < 2 ^ 63 → b < 2 ^ 63 → t "|" [a, b] = Int.ofNat (a.toNat ||| b.toNat)
  xorFold : ∀ a b : Int, 0 ≤ a → 0 ≤ b → a < 2 ^ 63 → b < 2 ^ 63 → t "^" [a, b] = Int.ofNat (a.toNat ^^^ b.toNat)
  shlFold : ∀ a b : Int, 0 ≤ a → 0 ≤ b → b ≤ 62 → a * (2 ^ b.toNat : Int) < 2 ^ 63 → t "<<" [a, b] = a * (2 ^ b.toNat : Int)
  shrFold : ∀ a b : Int, 0 ≤ a → 0 ≤ b → b ≤ 62 → t ">>" [a, b] = a / (2 ^ b.toNat : Int)
  ltFold  : ∀ a b : Int, t "<"  [a, b] = if a < b then 1 else 0
  leFold  : ∀ a b : Int, t "<=" [a, b] = if a ≤ b then 1 else 0
  gtFold  : ∀ a b : Int, t ">"  [a, b] = if a > b then 1 else 0
  geFold  : ∀ a b : Int, t ">=" [a, b] = if a ≥ b then 1 else 0
  eqFold  : ∀ a b : Int, t "==" [a, b] = if a == b then 1 else 0
  neFold  : ∀ a b : Int, t "!=" [a, b] = if a != b then 1 else 0
  tern    : ∀ c a b : Int, t "?" [c, a, b] = if c ≠ 0 then a else b

/-! ### barrett division-free modulo identity (eliminates hot non-pow2 `%`) -/

/-- general barrett quotient bound for any base `B > 0`, modulus `m > 0`, and `x < B`:
    setting `mu = B / m` and `q = (x * mu) / B` guarantees `q * m ≤ x < q * m + 2 * m`,
    so a single branchless conditional subtract recovers exact `x % m` with zero hardware division. -/
theorem barrett_mod_general (x m B : Nat) (hm : 0 < m) (hB : 0 < B) (hx : x < B) :
    let mu := B / m
    let q := (x * mu) / B
    q * m ≤ x ∧ x - q * m < 2 * m := by
  intro mu q
  have hmu_le : mu * m ≤ B := Nat.div_mul_le_self B m
  have hmu_gt : B < (mu + 1) * m := by
    have hdiv : m * mu + B % m = B := Nat.div_add_mod B m
    have hmod := Nat.mod_lt B hm
    have hcomm : mu * m = m * mu := Nat.mul_comm mu m
    have hadd : (mu + 1) * m = mu * m + m := Nat.succ_mul mu m
    omega
  have hqm_le : q * m ≤ x := by
    have h1 : q * B ≤ x * mu := Nat.div_mul_le_self (x * mu) B
    have h2 : q * B * m ≤ x * mu * m := Nat.mul_le_mul_right m h1
    have h3 : x * (mu * m) ≤ x * B := Nat.mul_le_mul_left x hmu_le
    have h4 : (q * m) * B ≤ x * B := by
      calc (q * m) * B = q * B * m := by rw [Nat.mul_right_comm]
        _ ≤ x * mu * m := h2
        _ = x * (mu * m) := Nat.mul_assoc x mu m
        _ ≤ x * B := h3
    exact Nat.le_of_mul_le_mul_right h4 hB
  refine ⟨hqm_le, ?_⟩
  cases x with
  | zero => omega
  | succ k =>
    have hq_gt : (k + 1) * mu < (q + 1) * B := by
      have hdiv : B * q + ((k + 1) * mu) % B = (k + 1) * mu := Nat.div_add_mod ((k + 1) * mu) B
      have hmod := Nat.mod_lt ((k + 1) * mu) hB
      have hcomm : q * B = B * q := Nat.mul_comm q B
      have hadd : (q + 1) * B = q * B + B := Nat.succ_mul q B
      omega
    have hxm_lt : (k + 1) * B < (k + 1) * (mu * m) + (k + 1) * m := by
      calc (k + 1) * B < (k + 1) * ((mu + 1) * m) :=
            Nat.mul_lt_mul_of_pos_left hmu_gt (Nat.succ_pos k)
        _ = (k + 1) * (mu * m + m) := by rw [Nat.succ_mul mu m]
        _ = (k + 1) * (mu * m) + (k + 1) * m := Nat.mul_add (k + 1) (mu * m) m
    have h_upper : (k + 1) * (mu * m) < (q + 1) * m * B := by
      calc (k + 1) * (mu * m) = ((k + 1) * mu) * m := (Nat.mul_assoc (k + 1) mu m).symm
        _ < ((q + 1) * B) * m := Nat.mul_lt_mul_of_pos_right hq_gt hm
        _ = (q + 1) * m * B := by rw [Nat.mul_right_comm]
    have hxm_bound : (k + 1) * m < m * B := by
      calc (k + 1) * m < B * m := Nat.mul_lt_mul_of_pos_right hx hm
        _ = m * B := Nat.mul_comm B m
    have hsum : (q + 1) * m * B + m * B = (q * m + 2 * m) * B := by
      rw [← Nat.add_mul, Nat.succ_mul]
      have : q * m + m + m = q * m + 2 * m := by omega
      rw [this]
    have htot : (k + 1) * B < (q * m + 2 * m) * B := by omega
    have hx_lt : k + 1 < q * m + 2 * m := Nat.lt_of_mul_lt_mul_right htot
    omega

/-- specialization of `barrett_mod_general` to 64-bit unsigned Barrett reduction (`B = 2^64`). -/
theorem barrett_mod_exact (x m : Nat) (hm : 2 ≤ m) (hx : x < 2 ^ 63) :
    let mu := (2 ^ 64) / m
    let q := (x * mu) / (2 ^ 64)
    q * m ≤ x ∧ x - q * m < 2 * m :=
  barrett_mod_general x m (2 ^ 64) (by omega) (by decide) (by omega)

/-- exactness of portable 32-bit split `mulhi64` (used on `wasm32`) against `(a * b) / 2^64`
    (which lowers directly to `__umul64hi` on CUDA and `__uint128_t` multiply-high on `x86_64`/`aarch64`). -/
theorem mulhi64_split_exact (a b : Nat) :
    let B : Nat := 2 ^ 32
    let a0 := a % B; let a1 := a / B
    let b0 := b % B; let b1 := b / B
    let p00 := a0 * b0; let p01 := a0 * b1; let p10 := a1 * b0; let p11 := a1 * b1
    let mid := p00 / B + p01 % B + p10 % B
    p11 + p01 / B + p10 / B + mid / B = (a * b) / (2 ^ 64) := by
  intro B a0 a1 b0 b1 p00 p01 p10 p11 mid
  have hB : B > 0 := by decide
  have hB2 : B * B = 2 ^ 64 := by decide
  have ha_eq : a = a1 * B + a0 := by
    have := Nat.div_add_mod a B; rw [Nat.mul_comm] at this; exact this.symm
  have hb_eq : b = b1 * B + b0 := by
    have := Nat.div_add_mod b B; rw [Nat.mul_comm] at this; exact this.symm
  have hp00 : p00 = (p00 / B) * B + p00 % B := by
    have := Nat.div_add_mod p00 B; rw [Nat.mul_comm] at this; exact this.symm
  have hp01 : p01 = (p01 / B) * B + p01 % B := by
    have := Nat.div_add_mod p01 B; rw [Nat.mul_comm] at this; exact this.symm
  have hp10 : p10 = (p10 / B) * B + p10 % B := by
    have := Nat.div_add_mod p10 B; rw [Nat.mul_comm] at this; exact this.symm
  have hmid : mid = (mid / B) * B + mid % B := by
    have := Nat.div_add_mod mid B; rw [Nat.mul_comm] at this; exact this.symm
  have hrem_lt : (mid % B) * B + p00 % B < B * B := by
    have hm_lt : mid % B < B := Nat.mod_lt mid hB
    have hp_lt : p00 % B < B := Nat.mod_lt p00 hB
    have h1 : (mid % B + 1) * B ≤ B * B := Nat.mul_le_mul_right B hm_lt
    rw [Nat.succ_mul] at h1
    omega
  have hab : a * b = (p11 + p01 / B + p10 / B + mid / B) * (B * B) + ((mid % B) * B + p00 % B) := by
    calc a * b = (a1 * B + a0) * (b1 * B + b0) := by rw [← ha_eq, ← hb_eq]
      _ = p11 * (B * B) + (p01 + p10) * B + p00 := by
          simp only [p00, p01, p10, p11, Nat.mul_add, Nat.mul_left_comm, Nat.mul_comm]; omega
      _ = p11 * (B * B) + ((p01 / B) * B + p01 % B + ((p10 / B) * B + p10 % B)) * B + ((p00 / B) * B + p00 % B) := by
          rw [← hp01, ← hp10, ← hp00]
      _ = (p11 + p01 / B + p10 / B) * (B * B) + mid * B + p00 % B := by
          simp only [mid, Nat.mul_add, Nat.mul_assoc, Nat.mul_comm]; omega
      _ = (p11 + p01 / B + p10 / B) * (B * B) + ((mid / B) * B + mid % B) * B + p00 % B := by
          rw [← hmid]
      _ = (p11 + p01 / B + p10 / B + mid / B) * (B * B) + ((mid % B) * B + p00 % B) := by
          simp only [Nat.add_mul, Nat.mul_assoc]; omega
  rw [← hB2, hab, Nat.mul_comm _ (B * B), Nat.mul_add_div (Nat.mul_pos hB hB), Nat.div_eq_of_lt hrem_lt, Nat.add_zero]

/-- branchless runtime-modulus addition and subtraction on `[0, m)` (`glean_mod_add` / `glean_mod_sub`). -/
def modAddNat (a b m : Nat) : Nat := if a + b ≥ m then a + b - m else a + b
def modSubNat (a b m : Nat) : Nat := if a < b then a + m - b else a - b

theorem mod_add_sub_inv (a b m : Nat) (ha : a < m) (hb : b < m) :
    modSubNat (modAddNat a b m) b m = a := by
  unfold modAddNat modSubNat
  split <;> split <;> omega

theorem mod_sub_add_inv (a b m : Nat) (ha : a < m) (hb : b < m) :
    modAddNat (modSubNat a b m) b m = a := by
  unfold modAddNat modSubNat
  split <;> split <;> omega

/-- exactness of CUDA PTX `__funnelshift_r(x, x, s)` against portable 32-bit rotate-right
    for every 32-bit word `x < 2^32` and shift `s < 32`. -/
theorem rotr32_funnel_exact (x s : Nat) (hx : x < 2 ^ 32) (hs : s < 32) :
    ((x * 2 ^ 32 + x) / 2 ^ s) % 2 ^ 32 =
      if s = 0 then x else x / 2 ^ s + (x % 2 ^ s) * 2 ^ (32 - s) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hmul : (x * 2 ^ 32 + x) % 2 ^ 32 = x % 2 ^ 32 := by
      rw [Nat.add_comm, Nat.mul_comm, Nat.add_mul_mod_self_left]
    simp [hmul, Nat.mod_eq_of_lt hx]
  · simp only [hs0, ite_false]
    have hpow : 2 ^ 32 = 2 ^ s * 2 ^ (32 - s) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hps : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have hpr : 0 < 2 ^ (32 - s) := Nat.pow_pos (by decide)
    have hsplit : x * 2 ^ 32 + x =
        (x * 2 ^ (32 - s) + x / 2 ^ s) * 2 ^ s + x % 2 ^ s := by
      have hd : 2 ^ s * (x / 2 ^ s) + x % 2 ^ s = x := Nat.div_add_mod x (2 ^ s)
      rw [hpow, Nat.add_mul]
      have h1 : x * (2 ^ s * 2 ^ (32 - s)) = x * 2 ^ (32 - s) * 2 ^ s := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ s), ← Nat.mul_assoc]
      have h2 : (x / 2 ^ s) * 2 ^ s = 2 ^ s * (x / 2 ^ s) := Nat.mul_comm _ _
      omega
    have hdiv : (x * 2 ^ 32 + x) / 2 ^ s = x * 2 ^ (32 - s) + x / 2 ^ s := by
      rw [hsplit, Nat.mul_comm _ (2 ^ s), Nat.mul_add_div hps,
          Nat.div_eq_of_lt (Nat.mod_lt x hps), Nat.add_zero]
    have hmod : x * 2 ^ (32 - s) = (x / 2 ^ s) * 2 ^ 32 + (x % 2 ^ s) * 2 ^ (32 - s) := by
      have hd : 2 ^ s * (x / 2 ^ s) + x % 2 ^ s = x := Nat.div_add_mod x (2 ^ s)
      calc x * 2 ^ (32 - s)
          = (2 ^ s * (x / 2 ^ s) + x % 2 ^ s) * 2 ^ (32 - s) := by rw [hd]
        _ = 2 ^ s * (x / 2 ^ s) * 2 ^ (32 - s) + (x % 2 ^ s) * 2 ^ (32 - s) := Nat.add_mul ..
        _ = (x / 2 ^ s) * (2 ^ s * 2 ^ (32 - s)) + (x % 2 ^ s) * 2 ^ (32 - s) := by
              rw [Nat.mul_comm (2 ^ s), Nat.mul_assoc]
        _ = (x / 2 ^ s) * 2 ^ 32 + (x % 2 ^ s) * 2 ^ (32 - s) := by rw [← hpow]
    have hlt1 : x / 2 ^ s < 2 ^ (32 - s) := by
      rw [Nat.div_lt_iff_lt_mul hps]
      rw [Nat.mul_comm, ← hpow]; exact hx
    have hlt2 : (x % 2 ^ s) * 2 ^ (32 - s) + x / 2 ^ s < 2 ^ 32 := by
      have hm : x % 2 ^ s + 1 ≤ 2 ^ s := Nat.mod_lt x hps
      have hle : (x % 2 ^ s + 1) * 2 ^ (32 - s) ≤ 2 ^ s * 2 ^ (32 - s) := Nat.mul_le_mul_right _ hm
      rw [Nat.succ_mul, ← hpow] at hle
      omega
    rw [hdiv, hmod, Nat.add_assoc, Nat.mul_comm (x / 2 ^ s) (2 ^ 32),
        Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2, Nat.add_comm]

/-- exactness of CUDA PTX `__funnelshift_l(x, x, s)` against portable 32-bit rotate-left
    for every 32-bit word `x < 2^32` and shift `s < 32`. -/
theorem rotl32_funnel_exact (x s : Nat) (hx : x < 2 ^ 32) (hs : s < 32) :
    ((x * 2 ^ 32 + x) * 2 ^ s / 2 ^ 32) % 2 ^ 32 =
      if s = 0 then x else (x % 2 ^ (32 - s)) * 2 ^ s + x / 2 ^ (32 - s) := by
  by_cases hs0 : s = 0
  · subst hs0
    have hpow : 0 < 2 ^ 32 := by decide
    have hdiv : (x * 2 ^ 32 + x) / 2 ^ 32 = x := by
      rw [Nat.mul_comm x (2 ^ 32), Nat.mul_add_div hpow, Nat.div_eq_of_lt hx, Nat.add_zero]
    simp [hdiv, Nat.mod_eq_of_lt hx]
  · simp only [hs0, ite_false]
    have hpow : 2 ^ 32 = 2 ^ (32 - s) * 2 ^ s := by
      rw [← Nat.pow_add]; congr 1; omega
    have hps : 0 < 2 ^ s := Nat.pow_pos (by decide)
    have hpr : 0 < 2 ^ (32 - s) := Nat.pow_pos (by decide)
    have hdiv : (x * 2 ^ 32 + x) * 2 ^ s / 2 ^ 32 = x * 2 ^ s + x / 2 ^ (32 - s) := by
      rw [Nat.add_mul, Nat.mul_assoc x (2 ^ 32), Nat.mul_comm (2 ^ 32) (2 ^ s), ← Nat.mul_assoc]
      have hd : 2 ^ (32 - s) * (x / 2 ^ (32 - s)) + x % 2 ^ (32 - s) = x :=
        Nat.div_add_mod x (2 ^ (32 - s))
      have hterm : x * 2 ^ s = (x / 2 ^ (32 - s)) * 2 ^ 32 + (x % 2 ^ (32 - s)) * 2 ^ s := by
        calc x * 2 ^ s
            = (2 ^ (32 - s) * (x / 2 ^ (32 - s)) + x % 2 ^ (32 - s)) * 2 ^ s := by rw [hd]
          _ = 2 ^ (32 - s) * (x / 2 ^ (32 - s)) * 2 ^ s + (x % 2 ^ (32 - s)) * 2 ^ s := Nat.add_mul ..
          _ = (x / 2 ^ (32 - s)) * (2 ^ (32 - s) * 2 ^ s) + (x % 2 ^ (32 - s)) * 2 ^ s := by
                rw [Nat.mul_comm (2 ^ (32 - s)), Nat.mul_assoc]
          _ = (x / 2 ^ (32 - s)) * 2 ^ 32 + (x % 2 ^ (32 - s)) * 2 ^ s := by rw [← hpow]
      have hrem : (x % 2 ^ (32 - s)) * 2 ^ s < 2 ^ 32 := by
        rw [hpow]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt x hpr) hps
      rw [hterm, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ 32),
          Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hrem, Nat.add_zero]
    have hmod : x * 2 ^ s = (x / 2 ^ (32 - s)) * 2 ^ 32 + (x % 2 ^ (32 - s)) * 2 ^ s := by
      have hd : 2 ^ (32 - s) * (x / 2 ^ (32 - s)) + x % 2 ^ (32 - s) = x :=
        Nat.div_add_mod x (2 ^ (32 - s))
      calc x * 2 ^ s
          = (2 ^ (32 - s) * (x / 2 ^ (32 - s)) + x % 2 ^ (32 - s)) * 2 ^ s := by rw [hd]
        _ = 2 ^ (32 - s) * (x / 2 ^ (32 - s)) * 2 ^ s + (x % 2 ^ (32 - s)) * 2 ^ s := Nat.add_mul ..
        _ = (x / 2 ^ (32 - s)) * (2 ^ (32 - s) * 2 ^ s) + (x % 2 ^ (32 - s)) * 2 ^ s := by
              rw [Nat.mul_comm (2 ^ (32 - s)), Nat.mul_assoc]
        _ = (x / 2 ^ (32 - s)) * 2 ^ 32 + (x % 2 ^ (32 - s)) * 2 ^ s := by rw [← hpow]
    have hlt1 : x / 2 ^ (32 - s) < 2 ^ s := by
      rw [Nat.div_lt_iff_lt_mul hpr, Nat.mul_comm, ← hpow]; exact hx
    have hlt2 : (x % 2 ^ (32 - s)) * 2 ^ s + x / 2 ^ (32 - s) < 2 ^ 32 := by
      have hm : x % 2 ^ (32 - s) + 1 ≤ 2 ^ (32 - s) := Nat.mod_lt x hpr
      have hle : (x % 2 ^ (32 - s) + 1) * 2 ^ s ≤ 2 ^ (32 - s) * 2 ^ s := Nat.mul_le_mul_right _ hm
      rw [Nat.succ_mul, ← hpow] at hle
      omega
    rw [hdiv, hmod, Nat.add_assoc, Nat.mul_comm (x / 2 ^ (32 - s)) (2 ^ 32),
        Nat.mul_add_mod, Nat.mod_eq_of_lt hlt2]

/-- 32-bit CUDA PTX funnel-shift left/right models (`__funnelshift_l` / `__funnelshift_r`). -/
def funnelL32 (lo hi k : Nat) : Nat := ((hi * 2 ^ 32 + lo) * 2 ^ (k % 32) / 2 ^ 32) % 2 ^ 32
def funnelR32 (lo hi k : Nat) : Nat := ((hi * 2 ^ 32 + lo) / 2 ^ (k % 32)) % 2 ^ 32

private theorem funnelL32_pair (a b k : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hk : k < 32) :
    funnelL32 a b k * 2 ^ 32 + funnelL32 b a k =
      if k = 0 then b * 2 ^ 32 + a
      else ((b * 2 ^ 32 + a) % 2 ^ (64 - k)) * 2 ^ k + (b * 2 ^ 32 + a) / 2 ^ (64 - k) := by
  have hkmod : k % 32 = k := Nat.mod_eq_of_lt hk
  unfold funnelL32
  rw [hkmod]
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : (b * 2 ^ 32 + a) / 2 ^ 32 = b := by
      rw [Nat.mul_comm b (2 ^ 32), Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt ha, Nat.add_zero]
    have h2 : (a * 2 ^ 32 + b) / 2 ^ 32 = a := by
      rw [Nat.mul_comm a (2 ^ 32), Nat.mul_add_div (by decide : 0 < 2 ^ 32), Nat.div_eq_of_lt hb, Nat.add_zero]
    simp [h1, h2, Nat.mod_eq_of_lt hb, Nat.mod_eq_of_lt ha]
  · simp only [hk0, ite_false]
    have hpow32 : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
    have hpow64 : 2 ^ (64 - k) = 2 ^ (32 - k) * 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
    have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hpr : 0 < 2 ^ (32 - k) := Nat.pow_pos (by decide)
    have h32 : 0 < 2 ^ 32 := by decide
    have hmul_div : ∀ u v : Nat, u < 2 ^ 32 → v < 2 ^ 32 →
        ((u * 2 ^ 32 + v) * 2 ^ k / 2 ^ 32) % 2 ^ 32 = (u % 2 ^ (32 - k)) * 2 ^ k + v / 2 ^ (32 - k) := by
      intro u v hu hv
      have hdv : 2 ^ (32 - k) * (v / 2 ^ (32 - k)) + v % 2 ^ (32 - k) = v := Nat.div_add_mod v (2 ^ (32 - k))
      have hv_mul : v * 2 ^ k = (v / 2 ^ (32 - k)) * 2 ^ 32 + (v % 2 ^ (32 - k)) * 2 ^ k := by
        calc v * 2 ^ k
            = (2 ^ (32 - k) * (v / 2 ^ (32 - k)) + v % 2 ^ (32 - k)) * 2 ^ k := by rw [hdv]
          _ = 2 ^ (32 - k) * (v / 2 ^ (32 - k)) * 2 ^ k + (v % 2 ^ (32 - k)) * 2 ^ k := Nat.add_mul ..
          _ = (v / 2 ^ (32 - k)) * (2 ^ (32 - k) * 2 ^ k) + (v % 2 ^ (32 - k)) * 2 ^ k := by
                rw [Nat.mul_comm (2 ^ (32 - k)), Nat.mul_assoc]
          _ = (v / 2 ^ (32 - k)) * 2 ^ 32 + (v % 2 ^ (32 - k)) * 2 ^ k := by rw [← hpow32]
      have hv_rem : (v % 2 ^ (32 - k)) * 2 ^ k < 2 ^ 32 := by
        rw [hpow32]; exact Nat.mul_lt_mul_of_pos_right (Nat.mod_lt v hpr) hpk
      have hdiv_eq : (u * 2 ^ 32 + v) * 2 ^ k / 2 ^ 32 = u * 2 ^ k + v / 2 ^ (32 - k) := by
        rw [Nat.add_mul, Nat.mul_assoc u (2 ^ 32), Nat.mul_comm (2 ^ 32) (2 ^ k), ← Nat.mul_assoc,
            hv_mul, ← Nat.add_assoc, ← Nat.add_mul, Nat.mul_comm _ (2 ^ 32),
            Nat.mul_add_div h32, Nat.div_eq_of_lt hv_rem, Nat.add_zero]
      have hdu : 2 ^ (32 - k) * (u / 2 ^ (32 - k)) + u % 2 ^ (32 - k) = u := Nat.div_add_mod u (2 ^ (32 - k))
      have hu_mul : u * 2 ^ k = (u / 2 ^ (32 - k)) * 2 ^ 32 + (u % 2 ^ (32 - k)) * 2 ^ k := by
        calc u * 2 ^ k
            = (2 ^ (32 - k) * (u / 2 ^ (32 - k)) + u % 2 ^ (32 - k)) * 2 ^ k := by rw [hdu]
          _ = 2 ^ (32 - k) * (u / 2 ^ (32 - k)) * 2 ^ k + (u % 2 ^ (32 - k)) * 2 ^ k := Nat.add_mul ..
          _ = (u / 2 ^ (32 - k)) * (2 ^ (32 - k) * 2 ^ k) + (u % 2 ^ (32 - k)) * 2 ^ k := by
                rw [Nat.mul_comm (2 ^ (32 - k)), Nat.mul_assoc]
          _ = (u / 2 ^ (32 - k)) * 2 ^ 32 + (u % 2 ^ (32 - k)) * 2 ^ k := by rw [← hpow32]
      have hlt_v : v / 2 ^ (32 - k) < 2 ^ k := by
        rw [Nat.div_lt_iff_lt_mul hpr, Nat.mul_comm, ← hpow32]; exact hv
      have hlt_sum : (u % 2 ^ (32 - k)) * 2 ^ k + v / 2 ^ (32 - k) < 2 ^ 32 := by
        have hm : u % 2 ^ (32 - k) + 1 ≤ 2 ^ (32 - k) := Nat.mod_lt u hpr
        have hle : (u % 2 ^ (32 - k) + 1) * 2 ^ k ≤ 2 ^ (32 - k) * 2 ^ k := Nat.mul_le_mul_right _ hm
        rw [Nat.succ_mul, ← hpow32] at hle; omega
      rw [hdiv_eq, hu_mul, Nat.add_assoc, Nat.mul_comm (u / 2 ^ (32 - k)) (2 ^ 32),
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_sum]
    rw [hmul_div b a hb ha, hmul_div a b ha hb]
    have hdb : 2 ^ (32 - k) * (b / 2 ^ (32 - k)) + b % 2 ^ (32 - k) = b := Nat.div_add_mod b (2 ^ (32 - k))
    have hda : 2 ^ (32 - k) * (a / 2 ^ (32 - k)) + a % 2 ^ (32 - k) = a := Nat.div_add_mod a (2 ^ (32 - k))
    have hbig : b * 2 ^ 32 + a = (b / 2 ^ (32 - k)) * 2 ^ (64 - k) + ((b % 2 ^ (32 - k)) * 2 ^ 32 + a) := by
      calc b * 2 ^ 32 + a
          = (2 ^ (32 - k) * (b / 2 ^ (32 - k)) + b % 2 ^ (32 - k)) * 2 ^ 32 + a := by rw [hdb]
        _ = (b / 2 ^ (32 - k)) * (2 ^ (32 - k) * 2 ^ 32) + ((b % 2 ^ (32 - k)) * 2 ^ 32 + a) := by
              rw [Nat.add_mul, Nat.mul_comm (2 ^ (32 - k)), Nat.mul_assoc, Nat.add_assoc]
        _ = (b / 2 ^ (32 - k)) * 2 ^ (64 - k) + ((b % 2 ^ (32 - k)) * 2 ^ 32 + a) := by rw [← hpow64]
    have hrem_lt : (b % 2 ^ (32 - k)) * 2 ^ 32 + a < 2 ^ (64 - k) := by
      have hm : b % 2 ^ (32 - k) + 1 ≤ 2 ^ (32 - k) := Nat.mod_lt b hpr
      have hle : (b % 2 ^ (32 - k) + 1) * 2 ^ 32 ≤ 2 ^ (32 - k) * 2 ^ 32 := Nat.mul_le_mul_right _ hm
      rw [Nat.succ_mul, ← hpow64] at hle; omega
    have hdiv64 : (b * 2 ^ 32 + a) / 2 ^ (64 - k) = b / 2 ^ (32 - k) := by
      rw [hbig, Nat.mul_comm _ (2 ^ (64 - k)), Nat.mul_add_div (Nat.pow_pos (by decide)),
          Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
    have hmod64 : (b * 2 ^ 32 + a) % 2 ^ (64 - k) = (b % 2 ^ (32 - k)) * 2 ^ 32 + a := by
      rw [hbig, Nat.mul_comm _ (2 ^ (64 - k)), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
    rw [hdiv64, hmod64]
    have ha_mul : a * 2 ^ k = (a / 2 ^ (32 - k)) * 2 ^ 32 + (a % 2 ^ (32 - k)) * 2 ^ k := by
      calc a * 2 ^ k
          = (2 ^ (32 - k) * (a / 2 ^ (32 - k)) + a % 2 ^ (32 - k)) * 2 ^ k := by rw [hda]
        _ = 2 ^ (32 - k) * (a / 2 ^ (32 - k)) * 2 ^ k + (a % 2 ^ (32 - k)) * 2 ^ k := Nat.add_mul ..
        _ = (a / 2 ^ (32 - k)) * (2 ^ (32 - k) * 2 ^ k) + (a % 2 ^ (32 - k)) * 2 ^ k := by
              rw [Nat.mul_comm (2 ^ (32 - k)), Nat.mul_assoc]
        _ = (a / 2 ^ (32 - k)) * 2 ^ 32 + (a % 2 ^ (32 - k)) * 2 ^ k := by rw [← hpow32]
    rw [Nat.add_mul, Nat.add_mul, ha_mul]
    have hcomm : (b % 2 ^ (32 - k)) * 2 ^ k * 2 ^ 32 = (b % 2 ^ (32 - k)) * 2 ^ 32 * 2 ^ k := by
      rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k) (2 ^ 32), ← Nat.mul_assoc]
    rw [hcomm]
    ac_rfl

/-- exactness of 2-instruction CUDA PTX `__funnelshift_l` 64-bit rotate-left (with branchless `(lo, hi)` swap
    for `s ≥ 32`) against portable 64-bit rotate-left for every `x < 2^64` and `s < 64`. -/
theorem rotl64_funnel_exact (x s : Nat) (hx : x < 2 ^ 64) (hs : s < 64) :
    let lo := x % 2 ^ 32
    let hi := x / 2 ^ 32
    let a := if s < 32 then lo else hi
    let b := if s < 32 then hi else lo
    funnelL32 a b s * 2 ^ 32 + funnelL32 b a s =
      if s = 0 then x else (x % 2 ^ (64 - s)) * 2 ^ s + x / 2 ^ (64 - s) := by
  intro lo hi a b
  have hlo : lo < 2 ^ 32 := Nat.mod_lt x (by decide)
  have hhi : hi < 2 ^ 32 := by
    have : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32), ← this]; exact hx
  have hx_eq : hi * 2 ^ 32 + lo = x := by
    have := Nat.div_add_mod x (2 ^ 32); rw [Nat.mul_comm] at this; exact this
  by_cases hs32 : s < 32
  · have ha : a = lo := by simp [a, hs32]
    have hb : b = hi := by simp [b, hs32]
    rw [ha, hb, funnelL32_pair lo hi s hlo hhi hs32, hx_eq]
  · have hs_ne : s ≠ 0 := by omega
    have ha : a = hi := by simp [a, hs32]
    have hb : b = lo := by simp [b, hs32]
    have hk : s - 32 < 32 := by omega
    have hsmod : s % 32 = s - 32 := by omega
    have hfl1 : funnelL32 hi lo s = funnelL32 hi lo (s - 32) := by
      unfold funnelL32; rw [hsmod, Nat.mod_eq_of_lt hk]
    have hfl2 : funnelL32 lo hi s = funnelL32 lo hi (s - 32) := by
      unfold funnelL32; rw [hsmod, Nat.mod_eq_of_lt hk]
    rw [ha, hb, hfl1, hfl2, funnelL32_pair hi lo (s - 32) hhi hlo hk]
    simp only [hs_ne, ite_false]
    by_cases hs32eq : s = 32
    · subst hs32eq
      simp only [Nat.sub_self, ite_true]
      have : 64 - 32 = 32 := rfl
      rw [this]
    · have hk0 : s - 32 ≠ 0 := by omega
      simp only [hk0, ite_false]
      generalize hk_eq : s - 32 = k at hk hk0 ⊢
      have h64s : 64 - s = 32 - k := by omega
      have hs_eq : s = 32 + k := by omega
      have hpow_64k : 2 ^ (64 - k) = 2 ^ (32 - k) * 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
      have hpow_32 : 2 ^ 32 = 2 ^ (32 - k) * 2 ^ k := by rw [← Nat.pow_add]; congr 1; omega
      have hpow_s : 2 ^ s = 2 ^ 32 * 2 ^ k := by rw [hs_eq, Nat.pow_add]
      have hpr : 0 < 2 ^ (32 - k) := Nat.pow_pos (by decide)
      have hdlo : 2 ^ (32 - k) * (lo / 2 ^ (32 - k)) + lo % 2 ^ (32 - k) = lo := Nat.div_add_mod lo (2 ^ (32 - k))
      have hswap_big : lo * 2 ^ 32 + hi = (lo / 2 ^ (32 - k)) * 2 ^ (64 - k) + ((lo % 2 ^ (32 - k)) * 2 ^ 32 + hi) := by
        calc lo * 2 ^ 32 + hi
            = (2 ^ (32 - k) * (lo / 2 ^ (32 - k)) + lo % 2 ^ (32 - k)) * 2 ^ 32 + hi := by rw [hdlo]
          _ = (lo / 2 ^ (32 - k)) * (2 ^ (32 - k) * 2 ^ 32) + ((lo % 2 ^ (32 - k)) * 2 ^ 32 + hi) := by
                rw [Nat.add_mul, Nat.mul_comm (2 ^ (32 - k)), Nat.mul_assoc, Nat.add_assoc]
          _ = (lo / 2 ^ (32 - k)) * 2 ^ (64 - k) + ((lo % 2 ^ (32 - k)) * 2 ^ 32 + hi) := by rw [← hpow_64k]
      have hrem_lt : (lo % 2 ^ (32 - k)) * 2 ^ 32 + hi < 2 ^ (64 - k) := by
        have hm : lo % 2 ^ (32 - k) + 1 ≤ 2 ^ (32 - k) := Nat.mod_lt lo hpr
        have hle : (lo % 2 ^ (32 - k) + 1) * 2 ^ 32 ≤ 2 ^ (32 - k) * 2 ^ 32 := Nat.mul_le_mul_right _ hm
        rw [Nat.succ_mul, ← hpow_64k] at hle; omega
      have hdiv_lhs : (lo * 2 ^ 32 + hi) / 2 ^ (64 - k) = lo / 2 ^ (32 - k) := by
        rw [hswap_big, Nat.mul_comm _ (2 ^ (64 - k)), Nat.mul_add_div (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      have hmod_lhs : (lo * 2 ^ 32 + hi) % 2 ^ (64 - k) = (lo % 2 ^ (32 - k)) * 2 ^ 32 + hi := by
        rw [hswap_big, Nat.mul_comm _ (2 ^ (64 - k)), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      have hx_split : x = (hi * 2 ^ k + lo / 2 ^ (32 - k)) * 2 ^ (32 - k) + lo % 2 ^ (32 - k) := by
        rw [← hx_eq, Nat.add_mul, Nat.mul_assoc, Nat.mul_comm (2 ^ k) (2 ^ (32 - k)), ← hpow_32]
        have hlo_eq : lo / 2 ^ (32 - k) * 2 ^ (32 - k) + lo % 2 ^ (32 - k) = lo := by
          rw [Nat.mul_comm]; exact hdlo
        rw [Nat.add_assoc, hlo_eq]
      have hdiv_rhs : x / 2 ^ (64 - s) = hi * 2 ^ k + lo / 2 ^ (32 - k) := by
        rw [h64s, hx_split, Nat.mul_comm _ (2 ^ (32 - k)), Nat.mul_add_div hpr,
            Nat.div_eq_of_lt (Nat.mod_lt lo hpr), Nat.add_zero]
      have hmod_rhs : x % 2 ^ (64 - s) = lo % 2 ^ (32 - k) := by
        rw [h64s, hx_split, Nat.mul_comm _ (2 ^ (32 - k)), Nat.mul_add_mod,
            Nat.mod_eq_of_lt (Nat.mod_lt lo hpr)]
      rw [hdiv_lhs, hmod_lhs, hdiv_rhs, hmod_rhs, hpow_s, Nat.add_mul, Nat.mul_assoc]
      ac_rfl

private theorem funnelR32_pair (a b k : Nat) (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) (hk : k < 32) :
    funnelR32 b a k * 2 ^ 32 + funnelR32 a b k =
      if k = 0 then b * 2 ^ 32 + a
      else (b * 2 ^ 32 + a) / 2 ^ k + ((b * 2 ^ 32 + a) % 2 ^ k) * 2 ^ (64 - k) := by
  have hkmod : k % 32 = k := Nat.mod_eq_of_lt hk
  unfold funnelR32
  rw [hkmod]
  by_cases hk0 : k = 0
  · subst hk0
    have h1 : (b * 2 ^ 32 + a) % 2 ^ 32 = a := by
      rw [Nat.mul_comm b (2 ^ 32), Nat.mul_add_mod, Nat.mod_eq_of_lt ha]
    have h2 : (a * 2 ^ 32 + b) % 2 ^ 32 = b := by
      rw [Nat.mul_comm a (2 ^ 32), Nat.mul_add_mod, Nat.mod_eq_of_lt hb]
    simp [h1, h2]
  · simp only [hk0, ite_false]
    have hpow32 : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
    have hpow64 : 2 ^ (64 - k) = 2 ^ (32 - k) * 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
    have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
    have hpr : 0 < 2 ^ (32 - k) := Nat.pow_pos (by decide)
    have hdiv_pair : ∀ u v : Nat, u < 2 ^ 32 → v < 2 ^ 32 →
        ((u * 2 ^ 32 + v) / 2 ^ k) % 2 ^ 32 = (u % 2 ^ k) * 2 ^ (32 - k) + v / 2 ^ k := by
      intro u v hu hv
      have hdv : 2 ^ k * (v / 2 ^ k) + v % 2 ^ k = v := Nat.div_add_mod v (2 ^ k)
      have hsplit : u * 2 ^ 32 + v = (u * 2 ^ (32 - k) + v / 2 ^ k) * 2 ^ k + v % 2 ^ k := by
        rw [hpow32, Nat.add_mul]
        have h1 : u * (2 ^ k * 2 ^ (32 - k)) = u * 2 ^ (32 - k) * 2 ^ k := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc]
        have h2 : v / 2 ^ k * 2 ^ k = 2 ^ k * (v / 2 ^ k) := Nat.mul_comm ..
        omega
      have hdiv_eq : (u * 2 ^ 32 + v) / 2 ^ k = u * 2 ^ (32 - k) + v / 2 ^ k := by
        rw [hsplit, Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hpk, Nat.div_eq_of_lt (Nat.mod_lt v hpk), Nat.add_zero]
      have hdu : 2 ^ k * (u / 2 ^ k) + u % 2 ^ k = u := Nat.div_add_mod u (2 ^ k)
      have hu_mul : u * 2 ^ (32 - k) = (u / 2 ^ k) * 2 ^ 32 + (u % 2 ^ k) * 2 ^ (32 - k) := by
        calc u * 2 ^ (32 - k)
            = (2 ^ k * (u / 2 ^ k) + u % 2 ^ k) * 2 ^ (32 - k) := by rw [hdu]
          _ = 2 ^ k * (u / 2 ^ k) * 2 ^ (32 - k) + (u % 2 ^ k) * 2 ^ (32 - k) := Nat.add_mul ..
          _ = (u / 2 ^ k) * (2 ^ k * 2 ^ (32 - k)) + (u % 2 ^ k) * 2 ^ (32 - k) := by
                rw [Nat.mul_comm (2 ^ k), Nat.mul_assoc]
          _ = (u / 2 ^ k) * 2 ^ 32 + (u % 2 ^ k) * 2 ^ (32 - k) := by rw [← hpow32]
      have hlt_v : v / 2 ^ k < 2 ^ (32 - k) := by
        rw [Nat.div_lt_iff_lt_mul hpk, Nat.mul_comm, ← hpow32]; exact hv
      have hlt_sum : (u % 2 ^ k) * 2 ^ (32 - k) + v / 2 ^ k < 2 ^ 32 := by
        have hm : u % 2 ^ k + 1 ≤ 2 ^ k := Nat.mod_lt u hpk
        have hle : (u % 2 ^ k + 1) * 2 ^ (32 - k) ≤ 2 ^ k * 2 ^ (32 - k) := Nat.mul_le_mul_right _ hm
        rw [Nat.succ_mul, ← hpow32] at hle; omega
      rw [hdiv_eq, hu_mul, Nat.add_assoc, Nat.mul_comm (u / 2 ^ k) (2 ^ 32),
          Nat.mul_add_mod, Nat.mod_eq_of_lt hlt_sum]
    rw [hdiv_pair a b ha hb, hdiv_pair b a hb ha]
    have hda : 2 ^ k * (a / 2 ^ k) + a % 2 ^ k = a := Nat.div_add_mod a (2 ^ k)
    have hdb : 2 ^ k * (b / 2 ^ k) + b % 2 ^ k = b := Nat.div_add_mod b (2 ^ k)
    have hbig : b * 2 ^ 32 + a = (b * 2 ^ (32 - k) + a / 2 ^ k) * 2 ^ k + a % 2 ^ k := by
      rw [hpow32, Nat.add_mul]
      have h1 : b * (2 ^ k * 2 ^ (32 - k)) = b * 2 ^ (32 - k) * 2 ^ k := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc]
      have h2 : a / 2 ^ k * 2 ^ k = 2 ^ k * (a / 2 ^ k) := Nat.mul_comm ..
      omega
    have hdiv64 : (b * 2 ^ 32 + a) / 2 ^ k = b * 2 ^ (32 - k) + a / 2 ^ k := by
      rw [hbig, Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hpk, Nat.div_eq_of_lt (Nat.mod_lt a hpk), Nat.add_zero]
    have hmod64 : (b * 2 ^ 32 + a) % 2 ^ k = a % 2 ^ k := by
      rw [hbig, Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt a hpk)]
    have hb_mul : b * 2 ^ (32 - k) = (b / 2 ^ k) * 2 ^ 32 + (b % 2 ^ k) * 2 ^ (32 - k) := by
      calc b * 2 ^ (32 - k)
          = (2 ^ k * (b / 2 ^ k) + b % 2 ^ k) * 2 ^ (32 - k) := by rw [hdb]
        _ = 2 ^ k * (b / 2 ^ k) * 2 ^ (32 - k) + (b % 2 ^ k) * 2 ^ (32 - k) := Nat.add_mul ..
        _ = (b / 2 ^ k) * (2 ^ k * 2 ^ (32 - k)) + (b % 2 ^ k) * 2 ^ (32 - k) := by
              rw [Nat.mul_comm (2 ^ k), Nat.mul_assoc]
        _ = (b / 2 ^ k) * 2 ^ 32 + (b % 2 ^ k) * 2 ^ (32 - k) := by rw [← hpow32]
    rw [hdiv64, hmod64, hb_mul, hpow64, Nat.add_mul, Nat.mul_assoc]
    ac_rfl

/-- exactness of 2-instruction CUDA PTX `__funnelshift_r` 64-bit rotate-right (with branchless `(lo, hi)` swap
    for `s ≥ 32`) against portable 64-bit rotate-right for every `x < 2^64` and `s < 64`. -/
theorem rotr64_funnel_exact (x s : Nat) (hx : x < 2 ^ 64) (hs : s < 64) :
    let lo := x % 2 ^ 32
    let hi := x / 2 ^ 32
    let a := if s < 32 then lo else hi
    let b := if s < 32 then hi else lo
    funnelR32 b a s * 2 ^ 32 + funnelR32 a b s =
      if s = 0 then x else x / 2 ^ s + (x % 2 ^ s) * 2 ^ (64 - s) := by
  intro lo hi a b
  have hlo : lo < 2 ^ 32 := Nat.mod_lt x (by decide)
  have hhi : hi < 2 ^ 32 := by
    have : 2 ^ 64 = 2 ^ 32 * 2 ^ 32 := by decide
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2 ^ 32), ← this]; exact hx
  have hx_eq : hi * 2 ^ 32 + lo = x := by
    have := Nat.div_add_mod x (2 ^ 32); rw [Nat.mul_comm] at this; exact this
  by_cases hs32 : s < 32
  · have ha : a = lo := by simp [a, hs32]
    have hb : b = hi := by simp [b, hs32]
    rw [ha, hb, funnelR32_pair lo hi s hlo hhi hs32, hx_eq]
  · have hs_ne : s ≠ 0 := by omega
    have ha : a = hi := by simp [a, hs32]
    have hb : b = lo := by simp [b, hs32]
    have hk : s - 32 < 32 := by omega
    have hsmod : s % 32 = s - 32 := by omega
    have hfr1 : funnelR32 lo hi s = funnelR32 lo hi (s - 32) := by
      unfold funnelR32; rw [hsmod, Nat.mod_eq_of_lt hk]
    have hfr2 : funnelR32 hi lo s = funnelR32 hi lo (s - 32) := by
      unfold funnelR32; rw [hsmod, Nat.mod_eq_of_lt hk]
    rw [ha, hb, hfr1, hfr2, funnelR32_pair hi lo (s - 32) hhi hlo hk]
    simp only [hs_ne, ite_false]
    by_cases hs32eq : s = 32
    · subst hs32eq
      simp only [Nat.sub_self, ite_true]
      have : 64 - 32 = 32 := rfl
      rw [this, Nat.add_comm]
    · have hk0 : s - 32 ≠ 0 := by omega
      simp only [hk0, ite_false]
      generalize hk_eq : s - 32 = k at hk hk0 ⊢
      have h64s : 64 - s = 32 - k := by omega
      have hs_eq : s = 32 + k := by omega
      have hpow_32 : 2 ^ 32 = 2 ^ k * 2 ^ (32 - k) := by rw [← Nat.pow_add]; congr 1; omega
      have hpow_s : 2 ^ s = 2 ^ k * 2 ^ 32 := by rw [hs_eq, Nat.add_comm, Nat.pow_add]
      have hpow_64k : 2 ^ (64 - k) = 2 ^ (32 - k) * 2 ^ 32 := by rw [← Nat.pow_add]; congr 1; omega
      have hpk : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have hdhi : 2 ^ k * (hi / 2 ^ k) + hi % 2 ^ k = hi := Nat.div_add_mod hi (2 ^ k)
      have hswap_big : lo * 2 ^ 32 + hi = (lo * 2 ^ (32 - k) + hi / 2 ^ k) * 2 ^ k + hi % 2 ^ k := by
        rw [hpow_32, Nat.add_mul]
        have h1 : lo * (2 ^ k * 2 ^ (32 - k)) = lo * 2 ^ (32 - k) * 2 ^ k := by
          rw [Nat.mul_assoc, Nat.mul_comm (2 ^ k), ← Nat.mul_assoc]
        have h2 : hi / 2 ^ k * 2 ^ k = 2 ^ k * (hi / 2 ^ k) := Nat.mul_comm ..
        omega
      have hdiv_lhs : (lo * 2 ^ 32 + hi) / 2 ^ k = lo * 2 ^ (32 - k) + hi / 2 ^ k := by
        rw [hswap_big, Nat.mul_comm _ (2 ^ k), Nat.mul_add_div hpk, Nat.div_eq_of_lt (Nat.mod_lt hi hpk), Nat.add_zero]
      have hmod_lhs : (lo * 2 ^ 32 + hi) % 2 ^ k = hi % 2 ^ k := by
        rw [hswap_big, Nat.mul_comm _ (2 ^ k), Nat.mul_add_mod, Nat.mod_eq_of_lt (Nat.mod_lt hi hpk)]
      have hx_split : x = (hi / 2 ^ k) * 2 ^ s + ((hi % 2 ^ k) * 2 ^ 32 + lo) := by
        calc x = hi * 2 ^ 32 + lo := hx_eq.symm
          _ = (2 ^ k * (hi / 2 ^ k) + hi % 2 ^ k) * 2 ^ 32 + lo := by rw [hdhi]
          _ = (hi / 2 ^ k) * (2 ^ k * 2 ^ 32) + ((hi % 2 ^ k) * 2 ^ 32 + lo) := by
                rw [Nat.add_mul, Nat.mul_comm (2 ^ k), Nat.mul_assoc, Nat.add_assoc]
          _ = (hi / 2 ^ k) * 2 ^ s + ((hi % 2 ^ k) * 2 ^ 32 + lo) := by rw [← hpow_s]
      have hrem_lt : (hi % 2 ^ k) * 2 ^ 32 + lo < 2 ^ s := by
        have hm : hi % 2 ^ k + 1 ≤ 2 ^ k := Nat.mod_lt hi hpk
        have hle : (hi % 2 ^ k + 1) * 2 ^ 32 ≤ 2 ^ k * 2 ^ 32 := Nat.mul_le_mul_right _ hm
        rw [Nat.succ_mul, ← hpow_s] at hle; omega
      have hdiv_rhs : x / 2 ^ s = hi / 2 ^ k := by
        rw [hx_split, Nat.mul_comm _ (2 ^ s), Nat.mul_add_div (Nat.pow_pos (by decide)),
            Nat.div_eq_of_lt hrem_lt, Nat.add_zero]
      have hmod_rhs : x % 2 ^ s = (hi % 2 ^ k) * 2 ^ 32 + lo := by
        rw [hx_split, Nat.mul_comm _ (2 ^ s), Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]
      rw [hdiv_lhs, hmod_lhs, hdiv_rhs, hmod_rhs, h64s, hpow_64k, Nat.add_mul]
      have hcomm : (hi % 2 ^ k) * 2 ^ 32 * 2 ^ (32 - k) = (hi % 2 ^ k) * (2 ^ (32 - k) * 2 ^ 32) := by
        rw [Nat.mul_assoc, Nat.mul_comm (2 ^ 32) (2 ^ (32 - k))]
      rw [hcomm]
      ac_rfl

/-- barrett constant multiplier `floor(2^64 / m)` for non-power-of-two `m` in `[3, 2^31 - 1]`. -/
def barrettMu (m : Int) : Option Nat :=
  if 3 ≤ m && m < 2 ^ 31 then
    let mn := m.toNat
    if (mn &&& (mn - 1)) == 0 then none
    else some ((2 ^ 64 : Nat) / mn)
  else none

/-! ### structural syntactic equality on `Ex` and `St` (reduces under `decide`) -/

mutual
def Ex.eqSyn : Ex → Ex → Bool
  | .num a, .num b => a == b
  | .var x, .var y => x == y
  | .at a i, .at b j => a == b && exListEqSyn i j
  | .seen f i, .seen g j => f == g && exListEqSyn i j
  | _, _ => false
def exListEqSyn : List Ex → List Ex → Bool
  | [], [] => true
  | e1 :: l1, e2 :: l2 => e1.eqSyn e2 && exListEqSyn l1 l2
  | _, _ => false
end

mutual
theorem exEqSyn_eq : (e1 e2 : Ex) → e1.eqSyn e2 = true → e1 = e2
  | .num a, .num b, h => by simp only [Ex.eqSyn, beq_iff_eq] at h; rw [h]
  | .var x, .var y, h => by simp only [Ex.eqSyn, beq_iff_eq] at h; rw [h]
  | .at a i, .at b j, h => by
      simp only [Ex.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, exListEqSyn_eq i j h.2]
  | .seen f i, .seen g j, h => by
      simp only [Ex.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1, exListEqSyn_eq i j h.2]
  | .num _, .var _, h | .num _, .at _ _, h | .num _, .seen _ _, h
  | .var _, .num _, h | .var _, .at _ _, h | .var _, .seen _ _, h
  | .at _ _, .num _, h | .at _ _, .var _, h | .at _ _, .seen _ _, h
  | .seen _ _, .num _, h | .seen _ _, .var _, h | .seen _ _, .at _ _, h => by
      simp [Ex.eqSyn] at h
theorem exListEqSyn_eq : (l1 l2 : List Ex) → exListEqSyn l1 l2 = true → l1 = l2
  | [], [], _ => rfl
  | e1 :: l1, e2 :: l2, h => by
      simp only [exListEqSyn, Bool.and_eq_true] at h
      rw [exEqSyn_eq e1 e2 h.1, exListEqSyn_eq l1 l2 h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [exListEqSyn] at h
end

def St.eqSyn : St → St → Bool
  | .skip, .skip => true
  | .act o1 a1 i1 e1, .act o2 a2 i2 e2 => o1 == o2 && a1 == a2 && exListEqSyn i1 i2 && e1.eqSyn e2
  | .swap a1 i1 b1 j1, .swap a2 i2 b2 j2 => a1 == a2 && exListEqSyn i1 i2 && b1 == b2 && exListEqSyn j1 j2
  | .trade a1 i1 m1 b1 j1 n1, .trade a2 i2 m2 b2 j2 n2 =>
      a1 == a2 && exListEqSyn i1 i2 && m1.eqSyn m2 && b1 == b2 && exListEqSyn j1 j2 && n1.eqSyn n2
  | .seq s1 t1, .seq s2 t2 => s1.eqSyn s2 && t1.eqSyn t2
  | .when c1 s1, .when c2 s2 => c1.eqSyn c2 && s1.eqSyn s2
  | .let x1 e1 s1, .let x2 e2 s2 => x1 == x2 && e1.eqSyn e2 && s1.eqSyn s2
  | .each u1 x1 n1 s1, .each u2 x2 n2 s2 => u1 == u2 && x1 == x2 && n1.eqSyn n2 && s1.eqSyn s2
  | .once o1 a1 i1 c1 s1, .once o2 a2 i2 c2 s2 =>
      o1 == o2 && a1 == a2 && exListEqSyn i1 i2 && c1.eqSyn c2 && s1.eqSyn s2
  | .given f1 l1 r1 t1 s1, .given f2 l2 r2 t2 s2 =>
      f1 == f2 && exListEqSyn l1 l2 && r1 == r2 && t1 == t2 && s1.eqSyn s2
  | .lend a1 n1 s1, .lend a2 n2 s2 => a1 == a2 && n1 == n2 && s1.eqSyn s2
  | _, _ => false

theorem eqSyn_eq : (s t : St) → s.eqSyn t = true → s = t
  | .skip, .skip, _ => rfl
  | .act o1 a1 i1 e1, .act o2 a2 i2 e2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, exListEqSyn_eq i1 i2 h.1.2, exEqSyn_eq e1 e2 h.2]
  | .swap a1 i1 b1 j1, .swap a2 i2 b2 j2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, exListEqSyn_eq i1 i2 h.1.1.2, h.1.2, exListEqSyn_eq j1 j2 h.2]
  | .trade a1 i1 m1 b1 j1 n1, .trade a2 i2 m2 b2 j2 n2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1.1, exListEqSyn_eq i1 i2 h.1.1.1.1.2, exEqSyn_eq m1 m2 h.1.1.1.2,
          h.1.1.2, exListEqSyn_eq j1 j2 h.1.2, exEqSyn_eq n1 n2 h.2]
  | .seq s1 t1, .seq s2 t2, h => by
      simp only [St.eqSyn, Bool.and_eq_true] at h
      rw [eqSyn_eq s1 s2 h.1, eqSyn_eq t1 t2 h.2]
  | .when c1 s1, .when c2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true] at h
      rw [exEqSyn_eq c1 c2 h.1, eqSyn_eq s1 s2 h.2]
  | .let x1 e1 s1, .let x2 e2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, exEqSyn_eq e1 e2 h.1.2, eqSyn_eq s1 s2 h.2]
  | .each u1 x1 n1 s1, .each u2 x2 n2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1, h.1.1.2, exEqSyn_eq n1 n2 h.1.2, eqSyn_eq s1 s2 h.2]
  | .once o1 a1 i1 c1 s1, .once o2 a2 i2 c2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1, h.1.1.1.2, exListEqSyn_eq i1 i2 h.1.1.2, exEqSyn_eq c1 c2 h.1.2, eqSyn_eq s1 s2 h.2]
  | .given f1 l1 r1 t1 s1, .given f2 l2 r2 t2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1.1.1, exListEqSyn_eq l1 l2 h.1.1.1.2, h.1.1.2, h.1.2, eqSyn_eq s1 s2 h.2]
  | .lend a1 n1 s1, .lend a2 n2 s2, h => by
      simp only [St.eqSyn, Bool.and_eq_true, beq_iff_eq] at h
      rw [h.1.1, h.1.2, eqSyn_eq s1 s2 h.2]
  | .skip, .act .., h | .skip, .swap .., h | .skip, .trade .., h | .skip, .seq .., h
  | .skip, .when .., h | .skip, .let .., h | .skip, .each .., h | .skip, .once .., h
  | .skip, .given .., h | .skip, .lend .., h
  | .act .., .skip, h | .act .., .swap .., h | .act .., .trade .., h | .act .., .seq .., h
  | .act .., .when .., h | .act .., .let .., h | .act .., .each .., h | .act .., .once .., h
  | .act .., .given .., h | .act .., .lend .., h
  | .swap .., .skip, h | .swap .., .act .., h | .swap .., .trade .., h | .swap .., .seq .., h
  | .swap .., .when .., h | .swap .., .let .., h | .swap .., .each .., h | .swap .., .once .., h
  | .swap .., .given .., h | .swap .., .lend .., h
  | .trade .., .skip, h | .trade .., .act .., h | .trade .., .swap .., h | .trade .., .seq .., h
  | .trade .., .when .., h | .trade .., .let .., h | .trade .., .each .., h | .trade .., .once .., h
  | .trade .., .given .., h | .trade .., .lend .., h
  | .seq .., .skip, h | .seq .., .act .., h | .seq .., .swap .., h | .seq .., .trade .., h
  | .seq .., .when .., h | .seq .., .let .., h | .seq .., .each .., h | .seq .., .once .., h
  | .seq .., .given .., h | .seq .., .lend .., h
  | .when .., .skip, h | .when .., .act .., h | .when .., .swap .., h | .when .., .trade .., h
  | .when .., .seq .., h | .when .., .let .., h | .when .., .each .., h | .when .., .once .., h
  | .when .., .given .., h | .when .., .lend .., h
  | .let .., .skip, h | .let .., .act .., h | .let .., .swap .., h | .let .., .trade .., h
  | .let .., .seq .., h | .let .., .when .., h | .let .., .each .., h | .let .., .once .., h
  | .let .., .given .., h | .let .., .lend .., h
  | .each .., .skip, h | .each .., .act .., h | .each .., .swap .., h | .each .., .trade .., h
  | .each .., .seq .., h | .each .., .when .., h | .each .., .let .., h | .each .., .once .., h
  | .each .., .given .., h | .each .., .lend .., h
  | .once .., .skip, h | .once .., .act .., h | .once .., .swap .., h | .once .., .trade .., h
  | .once .., .seq .., h | .once .., .when .., h | .once .., .let .., h | .once .., .each .., h
  | .once .., .given .., h | .once .., .lend .., h
  | .given .., .skip, h | .given .., .act .., h | .given .., .swap .., h | .given .., .trade .., h
  | .given .., .seq .., h | .given .., .when .., h | .given .., .let .., h | .given .., .each .., h
  | .given .., .once .., h | .given .., .lend .., h
  | .lend .., .skip, h | .lend .., .act .., h | .lend .., .swap .., h | .lend .., .trade .., h
  | .lend .., .seq .., h | .lend .., .when .., h | .lend .., .let .., h | .lend .., .each .., h
  | .lend .., .once .., h | .lend .., .given .., h => by simp [St.eqSyn] at h

/-! ### wave o1: ring expression simplifier (`Ex.opt`) -/

def optSeen (f : String) : List Ex → Ex
  | [a] =>
      if f == "-" then
        match a with
        | .num n => .num (-n)
        | .seen "-" [x] => x
        | _ => .seen f [a]
      else .seen f [a]
  | [a, b] =>
      match f, a, b with
      | "+", .num x, .num y => .num (x + y)
      | "+", x, .num 0 => x
      | "+", .num 0, y => y
      | "-", .num x, .num y => .num (x - y)
      | "-", x, .num 0 => x
      | "-", x, y => if x.eqSyn y then .num 0 else .seen "-" [x, y]
      | "*", .num x, .num y => .num (x * y)
      | "*", x, .num 1 => x
      | "*", .num 1, y => y
      | "*", _, .num 0 => .num 0
      | "*", .num 0, _ => .num 0
      | "^", .num x, .num y =>
          if 0 ≤ x && 0 ≤ y && x < 2 ^ 63 && y < 2 ^ 63 then .num (Int.ofNat (x.toNat ^^^ y.toNat))
          else if y == 0 then .num x else if x == 0 then .num y else if x == y then .num 0 else .seen "^" [.num x, .num y]
      | "^", x, .num 0 => x
      | "^", .num 0, y => y
      | "^", x, y => if x.eqSyn y then .num 0 else .seen "^" [x, y]
      | "&", .num x, .num y =>
          if 0 ≤ x && 0 ≤ y && x < 2 ^ 63 && y < 2 ^ 63 then .num (Int.ofNat (x.toNat &&& y.toNat))
          else if y == 0 || x == 0 then .num 0 else if x == y then .num x else .seen "&" [.num x, .num y]
      | "&", _, .num 0 => .num 0
      | "&", .num 0, _ => .num 0
      | "&", x, y => if x.eqSyn y then x else .seen "&" [x, y]
      | "|", .num x, .num y =>
          if 0 ≤ x && 0 ≤ y && x < 2 ^ 63 && y < 2 ^ 63 then .num (Int.ofNat (x.toNat ||| y.toNat))
          else if y == 0 then .num x else if x == 0 then .num y else if x == y then .num x else .seen "|" [.num x, .num y]
      | "|", x, .num 0 => x
      | "|", .num 0, y => y
      | "|", x, y => if x.eqSyn y then x else .seen "|" [x, y]
      | "<<", .num x, .num y =>
          if 0 ≤ x && 0 ≤ y && y ≤ 62 && x * (2 ^ y.toNat : Int) < 2 ^ 63 then .num (x * (2 ^ y.toNat : Int))
          else if y == 0 then .num x else .seen "<<" [.num x, .num y]
      | "<<", x, .num 0 => x
      | ">>", .num x, .num y =>
          if 0 ≤ x && 0 ≤ y && y ≤ 62 then .num (x / (2 ^ y.toNat : Int))
          else if y == 0 then .num x else .seen ">>" [.num x, .num y]
      | ">>", x, .num 0 => x
      | "<",  .num x, .num y => .num (if x < y then 1 else 0)
      | "<=", .num x, .num y => .num (if x ≤ y then 1 else 0)
      | ">",  .num x, .num y => .num (if x > y then 1 else 0)
      | ">=", .num x, .num y => .num (if x ≥ y then 1 else 0)
      | "==", .num x, .num y => .num (if x == y then 1 else 0)
      | "!=", .num x, .num y => .num (if x != y then 1 else 0)
      | f, a, b => .seen f [a, b]
  | [c, a, b] =>
      if f == "?" then
        match c with
        | .num k => if k != 0 then a else b
        | _ => if a.eqSyn b then a else .seen "?" [c, a, b]
      else .seen f [c, a, b]
  | l => .seen f l

mutual
def Ex.opt : Ex → Ex
  | .num n => .num n
  | .var x => .var x
  | .at a i => .at a (opts i)
  | .seen f i => optSeen f (opts i)
def opts : List Ex → List Ex
  | [] => []
  | e :: l => e.opt :: opts l
end

theorem optSeen_val (r : Names) (t : Tables) (ht : BitTables t) (w : World) (f : String) (l : List Ex) :
    (optSeen f l).val r t w = t f (vals r t w l) := by
  cases l with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil =>
      unfold optSeen
      by_cases hf : f = "-"
      · subst hf
        simp only [beq_self_eq_true, ite_true]
        cases a with
        | num n => simp [Ex.val, vals, ht.std.2.2.2]
        | var _ | «at» _ _ => rfl
        | seen g args =>
          by_cases hg : g = "-"
          · subst hg
            cases args with
            | nil => rfl
            | cons x rest =>
              cases rest with
              | nil => simp [Ex.val, vals, ht.std.2.2.2]
              | cons _ _ => rfl
          · simp [hg, Ex.val, vals]
      · simp [hf, Ex.val, vals]
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        simp only [optSeen]
        split <;> simp only [Ex.val, vals]
        · rw [ht.std.1]
        · rw [ht.std.1]; omega
        · rw [ht.std.1]; omega
        · rw [ht.std.2.1]
        · rw [ht.std.2.1]; omega
        · split
          · next heq => rw [exEqSyn_eq _ _ heq, ht.std.2.1]; simp [Ex.val]
          · rfl
        · rw [ht.std.2.2.1]
        · rw [ht.std.2.2.1]; simp
        · rw [ht.std.2.2.1]; simp
        · rw [ht.std.2.2.1]; simp
        · rw [ht.std.2.2.1]; simp
        · next x y =>
          split
          · next h =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            rw [ht.xorFold x y h.1.1.1 h.1.1.2 h.1.2 h.2]; rfl
          · split
            · next hy => simp only [beq_iff_eq] at hy; subst hy; rw [ht.xorR0]; rfl
            · split
              · next hx => simp only [beq_iff_eq] at hx; subst hx; rw [ht.xorL0]; rfl
              · split
                · next hxy => simp only [beq_iff_eq] at hxy; subst hxy; rw [ht.xorSelf]; rfl
                · rfl
        · rw [ht.xorR0]
        · rw [ht.xorL0]
        · split
          · next heq => rw [exEqSyn_eq _ _ heq, ht.xorSelf]; rfl
          · rfl
        · next x y =>
          split
          · next h =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            rw [ht.andFold x y h.1.1.1 h.1.1.2 h.1.2 h.2]; rfl
          · split
            · next h0 =>
              simp only [Bool.or_eq_true, beq_iff_eq] at h0
              rcases h0 with rfl | rfl
              · rw [ht.andR0]; rfl
              · rw [ht.andL0]; rfl
            · split
              · next hxy => simp only [beq_iff_eq] at hxy; subst hxy; rw [ht.andSelf]; rfl
              · rfl
        · rw [ht.andR0]
        · rw [ht.andL0]
        · split
          · next heq => rw [exEqSyn_eq _ _ heq, ht.andSelf]
          · rfl
        · next x y =>
          split
          · next h =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            rw [ht.orFold x y h.1.1.1 h.1.1.2 h.1.2 h.2]; rfl
          · split
            · next hy => simp only [beq_iff_eq] at hy; subst hy; rw [ht.orR0]; rfl
            · split
              · next hx => simp only [beq_iff_eq] at hx; subst hx; rw [ht.orL0]; rfl
              · split
                · next hxy => simp only [beq_iff_eq] at hxy; subst hxy; rw [ht.orSelf]; rfl
                · rfl
        · rw [ht.orR0]
        · rw [ht.orL0]
        · split
          · next heq => rw [exEqSyn_eq _ _ heq, ht.orSelf]
          · rfl
        · next x y =>
          split
          · next h =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            rw [ht.shlFold x y h.1.1.1 h.1.1.2 h.1.2 h.2]; rfl
          · split
            · next hy => simp only [beq_iff_eq] at hy; subst hy; rw [ht.shl0]; rfl
            · rfl
        · rw [ht.shl0]
        · next x y =>
          split
          · next h =>
            simp only [Bool.and_eq_true, decide_eq_true_eq] at h
            rw [ht.shrFold x y h.1.1 h.1.2 h.2]; rfl
          · split
            · next hy => simp only [beq_iff_eq] at hy; subst hy; rw [ht.shr0]; rfl
            · rfl
        · rw [ht.shr0]
        · rw [ht.ltFold]
        · rw [ht.leFold]
        · rw [ht.gtFold]
        · rw [ht.geFold]
        · rw [ht.eqFold]
        · rw [ht.neFold]
      | cons c rest3 =>
        cases rest3 with
        | nil =>
          unfold optSeen
          by_cases hf : f = "?"
          · subst hf
            simp only [beq_self_eq_true, ite_true]
            cases a with
            | num k =>
              dsimp only
              by_cases hk : k = 0
              · subst hk; simp [Ex.val, vals, ht.tern]
              · have hne : (k != 0) = true := by simp [hk]
                simp [hne, hk, Ex.val, vals, ht.tern]
            | var _ | «at» _ _ | seen _ _ =>
              dsimp only
              by_cases heq : b.eqSyn c = true
              · simp only [heq, ite_true]
                rw [exEqSyn_eq b c heq, vals, vals, vals, vals, ht.tern]
                simp
              · simp [heq, Ex.val, vals]
          · simp [hf, Ex.val, vals]
        | cons _ _ => rfl

mutual
theorem opt_val (r : Names) (t : Tables) (ht : BitTables t) (w : World) : (e : Ex) →
    e.opt.val r t w = e.val r t w
  | .num _ => rfl
  | .var _ => rfl
  | .at a i => by simp only [Ex.opt, Ex.val, opts_val r t ht w i]
  | .seen f i => by simp only [Ex.opt, Ex.val, optSeen_val r t ht w f (opts i), opts_val r t ht w i]
theorem opts_val (r : Names) (t : Tables) (ht : BitTables t) (w : World) : (l : List Ex) →
    vals r t w (opts l) = vals r t w l
  | [] => rfl
  | e :: l => by simp only [opts, vals, opt_val r t ht w e, opts_val r t ht w l]
end

theorem optSeen_reads (f : String) (l : List Ex) (x : String) :
    x ∈ (optSeen f l).reads → x ∈ readss l := by
  cases l with
  | nil => intro h; exact h
  | cons a rest =>
    cases rest with
    | nil =>
      unfold optSeen
      by_cases hf : f = "-"
      · subst hf
        simp only [beq_self_eq_true, ite_true]
        cases a with
        | num _ => intro h; cases h
        | var _ | «at» _ _ => intro h; exact h
        | seen g args =>
          by_cases hg : g = "-"
          · subst hg
            cases args with
            | nil => intro h; exact h
            | cons x rest =>
              cases rest with
              | nil => intro h; simpa [Ex.reads, readss] using h
              | cons _ _ => intro h; exact h
          · intro h; simp [hg] at h; exact h
      · intro h; simp [hf] at h; exact h
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        simp only [optSeen]
        split <;> intro h <;> simp only [readss, List.append_nil] at h ⊢
        · simp [Ex.reads] at h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
        · simp [Ex.reads] at h
        · exact List.mem_append_left _ h
        · split at h
          · simp [Ex.reads] at h
          · simp only [Ex.reads, readss, List.append_nil] at h; exact h
        · simp [Ex.reads] at h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
        · simp [Ex.reads] at h
        · simp [Ex.reads] at h
        · split at h
          · simp [Ex.reads] at h
          · split at h
            · simp [Ex.reads] at h
            · split at h
              · simp [Ex.reads] at h
              · split at h
                · simp [Ex.reads] at h
                · simp only [Ex.reads, readss, List.append_nil] at h; exact h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
        · split at h
          · simp [Ex.reads] at h
          · simp only [Ex.reads, readss, List.append_nil] at h; exact h
        · split at h
          · simp [Ex.reads] at h
          · split at h
            · simp [Ex.reads] at h
            · split at h
              · simp [Ex.reads] at h
              · simp only [Ex.reads, readss, List.append_nil] at h; exact h
        · simp [Ex.reads] at h
        · simp [Ex.reads] at h
        · split at h
          · exact List.mem_append_left _ h
          · simp only [Ex.reads, readss, List.append_nil] at h; exact h
        · split at h
          · simp [Ex.reads] at h
          · split at h
            · simp [Ex.reads] at h
            · split at h
              · simp [Ex.reads] at h
              · split at h
                · simp [Ex.reads] at h
                · simp only [Ex.reads, readss, List.append_nil] at h; exact h
        · exact List.mem_append_left _ h
        · exact List.mem_append_right _ h
        · split at h
          · exact List.mem_append_left _ h
          · simp only [Ex.reads, readss, List.append_nil] at h; exact h
        · split at h
          · simp [Ex.reads] at h
          · split at h
            · simp [Ex.reads] at h
            · simp only [Ex.reads, readss, List.append_nil] at h; exact h
        · exact List.mem_append_left _ h
        · split at h
          · simp [Ex.reads] at h
          · split at h
            · simp [Ex.reads] at h
            · simp only [Ex.reads, readss, List.append_nil] at h; exact h
        · exact List.mem_append_left _ h
        · simp [Ex.reads] at h
        · simp [Ex.reads] at h
        · simp [Ex.reads] at h
        · simp [Ex.reads] at h
        · simp [Ex.reads] at h
        · simp [Ex.reads] at h
        · simp only [Ex.reads, readss, List.append_nil] at h; exact h
      | cons c rest3 =>
        cases rest3 with
        | nil =>
          unfold optSeen
          by_cases hf : f = "?"
          · subst hf
            simp only [beq_self_eq_true, ite_true]
            cases a with
            | num k =>
              dsimp only
              intro h
              simp only [readss, Ex.reads, List.nil_append, List.append_nil]
              by_cases hk : (k != 0) = true
              · simp [hk] at h
                exact List.mem_append_left _ h
              · simp [hk] at h
                exact List.mem_append_right _ h
            | var _ | «at» _ _ | seen _ _ =>
              dsimp only
              intro h
              by_cases heq : b.eqSyn c = true
              · simp [heq] at h
                simp only [readss, List.append_nil]
                exact List.mem_append_right _ (List.mem_append_left _ h)
              · simp [heq, Ex.reads, readss] at h ⊢
                exact h
          · intro h; simp [hf, Ex.reads] at h; exact h
        | cons _ _ => intro h; exact h

mutual
theorem opt_reads : (e : Ex) → ∀ x ∈ e.opt.reads, x ∈ e.reads
  | .num _, _, h => h
  | .var _, _, h => h
  | .at a i, x, h => by
      simp only [Ex.opt, Ex.reads, List.mem_cons] at h ⊢
      exact h.elim Or.inl (fun m => Or.inr (opts_reads i x m))
  | .seen f i, x, h => by
      simp only [Ex.opt, Ex.reads] at h ⊢
      exact opts_reads i x (optSeen_reads f (opts i) x h)
theorem opts_reads : (l : List Ex) → ∀ x ∈ readss (opts l), x ∈ readss l
  | [], _, h => h
  | e :: l, x, h => by
      simp only [opts, readss, List.mem_append] at h ⊢
      exact h.elim (fun m => Or.inl (opt_reads e x m)) (fun m => Or.inr (opts_reads l x m))
end

/-! ### wave o1: groupoid cancellation (`St.cancel`) -/

/-- stack-based linear-time groupoid cancellation: pushes `x` onto reversed prefix `acc`,
    canceling `y; y.back` (including nested palindromes `a; b; b.back; a.back`). -/
def cancelPush (x : St) : List St → List St
  | y :: ys => if x.eqSyn y.back then ys else x :: y :: ys
  | [] => [x]

def cancelAcc (acc : List St) : List St → List St
  | [] => acc.reverse
  | x :: xs => cancelAcc (cancelPush x acc) xs

def cancelList (l : List St) : List St := cancelAcc [] l

theorem cancelPush_sub (x : St) (acc : List St) :
    ∀ z ∈ cancelPush x acc, z = x ∨ z ∈ acc := by
  cases acc with
  | nil => intro z h; simp [cancelPush] at h; exact Or.inl h
  | cons y ys =>
    intro z h; simp only [cancelPush] at h
    split at h
    · exact Or.inr (List.mem_cons_of_mem y h)
    · rcases List.mem_cons.mp h with rfl | hrest
      · exact Or.inl rfl
      · exact Or.inr hrest

theorem cancelAcc_sub (acc l : List St) :
    ∀ z ∈ cancelAcc acc l, z ∈ acc ∨ z ∈ l := by
  induction l generalizing acc with
  | nil => intro z h; simp only [cancelAcc, List.mem_reverse] at h; exact Or.inl h
  | cons x xs ih =>
    intro z h
    have hm := ih (cancelPush x acc) z h
    rcases hm with hm | hm
    · rcases cancelPush_sub x acc z hm with rfl | hacc
      · exact Or.inr List.mem_cons_self
      · exact Or.inl hacc
    · exact Or.inr (List.mem_cons_of_mem x hm)

theorem cancelList_sub (l : List St) : ∀ x ∈ cancelList l, x ∈ l := by
  intro x h
  rcases cancelAcc_sub [] l x h with hnil | hl
  · cases hnil
  · exact hl

theorem cancelAcc_equiv (D : Decl) (L : Looks) (r : Names) (t : Tables) :
    ∀ (l acc : List St) (w : World),
      (∀ s ∈ acc, s.ok D = true) →
      (∀ s ∈ l, s.ok D = true) →
      D.fits w →
      sounds D L r t (acc.reverse ++ l) w →
      runs D L r t (cancelAcc acc l) w = runs D L r t (acc.reverse ++ l) w
  | [], acc, w, _, _, _, _ => by simp [cancelAcc]
  | x :: xs, acc, w, hokA, hokL, hfits, hsnd => by
      simp only [cancelAcc]
      cases acc with
      | nil =>
        have hok1 : ∀ s ∈ [x], s.ok D = true := by
          intro s hs; simp at hs; subst hs; exact hokL s List.mem_cons_self
        have hok2 : ∀ s ∈ xs, s.ok D = true := fun s hs => hokL s (List.mem_cons_of_mem x hs)
        have hstep := cancelAcc_equiv D L r t xs [x] w hok1 hok2 hfits (by simpa using hsnd)
        simpa [cancelPush] using hstep
      | cons y ys =>
        simp only [cancelPush]
        split
        · rename_i heq
          have hx : x = y.back := eqSyn_eq x y.back heq
          subst hx
          have hokY : y.ok D = true := hokA y List.mem_cons_self
          have hokYs : ∀ s ∈ ys, s.ok D = true := fun s hs => hokA s (List.mem_cons_of_mem y hs)
          have hokXs : ∀ s ∈ xs, s.ok D = true := fun s hs => hokL s (List.mem_cons_of_mem y.back hs)
          have hrew : (y :: ys).reverse ++ (y.back :: xs) = ys.reverse ++ (y :: y.back :: xs) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [hrew] at hsnd ⊢
          rw [sounds_append] at hsnd
          rcases hsnd with ⟨hsYs, hsY, _, hsXs⟩
          have hfitYs : D.fits (runs D L r t ys.reverse w) := by
            have := run_fits D L (St.all ys.reverse)
              (ok_all D ys.reverse (fun s hs => hokYs s (List.mem_reverse.mp hs)))
              r t w hfits (sound_all D L r t ys.reverse w hsYs)
            rwa [run_all] at this
          have hret : y.back.run D L r t (y.run D L r t (runs D L r t ys.reverse w)) =
              runs D L r t ys.reverse w := returns D L y hokY r t _ hfitYs hsY
          have hsRest : sounds D L r t (ys.reverse ++ xs) w := by
            rw [sounds_append]
            refine ⟨hsYs, ?_⟩
            simpa [runs, hret] using hsXs
          rw [cancelAcc_equiv D L r t xs ys w hokYs hokXs hfits hsRest]
          simp only [runs_append, runs, hret]
        · have hok1 : ∀ s ∈ x :: y :: ys, s.ok D = true := by
            intro s hs
            rcases List.mem_cons.mp hs with rfl | htail
            · exact hokL s List.mem_cons_self
            · exact hokA s htail
          have hok2 : ∀ s ∈ xs, s.ok D = true := fun s hs => hokL s (List.mem_cons_of_mem x hs)
          have hrew : (x :: y :: ys).reverse ++ xs = (y :: ys).reverse ++ (x :: xs) := by
            simp [List.reverse_cons, List.append_assoc]
          rw [cancelAcc_equiv D L r t xs (x :: y :: ys) w hok1 hok2 hfits (by rwa [hrew]), hrew]

theorem cancelList_equiv (D : Decl) (L : Looks) (r : Names) (t : Tables) (l : List St) (w : World)
    (hok : ∀ s ∈ l, s.ok D = true) (hfits : D.fits w) (hsnd : sounds D L r t l w) :
    runs D L r t (cancelList l) w = runs D L r t l w :=
  cancelAcc_equiv D L r t l [] w (fun _ h => nomatch h) hok hfits hsnd

/-- build a clean sequence from a list without trailing `.skip` on singletons. -/
def stOfList : List St → St
  | [] => .skip
  | [s] => s
  | s :: l => .seq s (stOfList l)

/-- groupoid cancellation pass over `St`: removes `skip`, dead `when 0` / live `when k (k != 0)` / `each 0`,
    and adjacent `s; s.back` pairs. -/
def St.cancel : St → St
  | .skip => .skip
  | .act o a i e => .act o a i e
  | .swap a i b j => .swap a i b j
  | .trade a i m b j n => .trade a i m b j n
  | .seq s t =>
      let l := cancelList (s.cancel.flat ++ t.cancel.flat)
      stOfList l
  | .when (.num k) s => if k == 0 then .skip else s.cancel
  | .when c s =>
      match s.cancel with
      | .skip => .skip
      | s' => .when c s'
  | .let x e s =>
      match s.cancel with
      | .skip => .skip
      | s' => .let x e s'
  | .each _ _ (.num 0) _ => .skip
  | .each u x n s =>
      match s.cancel with
      | .skip => .skip
      | s' => .each u x n s'
  | .once o a i c s => .once o a i c s.cancel
  | .given f l R ts s => .given f l R ts s.cancel
  | .lend a n s =>
      match s.cancel with
      | .skip => .skip
      | s' => .lend a n s'

theorem when_const_cancel_run (D : Decl) (L : Looks) (r : Names) (t : Tables) (k : Int) (s : St) (w : World) :
    (St.when (.num k) s).run D L r t w = if k == 0 then w else s.run D L r t w := by
  simp only [St.run, Ex.val]
  by_cases hk : k = 0
  · subst hk; simp
  · have hbe : (k == 0) = false := by simp [hk]
    simp [hk, hbe]

/-! ### 3-adic ultrametric loop fusion (`St.fuseLoops`) -/

/-- decide whether two adjacent `each` loops over the same bound & variable satisfy 3-adic lane confinement
    together (`(.seq b1 b2).indep D x`), guaranteeing zero cross-lane interference. -/
def canFuseLoops (D : Decl) (u1 u2 : Bool) (x1 x2 : String) (n1 n2 : Ex) (b1 b2 : St) : Bool :=
  u1 == u2 && x1 == x2 && n1.eqSyn n2 && b1.indep D x1 && b2.indep D x1 && (St.seq b1 b2).indep D x1

/-- fuse adjacent lane-confined `each` loops in a flat sequence. -/
def fuseLoopList (D : Decl) : List St → List St
  | [] => []
  | .each u1 x1 n1 b1 :: .each u2 x2 n2 b2 :: rest =>
      if canFuseLoops D u1 u2 x1 x2 n1 n2 b1 b2 then
        fuseLoopList D (.each u1 x1 n1 (.seq b1 b2) :: rest)
      else
        .each u1 x1 n1 b1 :: fuseLoopList D (.each u2 x2 n2 b2 :: rest)
  | s :: rest => s :: fuseLoopList D rest
termination_by l => l.length

/-- recursive 3-adic loop fusion over `St`. -/
def St.fuseLoops (D : Decl) : St → St
  | .seq s t => St.all (fuseLoopList D ((s.fuseLoops D).flat ++ (t.fuseLoops D).flat))
  | .when c s => .when c (s.fuseLoops D)
  | .let x e s => .let x e (s.fuseLoops D)
  | .each u x n s => .each u x n (s.fuseLoops D)
  | .once o a i c s => .once o a i c (s.fuseLoops D)
  | .given f l R ts s => .given f l R ts (s.fuseLoops D)
  | .lend a n s => .lend a n (s.fuseLoops D)
  | s => s

/-- abstract fusion theorem for any pair of round step functions `f, g` where every iteration `j != k`
    of `f` commutes with iteration `k` of `g`: running all `n` rounds of `f` then all `n` rounds of `g`
    is bit-for-bit identical to running `n` fused rounds of `g ∘ f`. -/
theorem rounds_fuse_shift (f g : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → g k (f j w) = f j (g k w)) :
    ∀ n : Nat, ∀ m : Int, ∀ w : World,
      (∀ i : Nat, i < n → (i : Int) ≠ m) →
      rounds g true n (f m w) = f m (rounds g true n w) := by
  intro n
  induction n with
  | zero => intro m w _; rfl
  | succ n ih =>
    intro m w hne
    simp only [rounds]
    rw [ih m w (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
    exact hcomm m n _ (Ne.symm (hne n (Nat.lt_succ_self n)))

theorem rounds_fuse_up (f g : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → g k (f j w) = f j (g k w)) (n : Nat) (w : World) :
    rounds g true n (rounds f true n w) = rounds (fun k v => g k (f k v)) true n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [rounds]
    rw [rounds_fuse_shift f g hcomm n n (rounds f true n w) (fun i hi => by omega)]
    rw [ih w]

theorem rounds_fuse_down (f g : Int → World → World)
    (hcomm : ∀ j k w, j ≠ k → g k (f j w) = f j (g k w)) (n : Nat) (w : World) :
    rounds g false n (rounds f false n w) = rounds (fun k v => g k (f k v)) false n w := by
  induction n generalizing w with
  | zero => rfl
  | succ n ih =>
    simp only [rounds]
    have hshift : ∀ m : Nat, ∀ k : Int, ∀ v : World,
        (∀ i : Nat, i < m → (i : Int) ≠ k) →
        g k (rounds f false m v) = rounds f false m (g k v) := by
      intro m
      induction m with
      | zero => intro k v _; rfl
      | succ m ihm =>
        intro k v hne
        simp only [rounds]
        rw [ihm k (f m v) (fun i hi => hne i (Nat.lt_succ_of_lt hi))]
        rw [hcomm m k v (hne m (Nat.lt_succ_self m))]
    rw [hshift n n (f n w) (fun i hi => by omega)]
    exact ih (g n (f n w))

/-- mandatory negative control: `St.fuseLoops` strictly refuses to fuse `wave.lean`'s stencil loops
    because loop 1 reads `height[i]` and `height[i+2]` while loop 2 writes `height[i+1]`. -/
theorem fuse_refuses_wave_stencil :
    let D : Decl := [
      ⟨"height", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->height[$i]"⟩,
      ⟨"pace",   ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->pace[$i]"⟩
    ]
    let b1 : St := .act .add "pace" [.seen "+" [.var "i", .num 1]]
      (.seen ">>" [.seen "+" [.seen "-" [.at "height" [.var "i"], .seen "*" [.num 2, .at "height" [.seen "+" [.var "i", .num 1]]]], .at "height" [.seen "+" [.var "i", .num 2]]], .num 2])
    let b2 : St := .act .add "height" [.seen "+" [.var "i", .num 1]] (.at "pace" [.seen "+" [.var "i", .num 1]])
    canFuseLoops D true true "i" "i" (.num 62) (.num 62) b1 b2 = false := by
  decide

/-- positive control: `St.fuseLoops` certifies fusing `lives.lean`'s two inner loops into one single-pass loop
    keeping `v[i]` register-resident across `trade` and `x[i] += v[i]`. -/
theorem fuse_certifies_lives :
    let D : Decl := [
      ⟨"far",  ⟨-2^63, 2^64⟩, ["i"], none, "int64_t", "w->far[$i]"⟩,
      ⟨"heat", ⟨-2^63, 2^64⟩, ["i"], none, "int64_t", "w->heat[$i]"⟩,
      ⟨"x",    ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->x[$i]"⟩,
      ⟨"v",    ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->v[$i]"⟩
    ]
    let b1 : St := .seq (.act .add "v" [.var "i"] (.seen "gust" [.var "i", .var "n", .var "t"]))
                        (.trade "v" [.var "i"] (.num 16) "heat" [.var "i"] (.num 15))
    let b2 : St := .act .add "x" [.var "i"] (.at "v" [.var "i"])
    canFuseLoops D true true "i" "i" (.num 64) (.num 64) b1 b2 = true := by
  decide

/-! ### wave o1: consecutive borrow merging (`St.fuseBorrows`) & rotor lifting (`St.liftRotor`) -/

def fuseBorrowList : List St → List St
  | [] => []
  | .lend a n1 s1 :: .lend b n2 s2 :: rest =>
      if a == b then
        fuseBorrowList (.lend a (max n1 n2) (.seq s1 s2) :: rest)
      else
        .lend a n1 s1 :: fuseBorrowList (.lend b n2 s2 :: rest)
  | s :: rest => s :: fuseBorrowList rest
termination_by l => l.length

def St.fuseBorrows : St → St
  | .seq s t => St.all (fuseBorrowList (s.fuseBorrows.flat ++ t.fuseBorrows.flat))
  | .when c s => .when c s.fuseBorrows
  | .let x e s => .let x e s.fuseBorrows
  | .each u x n s => .each u x n s.fuseBorrows
  | .once o a i c s => .once o a i c s.fuseBorrows
  | .given f l R ts s => .given f l R ts s.fuseBorrows
  | .lend a n s => .lend a n s.fuseBorrows
  | s => s

/-- lift time-invariant pure additive loops (`each t < N { a[i] += e }`) and O(1) XOR loops
    (`each t < N { a[i] ^= e }`) for both literal and symbolic `N`. -/
def St.liftRotor (D : Decl) : St → St
  | .each u x n s =>
      match s.flat with
      | [.act o a i e] =>
          let invOk := !(namess i ++ e.names).contains x &&
                       !(readss i ++ e.reads).contains a &&
                       !n.reads.contains a &&
                       (D.reg a).ring.m == (2 ^ (D.reg a).ring.m.toNat.log2 : Nat)
          if !invOk then .each u x n (s.liftRotor D)
          else match n, o with
          | .num k, .add | .num k, .sub =>
              if k ≤ 0 then .skip
              else .act o a i (.seen "*" [e, .num k])
          | .num k, .flip =>
              if k ≤ 0 || k % 2 == 0 then .skip
              else .act .flip a i e
          | _, .add | _, .sub =>
              .when (.seen ">" [n, .num 0]) (.act o a i (.seen "*" [e, n]))
          | _, .flip =>
              .when (.seen "&&" [.seen ">" [n, .num 0], .seen "&" [n, .num 1]]) (.act .flip a i e)
          | _, _ => .each u x n (s.liftRotor D)
      | _ => .each u x n (s.liftRotor D)
  | .seq s t => .seq (s.liftRotor D) (t.liftRotor D)
  | .when c s => .when c (s.liftRotor D)
  | .let x e s => .let x e (s.liftRotor D)
  | .once o a i c s => .once o a i c (s.liftRotor D)
  | .given f l R ts s => .given f l R ts (s.liftRotor D)
  | .lend a n s => .lend a n (s.liftRotor D)
  | s => s

theorem add_rounds_mul (t : Ring) (v e : Int) (hv : t.fit v = v) :
    ∀ n : Nat, rounds (fun _ w => w.put "a" [] (t.fit (w "a" [] + e))) true n (fun _ _ => v) "a" [] = t.fit (v + e * n) := by
  intro n
  induction n with
  | zero => simp [rounds, hv]
  | succ n ih =>
    simp only [rounds, put_same]
    rw [ih]
    unfold Ring.fit
    have hq : t.lo + (v + e * n - t.lo) % t.m + e - t.lo = (v + e * n - t.lo) % t.m + e := by omega
    rw [hq, Int.emod_add_emod]
    congr 2
    have hmul : e * ((n + 1 : Nat) : Int) = e * n + e := by
      have hcast : ((n + 1 : Nat) : Int) = (n : Int) + 1 := by omega
      rw [hcast, Int.mul_add, Int.mul_one]
    omega

/-- O(1) XOR-loop collapse theorem: `n` repeated XOR steps `a ^= e` equal a single XOR iff `n` is odd. -/
theorem xor_rounds_parity (t : Ring) (v e : Int) (hm : Act.flip.may t = true) (hv : t.fit v = v) :
    ∀ n : Nat,
      rounds (fun _ w => w.put "a" [] (Act.flip.on t (w "a" []) e)) true n (fun _ _ => v) "a" [] =
        if n % 2 = 1 then Act.flip.on t v e else v := by
  intro n
  induction n with
  | zero => simp [rounds]
  | succ n ih =>
    simp only [rounds, put_same]
    rw [ih]
    by_cases hp : n % 2 = 1
    · have hp' : (n + 1) % 2 ≠ 1 := by omega
      simp only [hp, ite_true, hp', ite_false]
      have hret := act_returns t .flip v e hm hv
      simpa [Act.back] using hret
    · have hp' : (n + 1) % 2 = 1 := by omega
      simp only [hp, ite_false, hp', ite_true]

/-! ### wave o2: n3a known-bits & outward-safe interval analysis (`AbsVal`) -/

/-- outward-safe integer interval paired with n3a known-bits masks (`kZero`, `kOne`). -/
structure AbsVal where
  lo : Int
  hi : Int
  bounded : Bool := true
  kZero : UInt64 := 0
  kOne : UInt64 := 0
deriving Repr, Inhabited, BEq

def AbsVal.top : AbsVal := ⟨0, 0, false, 0, 0⟩

def AbsVal.const (k : Int) : AbsVal :=
  if 0 ≤ k && k < 2 ^ 64 then
    let u := k.toNat.toUInt64
    ⟨k, k, true, ~~~u, u⟩
  else ⟨k, k, true, 0, 0⟩

def AbsVal.ofRing (r : Ring) : AbsVal :=
  if 0 < r.m then
    if 0 ≤ r.lo && r.lo + r.m ≤ 2 ^ 64 then
      let hiU := (r.lo + r.m - 1).toNat
      let mask : UInt64 :=
        if hiU == 0 then 0 else ((1 <<< (hiU.log2 + 1)) - 1).toUInt64
      ⟨r.lo, r.lo + r.m - 1, true, ~~~mask, 0⟩
    else ⟨r.lo, r.lo + r.m - 1, true, 0, 0⟩
  else AbsVal.top

def AbsVal.holds (a : AbsVal) (v : Int) : Prop :=
  a.bounded = true → a.lo ≤ v ∧ v ≤ a.hi

def AbsVal.add (a b : AbsVal) : AbsVal :=
  if a.bounded && b.bounded then ⟨a.lo + b.lo, a.hi + b.hi, true, 0, 0⟩ else AbsVal.top

def AbsVal.sub (a b : AbsVal) : AbsVal :=
  if a.bounded && b.bounded then ⟨a.lo - b.hi, a.hi - b.lo, true, 0, 0⟩ else AbsVal.top

def AbsVal.neg (a : AbsVal) : AbsVal :=
  if a.bounded then ⟨-a.hi, -a.lo, true, 0, 0⟩ else AbsVal.top

/-- outward-safe range for a loop counter `0 ≤ x < bound` (`int32_t`). -/
def AbsVal.loopIdx (boundVal : AbsVal) : AbsVal :=
  if boundVal.bounded && 0 < boundVal.hi then ⟨0, boundVal.hi - 1, true, 0, 0⟩
  else ⟨0, 2 ^ 31 - 1, true, 0, 0⟩

def AbsVal.mul (a b : AbsVal) : AbsVal :=
  if a.bounded && b.bounded then
    let p1 := a.lo * b.lo
    let p2 := a.lo * b.hi
    let p3 := a.hi * b.lo
    let p4 := a.hi * b.hi
    ⟨min (min p1 p2) (min p3 p4), max (max p1 p2) (max p3 p4), true, 0, 0⟩
  else AbsVal.top

abbrev AbsEnv := List (String × AbsVal)

def AbsEnv.get (env : AbsEnv) (x : String) : AbsVal :=
  (env.lookup x).getD AbsVal.top

def AbsEnv.holds (env : AbsEnv) (r : Names) : Prop :=
  ∀ x, (env.get x).holds (r x)

def absSeen (f : String) : List AbsVal → AbsVal
  | [a] => if f == "-" then a.neg else AbsVal.top
  | [a, b] =>
      if f == "+" then a.add b
      else if f == "-" then a.sub b
      else if f == "*" then a.mul b
      else AbsVal.top
  | _ => AbsVal.top

mutual
def Ex.absVal (D : Decl) (env : AbsEnv) : Ex → AbsVal
  | .num k => AbsVal.const k
  | .var x => env.get x
  | .at a _ => AbsVal.ofRing (D.reg a).ring
  | .seen f args => absSeen f (absVals D env args)
def absVals (D : Decl) (env : AbsEnv) : List Ex → List AbsVal
  | [] => []
  | e :: l => e.absVal D env :: absVals D env l
end

theorem ring_fits_bounds (r : Ring) (v : Int) (hm : 0 < r.m) (hf : r.fit v = v) :
    r.lo ≤ v ∧ v ≤ r.lo + r.m - 1 := by
  unfold Ring.fit at hf
  have h1 := Int.emod_nonneg (v - r.lo) (by omega : r.m ≠ 0)
  have h2 := Int.emod_lt_of_pos (v - r.lo) hm
  omega

theorem abs_mul_bounds {a loA hiA b loB hiB : Int}
    (ha1 : loA ≤ a) (ha2 : a ≤ hiA) (hb1 : loB ≤ b) (hb2 : b ≤ hiB) :
    min (min (loA * loB) (loA * hiB)) (min (hiA * loB) (hiA * hiB)) ≤ a * b ∧
    a * b ≤ max (max (loA * loB) (loA * hiB)) (max (hiA * loB) (hiA * hiB)) := by
  have hrow : ∀ x : Int, loB ≤ b → b ≤ hiB →
      min (x * loB) (x * hiB) ≤ x * b ∧ x * b ≤ max (x * loB) (x * hiB) := by
    intro x h1 h2
    by_cases hx : 0 ≤ x
    · have l1 : x * loB ≤ x * b := Int.mul_le_mul_of_nonneg_left h1 hx
      have l2 : x * b ≤ x * hiB := Int.mul_le_mul_of_nonneg_left h2 hx
      exact ⟨Int.le_trans (Int.min_le_left _ _) l1, Int.le_trans l2 (Int.le_max_right _ _)⟩
    · have hx' : x ≤ 0 := by omega
      have l1 : x * hiB ≤ x * b := Int.mul_le_mul_of_nonpos_left hx' h2
      have l2 : x * b ≤ x * loB := Int.mul_le_mul_of_nonpos_left hx' h1
      exact ⟨Int.le_trans (Int.min_le_right _ _) l1, Int.le_trans l2 (Int.le_max_left _ _)⟩
  have hcol : ∀ y : Int, loA ≤ a → a ≤ hiA →
      min (loA * y) (hiA * y) ≤ a * y ∧ a * y ≤ max (loA * y) (hiA * y) := by
    intro y h1 h2
    by_cases hy : 0 ≤ y
    · have l1 : loA * y ≤ a * y := Int.mul_le_mul_of_nonneg_right h1 hy
      have l2 : a * y ≤ hiA * y := Int.mul_le_mul_of_nonneg_right h2 hy
      exact ⟨Int.le_trans (Int.min_le_left _ _) l1, Int.le_trans l2 (Int.le_max_right _ _)⟩
    · have hy' : y ≤ 0 := by omega
      have l1 : hiA * y ≤ a * y := Int.mul_le_mul_of_nonpos_right h2 hy'
      have l2 : a * y ≤ loA * y := Int.mul_le_mul_of_nonpos_right h1 hy'
      exact ⟨Int.le_trans (Int.min_le_right _ _) l1, Int.le_trans l2 (Int.le_max_left _ _)⟩
  have hc := hcol b ha1 ha2
  have hr1 := hrow loA hb1 hb2
  have hr2 := hrow hiA hb1 hb2
  omega

/-- soundness theorem for the wave o2 outward-safe interval / n3a abstract domain. -/
theorem abs_sound (D : Decl) (env : AbsEnv) (r : Names) (t : Tables) (w : World)
    (ht : StdTables t) (hf : D.fits w) (he : env.holds r) :
    ∀ e : Ex, (e.absVal D env).holds (e.val r t w)
  | .num k => by
      intro _
      unfold Ex.absVal AbsVal.const
      split <;> simp [Ex.val]
  | .var x => he x
  | .at a i => by
      intro hb
      unfold Ex.absVal AbsVal.ofRing at hb ⊢
      split at hb
      · rename_i hm
        have hring := ring_fits_bounds (D.reg a).ring (w a (vals r t w i)) hm (hf a _)
        simp only [hm, ite_true]
        split <;> exact hring
      · simp [AbsVal.top] at hb
  | .seen f args => by
      cases args with
      | nil => intro hb; simp [Ex.absVal, absVals, absSeen, AbsVal.top] at hb
      | cons a rest =>
        cases rest with
        | nil =>
          intro hb
          have ha := abs_sound D env r t w ht hf he a
          simp only [Ex.absVal, absVals, absSeen] at hb ⊢
          by_cases hneg : f = "-"
          · subst hneg
            simp only [beq_self_eq_true, ite_true] at hb ⊢
            unfold AbsVal.neg at hb ⊢
            cases hba : (a.absVal D env).bounded with
            | false => simp [hba, AbsVal.top] at hb
            | true =>
              have h1 := ha hba
              simp only [ite_true, Ex.val, vals, ht.2.2.2]
              omega
          · simp [hneg, AbsVal.top] at hb
        | cons b rest2 =>
          cases rest2 with
          | nil =>
            intro hb
            have ha := abs_sound D env r t w ht hf he a
            have hb' := abs_sound D env r t w ht hf he b
            simp only [Ex.absVal, absVals, absSeen] at hb ⊢
            by_cases hadd : f = "+"
            · subst hadd
              simp only [beq_self_eq_true, ite_true] at hb ⊢
              unfold AbsVal.add at hb ⊢
              cases hba : (a.absVal D env).bounded with
              | false => simp [hba, AbsVal.top] at hb
              | true =>
                cases hbb : (b.absVal D env).bounded with
                | false => simp [hba, hbb, AbsVal.top] at hb
                | true =>
                  have h1 := ha hba; have h2 := hb' hbb
                  simp only [Bool.and_self, ite_true, Ex.val, vals, ht.1]
                  omega
            · by_cases hsub : f = "-"
              · subst hsub
                simp only [hadd, beq_iff_eq, ite_false, beq_self_eq_true, ite_true] at hb ⊢
                unfold AbsVal.sub at hb ⊢
                cases hba : (a.absVal D env).bounded with
                | false => simp [hba, AbsVal.top] at hb
                | true =>
                  cases hbb : (b.absVal D env).bounded with
                  | false => simp [hba, hbb, AbsVal.top] at hb
                  | true =>
                    have h1 := ha hba; have h2 := hb' hbb
                    simp only [Bool.and_self, ite_true, Ex.val, vals, ht.2.1]
                    omega
              · by_cases hmul : f = "*"
                · subst hmul
                  simp only [hadd, hsub, beq_iff_eq, ite_false, beq_self_eq_true, ite_true] at hb ⊢
                  unfold AbsVal.mul at hb ⊢
                  cases hba : (a.absVal D env).bounded with
                  | false => simp [hba, AbsVal.top] at hb
                  | true =>
                    cases hbb : (b.absVal D env).bounded with
                    | false => simp [hba, hbb, AbsVal.top] at hb
                    | true =>
                      have h1 := ha hba; have h2 := hb' hbb
                      simp only [Bool.and_self, ite_true, Ex.val, vals, ht.2.2.1]
                      exact abs_mul_bounds h1.1 h1.2 h2.1 h2.2
                · simp [hadd, hsub, hmul, AbsVal.top] at hb
          | cons _ _ => intro hb; simp [Ex.absVal, absVals, absSeen, AbsVal.top] at hb

/-- static `GLEAN_TRADE` fit check: decides whether the `a`-side result `(a / m) * n + (b % n)`
    is guaranteed to stay inside `(D.reg a).ring` without overflow for every valid register value! -/
def tradeSideFits (r : Ring) (m n : Int) : Bool :=
  0 < m && 0 < n && 0 < r.m &&
    let loQ := r.lo / m
    let hiQ := (r.lo + r.m - 1) / m
    let loP := loQ * n
    let hiP := hiQ * n + (n - 1)
    decide (r.lo ≤ loP ∧ hiP < r.lo + r.m)

/-- proof that when `tradeSideFits r m n = true`, the traded value `x / m * n + y % n` is strictly
    confined to ring `r` for EVERY `x ∈ r` and EVERY `y : Int` (discharging the runtime overflow check!). -/
theorem trade_fit_static (r : Ring) (x y m n : Int)
    (hf : r.fit x = x) (hs : tradeSideFits r m n = true) :
    r.fit (x / m * n + y % n) = x / m * n + y % n := by
  simp only [tradeSideFits, Bool.and_eq_true, decide_eq_true_eq] at hs
  rcases hs with ⟨⟨⟨hm, hn⟩, hrm⟩, hlo, hhi⟩
  have hx := ring_fits_bounds r x hrm hf
  have hdiv1 : r.lo / m ≤ x / m := Int.ediv_le_ediv hm hx.1
  have hdiv2 : x / m ≤ (r.lo + r.m - 1) / m := Int.ediv_le_ediv hm hx.2
  have hmul1 : (r.lo / m) * n ≤ (x / m) * n := Int.mul_le_mul_of_nonneg_right hdiv1 (by omega)
  have hmul2 : (x / m) * n ≤ ((r.lo + r.m - 1) / m) * n := Int.mul_le_mul_of_nonneg_right hdiv2 (by omega)
  have hrem1 : 0 ≤ y % n := Int.emod_nonneg y (by omega)
  have hrem2 : y % n < n := Int.emod_lt_of_pos y hn
  exact fit_in r _ (by omega) (by omega)

/-- positive control: `fall` (`trade v by 8, heat by 7`) and `lives` (`trade v by 16, heat by 15`)
    statically discharge the `i32` `v`-side overflow check! -/
theorem trade_fit_fall_and_lives :
    let i32Ring : Ring := ⟨-2^31, 2^32⟩
    tradeSideFits i32Ring 8 7 = true ∧
    tradeSideFits i32Ring 5 1 = true ∧
    tradeSideFits i32Ring 16 15 = true := by
  decide

/-! ### roofline-only analytical classifier & top-level `St.optimize` -/

mutual
def Ex.aluCount : Ex → Nat
  | .num _ | .var _ => 0
  | .at _ i => aluCounts i
  | .seen _ i => 1 + aluCounts i
def aluCounts : List Ex → Nat
  | [] => 0
  | e :: l => e.aluCount + aluCounts l
end

mutual
def Ex.memCount : Ex → Nat
  | .num _ | .var _ => 0
  | .at _ i => 1 + memCounts i
  | .seen _ i => memCounts i
def memCounts : List Ex → Nat
  | [] => 0
  | e :: l => e.memCount + memCounts l
end

def St.aluCount : St → Nat
  | .skip => 0
  | .act _ _ i e => 1 + aluCounts i + e.aluCount
  | .swap _ i _ j => aluCounts i + aluCounts j
  | .trade _ i m _ j n => 6 + aluCounts i + aluCounts j + m.aluCount + n.aluCount
  | .seq s t => s.aluCount + t.aluCount
  | .when c s => 1 + c.aluCount + s.aluCount
  | .let _ e s => e.aluCount + s.aluCount
  | .each _ _ n s => 1 + n.aluCount + s.aluCount
  | .once _ _ i c s => 2 + aluCounts i + c.aluCount + s.aluCount
  | .given _ l _ _ s => aluCounts l + s.aluCount
  | .lend _ _ s => s.aluCount

def St.memCount : St → Nat
  | .skip => 0
  | .act _ _ i e => 2 + memCounts i + e.memCount
  | .swap _ i _ j => 4 + memCounts i + memCounts j
  | .trade _ i m _ j n => 4 + memCounts i + memCounts j + m.memCount + n.memCount
  | .seq s t => s.memCount + t.memCount
  | .when c s => c.memCount + s.memCount
  | .let _ e s => e.memCount + s.memCount
  | .each _ _ n s => n.memCount + s.memCount
  | .once _ _ i c s => 2 + memCounts i + c.memCount + s.memCount
  | .given _ l _ _ s => memCounts l + s.memCount
  | .lend _ _ s => s.memCount

/-- roofline regime tag: `memory-bound` when `alu / (mem * 4) < 4` (i.e. `alu < 16 * mem`),
    else `compute-bound`. -/
def St.rooflineRegime (s : St) : String :=
  if s.aluCount < 16 * max 1 s.memCount then "memory-bound" else "compute-bound"

/-- apply `Ex.opt` recursively to expressions inside `St` where safe (keeping index/trade expressions valid). -/
def St.optEx : St → St
  | .skip => .skip
  | .act o a i e => .act o a (opts i) e.opt
  | .swap a i b j => .swap a (opts i) b (opts j)
  | .trade a i m b j n => .trade a (opts i) m.opt b (opts j) n.opt
  | .seq s t => .seq s.optEx t.optEx
  | .when c s => .when c.opt s.optEx
  | .let x e s => .let x e.opt s.optEx
  | .each u x n s => .each u x n.opt s.optEx
  | .once o a i c s => .once o a (opts i) c.opt s.optEx
  | .given f l R ts s => .given f (opts l) R ts s.optEx
  | .lend a n s => .lend a n s.optEx

/-! ### wave g02: safe non-negative strength reduction (`x * 2^k → x << k`), statement-body `St.licm`, and `SL(2, Z)` -/

/-- exact power-of-two shift exponent `k ∈ [1, 30]` for safe non-negative strength reduction. -/
def pow2Shift30 : Ex → Option Nat
  | .num k =>
      if k > 1 && k ≤ 2 ^ 30 then
        let n := k.toNat
        let s := n.log2
        if s ≥ 1 && s ≤ 30 && (2 ^ s : Nat) == n then some s else none
      else none
  | _ => none

private theorem pow2Shift30_eq (e : Ex) (k : Nat) (h : pow2Shift30 e = some k) :
    e = .num (2 ^ k : Int) ∧ 1 ≤ k ∧ k ≤ 30 := by
  unfold pow2Shift30 at h
  cases e with
  | num v =>
    simp only at h
    split at h
    · rename_i hrange
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hrange
      split at h
      · rename_i hok
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hok
        cases h
        refine ⟨?_, hok.1.1, hok.1.2⟩
        congr 1
        have hvn : (v.toNat : Int) = v := by omega
        have hpow : ((2 ^ v.toNat.log2 : Nat) : Int) = (v.toNat : Int) := by exact_mod_cast hok.2
        have hcast : ((2 ^ v.toNat.log2 : Nat) : Int) = (2 ^ v.toNat.log2 : Int) := by norm_cast
        omega
      · cases h
    · cases h
  | _ => cases h

/-- `AbsVal`-guarded non-negative multiply-by-power-of-two strength reduction:
    only rewrites `x * 2^k` (or `2^k * x`) to `x << k` when `k ∈ [1..30]`, `0 ≤ x`, and `x * 2^k < 2^31`,
    guaranteeing zero negative left-shift or signed overflow UB in C11. -/
def optAbsMul (D : Decl) (env : AbsEnv) (a b : Ex) : Ex :=
  match pow2Shift30 b with
  | some k =>
      let av := a.absVal D env
      if av.bounded && decide (0 ≤ av.lo ∧ av.hi * (2 ^ k : Int) < 2 ^ 31) then
        .seen "<<" [a, .num (k : Int)]
      else .seen "*" [a, b]
  | none =>
      match pow2Shift30 a with
      | some k =>
          let bv := b.absVal D env
          if bv.bounded && decide (0 ≤ bv.lo ∧ bv.hi * (2 ^ k : Int) < 2 ^ 31) then
            .seen "<<" [b, .num (k : Int)]
          else .seen "*" [a, b]
      | none => .seen "*" [a, b]

def optAbsSeen (D : Decl) (env : AbsEnv) (f : String) : List Ex → Ex
  | [a, b] => if f == "*" then optAbsMul D env a b else .seen f [a, b]
  | l => .seen f l

mutual
def Ex.optAbs (D : Decl) (env : AbsEnv) : Ex → Ex
  | .num n => .num n
  | .var x => .var x
  | .at a i => .at a (optAbss D env i)
  | .seen f i => optAbsSeen D env f (optAbss D env i)
def optAbss (D : Decl) (env : AbsEnv) : List Ex → List Ex
  | [] => []
  | e :: l => e.optAbs D env :: optAbss D env l
end

theorem optAbsMul_val (D : Decl) (env : AbsEnv) (r : Names) (t : Tables) (w : World)
    (ht : BitTables t) (hf : D.fits w) (he : env.holds r) (a b : Ex) :
    (optAbsMul D env a b).val r t w = t "*" [a.val r t w, b.val r t w] := by
  unfold optAbsMul
  cases hpb : pow2Shift30 b with
  | some k =>
    rcases pow2Shift30_eq b k hpb with ⟨rfl, hk1, hk30⟩
    simp only
    split
    · next hcond =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
      have hav := abs_sound D env r t w ht.std hf he a hcond.1
      have hmul_lt : a.val r t w * (2 ^ k : Int) < 2 ^ 63 := by
        have hpos : (0 : Int) ≤ (2 ^ k : Int) := by
          have : (0 : Nat) ≤ 2 ^ k := Nat.zero_le _; exact_mod_cast this
        have hle := Int.mul_le_mul_of_nonneg_right hav.2 hpos
        omega
      simp only [Ex.val, vals]
      rw [ht.shlFold (a.val r t w) (k : Int) (by omega) (by omega) (by omega) (by simpa using hmul_lt),
          ht.std.2.2.1]
      simp
    · rfl
  | none =>
    simp only
    cases hpa : pow2Shift30 a with
    | some k =>
      rcases pow2Shift30_eq a k hpa with ⟨rfl, hk1, hk30⟩
      simp only
      split
      · next hcond =>
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
        have hbv := abs_sound D env r t w ht.std hf he b hcond.1
        have hmul_lt : b.val r t w * (2 ^ k : Int) < 2 ^ 63 := by
          have hpos : (0 : Int) ≤ (2 ^ k : Int) := by
            have : (0 : Nat) ≤ 2 ^ k := Nat.zero_le _; exact_mod_cast this
          have hle := Int.mul_le_mul_of_nonneg_right hbv.2 hpos
          omega
        simp only [Ex.val, vals]
        rw [ht.shlFold (b.val r t w) (k : Int) (by omega) (by omega) (by omega) (by simpa using hmul_lt),
            ht.std.2.2.1, Int.mul_comm]
        simp
      · rfl
    | none => rfl

theorem optAbsSeen_val (D : Decl) (env : AbsEnv) (r : Names) (t : Tables) (w : World)
    (ht : BitTables t) (hf : D.fits w) (he : env.holds r) (f : String) (l : List Ex) :
    (optAbsSeen D env f l).val r t w = t f (vals r t w l) := by
  cases l with
  | nil => rfl
  | cons a rest =>
    cases rest with
    | nil => rfl
    | cons b rest2 =>
      cases rest2 with
      | nil =>
        unfold optAbsSeen
        by_cases hm : f = "*"
        · subst hm; simp only [beq_self_eq_true, ite_true]
          exact optAbsMul_val D env r t w ht hf he a b
        · simp [hm, Ex.val, vals]
      | cons _ _ => rfl

mutual
theorem optAbs_val (D : Decl) (env : AbsEnv) (r : Names) (t : Tables) (w : World)
    (ht : BitTables t) (hf : D.fits w) (he : env.holds r) : (e : Ex) →
    (e.optAbs D env).val r t w = e.val r t w
  | .num _ => rfl
  | .var _ => rfl
  | .at a i => by simp only [Ex.optAbs, Ex.val, optAbss_val D env r t w ht hf he i]
  | .seen f i => by
      simp only [Ex.optAbs, Ex.val, optAbsSeen_val D env r t w ht hf he f (optAbss D env i),
                 optAbss_val D env r t w ht hf he i]
theorem optAbss_val (D : Decl) (env : AbsEnv) (r : Names) (t : Tables) (w : World)
    (ht : BitTables t) (hf : D.fits w) (he : env.holds r) : (l : List Ex) →
    vals r t w (optAbss D env l) = vals r t w l
  | [] => rfl
  | e :: l => by simp only [optAbss, vals, optAbs_val D env r t w ht hf he e, optAbss_val D env r t w ht hf he l]
end

/-- positive control: non-negative index `i * 4` (`0 ≤ i < 1024`) strength-reduces to `i << 2`. -/
theorem optAbs_rewrites_nonneg_mul_pow2 :
    let env : AbsEnv := [("i", ⟨0, 1023, true, 0, 0⟩)]
    (Ex.seen "*" [.var "i", .num 4]).optAbs [] env = Ex.seen "<<" [.var "i", .num 2] := by
  rfl

/-- negative control: signed `i32` register `height[i] * 2` MUST NOT rewrite to `height[i] << 1` (prevents C11 UB). -/
theorem optAbs_refuses_neg_shift :
    let D : Decl := [⟨"height", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->height[$i]"⟩]
    (Ex.seen "*" [.num 2, .at "height" [.var "i"]]).optAbs D [] = Ex.seen "*" [.num 2, .at "height" [.var "i"]] := by
  rfl

/-- apply `Ex.optAbs` recursively over `St`, tracking `AbsEnv` across `St.let` and `St.each`. -/
def St.optExAbs (D : Decl) (env : AbsEnv) : St → St
  | .skip => .skip
  | .act o a i e => .act o a (optAbss D env i) (e.optAbs D env)
  | .swap a i b j => .swap a (optAbss D env i) b (optAbss D env j)
  | .trade a i m b j n => .trade a (optAbss D env i) (m.optAbs D env) b (optAbss D env j) (n.optAbs D env)
  | .seq s t => .seq (s.optExAbs D env) (t.optExAbs D env)
  | .when c s => .when (c.optAbs D env) (s.optExAbs D env)
  | .let x e s =>
      let e' := e.optAbs D env
      .let x e' (s.optExAbs D ((x, e'.absVal D env) :: env))
  | .each u x n s =>
      let n' := n.optAbs D env
      let xv := AbsVal.loopIdx (n'.absVal D env)
      .each u x n' (s.optExAbs D ((x, xv) :: env))
  | .once o a i c s => .once o a (optAbss D env i) (c.optAbs D env) (s.optExAbs D env)
  | .given f l R ts s => .given f (optAbss D env l) R ts (s.optExAbs D env)
  | .lend a n s => .lend a n (s.optExAbs D env)

/-! ### pure expression CSE & kernel-proved statement-body LICM (`St.licm`) -/

/-- whether an expression operator is safe to hoist unconditionally (no short-circuiting or division trap). -/
def cseSafeOp (f : String) : Bool :=
  !["?", "&&", "||", "/", "%"].contains f

mutual
/-- whether an expression and all its subexpressions use only trap-free pure operators. -/
def Ex.isPureSafe : Ex → Bool
  | .num _ | .var _ => true
  | .at _ i => isPureSafes i
  | .seen f i => cseSafeOp f && isPureSafes i
def isPureSafes : List Ex → Bool
  | [] => true
  | e :: l => e.isPureSafe && isPureSafes l
end

mutual
def cseSize : Ex → Nat
  | .num _ | .var _ => 1
  | .at _ i | .seen _ i => 1 + cseSizes i
def cseSizes : List Ex → Nat
  | [] => 0
  | e :: l => cseSize e + cseSizes l
end

mutual
/-- pure expression variable-presence check for DAG CSE hoisting (`Fn.c`) and `St.licm`. -/
def Ex.hasVar (x : String) : Ex → Bool
  | .num _ => false
  | .var y => x == y
  | .at _ i | .seen _ i => hasVars x i
def hasVars (x : String) : List Ex → Bool
  | [] => false
  | e :: l => e.hasVar x || hasVars x l
end

mutual
/-- pure subexpression substitution for DAG CSE hoisting (`Fn.c`) and `St.licm`. -/
def Ex.substEx (e target : Ex) (x : String) : Ex :=
  if e.eqSyn target then .var x
  else match e with
  | .num k => .num k
  | .var y => .var y
  | .at a i => .at a (substExs i target x)
  | .seen f i => .seen f (substExs i target x)
def substExs (l : List Ex) (target : Ex) (x : String) : List Ex :=
  match l with
  | [] => []
  | e :: rest => e.substEx target x :: substExs rest target x
end

mutual
/-- kernel proof that hoisting any pure subexpression `target` into a fresh `const int64_t x = target`
    preserves `Ex.val` identically for every environment `r`, tables `t`, and world `w`. -/
theorem cse_subst_val (target : Ex) (x : String) (r : Names) (t : Tables) (w : World) :
    (e : Ex) → e.hasVar x = false →
    (e.substEx target x).val (r.put x (target.val r t w)) t w = e.val r t w
  | .num k, _ => by
      unfold Ex.substEx
      split
      · next h =>
        rw [← exEqSyn_eq (Ex.num k) target h]
        simp [Ex.val, Names.put]
      · rfl
  | .var y, hy => by
      unfold Ex.substEx
      split
      · next h =>
        rw [← exEqSyn_eq (Ex.var y) target h]
        simp [Ex.val, Names.put]
      · have hne : y ≠ x := by
          intro hxy; subst hxy; simp [Ex.hasVar] at hy
        simp [Ex.val, Names.put, hne]
  | .at a i, hfree => by
      unfold Ex.substEx
      split
      · next h =>
        rw [← exEqSyn_eq (Ex.at a i) target h]
        simp [Ex.val, Names.put]
      · simp only [Ex.val]
        simp only [Ex.hasVar] at hfree
        rw [cse_substs_val target x r t w i hfree]
  | .seen f i, hfree => by
      unfold Ex.substEx
      split
      · next h =>
        rw [← exEqSyn_eq (Ex.seen f i) target h]
        simp [Ex.val, Names.put]
      · simp only [Ex.val]
        simp only [Ex.hasVar] at hfree
        rw [cse_substs_val target x r t w i hfree]
theorem cse_substs_val (target : Ex) (x : String) (r : Names) (t : Tables) (w : World) :
    (l : List Ex) → hasVars x l = false →
    vals (r.put x (target.val r t w)) t w (substExs l target x) = vals r t w l
  | [], _ => rfl
  | e :: rest, hfree => by
      simp only [hasVars, Bool.or_eq_false_iff] at hfree
      simp only [substExs, vals, cse_subst_val target x r t w e hfree.1,
                 cse_substs_val target x r t w rest hfree.2]
end

mutual
private theorem not_mem_names_of_hasVar_false (x : String) : (e : Ex) → e.hasVar x = false → x ∉ e.names
  | .num _, _, h => nomatch h
  | .var y, hy, h => by
      simp only [Ex.names, List.mem_singleton] at h
      subst h; simp [Ex.hasVar] at hy
  | .at _ i, h, m | .seen _ i, h, m => not_mem_namess_of_hasVars_false x i h m
private theorem not_mem_namess_of_hasVars_false (x : String) : (l : List Ex) → hasVars x l = false → x ∉ namess l
  | [], _, h => nomatch h
  | e :: rest, h, m => by
      simp only [hasVars, Bool.or_eq_false_iff] at h
      simp only [namess, List.mem_append] at m
      exact m.elim (not_mem_names_of_hasVar_false x e h.1) (not_mem_namess_of_hasVars_false x rest h.2)
end

/-- whether variable name `x` appears anywhere (free or bound) in statement `s`. -/
def St.hasVar (x : String) : St → Bool
  | .skip => false
  | .act _ _ i e => hasVars x i || e.hasVar x
  | .swap _ i _ j => hasVars x i || hasVars x j
  | .trade _ i m _ j n => hasVars x i || m.hasVar x || hasVars x j || n.hasVar x
  | .seq s t => s.hasVar x || t.hasVar x
  | .when c s => c.hasVar x || s.hasVar x
  | .let y e s => (x == y) || e.hasVar x || s.hasVar x
  | .each _ y n s => (x == y) || n.hasVar x || s.hasVar x
  | .once _ _ i c s => hasVars x i || c.hasVar x || s.hasVar x
  | .given _ l _ _ s => hasVars x l || s.hasVar x
  | .lend _ _ s => s.hasVar x

/-- collect all variable names appearing anywhere in statement `s`. -/
def St.allNames : St → List String
  | .skip => []
  | .act _ _ i e => namess i ++ e.names
  | .swap _ i _ j => namess i ++ namess j
  | .trade _ i m _ j n => namess i ++ m.names ++ namess j ++ n.names
  | .seq s t => s.allNames ++ t.allNames
  | .when c s => c.names ++ s.allNames
  | .let y e s => y :: e.names ++ s.allNames
  | .each _ y n s => y :: n.names ++ s.allNames
  | .once _ _ i c s => namess i ++ c.names ++ s.allNames
  | .given _ l _ _ s => namess l ++ s.allNames
  | .lend _ _ s => s.allNames

/-- all non-index variable names referenced by any register clock in `D`. -/
def Decl.allClockNames (D : Decl) : List String :=
  (D.map fun r => D.names r.name).flatten

/-- whether statement `s` contains no `.given` look and no `.once` clock referencing `nm`. -/
def St.licmSafe (D : Decl) (nm : String) : St → Bool
  | .skip | .act .. | .swap .. | .trade .. => true
  | .seq s t => s.licmSafe D nm && t.licmSafe D nm
  | .when _ s | .let _ _ s | .each _ _ _ s | .lend _ _ s => s.licmSafe D nm
  | .once _ a _ _ s => !(D.names a).contains nm && s.licmSafe D nm
  | .given .. => false

/-- substitute pure loop-invariant expression `target` with hoisted variable `nm` inside `s`,
    respecting inner variable binders (`let` / `each`) and skipping `.given` blocks. -/
def St.substEx (target : Ex) (nm : String) : St → St
  | .skip => .skip
  | .act o a i e => .act o a (substExs i target nm) (e.substEx target nm)
  | .swap a i b j => .swap a (substExs i target nm) b (substExs j target nm)
  | .trade a i m b j n => .trade a (substExs i target nm) (m.substEx target nm) b (substExs j target nm) (n.substEx target nm)
  | .seq s t => .seq (s.substEx target nm) (t.substEx target nm)
  | .when c s => .when (c.substEx target nm) (s.substEx target nm)
  | .let y e s =>
      let e' := e.substEx target nm
      if y == nm || target.names.contains y then .let y e' s
      else .let y e' (s.substEx target nm)
  | .each u y n s =>
      let n' := n.substEx target nm
      if y == nm || target.names.contains y then .each u y n' s
      else .each u y n' (s.substEx target nm)
  | .once o a i c s => .once o a (substExs i target nm) (c.substEx target nm) (s.substEx target nm)
  | .given f l R ts s => .given f l R ts s
  | .lend a n s => .lend a n (s.substEx target nm)

private theorem names_put_comm (r : Names) (x y : String) (u v : Int) (hne : x ≠ y) :
    (r.put x u).put y v = (r.put y v).put x u := by
  funext z
  simp only [Names.put]
  by_cases h1 : z = y
  · subst h1; simp [hne.symm]
  · simp [h1]

private theorem names_put_same (r : Names) (x : String) (u v : Int) :
    (r.put x u).put x v = r.put x v := by
  funext z
  simp only [Names.put]
  by_cases h1 : z = x <;> simp [h1]

private theorem names_puts_comm (r : Names) (nm : String) (v : Int) :
    ∀ (xs : List String) (is : List Int), nm ∉ xs →
      (r.put nm v).puts xs is = (r.puts xs is).put nm v
  | [], _, _ => rfl
  | y :: xs, [], h => by
      simp only [List.mem_cons, not_or] at h
      simp only [Names.puts]
      rw [names_put_comm r nm y v 0 h.1, names_puts_comm (r.put y 0) nm v xs [] h.2]
  | y :: xs, u :: is, h => by
      simp only [List.mem_cons, not_or] at h
      simp only [Names.puts]
      rw [names_put_comm r nm y v u h.1, names_puts_comm (r.put y u) nm v xs is h.2]

private theorem names_puts_eq_at (xs : List String) (is : List Int) (r1 r2 : Names) (y : String)
    (h : y ∈ xs ∨ r1 y = r2 y) : r1.puts xs is y = r2.puts xs is y := by
  induction xs generalizing is r1 r2 with
  | nil =>
    rcases h with hmem | heq
    · cases hmem
    · exact heq
  | cons x xs ih =>
    cases is with
    | nil =>
      simp only [Names.puts]
      by_cases hyx : y = x
      · subst hyx
        exact ih [] (r1.put y 0) (r2.put y 0) (Or.inr (by simp [Names.put]))
      · have h' : y ∈ xs ∨ (r1.put x 0) y = (r2.put x 0) y := by
          rcases h with hmem | heq
          · rcases List.mem_cons.mp hmem with rfl | htail
            · exact absurd rfl hyx
            · exact Or.inl htail
          · exact Or.inr (by simp [Names.put, hyx, heq])
        exact ih [] (r1.put x 0) (r2.put x 0) h'
    | cons u us =>
      simp only [Names.puts]
      by_cases hyx : y = x
      · subst hyx
        exact ih us (r1.put y u) (r2.put y u) (Or.inr (by simp [Names.put]))
      · have h' : y ∈ xs ∨ (r1.put x u) y = (r2.put x u) y := by
          rcases h with hmem | heq
          · rcases List.mem_cons.mp hmem with rfl | htail
            · exact absurd rfl hyx
            · exact Or.inl htail
          · exact Or.inr (by simp [Names.put, hyx, heq])
        exact ih us (r1.put x u) (r2.put x u) h'

private theorem decl_now_put_fresh (D : Decl) (r : Names) (t : Tables) (w : World) (a nm : String)
    (v : Int) (p : List Int) (hfresh : (D.names a).contains nm = false) :
    D.now (r.put nm v) t w a p = D.now r t w a p := by
  unfold Decl.now
  cases hclk : (D.reg a).clock with
  | none => rfl
  | some pair =>
    rcases pair with ⟨z, ce⟩
    dsimp only
    apply val_same _ _ _ _ _ _ ce (fun _ _ => rfl) _ (fun _ _ => rfl)
    intro y hy
    apply names_puts_eq_at
    by_cases hmem : y ∈ (D.reg a).index
    · exact Or.inl hmem
    · right
      have hy_ne_nm : y ≠ nm := by
        intro heq; subst heq
        unfold Decl.names at hfresh
        rw [hclk] at hfresh
        have hnotc : (D.reg a).index.contains y = false := by
          cases hc : (D.reg a).index.contains y
          · rfl
          · exact absurd (List.contains_iff_mem.mp hc) hmem
        have hfilt : y ∈ ce.names.filter (fun z => !(D.reg a).index.contains z) := by
          simp only [List.mem_filter, Bool.not_eq_true']
          exact ⟨hy, hnotc⟩
        have hc := List.contains_iff_mem.mpr hfilt
        rw [hc] at hfresh
        cases hfresh
      simp [Names.put, hy_ne_nm]

private theorem run_put_fresh_names (D : Decl) (L : Looks) (t : Tables) (nm : String) (v : Int) :
    (s : St) → ∀ (r : Names) (w : World),
      s.hasVar nm = false → s.licmSafe D nm = true →
      s.run D L (r.put nm v) t w = s.run D L r t w
  | .skip, _, _, _, _ => rfl
  | .act o a i e, r, w, hv, _ => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.run]
      have hi : vals (r.put nm v) t w i = vals r t w i :=
        vals_same r (r.put nm v) t t w w i (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_namess_of_hasVars_false nm i hv.1 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      have he : e.val (r.put nm v) t w = e.val r t w :=
        val_same r (r.put nm v) t t w w e (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_names_of_hasVar_false nm e hv.2 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      rw [hi, he]
  | .swap a i b j, r, w, hv, _ => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.run]
      have hi : vals (r.put nm v) t w i = vals r t w i :=
        vals_same r (r.put nm v) t t w w i (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_namess_of_hasVars_false nm i hv.1 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      have hj : vals (r.put nm v) t w j = vals r t w j :=
        vals_same r (r.put nm v) t t w w j (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_namess_of_hasVars_false nm j hv.2 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      rw [hi, hj]
  | .trade a i m b j n, r, w, hv, _ => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.run]
      have hi : vals (r.put nm v) t w i = vals r t w i :=
        vals_same r (r.put nm v) t t w w i (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_namess_of_hasVars_false nm i hv.1.1.1 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      have hm : m.val (r.put nm v) t w = m.val r t w :=
        val_same r (r.put nm v) t t w w m (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_names_of_hasVar_false nm m hv.1.1.2 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      have hj : vals (r.put nm v) t w j = vals r t w j :=
        vals_same r (r.put nm v) t t w w j (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_namess_of_hasVars_false nm j hv.1.2 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      have hn : n.val (r.put nm v) t w = n.val r t w :=
        val_same r (r.put nm v) t t w w n (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_names_of_hasVar_false nm n hv.2 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      rw [hi, hm, hj, hn]
  | .seq s u, r, w, hv, hs => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe, Bool.and_eq_true] at hs
      simp only [St.run]
      rw [run_put_fresh_names D L t nm v s r w hv.1 hs.1,
          run_put_fresh_names D L t nm v u r _ hv.2 hs.2]
  | .when c s, r, w, hv, hs => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe] at hs
      simp only [St.run]
      have hc : c.val (r.put nm v) t w = c.val r t w :=
        val_same r (r.put nm v) t t w w c (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_names_of_hasVar_false nm c hv.1 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      rw [hc]
      split
      · exact run_put_fresh_names D L t nm v s r w hv.2 hs
      · rfl
  | .let y e s, r, w, hv, hs => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe] at hs
      simp only [St.run]
      have hne : nm ≠ y := by intro heq; subst heq; simp at hv
      have he : e.val (r.put nm v) t w = e.val r t w :=
        val_same r (r.put nm v) t t w w e (fun _ _ => rfl)
          (fun z hz => by
            have hzn : z ≠ nm := fun h => not_mem_names_of_hasVar_false nm e hv.1.2 (h ▸ hz)
            simp [Names.put, hzn]) (fun _ _ => rfl)
      rw [he, names_put_comm r nm y v _ hne]
      exact run_put_fresh_names D L t nm v s (r.put y _) w hv.2 hs
  | .each u y n s, r, w, hv, hs => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe] at hs
      simp only [St.run]
      have hne : nm ≠ y := by intro heq; subst heq; simp at hv
      have hn : n.val (r.put nm v) t w = n.val r t w :=
        val_same r (r.put nm v) t t w w n (fun _ _ => rfl)
          (fun z hz => by
            have hzn : z ≠ nm := fun h => not_mem_names_of_hasVar_false nm n hv.1.2 (h ▸ hz)
            simp [Names.put, hzn]) (fun _ _ => rfl)
      rw [hn]
      have hstep : ∀ k w', s.run D L ((r.put nm v).put y k) t w' = s.run D L (r.put y k) t w' := by
        intro k w'
        rw [names_put_comm r nm y v k hne]
        exact run_put_fresh_names D L t nm v s (r.put y k) w' hv.2 hs
      have hfun : (fun k w' => s.run D L ((r.put nm v).put y k) t w') = (fun k w' => s.run D L (r.put y k) t w') := by
        funext k w'; exact hstep k w'
      rw [hfun]
  | .once out a i c s, r, w, hv, hs => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe, Bool.and_eq_true, Bool.not_eq_true'] at hs
      have hi : vals (r.put nm v) t w i = vals r t w i :=
        vals_same r (r.put nm v) t t w w i (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_namess_of_hasVars_false nm i hv.1.1 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      have hc : c.val (r.put nm v) t w = c.val r t w :=
        val_same r (r.put nm v) t t w w c (fun _ _ => rfl)
          (fun y hy => by
            have hne : y ≠ nm := fun h => not_mem_names_of_hasVar_false nm c hv.1.2 (h ▸ hy)
            simp [Names.put, hne]) (fun _ _ => rfl)
      cases out with
      | true =>
        simp only [St.run, hi, hc, decl_now_put_fresh D r t w a nm v _ hs.1]
        split
        · exact run_put_fresh_names D L t nm v s r _ hv.2 hs.2
        · rfl
      | false =>
        simp only [St.run, hi, decl_now_put_fresh D r t w a nm v _ hs.1]
        split
        · rw [run_put_fresh_names D L t nm v s r w hv.2 hs.2]
        · rfl
  | .given .., _, _, _, hs => by simp [St.licmSafe] at hs
  | .lend _ _ s, r, w, hv, hs =>
      run_put_fresh_names D L t nm v s r w hv hs

/-- statement substitution soundness: if `target` is read-disjoint from `s.writes` and `nm` is fresh,
    running `s.substEx target nm` under `r.put nm (target.val r t w)` produces the exact same world as `s.run`. -/
theorem substSt_run (D : Decl) (L : Looks) (t : Tables) (target : Ex) (nm : String) :
    (s : St) → ∀ (r : Names) (w : World),
      s.hasVar nm = false →
      s.licmSafe D nm = true →
      apart s.writes target.reads = true →
      (s.substEx target nm).run D L (r.put nm (target.val r t w)) t w = s.run D L r t w
  | .skip, _, _, _, _, _ => rfl
  | .act o a i e, r, w, hv, _, _ => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.substEx, St.run]
      rw [cse_substs_val target nm r t w i hv.1, cse_subst_val target nm r t w e hv.2]
  | .swap a i b j, r, w, hv, _, _ => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.substEx, St.run]
      rw [cse_substs_val target nm r t w i hv.1, cse_substs_val target nm r t w j hv.2]
  | .trade a i m b j n, r, w, hv, _, _ => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.substEx, St.run]
      rw [cse_substs_val target nm r t w i hv.1.1.1, cse_subst_val target nm r t w m hv.1.1.2,
          cse_substs_val target nm r t w j hv.1.2, cse_subst_val target nm r t w n hv.2]
  | .seq s u, r, w, hv, hs, hap => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe, Bool.and_eq_true] at hs
      simp only [St.writes, apart, List.all_append, Bool.and_eq_true] at hap
      simp only [St.substEx, St.run]
      have h1 := substSt_run D L t target nm s r w hv.1 hs.1 hap.1
      rw [h1]
      have hval : target.val r t (s.run D L r t w) = target.val r t w :=
        val_same r r t t w (s.run D L r t w) target
          (fun a ha => run_keeps D L a s (apart_not hap.1 ha) r t w)
          (fun _ _ => rfl) (fun _ _ => rfl)
      rw [← hval]
      exact substSt_run D L t target nm u r (s.run D L r t w) hv.2 hs.2 hap.2
  | .when c s, r, w, hv, hs, hap => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe] at hs
      simp only [St.writes] at hap
      simp only [St.substEx, St.run]
      rw [cse_subst_val target nm r t w c hv.1]
      split
      · exact substSt_run D L t target nm s r w hv.2 hs hap
      · rfl
  | .let y e s, r, w, hv, hs, hap => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe] at hs
      simp only [St.writes] at hap
      simp only [St.substEx]
      have hne : nm ≠ y := by intro heq; subst heq; simp at hv
      split
      · next hsh =>
        simp only [St.run]
        rw [cse_subst_val target nm r t w e hv.1.2, names_put_comm r nm y _ _ hne]
        exact run_put_fresh_names D L t nm _ s (r.put y _) w hv.2 hs
      · next hno =>
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hno
        simp only [St.run]
        rw [cse_subst_val target nm r t w e hv.1.2, names_put_comm r nm y _ _ hne]
        have hval : target.val (r.put y (e.val r t w)) t w = target.val r t w :=
          val_same r (r.put y _) t t w w target (fun _ _ => rfl)
            (fun z hz => by
              have hzy : z ≠ y := by
                intro heq; subst heq
                exact hno.2 (List.contains_iff_mem.mpr hz)
              simp [Names.put, hzy]) (fun _ _ => rfl)
        rw [← hval]
        exact substSt_run D L t target nm s (r.put y _) w hv.2 hs hap
  | .each u y n s, r, w, hv, hs, hap => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe] at hs
      simp only [St.writes] at hap
      simp only [St.substEx]
      have hne : nm ≠ y := by intro heq; subst heq; simp at hv
      split
      · next hsh =>
        simp only [St.run]
        rw [cse_subst_val target nm r t w n hv.1.2]
        have hstep : ∀ k w', s.run D L ((r.put nm (target.val r t w)).put y k) t w' = s.run D L (r.put y k) t w' := by
          intro k w'
          rw [names_put_comm r nm y _ k hne]
          exact run_put_fresh_names D L t nm _ s (r.put y k) w' hv.2 hs
        have hfun : (fun k w' => s.run D L ((r.put nm (target.val r t w)).put y k) t w') = (fun k w' => s.run D L (r.put y k) t w') := by
          funext k w'; exact hstep k w'
        rw [hfun]
      · next hno =>
        simp only [Bool.or_eq_true, beq_iff_eq, not_or] at hno
        simp only [St.run]
        rw [cse_subst_val target nm r t w n hv.1.2]
        have hinv : ∀ (m : Nat) (w0 : World),
            (∀ a ∈ target.reads, w0 a = w a) →
            rounds (fun k v => (s.substEx target nm).run D L ((r.put nm (target.val r t w)).put y k) t v) u m w0 =
            rounds (fun k v => s.run D L (r.put y k) t v) u m w0 := by
          intro m
          induction m with
          | zero => intro w0 _; cases u <;> rfl
          | succ m ihm =>
            intro w0 hw0
            have hstep1 : ∀ k v, (∀ a ∈ target.reads, v a = w a) →
                (s.substEx target nm).run D L ((r.put nm (target.val r t w)).put y k) t v =
                s.run D L (r.put y k) t v := by
              intro k v hv'
              rw [names_put_comm r nm y _ k hne]
              have hval : target.val (r.put y k) t v = target.val r t w :=
                val_same r (r.put y k) t t w v target hv'
                  (fun z hz => by
                    have hzy : z ≠ y := by
                      intro heq; subst heq
                      exact hno.2 (List.contains_iff_mem.mpr hz)
                    simp [Names.put, hzy]) (fun _ _ => rfl)
              rw [← hval]
              exact substSt_run D L t target nm s (r.put y k) v hv.2 hs hap
            have hkeep : ∀ k v, (∀ a ∈ target.reads, v a = w a) →
                ∀ a ∈ target.reads, s.run D L (r.put y k) t v a = w a := by
              intro k v hv' a ha
              rw [run_keeps D L a s (apart_not hap ha) (r.put y k) t v, hv' a ha]
            cases u with
            | true =>
              simp only [rounds]
              rw [ihm w0 hw0]
              have hkeepm : ∀ a ∈ target.reads, rounds (fun k v => s.run D L (r.put y k) t v) true m w0 a = w a :=
                rounds_keep (P := fun v => ∀ a ∈ target.reads, v a = w a) _ hkeep true m w0 hw0
              exact hstep1 m _ hkeepm
            | false =>
              simp only [rounds]
              rw [hstep1 m w0 hw0]
              exact ihm _ (hkeep m w0 hw0)
        exact hinv (n.val r t w).toNat w (fun _ _ => rfl)
  | .once out a i c s, r, w, hv, hs, hap => by
      simp only [St.hasVar, Bool.or_eq_false_iff] at hv
      simp only [St.licmSafe, Bool.and_eq_true, Bool.not_eq_true'] at hs
      simp only [St.writes, apart, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hap
      cases out with
      | true =>
        simp only [St.substEx, St.run]
        rw [cse_substs_val target nm r t w i hv.1.1, cse_subst_val target nm r t w c hv.1.2,
            decl_now_put_fresh D r t w a nm _ _ hs.1]
        split
        · have ha_notin : a ∉ target.reads := by
            intro hmem
            have hc := List.contains_iff_mem.mpr hmem
            rw [hc] at hap
            simp at hap
          have hval : target.val r t (w.put a (vals r t w i) (D.now r t w a (vals r t w i))) = target.val r t w :=
            val_same r r t t w _ target
              (fun b hb => put_other w a _ _ b (fun heq => ha_notin (heq ▸ hb)))
              (fun _ _ => rfl) (fun _ _ => rfl)
          rw [← hval]
          exact substSt_run D L t target nm s r _ hv.2 hs.2 hap.2
        · rfl
      | false =>
        simp only [St.substEx, St.run]
        rw [cse_substs_val target nm r t w i hv.1.1, decl_now_put_fresh D r t w a nm _ _ hs.1]
        split
        · rw [substSt_run D L t target nm s r w hv.2 hs.2 hap.2]
        · rfl
  | .given .., _, _, _, hs, _ => by simp [St.licmSafe] at hs
  | .lend _ _ s, r, w, hv, hs, hap =>
      substSt_run D L t target nm s r w hv hs hap

/-- kernel soundness theorem for statement-body LICM hoisting:
    hoisting a loop-invariant expression `target` outside `each u x n { s }` into `let nm = target; each u x n { s[target := nm] }`
    is bit-for-bit equivalent to `each u x n { s }` for EVERY world `w`, environment `r`, tables `t`, and looks `L`. -/
theorem licm_hoist_run (D : Decl) (L : Looks) (r : Names) (t : Tables) (w : World)
    (u : Bool) (x nm : String) (n target : Ex) (s : St)
    (hne : nm ≠ x) (hfreeN : n.hasVar nm = false) (hfreeS : s.hasVar nm = false)
    (hsafe : s.licmSafe D nm = true) (hinvX : target.names.contains x = false)
    (hap : apart s.writes target.reads = true) :
    (St.let nm target (.each u x n (s.substEx target nm))).run D L r t w =
    (St.each u x n s).run D L r t w := by
  simp only [St.run]
  have hn : n.val (r.put nm (target.val r t w)) t w = n.val r t w :=
    val_same r (r.put nm _) t t w w n (fun _ _ => rfl)
      (fun y hy => by
        have hyn : y ≠ nm := fun h => not_mem_names_of_hasVar_false nm n hfreeN (h ▸ hy)
        simp [Names.put, hyn]) (fun _ _ => rfl)
  rw [hn]
  have hinv : ∀ (m : Nat) (w0 : World),
      (∀ a ∈ target.reads, w0 a = w a) →
      rounds (fun k v => (s.substEx target nm).run D L ((r.put nm (target.val r t w)).put x k) t v) u m w0 =
      rounds (fun k v => s.run D L (r.put x k) t v) u m w0 := by
    intro m
    induction m with
    | zero => intro w0 _; cases u <;> rfl
    | succ m ihm =>
      intro w0 hw0
      have hstep : ∀ k v, (∀ a ∈ target.reads, v a = w a) →
          (s.substEx target nm).run D L ((r.put nm (target.val r t w)).put x k) t v =
          s.run D L (r.put x k) t v := by
        intro k v hv
        rw [names_put_comm r nm x _ k hne]
        have hval : target.val (r.put x k) t v = target.val r t w :=
          val_same r (r.put x k) t t w v target hv
            (fun z hz => by
              have hzx : z ≠ x := by
                intro heq; subst heq
                have hc := List.contains_iff_mem.mpr hz
                rw [hc] at hinvX
                cases hinvX
              simp [Names.put, hzx]) (fun _ _ => rfl)
        rw [← hval]
        exact substSt_run D L t target nm s (r.put x k) v hfreeS hsafe hap
      have hkeep : ∀ k v, (∀ a ∈ target.reads, v a = w a) →
          ∀ a ∈ target.reads, s.run D L (r.put x k) t v a = w a := by
        intro k v hv a ha
        rw [run_keeps D L a s (apart_not hap ha) (r.put x k) t v, hv a ha]
      cases u with
      | true =>
        simp only [rounds]
        rw [ihm w0 hw0]
        exact hstep m _ (rounds_keep (P := fun v => ∀ a ∈ target.reads, v a = w a) _ hkeep true m w0 hw0)
      | false =>
        simp only [rounds]
        rw [hstep m w0 hw0]
        exact ihm _ (hkeep m w0 hw0)
  exact hinv (n.val r t w).toNat w (fun _ _ => rfl)

mutual
private def licmCollectEx (boundVars : List String) (writes borrowed : List String) (allowMem : Bool) : Ex → List Ex
  | .seen f i =>
      let e := Ex.seen f i
      let self :=
        if e.isPureSafe && cseSize e ≥ 3 &&
           e.names.all (fun y => !boundVars.contains y) &&
           apart writes e.reads && apart borrowed e.reads &&
           (allowMem || e.reads.isEmpty) then [e]
        else []
      if cseSafeOp f then self ++ licmCollectExs boundVars writes borrowed allowMem i else []
  | .at _ i => licmCollectExs boundVars writes borrowed allowMem i
  | _ => []
private def licmCollectExs (boundVars : List String) (writes borrowed : List String) (allowMem : Bool) : List Ex → List Ex
  | [] => []
  | e :: l => licmCollectEx boundVars writes borrowed allowMem e ++ licmCollectExs boundVars writes borrowed allowMem l
end

private def licmCollectSt (boundVars writes borrowed : List String) (allowMem : Bool) : St → List Ex
  | .skip => []
  | .act _ _ i e => licmCollectExs boundVars writes borrowed allowMem i ++ licmCollectEx boundVars writes borrowed allowMem e
  | .swap _ i _ j => licmCollectExs boundVars writes borrowed allowMem i ++ licmCollectExs boundVars writes borrowed allowMem j
  | .trade _ i m _ j n =>
      licmCollectExs boundVars writes borrowed allowMem i ++ licmCollectEx boundVars writes borrowed allowMem m ++
      licmCollectExs boundVars writes borrowed allowMem j ++ licmCollectEx boundVars writes borrowed allowMem n
  | .seq s t => licmCollectSt boundVars writes borrowed allowMem s ++ licmCollectSt boundVars writes borrowed allowMem t
  | .let y e s =>
      licmCollectEx boundVars writes borrowed allowMem e ++
      licmCollectSt (y :: boundVars) writes borrowed allowMem s
  | .each _ y n s =>
      licmCollectEx boundVars writes borrowed allowMem n ++
      licmCollectSt (y :: boundVars) writes borrowed allowMem s
  | .lend a _ s => licmCollectSt boundVars writes (a :: borrowed) allowMem s
  | .when .. | .once .. | .given .. => []

private def licmFreshName (used : List String) (startIdx : Nat) : Option (String × Nat) :=
  let rec scan (tries idx : Nat) : Option (String × Nat) :=
    match tries with
    | 0 => none
    | t + 1 =>
        let nm := s!"_glean_licm{idx}"
        if used.contains nm then scan t (idx + 1) else some (nm, idx + 1)
  scan 64 startIdx

private def licmHoistLoopGo (D : Decl) (u : Bool) (x : String) (n : Ex) (allowMem : Bool) :
    Nat → Nat → St → List (String × Ex) → St
  | 0, _, cur, binds => binds.foldl (fun acc (nm, e) => .let nm e acc) (.each u x n cur)
  | fuel' + 1, idx, cur, binds =>
      let cands := licmCollectSt [x] cur.writes cur.borrowedNames allowMem cur
      let best := cands.foldl (fun acc e =>
        match acc with
        | none => some e
        | some b => if cseSize e > cseSize b then some e else some b) none
      match best with
      | none => binds.foldl (fun acc (nm, e) => .let nm e acc) (.each u x n cur)
      | some target =>
          let used := x :: n.names ++ cur.allNames ++ D.allClockNames ++ binds.map (·.1)
          match licmFreshName used idx with
          | none => binds.foldl (fun acc (nm, e) => .let nm e acc) (.each u x n cur)
          | some (nm, nextIdx) =>
              if cur.licmSafe D nm && !n.hasVar nm && !cur.hasVar nm then
                let cur' := cur.substEx target nm
                if cur'.ok D && apart cur'.writes target.reads then
                  licmHoistLoopGo D u x n allowMem fuel' nextIdx cur' ((nm, target) :: binds)
                else binds.foldl (fun acc (nm, e) => .let nm e acc) (.each u x n cur)
              else binds.foldl (fun acc (nm, e) => .let nm e acc) (.each u x n cur)

private def licmHoistLoopCap (D : Decl) (u : Bool) (x : String) (n : Ex) (cap : Nat) (s : St) : St :=
  let allowMem := match n with | .num k => decide (0 < k) | _ => false
  licmHoistLoopGo D u x n allowMem cap 0 s []

/-- register-pressure-aware statement-body LICM: tracks enclosing live `let`/`each` depth
    and caps total hoisted temporaries to `maxLive`, preventing spills under `--cuda-occ`. -/
def St.licmBudgetGo (D : Decl) (maxLive : Nat) (depth : Nat) : St → St
  | .each u x n s =>
      let s' := s.licmBudgetGo D maxLive (depth + 1)
      let rem := maxLive - depth
      if rem == 0 then .each u x n s'
      else
        let cand := licmHoistLoopCap D u x n rem s'
        if cand.ok D then cand else .each u x n s'
  | .seq s t => .seq (s.licmBudgetGo D maxLive depth) (t.licmBudgetGo D maxLive depth)
  | .when c s => .when c (s.licmBudgetGo D maxLive depth)
  | .let x e s => .let x e (s.licmBudgetGo D maxLive (depth + 1))
  | .once o a i c s => .once o a i c (s.licmBudgetGo D maxLive depth)
  | .given f l R ts s => .given f l R ts s
  | .lend a n s => .lend a n (s.licmBudgetGo D maxLive depth)
  | s => s

def St.licmBudget (D : Decl) (maxLive : Nat) (s : St) : St :=
  s.licmBudgetGo D maxLive 0

/-- statement-body loop-invariant code motion (`St.licm`): hoists pure, loop-invariant,
    unmutated subexpressions out of `each u x n { s }` into `let _glean_licm* = e; each ...`. -/
def St.licm (D : Decl) (s : St) : St :=
  s.licmBudget D 8

private theorem substEx_writes (target : Ex) (nm : String) : (u : St) → (u.substEx target nm).writes = u.writes
  | .skip | .act .. | .swap .. | .trade .. | .given .. => rfl
  | .seq a b => by simp [St.substEx, St.writes, substEx_writes target nm a, substEx_writes target nm b]
  | .when _ a => by simp [St.substEx, St.writes, substEx_writes target nm a]
  | .let _ _ a => by simp only [St.substEx]; split <;> simp [St.writes, substEx_writes target nm a]
  | .each _ _ _ a => by simp only [St.substEx]; split <;> simp [St.writes, substEx_writes target nm a]
  | .once _ _ _ _ a => by simp [St.substEx, St.writes, substEx_writes target nm a]
  | .lend _ _ a => by simp [St.substEx, St.writes, substEx_writes target nm a]

private theorem foldl_let_writes (bs : List (String × Ex)) (acc : St) :
    (bs.foldl (fun a (nm, e) => St.let nm e a) acc).writes = acc.writes := by
  induction bs generalizing acc with
  | nil => rfl
  | cons b bs ih => simp only [List.foldl, ih, St.writes]

private theorem licmHoistLoopGo_writes (D : Decl) (u : Bool) (x : String) (n : Ex) (allowMem : Bool) :
    ∀ (fuel idx : Nat) (cur : St) (bs : List (String × Ex)),
      (licmHoistLoopGo D u x n allowMem fuel idx cur bs).writes = cur.writes
  | 0, _, cur, bs => by simp [licmHoistLoopGo, foldl_let_writes, St.writes]
  | fuel + 1, idx, cur, bs => by
      unfold licmHoistLoopGo
      dsimp only
      split
      · simp [foldl_let_writes, St.writes]
      · split
        · simp [foldl_let_writes, St.writes]
        · split
          · split
            · rw [licmHoistLoopGo_writes D u x n allowMem fuel, substEx_writes]
            · simp [foldl_let_writes, St.writes]
          · simp [foldl_let_writes, St.writes]

private theorem licmBudgetGo_writes (D : Decl) (maxLive : Nat) : (depth : Nat) → (s : St) →
    (s.licmBudgetGo D maxLive depth).writes = s.writes
  | _, .skip | _, .act .. | _, .swap .. | _, .trade .. | _, .given .. => rfl
  | depth, .seq a b => by
      simp [St.licmBudgetGo, St.writes, licmBudgetGo_writes D maxLive depth a, licmBudgetGo_writes D maxLive depth b]
  | depth, .when _ a => by simp [St.licmBudgetGo, St.writes, licmBudgetGo_writes D maxLive depth a]
  | depth, .let _ _ a => by simp [St.licmBudgetGo, St.writes, licmBudgetGo_writes D maxLive (depth + 1) a]
  | depth, .once _ _ _ _ a => by simp [St.licmBudgetGo, St.writes, licmBudgetGo_writes D maxLive depth a]
  | depth, .lend _ _ a => by simp [St.licmBudgetGo, St.writes, licmBudgetGo_writes D maxLive depth a]
  | depth, .each u x n a => by
      simp only [St.licmBudgetGo]
      split
      · simp [St.writes, licmBudgetGo_writes D maxLive (depth + 1) a]
      · split
        · unfold licmHoistLoopCap; rw [licmHoistLoopGo_writes, licmBudgetGo_writes D maxLive (depth + 1) a]; rfl
        · simp [St.writes, licmBudgetGo_writes D maxLive (depth + 1) a]

theorem licmBudgetGo_ok (D : Decl) (maxLive : Nat) : (depth : Nat) → (s : St) → s.ok D = true →
    (s.licmBudgetGo D maxLive depth).ok D = true
  | _, .skip, h | _, .act .., h | _, .swap .., h | _, .trade .., h | _, .given .., h => h
  | depth, .seq s t, h => by
      simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.licmBudgetGo, St.ok, Bool.and_eq_true]
      exact ⟨licmBudgetGo_ok D maxLive depth s h.1, licmBudgetGo_ok D maxLive depth t h.2⟩
  | depth, .when c s, h => by
      simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.licmBudgetGo, St.ok, Bool.and_eq_true, licmBudgetGo_writes]
      exact ⟨licmBudgetGo_ok D maxLive depth s h.1, h.2⟩
  | depth, .let x e s, h => by
      simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.licmBudgetGo, St.ok, Bool.and_eq_true, licmBudgetGo_writes]
      exact ⟨licmBudgetGo_ok D maxLive (depth + 1) s h.1, h.2⟩
  | depth, .each u x n s, h => by
      simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.licmBudgetGo]
      split
      · simp only [St.ok, Bool.and_eq_true, licmBudgetGo_writes]
        exact ⟨licmBudgetGo_ok D maxLive (depth + 1) s h.1, h.2⟩
      · split
        · assumption
        · simp only [St.ok, Bool.and_eq_true, licmBudgetGo_writes]
          exact ⟨licmBudgetGo_ok D maxLive (depth + 1) s h.1, h.2⟩
  | depth, .once o a i c s, h => by
      simp only [St.ok, Bool.and_eq_true] at h
      simp only [St.licmBudgetGo, St.ok, Bool.and_eq_true, licmBudgetGo_writes]
      exact ⟨⟨⟨⟨licmBudgetGo_ok D maxLive depth s h.1.1.1.1, h.1.1.1.2⟩, h.1.1.2⟩, h.1.2⟩, h.2⟩
  | depth, .lend a n s, h => licmBudgetGo_ok D maxLive depth s h

theorem licmBudget_ok (D : Decl) (maxLive : Nat) (s : St) (h : s.ok D = true) :
    (s.licmBudget D maxLive).ok D = true :=
  licmBudgetGo_ok D maxLive 0 s h

theorem licm_ok (D : Decl) (s : St) (h : s.ok D = true) : (s.licm D).ok D = true :=
  licmBudget_ok D 8 s h

/-- count leading hoisted `let` bindings around a statement. -/
def St.leadingLets : St → Nat
  | .let _ _ s => 1 + s.leadingLets
  | _ => 0

private theorem foldl_let_leadingLets (bs : List (String × Ex)) (acc : St) :
    (bs.foldl (fun a (nm, e) => St.let nm e a) acc).leadingLets = bs.length + acc.leadingLets := by
  induction bs generalizing acc with
  | nil => simp [List.foldl]
  | cons b bs ih =>
      simp only [List.foldl, List.length_cons, ih, St.leadingLets]
      omega

private theorem licmHoistLoopGo_lets_le (D : Decl) (u : Bool) (x : String) (n : Ex) (allowMem : Bool) :
    ∀ (fuel idx : Nat) (cur : St) (bs : List (String × Ex)),
      (licmHoistLoopGo D u x n allowMem fuel idx cur bs).leadingLets ≤ bs.length + fuel
  | 0, _, cur, bs => by
      simp [licmHoistLoopGo, foldl_let_leadingLets, St.leadingLets]
  | fuel + 1, idx, cur, bs => by
      unfold licmHoistLoopGo
      dsimp only
      split
      · simp [foldl_let_leadingLets, St.leadingLets]
      · split
        · simp [foldl_let_leadingLets, St.leadingLets]
        · split
          · split
            · exact Nat.le_trans (licmHoistLoopGo_lets_le D u x n allowMem fuel _ _ _) (by simp; omega)
            · simp [foldl_let_leadingLets, St.leadingLets]
          · simp [foldl_let_leadingLets, St.leadingLets]

/-- register-pressure-aware LICM budget theorem: `licmBudget D cap` never hoists more than `cap`
    `let` bindings around a top-level `each` loop. -/
theorem licmBudget_loop_cap (D : Decl) (cap : Nat) (u : Bool) (x : String) (n : Ex) (s : St) :
    ((St.each u x n s).licmBudget D cap).leadingLets ≤ cap := by
  unfold St.licmBudget St.licmBudgetGo
  dsimp only
  split
  · simp [St.leadingLets]
  · split
    · unfold licmHoistLoopCap
      exact Nat.le_trans (licmHoistLoopGo_lets_le D u x n _ _ _ _ _) (by simp)
    · simp [St.leadingLets]

/-- positive/negative control for register-pressure LICM cap: on a loop with 3 distinct invariants,
    `licmBudget D 2` caps hoists to `2` (`<= 40` regs `--cuda-occ`) and `licmBudget D 0` hoists `0`. -/
theorem licmBudget_caps_cuda_occ :
    let D : Decl := [⟨"a", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->a[$i]"⟩]
    let e1 := Ex.seen "+" [.seen "*" [.var "p", .num 3], .var "q"]
    let e2 := Ex.seen "+" [.seen "*" [.var "r", .num 5], .var "s"]
    let e3 := Ex.seen "+" [.seen "*" [.var "u", .num 7], .var "v"]
    let loop := St.each true "i" (.num 64)
      (.seq (.act .add "a" [.var "i"] e1) (.seq (.act .add "a" [.var "i"] e2) (.act .add "a" [.var "i"] e3)))
    (loop.licmBudget D 2).leadingLets = 2 ∧ (loop.licmBudget D 0).leadingLets = 0 := by
  decide

/-- positive control: `St.licm` hoists loop-invariant `(n * 7 + k)` outside `each i < 64`. -/
theorem licm_hoists_invariant :
    let D : Decl := [⟨"a", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->a[$i]"⟩]
    let inv := Ex.seen "+" [.seen "*" [.var "n", .num 7], .var "k"]
    let loop := St.each true "i" (.num 64) (.act .add "a" [.var "i"] inv)
    loop.licm D = St.let "_glean_licm0" inv (.each true "i" (.num 64) (.act .add "a" [.var "i"] (.var "_glean_licm0"))) := by
  decide

/-- negative control: `St.licm` strictly refuses hoisting loop-variant `(i * 3 + 1)`. -/
theorem licm_refuses_loop_variant :
    let D : Decl := [⟨"a", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->a[$i]"⟩]
    let loop := St.each true "i" (.num 64) (.act .add "a" [.var "i"] (.seen "+" [.seen "*" [.var "i", .num 3], .num 1]))
    loop.licm D = loop := by
  decide

/-- negative control: `St.licm` strictly refuses hoisting loop-mutated `(b[0] * 3 + 1)` when `b` is written inside the loop. -/
theorem licm_refuses_loop_mutated :
    let D : Decl := [
      ⟨"a", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->a[$i]"⟩,
      ⟨"b", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->b[$i]"⟩
    ]
    let loop := St.each true "i" (.num 64)
      (.seq (.act .add "b" [.var "i"] (.num 1))
            (.act .add "a" [.var "i"] (.seen "+" [.seen "*" [.at "b" [.num 0], .num 3], .num 1])))
    loop.licm D = loop := by
  decide

/-- full wave o1+o2+g02+r01 proof-carrying optimization pipeline (`--law --opt`, optional `--cuda-occ`).
    when `cudaOcc = true`, caps LICM live temporaries to `3` so `sm_86` kernels stay `<= 40` regs with `0 B` spills.
    preserves `St.ok` by checking `out.ok D` (fail-closed fallback to `s` if anything ever failed). -/
def St.optimizeWith (D : Decl) (cudaOcc : Bool) (s : St) : St :=
  let s1 := s.optEx
  let s2 := s1.fuseBorrows
  let s3 := s2.cancel
  let s4 := s3.fuseLoops D
  let s5 := s4.liftRotor D
  let s6 := s5.licmBudget D (if cudaOcc then 3 else 8)
  let s7 := s6.optExAbs D []
  let s8 := s7.cancel
  if s8.ok D then s8 else s

theorem optimizeWith_ok (D : Decl) (cudaOcc : Bool) (s : St) (h : s.ok D = true) :
    (s.optimizeWith D cudaOcc).ok D = true := by
  unfold St.optimizeWith
  cases cudaOcc <;> simp only [ite_true, Bool.false_eq_true, ite_false] <;> (split; assumption; exact h)

def St.optimize (D : Decl) (s : St) : St :=
  s.optimizeWith D false

theorem optimize_ok (D : Decl) (s : St) (h : s.ok D = true) : (s.optimize D).ok D = true :=
  optimizeWith_ok D false s h

/-! ### wave f5: d9 hankel / sl(2) O(log T) lifting, n3a i32 width narrowing, and signed z-lift crystals -/

/-- exact 2x2 integer matrix for `SL(2, Z)` / `SO(2)` `D9` Hankel `O(log T)` recurrence lifting. -/
structure Mat2 where
  a : Int
  b : Int
  c : Int
  d : Int
deriving DecidableEq, Repr, Inhabited

def Mat2.id : Mat2 := ⟨1, 0, 0, 1⟩
def Mat2.det (m : Mat2) : Int := m.a * m.d - m.b * m.c
def Mat2.mul (x y : Mat2) : Mat2 :=
  ⟨x.a * y.a + x.b * y.c, x.a * y.b + x.b * y.d,
   x.c * y.a + x.d * y.c, x.c * y.b + x.d * y.d⟩
def Mat2.inv (m : Mat2) : Mat2 := ⟨m.d, -m.b, -m.c, m.a⟩
def Mat2.apply (m : Mat2) (v : Int × Int) : Int × Int :=
  (m.a * v.1 + m.b * v.2, m.c * v.1 + m.d * v.2)

def Mat2.pow (m : Mat2) : Nat → Mat2
  | 0 => Mat2.id
  | n + 1 => Mat2.mul m (m.pow n)

/-- multiplicative determinant identity: `det(X * Y) = det(X) * det(Y)` over `Z`. -/
theorem sl2_det_mul (x y : Mat2) : (x.mul y).det = x.det * y.det := by
  unfold Mat2.mul Mat2.det
  simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  have h1 : x.a * y.a * (x.c * y.b) = x.a * y.b * (x.c * y.a) := by
    calc x.a * y.a * (x.c * y.b) = x.a * (y.a * (x.c * y.b)) := Int.mul_assoc ..
      _ = x.a * ((x.c * y.b) * y.a) := by rw [Int.mul_comm y.a]
      _ = x.a * (x.c * (y.b * y.a)) := by rw [Int.mul_assoc x.c]
      _ = x.a * (y.b * (x.c * y.a)) := by rw [Int.mul_left_comm x.c y.b y.a]
      _ = x.a * y.b * (x.c * y.a) := (Int.mul_assoc ..).symm
  have h2 : x.b * y.c * (x.d * y.d) = x.b * y.d * (x.d * y.c) := by
    calc x.b * y.c * (x.d * y.d) = x.b * (y.c * (x.d * y.d)) := Int.mul_assoc ..
      _ = x.b * (y.c * (y.d * x.d)) := by rw [Int.mul_comm x.d y.d]
      _ = x.b * (y.d * (y.c * x.d)) := by rw [Int.mul_left_comm y.c y.d x.d]
      _ = x.b * (y.d * (x.d * y.c)) := by rw [Int.mul_comm y.c x.d]
      _ = x.b * y.d * (x.d * y.c) := (Int.mul_assoc ..).symm
  have h3 : x.a * y.a * (x.d * y.d) = x.a * x.d * (y.a * y.d) := by
    calc x.a * y.a * (x.d * y.d) = x.a * (y.a * (x.d * y.d)) := Int.mul_assoc ..
      _ = x.a * (x.d * (y.a * y.d)) := by rw [Int.mul_left_comm y.a x.d y.d]
      _ = x.a * x.d * (y.a * y.d) := (Int.mul_assoc ..).symm
  have h4 : x.b * y.c * (x.c * y.b) = x.b * x.c * (y.b * y.c) := by
    calc x.b * y.c * (x.c * y.b) = x.b * (y.c * (x.c * y.b)) := Int.mul_assoc ..
      _ = x.b * (x.c * (y.c * y.b)) := by rw [Int.mul_left_comm y.c x.c y.b]
      _ = x.b * (x.c * (y.b * y.c)) := by rw [Int.mul_comm y.c y.b]
      _ = x.b * x.c * (y.b * y.c) := (Int.mul_assoc ..).symm
  have h5 : x.a * y.b * (x.d * y.c) = x.a * x.d * (y.b * y.c) := by
    calc x.a * y.b * (x.d * y.c) = x.a * (y.b * (x.d * y.c)) := Int.mul_assoc ..
      _ = x.a * (x.d * (y.b * y.c)) := by rw [Int.mul_left_comm y.b x.d y.c]
      _ = x.a * x.d * (y.b * y.c) := (Int.mul_assoc ..).symm
  have h6 : x.b * y.a * (x.c * y.d) = x.b * x.c * (y.a * y.d) := by
    calc x.b * y.a * (x.c * y.d) = x.b * (y.a * (x.c * y.d)) := Int.mul_assoc ..
      _ = x.b * (x.c * (y.a * y.d)) := by rw [Int.mul_left_comm y.a x.c y.d]
      _ = x.b * x.c * (y.a * y.d) := (Int.mul_assoc ..).symm
  have h6' : x.b * y.d * (x.c * y.a) = x.b * x.c * (y.a * y.d) := by
    calc x.b * y.d * (x.c * y.a) = x.b * (y.d * (x.c * y.a)) := Int.mul_assoc ..
      _ = x.b * (x.c * (y.d * y.a)) := by rw [Int.mul_left_comm y.d x.c y.a]
      _ = x.b * (x.c * (y.a * y.d)) := by rw [Int.mul_comm y.d y.a]
      _ = x.b * x.c * (y.a * y.d) := (Int.mul_assoc ..).symm
  omega

/-- exact division-free inverse for every unimodular `det == 1` `SL(2, Z)` matrix. -/
theorem sl2_inv_left (m : Mat2) (hdet : m.det = 1) : m.inv.mul m = Mat2.id := by
  unfold Mat2.inv Mat2.mul Mat2.id Mat2.det at *
  dsimp only at *
  congr 1
  · have : m.d * m.a = m.a * m.d := Int.mul_comm ..; have : (-m.b) * m.c = -(m.b * m.c) := Int.neg_mul ..; omega
  · have : m.d * m.b = m.b * m.d := Int.mul_comm ..; have : (-m.b) * m.d = -(m.b * m.d) := Int.neg_mul ..; omega
  · have : (-m.c) * m.a = -(m.a * m.c) := by rw [Int.neg_mul, Int.mul_comm]
    have : m.a * m.c = m.c * m.a := Int.mul_comm ..; omega
  · have : (-m.c) * m.b = -(m.b * m.c) := by rw [Int.neg_mul, Int.mul_comm]
    have : m.a * m.d = m.d * m.a := Int.mul_comm ..; omega

/-- `det(A^n) = 1` whenever `det(A) = 1`, justifying exact `O(log T)` `rungs` rewinding. -/
theorem sl2_pow_det (m : Mat2) (hdet : m.det = 1) : ∀ n : Nat, (m.pow n).det = 1
  | 0 => rfl
  | n + 1 => by simp only [Mat2.pow, sl2_det_mul, hdet, sl2_pow_det m hdet n, Int.one_mul]

/-- matrix action compatibility: `(X * Y) · v = X · (Y · v)` over `Z^2`. -/
theorem sl2_apply_mul (x y : Mat2) (v : Int × Int) :
    (x.mul y).apply v = x.apply (y.apply v) := by
  unfold Mat2.mul Mat2.apply
  dsimp only
  ext <;> simp only [Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

/-- `O(log T)` matrix power matches `n`-fold linear recurrence iteration exactly over `Z^2`. -/
theorem sl2_apply_pow (m : Mat2) : ∀ (n : Nat) (v : Int × Int),
    (m.pow n).apply v = Nat.repeat m.apply n v
  | 0, v => by simp [Mat2.pow, Mat2.id, Mat2.apply, Nat.repeat]
  | n + 1, v => by
      simp only [Mat2.pow, Nat.repeat, sl2_apply_mul, sl2_apply_pow m n v]

/-- parse a scaled register reference `k * r[idx]`, `r[idx] * k`, `-r[idx]`, `r[idx]`, or unsigned `r[idx] << s`. -/
private def sl2ScaleOf (r : String) (idx : List Ex) (allowShift : Bool := false) : Ex → Option Int
  | .at b j => if b == r && exListEqSyn j idx then some 1 else none
  | .seen "-" [.at b j] => if b == r && exListEqSyn j idx then some (-1) else none
  | .seen "*" [.num k, .at b j] | .seen "*" [.at b j, .num k] =>
      if b == r && exListEqSyn j idx then some k else none
  | .seen "<<" [.at b j, .num s] =>
      if allowShift && b == r && exListEqSyn j idx && 0 ≤ s && s ≤ 30 then some (2 ^ s.toNat : Int) else none
  | _ => none

/-- recognize a coupled 2-register unimodular (`det == 1`) `SL(2, Z)` shear sequence on two distinct
    equal-width whole register slots `(a[i], b[j])` (distinct registers or statically distinct indices),
    returning `(a, i, b, j, M)`. -/
def St.sl2Step (D : Decl) (s : St) : Option (String × List Ex × String × List Ex × Mat2) :=
  let flat := s.flat
  if flat.length < 2 then none
  else
    let rec findPair (l : List St) (p1 p2 : Option (String × List Ex)) : Option ((String × List Ex) × (String × List Ex)) :=
      match l with
      | [] => match p1, p2 with | some x, some y => some (x, y) | _, _ => none
      | .act o a i _ :: rest =>
          if o != .add && o != .sub then none
          else match p1, p2 with
          | none, _ => findPair rest (some (a, i)) p2
          | some (a1, i1), none =>
              if a == a1 && exListEqSyn i i1 then findPair rest p1 none
              else if a != a1 || differ i i1 then findPair rest p1 (some (a, i))
              else none
          | some (a1, i1), some (a2, i2) =>
              if (a == a1 && exListEqSyn i i1) || (a == a2 && exListEqSyn i i2) then findPair rest p1 p2
              else none
      | _ => none
    match findPair flat none none with
    | none => none
    | some ((a, i), (b, j)) =>
        let ra := D.reg a; let rb := D.reg b
        let wholePow := ra.ring == rb.ring && ra.type == rb.type &&
          (ra.type == "int32_t" || ra.type == "uint32_t" || ra.type == "int64_t" || ra.type == "uint64_t") &&
          (ra.ring.m == 2 ^ 32 || ra.ring.m == 2 ^ 64)
        let allowShift := ra.ring.lo == 0
        if !wholePow then none
        else
          let matOpt := flat.foldl (fun acc st =>
            acc.bind fun m =>
              match st with
              | .act o reg idx e =>
                  let sgn : Int := if o == .add then 1 else -1
                  if reg == a && exListEqSyn idx i then
                    (sl2ScaleOf b j allowShift e).map fun k => (Mat2.mk 1 (sgn * k) 0 1).mul m
                  else if reg == b && exListEqSyn idx j then
                    (sl2ScaleOf a i allowShift e).map fun k => (Mat2.mk 1 0 (sgn * k) 1).mul m
                  else none
              | _ => none) (some Mat2.id)
          match matOpt with
          | some m => if m.det == 1 && m != Mat2.id then some (a, i, b, j, m) else none
          | none => none

/-- recognize a loop-invariant `SL(2, Z)` shear loop `each x < n { body }` eligible for `O(log K)` /
    compile-time `Mat2.powMod` closed-form collapse. -/
def St.sl2LoopInfo (D : Decl) (x : String) (n : Ex) (body : St) : Option (String × List Ex × String × List Ex × Mat2) :=
  match body.sl2Step D with
  | none => none
  | some (a, i, b, j, m) =>
      let okIdx := !(namess i).contains x && !(namess j).contains x &&
                   !(readss i).contains a && !(readss i).contains b &&
                   !(readss j).contains a && !(readss j).contains b &&
                   !n.reads.contains a && !n.reads.contains b
      if okIdx then some (a, i, b, j, m) else none

/-- associativity and identity laws for `Mat2.mul`. -/
theorem sl2_mul_assoc (x y z : Mat2) : (x.mul y).mul z = x.mul (y.mul z) := by
  unfold Mat2.mul
  dsimp only
  congr 1 <;> simp only [Int.add_mul, Int.mul_add, Int.mul_assoc] <;> omega

theorem sl2_mul_id_left (x : Mat2) : Mat2.id.mul x = x := by
  cases x; unfold Mat2.id Mat2.mul; simp

theorem sl2_mul_id_right (x : Mat2) : x.mul Mat2.id = x := by
  cases x; unfold Mat2.id Mat2.mul; simp

theorem sl2_pow_add (m : Mat2) : ∀ a b : Nat, m.pow (a + b) = (m.pow a).mul (m.pow b)
  | 0, b => by simp [Mat2.pow, sl2_mul_id_left]
  | a + 1, b => by
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h, Mat2.pow, Mat2.pow, sl2_pow_add m a b, sl2_mul_assoc]

theorem sl2_pow_sq (m : Mat2) : ∀ k : Nat, (m.mul m).pow k = m.pow (2 * k)
  | 0 => rfl
  | k + 1 => by
      have h : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [Mat2.pow, sl2_pow_sq m k, h, Mat2.pow, Mat2.pow, sl2_mul_assoc]

/-- exact `O(log K)` binary exponentiation for `SL(2, Z)` matrices. -/
def Mat2.powFastGo (acc base : Mat2) : Nat → Mat2
  | 0 => acc
  | n + 1 =>
      let k := n + 1
      let acc' := if k % 2 == 1 then acc.mul base else acc
      Mat2.powFastGo acc' (base.mul base) (k / 2)
termination_by n => n

def Mat2.powFast (m : Mat2) (n : Nat) : Mat2 :=
  Mat2.powFastGo Mat2.id m n

private theorem sl2_powFastGo_eq : ∀ (n : Nat) (acc base : Mat2),
    Mat2.powFastGo acc base n = acc.mul (base.pow n) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base
    cases n with
    | zero => simp [Mat2.powFastGo, Mat2.pow, sl2_mul_id_right]
    | succ m =>
      unfold Mat2.powFastGo
      dsimp only
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [ih ((m + 1) / 2) hlt, sl2_pow_sq]
      by_cases hodd : (m + 1) % 2 = 1
      · have hb : ((m + 1) % 2 == 1) = true := by simp [hodd]
        have hpow : base.pow (m + 1) = base.mul (base.pow (2 * ((m + 1) / 2))) := by
          have hq : base.pow (m + 1) = base.pow ((2 * ((m + 1) / 2)) + 1) := congrArg base.pow (by omega)
          rw [hq, Mat2.pow]
        simp only [hb, ite_true, sl2_mul_assoc, hpow]
      · have hb : ((m + 1) % 2 == 1) = false := by simp [hodd]
        have hpow : base.pow (m + 1) = base.pow (2 * ((m + 1) / 2)) := by
          congr 1; omega
        simp only [hb, hpow]; rfl

/-- `O(log K)` binary matrix exponentiation equals `O(K)` `Mat2.pow` identically over `Z`. -/
theorem sl2_powFast_eq (m : Mat2) (n : Nat) : m.powFast n = m.pow n := by
  unfold Mat2.powFast
  rw [sl2_powFastGo_eq, sl2_mul_id_left]

/-- modular `O(log K)` matrix exponentiation mod `M` (`2^32` or `2^64`) for bounded constant-time lowering. -/
def Mat2.mod (m : Mat2) (M : Int) : Mat2 :=
  ⟨m.a % M, m.b % M, m.c % M, m.d % M⟩

def Mat2.mulMod (x y : Mat2) (M : Int) : Mat2 :=
  (x.mul y).mod M

def Mat2.powModGo (acc base : Mat2) (M : Int) : Nat → Mat2
  | 0 => acc.mod M
  | n + 1 =>
      let k := n + 1
      let acc' := if k % 2 == 1 then acc.mulMod base M else acc
      Mat2.powModGo acc' (base.mulMod base M) M (k / 2)
termination_by n => n

def Mat2.powMod (m : Mat2) (n : Nat) (M : Int) : Mat2 :=
  Mat2.powModGo Mat2.id (m.mod M) M n

theorem sl2_mod_mod (m : Mat2) (M : Int) : (m.mod M).mod M = m.mod M := by
  cases m; simp [Mat2.mod]

private theorem emod_lin2 (a b c d M : Int) :
    ((a % M) * (b % M) + (c % M) * (d % M)) % M = (a * b + c * d) % M := by
  rw [Int.add_emod, Int.mul_emod (a % M), Int.mul_emod (c % M),
      Int.emod_emod, Int.emod_emod, Int.emod_emod, Int.emod_emod,
      ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

private theorem emod_lin2_l (a x b y M : Int) :
    ((a % M) * x + (b % M) * y) % M = (a * x + b * y) % M := by
  rw [Int.add_emod, Int.mul_emod (a % M), Int.mul_emod (b % M),
      Int.emod_emod, Int.emod_emod, ← Int.mul_emod, ← Int.mul_emod, ← Int.add_emod]

theorem sl2_mul_mod (x y : Mat2) (M : Int) :
    ((x.mod M).mul (y.mod M)).mod M = (x.mul y).mod M := by
  cases x; cases y
  simp only [Mat2.mod, Mat2.mul]
  congr 1 <;> exact emod_lin2 _ _ _ _ M

theorem sl2_mulMod_eq (x y : Mat2) (M : Int) :
    (x.mod M).mulMod (y.mod M) M = (x.mul y).mod M :=
  sl2_mul_mod x y M

private theorem sl2_powModGo_eq (M : Int) : ∀ (n : Nat) (acc base : Mat2),
    Mat2.powModGo (acc.mod M) (base.mod M) M n = (acc.mul (base.pow n)).mod M := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base
    cases n with
    | zero => simp [Mat2.powModGo, Mat2.pow, sl2_mul_id_right, sl2_mod_mod]
    | succ m =>
      unfold Mat2.powModGo
      dsimp only
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [sl2_mulMod_eq base base M]
      by_cases hodd : (m + 1) % 2 = 1
      · have hb : ((m + 1) % 2 == 1) = true := by simp [hodd]
        have hpow : base.pow (m + 1) = base.mul (base.pow (2 * ((m + 1) / 2))) := by
          have hq : base.pow (m + 1) = base.pow ((2 * ((m + 1) / 2)) + 1) := congrArg base.pow (by omega)
          rw [hq, Mat2.pow]
        simp only [hb, ite_true]
        rw [sl2_mulMod_eq acc base M, ih ((m + 1) / 2) hlt (acc.mul base) (base.mul base),
            sl2_pow_sq, sl2_mul_assoc, ← hpow]
      · have hb : ((m + 1) % 2 == 1) = false := by simp [hodd]
        have hpow : base.pow (m + 1) = base.pow (2 * ((m + 1) / 2)) := by
          congr 1; omega
        simp only [hb, Bool.false_eq_true, ite_false]
        rw [ih ((m + 1) / 2) hlt acc (base.mul base), sl2_pow_sq, ← hpow]

/-- modular `O(log K)` `Mat2.powMod` matches `(m.pow n) mod M` bit-for-bit for every `n : Nat` and modulus `M`. -/
theorem sl2_powMod_eq (m : Mat2) (n : Nat) (M : Int) :
    m.powMod n M = (m.pow n).mod M := by
  unfold Mat2.powMod
  have h := sl2_powModGo_eq M n Mat2.id m
  rw [sl2_mul_id_left] at h
  cases n with
  | zero =>
      simp only [Mat2.powModGo, Mat2.pow]
  | succ k =>
      have hstep : Mat2.powModGo Mat2.id (m.mod M) M (k + 1) = Mat2.powModGo (Mat2.id.mod M) (m.mod M) M (k + 1) := by
        unfold Mat2.powModGo
        dsimp only
        by_cases hodd : (k + 1) % 2 = 1
        · have hb : ((k + 1) % 2 == 1) = true := by simp [hodd]
          simp only [hb, ite_true]
          have h1 : Mat2.id.mulMod (m.mod M) M = (Mat2.id.mod M).mulMod (m.mod M) M := by
            unfold Mat2.mulMod
            rw [sl2_mul_id_left, sl2_mod_mod, sl2_mul_mod, sl2_mul_id_left]
          rw [h1]
        · have hb : ((k + 1) % 2 == 1) = false := by simp [hodd]
          simp only [hb, Bool.false_eq_true, ite_false]
          have hrest : ∀ (j : Nat) (b : Mat2),
              Mat2.powModGo Mat2.id (b.mod M) M j = Mat2.powModGo (Mat2.id.mod M) (b.mod M) M j := by
            intro j
            induction j using Nat.strongRecOn with
            | ind j ihj =>
              intro b
              cases j with
              | zero => simp [Mat2.powModGo, sl2_mod_mod]
              | succ r =>
                unfold Mat2.powModGo
                dsimp only
                have hlt' : (r + 1) / 2 < r + 1 := Nat.div_lt_self (Nat.succ_pos r) (by decide)
                rw [sl2_mulMod_eq b b M]
                by_cases ho : (r + 1) % 2 = 1
                · have hbo : ((r + 1) % 2 == 1) = true := by simp [ho]
                  simp only [hbo, ite_true]
                  have h1 : Mat2.id.mulMod (b.mod M) M = (Mat2.id.mod M).mulMod (b.mod M) M := by
                    unfold Mat2.mulMod
                    rw [sl2_mul_id_left, sl2_mod_mod, sl2_mul_mod, sl2_mul_id_left]
                  rw [h1]
                · have hbo : ((r + 1) % 2 == 1) = false := by simp [ho]
                  simp only [hbo, Bool.false_eq_true, ite_false]
                  exact ihj ((r + 1) / 2) hlt' (b.mul b)
          rw [sl2_mulMod_eq m m M]
          exact hrest ((k + 1) / 2) (m.mul m)
      rw [hstep, h]

/-- modular matrix action compatibility: reducing `m` mod `M` preserves `m.apply v` mod `M`. -/
theorem sl2_apply_mod (m : Mat2) (M : Int) (v : Int × Int) :
    (((m.mod M).apply v).1 % M, ((m.mod M).apply v).2 % M) = ((m.apply v).1 % M, (m.apply v).2 % M) := by
  cases m; cases v
  simp only [Mat2.mod, Mat2.apply]
  congr 1 <;> exact emod_lin2_l _ _ _ _ M

/-- unimodular power cancellation: `(M^{-1})^n * M^n = I` for every `n : Nat`. -/
theorem sl2_pow_inv_cancel (m : Mat2) (hdet : m.det = 1) : ∀ n : Nat,
    (m.inv.pow n).mul (m.pow n) = Mat2.id
  | 0 => by simp [Mat2.pow, sl2_mul_id_left]
  | n + 1 => by
      have hcomm : m.inv.pow (n + 1) = (m.inv.pow n).mul m.inv := by
        rw [sl2_pow_add m.inv n 1]
        simp [Mat2.pow, sl2_mul_id_right]
      rw [hcomm, Mat2.pow, sl2_mul_assoc, ← sl2_mul_assoc m.inv m, sl2_inv_left m hdet,
          sl2_mul_id_left, sl2_pow_inv_cancel m hdet n]

/-- positive control: `St.sl2LoopInfo` recognizes a `K = 1024` reversible shear loop, and `Mat2.powMod`
    matches exact unimodular `M^{-1024} * M^{1024} = I (mod 2^64)`. -/
theorem sl2_loop_recognizes_shear1024 :
    let D : Decl := [
      ⟨"a", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->a[$i]"⟩,
      ⟨"b", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->b[$i]"⟩
    ]
    let body := St.seq (.act .add "a" [.var "i"] (.at "b" [.var "i"])) (.act .add "b" [.var "i"] (.at "a" [.var "i"]))
    let m : Mat2 := ⟨1, 1, 1, 2⟩
    body.sl2LoopInfo D "t" (.num 1024) = some ("a", [.var "i"], "b", [.var "i"], m) ∧
    (m.inv.powMod 1024 (2 ^ 64)).mulMod (m.powMod 1024 (2 ^ 64)) (2 ^ 64) = Mat2.id := by
  refine ⟨rfl, ?_⟩
  rw [sl2_powMod_eq, sl2_powMod_eq, sl2_mulMod_eq, sl2_pow_inv_cancel ⟨1, 1, 1, 2⟩ (by decide) 1024]
  decide

/-- positive control: Fibonacci unimodular shear `a[0] += b[0]; b[0] += a[0]` yields `[[1, 1], [1, 2]]` (`det = 1`). -/
theorem sl2_recognizes_fib :
    let D : Decl := [
      ⟨"a", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->a[$i]"⟩,
      ⟨"b", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->b[$i]"⟩
    ]
    let fib := St.seq (.act .add "a" [.num 0] (.at "b" [.num 0])) (.act .add "b" [.num 0] (.at "a" [.num 0]))
    fib.sl2Step D = some ("a", [.num 0], "b", [.num 0], ⟨1, 1, 1, 2⟩) := by
  rfl

/-- negative control: nonlinear recurrence `a[0] += b[0] * b[0]; b[0] += a[0]` is refused by `St.sl2Step`. -/
theorem sl2_refuses_nonlinear :
    let D : Decl := [
      ⟨"a", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->a[$i]"⟩,
      ⟨"b", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->b[$i]"⟩
    ]
    let nl := St.seq (.act .add "a" [.num 0] (.seen "*" [.at "b" [.num 0], .at "b" [.num 0]]))
                     (.act .add "b" [.num 0] (.at "a" [.num 0]))
    nl.sl2Step D = none := by
  decide

/-- `N3a` `int32_t` SIMD width-narrowing certificate (`2x` AVX2 lane density). -/
def AbsVal.fitsI32 (a : AbsVal) : Bool :=
  a.bounded && decide (-2 ^ 31 ≤ a.lo ∧ a.hi < 2 ^ 31)

theorem narrow_i32_exact (D : Decl) (env : AbsEnv) (r : Names) (t : Tables) (w : World)
    (ht : StdTables t) (hf : D.fits w) (he : env.holds r) (e : Ex)
    (hfit : (e.absVal D env).fitsI32 = true) :
    -2 ^ 31 ≤ e.val r t w ∧ e.val r t w < 2 ^ 31 := by
  simp only [AbsVal.fitsI32, Bool.and_eq_true, decide_eq_true_eq] at hfit
  have hs := abs_sound D env r t w ht hf he e hfit.1
  omega

/-- positive control: `i32` register velocity fits `int32_t` statically without widening to `int64_t`. -/
theorem narrow_i32_lives_vel :
    let D : Decl := [⟨"v", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->v[$i]"⟩]
    ((Ex.at "v" [.var "i"]).absVal D []).fitsI32 = true := by
  decide

/-- negative control: `i32 * i32` MUST NOT report `fitsI32 = true` (stays `int64_t`, preventing C11 signed overflow UB). -/
theorem narrow_i32_refuses_mul :
    let D : Decl := [
      ⟨"a", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->a[$i]"⟩,
      ⟨"b", ⟨-2^31, 2^32⟩, ["i"], none, "int32_t", "w->b[$i]"⟩
    ]
    ((Ex.seen "*" [.at "a" [.var "i"], .at "b" [.var "i"]]).absVal D []).fitsI32 = false := by
  decide

mutual
/-- whether narrowing variable `x` to `const int32_t` cannot introduce C11 32-bit signed overflow UB in `e`:
    any arithmetic op directly using `x` must itself satisfy `fitsI32 = true`. -/
def Ex.noWideI32Risk (x : String) (D : Decl) (env : AbsEnv) : Ex → Bool
  | .num _ | .var _ => true
  | .at _ i => noWideI32Risks x D env i
  | .seen f i =>
      let isArith := ["+", "-", "*", "<<", "/", "%"].contains f
      let directVar := i.any fun sub => match sub with | .var y => y == x | _ => false
      let okHere := if isArith && directVar then ((Ex.seen f i).absVal D env).fitsI32 else true
      okHere && noWideI32Risks x D env i
def noWideI32Risks (x : String) (D : Decl) (env : AbsEnv) : List Ex → Bool
  | [] => true
  | e :: l => e.noWideI32Risk x D env && noWideI32Risks x D env l
end

/-- statement-level check that binding `x` as `const int32_t` introduces zero 32-bit signed overflow risk. -/
def St.noWideI32Risk (x : String) (D : Decl) (env : AbsEnv) : St → Bool
  | .skip => true
  | .act _ _ i e => noWideI32Risks x D env i && e.noWideI32Risk x D env
  | .swap _ i _ j => noWideI32Risks x D env i && noWideI32Risks x D env j
  | .trade _ i m _ j n => noWideI32Risks x D env i && noWideI32Risks x D env j && m.noWideI32Risk x D env && n.noWideI32Risk x D env
  | .seq s t => s.noWideI32Risk x D env && t.noWideI32Risk x D env
  | .when c s => c.noWideI32Risk x D env && s.noWideI32Risk x D env
  | .let y e s => e.noWideI32Risk x D env && (if y == x then true else s.noWideI32Risk x D ((y, e.absVal D env) :: env))
  | .each _ y n s => n.noWideI32Risk x D env && (if y == x then true else s.noWideI32Risk x D ((y, AbsVal.loopIdx (n.absVal D env)) :: env))
  | .once _ _ i c s => noWideI32Risks x D env i && c.noWideI32Risk x D env && s.noWideI32Risk x D env
  | .given _ l _ _ s => noWideI32Risks x D env l && s.noWideI32Risk x D env
  | .lend _ _ s => s.noWideI32Risk x D env

/-- exact signed Z-lift 2x2 fast bilinear multiplication (7 multiplies instead of 8, 0 FP, 0 FMA). -/
theorem z_lift_2x2_exact (a00 a01 a10 a11 b00 b01 b10 b11 : Int) :
    let m1 := (a00 + a11) * (b00 + b11)
    let m2 := (a10 + a11) * b00
    let m3 := a00 * (b01 - b11)
    let m4 := a11 * (b10 - b00)
    let m5 := (a00 + a01) * b11
    let m6 := (a10 - a00) * (b00 + b01)
    let m7 := (a01 - a11) * (b10 + b11)
    (m1 + m4 - m5 + m7 = a00 * b00 + a01 * b10) ∧
    (m3 + m5 = a00 * b01 + a01 * b11) ∧
    (m2 + m4 = a10 * b00 + a11 * b10) ∧
    (m1 - m2 + m3 + m6 = a10 * b01 + a11 * b11) := by
  dsimp only
  simp only [Int.add_mul, Int.mul_add, Int.sub_mul, Int.mul_sub]
  omega

/-- zero-LUT `(+8|-8)` bipolar projection identity: `((b & 1) * 16 - 8)` maps `0 -> -8, 1 -> +8`
    with zero lookup table (`AP-4_HOT_LUT == 0`). -/
theorem proj_pm8_exact (b : Nat) :
    let v : Int := ((b % 2 : Nat) : Int) * 16 - 8
    (b % 2 = 0 → v = -8) ∧ (b % 2 = 1 → v = 8) := by
  dsimp only
  constructor <;> intro h <;> rw [h] <;> decide

/-! ### campaign r01: proof-carrying PTX `lop3.b32` fusion, warp-shuffle butterfly locality & 128-bit shared alignment -/

/-- bit-level NVIDIA PTX ISA `lop3.b32` 3-input truth-table specification (`ta = 0xF0`, `tb = 0xCC`, `tc = 0xAA`). -/
def lop3Bit (imm : UInt8) (a b c : Bool) : Bool :=
  let idx : UInt8 := (if a then 4 else 0) + (if b then 2 else 0) + (if c then 1 else 0)
  ((imm >>> idx) &&& 1) == 1

/-- word-level 32-bit `lop3.b32` evaluator matching `glean_lop3_u32` bit-for-bit across all `2^96` triples. -/
def lop3Eval32 (imm : UInt8) (a b c : UInt32) : UInt32 :=
  let m0 : UInt32 := if (imm &&& 0x01) != 0 then (~~~a) &&& (~~~b) &&& (~~~c) else 0
  let m1 : UInt32 := if (imm &&& 0x02) != 0 then (~~~a) &&& (~~~b) &&& c else 0
  let m2 : UInt32 := if (imm &&& 0x04) != 0 then (~~~a) &&& b &&& (~~~c) else 0
  let m3 : UInt32 := if (imm &&& 0x08) != 0 then (~~~a) &&& b &&& c else 0
  let m4 : UInt32 := if (imm &&& 0x10) != 0 then a &&& (~~~b) &&& (~~~c) else 0
  let m5 : UInt32 := if (imm &&& 0x20) != 0 then a &&& (~~~b) &&& c else 0
  let m6 : UInt32 := if (imm &&& 0x40) != 0 then a &&& b &&& (~~~c) else 0
  let m7 : UInt32 := if (imm &&& 0x80) != 0 then a &&& b &&& c else 0
  m0 ||| m1 ||| m2 ||| m3 ||| m4 ||| m5 ||| m6 ||| m7

private theorem ui32_eq_of_bits (x y : UInt32)
    (h : ∀ i : Nat, i < 32 → x.toBitVec.getLsbD i = y.toBitVec.getLsbD i) : x = y := by
  apply UInt32.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  exact h i hi

private theorem ite_zero_getLsbD (p : Bool) (x : UInt32) (i : Nat) :
    (if p then x else (0 : UInt32)).toBitVec.getLsbD i = (p && x.toBitVec.getLsbD i) := by
  cases p <;> simp

private theorem ui8_bit_mask (imm m : UInt8) (k : Fin 8) (hm : m = (1 : UInt8) <<< UInt8.ofNat k.val) :
    (imm &&& m != 0) = (((imm >>> UInt8.ofNat k.val) &&& 1) == 1) := by
  subst hm
  have hk : k.val < 8 := k.isLt
  have hmod : k.val % 8 = k.val := Nat.mod_eq_of_lt hk
  have heq1 : ((1 : UInt8) <<< UInt8.ofNat k.val).toBitVec = (1#8 <<< k.val) := by
    apply BitVec.eq_of_toNat_eq
    simp [hmod]
  have heq2 : (imm >>> UInt8.ofNat k.val).toBitVec = (imm.toBitVec >>> k.val) := by
    apply BitVec.eq_of_toNat_eq
    simp [hmod]
  apply Bool.eq_iff_iff.mpr
  have h1 : (imm &&& ((1 : UInt8) <<< UInt8.ofNat k.val) != 0) = true ↔ imm.toBitVec.getLsbD k.val = true := by
    simp only [bne_iff_ne, ne_eq]
    constructor
    · intro hne
      cases hbf : imm.toBitVec.getLsbD k.val with
      | true => rfl
      | false =>
        exfalso; apply hne
        apply UInt8.toBitVec_inj.mp
        apply BitVec.eq_of_getLsbD_eq
        intro j hj
        rw [UInt8.toBitVec_and, heq1, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft]
        by_cases hjk : j = k.val
        · subst hjk; simpa [BitVec.getLsbD_eq_getElem hj] using hbf
        · by_cases hlt : j < k.val
          · simp [hlt]
          · have hpos : j - k.val ≠ 0 := by omega
            simp [BitVec.getLsbD_one, hpos]
    · intro htrue heq
      have hbit := congrArg (fun u : UInt8 => u.toBitVec.getLsbD k.val) heq
      rw [UInt8.toBitVec_and, heq1, BitVec.getLsbD_and, BitVec.getLsbD_shiftLeft] at hbit
      simp only [hk, decide_true, Nat.lt_irrefl, decide_false, Bool.not_false, Bool.and_true,
                 Nat.sub_self, BitVec.getLsbD_one, UInt8.toBitVec_ofNat, BitVec.getLsbD_zero] at hbit
      rw [htrue] at hbit
      cases hbit
  have h2 : (((imm >>> UInt8.ofNat k.val) &&& 1) == 1) = true ↔ imm.toBitVec.getLsbD k.val = true := by
    simp only [beq_iff_eq]
    constructor
    · intro heq
      have hbit := congrArg (fun u : UInt8 => u.toBitVec.getLsbD 0) heq
      rw [UInt8.toBitVec_and, heq2, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight] at hbit
      simpa using hbit
    · intro htrue
      apply UInt8.toBitVec_inj.mp
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      rw [UInt8.toBitVec_and, heq2, BitVec.getLsbD_and, BitVec.getLsbD_ushiftRight]
      have h1b : (1 : UInt8).toBitVec = 1#8 := rfl
      rw [h1b, BitVec.getLsbD_one]
      cases j with
      | zero => simpa using htrue
      | succ j' => simp
  exact h1.trans h2.symm

/-- every bit `i < 32` of `lop3Eval32 imm a b c` matches the PTX ISA truth-table spec `lop3Bit`. -/
theorem lop3_bit_sound (imm : UInt8) (a b c : UInt32) (i : Nat) (hi : i < 32) :
    (lop3Eval32 imm a b c).toBitVec.getLsbD i =
      lop3Bit imm (a.toBitVec.getLsbD i) (b.toBitVec.getLsbD i) (c.toBitVec.getLsbD i) := by
  unfold lop3Eval32 lop3Bit
  simp only [UInt32.toBitVec_or, BitVec.getLsbD_or, ite_zero_getLsbD,
             UInt32.toBitVec_and, UInt32.toBitVec_not,
             BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;>
    simp only [Bool.not_true, Bool.not_false, Bool.and_true, Bool.and_false, Bool.or_false, Bool.false_or]
  · simpa using ui8_bit_mask imm 1 ⟨0, by decide⟩ rfl
  · simpa using ui8_bit_mask imm 2 ⟨1, by decide⟩ rfl
  · simpa using ui8_bit_mask imm 4 ⟨2, by decide⟩ rfl
  · simpa using ui8_bit_mask imm 8 ⟨3, by decide⟩ rfl
  · simpa using ui8_bit_mask imm 16 ⟨4, by decide⟩ rfl
  · simpa using ui8_bit_mask imm 32 ⟨5, by decide⟩ rfl
  · simpa using ui8_bit_mask imm 64 ⟨6, by decide⟩ rfl
  · simpa using ui8_bit_mask imm 128 ⟨7, by decide⟩ rfl

/-- kernel-proved PTX `lop3.b32` mux (`0xD8`): `lop3(b, a, c, 0xD8) = ((a ^ b) & c) ^ b`. -/
theorem lop3_mux_exact (a b c : UInt32) :
    lop3Eval32 0xD8 b a c = ((a ^^^ b) &&& c) ^^^ b := by
  apply ui32_eq_of_bits
  intro i hi
  rw [lop3_bit_sound 0xD8 b a c i hi]
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> decide

/-- kernel-proved PTX `lop3.b32` mux (`0xD8` canonical order): `lop3(a, b, c, 0xD8) = ((a ^ b) & c) ^ a`. -/
theorem lop3_mux_d8_exact (a b c : UInt32) :
    lop3Eval32 0xD8 a b c = ((a ^^^ b) &&& c) ^^^ a := by
  apply ui32_eq_of_bits
  intro i hi
  rw [lop3_bit_sound 0xD8 a b c i hi]
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> decide

/-- kernel-proved PTX `lop3.b32` `and_xor` (`0x78`): `lop3(c, a, b, 0x78) = (a & b) ^ c`. -/
theorem lop3_and_xor_exact (a b c : UInt32) :
    lop3Eval32 0x78 c a b = (a &&& b) ^^^ c := by
  apply ui32_eq_of_bits
  intro i hi
  rw [lop3_bit_sound 0x78 c a b i hi]
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> decide

/-- kernel-proved PTX `lop3.b32` `xor_and` (`0x60`): `lop3(c, a, b, 0x60) = (a ^ b) & c`. -/
theorem lop3_xor_and_exact (a b c : UInt32) :
    lop3Eval32 0x60 c a b = (a ^^^ b) &&& c := by
  apply ui32_eq_of_bits
  intro i hi
  rw [lop3_bit_sound 0x60 c a b i hi]
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, BitVec.getLsbD_xor, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> decide

/-- kernel-proved PTX `lop3.b32` `maj3` (`0xE8`): `lop3(a, b, c, 0xE8) = (a & b) | (c & (a | b))`. -/
theorem lop3_maj3_exact (a b c : UInt32) :
    lop3Eval32 0xE8 a b c = (a &&& b) ||| (c &&& (a ||| b)) := by
  apply ui32_eq_of_bits
  intro i hi
  rw [lop3_bit_sound 0xE8 a b c i hi]
  simp only [UInt32.toBitVec_or, UInt32.toBitVec_and, BitVec.getLsbD_or, BitVec.getLsbD_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> decide

/-- kernel-proved PTX `lop3.b32` Keccak/Xoodoo `chi` (`0xD2`): `lop3(a, b, c, 0xD2) = a ^ ((~b) & c)`. -/
theorem lop3_chi_exact (a b c : UInt32) :
    lop3Eval32 0xD2 a b c = a ^^^ ((~~~b) &&& c) := by
  apply ui32_eq_of_bits
  intro i hi
  rw [lop3_bit_sound 0xD2 a b c i hi]
  simp only [UInt32.toBitVec_xor, UInt32.toBitVec_and, UInt32.toBitVec_not,
             BitVec.getLsbD_xor, BitVec.getLsbD_and, BitVec.getLsbD_not, hi, decide_true, Bool.true_and]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> decide

/-- kernel-proved PTX `lop3.b32` 3-input parity `xor3` (`0x96`): `lop3(a, b, c, 0x96) = a ^ b ^ c`. -/
theorem lop3_xor3_exact (a b c : UInt32) :
    lop3Eval32 0x96 a b c = (a ^^^ b) ^^^ c := by
  apply ui32_eq_of_bits
  intro i hi
  rw [lop3_bit_sound 0x96 a b c i hi]
  simp only [UInt32.toBitVec_xor, BitVec.getLsbD_xor]
  cases a.toBitVec.getLsbD i <;> cases b.toBitVec.getLsbD i <;> cases c.toBitVec.getLsbD i <;> decide

private def matchXorLop3 (lhs rhs : Ex) : Option (Ex × Ex × Ex × Nat) :=
  let tryAnd (other : Ex) (p : Ex) : Option (Ex × Ex × Ex × Nat) :=
    match p with
    | .seen "&" [x, y] =>
        match x, y with
        | .seen "~" [b], c => some (other, b, c, 0xD2)
        | c, .seen "~" [b] => some (other, b, c, 0xD2)
        | .seen "^" [a, b], c =>
            if other.eqSyn b then some (b, a, c, 0xD8)
            else if other.eqSyn a then some (a, b, c, 0xD8)
            else some (other, x, c, 0x78)
        | c, .seen "^" [a, b] =>
            if other.eqSyn b then some (b, a, c, 0xD8)
            else if other.eqSyn a then some (a, b, c, 0xD8)
            else some (other, c, y, 0x78)
        | a, b => some (other, a, b, 0x78)
    | _ => none
  (tryAnd lhs rhs).orElse fun _ =>
  (tryAnd rhs lhs).orElse fun _ =>
    match lhs, rhs with
    | .seen "^" [a, b], c => some (a, b, c, 0x96)
    | a, .seen "^" [b, c] => some (a, b, c, 0x96)
    | _, _ => none

private def matchOrMaj3 (lhs rhs : Ex) : Option (Ex × Ex × Ex × Nat) :=
  let checkPair (p1 p2 : Ex) : Option (Ex × Ex × Ex × Nat) :=
    match p1, p2 with
    | .seen "&" [a, b], .seen "&" [c, .seen "|" [a', b']]
    | .seen "&" [a, b], .seen "&" [.seen "|" [a', b'], c] =>
        if (a'.eqSyn a && b'.eqSyn b) || (a'.eqSyn b && b'.eqSyn a) then some (a, b, c, 0xE8) else none
    | _, _ => none
  (checkPair lhs rhs).orElse fun _ => checkPair rhs lhs

private def matchAndXorLop3 (lhs rhs : Ex) : Option (Ex × Ex × Ex × Nat) :=
  match lhs, rhs with
  | .seen "^" [a, b], c => some (c, a, b, 0x60)
  | c, .seen "^" [a, b] => some (c, a, b, 0x60)
  | _, _ => none

/-- recognize 3-input bitwise trees eligible for single-instruction PTX `lop3.b32` fusion,
    returning `(argA, argB, argC, imm8)` matching `lop3Eval32 imm8 argA argB argC`. -/
def matchLop3 : Ex → Option (Ex × Ex × Ex × Nat)
  | .seen "^" [lhs, rhs] => matchXorLop3 lhs rhs
  | .seen "|" [lhs, rhs] => matchOrMaj3 lhs rhs
  | .seen "&" [lhs, rhs] => matchAndXorLop3 lhs rhs
  | _ => none

/-- recognize in-place reversible `a[i] ^= rhs` 3-input `lop3.b32` fusion patterns (`chi`, `and_xor`, `xor3`). -/
def matchFlipLop3 : Ex → Option (Ex × Ex × Nat)
  | .seen "&" [x, y] =>
      match x, y with
      | .seen "~" [b], c => some (b, c, 0xD2)
      | c, .seen "~" [b] => some (b, c, 0xD2)
      | b, c => some (b, c, 0x78)
  | .seen "^" [b, c] => some (b, c, 0x96)
  | _ => none

/-- whether expression `e` is statically guaranteed to lie in `[0, 2^32 - 1]` (safe for `glean_lop3_u32` outside 32-bit target truncation). -/
def Ex.isU32Safe (D : Decl) (env : AbsEnv) : Ex → Bool
  | .num k => decide (0 ≤ k ∧ k < 2 ^ 32)
  | .var x =>
      let av := env.get x
      av.bounded && decide (0 ≤ av.lo ∧ av.hi < 2 ^ 32)
  | .at a _ =>
      let r := D.reg a
      r.ring.lo == 0 && decide (0 < r.ring.m ∧ r.ring.m ≤ 2 ^ 32)
  | .seen f args =>
      match f, args with
      | "rotl32", [_, _] | "rotr32", [_, _] | "clz32", [_] | "ctz32", [_] | "popc32", [_]
      | "clz64", [_] | "ctz64", [_] | "popc64", [_] => true
      | "&", [x, y] => x.isU32Safe D env || y.isU32Safe D env
      | "^", [x, y] | "|", [x, y] => x.isU32Safe D env && y.isU32Safe D env
      | ">>", [x, _] => x.isU32Safe D env
      | "?", [_, x, y] => x.isU32Safe D env && y.isU32Safe D env
      | _, _ => false

/-- positive control: `matchLop3` recognizes all 6 canonical 3-input bitwise trees (`mux`, `and_xor`, `xor_and`, `maj3`, `chi`, `xor3`). -/
theorem lop3_pattern_suite :
    let a := Ex.var "a"; let b := Ex.var "b"; let c := Ex.var "c"
    matchLop3 (.seen "^" [.seen "&" [.seen "^" [a, b], c], b]) = some (b, a, c, 0xD8) ∧
    matchLop3 (.seen "^" [.seen "&" [a, b], c]) = some (c, a, b, 0x78) ∧
    matchLop3 (.seen "&" [.seen "^" [a, b], c]) = some (c, a, b, 0x60) ∧
    matchLop3 (.seen "|" [.seen "&" [a, b], .seen "&" [c, .seen "|" [a, b]]]) = some (a, b, c, 0xE8) ∧
    matchLop3 (.seen "^" [a, .seen "&" [.seen "~" [b], c]]) = some (a, b, c, 0xD2) ∧
    matchLop3 (.seen "^" [.seen "^" [a, b], c]) = some (a, b, c, 0x96) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- warp-shuffle butterfly locality theorem: for any warp-aligned grid `N % 32 = 0`, thread `i < N`,
    and intra-warp XOR mask `m < 32`, partner lane `i ^^^ m` lies in the EXACT same 32-thread warp
    and stays strictly in-bounds (`< N`), justifying `__shfl_xor_sync(0xffffffffu, v, m, 32)`. -/
theorem warp_bfly_same_warp (i N m : Nat) (hN : N % 32 = 0) (hi : i < N) (hm : m < 32) :
    (i ^^^ m) / 32 = i / 32 ∧ (i ^^^ m) < N := by
  have hdiv : (i ^^^ m) / 32 = i / 32 := by
    have hshift : ∀ a : Nat, a / 32 = a >>> 5 := fun a => by simp [Nat.shiftRight_eq_div_pow]
    rw [hshift, hshift, Nat.shiftRight_xor_distrib]
    have hm0 : m >>> 5 = 0 := by rw [Nat.shiftRight_eq_div_pow]; omega
    rw [hm0, Nat.xor_zero]
  refine ⟨hdiv, ?_⟩
  have hq : i / 32 < N / 32 := by omega
  have hlt : (i ^^^ m) < 32 * ((i ^^^ m) / 32 + 1) := by omega
  rw [hdiv] at hlt
  omega

/-- 128-bit (`uint4`) coalesced `shared N4` alignment theorem: if a `u32`/`i32` shared register starts at a
    16-byte-aligned offset `off % 16 = 0` and quad index `base % 4 = 0`, its byte address is 16-byte aligned. -/
theorem shared_quad_aligned (off base : Nat) (hoff : off % 16 = 0) (halign : base % 4 = 0) :
    (off + 4 * base) % 16 = 0 := by
  omega

/-- extract `(regName, mask)` from a warp-butterfly indexed read `r[x ^ m]` (`1 <= m < 32`). -/
def Ex.bflyReadOf (x : String) : Ex → Option (String × Nat)
  | .at a [.seen "^" [.var y, .num m]] | .at a [.seen "^" [.num m, .var y]] =>
      if y == x && 1 ≤ m && m < 32 then some (a, m.toNat) else none
  | _ => none

mutual
def Ex.collectBflyRegs (x : String) : Ex → List String
  | .at a [.seen "^" [.var y, .num m]] | .at a [.seen "^" [.num m, .var y]] =>
      if y == x && 1 ≤ m && m < 32 then [a] else []
  | .at _ i => collectBflyRegss x i
  | .seen _ i => collectBflyRegss x i
  | _ => []
def collectBflyRegss (x : String) : List Ex → List String
  | [] => []
  | e :: l => e.collectBflyRegs x ++ collectBflyRegss x l
end

/-- find read-only 32-bit registers eligible for `__shfl_xor_sync` warp-butterfly lowering inside a
    branch-free loop `each x < N` (where `N % 32 == 0`). -/
def St.bflyRegs (D : Decl) (x : String) (s : St) : List String :=
  let rec go : St → List String
    | .act _ _ i e => collectBflyRegss x i ++ e.collectBflyRegs x
    | .seq a b => go a ++ go b
    | .let _ e a => e.collectBflyRegs x ++ go a
    | .lend _ _ a => go a
    | _ => []
  let writes := s.writes
  let cands := (go s).eraseDups
  cands.filter fun a =>
    let r := D.reg a
    !writes.contains a && (r.type == "int32_t" || r.type == "uint32_t") && r.index.length == 1

/-! ### wave d-a1: paired `4×4` symplectic / block-diagonal `SL(2)×SL(2)` Koopman lifting, modular affine `ASL(2)` & `rungs` fusion -/

def Mat2.zero : Mat2 := ⟨0, 0, 0, 0⟩
def Mat2.add (x y : Mat2) : Mat2 := ⟨x.a + y.a, x.b + y.b, x.c + y.c, x.d + y.d⟩
def Mat2.neg (x : Mat2) : Mat2 := ⟨-x.a, -x.b, -x.c, -x.d⟩

private theorem sl2_add_assoc (x y z : Mat2) : (x.add y).add z = x.add (y.add z) := by
  cases x; cases y; cases z; simp [Mat2.add, Int.add_assoc]

private theorem sl2_add_zero_left (x : Mat2) : Mat2.zero.add x = x := by
  cases x; simp [Mat2.zero, Mat2.add]

private theorem sl2_add_zero_right (x : Mat2) : x.add Mat2.zero = x := by
  cases x; simp [Mat2.zero, Mat2.add]

private theorem sl2_mul_zero_left (x : Mat2) : Mat2.zero.mul x = Mat2.zero := by
  cases x; simp [Mat2.zero, Mat2.mul]

private theorem sl2_mul_zero_right (x : Mat2) : x.mul Mat2.zero = Mat2.zero := by
  cases x; simp [Mat2.zero, Mat2.mul]

private theorem sl2_mul_add_left (x y z : Mat2) : x.mul (y.add z) = (x.mul y).add (x.mul z) := by
  cases x; cases y; cases z
  simp only [Mat2.mul, Mat2.add]
  congr 1 <;> simp only [Int.mul_add] <;> omega

private theorem sl2_add_mul_right (x y z : Mat2) : (x.add y).mul z = (x.mul z).add (y.mul z) := by
  cases x; cases y; cases z
  simp only [Mat2.mul, Mat2.add]
  congr 1 <;> simp only [Int.add_mul] <;> omega

private theorem sl2_add_mod (x y : Mat2) (M : Int) :
    ((x.mod M).add (y.mod M)).mod M = (x.add y).mod M := by
  cases x; cases y
  simp only [Mat2.mod, Mat2.add]
  congr 1 <;> rw [Int.add_emod, Int.emod_emod, Int.emod_emod, ← Int.add_emod]

private theorem sl2_apply_add (m : Mat2) (u v : Int × Int) :
    m.apply (u.1 + v.1, u.2 + v.2) = ((m.apply u).1 + (m.apply v).1, (m.apply u).2 + (m.apply v).2) := by
  cases m; cases u; cases v
  simp only [Mat2.apply]
  ext <;> simp only [Int.mul_add] <;> omega

/-- paired block-diagonal `SL(2, Z) × SL(2, Z)` matrix for independent 2-channel symplectic / Givens / Koopman pairs. -/
structure Mat2Pair where
  m1 : Mat2
  m2 : Mat2
deriving DecidableEq, Repr, Inhabited

def Mat2Pair.id : Mat2Pair := ⟨Mat2.id, Mat2.id⟩
def Mat2Pair.det (p : Mat2Pair) : Int := p.m1.det * p.m2.det
def Mat2Pair.mul (x y : Mat2Pair) : Mat2Pair := ⟨x.m1.mul y.m1, x.m2.mul y.m2⟩
def Mat2Pair.inv (p : Mat2Pair) : Mat2Pair := ⟨p.m1.inv, p.m2.inv⟩
def Mat2Pair.apply (p : Mat2Pair) (v : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  (p.m1.apply v.1, p.m2.apply v.2)

def Mat2Pair.pow (p : Mat2Pair) : Nat → Mat2Pair
  | 0 => Mat2Pair.id
  | n + 1 => p.mul (p.pow n)

def Mat2Pair.mod (p : Mat2Pair) (M : Int) : Mat2Pair := ⟨p.m1.mod M, p.m2.mod M⟩
def Mat2Pair.mulMod (x y : Mat2Pair) (M : Int) : Mat2Pair := ⟨x.m1.mulMod y.m1 M, x.m2.mulMod y.m2 M⟩
def Mat2Pair.powMod (p : Mat2Pair) (n : Nat) (M : Int) : Mat2Pair := ⟨p.m1.powMod n M, p.m2.powMod n M⟩

theorem sl2_pair_pow_eq (p : Mat2Pair) : ∀ n : Nat, p.pow n = ⟨p.m1.pow n, p.m2.pow n⟩
  | 0 => rfl
  | n + 1 => by simp [Mat2Pair.pow, Mat2Pair.mul, Mat2.pow, sl2_pair_pow_eq p n]

/-- modular `O(log K)` paired `SL(2)×SL(2)` exponentiation matches `(p.pow n).mod M` bit-for-bit. -/
theorem sl2_pair_powMod_eq (p : Mat2Pair) (n : Nat) (M : Int) :
    p.powMod n M = (p.pow n).mod M := by
  rw [sl2_pair_pow_eq]
  unfold Mat2Pair.powMod Mat2Pair.mod
  rw [sl2_powMod_eq, sl2_powMod_eq]

/-- unimodular paired `SL(2)×SL(2)` power cancellation: `(P^{-1})^n * P^n = I` for every `n : Nat`. -/
theorem sl2_pair_pow_inv_cancel (p : Mat2Pair) (h1 : p.m1.det = 1) (h2 : p.m2.det = 1) (n : Nat) :
    (p.inv.pow n).mul (p.pow n) = Mat2Pair.id := by
  rw [sl2_pair_pow_eq, sl2_pair_pow_eq]
  unfold Mat2Pair.inv Mat2Pair.mul Mat2Pair.id
  dsimp only
  rw [sl2_pow_inv_cancel p.m1 h1 n, sl2_pow_inv_cancel p.m2 h2 n]

/-- `O(log T)` paired block-diagonal matrix power matches `n`-fold recurrence iteration exactly over `Z^2 × Z^2`. -/
theorem sl2_pair_apply_pow (p : Mat2Pair) : ∀ (n : Nat) (v : (Int × Int) × (Int × Int)),
    (p.pow n).apply v = Nat.repeat p.apply n v
  | 0, v => by simp [Mat2Pair.pow, Mat2Pair.id, Mat2Pair.apply, Mat2.id, Mat2.apply, Nat.repeat]
  | n + 1, v => by
      simp only [Mat2Pair.pow, Mat2Pair.apply, Mat2Pair.mul, Nat.repeat]
      rw [sl2_apply_mul, sl2_apply_mul]
      have ih := sl2_pair_apply_pow p n v
      simp only [Mat2Pair.apply] at ih
      have h1 := congrArg Prod.fst ih
      have h2 := congrArg Prod.snd ih
      dsimp only at h1 h2
      rw [h1, h2]

/-- unimodular 2-channel modular affine step `v ↦ m · v + (da, db)` (`SL(2, Z) ⋉ Z^2`). -/
structure Aff2 where
  m : Mat2
  da : Int := 0
  db : Int := 0
deriving DecidableEq, Repr, Inhabited

def Aff2.id : Aff2 := ⟨Mat2.id, 0, 0⟩

def Aff2.comp (x y : Aff2) : Aff2 :=
  let t := x.m.apply (y.da, y.db)
  ⟨x.m.mul y.m, t.1 + x.da, t.2 + x.db⟩

def Aff2.inv (x : Aff2) : Aff2 :=
  let mi := x.m.inv
  let t := mi.apply (x.da, x.db)
  ⟨mi, -t.1, -t.2⟩

def Aff2.apply (x : Aff2) (v : Int × Int) : Int × Int :=
  let r := x.m.apply v
  (r.1 + x.da, r.2 + x.db)

def Aff2.pow (x : Aff2) : Nat → Aff2
  | 0 => Aff2.id
  | n + 1 => x.comp (x.pow n)

def Aff2.mod (x : Aff2) (M : Int) : Aff2 :=
  ⟨x.m.mod M, x.da % M, x.db % M⟩

def Aff2.compMod (x y : Aff2) (M : Int) : Aff2 :=
  (x.comp y).mod M

def Aff2.powModGo (acc base : Aff2) (M : Int) : Nat → Aff2
  | 0 => acc.mod M
  | n + 1 =>
      let k := n + 1
      let acc' := if k % 2 == 1 then acc.compMod base M else acc
      Aff2.powModGo acc' (base.compMod base M) M (k / 2)
termination_by n => n

def Aff2.powMod (x : Aff2) (n : Nat) (M : Int) : Aff2 :=
  Aff2.powModGo Aff2.id (x.mod M) M n

private theorem aff2_mod_mod (x : Aff2) (M : Int) : (x.mod M).mod M = x.mod M := by
  cases x; simp [Aff2.mod, sl2_mod_mod]

private theorem aff2_comp_id_left (x : Aff2) : Aff2.id.comp x = x := by
  cases x; simp only [Aff2.id, Aff2.comp, sl2_mul_id_left]; simp [Mat2.id, Mat2.apply]

private theorem aff2_comp_id_right (x : Aff2) : x.comp Aff2.id = x := by
  cases x; simp [Aff2.id, Aff2.comp, Mat2.apply, sl2_mul_id_right]

theorem aff2_comp_assoc (x y z : Aff2) : (x.comp y).comp z = x.comp (y.comp z) := by
  unfold Aff2.comp
  dsimp only
  have ha := sl2_apply_add x.m (y.m.apply (z.da, z.db)) (y.da, y.db)
  have hm := sl2_apply_mul x.m y.m (z.da, z.db)
  rw [hm, ha]
  congr 1
  · exact sl2_mul_assoc x.m y.m z.m
  · dsimp only; omega
  · dsimp only; omega

theorem aff2_inv_left (x : Aff2) (hdet : x.m.det = 1) : x.inv.comp x = Aff2.id := by
  unfold Aff2.inv Aff2.comp Aff2.id
  dsimp only
  congr 1
  · exact sl2_inv_left x.m hdet
  · omega
  · omega

private theorem aff2_pow_add (x : Aff2) : ∀ a b : Nat, x.pow (a + b) = (x.pow a).comp (x.pow b)
  | 0, b => by simp [Aff2.pow, aff2_comp_id_left]
  | a + 1, b => by
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h, Aff2.pow, Aff2.pow, aff2_pow_add x a b, aff2_comp_assoc]

private theorem aff2_pow_sq (x : Aff2) : ∀ k : Nat, (x.comp x).pow k = x.pow (2 * k)
  | 0 => rfl
  | k + 1 => by
      have h : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [Aff2.pow, aff2_pow_sq x k, h, Aff2.pow, Aff2.pow, aff2_comp_assoc]

private theorem emod_lin2_add (a x b y c M : Int) :
    ((a % M) * (x % M) + (b % M) * (y % M) + c % M) % M = (a * x + b * y + c) % M := by
  rw [Int.add_emod _ (c % M), Int.emod_emod, emod_lin2, ← Int.add_emod]

private theorem aff2_comp_mod (x y : Aff2) (M : Int) :
    ((x.mod M).comp (y.mod M)).mod M = (x.comp y).mod M := by
  cases x with | mk xm xda xdb =>
  cases y with | mk ym yda ydb =>
  simp only [Aff2.mod, Aff2.comp]
  congr 1
  · exact sl2_mul_mod xm ym M
  · cases xm; simp only [Mat2.mod, Mat2.apply]; exact emod_lin2_add _ _ _ _ _ M
  · cases xm; simp only [Mat2.mod, Mat2.apply]; exact emod_lin2_add _ _ _ _ _ M

private theorem aff2_compMod_eq (x y : Aff2) (M : Int) :
    (x.mod M).compMod (y.mod M) M = (x.comp y).mod M :=
  aff2_comp_mod x y M

private theorem aff2_powModGo_eq (M : Int) : ∀ (n : Nat) (acc base : Aff2),
    Aff2.powModGo (acc.mod M) (base.mod M) M n = (acc.comp (base.pow n)).mod M := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base
    cases n with
    | zero => simp [Aff2.powModGo, Aff2.pow, aff2_comp_id_right, aff2_mod_mod]
    | succ m =>
      unfold Aff2.powModGo
      dsimp only
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [aff2_compMod_eq base base M]
      by_cases hodd : (m + 1) % 2 = 1
      · have hb : ((m + 1) % 2 == 1) = true := by simp [hodd]
        have hpow : base.pow (m + 1) = base.comp (base.pow (2 * ((m + 1) / 2))) := by
          have hq : base.pow (m + 1) = base.pow ((2 * ((m + 1) / 2)) + 1) := congrArg base.pow (by omega)
          rw [hq, Aff2.pow]
        simp only [hb, ite_true]
        rw [aff2_compMod_eq acc base M, ih ((m + 1) / 2) hlt (acc.comp base) (base.comp base),
            aff2_pow_sq, aff2_comp_assoc, ← hpow]
      · have hb : ((m + 1) % 2 == 1) = false := by simp [hodd]
        have hpow : base.pow (m + 1) = base.pow (2 * ((m + 1) / 2)) := by
          congr 1; omega
        simp only [hb, Bool.false_eq_true, ite_false]
        rw [ih ((m + 1) / 2) hlt acc (base.comp base), aff2_pow_sq, ← hpow]

/-- modular `O(log K)` `Aff2.powMod` matches `(x.pow n).mod M` bit-for-bit for all `n : Nat` and modulus `M`. -/
theorem aff2_powMod_eq (x : Aff2) (n : Nat) (M : Int) :
    x.powMod n M = (x.pow n).mod M := by
  unfold Aff2.powMod
  have h := aff2_powModGo_eq M n Aff2.id x
  rw [aff2_comp_id_left] at h
  cases n with
  | zero => simp only [Aff2.powModGo, Aff2.pow]
  | succ k =>
      have hrest : ∀ (j : Nat) (b : Aff2),
          Aff2.powModGo Aff2.id (b.mod M) M j = Aff2.powModGo (Aff2.id.mod M) (b.mod M) M j := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ihj =>
          intro b
          cases j with
          | zero => simp [Aff2.powModGo, aff2_mod_mod]
          | succ r =>
            unfold Aff2.powModGo
            dsimp only
            have hlt' : (r + 1) / 2 < r + 1 := Nat.div_lt_self (Nat.succ_pos r) (by decide)
            rw [aff2_compMod_eq b b M]
            by_cases ho : (r + 1) % 2 = 1
            · have hbo : ((r + 1) % 2 == 1) = true := by simp [ho]
              simp only [hbo, ite_true]
              have h1 : Aff2.id.compMod (b.mod M) M = (Aff2.id.mod M).compMod (b.mod M) M := by
                unfold Aff2.compMod
                rw [aff2_comp_id_left, aff2_mod_mod, aff2_comp_mod, aff2_comp_id_left]
              rw [h1]
            · have hbo : ((r + 1) % 2 == 1) = false := by simp [ho]
              simp only [hbo, Bool.false_eq_true, ite_false]
              exact ihj ((r + 1) / 2) hlt' (b.comp b)
      rw [hrest (k + 1) x, h]

/-- unimodular affine power cancellation: `(A^{-1})^n ∘ A^n = id` for every `n : Nat`. -/
theorem aff2_pow_inv_cancel (x : Aff2) (hdet : x.m.det = 1) : ∀ n : Nat,
    (x.inv.pow n).comp (x.pow n) = Aff2.id
  | 0 => by simp [Aff2.pow, aff2_comp_id_left]
  | n + 1 => by
      have hcomm : x.inv.pow (n + 1) = (x.inv.pow n).comp x.inv := by
        rw [aff2_pow_add x.inv n 1]
        simp [Aff2.pow, aff2_comp_id_right]
      rw [hcomm, Aff2.pow, aff2_comp_assoc, ← aff2_comp_assoc x.inv x, aff2_inv_left x hdet,
          aff2_comp_id_left, aff2_pow_inv_cancel x hdet n]

/-- 4x4 integer matrix in 2x2 block form `[[tl, tr], [bl, br]]` for coupled symplectic / Koopman lifting. -/
structure Mat4 where
  tl : Mat2
  tr : Mat2
  bl : Mat2
  br : Mat2
deriving DecidableEq, Repr, Inhabited

def Mat4.id : Mat4 := ⟨Mat2.id, Mat2.zero, Mat2.zero, Mat2.id⟩
def Mat4.blockDiag (p : Mat2Pair) : Mat4 := ⟨p.m1, Mat2.zero, Mat2.zero, p.m2⟩
def Mat4.isBlockDiag (m : Mat4) : Bool := m.tr == Mat2.zero && m.bl == Mat2.zero

def Mat4.mul (x y : Mat4) : Mat4 :=
  ⟨(x.tl.mul y.tl).add (x.tr.mul y.bl), (x.tl.mul y.tr).add (x.tr.mul y.br),
   (x.bl.mul y.tl).add (x.br.mul y.bl), (x.bl.mul y.tr).add (x.br.mul y.br)⟩

def Mat4.apply (m : Mat4) (v : (Int × Int) × (Int × Int)) : (Int × Int) × (Int × Int) :=
  let a1 := m.tl.apply v.1; let a2 := m.tr.apply v.2
  let b1 := m.bl.apply v.1; let b2 := m.br.apply v.2
  ((a1.1 + a2.1, a1.2 + a2.2), (b1.1 + b2.1, b1.2 + b2.2))

def Mat4.mod (m : Mat4) (M : Int) : Mat4 :=
  ⟨m.tl.mod M, m.tr.mod M, m.bl.mod M, m.br.mod M⟩

def Mat4.mulMod (x y : Mat4) (M : Int) : Mat4 :=
  (x.mul y).mod M

def Mat4.pow (m : Mat4) : Nat → Mat4
  | 0 => Mat4.id
  | n + 1 => m.mul (m.pow n)

def Mat4.powModGo (acc base : Mat4) (M : Int) : Nat → Mat4
  | 0 => acc.mod M
  | n + 1 =>
      let k := n + 1
      let acc' := if k % 2 == 1 then acc.mulMod base M else acc
      Mat4.powModGo acc' (base.mulMod base M) M (k / 2)
termination_by n => n

def Mat4.powMod (m : Mat4) (n : Nat) (M : Int) : Mat4 :=
  Mat4.powModGo Mat4.id (m.mod M) M n

private theorem sl2_add_comm (x y : Mat2) : x.add y = y.add x := by
  cases x; cases y; simp [Mat2.add, Int.add_comm]

theorem mat4_mul_assoc (x y z : Mat4) : (x.mul y).mul z = x.mul (y.mul z) := by
  unfold Mat4.mul
  dsimp only
  congr 1 <;>
    simp only [sl2_add_mul_right, sl2_mul_add_left, sl2_mul_assoc]
  · rw [sl2_add_assoc, sl2_add_assoc]; congr 1
    rw [← sl2_add_assoc, sl2_add_comm (x.tr.mul (y.bl.mul z.tl)), sl2_add_assoc]
  · rw [sl2_add_assoc, sl2_add_assoc]; congr 1
    rw [← sl2_add_assoc, sl2_add_comm (x.tr.mul (y.bl.mul z.tr)), sl2_add_assoc]
  · rw [sl2_add_assoc, sl2_add_assoc]; congr 1
    rw [← sl2_add_assoc, sl2_add_comm (x.br.mul (y.bl.mul z.tl)), sl2_add_assoc]
  · rw [sl2_add_assoc, sl2_add_assoc]; congr 1
    rw [← sl2_add_assoc, sl2_add_comm (x.br.mul (y.bl.mul z.tr)), sl2_add_assoc]

private theorem mat4_mul_id_left (x : Mat4) : Mat4.id.mul x = x := by
  cases x
  simp [Mat4.id, Mat4.mul, sl2_mul_id_left, sl2_mul_zero_left, sl2_add_zero_left, sl2_add_zero_right]

private theorem mat4_mul_id_right (x : Mat4) : x.mul Mat4.id = x := by
  cases x
  simp [Mat4.id, Mat4.mul, sl2_mul_id_right, sl2_mul_zero_right, sl2_add_zero_left, sl2_add_zero_right]

private theorem mat4_mod_mod (m : Mat4) (M : Int) : (m.mod M).mod M = m.mod M := by
  cases m; simp [Mat4.mod, sl2_mod_mod]

private theorem mat4_pow_add (m : Mat4) : ∀ a b : Nat, m.pow (a + b) = (m.pow a).mul (m.pow b)
  | 0, b => by simp [Mat4.pow, mat4_mul_id_left]
  | a + 1, b => by
      have h : a + 1 + b = (a + b) + 1 := by omega
      rw [h, Mat4.pow, Mat4.pow, mat4_pow_add m a b, mat4_mul_assoc]

private theorem mat4_pow_sq (m : Mat4) : ∀ k : Nat, (m.mul m).pow k = m.pow (2 * k)
  | 0 => rfl
  | k + 1 => by
      have h : 2 * (k + 1) = 2 * k + 1 + 1 := by omega
      rw [Mat4.pow, mat4_pow_sq m k, h, Mat4.pow, Mat4.pow, mat4_mul_assoc]

private theorem sl2_add_mul_mod (a b c d : Mat2) (M : Int) :
    (((a.mod M).mul (b.mod M)).add ((c.mod M).mul (d.mod M))).mod M = ((a.mul b).add (c.mul d)).mod M := by
  rw [← sl2_add_mod, sl2_mul_mod, sl2_mul_mod, sl2_add_mod]

private theorem mat4_mul_mod (x y : Mat4) (M : Int) :
    ((x.mod M).mul (y.mod M)).mod M = (x.mul y).mod M := by
  cases x; cases y
  simp only [Mat4.mod, Mat4.mul]
  congr 1 <;> exact sl2_add_mul_mod _ _ _ _ M

private theorem mat4_mulMod_eq (x y : Mat4) (M : Int) :
    (x.mod M).mulMod (y.mod M) M = (x.mul y).mod M :=
  mat4_mul_mod x y M

private theorem mat4_powModGo_eq (M : Int) : ∀ (n : Nat) (acc base : Mat4),
    Mat4.powModGo (acc.mod M) (base.mod M) M n = (acc.mul (base.pow n)).mod M := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro acc base
    cases n with
    | zero => simp [Mat4.powModGo, Mat4.pow, mat4_mul_id_right, mat4_mod_mod]
    | succ m =>
      unfold Mat4.powModGo
      dsimp only
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [mat4_mulMod_eq base base M]
      by_cases hodd : (m + 1) % 2 = 1
      · have hb : ((m + 1) % 2 == 1) = true := by simp [hodd]
        have hpow : base.pow (m + 1) = base.mul (base.pow (2 * ((m + 1) / 2))) := by
          have hq : base.pow (m + 1) = base.pow ((2 * ((m + 1) / 2)) + 1) := congrArg base.pow (by omega)
          rw [hq, Mat4.pow]
        simp only [hb, ite_true]
        rw [mat4_mulMod_eq acc base M, ih ((m + 1) / 2) hlt (acc.mul base) (base.mul base),
            mat4_pow_sq, mat4_mul_assoc, ← hpow]
      · have hb : ((m + 1) % 2 == 1) = false := by simp [hodd]
        have hpow : base.pow (m + 1) = base.pow (2 * ((m + 1) / 2)) := by
          congr 1; omega
        simp only [hb, Bool.false_eq_true, ite_false]
        rw [ih ((m + 1) / 2) hlt acc (base.mul base), mat4_pow_sq, ← hpow]

/-- modular `O(log K)` `Mat4.powMod` matches `(m.pow n).mod M` bit-for-bit for every `n : Nat` and modulus `M`. -/
theorem mat4_powMod_eq (m : Mat4) (n : Nat) (M : Int) :
    m.powMod n M = (m.pow n).mod M := by
  unfold Mat4.powMod
  have h := mat4_powModGo_eq M n Mat4.id m
  rw [mat4_mul_id_left] at h
  cases n with
  | zero => simp only [Mat4.powModGo, Mat4.pow]
  | succ k =>
      have hrest : ∀ (j : Nat) (b : Mat4),
          Mat4.powModGo Mat4.id (b.mod M) M j = Mat4.powModGo (Mat4.id.mod M) (b.mod M) M j := by
        intro j
        induction j using Nat.strongRecOn with
        | ind j ihj =>
          intro b
          cases j with
          | zero => simp [Mat4.powModGo, mat4_mod_mod]
          | succ r =>
            unfold Mat4.powModGo
            dsimp only
            have hlt' : (r + 1) / 2 < r + 1 := Nat.div_lt_self (Nat.succ_pos r) (by decide)
            rw [mat4_mulMod_eq b b M]
            by_cases ho : (r + 1) % 2 = 1
            · have hbo : ((r + 1) % 2 == 1) = true := by simp [ho]
              simp only [hbo, ite_true]
              have h1 : Mat4.id.mulMod (b.mod M) M = (Mat4.id.mod M).mulMod (b.mod M) M := by
                unfold Mat4.mulMod
                rw [mat4_mul_id_left, mat4_mod_mod, mat4_mul_mod, mat4_mul_id_left]
              rw [h1]
            · have hbo : ((r + 1) % 2 == 1) = false := by simp [ho]
              simp only [hbo, Bool.false_eq_true, ite_false]
              exact ihj ((r + 1) / 2) hlt' (b.mul b)
      rw [hrest (k + 1) m, h]

/-- general 4x4 unimodular/symplectic power cancellation: `(inv^n) * (m^n) = I` whenever `inv * m = I`. -/
theorem mat4_pow_inv_cancel (m inv : Mat4) (hinv : inv.mul m = Mat4.id) : ∀ n : Nat,
    (inv.pow n).mul (m.pow n) = Mat4.id
  | 0 => by simp [Mat4.pow, mat4_mul_id_left]
  | n + 1 => by
      have hcomm : inv.pow (n + 1) = (inv.pow n).mul inv := by
        rw [mat4_pow_add inv n 1]
        simp [Mat4.pow, mat4_mul_id_right]
      rw [hcomm, Mat4.pow, mat4_mul_assoc, ← mat4_mul_assoc inv m, hinv,
          mat4_mul_id_left, mat4_pow_inv_cancel m inv hinv n]

/-- 4-channel modular affine step `v ↦ m · v + (d0, d1, d2, d3)` over `Z^4`. -/
structure Aff4 where
  m : Mat4
  d0 : Int := 0
  d1 : Int := 0
  d2 : Int := 0
  d3 : Int := 0
deriving DecidableEq, Repr, Inhabited

def Aff4.id : Aff4 := ⟨Mat4.id, 0, 0, 0, 0⟩

def Aff4.comp (x y : Aff4) : Aff4 :=
  let ((t0, t1), (t2, t3)) := x.m.apply ((y.d0, y.d1), (y.d2, y.d3))
  ⟨x.m.mul y.m, t0 + x.d0, t1 + x.d1, t2 + x.d2, t3 + x.d3⟩

def Aff4.mod (x : Aff4) (M : Int) : Aff4 :=
  ⟨x.m.mod M, x.d0 % M, x.d1 % M, x.d2 % M, x.d3 % M⟩

def Aff4.compMod (x y : Aff4) (M : Int) : Aff4 :=
  (x.comp y).mod M

def Aff4.powModGo (acc base : Aff4) (M : Int) : Nat → Aff4
  | 0 => acc.mod M
  | n + 1 =>
      let k := n + 1
      let acc' := if k % 2 == 1 then acc.compMod base M else acc
      Aff4.powModGo acc' (base.compMod base M) M (k / 2)
termination_by n => n

def Aff4.powMod (x : Aff4) (n : Nat) (M : Int) : Aff4 :=
  Aff4.powModGo Aff4.id (x.mod M) M n

/-- recognized unimodular `SL(2)` / affine `ASL(2)` / paired `SL(2)×SL(2)` / coupled `4×4` symplectic Koopman block. -/
inductive Sl2Block where
  | single  (a : String) (i : List Ex) (b : String) (j : List Ex) (aff : Aff2)
  | pair    (a1 : String) (i1 : List Ex) (b1 : String) (j1 : List Ex) (aff1 : Aff2)
            (a2 : String) (i2 : List Ex) (b2 : String) (j2 : List Ex) (aff2 : Aff2)
  | coupled (s0 s1 s2 s3 : String × List Ex) (aff : Aff4)
deriving Repr

private def isWholeSl2Reg (r : Reg) : Bool :=
  (r.type == "int32_t" || r.type == "uint32_t" || r.type == "int64_t" || r.type == "uint64_t") &&
  (r.ring.m == 2 ^ 32 || r.ring.m == 2 ^ 64)

private def slotEq (s1 s2 : String × List Ex) : Bool :=
  s1.1 == s2.1 && exListEqSyn s1.2 s2.2

private def slotDisjoint (s1 s2 : String × List Ex) : Bool :=
  s1.1 != s2.1 || differ s1.2 s2.2

/-- parse a pure modular affine linear combination `sum_p c_p * slots[p] + kconst` (excluding `dst`),
    supporting `+`, `-`, `*`, `mull`, `addl`, `subl`, unsigned `<<`, and `shll`, while strictly refusing
    nonlinear ops (`>>`, `shrl`, register*register, bitwise, etc.). -/
private def parseAffEx (slots : List (String × List Ex)) (dst : Nat) (allowShift is64 : Bool) :
    Ex → Option (List Int × Int)
  | .num k => some (List.replicate slots.length 0, k)
  | .at b j =>
      let rec findIdx (idx : Nat) : List (String × List Ex) → Option Nat
        | [] => none
        | s :: rest => if b == s.1 && exListEqSyn j s.2 then some idx else findIdx (idx + 1) rest
      match findIdx 0 slots with
      | some p =>
          if p == dst then none
          else some ((List.range slots.length).map (fun q => if q == p then (1 : Int) else 0), 0)
      | none => none
  | .seen "-" [x] =>
      (parseAffEx slots dst allowShift is64 x).map fun (cs, k) => (cs.map (-·), -k)
  | .seen "+" [x, y] =>
      (parseAffEx slots dst allowShift is64 x).bind fun (cs1, k1) =>
      (parseAffEx slots dst allowShift is64 y).map fun (cs2, k2) =>
        ((cs1.zip cs2).map (fun (u, v) => u + v), k1 + k2)
  | .seen "addl" [x, y] =>
      if !is64 then none
      else
        (parseAffEx slots dst allowShift is64 x).bind fun (cs1, k1) =>
        (parseAffEx slots dst allowShift is64 y).map fun (cs2, k2) =>
          ((cs1.zip cs2).map (fun (u, v) => u + v), k1 + k2)
  | .seen "-" [x, y] =>
      (parseAffEx slots dst allowShift is64 x).bind fun (cs1, k1) =>
      (parseAffEx slots dst allowShift is64 y).map fun (cs2, k2) =>
        ((cs1.zip cs2).map (fun (u, v) => u - v), k1 - k2)
  | .seen "subl" [x, y] =>
      if !is64 then none
      else
        (parseAffEx slots dst allowShift is64 x).bind fun (cs1, k1) =>
        (parseAffEx slots dst allowShift is64 y).map fun (cs2, k2) =>
          ((cs1.zip cs2).map (fun (u, v) => u - v), k1 - k2)
  | .seen "*" [.num c, x] | .seen "*" [x, .num c] =>
      (parseAffEx slots dst allowShift is64 x).map fun (cs, k) => (cs.map (· * c), k * c)
  | .seen "mull" [.num c, x] | .seen "mull" [x, .num c] =>
      if !is64 then none
      else (parseAffEx slots dst allowShift is64 x).map fun (cs, k) => (cs.map (· * c), k * c)
  | .seen "<<" [x, .num s] =>
      let maxS : Int := if is64 then 62 else 30
      if allowShift && 0 ≤ s && s ≤ maxS then
        let factor : Int := (2 ^ s.toNat : Int)
        (parseAffEx slots dst allowShift is64 x).map fun (cs, k) => (cs.map (· * factor), k * factor)
      else none
  | .seen "shll" [x, .num s] =>
      if is64 && 0 ≤ s && s ≤ 62 then
        let factor : Int := (2 ^ s.toNat : Int)
        (parseAffEx slots dst allowShift is64 x).map fun (cs, k) => (cs.map (· * factor), k * factor)
      else none
  | _ => none

/-- fold a list of `.act .add/.sub` statements on two slots `(s0, s1)` into a certified unimodular `Aff2`. -/
private def foldAff2 (D : Decl) (s0 s1 : String × List Ex) (sts : List St) : Option Aff2 :=
  let r0 := D.reg s0.1; let r1 := D.reg s1.1
  if !(r0.ring == r1.ring && r0.type == r1.type && isWholeSl2Reg r0) then none
  else
    let allowShift := r0.ring.lo == 0
    let is64 := r0.ring.m == 2 ^ 64
    let res := sts.foldl (fun acc st =>
      acc.bind fun cur =>
        match st with
        | .act o reg idx e =>
            if o != .add && o != .sub then none
            else
              let sgn : Int := if o == .add then 1 else -1
              if slotEq (reg, idx) s0 then
                (parseAffEx [s0, s1] 0 allowShift is64 e).bind fun (cs, kc) =>
                  match cs with
                  | [_, k1] =>
                      let step : Aff2 := ⟨⟨1, sgn * k1, 0, 1⟩, sgn * kc, 0⟩
                      some (step.comp cur)
                  | _ => none
              else if slotEq (reg, idx) s1 then
                (parseAffEx [s0, s1] 1 allowShift is64 e).bind fun (cs, kc) =>
                  match cs with
                  | [k0, _] =>
                      let step : Aff2 := ⟨⟨1, 0, sgn * k0, 1⟩, 0, sgn * kc⟩
                      some (step.comp cur)
                  | _ => none
              else none
        | _ => none) (some Aff2.id)
    match res with
    | some aff => if aff.m.det == 1 && aff != Aff2.id then some aff else none
    | none => none

/-- construct the elementary 4x4 shear matrix & affine offset `s_dst += sum_{q != dst} c_q * s_q + kc`. -/
private def elemAff4 (dst : Nat) (c0 c1 c2 c3 kc : Int) : Aff4 :=
  match dst with
  | 0 => ⟨⟨⟨1, c1, 0, 1⟩, ⟨c2, c3, 0, 0⟩, Mat2.zero, Mat2.id⟩, kc, 0, 0, 0⟩
  | 1 => ⟨⟨⟨1, 0, c0, 1⟩, ⟨0, 0, c2, c3⟩, Mat2.zero, Mat2.id⟩, 0, kc, 0, 0⟩
  | 2 => ⟨⟨Mat2.id, Mat2.zero, ⟨c0, c1, 0, 0⟩, ⟨1, c3, 0, 1⟩⟩, 0, 0, kc, 0⟩
  | _ => ⟨⟨Mat2.id, Mat2.zero, ⟨0, 0, c0, c1⟩, ⟨1, 0, c2, 1⟩⟩, 0, 0, 0, kc⟩

/-- fold a coupled 4-slot reversible shear sequence into a certified unimodular `Aff4` (`inv * fwd = I`). -/
private def foldAff4 (D : Decl) (s0 s1 s2 s3 : String × List Ex) (sts : List St) : Option Aff4 :=
  let r0 := D.reg s0.1; let r1 := D.reg s1.1; let r2 := D.reg s2.1; let r3 := D.reg s3.1
  if !(r0.ring == r1.ring && r0.ring == r2.ring && r0.ring == r3.ring &&
       r0.type == r1.type && r0.type == r2.type && r0.type == r3.type && isWholeSl2Reg r0) then none
  else
    let allowShift := r0.ring.lo == 0
    let is64 := r0.ring.m == 2 ^ 64
    let slots := [s0, s1, s2, s3]
    let res := sts.foldl (fun acc st =>
      acc.bind fun (fwd, inv) =>
        match st with
        | .act o reg idx e =>
            if o != .add && o != .sub then none
            else
              let sgn : Int := if o == .add then 1 else -1
              let dstOpt : Option Nat :=
                if slotEq (reg, idx) s0 then some 0
                else if slotEq (reg, idx) s1 then some 1
                else if slotEq (reg, idx) s2 then some 2
                else if slotEq (reg, idx) s3 then some 3
                else none
              dstOpt.bind fun dst =>
                (parseAffEx slots dst allowShift is64 e).bind fun (cs, kc) =>
                  match cs with
                  | [c0, c1, c2, c3] =>
                      let ef := elemAff4 dst (sgn * c0) (sgn * c1) (sgn * c2) (sgn * c3) (sgn * kc)
                      let eb := elemAff4 dst (-sgn * c0) (-sgn * c1) (-sgn * c2) (-sgn * c3) (-sgn * kc)
                      some (ef.comp fwd, inv.comp eb)
                  | _ => none
        | _ => none) (some (Aff4.id, Aff4.id))
    match res with
    | some (fwd, inv) =>
        if inv.m.mul fwd.m == Mat4.id && fwd.m.mul inv.m == Mat4.id && fwd != Aff4.id then some fwd
        else none
    | none => none

/-- recognize a 2-channel `SL(2)` / affine `ASL(2)`, paired block-diagonal `SL(2)×SL(2)` (sequential or interleaved),
    or coupled `4×4` symplectic Koopman shear sequence. -/
def St.sl2BlockStep (D : Decl) (s : St) : Option Sl2Block :=
  let flat := s.flat
  if flat.length < 2 then none
  else
    let rec collectSlots (l : List St) (acc : List (String × List Ex)) : Option (List (String × List Ex)) :=
      match l with
      | [] => some acc
      | .act o a i _ :: rest =>
          if o != .add && o != .sub then none
          else if acc.any (slotEq (a, i)) then collectSlots rest acc
          else if acc.length ≥ 4 then none
          else if acc.all (slotDisjoint (a, i)) then collectSlots rest (acc ++ [(a, i)])
          else none
      | _ => none
    match collectSlots flat [] with
    | some [s0, s1] =>
        (foldAff2 D s0 s1 flat).map fun aff => .single s0.1 s0.2 s1.1 s1.2 aff
    | some [s0, s1, s2, s3] =>
        let tryPairing (p0 p1 q0 q1 : String × List Ex) : Option Sl2Block :=
          let sts1 := flat.filter fun st => match st with | .act _ a i _ => slotEq (a, i) p0 || slotEq (a, i) p1 | _ => false
          let sts2 := flat.filter fun st => match st with | .act _ a i _ => slotEq (a, i) q0 || slotEq (a, i) q1 | _ => false
          if sts1.length < 2 || sts2.length < 2 then none
          else
            (foldAff2 D p0 p1 sts1).bind fun aff1 =>
            (foldAff2 D q0 q1 sts2).map fun aff2 =>
              .pair p0.1 p0.2 p1.1 p1.2 aff1 q0.1 q0.2 q1.1 q1.2 aff2
        (tryPairing s0 s1 s2 s3).orElse fun _ =>
        (tryPairing s0 s2 s1 s3).orElse fun _ =>
        (tryPairing s0 s3 s1 s2).orElse fun _ =>
          (foldAff4 D s0 s1 s2 s3 flat).map fun aff4 => .coupled s0 s1 s2 s3 aff4
    | _ => none

/-- recognize a loop-invariant `SL(2)` / `ASL(2)` / paired `SL(2)×SL(2)` / coupled `4×4` symplectic Koopman loop
    `each x < n { body }` eligible for `O(1)` compile-time or `O(log K)` runtime binary matrix exponentiation. -/
def St.sl2BlockLoopInfo (D : Decl) (x : String) (n : Ex) (body : St) : Option Sl2Block :=
  match body.sl2BlockStep D with
  | none => none
  | some blk =>
      let slots : List (String × List Ex) :=
        match blk with
        | .single a i b j _ => [(a, i), (b, j)]
        | .pair a1 i1 b1 j1 _ a2 i2 b2 j2 _ => [(a1, i1), (b1, j1), (a2, i2), (b2, j2)]
        | .coupled s0 s1 s2 s3 _ => [s0, s1, s2, s3]
      let regs := slots.map (·.1)
      let okSlots := slots.all fun (_, idx) =>
        !(namess idx).contains x && regs.all fun r => !(readss idx).contains r
      let okN := regs.all fun r => !n.reads.contains r
      if okSlots && okN then some blk else none

/-- positive control: `St.sl2BlockLoopInfo` recognizes an interleaved paired `4×4` symplectic/Givens/Koopman
    `SL(2)×SL(2)` loop (including shift-shear & Q10-style modular affine offset) at `K = 1024`,
    and `Mat2Pair.powMod` cancels identically with `Mat2Pair.inv` mod `2^64`. -/
theorem sl2_block_recognizes_koopman :
    let D : Decl := [
      ⟨"x1", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->x1[$i]"⟩,
      ⟨"x2", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->x2[$i]"⟩,
      ⟨"y1", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->y1[$i]"⟩,
      ⟨"y2", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->y2[$i]"⟩
    ]
    let body : St :=
      .seq (.act .add "x1" [.var "i"] (.seen "+" [.seen "*" [.num 312, .at "x2" [.var "i"]], .num 7]))
      (.seq (.act .add "y1" [.var "i"] (.seen "<<" [.at "y2" [.var "i"], .num 2]))
      (.seq (.act .sub "x2" [.var "i"] (.seen "*" [.num 571, .at "x1" [.var "i"]]))
            (.act .add "y2" [.var "i"] (.at "y1" [.var "i"]))))
    let m1 : Mat2 := ⟨1, 312, -571, -178151⟩
    let m2 : Mat2 := ⟨1, 4, 1, 5⟩
    let aff1 : Aff2 := ⟨m1, 7, -3997⟩
    let aff2 : Aff2 := ⟨m2, 0, 0⟩
    let p : Mat2Pair := ⟨m1, m2⟩
    body.sl2BlockLoopInfo D "t" (.num 1024) =
      some (.pair "x1" [.var "i"] "x2" [.var "i"] aff1 "y1" [.var "i"] "y2" [.var "i"] aff2) ∧
    (p.inv.powMod 1024 (2 ^ 64)).mulMod (p.powMod 1024 (2 ^ 64)) (2 ^ 64) = Mat2Pair.id := by
  refine ⟨rfl, ?_⟩
  have h1 : (⟨1, 312, -571, -178151⟩ : Mat2).det = 1 := by decide
  have h2 : (⟨1, 4, 1, 5⟩ : Mat2).det = 1 := by decide
  unfold Mat2Pair.mulMod Mat2Pair.powMod Mat2Pair.inv Mat2Pair.id
  dsimp only
  rw [sl2_powMod_eq, sl2_powMod_eq, sl2_powMod_eq, sl2_powMod_eq,
      sl2_mulMod_eq, sl2_mulMod_eq,
      sl2_pow_inv_cancel _ h1 1024, sl2_pow_inv_cancel _ h2 1024]
  decide

/-- positive control: `St.sl2BlockLoopInfo` recognizes a coupled `4×4` symplectic Koopman block
    where `(y1, y2)` receives a cross-channel shear from `(x1, x2)`. -/
theorem sl2_block_recognizes_coupled4 :
    let D : Decl := [
      ⟨"x1", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->x1[$i]"⟩,
      ⟨"x2", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->x2[$i]"⟩,
      ⟨"y1", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->y1[$i]"⟩,
      ⟨"y2", ⟨0, 2^64⟩, ["i"], none, "uint64_t", "w->y2[$i]"⟩
    ]
    let body : St :=
      .seq (.act .add "x1" [.var "i"] (.at "x2" [.var "i"]))
      (.seq (.act .add "x2" [.var "i"] (.at "x1" [.var "i"]))
      (.seq (.act .add "y1" [.var "i"] (.seen "+" [.at "y2" [.var "i"], .at "x1" [.var "i"]]))
            (.act .add "y2" [.var "i"] (.at "y1" [.var "i"]))))
    (body.sl2BlockLoopInfo D "t" (.num 1024)).isSome = true := by
  decide

/-- negative control: `St.sl2BlockLoopInfo` strictly refuses nonlinear right-shift (`>>`, `shrl`) Givens steps. -/
theorem sl2_block_refuses_nonlinear :
    let D : Decl := [
      ⟨"a", ⟨-2^63, 2^64⟩, ["i"], none, "int64_t", "w->a[$i]"⟩,
      ⟨"b", ⟨-2^63, 2^64⟩, ["i"], none, "int64_t", "w->b[$i]"⟩
    ]
    let body : St :=
      .seq (.act .add "a" [.var "i"] (.seen ">>" [.seen "*" [.at "b" [.var "i"], .num 312], .num 10]))
           (.act .sub "b" [.var "i"] (.seen ">>" [.seen "*" [.at "a" [.var "i"], .num 571], .num 10]))
    body.sl2BlockLoopInfo D "t" (.num 16) = none := by
  decide

/-! ### wave d-a1: `rungs` `O(log Δt)` linear-shift jump fusion & active-bit equivalence theorems -/

/-- bit-test `rungs` linear accumulation: sums `rate * 2^j` over all `j < b` where bit `j` of `delta` is 1. -/
def rungsLinearSum (rate delta : Nat) : Nat → Nat
  | 0 => 0
  | b + 1 => rungsLinearSum rate delta b + (if (delta / 2 ^ b) % 2 = 1 then rate * 2 ^ b else 0)

private theorem mod_pow2_succ (delta b : Nat) :
    delta % 2 ^ (b + 1) = (delta / 2 ^ b) % 2 * 2 ^ b + delta % 2 ^ b := by
  have hpb : 0 < 2 ^ b := Nat.pow_pos (by decide)
  have hpb1 : 2 ^ (b + 1) = 2 * 2 ^ b := by rw [Nat.pow_succ, Nat.mul_comm]
  have hd : 2 ^ b * (delta / 2 ^ b) + delta % 2 ^ b = delta := Nat.div_add_mod delta (2 ^ b)
  have hq : 2 * ((delta / 2 ^ b) / 2) + (delta / 2 ^ b) % 2 = delta / 2 ^ b := Nat.div_add_mod (delta / 2 ^ b) 2
  have hrem_lt : (delta / 2 ^ b) % 2 * 2 ^ b + delta % 2 ^ b < 2 ^ (b + 1) := by
    have h1 : (delta / 2 ^ b) % 2 < 2 := Nat.mod_lt _ (by decide)
    have h2 : delta % 2 ^ b < 2 ^ b := Nat.mod_lt _ hpb
    rw [hpb1]
    cases hmod : (delta / 2 ^ b) % 2 with
    | zero => simp; omega
    | succ k =>
      have hk : k = 0 := by omega
      subst hk; simp; omega
  have hsplit : delta = 2 ^ (b + 1) * ((delta / 2 ^ b) / 2) + ((delta / 2 ^ b) % 2 * 2 ^ b + delta % 2 ^ b) := by
    calc delta = 2 ^ b * (delta / 2 ^ b) + delta % 2 ^ b := hd.symm
      _ = 2 ^ b * (2 * ((delta / 2 ^ b) / 2) + (delta / 2 ^ b) % 2) + delta % 2 ^ b := by rw [hq]
      _ = (2 * 2 ^ b) * ((delta / 2 ^ b) / 2) + ((delta / 2 ^ b) % 2 * 2 ^ b + delta % 2 ^ b) := by
            rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm (2 ^ b) 2, Nat.mul_comm (2 ^ b) ((delta / 2 ^ b) % 2), Nat.add_assoc]
      _ = 2 ^ (b + 1) * ((delta / 2 ^ b) / 2) + ((delta / 2 ^ b) % 2 * 2 ^ b + delta % 2 ^ b) := by rw [← hpb1]
  conv => lhs; rw [hsplit]
  rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hrem_lt]

/-- `rungs` bit-test accumulation of `rate << j` over `j < b` equals `rate * (delta % 2^b)` identically over `Nat`. -/
theorem rungs_linear_sum_eq (rate delta : Nat) : ∀ b : Nat,
    rungsLinearSum rate delta b = rate * (delta % 2 ^ b)
  | 0 => by simp [rungsLinearSum, Nat.mod_one]
  | b + 1 => by
      simp only [rungsLinearSum, rungs_linear_sum_eq rate delta b, mod_pow2_succ delta b]
      by_cases h : (delta / 2 ^ b) % 2 = 1
      · simp only [h, ite_true, Nat.one_mul, Nat.mul_add, Nat.add_comm]
      · have h0 : (delta / 2 ^ b) % 2 = 0 := by
          have := Nat.mod_lt (delta / 2 ^ b) (by decide : 0 < 2); omega
        rw [h0]; simp

/-- exact `O(1)` linear-shift `rungs` collapse theorem:
    summing `rate << j` over all active bits `j < b` of `delta` mod `2^W` equals `(x + rate * (delta % 2^b)) % 2^W`,
    and whenever `W ≤ b` (e.g. `W = 32, b = 63`) reduces directly to `(x + rate * (delta % 2^W)) % 2^W`. -/
theorem rungs_linear_jump_exact (x rate delta b W : Nat) :
    (x + rungsLinearSum rate delta b) % 2 ^ W = (x + rate * (delta % 2 ^ b)) % 2 ^ W ∧
    (W ≤ b → (x + rungsLinearSum rate delta b) % 2 ^ W = (x + rate * (delta % 2 ^ W)) % 2 ^ W) := by
  rw [rungs_linear_sum_eq]
  refine ⟨rfl, fun hle => ?_⟩
  have hpow : 2 ^ b = 2 ^ W * 2 ^ (b - W) := by rw [← Nat.pow_add]; congr 1; omega
  have hmod : (delta % 2 ^ b) % 2 ^ W = delta % 2 ^ W := by
    rw [hpow, Nat.mod_mul_right_mod]
  have hmul : (rate * (delta % 2 ^ b)) % 2 ^ W = (rate * (delta % 2 ^ W)) % 2 ^ W := by
    rw [Nat.mul_mod, hmod, Nat.mul_mod rate (delta % 2 ^ W), Nat.mod_mod]
  rw [Nat.add_mod, hmul, ← Nat.add_mod]

/-- exact forward + backward modular cancellation of `O(1)` linear-shift `rungs` jump over `Z / 2^W Z`. -/
theorem rungs_linear_jump_cancel (x rate delta b W : Nat) (hx : x < 2 ^ W) :
    let fwd := (x + rungsLinearSum rate delta b) % 2 ^ W
    let step := (rate * (delta % 2 ^ b)) % 2 ^ W
    (fwd + (2 ^ W - step)) % 2 ^ W = x := by
  intro fwd step
  have hpow : 0 < 2 ^ W := Nat.pow_pos (by decide)
  have hstep_le : step ≤ 2 ^ W := Nat.le_of_lt (Nat.mod_lt _ hpow)
  have hfwd : fwd = (x + step) % 2 ^ W := by
    dsimp only [fwd, step]
    rw [rungs_linear_sum_eq]
    simp [Nat.add_mod]
  rw [hfwd, Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, Nat.add_assoc]
  have hcancel : step + (2 ^ W - step) = 2 ^ W := by omega
  rw [hcancel, Nat.add_mod_right, Nat.mod_eq_of_lt hx]

/-- active set bit indices of `delta` below `b` in strictly ascending order (visited by `ctz` forward, `clz` backward). -/
def activeBits (delta : Nat) : Nat → List Nat
  | 0 => []
  | b + 1 => activeBits delta b ++ (if (delta / 2 ^ b) % 2 = 1 then [b] else [])

def rungsFoldFwd (f : Nat → α → α) (delta : Nat) : Nat → α → α
  | 0, w => w
  | b + 1, w =>
      let w' := rungsFoldFwd f delta b w
      if (delta / 2 ^ b) % 2 = 1 then f b w' else w'

def rungsFoldBwd (g : Nat → α → α) (delta : Nat) : Nat → α → α
  | 0, w => w
  | b + 1, w =>
      let w' := if (delta / 2 ^ b) % 2 = 1 then g b w else w
      rungsFoldBwd g delta b w'

private theorem rungsFoldFwd_eq_activeBits (f : Nat → α → α) (delta : Nat) : ∀ (b : Nat) (w : α),
    rungsFoldFwd f delta b w = (activeBits delta b).foldl (fun acc j => f j acc) w
  | 0, _ => rfl
  | b + 1, w => by
      simp only [rungsFoldFwd, activeBits, List.foldl_append, rungsFoldFwd_eq_activeBits f delta b w]
      split <;> simp

private theorem rungsFoldBwd_eq_activeBits (g : Nat → α → α) (delta : Nat) : ∀ (b : Nat) (w : α),
    rungsFoldBwd g delta b w = (activeBits delta b).reverse.foldl (fun acc j => g j acc) w
  | 0, _ => rfl
  | b + 1, w => by
      simp only [rungsFoldBwd, activeBits, List.reverse_append, List.foldl_append]
      split <;> simp [rungsFoldBwd_eq_activeBits g delta b]

/-- exact active-bit `ctz`/`clz` rungs equivalence & forward/backward cancellation theorem. -/
theorem rungs_active_bits_cancel (f g : Nat → α → α) (hinv : ∀ j w, g j (f j w) = w)
    (delta b : Nat) (w : α) :
    rungsFoldBwd g delta b (rungsFoldFwd f delta b w) = w ∧
    (activeBits delta b).reverse.foldl (fun acc j => g j acc)
      ((activeBits delta b).foldl (fun acc j => f j acc) w) = w := by
  have hlist : ∀ (l : List Nat) (x : α),
      l.reverse.foldl (fun acc j => g j acc) (l.foldl (fun acc j => f j acc) x) = x := by
    intro l
    induction l with
    | nil => intro x; rfl
    | cons j rest ih =>
      intro x
      simp only [List.foldl_cons, List.reverse_cons, List.foldl_append, List.foldl_nil]
      rw [ih (f j x), hinv j x]
  rw [rungsFoldFwd_eq_activeBits, rungsFoldBwd_eq_activeBits]
  exact ⟨hlist (activeBits delta b) w, hlist (activeBits delta b) w⟩

/-- recognize a `rungs j of delta { inner }` AST (`each u j < 63 { when ((delta >> j) & 1) { inner } }`). -/
def St.rungsInfo (x : String) (bound : Ex) (body : St) : Option (Ex × St) :=
  match bound with
  | .num 63 =>
      match body.flat with
      | [.when (.seen "&" [.seen ">>" [delta, .var y], .num 1]) inner]
      | [.when (.seen "&" [.num 1, .seen ">>" [delta, .var y]]) inner] =>
          if y == x && !delta.names.contains x then some (delta, inner) else none
      | _ => none
  | _ => none

/-- recognize a linear shift expression `(base << j)` (optionally masked to `32` bits or guarded by `j < K ? ... : 0`),
    returning `(base, effectiveBitCap)`. -/
def Ex.rungsShiftBase (j : String) (wBits : Nat) : Ex → Option (Ex × Nat)
  | .seen "<<" [base, .var y] =>
      if y == j && !base.names.contains j then some (base, min 63 wBits) else none
  | .seen "shll" [base, .var y] =>
      if y == j && wBits == 64 && !base.names.contains j then some (base, 63) else none
  | .seen "&" [lhs, .num mask] | .seen "&" [.num mask, lhs] =>
      if wBits == 32 && mask == 4294967295 then lhs.rungsShiftBase j wBits else none
  | .seen "?" [.seen "<" [.var y, .num k], thenE, .num 0] =>
      if y == j && 1 ≤ k && k ≤ 63 then
        (thenE.rungsShiftBase j wBits).map fun (base, cap) => (base, min k.toNat cap)
      else none
  | _ => none

/-- whether a `rungs` expression is statically bounded to `j < 32` (enabling 32-bit `glean_ctz32`/`glean_clz32` mask). -/
def Ex.rungsCap32 (j : String) : Ex → Bool
  | .seen "?" [.seen "<" [.var y, .num k], _, .num 0] => y == j && 1 ≤ k && k ≤ 32
  | _ => false

end glean

#print axioms glean.barrett_mod_general
#print axioms glean.barrett_mod_exact
#print axioms glean.mulhi64_split_exact
#print axioms glean.mod_add_sub_inv
#print axioms glean.mod_sub_add_inv
#print axioms glean.rotr32_funnel_exact
#print axioms glean.rotl32_funnel_exact
#print axioms glean.rotl64_funnel_exact
#print axioms glean.rotr64_funnel_exact
#print axioms glean.opt_val
#print axioms glean.opt_reads
#print axioms glean.optAbs_val
#print axioms glean.optAbs_rewrites_nonneg_mul_pow2
#print axioms glean.optAbs_refuses_neg_shift
#print axioms glean.exEqSyn_eq
#print axioms glean.eqSyn_eq
#print axioms glean.cancelList_sub
#print axioms glean.cancelList_equiv
#print axioms glean.when_const_cancel_run
#print axioms glean.rounds_fuse_up
#print axioms glean.rounds_fuse_down
#print axioms glean.fuse_refuses_wave_stencil
#print axioms glean.fuse_certifies_lives
#print axioms glean.add_rounds_mul
#print axioms glean.xor_rounds_parity
#print axioms glean.abs_sound
#print axioms glean.trade_fit_static
#print axioms glean.trade_fit_fall_and_lives
#print axioms glean.licm_hoist_run
#print axioms glean.licm_ok
#print axioms glean.licm_hoists_invariant
#print axioms glean.licm_refuses_loop_variant
#print axioms glean.licm_refuses_loop_mutated
#print axioms glean.optimize_ok
#print axioms glean.sl2_det_mul
#print axioms glean.sl2_inv_left
#print axioms glean.sl2_pow_det
#print axioms glean.sl2_apply_mul
#print axioms glean.sl2_apply_pow
#print axioms glean.sl2_recognizes_fib
#print axioms glean.sl2_refuses_nonlinear
#print axioms glean.narrow_i32_exact
#print axioms glean.narrow_i32_lives_vel
#print axioms glean.narrow_i32_refuses_mul
#print axioms glean.z_lift_2x2_exact
#print axioms glean.proj_pm8_exact
#print axioms glean.cse_subst_val
#print axioms glean.run_keeps_shared
#print axioms glean.rests_safe_ediv
#print axioms glean.rests_pow2_bounds
#print axioms glean.posLit_pos
#print axioms glean.rounds_unroll_up
#print axioms glean.rounds_unroll_down
#print axioms glean.idxOffset_val
#print axioms glean.idxOffset_inj
#print axioms glean.rounds_rev_eq_fwd
#print axioms glean.indep_refuses_loop_carried
#print axioms glean.indep_certifies_wave_stencil
#print axioms glean.indep_certifies_borrowed_lane
#print axioms glean.indep_refuses_borrowed_shadow
#print axioms glean.licmBudget_ok
#print axioms glean.licmBudget_loop_cap
#print axioms glean.licmBudget_caps_cuda_occ
#print axioms glean.optimizeWith_ok
#print axioms glean.sl2_mul_assoc
#print axioms glean.sl2_powFast_eq
#print axioms glean.sl2_powMod_eq
#print axioms glean.sl2_apply_mod
#print axioms glean.sl2_pow_inv_cancel
#print axioms glean.sl2_loop_recognizes_shear1024
#print axioms glean.lop3_bit_sound
#print axioms glean.lop3_mux_exact
#print axioms glean.lop3_mux_d8_exact
#print axioms glean.lop3_and_xor_exact
#print axioms glean.lop3_xor_and_exact
#print axioms glean.lop3_maj3_exact
#print axioms glean.lop3_chi_exact
#print axioms glean.lop3_xor3_exact
#print axioms glean.lop3_pattern_suite
#print axioms glean.warp_bfly_same_warp
#print axioms glean.shared_quad_aligned
#print axioms glean.sl2_pair_pow_eq
#print axioms glean.sl2_pair_powMod_eq
#print axioms glean.sl2_pair_pow_inv_cancel
#print axioms glean.sl2_pair_apply_pow
#print axioms glean.aff2_comp_assoc
#print axioms glean.aff2_inv_left
#print axioms glean.aff2_powMod_eq
#print axioms glean.aff2_pow_inv_cancel
#print axioms glean.mat4_mul_assoc
#print axioms glean.mat4_powMod_eq
#print axioms glean.mat4_pow_inv_cancel
#print axioms glean.sl2_block_recognizes_koopman
#print axioms glean.sl2_block_recognizes_coupled4
#print axioms glean.sl2_block_refuses_nonlinear
#print axioms glean.rungs_linear_sum_eq
#print axioms glean.rungs_linear_jump_exact
#print axioms glean.rungs_linear_jump_cancel
#print axioms glean.rungs_active_bits_cancel
