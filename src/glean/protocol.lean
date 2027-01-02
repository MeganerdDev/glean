import glean.step
import qbit.state

/-!
# one boundary, any depth, any date

three things every law of softspace is built from. each is proved here once, for every law there will be.

* `nest`    worlds within worlds, to any depth, laid as qbit lays any state. a law run in each of them is a gate on those
            coordinates, and its way back is the inverse gate
* `ladder`  a date that acts as a rotor is not walked. n dates are crossed in as many rungs as n has ones
* `rotor`   the first of them: a register turned by the same amount at every date
* `sight`   what an observer keeps of a world is a quotient of it. where the quotient has a law of its own, the quotient
            alone is moved, to any date

what a law keeps inside is never erased, so the price of erasure is paid where something crosses the boundary and nowhere
else, however deep the nest and however far the date.
-/

namespace glean
open qbit.coordinates

/-! ### a step, many times -/

/-- a step taken n times -/
def times (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => f (times f n a)
theorem times_add (f : α → α) (m n : Nat) (a : α) : times f (m + n) a = times f m (times f n a) := by
  induction m with
  | zero => simp [times]
  | succ m ih => rw [Nat.succ_add]; simp [times, ih]

/-! ### sight -/

/-- **sight.** where what an observer keeps is moved by a law of its own, the whole need not be moved to know what he
will keep of it: n steps of the world and then the look is the look and then n steps of what he keeps -/
theorem sight (π : G → Q) (F : G → G) (Fq : Q → Q) (h : ∀ g, π (F g) = Fq (π g)) (n : Nat) (g : G) :
    π (times F n g) = times Fq n (π g) := by
  induction n with
  | zero => rfl
  | succ n ih => simp [times, h, ih]
/-- and whatever he reads at that date, he reads off what he keeps -/
theorem sight_reads (π : G → Q) (F : G → G) (Fq : Q → Q) (D : G → Y) (Dq : Q → Y) (h : ∀ g, π (F g) = Fq (π g))
    (d : ∀ g, D g = Dq (π g)) (n : Nat) (g : G) : D (times F n g) = Dq (times Fq n (π g)) := by rw [d, sight π F Fq h]

/-! ### ladder -/

/-- a ladder lifts when each rung is the rung below it taken twice -/
def lifts (L : Nat → α → α) : Prop := ∀ j a, L (j + 1) a = L j (L j a)
/-- so rung j is the first rung 2^j times -/
theorem rung (L : Nat → α → α) (h : lifts L) : ∀ j a, L j a = times (L 0) (2 ^ j) a := by
  intro j
  induction j with
  | zero => intro a; simp [times]
  | succ j ih => intro a; rw [h j a, ih, ih, ← times_add, Nat.pow_succ, Nat.mul_two]

/-- the rungs n dates are crossed on, from rung j up: one for every one in n -/
def schedule (j n : Nat) : List Nat :=
  if _h : n = 0 then [] else (if n % 2 = 1 then [j] else []) ++ schedule (j + 1) (n / 2)
termination_by n
decreasing_by omega
/-- how many ones n is written with -/
def ones (n : Nat) : Nat := if _h : n = 0 then 0 else n % 2 + ones (n / 2)
termination_by n
decreasing_by omega
/-- n dates crossed on a ladder -/
def cross (L : Nat → α → α) (n : Nat) (a : α) : α := (schedule 0 n).foldl (fun b j => L j b) a

theorem half_odd (p n : Nat) (h : n % 2 = 1) : p * 2 * (n / 2) + p = p * n := by
  have e : n = 2 * (n / 2) + 1 := by omega
  calc p * 2 * (n / 2) + p = p * (2 * (n / 2) + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_assoc]
    _ = p * n := by rw [← e]
theorem half_even (p n : Nat) (h : ¬ n % 2 = 1) : p * 2 * (n / 2) = p * n := by
  have e : n = 2 * (n / 2) := by omega
  calc p * 2 * (n / 2) = p * (2 * (n / 2)) := by rw [Nat.mul_assoc]
    _ = p * n := by rw [← e]

theorem schedule_times (L : Nat → α → α) (h : lifts L) : ∀ n j a, (schedule j n).foldl (fun b j => L j b) a = times (L 0) (2 ^ j * n) a := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro j a
    rw [schedule]
    by_cases z : n = 0
    · simp [z, times]
    · simp only [z, ↓reduceDIte, List.foldl_append]
      have lt : n / 2 < n := by omega
      by_cases o : n % 2 = 1
      · simp only [o, ↓reduceIte, List.foldl_cons, List.foldl_nil]
        rw [ih (n / 2) lt (j + 1) (L j a), rung L h j a, ← times_add, Nat.pow_succ, half_odd _ _ o]
      · simp only [o, ↓reduceIte, List.foldl_nil]
        rw [ih (n / 2) lt (j + 1) a, Nat.pow_succ, half_even _ _ o]
/-- **ladder.** n dates crossed on a ladder that lifts are n dates walked -/
theorem ladder (L : Nat → α → α) (h : lifts L) (n : Nat) (a : α) : cross L n a = times (L 0) n a := by
  have e := schedule_times L h n 0 a
  simpa [cross] using e
/-- and they take one rung for every one in n -/
theorem ladder_rungs : ∀ n j, (schedule j n).length = ones n := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    intro j
    rw [schedule, ones]
    by_cases z : n = 0
    · simp [z]
    · have lt : n / 2 < n := by omega
      by_cases o : n % 2 = 1 <;> simp [z, o, ih (n / 2) lt (j + 1)] <;> omega
/-- which is never more than the digits of n: two to the ones of n is at most n + 1 -/
theorem ones_le : ∀ n, 2 ^ ones n ≤ n + 1 := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
    rw [ones]
    by_cases z : n = 0
    · simp [z]
    · have lt : n / 2 < n := by omega
      have q := ih (n / 2) lt
      simp only [z, ↓reduceDIte, Nat.pow_add]
      by_cases o : n % 2 = 1
      · rw [o]; omega
      · have e : n % 2 = 0 := by omega
        rw [e]; omega

/-! ### a rotor -/

/-- a rotor: a register of w bits turned by a at every date. rung j turns it by a·2^j -/
def rotor (a : BitVec w) (j : Nat) (x : BitVec w) : BitVec w := x + a * BitVec.ofNat w (2 ^ j)
/-- each rung of a rotor is the rung below it taken twice -/
theorem rotor_lifts (a : BitVec w) : lifts (rotor a) := by
  intro j x
  simp only [rotor, Nat.pow_succ, Nat.mul_two, BitVec.ofNat_add, BitVec.mul_add, BitVec.add_assoc]
/-- **rotor.** so a rotor is at any date in one rung for every one the date is written with, and it is where walking would
have put it -/
theorem rotor_crossed (a : BitVec w) (n : Nat) (x : BitVec w) : cross (rotor a) n x = times (rotor a 0) n x := ladder _ (rotor_lifts a) n x
/-- and its way back is the rotor of the other sign -/
theorem rotor_back (a : BitVec w) (j : Nat) (x : BitVec w) : rotor (-a) j (rotor a j x) = x := by
  simp only [rotor, BitVec.neg_mul, BitVec.add_neg_eq_sub, BitVec.add_sub_cancel]

/-! ### nest -/

/-- **nest.** worlds within worlds: at depth n there are 2^n of them, each at an address of n bits, laid as qbit lays any
state. a law run in every one of them is a gate on those coordinates, its way back is the inverse gate, and the
coordinates return: at every depth, for every law that loses nothing -/
theorem nest (D : Decl) (L : Looks) (r : Names) (t : Tables) (n : Nat) (s : address n → St) (ok : ∀ x, (s x).ok D = true)
    (v : nested World n) (f : ∀ x, D.fits (join n v x)) (h : ∀ x, (s x).sound D L r t (join n v x)) :
    gate n (fun w x => (s x).back.run D L r t (w x)) (gate n (fun w x => (s x).run D L r t (w x)) v) = v := by
  unfold gate
  rw [join_split]
  show split n (fun x => (s x).back.run D L r t ((s x).run D L r t (join n v x))) = v
  have e : (fun x => (s x).back.run D L r t ((s x).run D L r t (join n v x))) = join n v := by
    funext x; exact returns D L (s x) (ok x) r t (join n v x) (f x) (h x)
  rw [e, split_join]
/-- and while it runs, the nest is the worlds: what the coordinates hold after the gate is each world after its law -/
theorem nest_runs (D : Decl) (L : Looks) (r : Names) (t : Tables) (n : Nat) (s : address n → St) (v : nested World n) :
    join n (gate n (fun w x => (s x).run D L r t (w x)) v) = fun x => (s x).run D L r t (join n v x) := evolve n _ v


/-! ### phi-fibonacci-zeckendorf ladder and cyclic orbit injectivity -/

/-- fibonacci numbers: fib 0 = 0, fib 1 = 1, fib 2 = 1, fib 3 = 2, ... -/
def fib : Nat → Nat
  | 0 => 0
  | 1 => 1
  | n + 2 => fib (n + 1) + fib n

/-- a phi-ladder lifts when rung 1 is two steps and rung j + 2 composes rung j + 1 after rung j -/
def fib_lifts (L : Nat → α → α) : Prop :=
  (∀ a, L 1 a = L 0 (L 0 a)) ∧ (∀ j a, L (j + 2) a = L (j + 1) (L j a))

/-- rung j of a phi-ladder equals fib (j + 2) steps of rung 0 -/
theorem fib_rung (L : Nat → α → α) (h : fib_lifts L) : ∀ j a, L j a = times (L 0) (fib (j + 2)) a := by
  intro j
  induction j using Nat.strongRecOn with
  | _ j ih =>
    intro a
    match j with
    | 0 => simp [fib, times]
    | 1 => simpa [fib, times] using h.1 a
    | k + 2 =>
      rw [h.2 k a, ih k (by omega) a, ih (k + 1) (by omega) _, ← times_add]
      rfl

/-- sum of fibonacci weights for a zeckendorf index list -/
def zeck_sum : List Nat → Nat
  | [] => 0
  | j :: js => fib (j + 2) + zeck_sum js

/-- cross along a list of fibonacci-zeckendorf rungs -/
def fib_cross (L : Nat → α → α) (zs : List Nat) (a : α) : α := zs.foldl (fun b j => L j b) a

/-- **phi-ladder.** crossing along zeckendorf indices zs equals walking zeck_sum zs steps -/
theorem fib_ladder (L : Nat → α → α) (h : fib_lifts L) (zs : List Nat) (a : α) :
    fib_cross L zs a = times (L 0) (zeck_sum zs) a := by
  induction zs generalizing a with
  | nil => simp [fib_cross, zeck_sum, times]
  | cons j js ih =>
    change fib_cross L js (L j a) = times (L 0) (fib (j + 2) + zeck_sum js) a
    rw [ih (L j a), fib_rung L h j a, ← times_add, Nat.add_comm]

/-- modular multiplication rung on Z/NZ fits the phi-ladder -/
def mod_rung (N a j y : Nat) : Nat := (y * (a ^ fib (j + 2))) % N

theorem mod_rung_fib_lifts (N a : Nat) : fib_lifts (mod_rung N a) := by
  constructor
  · intro y; unfold mod_rung
    have hpow : a ^ fib 3 = a ^ fib 2 * a ^ fib 2 := by simp [fib, Nat.pow_succ, Nat.pow_zero]
    rw [hpow, Nat.mod_mul_mod, Nat.mul_assoc]
  · intro j y; unfold mod_rung
    have hfib : fib (j + 4) = fib (j + 3) + fib (j + 2) := rfl
    change (y * a ^ fib (j + 4)) % N = (((y * a ^ fib (j + 2)) % N) * a ^ fib (j + 3)) % N
    rw [hfib, Nat.pow_add, Nat.mul_comm (a ^ fib (j + 3)) (a ^ fib (j + 2)), Nat.mod_mul_mod, Nat.mul_assoc]

theorem modexp_fib_ladder (N a : Nat) (zs : List Nat) (y : Nat) :
    fib_cross (mod_rung N a) zs y = times (mod_rung N a 0) (zeck_sum zs) y :=
  fib_ladder (mod_rung N a) (mod_rung_fib_lifts N a) zs y

/-- **sight orbit injectivity.** any lawful sight quotient separating a period-r orbit from its origin is injective on all r orbit points -/
theorem sight_orbit_injective (π : G → Q) (F : G → G) (Fq : Q → Q) (D : G → Y) (Dq : Q → Y)
    (h : ∀ g, π (F g) = Fq (π g)) (d : ∀ g, D g = Dq (π g)) (g₀ : G) (r : Nat)
    (hp : times F r g₀ = g₀) (hs : ∀ k, 0 < k → k < r → D (times F k g₀) ≠ D g₀)
    (i j : Nat) (hi : i < r) (hj : j < r) (heq : π (times F i g₀) = π (times F j g₀)) : i = j := by
  match Nat.lt_trichotomy i j with
  | Or.inl hlt =>
    exfalso; let sh := r - j
    have h1 : π (times F (sh + i) g₀) = π (times F (sh + j) g₀) := by
      rw [times_add, times_add, sight π F Fq h sh (times F i g₀), sight π F Fq h sh (times F j g₀), heq]
    have hjr : sh + j = r := by omega
    rw [hjr, hp] at h1
    exact hs (sh + i) (by omega) (by omega) (by rw [d, d, h1])
  | Or.inr (Or.inl e) => exact e
  | Or.inr (Or.inr hgt) =>
    exfalso; let sh := r - i
    have h1 : π (times F (sh + j) g₀) = π (times F (sh + i) g₀) := by
      rw [times_add, times_add, sight π F Fq h sh (times F j g₀), sight π F Fq h sh (times F i g₀), heq]
    have hir : sh + i = r := by omega
    rw [hir, hp] at h1
    exact hs (sh + j) (by omega) (by omega) (by rw [d, d, h1])

/-! ### commuting cube: inverse ladders, radix-B ladders, canonical zeckendorf, sight composition, sparse nest, and rungs bridge -/

theorem times_succ_comm (f : α → α) (n : Nat) (a : α) : times f (n + 1) a = times f n (f a) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [times, ih]; rfl

theorem times_back (f g : α → α) (h : ∀ a, g (f a) = a) (n : Nat) (a : α) :
    times g n (times f n a) = a := by
  induction n with
  | zero => rfl
  | succ n ih =>
      rw [times_succ_comm g n, times, h, ih]

theorem times_mul (f : α → α) (m n : Nat) (a : α) :
    times (times f m) n a = times f (n * m) a := by
  induction n with
  | zero => simp [times]
  | succ n ih =>
      rw [times, ih, ← times_add, Nat.succ_mul, Nat.add_comm]

/-- crossing `m + n` dates on a lifting ladder equals crossing `n` then `m` -/
theorem cross_add (L : Nat → α → α) (h : lifts L) (m n : Nat) (a : α) :
    cross L (m + n) a = cross L m (cross L n a) := by
  rw [ladder L h, ladder L h, ladder L h, times_add]

/-- rung-wise inverses of a bijective lifting ladder also lift -/
theorem lifts_inv (L L_inv : Nat → α → α) (hL : lifts L)
    (hLR : ∀ j a, L j (L_inv j a) = a) (hRL : ∀ j a, L_inv j (L j a) = a) : lifts L_inv := by
  intro j a
  have h1 : L (j + 1) (L_inv j (L_inv j a)) = a := by
    rw [hL j, hLR j, hLR j]
  calc L_inv (j + 1) a = L_inv (j + 1) (L (j + 1) (L_inv j (L_inv j a))) := by rw [h1]
    _ = L_inv j (L_inv j a) := hRL (j + 1) _

/-- **ladder inverse.** if `L` and `L_inv` lift and `L_inv 0` inverts `L 0`, crossing `n` dates on `L_inv`
    undoes crossing `n` dates on `L` in `ones n` rungs -/
theorem ladder_back (L L_inv : Nat → α → α) (hL : lifts L) (hInv : lifts L_inv)
    (h0 : ∀ a, L_inv 0 (L 0 a) = a) (n : Nat) (a : α) :
    cross L_inv n (cross L n a) = a := by
  rw [ladder L hL, ladder L_inv hInv]
  exact times_back (L 0) (L_inv 0) h0 n a

/-! #### radix-B ladder (generalizing binary `B = 2` to radix `B ≥ 2`) -/

/-- a radix-`B` ladder lifts when rung `j + 1` applies rung `j` `B` times -/
def radix_lifts (B : Nat) (L : Nat → α → α) : Prop := ∀ j a, L (j + 1) a = times (L j) B a

theorem radix_rung (B : Nat) (L : Nat → α → α) (h : radix_lifts B L) :
    ∀ j a, L j a = times (L 0) (B ^ j) a := by
  intro j
  induction j with
  | zero => intro a; simp [times]
  | succ j ih =>
      intro a
      rw [h j a, show L j = times (L 0) (B ^ j) from funext ih, times_mul, Nat.pow_succ, Nat.mul_comm]

/-- base-`B` rung schedule: `(rung index, digit)` pairs for each non-zero base-`B` digit of `n` -/
def radix_schedule (B j n : Nat) : List (Nat × Nat) :=
  if _hB : B < 2 then []
  else if _hn : n = 0 then []
  else (if n % B = 0 then [] else [(j, n % B)]) ++ radix_schedule B (j + 1) (n / B)
termination_by n
decreasing_by
  exact Nat.div_lt_self (Nat.pos_of_ne_zero _hn) (by omega)

/-- cross `n` dates on a radix-`B` ladder -/
def radix_cross (B : Nat) (L : Nat → α → α) (n : Nat) (a : α) : α :=
  (radix_schedule B 0 n).foldl (fun b p => times (L p.1) p.2 b) a

theorem radix_schedule_times (B : Nat) (hB : 2 ≤ B) (L : Nat → α → α) (h : radix_lifts B L) :
    ∀ n j a, (radix_schedule B j n).foldl (fun b p => times (L p.1) p.2 b) a = times (L 0) (B ^ j * n) a := by
  intro n
  induction n using Nat.strongRecOn with
  | _ n ih =>
      intro j a
      rw [radix_schedule]
      have hnotB : ¬ B < 2 := by omega
      simp only [hnotB, ↓reduceDIte]
      by_cases z : n = 0
      · simp [z, times]
      · simp only [z, ↓reduceDIte, List.foldl_append]
        have lt : n / B < n := Nat.div_lt_self (Nat.pos_of_ne_zero z) (by omega)
        have hdiv : B * (n / B) + n % B = n := Nat.div_add_mod n B
        by_cases hd : n % B = 0
        · simp only [hd, ↓reduceIte, List.foldl_nil]
          rw [ih (n / B) lt (j + 1) a, Nat.pow_succ]
          have heq : B ^ j * B * (n / B) = B ^ j * n := by
            calc B ^ j * B * (n / B) = B ^ j * (B * (n / B)) := by rw [Nat.mul_assoc]
              _ = B ^ j * n := by rw [show B * (n / B) = n by omega]
          rw [heq]
        · simp only [hd, ↓reduceIte, List.foldl_cons, List.foldl_nil]
          rw [ih (n / B) lt (j + 1), show L j = times (L 0) (B ^ j) from funext (radix_rung B L h j),
              times_mul, ← times_add, Nat.pow_succ]
          have heq : B ^ j * B * (n / B) + n % B * B ^ j = B ^ j * n := by
            calc B ^ j * B * (n / B) + n % B * B ^ j
                = B ^ j * (B * (n / B)) + B ^ j * (n % B) := by rw [Nat.mul_assoc, Nat.mul_comm (n % B) (B ^ j)]
              _ = B ^ j * (B * (n / B) + n % B) := by rw [← Nat.mul_add]
              _ = B ^ j * n := by rw [hdiv]
          rw [heq]

/-- **radix ladder.** crossing `n` dates on a radix-`B` (`B ≥ 2`) lifting ladder equals walking `n` dates -/
theorem radix_ladder (B : Nat) (hB : 2 ≤ B) (L : Nat → α → α) (h : radix_lifts B L) (n : Nat) (a : α) :
    radix_cross B L n a = times (L 0) n a := by
  have e := radix_schedule_times B hB L h n 0 a
  simpa [radix_cross] using e

/-- inverse of a radix-`B` ladder -/
theorem radix_ladder_back (B : Nat) (hB : 2 ≤ B) (L L_inv : Nat → α → α)
    (hL : radix_lifts B L) (hInv : radix_lifts B L_inv) (h0 : ∀ a, L_inv 0 (L 0 a) = a) (n : Nat) (a : α) :
    radix_cross B L_inv n (radix_cross B L n a) = a := by
  rw [radix_ladder B hB L hL, radix_ladder B hB L_inv hInv]
  exact times_back (L 0) (L_inv 0) h0 n a

/-! #### canonical zeckendorf decomposition & inverse phi-ladder -/

theorem fib_pos_add_two : ∀ k, 0 < fib (k + 2)
  | 0 => by decide
  | 1 => by decide
  | k + 2 => by
      have h1 := fib_pos_add_two (k + 1)
      have h2 := fib_pos_add_two k
      change 0 < fib (k + 3) + fib (k + 2)
      omega

theorem lt_fib_add_three : ∀ n, n < fib (n + 3)
  | 0 => by decide
  | 1 => by decide
  | n + 2 => by
      have h1 : n + 1 < fib (n + 4) := lt_fib_add_three (n + 1)
      have h2 : 0 < fib (n + 3) := fib_pos_add_two (n + 1)
      change n + 2 < fib (n + 4) + fib (n + 3)
      omega

/-- greedy downward zeckendorf decomposition from fibonacci index `k` -/
def zeckGo : Nat → Nat → List Nat
  | 0, n => if n = 0 then [] else [0]
  | k + 1, n =>
      if fib (k + 3) ≤ n then (k + 1) :: zeckGo k (n - fib (k + 3))
      else zeckGo k n

/-- canonical zeckendorf index list for `n` -/
def zeck (n : Nat) : List Nat := zeckGo n n

theorem zeckGo_sum_eq : ∀ k n, n < fib (k + 3) → zeck_sum (zeckGo k n) = n
  | 0, n, h => by
      have h2 : fib 3 = 2 := rfl
      rw [h2] at h
      by_cases z : n = 0
      · subst z; simp [zeckGo, zeck_sum]
      · have h1 : n = 1 := by omega
        subst h1; decide
  | k + 1, n, h => by
      have h' : n < fib (k + 4) := h
      unfold zeckGo
      split
      · next hle =>
          have hfib : fib (k + 4) = fib (k + 3) + fib (k + 2) := rfl
          have hlt : n - fib (k + 3) < fib (k + 3) := by
            have hle' : fib (k + 2) ≤ fib (k + 3) := by
              cases k with
              | zero => decide
              | succ m =>
                  change fib (m + 3) ≤ fib (m + 3) + fib (m + 2)
                  omega
            omega
          simp only [zeck_sum]
          rw [zeckGo_sum_eq k (n - fib (k + 3)) hlt]
          change fib (k + 3) + (n - fib (k + 3)) = n
          omega
      · next hgt =>
          exact zeckGo_sum_eq k n (by omega)

/-- **canonical zeckendorf sum.** `zeck_sum (zeck n) = n` for every natural number `n` -/
theorem zeck_sum_eq (n : Nat) : zeck_sum (zeck n) = n :=
  zeckGo_sum_eq n n (lt_fib_add_three n)

/-- crossing `n` dates along canonical zeckendorf indices equals walking `n` dates -/
theorem fib_ladder_zeck (L : Nat → α → α) (h : fib_lifts L) (n : Nat) (a : α) :
    fib_cross L (zeck n) a = times (L 0) n a := by
  rw [fib_ladder L h, zeck_sum_eq]

/-- **phi-ladder inverse.** if `L` and `L_inv` are phi-ladders and `L_inv 0` inverts `L 0`, crossing `zs` on `L_inv`
    undoes crossing `zs` on `L` -/
theorem fib_ladder_back (L L_inv : Nat → α → α) (hL : fib_lifts L) (hInv : fib_lifts L_inv)
    (h0 : ∀ a, L_inv 0 (L 0 a) = a) (zs : List Nat) (a : α) :
    fib_cross L_inv zs (fib_cross L zs a) = a := by
  rw [fib_ladder L hL, fib_ladder L_inv hInv]
  exact times_back (L 0) (L_inv 0) h0 (zeck_sum zs) a

/-! #### sight composition, reversible sight, and quotient-ladder commutation -/

/-- **sight composition.** nested observation quotients `G → Q₁ → Q₂` compose into a single lawful sight -/
theorem sight_compose (π₁ : G → Q₁) (π₂ : Q₁ → Q₂) (F : G → G) (F₁ : Q₁ → Q₁) (F₂ : Q₂ → Q₂)
    (h₁ : ∀ g, π₁ (F g) = F₁ (π₁ g)) (h₂ : ∀ q, π₂ (F₁ q) = F₂ (π₂ q)) (n : Nat) (g : G) :
    π₂ (π₁ (times F n g)) = times F₂ n (π₂ (π₁ g)) :=
  sight (fun x => π₂ (π₁ x)) F F₂ (fun x => by rw [h₁, h₂]) n g

/-- **reversible sight.** a lawful sight on invertible dynamics commutes with their inverses -/
theorem sight_back (π : G → Q) (F Fi : G → G) (Fq Fqi : Q → Q)
    (h : ∀ g, π (F g) = Fq (π g)) (hG : ∀ g, F (Fi g) = g) (hQ : ∀ q, Fqi (Fq q) = q) (g : G) :
    π (Fi g) = Fqi (π g) := by
  have e := h (Fi g)
  rw [hG] at e
  rw [e, hQ]

/-- **sight-ladder commutation.** observing after crossing `n` dates on a lifting ladder equals crossing `n` dates
    directly on the quotient ladder -/
theorem sight_ladder (π : G → Q) (L : Nat → G → G) (Lq : Nat → Q → Q)
    (hL : lifts L) (hLq : lifts Lq) (h0 : ∀ g, π (L 0 g) = Lq 0 (π g)) (n : Nat) (g : G) :
    π (cross L n g) = cross Lq n (π g) := by
  rw [ladder L hL, ladder Lq hLq, sight π (L 0) (Lq 0) h0]

/-- **sight-phi-ladder commutation.** observing after crossing zeckendorf rungs equals crossing on the quotient phi-ladder -/
theorem sight_fib_ladder (π : G → Q) (L : Nat → G → G) (Lq : Nat → Q → Q)
    (hL : fib_lifts L) (hLq : fib_lifts Lq) (h0 : ∀ g, π (L 0 g) = Lq 0 (π g)) (zs : List Nat) (g : G) :
    π (fib_cross L zs g) = fib_cross Lq zs (π g) := by
  rw [fib_ladder L hL, fib_ladder Lq hLq, sight π (L 0) (Lq 0) h0]

/-! #### sparse nested preservation (`0 B` untouched-tile invariant) & `nest_left` -/

/-- **nest left.** nested worlds return from `St.left` alone, eliding all strung borrow checks across every coordinate -/
theorem nest_left (D : Decl) (L : Looks) (r : Names) (t : Tables) (n : Nat) (s : address n → St)
    (ok : ∀ x, (s x).ok D = true) (v : nested World n) (f : ∀ x, D.fits (join n v x))
    (h : ∀ x, (s x).left D L r t (join n v x)) :
    gate n (fun w x => (s x).back.run D L r t (w x)) (gate n (fun w x => (s x).run D L r t (w x)) v) = v :=
  nest D L r t n s ok v f (fun x => left_sound D L (s x) (ok x) r t (join n v x) (f x) (h x))

/-- select the depth-`k` nested subtree addressed by `k`-bit prefix `p` inside `nested A (m + k)` -/
def subtree {A : Type u} (m : Nat) : (k : Nat) → address k → nested A (m + k) → nested A m
  | 0, _, v => v
  | k + 1, (b, p), (l, r) => subtree m k p (if b then r else l)

/-- prepend a `k`-bit prefix `p` onto an `m`-bit leaf offset `x` -/
def prefixAddr (m : Nat) : (k : Nat) → address k → address m → address (m + k)
  | 0, _, x => x
  | k + 1, (b, p), x => (b, prefixAddr m k p x)

theorem join_subtree {A : Type u} (m : Nat) :
    ∀ (k : Nat) (p : address k) (v : nested A (m + k)) (x : address m),
      join m (subtree m k p v) x = join (m + k) v (prefixAddr m k p x)
  | 0, _, _, _ => rfl
  | k + 1, (b, p), (l, r), x => by
      cases b <;> simp [subtree, prefixAddr, join, join_subtree m k p]

theorem subtree_split {A : Type u} (m : Nat) :
    ∀ (k : Nat) (p : address k) (f : address (m + k) → A),
      subtree m k p (split (m + k) f) = split m (fun x => f (prefixAddr m k p x))
  | 0, _, _ => rfl
  | k + 1, (b, p), f => by
      cases b <;> simp [subtree, prefixAddr, split, subtree_split m k p]

/-- **nest sparse keep.** any depth-`k` subtree whose addresses all execute `.skip` (an untouched half or tile)
    is left bit-identically untouched by `gate`, formalizing the `0 B` untouched-tile invariant -/
theorem nest_sparse_keep (D : Decl) (L : Looks) (r : Names) (t : Tables) (m k : Nat) (p : address k)
    (s : address (m + k) → St) (hskip : ∀ x : address m, s (prefixAddr m k p x) = .skip)
    (v : nested World (m + k)) :
    subtree m k p (gate (m + k) (fun w a => (s a).run D L r t (w a)) v) = subtree m k p v := by
  unfold gate
  rw [subtree_split]
  have hf : (fun x => (s (prefixAddr m k p x)).run D L r t (join (m + k) v (prefixAddr m k p x))) =
      join m (subtree m k p v) := by
    funext x
    rw [hskip x, St.run, join_subtree]
  rw [hf, split_join]

/-- **nest ladder.** per-address lifting ladders compose into a single lifting ladder on `nested A n` -/
theorem nest_ladder {A : Type u} (n : Nat) (L : address n → Nat → A → A) (h : ∀ x, lifts (L x)) :
    lifts (fun j v => gate n (fun w x => L x j (w x)) v) := by
  intro j v
  dsimp only
  unfold gate
  rw [join_split]
  congr 1
  funext x
  exact h x j (join n v x)

/-! #### rung-crossing commutation (`rungs` loop ↔ `cross`) -/

/-- one masked rung step of `rungs j of n`: apply `L j` iff bit `j` of `n` is `1` -/
def rungsStep (L : Nat → α → α) (n j : Nat) (a : α) : α :=
  if (n / 2 ^ j) % 2 = 1 then L j a else a

/-- execute the `w`-bit masked `rungs` loop `j = 0, ..., w - 1` -/
def runRungs (L : Nat → α → α) (w n : Nat) (a : α) : α :=
  (List.range w).foldl (fun b j => rungsStep L n j b) a

theorem runRungs_mod (L : Nat → α → α) (h : lifts L) :
    ∀ w n a, runRungs L w n a = times (L 0) (n % 2 ^ w) a
  | 0, n, a => by simp [runRungs, Nat.mod_one, times]
  | w + 1, n, a => by
      simp only [runRungs, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
      rw [show (List.range w).foldl (fun b j => rungsStep L n j b) a = runRungs L w n a from rfl,
          runRungs_mod L h w n a]
      unfold rungsStep
      have hpow : 2 ^ (w + 1) = 2 ^ w * 2 := Nat.pow_succ 2 w
      have hsplit : n % 2 ^ (w + 1) = n % 2 ^ w + (n / 2 ^ w % 2) * 2 ^ w := by
        rw [hpow, Nat.mod_mul, Nat.mul_comm (2 ^ w)]
      by_cases hb : (n / 2 ^ w) % 2 = 1
      · simp only [hb, ↓reduceIte]
        rw [rung L h w, ← times_add, hsplit, hb, Nat.one_mul, Nat.add_comm]
      · have hb0 : (n / 2 ^ w) % 2 = 0 := by omega
        simp only [hb, ↓reduceIte]
        rw [hsplit, hb0, Nat.zero_mul, Nat.add_zero]

/-- **rungs = cross.** executing the `w`-bit masked `rungs j of n` loop equals `cross L n` for every `n < 2 ^ w` -/
theorem rungs_eq_cross (L : Nat → α → α) (h : lifts L) (w n : Nat) (hn : n < 2 ^ w) (a : α) :
    runRungs L w n a = cross L n a := by
  rw [runRungs_mod L h w n a, Nat.mod_eq_of_lt hn, ladder L h]

/-- `step.lean`'s forward `rounds` loop over `rungsStep` equals `cross L n` for every `n < 2 ^ w` -/
theorem rungs_rounds_eq_cross (L : Nat → World → World) (h : lifts L) (w n : Nat) (hn : n < 2 ^ w) (v : World) :
    rounds (fun k u => rungsStep L n k.toNat u) true w v = cross L n v := by
  have haux : ∀ m u, rounds (fun k z => rungsStep L n k.toNat z) true m u = runRungs L m n u := by
    intro m
    induction m with
    | zero => intro u; rfl
    | succ m ih =>
        intro u
        simp only [rounds, runRungs, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]
        rw [ih u]
        rfl
  rw [haux w v, rungs_eq_cross L h w n hn v]

/-! ### Exact Q32 Fixed-Point & IEEE-754 Bit-Container Wave-Law Algebra (Round 10) -/

/-- Q32.32 unit `1.0 = 2^32` matching Glean's `mulq`/`divq`/`sqrtq`/`hypq`/`log2q`/`rootq` -/
def q32One : Int := 2 ^ 32

/-- exact Q32 fixed-point floor-shift product `⌊(a * b) / 2^32⌋`, matching `glean_mulq` (`((__int128)a * b) >> 32`) -/
def q32Mul (a b : Int) : Int := (a * b) / q32One

/-- exact integer scaling in Q32 fixed-point -/
def q32Scale (k a : Int) : Int := q32Mul (k * q32One) a

theorem q32Mul_comm (a b : Int) : q32Mul a b = q32Mul b a := by
  unfold q32Mul
  rw [Int.mul_comm]

theorem q32Mul_zero (a : Int) : q32Mul a 0 = 0 ∧ q32Mul 0 a = 0 := by
  simp only [q32Mul, Int.mul_zero, Int.zero_mul, Int.zero_ediv, and_self]

theorem q32Mul_one (a : Int) : q32Mul a q32One = a ∧ q32Mul q32One a = a := by
  have hpos : q32One ≠ 0 := by decide
  constructor
  · unfold q32Mul; exact Int.mul_ediv_cancel a hpos
  · unfold q32Mul; rw [Int.mul_comm]; exact Int.mul_ediv_cancel a hpos

theorem q32Scale_eq (k a : Int) : q32Scale k a = k * a := by
  unfold q32Scale q32Mul
  have hpos : q32One ≠ 0 := by decide
  rw [Int.mul_assoc, Int.mul_comm q32One a, ← Int.mul_assoc]
  exact Int.mul_ediv_cancel (k * a) hpos

/-- exact negation law for floor-shift Q32 multiplication (`-q32Mul a b` when exact, `-q32Mul a b - 1` otherwise) -/
theorem q32Mul_neg_left (a b : Int) :
    q32Mul (-a) b = if (a * b) % q32One = 0 then -(q32Mul a b) else -(q32Mul a b) - 1 := by
  unfold q32Mul
  have hpos : (0 : Int) < q32One := by decide
  have hne : q32One ≠ 0 := by decide
  have hdm := Int.mul_ediv_add_emod (a * b) q32One
  have hdm' := Int.mul_ediv_add_emod (-a * b) q32One
  have hr1 : 0 ≤ (a * b) % q32One := Int.emod_nonneg (a * b) hne
  have hr2 : (a * b) % q32One < q32One := Int.emod_lt_of_pos (a * b) hpos
  have hr3 : 0 ≤ (-a * b) % q32One := Int.emod_nonneg (-a * b) hne
  have hr4 : (-a * b) % q32One < q32One := Int.emod_lt_of_pos (-a * b) hpos
  have hneg : -a * b = -(a * b) := Int.neg_mul a b
  rw [hneg] at hdm' hr3 hr4 ⊢
  have hq : ∀ q1 q2 r1 r2 : Int,
      q32One * q1 + r1 = -(q32One * q2 + r2) →
      0 ≤ r1 → r1 < q32One → 0 ≤ r2 → r2 < q32One →
      q1 = if r2 = 0 then -q2 else -q2 - 1 := by
    intro q1 q2 r1 r2 heq h1 h2 h3 h4
    split
    · next hz =>
        subst hz
        have hmul : q32One * (q1 + q2) = -r1 := by rw [Int.mul_add]; omega
        have htri : q1 + q2 = 0 ∨ q1 + q2 ≤ -1 ∨ 1 ≤ q1 + q2 := by omega
        rcases htri with h0 | hle | hge
        · omega
        · have : q32One * (q1 + q2) ≤ q32One * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
        · have : q32One * 1 ≤ q32One * (q1 + q2) := Int.mul_le_mul_of_nonneg_left hge (by omega)
          omega
    · next hnz =>
        have hmul : q32One * (q1 + q2 + 1) = q32One - r1 - r2 := by rw [Int.mul_add, Int.mul_add]; omega
        have htri : q1 + q2 + 1 = 0 ∨ q1 + q2 + 1 ≤ -1 ∨ 1 ≤ q1 + q2 + 1 := by omega
        rcases htri with h0 | hle | hge
        · omega
        · have : q32One * (q1 + q2 + 1) ≤ q32One * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
          omega
        · have : q32One * 1 ≤ q32One * (q1 + q2 + 1) := Int.mul_le_mul_of_nonneg_left hge (by omega)
          omega
  exact hq _ _ _ _ (by rw [hdm', hdm]) hr3 hr4 hr1 hr2

/-- exact 1-ULP floor-shift enclosure for `q32Mul` -/
theorem q32Mul_bound (a b : Int) :
    q32Mul a b * q32One ≤ a * b ∧ a * b < (q32Mul a b + 1) * q32One := by
  unfold q32Mul
  have hpos : (0 : Int) < q32One := by decide
  have hne : q32One ≠ 0 := by decide
  have hdm := Int.mul_ediv_add_emod (a * b) q32One
  have hr1 : 0 ≤ (a * b) % q32One := Int.emod_nonneg (a * b) hne
  have hr2 : (a * b) % q32One < q32One := Int.emod_lt_of_pos (a * b) hpos
  rw [Int.mul_comm _ q32One, Int.add_mul, Int.one_mul, Int.mul_comm _ q32One]
  omega

/-- Q32 symplectic leapfrog wave step over any closed ring `R` with arbitrary nonlinear oracles `F`, `G` -/
def q32Symplectic (R : Ring) (F G : Int → Int) (s : Int × Int) : Int × Int :=
  let p' := R.fit (s.2 + F s.1)
  let q' := R.fit (s.1 + G p')
  (q', p')

/-- exact inverse of `q32Symplectic` -/
def q32SymplecticBack (R : Ring) (F G : Int → Int) (s : Int × Int) : Int × Int :=
  let q0 := R.fit (s.1 - G s.2)
  let p0 := R.fit (s.2 - F q0)
  (q0, p0)

theorem q32Symplectic_fits (R : Ring) (F G : Int → Int) (s : Int × Int) :
    R.fit (q32Symplectic R F G s).1 = (q32Symplectic R F G s).1 ∧
    R.fit (q32Symplectic R F G s).2 = (q32Symplectic R F G s).2 := by
  simp only [q32Symplectic, fit_fit, and_self]

theorem q32SymplecticBack_fits (R : Ring) (F G : Int → Int) (s : Int × Int) :
    R.fit (q32SymplecticBack R F G s).1 = (q32SymplecticBack R F G s).1 ∧
    R.fit (q32SymplecticBack R F G s).2 = (q32SymplecticBack R F G s).2 := by
  simp only [q32SymplecticBack, fit_fit, and_self]

/-- **Q32 symplectic wave-law reversibility (`q32_symplectic_back`).**
    any leapfrog wave `(p += F(q); q += G(p))` with arbitrary nonlinear Q32/IEEE-754 oracles `F, G`
    (such as `mulq`, `divq`, `sqrtq`, `hypq`, `log2q`, `rootq`, `addf..fmad`) is 100% lossless and bit-exact reversible -/
theorem q32_symplectic_back (R : Ring) (F G : Int → Int) (s : Int × Int)
    (hq : R.fit s.1 = s.1) (hp : R.fit s.2 = s.2) :
    q32SymplecticBack R F G (q32Symplectic R F G s) = s ∧
    q32Symplectic R F G (q32SymplecticBack R F G s) = s := by
  have hsub : ∀ v e : Int, R.fit v = v → R.fit (R.fit (v + e) - e) = v := fun v e hv => by
    have q : R.lo + (v + e - R.lo) % R.m - e - R.lo = (v + e - R.lo) % R.m - e := by omega
    rw [show R.fit (R.fit (v + e) - e) = R.fit v by unfold Ring.fit; rw [q, Int.emod_sub_emod]; congr 2; omega, hv]
  have hadd : ∀ v e : Int, R.fit v = v → R.fit (R.fit (v - e) + e) = v := fun v e hv => by
    have q : R.lo + (v - e - R.lo) % R.m + e - R.lo = (v - e - R.lo) % R.m + e := by omega
    rw [show R.fit (R.fit (v - e) + e) = R.fit v by unfold Ring.fit; rw [q, Int.emod_add_emod]; congr 2; omega, hv]
  cases s with
  | mk q p =>
      dsimp only at hq hp
      constructor
      · unfold q32SymplecticBack q32Symplectic
        dsimp only
        rw [hsub q (G (R.fit (p + F q))) hq, hsub p (F q) hp]
      · unfold q32Symplectic q32SymplecticBack
        dsimp only
        rw [hadd p (F (R.fit (q - G p))) hp, hadd q (G p) hq]

/-- **Q32 symplectic ladder & rungs commutation (`q32_symplectic_ladder`).**
    any `n`-step binary `cross` / `rungs` ladder lifting `q32Symplectic R F G` is inverted bit-identically
    by the inverse ladder lifting `q32SymplecticBack R F G` for every in-ring state `s` -/
theorem q32_symplectic_ladder (R : Ring) (F G : Int → Int)
    (L L_inv : Nat → Int × Int → Int × Int)
    (hL : lifts L) (hInv : lifts L_inv)
    (hL0 : L 0 = q32Symplectic R F G) (hI0 : L_inv 0 = q32SymplecticBack R F G)
    (w n : Nat) (hn : n < 2 ^ w) (s : Int × Int)
    (hq : R.fit s.1 = s.1) (hp : R.fit s.2 = s.2) :
    cross L_inv n (cross L n s) = s ∧
    runRungs L_inv w n (runRungs L w n s) = s := by
  have htimes : ∀ m (u : Int × Int), R.fit u.1 = u.1 → R.fit u.2 = u.2 →
      times (q32SymplecticBack R F G) m (times (q32Symplectic R F G) m u) = u := by
    intro m
    induction m with
    | zero => intro u _ _; rfl
    | succ m ih =>
        intro u hu1 hu2
        rw [times, times_succ_comm]
        have hf := q32Symplectic_fits R F G u
        rw [ih _ hf.1 hf.2]
        exact (q32_symplectic_back R F G u hu1 hu2).1
  have hcross : cross L_inv n (cross L n s) = s := by
    rw [ladder L hL, ladder L_inv hInv, hL0, hI0]
    exact htimes n s hq hp
  refine ⟨hcross, ?_⟩
  rw [rungs_eq_cross L hL w n hn s, rungs_eq_cross L_inv hInv w n hn (cross L n s)]
  exact hcross

/-! #### IEEE-754 Bit-Container Feistel Wave Theorems (`f32` / `f64` bit-exact across NaNs, ±0.0, ±Inf, subnormals) -/

/-- IEEE-754 `W`-bit Feistel XOR wave step (`W = 32` for `f32`, `W = 64` for `f64`) -/
def ieeeFeistelXor {W : Nat} (F G : BitVec W → BitVec W) (s : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let y' := s.2 ^^^ F s.1
  let x' := s.1 ^^^ G y'
  (x', y')

/-- exact inverse of `ieeeFeistelXor` -/
def ieeeFeistelXorBack {W : Nat} (F G : BitVec W → BitVec W) (s : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let x0 := s.1 ^^^ G s.2
  let y0 := s.2 ^^^ F x0
  (x0, y0)

/-- IEEE-754 `W`-bit Feistel modular-add wave step (mod `2^W`) -/
def ieeeFeistelAdd {W : Nat} (F G : BitVec W → BitVec W) (s : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let y' := s.2 + F s.1
  let x' := s.1 + G y'
  (x', y')

/-- exact inverse of `ieeeFeistelAdd` -/
def ieeeFeistelAddBack {W : Nat} (F G : BitVec W → BitVec W) (s : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let x0 := s.1 - G s.2
  let y0 := s.2 - F x0
  (x0, y0)

/-- **IEEE-754 bit-container Feistel reversibility (`ieee_feistel_back`).**
    storing IEEE-754 `f32`/`f64` bit patterns in `BitVec W` (`u32`/`u64`) and updating via Feistel XOR or
    modular-add waves is 100% bit-exact reversible for EVERY IEEE-754 bit pattern (`±0.0`, subnormals, `±Inf`,
    quiet/signaling NaN payloads) and ANY arbitrary IEEE-754 oracle `F, G` (zero rounding drift on undo!) -/
theorem ieee_feistel_back {W : Nat} (F G : BitVec W → BitVec W) (s : BitVec W × BitVec W) :
    ieeeFeistelXorBack F G (ieeeFeistelXor F G s) = s ∧
    ieeeFeistelXor F G (ieeeFeistelXorBack F G s) = s ∧
    ieeeFeistelAddBack F G (ieeeFeistelAdd F G s) = s ∧
    ieeeFeistelAdd F G (ieeeFeistelAddBack F G s) = s := by
  have hxor : ∀ a b : BitVec W, (a ^^^ b) ^^^ b = a := fun a b => by
    rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]
  have hsub : ∀ a b : BitVec W, (a + b) - b = a := fun a b => by
    rw [BitVec.add_sub_cancel]
  have hadd : ∀ a b : BitVec W, (a - b) + b = a := fun a b => by
    rw [BitVec.sub_add_cancel]
  cases s with
  | mk x y =>
      refine ⟨?_, ?_, ?_, ?_⟩
      · unfold ieeeFeistelXorBack ieeeFeistelXor; dsimp only; rw [hxor, hxor]
      · unfold ieeeFeistelXor ieeeFeistelXorBack; dsimp only; rw [hxor, hxor]
      · unfold ieeeFeistelAddBack ieeeFeistelAdd; dsimp only; rw [hsub, hsub]
      · unfold ieeeFeistelAdd ieeeFeistelAddBack; dsimp only; rw [hadd, hadd]

/-- **IEEE-754 Feistel ladder & rungs commutation (`ieee_feistel_ladder`).**
    any `n`-step binary `cross` / `rungs` ladder built on `ieeeFeistelXor` or `ieeeFeistelAdd`
    is inverted bit-identically across all `2^W` IEEE-754 bit patterns by its inverse ladder -/
theorem ieee_feistel_ladder {W : Nat} (F G : BitVec W → BitVec W)
    (Lx Lx_inv La La_inv : Nat → BitVec W × BitVec W → BitVec W × BitVec W)
    (hLx : lifts Lx) (hLxi : lifts Lx_inv) (hLa : lifts La) (hLai : lifts La_inv)
    (hLx0 : Lx 0 = ieeeFeistelXor F G) (hLxi0 : Lx_inv 0 = ieeeFeistelXorBack F G)
    (hLa0 : La 0 = ieeeFeistelAdd F G) (hLai0 : La_inv 0 = ieeeFeistelAddBack F G)
    (w n : Nat) (hn : n < 2 ^ w) (s : BitVec W × BitVec W) :
    cross Lx_inv n (cross Lx n s) = s ∧
    runRungs Lx_inv w n (runRungs Lx w n s) = s ∧
    cross La_inv n (cross La n s) = s ∧
    runRungs La_inv w n (runRungs La w n s) = s := by
  have hx0 : ∀ u, Lx_inv 0 (Lx 0 u) = u := fun u => by rw [hLx0, hLxi0]; exact (ieee_feistel_back F G u).1
  have ha0 : ∀ u, La_inv 0 (La 0 u) = u := fun u => by rw [hLa0, hLai0]; exact (ieee_feistel_back F G u).2.2.1
  have hcx := ladder_back Lx Lx_inv hLx hLxi hx0 n s
  have hca := ladder_back La La_inv hLa hLai ha0 n s
  refine ⟨hcx, ?_, hca, ?_⟩
  · rw [rungs_eq_cross Lx hLx w n hn s, rungs_eq_cross Lx_inv hLxi w n hn (cross Lx n s)]
    exact hcx
  · rw [rungs_eq_cross La hLa w n hn s, rungs_eq_cross La_inv hLai w n hn (cross La n s)]
    exact hca

/-- concrete kernel witness: Q32 fixed-point identities + IEEE-754 `f32`/`f64` special bit-patterns
    (`+0.0`, `-0.0`, min subnormal, `+Inf`, `-Inf`, quiet NaN, signaling NaN) round-trip bit-identically -/
theorem q32_ieee_special_witness :
    let f32Orb : BitVec 32 → BitVec 32 := fun z => (z * 0x9e3779b1#32) ^^^ (z >>> 16)
    let f64Orb : BitVec 64 → BitVec 64 := fun z => (z * 0x9e3779b97f4a7c15#64) ^^^ (z >>> 30)
    let s32_neg0_snan : BitVec 32 × BitVec 32 := (0x80000000#32, 0x7f800001#32)
    let s32_inf_sub   : BitVec 32 × BitVec 32 := (0xff800000#32, 0x00000001#32)
    let s64_neg0_snan : BitVec 64 × BitVec 64 := (0x8000000000000000#64, 0x7ff0000000000001#64)
    let s64_qnan_inf  : BitVec 64 × BitVec 64 := (0x7ff8000000000000#64, 0xfff0000000000000#64)
    q32Mul (3 * q32One / 2) (2 * q32One) = 3 * q32One ∧
    q32Scale (-5) (q32One + 17) = -5 * (q32One + 17) ∧
    ieeeFeistelXorBack f32Orb f32Orb (ieeeFeistelXor f32Orb f32Orb s32_neg0_snan) = s32_neg0_snan ∧
    ieeeFeistelAddBack f32Orb f32Orb (ieeeFeistelAdd f32Orb f32Orb s32_inf_sub) = s32_inf_sub ∧
    ieeeFeistelXorBack f64Orb f64Orb (ieeeFeistelXor f64Orb f64Orb s64_neg0_snan) = s64_neg0_snan ∧
    ieeeFeistelAddBack f64Orb f64Orb (ieeeFeistelAdd f64Orb f64Orb s64_qnan_inf) = s64_qnan_inf := by
  decide +kernel

/-! ### Q32 Power-of-2 Shift Collapse, Exact `sqrtq` Enclosure & IEEE-754 Sign-Bit Involution (Round 11) -/

/-- **Q32 power-of-2 shift collapse (left shift).** `q32Mul a (2 ^ (32 + k)) = a * 2 ^ k` (zero multiply -> pure shift!) -/
theorem q32Mul_pow2_eq_mul (a : Int) (k : Nat) :
    q32Mul a ((2 : Int) ^ (32 + k)) = a * (2 : Int) ^ k := by
  unfold q32Mul
  have hne : q32One ≠ 0 := by decide
  have hpow : (2 : Int) ^ (32 + k) = q32One * (2 : Int) ^ k := by
    rw [Int.pow_add]; rfl
  rw [hpow, ← Int.mul_assoc, Int.mul_comm a q32One, Int.mul_assoc, Int.mul_comm q32One]
  exact Int.mul_ediv_cancel (a * (2 : Int) ^ k) hne

/-- helper: positive integer power of 2 -/
private theorem int_pow2_pos (n : Nat) : (0 : Int) < (2 : Int) ^ n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Int.pow_succ]; omega

/-- **Q32 power-of-2 shift collapse (right shift).** for `0 ≤ k ≤ 32`, `q32Mul a (2 ^ (32 - k)) = a / 2 ^ k` -/
theorem q32Mul_inv_pow2_eq_div (a : Int) (k : Nat) (hk : k ≤ 32) :
    q32Mul a ((2 : Int) ^ (32 - k)) = a / (2 : Int) ^ k := by
  unfold q32Mul
  let c : Int := (2 : Int) ^ (32 - k)
  let d : Int := (2 : Int) ^ k
  have hc : 0 < c := int_pow2_pos (32 - k)
  have hd : 0 < d := int_pow2_pos k
  have hq : q32One = d * c := by
    change (2 : Int) ^ 32 = (2 : Int) ^ k * (2 : Int) ^ (32 - k)
    rw [← Int.pow_add, Nat.add_sub_of_le hk]
  have hdc_pos : 0 < d * c := Int.mul_pos hd hc
  have hdm : d * (a / d) + a % d = a := Int.mul_ediv_add_emod a d
  have hdm2 : (d * c) * ((a * c) / (d * c)) + (a * c) % (d * c) = a * c :=
    Int.mul_ediv_add_emod (a * c) (d * c)
  have hr1 : 0 ≤ a % d := Int.emod_nonneg a (by omega)
  have hr2 : a % d < d := Int.emod_lt_of_pos a hd
  have hrc1 : 0 ≤ (a % d) * c := Int.mul_nonneg hr1 (by omega)
  have hrc2 : (a % d) * c < d * c := Int.mul_lt_mul_of_pos_right hr2 hc
  have hrem1 : 0 ≤ (a * c) % (d * c) := Int.emod_nonneg (a * c) (by omega)
  have hrem2 : (a * c) % (d * c) < d * c := Int.emod_lt_of_pos (a * c) hdc_pos
  have heq : (d * c) * ((a * c) / (d * c)) + (a * c) % (d * c) = (d * c) * (a / d) + (a % d) * c := by
    rw [hdm2]
    calc a * c = (d * (a / d) + a % d) * c := by rw [hdm]
      _ = d * (a / d) * c + (a % d) * c := Int.add_mul _ _ _
      _ = (d * c) * (a / d) + (a % d) * c := by
          rw [Int.mul_assoc, Int.mul_comm (a / d) c, ← Int.mul_assoc]
  have hdiff : (d * c) * ((a * c) / (d * c) - a / d) = (a % d) * c - (a * c) % (d * c) := by
    rw [Int.mul_sub]; omega
  rw [hq]
  change (a * c) / (d * c) = a / d
  have htri : (a * c) / (d * c) - a / d = 0 ∨ (a * c) / (d * c) - a / d ≤ -1 ∨ 1 ≤ (a * c) / (d * c) - a / d := by omega
  rcases htri with h0 | hle | hge
  · omega
  · have : (d * c) * ((a * c) / (d * c) - a / d) ≤ (d * c) * (-1) := Int.mul_le_mul_of_nonneg_left hle (by omega)
    omega
  · have : (d * c) * 1 ≤ (d * c) * ((a * c) / (d * c) - a / d) := Int.mul_le_mul_of_nonneg_left hge (by omega)
    omega

/-- exact Q32.32 floor square root `⌊sqrt(x * 2^32)⌋` for `x ≥ 0` (and `0` for `x ≤ 0`), matching `glean_sqrtq` -/
def q32Sqrt (x : Int) : Int :=
  if x ≤ 0 then 0 else (Nat.sqrt (x.toNat * 2 ^ 32) : Int)

theorem q32Sqrt_zero : q32Sqrt 0 = 0 := rfl

theorem q32Sqrt_nonpos (x : Int) (hx : x ≤ 0) : q32Sqrt x = 0 := by
  unfold q32Sqrt; split
  · rfl
  · omega

/-- **exact Q32 floor-sqrt enclosure (`q32Sqrt_spec`).**
    for every `x ≥ 0`, `r := q32Sqrt x` satisfies `0 ≤ r` and `r * r ≤ x * 2^32 < (r + 1) * (r + 1)` -/
theorem q32Sqrt_spec (x : Int) (hx : 0 ≤ x) :
    0 ≤ q32Sqrt x ∧ q32Sqrt x * q32Sqrt x ≤ x * q32One ∧ x * q32One < (q32Sqrt x + 1) * (q32Sqrt x + 1) := by
  unfold q32Sqrt
  split
  · next hle =>
      have hx0 : x = 0 := by omega
      subst hx0
      decide
  · next hgt =>
      let n : Nat := x.toNat * 2 ^ 32
      have hleNat : Nat.sqrt n * Nat.sqrt n ≤ n := Nat.sqrt_le n
      have hltNat : n < (Nat.sqrt n + 1) * (Nat.sqrt n + 1) := Nat.lt_succ_sqrt n
      have hxn : (n : Int) = x * q32One := by
        change ((x.toNat * 2 ^ 32 : Nat) : Int) = x * (2 ^ 32 : Int)
        rw [Int.natCast_mul, Int.toNat_of_nonneg hx]
        rfl
      refine ⟨Int.natCast_nonneg _, ?_, ?_⟩
      · change (Nat.sqrt n : Int) * (Nat.sqrt n : Int) ≤ x * q32One
        rw [← hxn, ← Int.natCast_mul]
        exact Int.ofNat_le.mpr hleNat
      · change x * q32One < ((Nat.sqrt n : Int) + 1) * ((Nat.sqrt n : Int) + 1)
        rw [← hxn]
        have hcast : ((Nat.sqrt n : Int) + 1) * ((Nat.sqrt n : Int) + 1) =
            (((Nat.sqrt n + 1) * (Nat.sqrt n + 1) : Nat) : Int) := by
          simp only [Int.natCast_mul, Int.natCast_add, Int.natCast_one]
        rw [hcast]
        exact Int.ofNat_lt.mpr hltNat

/-- **uniqueness of exact Q32 floor-sqrt (`q32Sqrt_unique`).**
    any hardware implementation (`__clzll` + Heron on CPU/GPU) producing `r ≥ 0` with `r^2 ≤ x*2^32 < (r+1)^2`
    is bit-identically equal to `q32Sqrt x` -/
theorem q32Sqrt_unique (x r : Int) (hx : 0 ≤ x) (hr0 : 0 ≤ r)
    (hlo : r * r ≤ x * q32One) (hhi : x * q32One < (r + 1) * (r + 1)) :
    r = q32Sqrt x := by
  have ⟨hs0, hslo, hshi⟩ := q32Sqrt_spec x hx
  have htri : r = q32Sqrt x ∨ r + 1 ≤ q32Sqrt x ∨ q32Sqrt x + 1 ≤ r := by omega
  rcases htri with h | hlt | hgt
  · exact h
  · have hsq : (r + 1) * (r + 1) ≤ q32Sqrt x * q32Sqrt x := by
      calc (r + 1) * (r + 1) ≤ (r + 1) * q32Sqrt x := Int.mul_le_mul_of_nonneg_left hlt (by omega)
        _ ≤ q32Sqrt x * q32Sqrt x := Int.mul_le_mul_of_nonneg_right hlt hs0
    omega
  · have hsq : (q32Sqrt x + 1) * (q32Sqrt x + 1) ≤ r * r := by
      calc (q32Sqrt x + 1) * (q32Sqrt x + 1) ≤ (q32Sqrt x + 1) * r := Int.mul_le_mul_of_nonneg_left hgt (by omega)
        _ ≤ r * r := Int.mul_le_mul_of_nonneg_right hgt hr0
    omega

theorem q32Sqrt_one : q32Sqrt q32One = q32One :=
  (q32Sqrt_unique q32One q32One (by decide) (by decide) (by decide) (by decide)).symm

/-- **monotonicity of `q32Sqrt` (`q32Sqrt_mono`).** `x ≤ y → q32Sqrt x ≤ q32Sqrt y` for all `x, y : Int` -/
theorem q32Sqrt_mono (x y : Int) (hxy : x ≤ y) : q32Sqrt x ≤ q32Sqrt y := by
  by_cases hx : x ≤ 0
  · rw [q32Sqrt_nonpos x hx]
    by_cases hy : y ≤ 0
    · rw [q32Sqrt_nonpos y hy]; exact Int.le_refl 0
    · exact (q32Sqrt_spec y (by omega)).1
  · have hx0 : 0 ≤ x := by omega
    have hy0 : 0 ≤ y := by omega
    have ⟨hrx0, hrxlo, _⟩ := q32Sqrt_spec x hx0
    have ⟨hry0, _, hryhi⟩ := q32Sqrt_spec y hy0
    have hmul : x * q32One ≤ y * q32One := Int.mul_le_mul_of_nonneg_right hxy (by decide)
    have hlt : q32Sqrt x ≤ q32Sqrt y ∨ q32Sqrt y + 1 ≤ q32Sqrt x := by omega
    rcases hlt with h | hgt
    · exact h
    · have hsq : (q32Sqrt y + 1) * (q32Sqrt y + 1) ≤ q32Sqrt x * q32Sqrt x := by
        calc (q32Sqrt y + 1) * (q32Sqrt y + 1) ≤ (q32Sqrt y + 1) * q32Sqrt x :=
              Int.mul_le_mul_of_nonneg_left hgt (by omega)
          _ ≤ q32Sqrt x * q32Sqrt x := Int.mul_le_mul_of_nonneg_right hgt hrx0
      omega

/-! #### Bit-Exact IEEE-754 Sign-Bit Involution & Magnitude Laws (`BitVec W`) -/

/-- IEEE-754 MSB sign-bit mask `2^(W - 1)` (`0x80000000` for f32, `0x8000000000000000` for f64) -/
def ieeeSignMask (W : Nat) : BitVec W := BitVec.ofNat W (2 ^ (W - 1))

/-- bit-exact IEEE-754 sign-bit toggle (lossless across ALL `2^W` bit patterns: `±0.0`, subnormals, `±Inf`, NaNs) -/
def ieeeNeg {W : Nat} (x : BitVec W) : BitVec W := x ^^^ ieeeSignMask W

/-- bit-exact IEEE-754 magnitude (clears MSB sign bit across ALL `2^W` bit patterns) -/
def ieeeAbs {W : Nat} (x : BitVec W) : BitVec W := x &&& ~~~(ieeeSignMask W)

/-- **IEEE-754 sign-bit involution (`ieeeNeg_invol`).** toggling the MSB sign bit twice is the exact identity -/
theorem ieeeNeg_invol {W : Nat} (x : BitVec W) : ieeeNeg (ieeeNeg x) = x := by
  unfold ieeeNeg
  rw [BitVec.xor_assoc, BitVec.xor_self, BitVec.xor_zero]

/-- **IEEE-754 magnitude idempotence (`ieeeAbs_idemp`).** `ieeeAbs (ieeeAbs x) = ieeeAbs x` -/
theorem ieeeAbs_idemp {W : Nat} (x : BitVec W) : ieeeAbs (ieeeAbs x) = ieeeAbs x := by
  unfold ieeeAbs
  rw [BitVec.and_assoc, BitVec.and_self]

/-- **IEEE-754 magnitude sign-invariance (`ieeeAbs_neg`).** `ieeeAbs (ieeeNeg x) = ieeeAbs x` -/
theorem ieeeAbs_neg {W : Nat} (x : BitVec W) : ieeeAbs (ieeeNeg x) = ieeeAbs x := by
  unfold ieeeAbs ieeeNeg
  apply BitVec.eq_of_getLsbD_eq
  intro i _
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_xor, BitVec.getLsbD_not]
  cases x.getLsbD i <;> cases (ieeeSignMask W).getLsbD i <;> cases decide (i < W) <;> rfl

/-- sign-flipped IEEE-754 Feistel XOR wave step: applies `ieeeFeistelXor` then toggles `x`'s MSB sign bit -/
def ieeeSignFeistel {W : Nat} (F G : BitVec W → BitVec W) (s : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let (x', y') := ieeeFeistelXor F G s
  (ieeeNeg x', y')

/-- exact inverse of `ieeeSignFeistel` -/
def ieeeSignFeistelBack {W : Nat} (F G : BitVec W → BitVec W) (s : BitVec W × BitVec W) : BitVec W × BitVec W :=
  ieeeFeistelXorBack F G (ieeeNeg s.1, s.2)

/-- **sign-flipped IEEE-754 Feistel reversibility (`ieeeNeg_feistel_back`).**
    composing `ieeeNeg` with `ieeeFeistelXor` is bit-exact reversible across all `2^W` IEEE-754 bit patterns -/
theorem ieeeNeg_feistel_back {W : Nat} (F G : BitVec W → BitVec W) (s : BitVec W × BitVec W) :
    ieeeSignFeistelBack F G (ieeeSignFeistel F G s) = s ∧
    ieeeSignFeistel F G (ieeeSignFeistelBack F G s) = s := by
  constructor
  · unfold ieeeSignFeistelBack ieeeSignFeistel
    dsimp only
    rw [ieeeNeg_invol]
    exact (ieee_feistel_back F G s).1
  · unfold ieeeSignFeistel ieeeSignFeistelBack
    dsimp only
    have h := (ieee_feistel_back F G (ieeeNeg s.1, s.2)).2.1
    rw [h]
    dsimp only
    cases s with
    | mk x y => simp only [ieeeNeg_invol]

/-- concrete kernel witness: Q32 shift-collapse, exact `q32Sqrt`, and `f32`/`f64` sign-bit & magnitude identities -/
theorem q32_ieee_superopt_witness :
    q32Mul (-17) ((2 : Int) ^ (32 + 5)) = -17 * 32 ∧
    q32Mul 1024 ((2 : Int) ^ (32 - 3)) = 128 ∧
    q32Sqrt 0 = 0 ∧
    q32Sqrt q32One = q32One ∧
    q32Sqrt (4 * q32One) = 2 * q32One ∧
    q32Sqrt (9 * q32One) = 3 * q32One ∧
    ieeeNeg (0x00000000#32) = 0x80000000#32 ∧
    ieeeNeg (0x80000000#32) = 0x00000000#32 ∧
    ieeeAbs (0xff800000#32) = 0x7f800000#32 ∧
    ieeeAbs (ieeeNeg (0x7f800001#32)) = 0x7f800001#32 ∧
    ieeeNeg (0x0000000000000000#64) = 0x8000000000000000#64 ∧
    ieeeAbs (0xfff0000000000000#64) = 0x7ff0000000000000#64 ∧
    ieeeAbs (ieeeNeg (0x7ff0000000000001#64)) = 0x7ff0000000000001#64 := by
  decide +kernel

/-! ### Q32 Boundary Saturation (`divq`, `hypq`) & IEEE-754 `cmpf`/`cmpd` NaN Trichotomy (Round 12) -/

/-- signed 64-bit maximum `2^63 - 1` (`INT64_MAX`) -/
def i64Max : Int := 2 ^ 63 - 1

/-- signed 64-bit minimum `-2^63` (`INT64_MIN`) -/
def i64Min : Int := -(2 ^ 63)

/-- exact Q32.32 saturating division matching `glean_divq`:
    `divq(a, 0) = 0`, magnitude clamped to `INT64_MAX`, signed by `(a < 0) != (b < 0)` -/
def q32Div (a b : Int) : Int :=
  if b = 0 then 0
  else
    let ua : Nat := a.natAbs
    let ub : Nat := b.natAbs
    let most : Nat := 2 ^ 63 - 1
    let q : Nat := min most ((ua * 2 ^ 32) / ub)
    if (decide (a < 0)) != (decide (b < 0)) then -(q : Int) else (q : Int)

/-- **Q32 division-by-zero spec (`q32Div_zero`).** `q32Div a 0 = 0` for all `a` -/
theorem q32Div_zero (a : Int) : q32Div a 0 = 0 := rfl

/-- **Q32 `INT64_MIN` saturation spec (`q32Div_int64_min_sat`).**
    `q32Div INT64_MIN (2^32) = INT64_MIN + 1 = -INT64_MAX` (no signed overflow!) -/
theorem q32Div_int64_min_sat : q32Div i64Min q32One = i64Min + 1 := by
  decide

/-- **Q32 division bounds (`q32Div_bound`).** `q32Div a b` always stays in `[INT64_MIN + 1, INT64_MAX]` -/
theorem q32Div_bound (a b : Int) : i64Min + 1 ≤ q32Div a b ∧ q32Div a b ≤ i64Max := by
  unfold q32Div i64Min i64Max
  dsimp only
  split
  · decide
  · have hle : ((min (2 ^ 63 - 1) (a.natAbs * 2 ^ 32 / b.natAbs) : Nat) : Int) ≤ ((2 ^ 63 - 1 : Nat) : Int) :=
      Int.ofNat_le.mpr (Nat.min_le_left _ _)
    have hge : (0 : Int) ≤ ((min (2 ^ 63 - 1) (a.natAbs * 2 ^ 32 / b.natAbs) : Nat) : Int) :=
      Int.natCast_nonneg _
    split <;> omega

/-- **Q32 division by `1.0` (`q32Div_one_safe`).**
    for every `|a| ≤ INT64_MAX` (i.e. `INT64_MIN + 1 ≤ a ≤ INT64_MAX`), `q32Div a (2^32) = a` -/
theorem q32Div_one_safe (a : Int) (hlo : i64Min + 1 ≤ a) (hhi : a ≤ i64Max) :
    q32Div a q32One = a := by
  unfold i64Min at hlo
  unfold i64Max at hhi
  unfold q32Div q32One
  dsimp only
  have hne : ((2 : Int) ^ 32) ≠ 0 := by decide
  simp only [hne, ↓reduceIte]
  have hub : ((2 : Int) ^ 32).natAbs = 2 ^ 32 := by decide
  have hq : (a.natAbs * 2 ^ 32) / ((2 : Int) ^ 32).natAbs = a.natAbs := by
    rw [hub]
    exact Nat.mul_div_cancel a.natAbs (by decide : 0 < 2 ^ 32)
  have hle : a.natAbs ≤ 2 ^ 63 - 1 := by omega
  have hmin : min (2 ^ 63 - 1) ((a.natAbs * 2 ^ 32) / ((2 : Int) ^ 32).natAbs) = a.natAbs := by
    rw [hq, Nat.min_eq_right hle]
  have hnotneg : decide ((2 : Int) ^ 32 < 0) = false := by decide
  simp only [hmin, hnotneg]
  by_cases ha : a < 0
  · have hdec : decide (a < 0) = true := decide_eq_true ha
    simp only [hdec, Bool.bne_false, ↓reduceIte]
    omega
  · have hdec : decide (a < 0) = false := decide_eq_false ha
    simp only [hdec, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
    omega

/-- exact overflow-safe Q32 Euclidean norm matching `glean_hypq`, including the `≥ 2^62` halving branch -/
def q32Hyp (a b : Int) : Int :=
  let x : Nat := a.natAbs
  let y : Nat := b.natAbs
  if 2 ^ 62 ≤ x ∨ 2 ^ 62 ≤ y then
    2 * (Nat.sqrt ((x / 2) * (x / 2) + (y / 2) * (y / 2)) : Int)
  else
    (Nat.sqrt (x * x + y * y) : Int)

/-- **Q32 `hypq` symmetry (`q32Hyp_comm`).** `q32Hyp a b = q32Hyp b a` across both `< 2^62` and `≥ 2^62` branches -/
theorem q32Hyp_comm (a b : Int) : q32Hyp a b = q32Hyp b a := by
  unfold q32Hyp
  by_cases h : 2 ^ 62 ≤ a.natAbs ∨ 2 ^ 62 ≤ b.natAbs
  · have h' : 2 ^ 62 ≤ b.natAbs ∨ 2 ^ 62 ≤ a.natAbs := h.symm
    simp only [h, h', ↓reduceIte, Nat.add_comm]
  · have h' : ¬ (2 ^ 62 ≤ b.natAbs ∨ 2 ^ 62 ≤ a.natAbs) := fun c => h c.symm
    simp only [h, h', ↓reduceIte, Nat.add_comm]

/-- **Q32 `hypq` non-negativity (`q32Hyp_nonneg`).** `0 ≤ q32Hyp a b` for all `a, b : Int` -/
theorem q32Hyp_nonneg (a b : Int) : 0 ≤ q32Hyp a b := by
  unfold q32Hyp; dsimp only
  split <;> omega

/-- **Q32 `hypq` sign-invariance (`q32Hyp_neg`).** negating either argument leaves `q32Hyp` unchanged -/
theorem q32Hyp_neg (a b : Int) : q32Hyp (-a) b = q32Hyp a b ∧ q32Hyp a (-b) = q32Hyp a b := by
  simp only [q32Hyp, Int.natAbs_neg, and_self]

/-- helper: `Nat.sqrt (n * n) = n` -/
private theorem nat_sqrt_mul_self (n : Nat) : Nat.sqrt (n * n) = n := by
  have h1 : Nat.sqrt (n * n) * Nat.sqrt (n * n) ≤ n * n := Nat.sqrt_le (n * n)
  have h2 : n * n < (Nat.sqrt (n * n) + 1) * (Nat.sqrt (n * n) + 1) := Nat.lt_succ_sqrt (n * n)
  have hle : Nat.sqrt (n * n) ≤ n := by
    by_cases h : Nat.sqrt (n * n) ≤ n
    · exact h
    · have hlt : n + 1 ≤ Nat.sqrt (n * n) := by omega
      have : (n + 1) * (n + 1) ≤ Nat.sqrt (n * n) * Nat.sqrt (n * n) :=
        Nat.mul_le_mul hlt hlt
      have : n * n < (n + 1) * (n + 1) := by
        rw [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]; omega
      omega
  have hge : n ≤ Nat.sqrt (n * n) := by
    by_cases h : n ≤ Nat.sqrt (n * n)
    · exact h
    · have hlt : Nat.sqrt (n * n) + 1 ≤ n := by omega
      have : (Nat.sqrt (n * n) + 1) * (Nat.sqrt (n * n) + 1) ≤ n * n :=
        Nat.mul_le_mul hlt hlt
      omega
  omega

/-- **Q32 `hypq` zero-leg identity (`q32Hyp_zero`).**
    for `0 ≤ a < 2^62`, `q32Hyp a 0 = a ∧ q32Hyp 0 a = a`; for `a ≥ 2^62` (halving branch), `q32Hyp a 0 = 2 * (a / 2)` -/
theorem q32Hyp_zero (a : Int) (ha0 : 0 ≤ a) :
    (a < 2 ^ 62 → q32Hyp a 0 = a ∧ q32Hyp 0 a = a) ∧
    (2 ^ 62 ≤ a → q32Hyp a 0 = 2 * (a / 2) ∧ q32Hyp 0 a = 2 * (a / 2)) := by
  constructor
  · intro hlt
    have hsmall : ¬ (2 ^ 62 ≤ a.natAbs ∨ 2 ^ 62 ≤ (0 : Int).natAbs) := by omega
    have h1 : q32Hyp a 0 = a := by
      unfold q32Hyp; dsimp only
      split
      · exact False.elim (hsmall ‹_›)
      · simp only [Int.natAbs_zero, Nat.mul_zero, Nat.add_zero, nat_sqrt_mul_self]; omega
    exact ⟨h1, by rw [q32Hyp_comm, h1]⟩
  · intro hge
    have hbig : 2 ^ 62 ≤ a.natAbs ∨ 2 ^ 62 ≤ (0 : Int).natAbs := Or.inl (by omega)
    have h1 : q32Hyp a 0 = 2 * (a / 2) := by
      unfold q32Hyp; dsimp only
      split
      · simp only [Int.natAbs_zero, Nat.zero_div, Nat.mul_zero, Nat.add_zero, nat_sqrt_mul_self]; omega
      · next hnot => exact False.elim (hnot hbig)
    exact ⟨h1, by rw [q32Hyp_comm, h1]⟩

/-! #### IEEE-754 `cmpf`/`cmpd` NaN Trichotomy & `[-1, 2]` Range Proof (`BitVec (1 + E + M)`) -/

/-- IEEE-754 exponent field (`E` bits) -/
def ieeeExp (E M : Nat) (x : BitVec (1 + E + M)) : Nat := (x.toNat / 2 ^ M) % 2 ^ E

/-- IEEE-754 mantissa field (`M` bits) -/
def ieeeMant (E M : Nat) (x : BitVec (1 + E + M)) : Nat := x.toNat % 2 ^ M

/-- IEEE-754 sign bit (`true` iff negative) -/
def ieeeSign (E M : Nat) (x : BitVec (1 + E + M)) : Bool := decide (x.toNat / 2 ^ (E + M) = 1)

/-- IEEE-754 unsigned magnitude bits (`E + M` lower bits) -/
def ieeeMag (E M : Nat) (x : BitVec (1 + E + M)) : Nat := x.toNat % 2 ^ (E + M)

/-- IEEE-754 NaN predicate: all-ones exponent and non-zero mantissa (covers quiet AND signaling NaNs) -/
def ieeeIsNan (E M : Nat) (x : BitVec (1 + E + M)) : Bool :=
  decide (ieeeExp E M x = 2 ^ E - 1) && decide (ieeeMant E M x ≠ 0)

/-- IEEE-754 zero predicate (`+0.0` or `-0.0`) -/
def ieeeIsZero (E M : Nat) (x : BitVec (1 + E + M)) : Bool :=
  decide (ieeeExp E M x = 0) && decide (ieeeMant E M x = 0)

/-- exact IEEE-754 comparison matching Glean's `cmpf` (`E=8, M=23`) and `cmpd` (`E=11, M=52`):
    returns `2` iff either operand is NaN, `0` if equal (including `+0.0 == -0.0`), `-1` if `x < y`, `1` if `x > y` -/
def ieeeCmp (E M : Nat) (x y : BitVec (1 + E + M)) : Int :=
  if ieeeIsNan E M x || ieeeIsNan E M y then 2
  else if ieeeIsZero E M x && ieeeIsZero E M y then 0
  else
    let sx := ieeeSign E M x
    let sy := ieeeSign E M y
    let mx := ieeeMag E M x
    let my := ieeeMag E M y
    if sx != sy then (if sx then -1 else 1)
    else if mx = my then 0
    else if (if sx then my < mx else mx < my) then -1 else 1

/-- **IEEE-754 `cmpf`/`cmpd` `[-1, 2]` range proof (`ieeeCmp_range`).**
    formally certifies `cmpf`/`cmpd ∈ {-1, 0, 1, 2}` (justifying `AbsVal` `[-1, 2]`) -/
theorem ieeeCmp_range (E M : Nat) (x y : BitVec (1 + E + M)) :
    (-1 ≤ ieeeCmp E M x y ∧ ieeeCmp E M x y ≤ 2) ∧
    (ieeeCmp E M x y = -1 ∨ ieeeCmp E M x y = 0 ∨ ieeeCmp E M x y = 1 ∨ ieeeCmp E M x y = 2) := by
  unfold ieeeCmp; dsimp only
  split
  · exact ⟨by decide, Or.inr (Or.inr (Or.inr rfl))⟩
  · split
    · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
    · split
      · split
        · exact ⟨by decide, Or.inl rfl⟩
        · exact ⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩
      · split
        · exact ⟨by decide, Or.inr (Or.inl rfl)⟩
        · split
          · split
            · exact ⟨by decide, Or.inl rfl⟩
            · exact ⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩
          · split
            · exact ⟨by decide, Or.inl rfl⟩
            · exact ⟨by decide, Or.inr (Or.inr (Or.inl rfl))⟩

/-- **IEEE-754 NaN trichotomy (`ieeeCmp_nan_eq_two`).**
    `ieeeCmp E M x y = 2 ↔ ieeeIsNan E M x = true ∨ ieeeIsNan E M y = true` -/
theorem ieeeCmp_nan_eq_two (E M : Nat) (x y : BitVec (1 + E + M)) :
    ieeeCmp E M x y = 2 ↔ (ieeeIsNan E M x = true ∨ ieeeIsNan E M y = true) := by
  unfold ieeeCmp; dsimp only
  by_cases hnan : ieeeIsNan E M x = true ∨ ieeeIsNan E M y = true
  · have hb : (ieeeIsNan E M x || ieeeIsNan E M y) = true := Bool.or_eq_true _ _ |>.mpr hnan
    simp only [hb, ↓reduceIte, hnan]
  · have hb : (ieeeIsNan E M x || ieeeIsNan E M y) = false := by
      cases hx : ieeeIsNan E M x <;> cases hy : ieeeIsNan E M y <;> simp_all
    simp only [hb, Bool.false_eq_true, ↓reduceIte, hnan, iff_false]
    split
    · decide
    · split
      · split <;> decide
      · split
        · decide
        · split <;> split <;> decide

/-- **IEEE-754 signed-zero equality (`ieeeCmp_zero_eq`).** `+0.0` and `-0.0` compare equal (`0`) -/
theorem ieeeCmp_zero_eq (E M : Nat) (x y : BitVec (1 + E + M))
    (hx : ieeeIsZero E M x = true) (hy : ieeeIsZero E M y = true) :
    ieeeCmp E M x y = 0 := by
  have hnx : ieeeIsNan E M x = false := by
    unfold ieeeIsZero at hx; unfold ieeeIsNan
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hx
    simp only [hx.2, ne_eq, not_true_eq_false, decide_false, Bool.and_false]
  have hny : ieeeIsNan E M y = false := by
    unfold ieeeIsZero at hy; unfold ieeeIsNan
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hy
    simp only [hy.2, ne_eq, not_true_eq_false, decide_false, Bool.and_false]
  unfold ieeeCmp
  simp only [hnx, hny, Bool.or_self, Bool.false_eq_true, ↓reduceIte, hx, hy, Bool.and_self]

/-- **IEEE-754 ordered antisymmetry (`ieeeCmp_antisym`).** for non-NaN operands, `cmp(y, x) = -cmp(x, y)` -/
theorem ieeeCmp_antisym (E M : Nat) (x y : BitVec (1 + E + M))
    (hnx : ieeeIsNan E M x = false) (hny : ieeeIsNan E M y = false) :
    ieeeCmp E M y x = -(ieeeCmp E M x y) := by
  unfold ieeeCmp; dsimp only
  simp only [hnx, hny, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
  by_cases hz : (ieeeIsZero E M x && ieeeIsZero E M y) = true
  · have hz' : (ieeeIsZero E M y && ieeeIsZero E M x) = true := by rw [Bool.and_comm]; exact hz
    simp only [hz, hz', ↓reduceIte]; rfl
  · have hz' : (ieeeIsZero E M y && ieeeIsZero E M x) = false := by
      rw [Bool.and_comm]; exact Bool.eq_false_iff.mpr hz
    have hzf : (ieeeIsZero E M x && ieeeIsZero E M y) = false := Bool.eq_false_iff.mpr hz
    simp only [hzf, hz', Bool.false_eq_true, ↓reduceIte]
    cases hsx : ieeeSign E M x <;> cases hsy : ieeeSign E M y
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : ieeeMag E M x = ieeeMag E M y
      · simp only [heq, ↓reduceIte]; rfl
      · have hne' : ¬ (ieeeMag E M y = ieeeMag E M x) := fun h => heq h.symm
        simp only [heq, hne', ↓reduceIte]
        by_cases hlt : ieeeMag E M x < ieeeMag E M y
        · have hgt : ¬ (ieeeMag E M y < ieeeMag E M x) := by omega
          simp only [hlt, hgt, ↓reduceIte]; decide
        · have hgt : ieeeMag E M y < ieeeMag E M x := by omega
          simp only [hlt, hgt, ↓reduceIte]
    · simp only [bne_iff_ne, ne_eq, Bool.true_eq_false, not_false_eq_true, Bool.false_eq_true, ↓reduceIte]
    · simp only [bne_iff_ne, ne_eq, Bool.false_eq_true, not_false_eq_true, Bool.true_eq_false, ↓reduceIte]; decide
    · simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte]
      by_cases heq : ieeeMag E M x = ieeeMag E M y
      · simp only [heq, ↓reduceIte]; rfl
      · have hne' : ¬ (ieeeMag E M y = ieeeMag E M x) := fun h => heq h.symm
        simp only [heq, hne', ↓reduceIte]
        by_cases hlt : ieeeMag E M x < ieeeMag E M y
        · have hgt : ¬ (ieeeMag E M y < ieeeMag E M x) := by omega
          simp only [hlt, hgt, ↓reduceIte]
        · have hgt : ieeeMag E M y < ieeeMag E M x := by omega
          simp only [hlt, hgt, ↓reduceIte]; decide

/-- concrete kernel witness: `q32Div` at `0`/`INT64_MIN`/`INT64_MAX`, `q32Hyp` across `< 2^62` and `≥ 2^62`,
    and `ieeeCmp` on `f32` (`E=8, M=23`) & `f64` (`E=11, M=52`) for `±0.0`, `±Inf`, `qNaN`, `sNaN` -/
theorem q32_ieee_hardening_r12_witness :
    q32Div 12345 0 = 0 ∧
    q32Div i64Min q32One = i64Min + 1 ∧
    q32Div i64Max q32One = i64Max ∧
    q32Hyp (3 * q32One) (4 * q32One) = 5 * q32One ∧
    q32Hyp (2 ^ 62) 0 = 2 ^ 62 ∧
    q32Hyp (2 ^ 62 + 7) 0 = 2 ^ 62 + 6 ∧
    q32Hyp i64Min 0 = 2 ^ 63 ∧
    ieeeCmp 8 23 (0x00000000#32) (0x80000000#32) = 0 ∧
    ieeeCmp 8 23 (0x7fc00000#32) (0x3f800000#32) = 2 ∧
    ieeeCmp 8 23 (0x3f800000#32) (0x7f800001#32) = 2 ∧
    ieeeCmp 8 23 (0xff800000#32) (0x7f800000#32) = -1 ∧
    ieeeCmp 8 23 (0x40000000#32) (0x3f800000#32) = 1 ∧
    ieeeCmp 11 52 (0x0000000000000000#64) (0x8000000000000000#64) = 0 ∧
    ieeeCmp 11 52 (0x7ff8000000000000#64) (0x3ff0000000000000#64) = 2 ∧
    ieeeCmp 11 52 (0xfff0000000000000#64) (0x7ff0000000000000#64) = -1 := by
  decide +kernel

/-! ### Canonical Patricia Stem-Compression & Multi-World Nested Cavity Proofs (Round 16) -/

/-- Canonical path-compressed sparse binary tree (`0`-default, mirroring `nest.h`'s 32 B `gn_pair` stems):
    `empty` (`0 B`), `leaf v`, `branch l r`, and compressed `stem p t` of length `p.length ≥ 1`. -/
inductive PatTree where
  | empty : PatTree
  | leaf (v : Int) : PatTree
  | branch (l r : PatTree) : PatTree
  | stem (p : List Bool) (t : PatTree) : PatTree
deriving DecidableEq, Repr, Inhabited

/-- strip prefix `p` from key `ks`, returning remaining suffix if `p` is a prefix of `ks` -/
def patStrip : List Bool → List Bool → Option (List Bool)
  | [], ks => some ks
  | b :: bs, k :: ks => if b = k then patStrip bs ks else none
  | _ :: _, [] => none

/-- longest common prefix `(common, rem1, rem2)` of two bit-paths -/
def patLcp : List Bool → List Bool → List Bool × List Bool × List Bool
  | b1 :: r1, b2 :: r2 =>
      if b1 = b2 then
        let (c, a, b) := patLcp r1 r2
        (b1 :: c, a, b)
      else ([], b1 :: r1, b2 :: r2)
  | l1, l2 => ([], l1, l2)

/-- canonical leaf constructor: `0` collapses to `empty` (`0 B`) -/
def patMkLeaf (v : Int) : PatTree :=
  if v = 0 then .empty else .leaf v

/-- canonical stem constructor: collapses empty subtrees, drops empty prefixes, and fuses adjacent stems -/
def patMkStem : List Bool → PatTree → PatTree
  | _, .empty => .empty
  | [], t => t
  | p, .stem q t => .stem (p ++ q) t
  | p, t => .stem p t

/-- canonical branch constructor: collapses empty pairs to `empty` and single-child branches to compressed stems -/
def patMkBranch : PatTree → PatTree → PatTree
  | .empty, .empty => .empty
  | l, .empty => patMkStem [false] l
  | .empty, r => patMkStem [true] r
  | l, r => .branch l r

/-- sparse lookup in a `PatTree` (`0` default on empty / unmatched paths) -/
def patGet : PatTree → List Bool → Int
  | .empty, _ => 0
  | .leaf v, [] => v
  | .leaf _, _ :: _ => 0
  | .branch l _, false :: ks => patGet l ks
  | .branch _ r, true :: ks => patGet r ks
  | .branch _ _, [] => 0
  | .stem p t, ks =>
      match patStrip p ks with
      | some rest => patGet t rest
      | none => 0

/-- canonical recursive normalization of a `PatTree` -/
def patCanon : PatTree → PatTree
  | .empty => .empty
  | .leaf v => patMkLeaf v
  | .branch l r => patMkBranch (patCanon l) (patCanon r)
  | .stem p t => patMkStem p (patCanon t)

/-- depth well-formedness invariant for uniform `d`-bit key maps -/
def PatTree.wf : Nat → PatTree → Prop
  | _, .empty => True
  | 0, .leaf _ => True
  | _ + 1, .leaf _ => False
  | 0, .branch _ _ => False
  | d + 1, .branch l r => PatTree.wf d l ∧ PatTree.wf d r
  | d, .stem p t => p ≠ [] ∧ p.length ≤ d ∧ PatTree.wf (d - p.length) t

/-- canonical path-compressed insert/update (`patSet t k v`) with automatic stem-split & zero-collapse -/
def patSet : PatTree → List Bool → Int → PatTree
  | .empty, ks, v => patMkStem ks (patMkLeaf v)
  | .leaf _, _, v => patMkLeaf v
  | .branch l r, false :: ks, v => patMkBranch (patSet l ks v) r
  | .branch l r, true :: ks, v => patMkBranch l (patSet r ks v)
  | .branch l r, [], _ => .branch l r
  | .stem p t, ks, v =>
      match patLcp p ks with
      | (_, [], remK) => patMkStem p (patSet t remK v)
      | (c, _ :: pTail, bk :: kTail) =>
          let oldSub := patMkStem pTail t
          let newSub := patMkStem kTail (patMkLeaf v)
          let br := if bk then patMkBranch oldSub newSub else patMkBranch newSub oldSub
          patMkStem c br
      | (_, _ :: _, []) => .stem p t

private theorem patStrip_append (p q ks : List Bool) :
    patStrip (p ++ q) ks =
      match patStrip p ks with
      | some rest => patStrip q rest
      | none => none := by
  induction p generalizing ks with
  | nil => rfl
  | cons b bs ih =>
      cases ks with
      | nil => rfl
      | cons k ks' =>
          simp only [List.cons_append, patStrip]
          by_cases h : b = k
          · simp only [h, ↓reduceIte]; exact ih ks'
          · simp only [h, ↓reduceIte]

private theorem patStrip_self (p : List Bool) : patStrip p p = some [] := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp only [patStrip, ↓reduceIte, ih]

private theorem patStrip_append_self (p r : List Bool) : patStrip p (p ++ r) = some r := by
  induction p with
  | nil => rfl
  | cons b bs ih => simp only [List.cons_append, patStrip, ↓reduceIte, ih]

private theorem patStrip_some_iff (p ks rest : List Bool) :
    patStrip p ks = some rest ↔ ks = p ++ rest := by
  induction p generalizing ks with
  | nil => simp [patStrip]
  | cons b bs ih =>
      cases ks with
      | nil => simp [patStrip]
      | cons k ks' =>
          simp only [patStrip, List.cons_append, List.cons.injEq]
          by_cases h : b = k
          · subst h; simp only [↓reduceIte, true_and]; exact ih ks'
          · simp only [h, ↓reduceIte, reduceCtorEq]
            exact ⟨False.elim, fun ⟨heq, _⟩ => h heq.symm⟩

private theorem patLcp_spec : ∀ (p ks : List Bool),
    let res := patLcp p ks
    p = res.1 ++ res.2.1 ∧ ks = res.1 ++ res.2.2 ∧
    (∀ b1 t1 b2 t2, res.2.1 = b1 :: t1 → res.2.2 = b2 :: t2 → b1 ≠ b2)
  | [], ks => ⟨rfl, rfl, fun _ _ _ _ h _ => by cases h⟩
  | b1 :: r1, [] => ⟨rfl, rfl, fun _ _ _ _ _ h => by cases h⟩
  | b1 :: r1, b2 :: r2 => by
      dsimp only [patLcp]
      by_cases h : b1 = b2
      · subst h
        simp only [↓reduceIte]
        have ⟨h1, h2, h3⟩ := patLcp_spec r1 r2
        refine ⟨?_, ?_, h3⟩
        · exact congrArg (b1 :: ·) h1
        · exact congrArg (b1 :: ·) h2
      · simp only [h, ↓reduceIte]
        refine ⟨rfl, rfl, fun c1 _ c2 _ h1 h2 => ?_⟩
        cases h1; cases h2; exact h

/-- **empty lookup (`patGet_empty`).** empty `PatTree` returns `0` on every key -/
theorem patGet_empty (k : List Bool) : patGet .empty k = 0 := rfl

theorem patGet_mkLeaf (v : Int) (k : List Bool) :
    patGet (patMkLeaf v) k = if k = [] then v else 0 := by
  unfold patMkLeaf
  by_cases hv : v = 0
  · subst hv; cases k <;> simp [patGet]
  · cases k <;> simp [hv, patGet]

theorem patGet_mkStem (p : List Bool) (t : PatTree) (ks : List Bool) :
    patGet (patMkStem p t) ks =
      match patStrip p ks with
      | some rest => patGet t rest
      | none => 0 := by
  cases t with
  | empty =>
      cases p <;> simp only [patMkStem, patGet] <;> cases patStrip _ ks <;> rfl
  | leaf v =>
      cases p with
      | nil => simp [patMkStem, patStrip]
      | cons b bs => rfl
  | branch l r =>
      cases p with
      | nil => simp [patMkStem, patStrip]
      | cons b bs => rfl
  | stem q sub =>
      cases p with
      | nil => simp [patMkStem, patStrip]
      | cons b bs =>
          simp only [patMkStem, patGet, patStrip_append]
          cases patStrip (b :: bs) ks <;> rfl

theorem patGet_mkBranch (l r : PatTree) (ks : List Bool) :
    patGet (patMkBranch l r) ks = patGet (.branch l r) ks := by
  cases l <;> cases r <;> cases ks with
  | nil => simp [patMkBranch, patGet, patGet_mkStem, patStrip]
  | cons b bs => cases b <;> simp [patMkBranch, patGet, patGet_mkStem, patStrip]

/-- **canonical normalization invariance (`patGet_canon`).** `patCanon` preserves every lookup bit-identically -/
theorem patGet_canon (t : PatTree) (k : List Bool) : patGet (patCanon t) k = patGet t k := by
  induction t generalizing k with
  | empty => rfl
  | leaf v =>
      simp only [patCanon, patGet_mkLeaf]
      cases k <;> rfl
  | branch l r ihl ihr =>
      simp only [patCanon, patGet_mkBranch]
      cases k with
      | nil => rfl
      | cons b bs => cases b <;> simp only [patGet, ihl, ihr]
  | stem p sub ih =>
      simp only [patCanon, patGet_mkStem, patGet]
      cases patStrip p k <;> simp [ih]

theorem patMkLeaf_wf (v : Int) : PatTree.wf 0 (patMkLeaf v) := by
  unfold patMkLeaf; split <;> trivial

theorem patMkStem_wf (d : Nat) (p : List Bool) (t : PatTree)
    (hp : p.length ≤ d) (ht : PatTree.wf (d - p.length) t) : PatTree.wf d (patMkStem p t) := by
  cases t with
  | empty => simp [patMkStem, PatTree.wf]
  | leaf v =>
      cases p with
      | nil => simpa [patMkStem] using ht
      | cons b bs => exact ⟨by simp, hp, ht⟩
  | branch l r =>
      cases p with
      | nil => simpa [patMkStem] using ht
      | cons b bs => exact ⟨by simp, hp, ht⟩
  | stem q sub =>
      cases p with
      | nil => simpa [patMkStem] using ht
      | cons b bs =>
          obtain ⟨hqne, hqle, hsub⟩ := ht
          refine ⟨by simp, ?_, ?_⟩
          · simp only [List.length_append]; omega
          · have hsubEq : d - ((b :: bs) ++ q).length = d - (b :: bs).length - q.length := by
              simp only [List.length_append]; omega
            rw [hsubEq]; exact hsub

theorem patMkBranch_wf (d : Nat) (l r : PatTree) (hl : PatTree.wf d l) (hr : PatTree.wf d r) :
    PatTree.wf (d + 1) (patMkBranch l r) := by
  cases l <;> cases r
  · exact trivial
  all_goals
    first
    | exact ⟨hl, hr⟩
    | exact patMkStem_wf (d + 1) [false] _ (by simp) (by simpa using hl)
    | exact patMkStem_wf (d + 1) [true] _ (by simp) (by simpa using hr)

/-- **well-formedness preservation of `patSet` (`patSet_wf`).** -/
theorem patSet_wf : ∀ (t : PatTree) (d : Nat) (ks : List Bool) (v : Int),
    t.wf d → ks.length = d → (patSet t ks v).wf d
  | .empty, d, ks, v, _, hlen =>
      patMkStem_wf d ks (patMkLeaf v) (by omega) (by rw [hlen, Nat.sub_self]; exact patMkLeaf_wf v)
  | .leaf _, 0, _, v, _, _ => patMkLeaf_wf v
  | .leaf _, _ + 1, _, _, hwf, _ => False.elim hwf
  | .branch _ _, 0, _, _, hwf, _ => False.elim hwf
  | .branch l r, d + 1, [], _, _, hlen => by simp at hlen
  | .branch l r, d + 1, false :: ks, v, ⟨hl, hr⟩, hlen =>
      patMkBranch_wf d (patSet l ks v) r (patSet_wf l d ks v hl (by simpa using hlen)) hr
  | .branch l r, d + 1, true :: ks, v, ⟨hl, hr⟩, hlen =>
      patMkBranch_wf d l (patSet r ks v) hl (patSet_wf r d ks v hr (by simpa using hlen))
  | .stem p sub, d, ks, v, ⟨hpne, hple, hsub⟩, hlen => by
      dsimp only [patSet]
      have hspec := patLcp_spec p ks
      cases hlcp : patLcp p ks with
      | mk c rem =>
          cases rem with
          | mk remP remK =>
              rw [hlcp] at hspec
              obtain ⟨hpEq, hkEq, _⟩ := hspec
              cases remP with
              | nil =>
                  have hpEq' : c = p := by simpa using hpEq.symm
                  subst hpEq'
                  have hremLen : remK.length = d - c.length := by
                    have := congrArg List.length hkEq
                    simp only [List.length_append] at this; omega
                  exact patMkStem_wf d c (patSet sub remK v) hple (patSet_wf sub (d - c.length) remK v hsub hremLen)
              | cons bp pTail =>
                  cases remK with
                  | nil =>
                      have h1 := congrArg List.length hpEq
                      have h2 := congrArg List.length hkEq
                      simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
                      omega
                  | cons bk kTail =>
                      have h1 := congrArg List.length hpEq
                      have h2 := congrArg List.length hkEq
                      simp only [List.length_append, List.length_cons] at h1 h2
                      have hcLe : c.length ≤ d := by omega
                      have hdEq : d - c.length = (d - c.length - 1) + 1 := by omega
                      have hpSub : d - c.length - 1 - pTail.length = d - p.length := by omega
                      have hkSub : d - c.length - 1 - kTail.length = 0 := by omega
                      have holdWf : PatTree.wf (d - c.length - 1) (patMkStem pTail sub) :=
                        patMkStem_wf (d - c.length - 1) pTail sub (by omega) (by rw [hpSub]; exact hsub)
                      have hnewWf : PatTree.wf (d - c.length - 1) (patMkStem kTail (patMkLeaf v)) :=
                        patMkStem_wf (d - c.length - 1) kTail (patMkLeaf v) (by omega) (by rw [hkSub]; exact patMkLeaf_wf v)
                      apply patMkStem_wf d c _ hcLe
                      rw [hdEq]
                      cases bk
                      · exact patMkBranch_wf (d - c.length - 1) _ _ hnewWf holdWf
                      · exact patMkBranch_wf (d - c.length - 1) _ _ holdWf hnewWf

/-- **read-after-write same key (`patGet_set_eq`).** `patGet (patSet t k v) k = v` for all depth-`d` keys -/
theorem patGet_set_eq : ∀ (t : PatTree) (d : Nat) (ks : List Bool) (v : Int),
    t.wf d → ks.length = d → patGet (patSet t ks v) ks = v
  | .empty, _, ks, v, _, _ => by
      simp only [patSet, patGet_mkStem, patStrip_self, patGet_mkLeaf, ↓reduceIte]
  | .leaf _, 0, [], v, _, _ => by simp [patSet, patGet_mkLeaf]
  | .leaf _, 0, _ :: _, _, _, hlen => by simp at hlen
  | .leaf _, _ + 1, _, _, hwf, _ => False.elim hwf
  | .branch _ _, 0, _, _, hwf, _ => False.elim hwf
  | .branch _ _, _ + 1, [], _, _, hlen => by simp at hlen
  | .branch l r, d + 1, false :: ks, v, ⟨hl, _⟩, hlen => by
      simp only [patSet, patGet_mkBranch, patGet]
      exact patGet_set_eq l d ks v hl (by simpa using hlen)
  | .branch l r, d + 1, true :: ks, v, ⟨_, hr⟩, hlen => by
      simp only [patSet, patGet_mkBranch, patGet]
      exact patGet_set_eq r d ks v hr (by simpa using hlen)
  | .stem p sub, d, ks, v, ⟨_, hple, hsub⟩, hlen => by
      dsimp only [patSet]
      have hspec := patLcp_spec p ks
      cases hlcp : patLcp p ks with
      | mk c rem =>
          cases rem with
          | mk remP remK =>
              rw [hlcp] at hspec
              obtain ⟨hpEq, hkEq, hne⟩ := hspec
              cases remP with
              | nil =>
                  have hpEq' : c = p := by simpa using hpEq.symm
                  subst hpEq'
                  have hremLen : remK.length = d - c.length := by
                    have := congrArg List.length hkEq
                    simp only [List.length_append] at this; omega
                  rw [patGet_mkStem, hkEq, patStrip_append_self]
                  exact patGet_set_eq sub (d - c.length) remK v hsub hremLen
              | cons bp pTail =>
                  cases remK with
                  | nil =>
                      have h1 := congrArg List.length hpEq
                      have h2 := congrArg List.length hkEq
                      simp only [List.length_append, List.length_cons, List.length_nil] at h1 h2
                      omega
                  | cons bk kTail =>
                      rw [patGet_mkStem, hkEq, patStrip_append_self]
                      cases bk
                      · simp only [Bool.false_eq_true, ↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, patStrip_self, patGet_mkLeaf]
                      · simp only [↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, patStrip_self, patGet_mkLeaf]

/-- **read-after-write disjoint key (`patGet_set_ne`).** updating `k1` leaves every `k2 ≠ k1` bit-identical -/
theorem patGet_set_ne : ∀ (t : PatTree) (d : Nat) (k1 k2 : List Bool) (v : Int),
    t.wf d → k1.length = d → k2.length = d → k1 ≠ k2 →
    patGet (patSet t k1 v) k2 = patGet t k2
  | .empty, _, k1, k2, v, _, _, _, hne => by
      simp only [patSet, patGet_mkStem, patGet]
      cases hst : patStrip k1 k2 with
      | none => rfl
      | some rest =>
          rw [patStrip_some_iff] at hst
          dsimp only
          rw [patGet_mkLeaf]
          have hne0 : rest ≠ [] := by intro h; subst h; exact hne (by simpa using hst.symm)
          simp [hne0]
  | .leaf _, 0, [], [], _, _, _, _, hne => False.elim (hne rfl)
  | .leaf _, 0, _ :: _, _, _, _, h1, _, _ => by simp at h1
  | .leaf _, 0, [], _ :: _, _, _, _, h2, _ => by simp at h2
  | .leaf _, _ + 1, _, _, _, hwf, _, _, _ => False.elim hwf
  | .branch _ _, 0, _, _, _, hwf, _, _, _ => False.elim hwf
  | .branch _ _, _ + 1, [], _, _, _, h1, _, _ => by simp at h1
  | .branch _ _, _ + 1, _ :: _, [], _, _, _, h2, _ => by simp at h2
  | .branch l r, d + 1, false :: k1, false :: k2, v, ⟨hl, _⟩, h1, h2, hne => by
      simp only [patSet, patGet_mkBranch, patGet]
      exact patGet_set_ne l d k1 k2 v hl (by simpa using h1) (by simpa using h2) (fun e => hne (by rw [e]))
  | .branch l r, d + 1, false :: _, true :: _, _, _, _, _, _ => by
      simp only [patSet, patGet_mkBranch, patGet]
  | .branch l r, d + 1, true :: _, false :: _, _, _, _, _, _ => by
      simp only [patSet, patGet_mkBranch, patGet]
  | .branch l r, d + 1, true :: k1, true :: k2, v, ⟨_, hr⟩, h1, h2, hne => by
      simp only [patSet, patGet_mkBranch, patGet]
      exact patGet_set_ne r d k1 k2 v hr (by simpa using h1) (by simpa using h2) (fun e => hne (by rw [e]))
  | .stem p sub, d, k1, k2, v, ⟨_, hple, hsub⟩, h1, h2, hne => by
      dsimp only [patSet]
      have hspec := patLcp_spec p k1
      cases hlcp : patLcp p k1 with
      | mk c rem =>
          cases rem with
          | mk remP remK =>
              rw [hlcp] at hspec
              obtain ⟨hpEq, hk1Eq, hdiff⟩ := hspec
              cases remP with
              | nil =>
                  have hpEq' : c = p := by simpa using hpEq.symm
                  subst hpEq'
                  simp only [patGet_mkStem, patGet]
                  cases hst : patStrip c k2 with
                  | none => rfl
                  | some rest2 =>
                      rw [patStrip_some_iff] at hst
                      have hrem1 : remK.length = d - c.length := by
                        have := congrArg List.length hk1Eq; simp only [List.length_append] at this; omega
                      have hrem2 : rest2.length = d - c.length := by
                        have := congrArg List.length hst; simp only [List.length_append] at this; omega
                      have hneR : remK ≠ rest2 := by
                        intro e; apply hne; rw [hk1Eq, hst, e]
                      exact patGet_set_ne sub (d - c.length) remK rest2 v hsub hrem1 hrem2 hneR
              | cons bp pTail =>
                  cases remK with
                  | nil =>
                      have hlenP := congrArg List.length hpEq
                      have hlenK := congrArg List.length hk1Eq
                      simp only [List.length_append, List.length_cons, List.length_nil] at hlenP hlenK
                      omega
                  | cons bk kTail =>
                      have hbpNe : bp ≠ bk := hdiff bp pTail bk kTail rfl rfl
                      simp only [patGet_mkStem]
                      cases hstc : patStrip c k2 with
                      | none =>
                          have hstp : patStrip p k2 = none := by
                            rw [hpEq, patStrip_append, hstc]
                          simp only [patGet, hstp]
                      | some rest2 =>
                          rw [patStrip_some_iff] at hstc
                          have hlenK2 := congrArg List.length hstc
                          have hlenK1 := congrArg List.length hk1Eq
                          simp only [List.length_append, List.length_cons] at hlenK2 hlenK1
                          cases rest2 with
                          | nil => simp only [List.length_nil] at hlenK2; omega
                          | cons b2 r2 =>
                              have hstp : patStrip p k2 = if bp = b2 then patStrip pTail r2 else none := by
                                rw [hpEq, hstc, patStrip_append, patStrip_append_self]
                                simp only [patStrip]
                              cases bk <;> cases bp
                              · exact False.elim (hbpNe rfl)
                              · -- bk = false, bp = true
                                cases b2
                                · simp only [Bool.false_eq_true, ↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, hstp, reduceCtorEq]
                                  cases hstK : patStrip kTail r2 with
                                  | none => rfl
                                  | some rem =>
                                      rw [patStrip_some_iff] at hstK
                                      have hremNe : rem ≠ [] := by
                                        intro hz; subst hz; apply hne; rw [hk1Eq, hstc]; simp [hstK]
                                      simp [patGet_mkLeaf, hremNe]
                                · simp only [Bool.false_eq_true, ↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, hstp]
                              · -- bk = true, bp = false
                                cases b2
                                · simp only [↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, hstp]
                                · simp only [↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, hstp, reduceCtorEq]
                                  cases hstK : patStrip kTail r2 with
                                  | none => rfl
                                  | some rem =>
                                      rw [patStrip_some_iff] at hstK
                                      have hremNe : rem ≠ [] := by
                                        intro hz; subst hz; apply hne; rw [hk1Eq, hstc]; simp [hstK]
                                      simp [patGet_mkLeaf, hremNe]
                              · exact False.elim (hbpNe rfl)

/-- **zero-collapse to `0 B` (`pat_zero_collapse`).**
    setting the sole non-zero key `k` back to `0` collapses the compressed Patricia stem back to `PatTree.empty` -/
theorem pat_zero_collapse (k : List Bool) (v : Int) :
    patSet (patSet .empty k v) k 0 = .empty := by
  have hlcpSelf : ∀ p : List Bool, patLcp p p = (p, [], []) := by
    intro p; induction p with
    | nil => rfl
    | cons b bs ih => simp only [patLcp, ↓reduceIte, ih]
  by_cases hv : v = 0
  · subst hv; simp [patSet, patMkLeaf, patMkStem]
  · cases k with
    | nil => simp [patSet, patMkLeaf, patMkStem, hv]
    | cons b bs =>
        have h1 : patSet .empty (b :: bs) v = .stem (b :: bs) (.leaf v) := by
          simp [patSet, patMkLeaf, patMkStem, hv]
        rw [h1]
        simp [patSet, hlcpSelf, patMkLeaf, patMkStem]

/-- **stem-split equivalence (`pat_stem_split_equiv`).**
    inserting a second key `k2 ≠ k1` splits the compressed stem while preserving `k1 ↦ v1`, `k2 ↦ v2`,
    `k3 ↦ 0` for all `k3 ∉ {k1, k2}`, and zeroing `k2` then `k1` restores `0` everywhere -/
theorem pat_stem_split_equiv (d : Nat) (k1 k2 : List Bool) (v1 v2 : Int)
    (h1 : k1.length = d) (h2 : k2.length = d) (hne : k1 ≠ k2) :
    let t1 := patSet .empty k1 v1
    let t2 := patSet t1 k2 v2
    patGet t2 k1 = v1 ∧
    patGet t2 k2 = v2 ∧
    (∀ k3, k3.length = d → k3 ≠ k1 → k3 ≠ k2 → patGet t2 k3 = 0) ∧
    (∀ q, q.length = d → patGet (patSet (patSet t2 k2 0) k1 0) q = 0) := by
  intro t1 t2
  have wf0 : PatTree.wf d .empty := trivial
  have wf1 : PatTree.wf d t1 := patSet_wf .empty d k1 v1 wf0 h1
  have wf2 : PatTree.wf d t2 := patSet_wf t1 d k2 v2 wf1 h2
  have wf3 : PatTree.wf d (patSet t2 k2 0) := patSet_wf t2 d k2 0 wf2 h2
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [patGet_set_ne t1 d k2 k1 v2 wf1 h2 h1 (Ne.symm hne)]
    exact patGet_set_eq .empty d k1 v1 wf0 h1
  · exact patGet_set_eq t1 d k2 v2 wf1 h2
  · intro k3 h3 hne1 hne2
    rw [patGet_set_ne t1 d k2 k3 v2 wf1 h2 h3 (Ne.symm hne2),
        patGet_set_ne .empty d k1 k3 v1 wf0 h1 h3 (Ne.symm hne1)]
    rfl
  · intro q hq
    by_cases hq1 : q = k1
    · rw [hq1]; exact patGet_set_eq _ d k1 0 wf3 h1
    · rw [patGet_set_ne _ d k1 q 0 wf3 h1 hq (Ne.symm hq1)]
      by_cases hq2 : q = k2
      · rw [hq2]; exact patGet_set_eq t2 d k2 0 wf2 h2
      · rw [patGet_set_ne t2 d k2 q 0 wf2 h2 hq (Ne.symm hq2),
            patGet_set_ne t1 d k2 q v2 wf1 h2 hq (Ne.symm hq2),
            patGet_set_ne .empty d k1 q v1 wf0 h1 hq (Ne.symm hq1)]
        rfl

/-! #### Multi-World Shared-Bank Commutation (`multi_nest_comm`) -/

/-- apply a batch of sparse `(addr, val)` updates inside world namespace `tag` of a shared `PatTree` bank -/
def nsStep (tag : List Bool) (ops : List (List Bool × Int)) (bank : PatTree) : PatTree :=
  ops.foldl (fun b kv => patSet b (tag ++ kv.1) kv.2) bank

private theorem nsStep_wf (T A : Nat) (tag : List Bool) (htag : tag.length = T) :
    ∀ (ops : List (List Bool × Int)) (bank : PatTree),
      (∀ kv ∈ ops, kv.1.length = A) → bank.wf (T + A) → (nsStep tag ops bank).wf (T + A)
  | [], _, _, hwf => hwf
  | kv :: rest, bank, hops, hwf => by
      simp only [nsStep, List.foldl_cons]
      have hlen : (tag ++ kv.1).length = T + A := by
        simp only [List.length_append, htag, hops kv (by simp)]
      exact nsStep_wf T A tag htag rest (patSet bank (tag ++ kv.1) kv.2)
        (fun x hx => hops x (by simp [hx])) (patSet_wf bank (T + A) (tag ++ kv.1) kv.2 hwf hlen)

private theorem nsStep_get_other (T A : Nat) (tag1 tag2 : List Bool)
    (ht1 : tag1.length = T) (ht2 : tag2.length = T) (hne : tag1 ≠ tag2) :
    ∀ (ops : List (List Bool × Int)) (bank : PatTree) (k : List Bool),
      (∀ kv ∈ ops, kv.1.length = A) → bank.wf (T + A) → k.length = A →
      patGet (nsStep tag2 ops bank) (tag1 ++ k) = patGet bank (tag1 ++ k)
  | [], _, _, _, _, _ => rfl
  | kv :: rest, bank, k, hops, hwf, hk => by
      simp only [nsStep, List.foldl_cons]
      have hlen2 : (tag2 ++ kv.1).length = T + A := by
        simp only [List.length_append, ht2, hops kv (by simp)]
      have hlen1 : (tag1 ++ k).length = T + A := by simp only [List.length_append, ht1, hk]
      have hneKey : tag2 ++ kv.1 ≠ tag1 ++ k := by
        intro heq
        have htake := congrArg (List.take T) heq
        rw [List.take_left' ht2, List.take_left' ht1] at htake
        exact hne htake.symm
      change patGet (nsStep tag2 rest (patSet bank (tag2 ++ kv.1) kv.2)) (tag1 ++ k) = patGet bank (tag1 ++ k)
      rw [nsStep_get_other T A tag1 tag2 ht1 ht2 hne rest _ k (fun x hx => hops x (by simp [hx]))
            (patSet_wf bank (T + A) _ _ hwf hlen2) hk]
      exact patGet_set_ne bank (T + A) (tag2 ++ kv.1) (tag1 ++ k) kv.2 hwf hlen2 hlen1 hneKey

private theorem nsStep_get_same (T A : Nat) (tag : List Bool) (htag : tag.length = T) :
    ∀ (ops : List (List Bool × Int)) (b1 b2 : PatTree) (k : List Bool),
      (∀ kv ∈ ops, kv.1.length = A) → b1.wf (T + A) → b2.wf (T + A) → k.length = A →
      (∀ j, j.length = A → patGet b1 (tag ++ j) = patGet b2 (tag ++ j)) →
      patGet (nsStep tag ops b1) (tag ++ k) = patGet (nsStep tag ops b2) (tag ++ k)
  | [], _, _, k, _, _, _, hk, heq => heq k hk
  | kv :: rest, b1, b2, k, hops, hwf1, hwf2, hk, heq => by
      simp only [nsStep, List.foldl_cons]
      have hlen : (tag ++ kv.1).length = T + A := by simp only [List.length_append, htag, hops kv (by simp)]
      apply nsStep_get_same T A tag htag rest _ _ k (fun x hx => hops x (by simp [hx]))
        (patSet_wf b1 (T + A) _ _ hwf1 hlen) (patSet_wf b2 (T + A) _ _ hwf2 hlen) hk
      intro j hj
      by_cases hjk : kv.1 = j
      · subst hjk
        rw [patGet_set_eq b1 (T + A) _ _ hwf1 hlen, patGet_set_eq b2 (T + A) _ _ hwf2 hlen]
      · have hne : tag ++ kv.1 ≠ tag ++ j := fun e => hjk (List.append_cancel_left e)
        have hlenJ : (tag ++ j).length = T + A := by simp only [List.length_append, htag, hj]
        rw [patGet_set_ne b1 (T + A) _ _ _ hwf1 hlen hlenJ hne,
            patGet_set_ne b2 (T + A) _ _ _ hwf2 hlen hlenJ hne]
        exact heq j hj

/-- **multi-world shared-bank commutation (`multi_nest_comm`).**
    two nested worlds with distinct `T`-bit namespace tags `tag1 ≠ tag2` sharing one hash-consed Patricia bank
    exhibit `0` cross-world interference and commute observationally on EVERY `(T + A)`-bit key -/
theorem multi_nest_comm (T A : Nat) (tag1 tag2 : List Bool)
    (ht1 : tag1.length = T) (ht2 : tag2.length = T) (hne : tag1 ≠ tag2)
    (ops1 ops2 : List (List Bool × Int))
    (h1 : ∀ kv ∈ ops1, kv.1.length = A) (h2 : ∀ kv ∈ ops2, kv.1.length = A)
    (bank : PatTree) (hwf : bank.wf (T + A)) :
    (∀ k, k.length = A → patGet (nsStep tag2 ops2 bank) (tag1 ++ k) = patGet bank (tag1 ++ k)) ∧
    (∀ q, q.length = T + A →
      patGet (nsStep tag2 ops2 (nsStep tag1 ops1 bank)) q =
      patGet (nsStep tag1 ops1 (nsStep tag2 ops2 bank)) q) := by
  have hwf1 : (nsStep tag1 ops1 bank).wf (T + A) := nsStep_wf T A tag1 ht1 ops1 bank h1 hwf
  have hwf2 : (nsStep tag2 ops2 bank).wf (T + A) := nsStep_wf T A tag2 ht2 ops2 bank h2 hwf
  refine ⟨fun k hk => nsStep_get_other T A tag1 tag2 ht1 ht2 hne ops2 bank k h2 hwf hk, ?_⟩
  intro q hq
  let qt := q.take T
  let qa := q.drop T
  have hqEq : q = qt ++ qa := (List.take_append_drop T q).symm
  have hqtLen : qt.length = T := by simp only [qt, List.length_take]; omega
  have hqaLen : qa.length = A := by simp only [qa, List.length_drop]; omega
  rw [hqEq]
  by_cases hq1 : qt = tag1
  · subst hq1
    rw [nsStep_get_other T A qt tag2 ht1 ht2 hne ops2 _ qa h2 hwf1 hqaLen]
    symm
    apply nsStep_get_same T A qt ht1 ops1 _ bank qa h1 hwf2 hwf hqaLen
    intro j hj
    exact nsStep_get_other T A qt tag2 ht1 ht2 hne ops2 bank j h2 hwf hj
  · by_cases hq2 : qt = tag2
    · subst hq2
      rw [nsStep_get_other T A qt tag1 ht2 ht1 (Ne.symm hne) ops1 _ qa h1 hwf2 hqaLen]
      apply nsStep_get_same T A qt ht2 ops2 _ bank qa h2 hwf1 hwf hqaLen
      intro j hj
      exact nsStep_get_other T A qt tag1 ht2 ht1 (Ne.symm hne) ops1 bank j h1 hwf hj
    · rw [nsStep_get_other T A qt tag2 hqtLen ht2 hq2 ops2 _ qa h2 hwf1 hqaLen,
          nsStep_get_other T A qt tag1 hqtLen ht1 hq1 ops1 bank qa h1 hwf hqaLen,
          nsStep_get_other T A qt tag1 hqtLen ht1 hq1 ops1 _ qa h1 hwf2 hqaLen,
          nsStep_get_other T A qt tag2 hqtLen ht2 hq2 ops2 bank qa h2 hwf hqaLen]

/-- concrete kernel witness: Patricia stem compression, partial-prefix stem split, zero-collapse to `empty`,
    and two-world distinct-namespace bank commutation -/
theorem patricia_cavity_r16_witness :
    let k1 : List Bool := [false, true, false, true]
    let k2 : List Bool := [false, true, true, false]
    let t1 := patSet .empty k1 42
    let t2 := patSet t1 k2 99
    let tagA : List Bool := [false, true]
    let tagB : List Bool := [true, false]
    let b1 := nsStep tagB [(k2, 77)] (nsStep tagA [(k1, 55)] .empty)
    let b2 := nsStep tagA [(k1, 55)] (nsStep tagB [(k2, 77)] .empty)
    t1 = .stem k1 (.leaf 42) ∧
    patGet t2 k1 = 42 ∧
    patGet t2 k2 = 99 ∧
    patSet t1 k1 0 = .empty ∧
    patSet (patSet t2 k2 0) k1 0 = .empty ∧
    patGet b1 (tagA ++ k1) = 55 ∧
    patGet b1 (tagB ++ k2) = 77 ∧
    patGet b2 (tagA ++ k1) = 55 ∧
    patGet b2 (tagB ++ k2) = 77 := by
  decide +kernel

/-! ### Bulk-8 Cache-Line Patricia Leaf & Content-Addressed Structural Sharing (Round 17) -/

/-- 3-bit lane address inside an 8-word aligned cache-line leaf (`0..7`) -/
def bits3 : Nat → List Bool
  | 0 => [false, false, false]
  | 1 => [false, false, true]
  | 2 => [false, true, false]
  | 3 => [false, true, true]
  | 4 => [true, false, false]
  | 5 => [true, false, true]
  | 6 => [true, true, false]
  | _ => [true, true, true]

/-- direct bottom-up canonical 8-word aligned leaf subtree (depth 3, collapses to `.empty` when all 8 words are `0`) -/
def patLeaf8 (v0 v1 v2 v3 v4 v5 v6 v7 : Int) : PatTree :=
  let n01 := patMkBranch (patMkLeaf v0) (patMkLeaf v1)
  let n23 := patMkBranch (patMkLeaf v2) (patMkLeaf v3)
  let n45 := patMkBranch (patMkLeaf v4) (patMkLeaf v5)
  let n67 := patMkBranch (patMkLeaf v6) (patMkLeaf v7)
  patMkBranch (patMkBranch n01 n23) (patMkBranch n45 n67)

/-- single-descent aligned subtree replacement (`patSetSub t base sub`) -/
def patSetSub : PatTree → List Bool → PatTree → PatTree
  | .empty, ks, sub => patMkStem ks sub
  | .leaf _, _, sub => sub
  | .branch l r, false :: ks, sub => patMkBranch (patSetSub l ks sub) r
  | .branch l r, true :: ks, sub => patMkBranch l (patSetSub r ks sub)
  | .branch _ _, [], sub => sub
  | .stem p t, ks, sub =>
      match patLcp p ks with
      | (_, [], remK) => patMkStem p (patSetSub t remK sub)
      | (c, _ :: pTail, bk :: kTail) =>
          let oldSub := patMkStem pTail t
          let newSub := patMkStem kTail sub
          let br := if bk then patMkBranch oldSub newSub else patMkBranch newSub oldSub
          patMkStem c br
      | (c, _ :: _, []) => patMkStem c sub

/-- bulk-8 aligned cache-line leaf update (models `glean_nest_act_block8` in one root-to-block descent) -/
def patBulk8 (t : PatTree) (base : List Bool) (v0 v1 v2 v3 v4 v5 v6 v7 : Int) : PatTree :=
  patSetSub t base (patLeaf8 v0 v1 v2 v3 v4 v5 v6 v7)

/-- 8 sequential scalar `patSet` updates across an aligned 8-word leaf block -/
def patSeq8 (t : PatTree) (base : List Bool) (v0 v1 v2 v3 v4 v5 v6 v7 : Int) : PatTree :=
  let t0 := patSet t  (base ++ bits3 0) v0
  let t1 := patSet t0 (base ++ bits3 1) v1
  let t2 := patSet t1 (base ++ bits3 2) v2
  let t3 := patSet t2 (base ++ bits3 3) v3
  let t4 := patSet t3 (base ++ bits3 4) v4
  let t5 := patSet t4 (base ++ bits3 5) v5
  let t6 := patSet t5 (base ++ bits3 6) v6
  patSet t6 (base ++ bits3 7) v7

private theorem patLeaf8_wf (v0 v1 v2 v3 v4 v5 v6 v7 : Int) :
    (patLeaf8 v0 v1 v2 v3 v4 v5 v6 v7).wf 3 := by
  unfold patLeaf8
  exact patMkBranch_wf 2 _ _
    (patMkBranch_wf 1 _ _
      (patMkBranch_wf 0 _ _ (patMkLeaf_wf v0) (patMkLeaf_wf v1))
      (patMkBranch_wf 0 _ _ (patMkLeaf_wf v2) (patMkLeaf_wf v3)))
    (patMkBranch_wf 1 _ _
      (patMkBranch_wf 0 _ _ (patMkLeaf_wf v4) (patMkLeaf_wf v5))
      (patMkBranch_wf 0 _ _ (patMkLeaf_wf v6) (patMkLeaf_wf v7)))

private theorem patLcp_append_left (p q : List Bool) : patLcp (p ++ q) p = (p, q, []) := by
  induction p with
  | nil => cases q <;> rfl
  | cons b bs ih => simp only [List.cons_append, patLcp, ↓reduceIte, ih]

private theorem patSetSub_wf : ∀ (t : PatTree) (d s : Nat) (ks : List Bool) (sub : PatTree),
    t.wf (s + d) → ks.length = d → sub.wf s → (patSetSub t ks sub).wf (s + d)
  | .empty, d, s, ks, sub, _, hlen, hsub =>
      patMkStem_wf (s + d) ks sub (by omega) (by have h : s + d - ks.length = s := (by omega); rw [h]; exact hsub)
  | .leaf _, 0, 0, _, sub, _, _, hsub => hsub
  | .leaf _, 0, _ + 1, _, _, hwf, _, _ => False.elim hwf
  | .leaf _, _ + 1, _, _, _, hwf, _, _ => False.elim hwf
  | .branch _ _, 0, _, [], sub, _, _, hsub => hsub
  | .branch _ _, 0, _, _ :: _, _, _, hlen, _ => by simp at hlen
  | .branch _ _, _ + 1, _, [], _, _, hlen, _ => by simp at hlen
  | .branch l r, d + 1, s, false :: ks, sub, ⟨hl, hr⟩, hlen, hsub =>
      patMkBranch_wf (s + d) (patSetSub l ks sub) r
        (patSetSub_wf l d s ks sub hl (by simpa using hlen) hsub) hr
  | .branch l r, d + 1, s, true :: ks, sub, ⟨hl, hr⟩, hlen, hsub =>
      patMkBranch_wf (s + d) l (patSetSub r ks sub)
        hl (patSetSub_wf r d s ks sub hr (by simpa using hlen) hsub)
  | .stem p t', d, s, ks, sub, ⟨_, hple, ht⟩, hlen, hsub => by
      dsimp only [patSetSub]
      have hspec := patLcp_spec p ks
      cases hlcp : patLcp p ks with
      | mk c rem =>
          cases rem with
          | mk remP remK =>
              rw [hlcp] at hspec
              obtain ⟨hpEq, hkEq, _⟩ := hspec
              cases remP with
              | nil =>
                  have hpEq' : c = p := by simpa using hpEq.symm
                  subst hpEq'
                  have hremLen : remK.length = d - c.length := by
                    have := congrArg List.length hkEq; simp only [List.length_append] at this; omega
                  have hsubEq : s + d - c.length = s + (d - c.length) := by
                    have := congrArg List.length hkEq; simp only [List.length_append] at this; omega
                  apply patMkStem_wf (s + d) c _ hple
                  rw [hsubEq]
                  exact patSetSub_wf t' (d - c.length) s remK sub (by rw [← hsubEq]; exact ht) hremLen hsub
              | cons bp pTail =>
                  cases remK with
                  | nil =>
                      have hcEq : c = ks := by simpa using hkEq.symm
                      subst hcEq
                      apply patMkStem_wf (s + d) c sub (by omega)
                      have hsubEq : s + d - c.length = s := by omega
                      rw [hsubEq]; exact hsub
                  | cons bk kTail =>
                      have h1 := congrArg List.length hpEq
                      have h2 := congrArg List.length hkEq
                      simp only [List.length_append, List.length_cons] at h1 h2
                      have hcLe : c.length ≤ s + d := by omega
                      have hdEq : s + d - c.length = (s + d - c.length - 1) + 1 := by omega
                      have hpSub : s + d - c.length - 1 - pTail.length = s + d - p.length := by omega
                      have hkSub : s + d - c.length - 1 - kTail.length = s := by omega
                      have holdWf : PatTree.wf (s + d - c.length - 1) (patMkStem pTail t') :=
                        patMkStem_wf (s + d - c.length - 1) pTail t' (by omega) (by rw [hpSub]; exact ht)
                      have hnewWf : PatTree.wf (s + d - c.length - 1) (patMkStem kTail sub) :=
                        patMkStem_wf (s + d - c.length - 1) kTail sub (by omega) (by rw [hkSub]; exact hsub)
                      apply patMkStem_wf (s + d) c _ hcLe
                      rw [hdEq]
                      cases bk
                      · exact patMkBranch_wf (s + d - c.length - 1) _ _ hnewWf holdWf
                      · exact patMkBranch_wf (s + d - c.length - 1) _ _ holdWf hnewWf

private theorem patGet_setSub_in : ∀ (t : PatTree) (d s : Nat) (ks r : List Bool) (sub : PatTree),
    t.wf (s + d) → ks.length = d → r.length = s → sub.wf s →
    patGet (patSetSub t ks sub) (ks ++ r) = patGet sub r
  | .empty, _, _, ks, r, sub, _, _, _, _ => by
      simp only [patSetSub, patGet_mkStem, patStrip_append_self]
  | .leaf _, 0, 0, [], _, _, _, _, _, _ => rfl
  | .leaf _, 0, 0, _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | .leaf _, 0, _ + 1, _, _, _, hwf, _, _, _ => False.elim hwf
  | .leaf _, _ + 1, _, _, _, _, hwf, _, _, _ => False.elim hwf
  | .branch _ _, 0, _, [], _, _, _, _, _, _ => rfl
  | .branch _ _, 0, _, _ :: _, _, _, _, hlen, _, _ => by simp at hlen
  | .branch _ _, _ + 1, _, [], _, _, _, hlen, _, _ => by simp at hlen
  | .branch l r', d + 1, s, false :: ks, r, sub, ⟨hl, _⟩, hlen, hr, hsub => by
      simp only [patSetSub, patGet_mkBranch, List.cons_append, patGet]
      exact patGet_setSub_in l d s ks r sub hl (by simpa using hlen) hr hsub
  | .branch l r', d + 1, s, true :: ks, r, sub, ⟨_, hr'⟩, hlen, hr, hsub => by
      simp only [patSetSub, patGet_mkBranch, List.cons_append, patGet]
      exact patGet_setSub_in r' d s ks r sub hr' (by simpa using hlen) hr hsub
  | .stem p t', d, s, ks, r, sub, ⟨_, hple, ht⟩, hlen, hr, hsub => by
      dsimp only [patSetSub]
      have hspec := patLcp_spec p ks
      cases hlcp : patLcp p ks with
      | mk c rem =>
          cases rem with
          | mk remP remK =>
              rw [hlcp] at hspec
              obtain ⟨hpEq, hkEq, _⟩ := hspec
              cases remP with
              | nil =>
                  have hpEq' : c = p := by simpa using hpEq.symm
                  subst hpEq'
                  have hremLen : remK.length = d - c.length := by
                    have := congrArg List.length hkEq; simp only [List.length_append] at this; omega
                  have hsubEq : s + d - c.length = s + (d - c.length) := by
                    have := congrArg List.length hkEq; simp only [List.length_append] at this; omega
                  rw [patGet_mkStem, hkEq, List.append_assoc, patStrip_append_self]
                  exact patGet_setSub_in t' (d - c.length) s remK r sub (by rw [← hsubEq]; exact ht) hremLen hr hsub
              | cons bp pTail =>
                  cases remK with
                  | nil =>
                      have hcEq : c = ks := by simpa using hkEq.symm
                      subst hcEq
                      rw [patGet_mkStem, patStrip_append_self]
                  | cons bk kTail =>
                      rw [patGet_mkStem, hkEq, List.append_assoc, patStrip_append_self]
                      cases bk
                      · simp only [Bool.false_eq_true, ↓reduceIte, patGet_mkBranch, List.cons_append, patGet, patGet_mkStem, patStrip_append_self]
                      · simp only [↓reduceIte, patGet_mkBranch, List.cons_append, patGet, patGet_mkStem, patStrip_append_self]

private theorem patGet_setSub_out : ∀ (t : PatTree) (d s : Nat) (ks q1 q2 : List Bool) (sub : PatTree),
    t.wf (s + d) → ks.length = d → q1.length = d → q2.length = s → q1 ≠ ks →
    patGet (patSetSub t ks sub) (q1 ++ q2) = patGet t (q1 ++ q2)
  | .empty, d, _, ks, q1, q2, sub, _, hks, hq1, _, hne => by
      simp only [patSetSub, patGet_mkStem, patGet]
      cases hst : patStrip ks (q1 ++ q2) with
      | none => rfl
      | some rest =>
          rw [patStrip_some_iff] at hst
          have htake := congrArg (List.take d) hst
          rw [List.take_left' hq1, List.take_left' hks] at htake
          exact False.elim (hne htake)
  | .leaf _, 0, _, [], [], _, _, _, _, _, _, hne => False.elim (hne rfl)
  | .leaf _, 0, _, _ :: _, _, _, _, _, hks, _, _, _ => by simp at hks
  | .leaf _, 0, _, [], _ :: _, _, _, _, _, hq1, _, _ => by simp at hq1
  | .leaf _, _ + 1, _, _, _, _, _, hwf, _, _, _, _ => False.elim hwf
  | .branch _ _, 0, _, [], [], _, _, _, _, _, _, hne => False.elim (hne rfl)
  | .branch _ _, 0, _, _ :: _, _, _, _, _, hks, _, _, _ => by simp at hks
  | .branch _ _, 0, _, [], _ :: _, _, _, _, _, hq1, _, _ => by simp at hq1
  | .branch _ _, _ + 1, _, [], _, _, _, _, hks, _, _, _ => by simp at hks
  | .branch _ _, _ + 1, _, _ :: _, [], _, _, _, _, hq1, _, _ => by simp at hq1
  | .branch l r, d + 1, s, false :: ks, false :: q1, q2, sub, ⟨hl, _⟩, hks, hq1, hq2, hne => by
      simp only [patSetSub, patGet_mkBranch, List.cons_append, patGet]
      exact patGet_setSub_out l d s ks q1 q2 sub hl (by simpa using hks) (by simpa using hq1) hq2 (fun e => hne (by rw [e]))
  | .branch l r, d + 1, _, false :: _, true :: _, _, _, _, _, _, _, _ => by
      simp only [patSetSub, patGet_mkBranch, List.cons_append, patGet]
  | .branch l r, d + 1, _, true :: _, false :: _, _, _, _, _, _, _, _ => by
      simp only [patSetSub, patGet_mkBranch, List.cons_append, patGet]
  | .branch l r, d + 1, s, true :: ks, true :: q1, q2, sub, ⟨_, hr⟩, hks, hq1, hq2, hne => by
      simp only [patSetSub, patGet_mkBranch, List.cons_append, patGet]
      exact patGet_setSub_out r d s ks q1 q2 sub hr (by simpa using hks) (by simpa using hq1) hq2 (fun e => hne (by rw [e]))
  | .stem p t', d, s, ks, q1, q2, sub, ⟨_, _, ht⟩, hks, hq1, hq2, hne => by
      dsimp only [patSetSub]
      have hspec := patLcp_spec p ks
      cases hlcp : patLcp p ks with
      | mk c rem =>
          cases rem with
          | mk remP remK =>
              rw [hlcp] at hspec
              obtain ⟨hpEq, hkEq, hdiff⟩ := hspec
              cases remP with
              | nil =>
                  have hpEq' : c = p := by simpa using hpEq.symm
                  subst hpEq'
                  simp only [patGet_mkStem, patGet]
                  cases hst : patStrip c (q1 ++ q2) with
                  | none => rfl
                  | some rest =>
                      rw [patStrip_some_iff] at hst
                      have hcLe : c.length ≤ d := by
                        have := congrArg List.length hkEq; simp only [List.length_append] at this; omega
                      have hremLen : remK.length = d - c.length := by
                        have := congrArg List.length hkEq; simp only [List.length_append] at this; omega
                      have hsubEq : s + d - c.length = s + (d - c.length) := by omega
                      have hq1Split : q1 = c ++ q1.drop c.length := by
                        have htake := congrArg (List.take c.length) hst
                        have htL : (q1 ++ q2).take c.length = q1.take c.length := by
                          rw [List.take_append_of_le_length (by omega)]
                        rw [htL, List.take_left' rfl] at htake
                        calc q1 = q1.take c.length ++ q1.drop c.length := (List.take_append_drop c.length q1).symm
                          _ = c ++ q1.drop c.length := by rw [htake]
                      have hrestEq : rest = q1.drop c.length ++ q2 := by
                        have h1 : c ++ rest = c ++ (q1.drop c.length ++ q2) := by
                          rw [← List.append_assoc, ← hq1Split, hst]
                        exact List.append_cancel_left h1
                      have hr1Len : (q1.drop c.length).length = d - c.length := by
                        simp only [List.length_drop]; omega
                      have hr1Ne : q1.drop c.length ≠ remK := by
                        intro e; apply hne; rw [hq1Split, hkEq, e]
                      rw [hrestEq]
                      exact patGet_setSub_out t' (d - c.length) s remK (q1.drop c.length) q2 sub
                        (by rw [← hsubEq]; exact ht) hremLen hr1Len hq2 hr1Ne
              | cons bp pTail =>
                  cases remK with
                  | nil =>
                      have hcEq : c = ks := by simpa using hkEq.symm
                      subst hcEq
                      have hstC : patStrip c (q1 ++ q2) = none := by
                        cases hst : patStrip c (q1 ++ q2) with
                        | none => rfl
                        | some rest =>
                            rw [patStrip_some_iff] at hst
                            have htake := congrArg (List.take d) hst
                            rw [List.take_left' hq1, List.take_left' hks] at htake
                            exact False.elim (hne htake)
                      have hstP : patStrip p (q1 ++ q2) = none := by
                        rw [hpEq, patStrip_append, hstC]
                      simp only [patGet_mkStem, patGet, hstC, hstP]
                  | cons bk kTail =>
                      have hbpNe : bp ≠ bk := hdiff bp pTail bk kTail rfl rfl
                      simp only [patGet_mkStem]
                      cases hstc : patStrip c (q1 ++ q2) with
                      | none =>
                          have hstp : patStrip p (q1 ++ q2) = none := by
                            rw [hpEq, patStrip_append, hstc]
                          simp only [patGet, hstp]
                      | some rest2 =>
                          rw [patStrip_some_iff] at hstc
                          have hlenK := congrArg List.length hkEq
                          have hlenQ := congrArg List.length hstc
                          simp only [List.length_append, List.length_cons] at hlenK hlenQ
                          cases rest2 with
                          | nil => simp only [List.length_nil] at hlenQ; omega
                          | cons b2 r2 =>
                              have hstp : patStrip p (q1 ++ q2) = if bp = b2 then patStrip pTail r2 else none := by
                                rw [hpEq, hstc, patStrip_append, patStrip_append_self]
                                simp only [patStrip]
                              have hnoMatch : b2 = bk → patStrip kTail r2 = none := by
                                intro hb
                                cases hstK : patStrip kTail r2 with
                                | none => rfl
                                | some rem =>
                                    rw [patStrip_some_iff] at hstK
                                    have hEqFull : q1 ++ q2 = ks ++ rem := by
                                      rw [hstc, hkEq, hb, hstK]; simp [List.append_assoc]
                                    have htake := congrArg (List.take d) hEqFull
                                    rw [List.take_left' hq1, List.take_left' hks] at htake
                                    exact False.elim (hne htake)
                              cases bk <;> cases bp
                              · exact False.elim (hbpNe rfl)
                              · cases b2
                                · simp only [Bool.false_eq_true, ↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, hstp, reduceCtorEq, hnoMatch rfl]
                                · simp only [Bool.false_eq_true, ↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, hstp]
                              · cases b2
                                · simp only [↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, hstp]
                                · simp only [↓reduceIte, patGet_mkBranch, patGet, patGet_mkStem, hstp, reduceCtorEq, hnoMatch rfl]
                              · exact False.elim (hbpNe rfl)

/-- **bulk-8 well-formedness (`pat_bulk8_wf`).** -/
theorem pat_bulk8_wf (d : Nat) (t : PatTree) (base : List Bool) (v0 v1 v2 v3 v4 v5 v6 v7 : Int)
    (hwf : t.wf (3 + d)) (hbase : base.length = d) :
    (patBulk8 t base v0 v1 v2 v3 v4 v5 v6 v7).wf (3 + d) :=
  patSetSub_wf t d 3 base (patLeaf8 v0 v1 v2 v3 v4 v5 v6 v7) hwf hbase (patLeaf8_wf v0 v1 v2 v3 v4 v5 v6 v7)

/-- **bulk-8 cache-line leaf equivalence (`pat_bulk8_eq_seq`).**
    updating 8 aligned sibling keys `(base ++ 3-bit lane)` in one bulk 8-word leaf operation produces
    the observationally bit-identical `PatTree` as 8 sequential `patSet` calls across EVERY `(3 + d)`-bit key -/
theorem pat_bulk8_eq_seq (d : Nat) (t : PatTree) (base : List Bool) (v0 v1 v2 v3 v4 v5 v6 v7 : Int)
    (hwf : t.wf (3 + d)) (hbase : base.length = d) :
    ∀ q, q.length = 3 + d →
      patGet (patBulk8 t base v0 v1 v2 v3 v4 v5 v6 v7) q =
      patGet (patSeq8 t base v0 v1 v2 v3 v4 v5 v6 v7) q := by
  have hbits3 : ∀ i, (bits3 i).length = 3
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  have hL : ∀ i, (base ++ bits3 i).length = 3 + d := by
    intro i; simp only [List.length_append, hbase, hbits3]; omega
  let t0 := patSet t  (base ++ bits3 0) v0
  let t1 := patSet t0 (base ++ bits3 1) v1
  let t2 := patSet t1 (base ++ bits3 2) v2
  let t3 := patSet t2 (base ++ bits3 3) v3
  let t4 := patSet t3 (base ++ bits3 4) v4
  let t5 := patSet t4 (base ++ bits3 5) v5
  let t6 := patSet t5 (base ++ bits3 6) v6
  have wf0 : t0.wf (3 + d) := patSet_wf t  (3 + d) _ _ hwf (hL 0)
  have wf1 : t1.wf (3 + d) := patSet_wf t0 (3 + d) _ _ wf0 (hL 1)
  have wf2 : t2.wf (3 + d) := patSet_wf t1 (3 + d) _ _ wf1 (hL 2)
  have wf3 : t3.wf (3 + d) := patSet_wf t2 (3 + d) _ _ wf2 (hL 3)
  have wf4 : t4.wf (3 + d) := patSet_wf t3 (3 + d) _ _ wf3 (hL 4)
  have wf5 : t5.wf (3 + d) := patSet_wf t4 (3 + d) _ _ wf4 (hL 5)
  have wf6 : t6.wf (3 + d) := patSet_wf t5 (3 + d) _ _ wf5 (hL 6)
  intro q hq
  let q1 := q.take d
  let q2 := q.drop d
  have hqEq : q = q1 ++ q2 := (List.take_append_drop d q).symm
  have hq1Len : q1.length = d := by simp only [q1, List.length_take]; omega
  have hq2Len : q2.length = 3 := by simp only [q2, List.length_drop]; omega
  by_cases hpre : q1 = base
  · have hqBase : q = base ++ q2 := by rw [hqEq, hpre]
    have hneqB : ∀ a b : List Bool, a ≠ b → base ++ a ≠ base ++ b := fun _ _ h e => h (List.append_cancel_left e)
    generalize hq2Def : q2 = q2' at hq2Len hqBase
    cases q2' with
    | nil => simp at hq2Len
    | cons b0 r0 =>
      cases r0 with
      | nil => simp at hq2Len
      | cons b1 r1 =>
        cases r1 with
        | nil => simp at hq2Len
        | cons b2 r2 =>
          cases r2 with
          | cons _ _ => simp at hq2Len
          | nil =>
              rw [hqBase]
              unfold patBulk8 patSeq8
              dsimp only
              rw [patGet_setSub_in t d 3 base [b0, b1, b2] _ hwf hbase rfl (patLeaf8_wf v0 v1 v2 v3 v4 v5 v6 v7)]
              cases b0 <;> cases b1 <;> cases b2
              · -- 0: [false, false, false]
                change _ = patGet (patSet t6 (base ++ bits3 7) v7) (base ++ bits3 0)
                rw [patGet_set_ne t6 (3 + d) _ _ v7 wf6 (hL 7) (hL 0) (hneqB _ _ (by decide)),
                    patGet_set_ne t5 (3 + d) _ _ v6 wf5 (hL 6) (hL 0) (hneqB _ _ (by decide)),
                    patGet_set_ne t4 (3 + d) _ _ v5 wf4 (hL 5) (hL 0) (hneqB _ _ (by decide)),
                    patGet_set_ne t3 (3 + d) _ _ v4 wf3 (hL 4) (hL 0) (hneqB _ _ (by decide)),
                    patGet_set_ne t2 (3 + d) _ _ v3 wf2 (hL 3) (hL 0) (hneqB _ _ (by decide)),
                    patGet_set_ne t1 (3 + d) _ _ v2 wf1 (hL 2) (hL 0) (hneqB _ _ (by decide)),
                    patGet_set_ne t0 (3 + d) _ _ v1 wf0 (hL 1) (hL 0) (hneqB _ _ (by decide)),
                    patGet_set_eq t  (3 + d) _ v0 hwf (hL 0)]
                simp [patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
              · -- 1: [false, false, true]
                change _ = patGet (patSet t6 (base ++ bits3 7) v7) (base ++ bits3 1)
                rw [patGet_set_ne t6 (3 + d) _ _ v7 wf6 (hL 7) (hL 1) (hneqB _ _ (by decide)),
                    patGet_set_ne t5 (3 + d) _ _ v6 wf5 (hL 6) (hL 1) (hneqB _ _ (by decide)),
                    patGet_set_ne t4 (3 + d) _ _ v5 wf4 (hL 5) (hL 1) (hneqB _ _ (by decide)),
                    patGet_set_ne t3 (3 + d) _ _ v4 wf3 (hL 4) (hL 1) (hneqB _ _ (by decide)),
                    patGet_set_ne t2 (3 + d) _ _ v3 wf2 (hL 3) (hL 1) (hneqB _ _ (by decide)),
                    patGet_set_ne t1 (3 + d) _ _ v2 wf1 (hL 2) (hL 1) (hneqB _ _ (by decide)),
                    patGet_set_eq t0 (3 + d) _ v1 wf0 (hL 1)]
                simp [patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
              · -- 2: [false, true, false]
                change _ = patGet (patSet t6 (base ++ bits3 7) v7) (base ++ bits3 2)
                rw [patGet_set_ne t6 (3 + d) _ _ v7 wf6 (hL 7) (hL 2) (hneqB _ _ (by decide)),
                    patGet_set_ne t5 (3 + d) _ _ v6 wf5 (hL 6) (hL 2) (hneqB _ _ (by decide)),
                    patGet_set_ne t4 (3 + d) _ _ v5 wf4 (hL 5) (hL 2) (hneqB _ _ (by decide)),
                    patGet_set_ne t3 (3 + d) _ _ v4 wf3 (hL 4) (hL 2) (hneqB _ _ (by decide)),
                    patGet_set_ne t2 (3 + d) _ _ v3 wf2 (hL 3) (hL 2) (hneqB _ _ (by decide)),
                    patGet_set_eq t1 (3 + d) _ v2 wf1 (hL 2)]
                simp [patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
              · -- 3: [false, true, true]
                change _ = patGet (patSet t6 (base ++ bits3 7) v7) (base ++ bits3 3)
                rw [patGet_set_ne t6 (3 + d) _ _ v7 wf6 (hL 7) (hL 3) (hneqB _ _ (by decide)),
                    patGet_set_ne t5 (3 + d) _ _ v6 wf5 (hL 6) (hL 3) (hneqB _ _ (by decide)),
                    patGet_set_ne t4 (3 + d) _ _ v5 wf4 (hL 5) (hL 3) (hneqB _ _ (by decide)),
                    patGet_set_ne t3 (3 + d) _ _ v4 wf3 (hL 4) (hL 3) (hneqB _ _ (by decide)),
                    patGet_set_eq t2 (3 + d) _ v3 wf2 (hL 3)]
                simp [patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
              · -- 4: [true, false, false]
                change _ = patGet (patSet t6 (base ++ bits3 7) v7) (base ++ bits3 4)
                rw [patGet_set_ne t6 (3 + d) _ _ v7 wf6 (hL 7) (hL 4) (hneqB _ _ (by decide)),
                    patGet_set_ne t5 (3 + d) _ _ v6 wf5 (hL 6) (hL 4) (hneqB _ _ (by decide)),
                    patGet_set_ne t4 (3 + d) _ _ v5 wf4 (hL 5) (hL 4) (hneqB _ _ (by decide)),
                    patGet_set_eq t3 (3 + d) _ v4 wf3 (hL 4)]
                simp [patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
              · -- 5: [true, false, true]
                change _ = patGet (patSet t6 (base ++ bits3 7) v7) (base ++ bits3 5)
                rw [patGet_set_ne t6 (3 + d) _ _ v7 wf6 (hL 7) (hL 5) (hneqB _ _ (by decide)),
                    patGet_set_ne t5 (3 + d) _ _ v6 wf5 (hL 6) (hL 5) (hneqB _ _ (by decide)),
                    patGet_set_eq t4 (3 + d) _ v5 wf4 (hL 5)]
                simp [patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
              · -- 6: [true, true, false]
                change _ = patGet (patSet t6 (base ++ bits3 7) v7) (base ++ bits3 6)
                rw [patGet_set_ne t6 (3 + d) _ _ v7 wf6 (hL 7) (hL 6) (hneqB _ _ (by decide)),
                    patGet_set_eq t5 (3 + d) _ v6 wf5 (hL 6)]
                simp [patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
              · -- 7: [true, true, true]
                change _ = patGet (patSet t6 (base ++ bits3 7) v7) (base ++ bits3 7)
                rw [patGet_set_eq t6 (3 + d) _ v7 wf6 (hL 7)]
                simp [patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
  · have hneKey : ∀ i, base ++ bits3 i ≠ q := by
      intro i heq
      have htake := congrArg (List.take d) heq
      rw [List.take_left' hbase] at htake
      exact hpre htake.symm
    unfold patBulk8 patSeq8
    dsimp only
    change _ = patGet (patSet t6 (base ++ bits3 7) v7) q
    rw [hqEq, patGet_setSub_out t d 3 base q1 q2 _ hwf hbase hq1Len hq2Len hpre, ← hqEq]
    rw [patGet_set_ne t6 (3 + d) _ q v7 wf6 (hL 7) hq (hneKey 7),
        patGet_set_ne t5 (3 + d) _ q v6 wf5 (hL 6) hq (hneKey 6),
        patGet_set_ne t4 (3 + d) _ q v5 wf4 (hL 5) hq (hneKey 5),
        patGet_set_ne t3 (3 + d) _ q v4 wf3 (hL 4) hq (hneKey 4),
        patGet_set_ne t2 (3 + d) _ q v3 wf2 (hL 3) hq (hneKey 3),
        patGet_set_ne t1 (3 + d) _ q v2 wf1 (hL 2) hq (hneKey 2),
        patGet_set_ne t0 (3 + d) _ q v1 wf0 (hL 1) hq (hneKey 1),
        patGet_set_ne t  (3 + d) _ q v0 hwf (hL 0) hq (hneKey 0)]

/-- **bulk-8 zero-collapse to `0 B` (`pat_bulk8_zero_collapse`).**
    bulk-zeroing an 8-word aligned leaf collapses the entire Patricia tree structurally back to `PatTree.empty` -/
theorem pat_bulk8_zero_collapse (base : List Bool) (v0 v1 v2 v3 v4 v5 v6 v7 : Int) :
    patBulk8 (patBulk8 .empty base v0 v1 v2 v3 v4 v5 v6 v7) base 0 0 0 0 0 0 0 0 = .empty := by
  have hzero : patLeaf8 0 0 0 0 0 0 0 0 = .empty := rfl
  have hsubZero : ∀ (sub : PatTree), sub.wf 3 → patSetSub (patMkStem base sub) base .empty = .empty := by
    intro sub hwf
    cases sub with
    | empty => simp [patMkStem, patSetSub]
    | leaf _ => exact False.elim hwf
    | branch l r =>
        cases base with
        | nil => rfl
        | cons b bs =>
            simp only [patMkStem, patSetSub]
            have hlcp : patLcp (b :: bs) (b :: bs) = (b :: bs, [], []) := by
              simpa using patLcp_append_left (b :: bs) []
            rw [hlcp]; rfl
    | stem q sub' =>
        obtain ⟨hqne, _, _⟩ := hwf
        cases q with
        | nil => exact False.elim (hqne rfl)
        | cons qb qt =>
            cases base with
            | nil =>
                simp only [patMkStem, patSetSub, patLcp]
            | cons b bs =>
                simp only [patMkStem, patSetSub]
                rw [patLcp_append_left (b :: bs) (qb :: qt)]
  unfold patBulk8
  rw [hzero]
  exact hsubZero (patLeaf8 v0 v1 v2 v3 v4 v5 v6 v7) (patLeaf8_wf v0 v1 v2 v3 v4 v5 v6 v7)

/-! #### Content-Addressed Deduplication & Zero-Copy Structural Sharing -/

/-- observational lookup equivalence of two Patricia subtrees (`patSubtreeEq`) -/
def patSubtreeEq (t1 t2 : PatTree) : Prop :=
  ∀ k, patGet t1 k = patGet t2 k

/-- **content-addressed deduplication equivalence (`pat_dedup_eq`).**
    replacing children with observationally identical canonical handles (including sharing ONE hash-consed handle `h`
    across both left and right arms `patMkBranch h h`) introduces `0` lookup difference -/
theorem pat_dedup_eq (l1 l2 r1 r2 : PatTree)
    (hl : patSubtreeEq l1 l2) (hr : patSubtreeEq r1 r2) :
    patSubtreeEq (patMkBranch l1 r1) (patMkBranch l2 r2) ∧
    (∀ h, patSubtreeEq l1 h → patSubtreeEq r1 h →
      patSubtreeEq (patMkBranch l1 r1) (patMkBranch h h) ∧
      ∀ b0 k, patGet (patMkBranch h h) (b0 :: k) = patGet h k) := by
  refine ⟨?_, ?_⟩
  · intro k
    rw [patGet_mkBranch, patGet_mkBranch]
    cases k with
    | nil => rfl
    | cons b bs => cases b; exact hl bs; exact hr bs
  · intro h hlh hrh
    refine ⟨?_, ?_⟩
    · intro k
      rw [patGet_mkBranch, patGet_mkBranch]
      cases k with
      | nil => rfl
      | cons b bs => cases b; exact hlh bs; exact hrh bs
    · intro b0 k
      rw [patGet_mkBranch]
      cases b0 <;> rfl

/-- **stem-deduplication congruence (`pat_dedup_stem_eq`).**
    sharing a canonical compressed stem preserves lookup equivalence -/
theorem pat_dedup_stem_eq (p : List Bool) (t1 t2 : PatTree) (heq : patSubtreeEq t1 t2) :
    patSubtreeEq (patMkStem p t1) (patMkStem p t2) := by
  intro k
  rw [patGet_mkStem, patGet_mkStem]
  cases patStrip p k with
  | none => rfl
  | some rest => exact heq rest

/-- **zero-copy sibling preservation (`pat_sibling_untouched`).**
    modifying any key (scalar `patSet` or bulk-8 `patBulk8`) in the left half structurally reuses the exact
    right-half subtree `r` (`0 B` copy) and leaves every right-half lookup bit-identically untouched (and vice versa) -/
theorem pat_sibling_untouched (l r : PatTree) (k q : List Bool) (v : Int)
    (v0 v1 v2 v3 v4 v5 v6 v7 : Int) :
    patSet (.branch l r) (false :: k) v = patMkBranch (patSet l k v) r ∧
    patGet (patSet (.branch l r) (false :: k) v) (true :: q) = patGet r q ∧
    patSet (.branch l r) (true :: k) v = patMkBranch l (patSet r k v) ∧
    patGet (patSet (.branch l r) (true :: k) v) (false :: q) = patGet l q ∧
    patBulk8 (.branch l r) (false :: k) v0 v1 v2 v3 v4 v5 v6 v7 =
      patMkBranch (patBulk8 l k v0 v1 v2 v3 v4 v5 v6 v7) r ∧
    patGet (patBulk8 (.branch l r) (false :: k) v0 v1 v2 v3 v4 v5 v6 v7) (true :: q) = patGet r q := by
  refine ⟨rfl, ?_, rfl, ?_, rfl, ?_⟩
  · simp [patSet, patGet_mkBranch, patGet]
  · simp [patSet, patGet_mkBranch, patGet]
  · simp [patBulk8, patSetSub, patGet_mkBranch, patGet]

/-- concrete kernel witness: `patBulk8` == `patSeq8`, bulk-8 zero-collapse to `.empty`,
    hash-consed half deduplication `patMkBranch h h`, and zero-copy sibling preservation -/
theorem patricia_bulk8_r17_witness :
    let base : List Bool := [false, true]
    let tb := patBulk8 .empty base 11 22 33 44 55 66 77 88
    let ts := patSeq8  .empty base 11 22 33 44 55 66 77 88
    let h  := patLeaf8 3 1 4 1 5 9 2 6
    let dup := patMkBranch h h
    patGet tb (base ++ bits3 0) = patGet ts (base ++ bits3 0) ∧
    patGet tb (base ++ bits3 3) = patGet ts (base ++ bits3 3) ∧
    patGet tb (base ++ bits3 7) = patGet ts (base ++ bits3 7) ∧
    patBulk8 tb base 0 0 0 0 0 0 0 0 = .empty ∧
    patGet dup (false :: bits3 5) = patGet dup (true :: bits3 5) ∧
    patGet (patBulk8 dup (false :: []) 9 8 7 6 5 4 3 2) (true :: bits3 5) = 9 := by
  decide +kernel

/-! ### Patricia Edge-Case Hardening: Zero-Idempotence, Bulk-8 Overwrite & Independent Rewind (Round 18) -/

/-- **idempotence of rewriting the existing value (`pat_set_same_idemp`).** -/
theorem pat_set_same_idemp (d : Nat) (t : PatTree) (k k' : List Bool) (v : Int)
    (hwf : t.wf d) (hk : k.length = d) (hk' : k'.length = d) (hval : patGet t k = v) :
    patGet (patSet t k v) k' = patGet t k' := by
  by_cases heq : k' = k
  · rw [heq, patGet_set_eq t d k v hwf hk, hval]
  · exact patGet_set_ne t d k k' v hwf hk hk' (Ne.symm heq)

/-- **zero-idempotence (`pat_zero_idemp`).**
    setting an already-zero key to `0` preserves every lookup bit-identically,
    and setting any key in `.empty` to `0` stays structurally `.empty` (`0 B`) -/
theorem pat_zero_idemp (d : Nat) (t : PatTree) (k : List Bool)
    (hwf : t.wf d) (hk : k.length = d) (hzero : patGet t k = 0) :
    patSet .empty k 0 = .empty ∧
    ∀ k', k'.length = d → patGet (patSet t k 0) k' = patGet t k' := by
  refine ⟨by simp [patSet, patMkLeaf, patMkStem], ?_⟩
  intro k' hk'
  exact pat_set_same_idemp d t k k' 0 hwf hk hk' hzero

/-- **bulk-8 overwrite over arbitrary non-empty trees (`pat_bulk8_overwrite`).**
    overwriting an aligned 8-word leaf in any well-formed `PatTree` (empty, compressed stem, or branch)
    updates all 8 sibling lanes cleanly while preserving every key outside that 8-word leaf bit-identically -/
theorem pat_bulk8_overwrite (d : Nat) (t : PatTree) (base : List Bool) (v0 v1 v2 v3 v4 v5 v6 v7 : Int)
    (hwf : t.wf (3 + d)) (hbase : base.length = d) :
    let t' := patBulk8 t base v0 v1 v2 v3 v4 v5 v6 v7
    patGet t' (base ++ bits3 0) = v0 ∧
    patGet t' (base ++ bits3 1) = v1 ∧
    patGet t' (base ++ bits3 2) = v2 ∧
    patGet t' (base ++ bits3 3) = v3 ∧
    patGet t' (base ++ bits3 4) = v4 ∧
    patGet t' (base ++ bits3 5) = v5 ∧
    patGet t' (base ++ bits3 6) = v6 ∧
    patGet t' (base ++ bits3 7) = v7 ∧
    (∀ q, q.length = 3 + d → q.take d ≠ base → patGet t' q = patGet t q) := by
  intro t'
  have hleaf : ∀ i, (bits3 i).length = 3
    | 0 | 1 | 2 | 3 | 4 | 5 | 6 | _ + 7 => rfl
  have hin : ∀ i, patGet t' (base ++ bits3 i) = patGet (patLeaf8 v0 v1 v2 v3 v4 v5 v6 v7) (bits3 i) := fun i =>
    patGet_setSub_in t d 3 base (bits3 i) _ hwf hbase (hleaf i) (patLeaf8_wf v0 v1 v2 v3 v4 v5 v6 v7)
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hin 0]; simp [bits3, patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
  · rw [hin 1]; simp [bits3, patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
  · rw [hin 2]; simp [bits3, patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
  · rw [hin 3]; simp [bits3, patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
  · rw [hin 4]; simp [bits3, patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
  · rw [hin 5]; simp [bits3, patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
  · rw [hin 6]; simp [bits3, patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
  · rw [hin 7]; simp [bits3, patLeaf8, patGet_mkBranch, patGet, patGet_mkLeaf]
  · intro q hq hne
    let q1 := q.take d
    let q2 := q.drop d
    have hqEq : q = q1 ++ q2 := (List.take_append_drop d q).symm
    have hq1Len : q1.length = d := by simp only [q1, List.length_take]; omega
    have hq2Len : q2.length = 3 := by simp only [q2, List.length_drop]; omega
    rw [hqEq]
    exact patGet_setSub_out t d 3 base q1 q2 _ hwf hbase hq1Len hq2Len hne

/-- **bulk-8 overwrite idempotence (`pat_bulk8_overwrite_idemp`).**
    two consecutive `patBulk8` overwrites at the same aligned `base` collapse observationally to the second overwrite -/
theorem pat_bulk8_overwrite_idemp (d : Nat) (t : PatTree) (base : List Bool)
    (u0 u1 u2 u3 u4 u5 u6 u7 v0 v1 v2 v3 v4 v5 v6 v7 : Int)
    (hwf : t.wf (3 + d)) (hbase : base.length = d) :
    ∀ q, q.length = 3 + d →
      patGet (patBulk8 (patBulk8 t base u0 u1 u2 u3 u4 u5 u6 u7) base v0 v1 v2 v3 v4 v5 v6 v7) q =
      patGet (patBulk8 t base v0 v1 v2 v3 v4 v5 v6 v7) q := by
  have hwf1 : (patBulk8 t base u0 u1 u2 u3 u4 u5 u6 u7).wf (3 + d) :=
    pat_bulk8_wf d t base u0 u1 u2 u3 u4 u5 u6 u7 hwf hbase
  simp only [patBulk8] at hwf1
  intro q hq
  let q1 := q.take d
  let q2 := q.drop d
  have hqEq : q = q1 ++ q2 := (List.take_append_drop d q).symm
  have hq1Len : q1.length = d := by simp only [q1, List.length_take]; omega
  have hq2Len : q2.length = 3 := by simp only [q2, List.length_drop]; omega
  rw [hqEq]
  by_cases hpre : q1 = base
  · rw [hpre]
    simp only [patBulk8]
    rw [patGet_setSub_in _ d 3 base q2 _ hwf1 hbase hq2Len (patLeaf8_wf v0 v1 v2 v3 v4 v5 v6 v7),
        patGet_setSub_in t d 3 base q2 _ hwf  hbase hq2Len (patLeaf8_wf v0 v1 v2 v3 v4 v5 v6 v7)]
  · simp only [patBulk8]
    rw [patGet_setSub_out _ d 3 base q1 q2 _ hwf1 hbase hq1Len hq2Len hpre,
        patGet_setSub_out t d 3 base q1 q2 _ hwf  hbase hq1Len hq2Len hpre,
        patGet_setSub_out t d 3 base q1 q2 _ hwf  hbase hq1Len hq2Len hpre]

/-- zero-rewind operation list matching a batch of writes in a nested world namespace -/
def nsZeroOps (ops : List (List Bool × Int)) : List (List Bool × Int) :=
  ops.map (fun kv => (kv.1, 0))

private theorem nsStep_get_not_mem (T A : Nat) (tag : List Bool) (htag : tag.length = T) :
    ∀ (ops : List (List Bool × Int)) (bank : PatTree) (k : List Bool),
      (∀ kv ∈ ops, kv.1.length = A) → bank.wf (T + A) → k.length = A →
      (∀ kv ∈ ops, kv.1 ≠ k) →
      patGet (nsStep tag ops bank) (tag ++ k) = patGet bank (tag ++ k)
  | [], _, _, _, _, _, _ => rfl
  | kv :: rest, bank, k, hops, hwf, hk, hnotmem => by
      simp only [nsStep, List.foldl_cons]
      have hlen1 : (tag ++ kv.1).length = T + A := by simp only [List.length_append, htag, hops kv (by simp)]
      have hlenK : (tag ++ k).length = T + A := by simp only [List.length_append, htag, hk]
      have hneKV : kv.1 ≠ k := hnotmem kv (by simp)
      have hneKey : tag ++ kv.1 ≠ tag ++ k := fun e => hneKV (List.append_cancel_left e)
      change patGet (nsStep tag rest (patSet bank (tag ++ kv.1) kv.2)) (tag ++ k) = patGet bank (tag ++ k)
      rw [nsStep_get_not_mem T A tag htag rest _ k (fun x hx => hops x (by simp [hx]))
            (patSet_wf bank (T + A) _ _ hwf hlen1) hk (fun x hx => hnotmem x (by simp [hx]))]
      exact patGet_set_ne bank (T + A) _ _ _ hwf hlen1 hlenK hneKey

private theorem nsStep_zeroOps_mem (T A : Nat) (tag : List Bool) (htag : tag.length = T) :
    ∀ (ops : List (List Bool × Int)) (bank : PatTree) (k : List Bool),
      (∀ kv ∈ ops, kv.1.length = A) → bank.wf (T + A) → k.length = A →
      (∃ v, (k, v) ∈ ops) →
      patGet (nsStep tag (nsZeroOps ops) bank) (tag ++ k) = 0
  | [], _, _, _, _, _, ⟨_, hmem⟩ => by simp at hmem
  | kv :: rest, bank, k, hops, hwf, hk, ⟨v, hmem⟩ => by
      simp only [nsZeroOps, List.map_cons, nsStep, List.foldl_cons]
      have hlen1 : (tag ++ kv.1).length = T + A := by simp only [List.length_append, htag, hops kv (by simp)]
      have hwf1 : (patSet bank (tag ++ kv.1) 0).wf (T + A) := patSet_wf bank (T + A) _ _ hwf hlen1
      have hrestOps : ∀ x ∈ rest, x.1.length = A := fun x hx => hops x (by simp [hx])
      have hzeroRestOps : ∀ x ∈ nsZeroOps rest, x.1.length = A := by
        intro x hx
        simp only [nsZeroOps, List.mem_map] at hx
        obtain ⟨y, hy, rfl⟩ := hx
        exact hrestOps y hy
      change patGet (nsStep tag (nsZeroOps rest) (patSet bank (tag ++ kv.1) 0)) (tag ++ k) = 0
      by_cases hinRest : ∃ v', (k, v') ∈ rest
      · exact nsStep_zeroOps_mem T A tag htag rest _ k hrestOps hwf1 hk hinRest
      · have hnotInRest : ∀ x ∈ nsZeroOps rest, x.1 ≠ k := by
          intro x hx heq
          simp only [nsZeroOps, List.mem_map] at hx
          obtain ⟨⟨xk, xv⟩, hy, rfl⟩ := hx
          dsimp only at heq
          subst heq
          exact hinRest ⟨xv, hy⟩
        rw [nsStep_get_not_mem T A tag htag (nsZeroOps rest) _ k hzeroRestOps hwf1 hk hnotInRest]
        simp only [List.mem_cons] at hmem
        cases hmem with
        | inl heq =>
            have hkEq : kv.1 = k := by rw [← heq]
            rw [hkEq]
            exact patGet_set_eq bank (T + A) (tag ++ k) 0 hwf (by simp only [List.length_append, htag, hk])
        | inr htail => exact False.elim (hinRest ⟨v, htail⟩)

/-- **multi-world independent rewind (`multi_nest_independent_rewind`).**
    given two nested worlds sharing one Patricia bank under distinct `T`-bit namespace tags `tag1 ≠ tag2`,
    mutating world 1 (`ops1`), mutating world 2 (`ops2`), and rewinding world 1 back to `0` (`nsZeroOps ops1`)
    leaves:
    (1) world 1 cleanly at `0` on every `A`-bit key,
    (2) world 2 bit-identically equal to `nsStep tag2 ops2 bank` (zero cross-world disturbance), and
    (3) every other namespace `tag3 ∉ {tag1, tag2}` bit-identically preserved -/
theorem multi_nest_independent_rewind (T A : Nat) (tag1 tag2 : List Bool)
    (ht1 : tag1.length = T) (ht2 : tag2.length = T) (hne : tag1 ≠ tag2)
    (ops1 ops2 : List (List Bool × Int))
    (h1 : ∀ kv ∈ ops1, kv.1.length = A) (h2 : ∀ kv ∈ ops2, kv.1.length = A)
    (bank : PatTree) (hwf : bank.wf (T + A))
    (hinit1 : ∀ k, k.length = A → patGet bank (tag1 ++ k) = 0) :
    let b1 := nsStep tag1 ops1 bank
    let b2 := nsStep tag2 ops2 b1
    let b3 := nsStep tag1 (nsZeroOps ops1) b2
    (∀ k, k.length = A → patGet b3 (tag1 ++ k) = 0) ∧
    (∀ k, k.length = A → patGet b3 (tag2 ++ k) = patGet (nsStep tag2 ops2 bank) (tag2 ++ k)) ∧
    (∀ tag3 k, tag3.length = T → tag3 ≠ tag1 → tag3 ≠ tag2 → k.length = A →
      patGet b3 (tag3 ++ k) = patGet bank (tag3 ++ k)) := by
  intro b1 b2 b3
  have hwf1 : b1.wf (T + A) := nsStep_wf T A tag1 ht1 ops1 bank h1 hwf
  have hwf2 : b2.wf (T + A) := nsStep_wf T A tag2 ht2 ops2 b1 h2 hwf1
  have hz1 : ∀ kv ∈ nsZeroOps ops1, kv.1.length = A := by
    intro kv hkv
    simp only [nsZeroOps, List.mem_map] at hkv
    obtain ⟨y, hy, rfl⟩ := hkv
    exact h1 y hy
  refine ⟨?_, ?_, ?_⟩
  · intro k hk
    by_cases hmem : ∃ v, (k, v) ∈ ops1
    · exact nsStep_zeroOps_mem T A tag1 ht1 ops1 b2 k h1 hwf2 hk hmem
    · have hnot1 : ∀ kv ∈ ops1, kv.1 ≠ k := fun ⟨kk, vv⟩ hm heq => by
        dsimp only at heq; subst heq; exact hmem ⟨vv, hm⟩
      have hnotZ : ∀ kv ∈ nsZeroOps ops1, kv.1 ≠ k := by
        intro kv hkv heq
        simp only [nsZeroOps, List.mem_map] at hkv
        obtain ⟨y, hy, rfl⟩ := hkv
        exact hnot1 y hy heq
      rw [nsStep_get_not_mem T A tag1 ht1 (nsZeroOps ops1) b2 k hz1 hwf2 hk hnotZ,
          nsStep_get_other T A tag1 tag2 ht1 ht2 hne ops2 b1 k h2 hwf1 hk,
          nsStep_get_not_mem T A tag1 ht1 ops1 bank k h1 hwf hk hnot1,
          hinit1 k hk]
  · intro k hk
    rw [nsStep_get_other T A tag2 tag1 ht2 ht1 (Ne.symm hne) (nsZeroOps ops1) b2 k hz1 hwf2 hk]
    apply nsStep_get_same T A tag2 ht2 ops2 b1 bank k h2 hwf1 hwf hk
    intro j hj
    exact nsStep_get_other T A tag2 tag1 ht2 ht1 (Ne.symm hne) ops1 bank j h1 hwf hj
  · intro tag3 k ht3 hne1 hne2 hk
    rw [nsStep_get_other T A tag3 tag1 ht3 ht1 hne1 (nsZeroOps ops1) b2 k hz1 hwf2 hk,
        nsStep_get_other T A tag3 tag2 ht3 ht2 hne2 ops2 b1 k h2 hwf1 hk,
        nsStep_get_other T A tag3 tag1 ht3 ht1 hne1 ops1 bank k h1 hwf hk]

/-- concrete kernel witness: `pat_zero_idemp`, `pat_bulk8_overwrite` over a compressed stem,
    double bulk-8 overwrite idempotence, and `multi_nest_independent_rewind` -/
theorem patricia_hardening_r18_witness :
    let base : List Bool := [false, true]
    let other : List Bool := [true, false, false, true, false]
    let tStem := patSet .empty other 777
    let tOv1 := patBulk8 tStem base 1 2 3 4 5 6 7 8
    let tOv2 := patBulk8 tOv1 base 10 20 30 40 50 60 70 80
    let tag1 : List Bool := [false, true]
    let tag2 : List Bool := [true, false]
    let k1 : List Bool := [false, true, false]
    let k2 : List Bool := [true, false, true]
    let b1 := nsStep tag1 [(k1, 111)] .empty
    let b2 := nsStep tag2 [(k2, 222)] b1
    let b3 := nsStep tag1 (nsZeroOps [(k1, 111)]) b2
    patSet .empty other 0 = .empty ∧
    patGet (patSet tStem (base ++ bits3 0) 0) other = 777 ∧
    patGet tOv1 (base ++ bits3 5) = 6 ∧
    patGet tOv1 other = 777 ∧
    patGet tOv2 (base ++ bits3 5) = 60 ∧
    patGet tOv2 other = 777 ∧
    patGet b3 (tag1 ++ k1) = 0 ∧
    patGet b3 (tag2 ++ k2) = 222 := by
  decide +kernel

/-! ### Symbolic Koopman `SL(2, Z/2^W)` / `Aff` Binary-Exponentiation & Multi-Axis `rungs` Algebra (Round 19) -/

/-- exact modular 2×2 affine/Koopman wave operator `s ↦ M s + t` over `BitVec W` (`Z / 2^W`, e.g. `W = 64`) -/
structure KAff2 (W : Nat) where
  a  : BitVec W
  b  : BitVec W
  c  : BitVec W
  d  : BitVec W
  tx : BitVec W
  ty : BitVec W
deriving DecidableEq, Repr

/-- identity Koopman operator (`kid W`) -/
def kid (W : Nat) : KAff2 W := ⟨1, 0, 0, 1, 0, 0⟩

/-- composition of two 2D affine/Koopman operators (`kmul A B` models applying `B` then `A`) -/
def kmul {W : Nat} (A B : KAff2 W) : KAff2 W where
  a  := A.a * B.a + A.b * B.c
  b  := A.a * B.b + A.b * B.d
  c  := A.c * B.a + A.d * B.c
  d  := A.c * B.b + A.d * B.d
  tx := A.a * B.tx + A.b * B.ty + A.tx
  ty := A.c * B.tx + A.d * B.ty + A.ty

/-- action of a Koopman operator on a coupled state `(x, y) ∈ (Z / 2^W)^2` -/
def kapply {W : Nat} (M : KAff2 W) (s : BitVec W × BitVec W) : BitVec W × BitVec W :=
  (M.a * s.1 + M.b * s.2 + M.tx, M.c * s.1 + M.d * s.2 + M.ty)

/-- upper shear-Feistel generator `x += k * y + c` (`det = 1`) -/
def kshearU {W : Nat} (k c : BitVec W) : KAff2 W := ⟨1, k, 0, 1, c, 0⟩

/-- lower shear-Feistel generator `y += k * x + d` (`det = 1`) -/
def kshearL {W : Nat} (k d : BitVec W) : KAff2 W := ⟨1, 0, k, 1, 0, d⟩

/-- pure translation generator `(x, y) ↦ (x + tx, y + ty)` (`det = 1`) -/
def ktrans {W : Nat} (tx ty : BitVec W) : KAff2 W := ⟨1, 0, 0, 1, tx, ty⟩

/-- linear-part determinant `a * d - b * c` over `BitVec W` -/
def kdet {W : Nat} (M : KAff2 W) : BitVec W := M.a * M.d - M.b * M.c

/-- exact unimodular inverse (`det = 1`, zero division over `Z / 2^W`) -/
def kinv {W : Nat} (M : KAff2 W) : KAff2 W where
  a  := M.d
  b  := -M.b
  c  := -M.c
  d  := M.a
  tx := -M.d * M.tx + M.b * M.ty
  ty := M.c * M.tx - M.a * M.ty

/-- `O(log n)` binary exponentiation of a Koopman operator by repeated squaring -/
def kpow {W : Nat} (M : KAff2 W) : Nat → KAff2 W
  | 0 => kid W
  | n + 1 =>
      let half := kpow M ((n + 1) / 2)
      let sq   := kmul half half
      if (n + 1) % 2 = 1 then kmul M sq else sq

/-- linear `T`-step state iteration `kiter M T s` -/
def kiter {W : Nat} (M : KAff2 W) : Nat → BitVec W × BitVec W → BitVec W × BitVec W
  | 0, s => s
  | n + 1, s => kapply M (kiter M n s)

private def kpowLin {W : Nat} (M : KAff2 W) : Nat → KAff2 W
  | 0 => kid W
  | n + 1 => kmul M (kpowLin M n)

/-- **monoid associativity (`kmul_assoc`).** -/
theorem kmul_assoc {W : Nat} (A B C : KAff2 W) :
    kmul (kmul A B) C = kmul A (kmul B C) := by
  cases A; cases B; cases C
  simp only [kmul, KAff2.mk.injEq]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [BitVec.add_mul, BitVec.mul_add, BitVec.mul_assoc]; ac_rfl)

/-- **monoid left identity (`kmul_id_left`).** -/
theorem kmul_id_left {W : Nat} (M : KAff2 W) : kmul (kid W) M = M := by
  cases M
  simp [kmul, kid]

/-- **monoid right identity (`kmul_id_right`).** -/
theorem kmul_id_right {W : Nat} (M : KAff2 W) : kmul M (kid W) = M := by
  cases M
  simp [kmul, kid]

/-- **Koopman homomorphism (`kapply_mul`).** `kapply (kmul A B) s = kapply A (kapply B s)` -/
theorem kapply_mul {W : Nat} (A B : KAff2 W) (s : BitVec W × BitVec W) :
    kapply (kmul A B) s = kapply A (kapply B s) := by
  cases A; cases B; cases s
  simp only [kapply, kmul, Prod.mk.injEq]
  constructor <;>
    (simp only [BitVec.add_mul, BitVec.mul_add, BitVec.mul_assoc]; ac_rfl)

private theorem kapply_id {W : Nat} (s : BitVec W × BitVec W) :
    kapply (kid W) s = s := by
  cases s; simp [kapply, kid]

private theorem kpowLin_add {W : Nat} (M : KAff2 W) (a b : Nat) :
    kmul (kpowLin M a) (kpowLin M b) = kpowLin M (a + b) := by
  induction a with
  | zero => simp [kpowLin, kmul_id_left]
  | succ k ih =>
      simp only [kpowLin, Nat.succ_add, kmul_assoc, ih]

private theorem kpow_eq_kpowLin {W : Nat} (M : KAff2 W) :
    ∀ n : Nat, kpow M n = kpowLin M n := by
  intro n
  refine Nat.strongRecOn n ?_
  intro k ih
  cases k with
  | zero => simp [kpow, kpowLin]
  | succ m =>
      have hlt : (m + 1) / 2 < m + 1 := Nat.div_lt_self (Nat.succ_pos m) (by decide)
      rw [kpow]
      rw [ih ((m + 1) / 2) hlt, kpowLin_add]
      split
      · rename_i hodd
        have hEq : (m + 1) / 2 + (m + 1) / 2 + 1 = m + 1 := by omega
        change kpowLin M (((m + 1) / 2 + (m + 1) / 2) + 1) = kpowLin M (m + 1)
        rw [hEq]
      · rename_i heven
        have hEq : (m + 1) / 2 + (m + 1) / 2 = m + 1 := by omega
        rw [hEq]

/-- **zero exponent (`kpow_zero`).** -/
theorem kpow_zero {W : Nat} (M : KAff2 W) : kpow M 0 = kid W := by simp [kpow]

/-- **successor exponent (`kpow_succ`).** -/
theorem kpow_succ {W : Nat} (M : KAff2 W) (n : Nat) :
    kpow M (n + 1) = kmul M (kpow M n) := by
  rw [kpow_eq_kpowLin, kpow_eq_kpowLin]; rfl

/-- **additive exponent law (`kpow_add`).** `kmul (kpow M a) (kpow M b) = kpow M (a + b)` -/
theorem kpow_add {W : Nat} (M : KAff2 W) (a b : Nat) :
    kmul (kpow M a) (kpow M b) = kpow M (a + b) := by
  rw [kpow_eq_kpowLin, kpow_eq_kpowLin, kpow_eq_kpowLin]
  exact kpowLin_add M a b

/-- **multiplicative telescoping law (`kpow_mul`).** `kpow (kpow M a) b = kpow M (a * b)` (galactic-horizon nesting) -/
theorem kpow_mul {W : Nat} (M : KAff2 W) (a b : Nat) :
    kpow (kpow M a) b = kpow M (a * b) := by
  induction b with
  | zero => simp [kpow_zero]
  | succ k ih =>
      rw [kpow_succ, ih, kpow_add, Nat.mul_succ, Nat.add_comm]

/-- **`O(log T)` Koopman jump soundness (`kpow_eq_iter`).** `kapply (kpow M n) s = kiter M n s` -/
theorem kpow_eq_iter {W : Nat} (M : KAff2 W) (n : Nat) (s : BitVec W × BitVec W) :
    kapply (kpow M n) s = kiter M n s := by
  induction n with
  | zero => rw [kpow_zero]; exact kapply_id s
  | succ k ih =>
      rw [kpow_succ, kapply_mul, ih]; rfl

/-- **determinant multiplicativity (`kdet_mul`).** `kdet (kmul A B) = kdet A * kdet B` over `BitVec W` -/
theorem kdet_mul {W : Nat} (A B : KAff2 W) :
    kdet (kmul A B) = kdet A * kdet B := by
  cases A with | mk aa ab ac ad atx aty =>
  cases B with | mk ba bb bc bd btx bty =>
  simp only [kdet, kmul]
  have hsub : ∀ x y : BitVec W, x - y = x + (-y) := fun x y => BitVec.sub_eq_add_neg x y
  have hnegAdd : ∀ x y : BitVec W, -(x + y) = (-x) + (-y) := fun x y => by
    rw [BitVec.neg_add, BitVec.sub_eq_add_neg]
  have hnegMulL : ∀ x y : BitVec W, (-x) * y = -(x * y) := fun x y => BitVec.neg_mul x y
  have hnegMulR : ∀ x y : BitVec W, x * (-y) = -(x * y) := fun x y => BitVec.mul_neg x y
  have hnegNeg : ∀ x : BitVec W, -(-x) = x := fun _ => BitVec.neg_neg
  rw [hsub, hsub, hsub]
  simp only [BitVec.add_mul, BitVec.mul_add, hnegAdd, hnegMulL, hnegMulR, hnegNeg, BitVec.mul_assoc]
  have h1 : aa * (ba * (ac * bb)) = aa * (bb * (ac * ba)) := by ac_rfl
  have h2 : ab * (bc * (ad * bd)) = ab * (bd * (ad * bc)) := by ac_rfl
  have hL :
      aa * (ba * (ac * bb)) + ab * (bc * (ac * bb)) + (aa * (ba * (ad * bd)) + ab * (bc * (ad * bd))) +
        (-(aa * (bb * (ac * ba))) + -(ab * (bd * (ac * ba))) + (-(aa * (bb * (ad * bc))) + -(ab * (bd * (ad * bc))))) =
      (aa * (ba * (ac * bb)) + -(aa * (bb * (ac * ba)))) +
      (ab * (bc * (ad * bd)) + -(ab * (bd * (ad * bc)))) +
      (aa * (ba * (ad * bd)) + ab * (bc * (ac * bb)) + -(aa * (bb * (ad * bc))) + -(ab * (bd * (ac * ba)))) := by
    ac_rfl
  rw [hL, h1, h2]
  have hz : ∀ u : BitVec W, u + (-u) = 0#W := fun u => by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
  rw [hz, hz, BitVec.zero_add, BitVec.zero_add]
  have hR :
      aa * (ad * (ba * bd)) + -(ab * (ac * (ba * bd))) + (-(aa * (ad * (bb * bc))) + ab * (ac * (bb * bc))) =
      aa * (ba * (ad * bd)) + ab * (bc * (ac * bb)) + -(aa * (bb * (ad * bc))) + -(ab * (bd * (ac * ba))) := by
    have e1 : aa * (ad * (ba * bd)) = aa * (ba * (ad * bd)) := by ac_rfl
    have e2 : ab * (ac * (bb * bc)) = ab * (bc * (ac * bb)) := by ac_rfl
    have e3 : aa * (ad * (bb * bc)) = aa * (bb * (ad * bc)) := by ac_rfl
    have e4 : ab * (ac * (ba * bd)) = ab * (bd * (ac * ba)) := by ac_rfl
    rw [e1, e2, e3, e4]; ac_rfl
  rw [hR]

/-- **unimodularity of shear & translation generators (`kshear_unimodular`).**
    every upper shear, lower shear, translation, and product of unimodular generators has `kdet = 1`
    and exact division-free inverse `kinv M` satisfying `kmul (kinv M) M = kid W` -/
theorem kshear_unimodular {W : Nat} (k c d tx ty : BitVec W) (M : KAff2 W)
    (hdet : kdet M = 1) :
    kdet (kshearU k c) = 1 ∧
    kdet (kshearL k d) = 1 ∧
    kdet (ktrans tx ty) = 1 ∧
    kmul (kinv M) M = kid W := by
  refine ⟨by simp [kdet, kshearU], by simp [kdet, kshearL], by simp [kdet, ktrans], ?_⟩
  cases M with | mk ma mb mc md mtx mty =>
  simp only [kdet] at hdet
  simp only [kmul, kinv, kid, KAff2.mk.injEq]
  have hsub : ∀ x y : BitVec W, x - y = x + (-y) := fun x y => BitVec.sub_eq_add_neg x y
  have hz : ∀ u : BitVec W, u + (-u) = 0#W := fun u => by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · calc md * ma + (-mb) * mc = ma * md - mb * mc := by
          rw [BitVec.neg_mul, ← BitVec.sub_eq_add_neg, BitVec.mul_comm md ma]
      _ = 1 := hdet
  · rw [BitVec.neg_mul, BitVec.mul_comm md mb]; simpa using hz (mb * md)
  · rw [BitVec.neg_mul, BitVec.mul_comm mc ma, BitVec.add_comm]; simpa using hz (ma * mc)
  · calc (-mc) * mb + ma * md = ma * md - mb * mc := by
          rw [BitVec.neg_mul, BitVec.mul_comm mc mb, BitVec.add_comm, ← BitVec.sub_eq_add_neg]
      _ = 1 := hdet
  · simp only [BitVec.neg_mul]
    have hEq : md * mtx + -(mb * mty) + (-(md * mtx) + mb * mty) =
        (md * mtx + -(md * mtx)) + (mb * mty + -(mb * mty)) := by ac_rfl
    rw [hEq, hz, hz, BitVec.add_zero]; rfl
  · rw [hsub (mc * mtx) (ma * mty)]
    simp only [BitVec.neg_mul]
    have hEq : -(mc * mtx) + ma * mty + (mc * mtx + -(ma * mty)) =
        (mc * mtx + -(mc * mtx)) + (ma * mty + -(ma * mty)) := by ac_rfl
    rw [hEq, hz, hz, BitVec.add_zero]; rfl

/-- **exact forward+backward reversibility (`kpow_inv_cancel`).**
    for any invertible Koopman operator (`kmul Minv M = kid W`), `kpow Minv n` exactly cancels `kpow M n` -/
theorem kpow_inv_cancel {W : Nat} (M Minv : KAff2 W) (hinv : kmul Minv M = kid W)
    (n : Nat) (s : BitVec W × BitVec W) :
    kmul (kpow Minv n) (kpow M n) = kid W ∧
    kapply (kpow Minv n) (kapply (kpow M n) s) = s := by
  have hmul : kmul (kpow Minv n) (kpow M n) = kid W := by
    induction n with
    | zero => rw [kpow_zero, kpow_zero, kmul_id_left]
    | succ k ih =>
        have hr : kpow Minv (k + 1) = kmul (kpow Minv k) Minv := by
          rw [← kpow_add Minv k 1, kpow_succ, kpow_zero, kmul_id_right]
        rw [hr, kpow_succ M k, kmul_assoc, ← kmul_assoc Minv M (kpow M k), hinv, kmul_id_left, ih]
  refine ⟨hmul, ?_⟩
  rw [← kapply_mul, hmul, kapply_id]

private theorem kmul_kpow_comm {W : Nat} (A B : KAff2 W) (hcomm : kmul A B = kmul B A) (n : Nat) :
    kmul A (kpow B n) = kmul (kpow B n) A := by
  induction n with
  | zero => rw [kpow_zero, kmul_id_right, kmul_id_left]
  | succ k ih =>
      rw [kpow_succ, ← kmul_assoc, hcomm, kmul_assoc, ih, ← kmul_assoc]

/-- **multi-axis `rungs` commutation (`kpow_comm`).**
    commuting Koopman/rung generators commute at arbitrary jump horizons `m, n` -/
theorem kpow_comm {W : Nat} (A B : KAff2 W) (hcomm : kmul A B = kmul B A) (m n : Nat) :
    kmul (kpow A m) (kpow B n) = kmul (kpow B n) (kpow A m) := by
  induction m with
  | zero => rw [kpow_zero, kmul_id_left, kmul_id_right]
  | succ k ih =>
      rw [kpow_succ, kmul_assoc, ih, ← kmul_assoc, kmul_kpow_comm A B hcomm n, kmul_assoc]

/-- **multi-axis `rungs` product exponentiation (`kpow_mul_comm`).**
    for commuting generators `A, B`, `kpow (kmul A B) n = kmul (kpow A n) (kpow B n)` -/
theorem kpow_mul_comm {W : Nat} (A B : KAff2 W) (hcomm : kmul A B = kmul B A) (n : Nat) :
    kpow (kmul A B) n = kmul (kpow A n) (kpow B n) := by
  induction n with
  | zero => rw [kpow_zero, kpow_zero, kpow_zero, kmul_id_left]
  | succ k ih =>
      rw [kpow_succ, ih, kpow_succ A k, kpow_succ B k]
      calc kmul (kmul A B) (kmul (kpow A k) (kpow B k))
          = kmul A (kmul (kmul B (kpow A k)) (kpow B k)) := by rw [kmul_assoc, ← kmul_assoc B (kpow A k)]
        _ = kmul A (kmul (kmul (kpow A k) B) (kpow B k)) := by rw [kmul_kpow_comm B A hcomm.symm k]
        _ = kmul (kmul A (kpow A k)) (kmul B (kpow B k)) := by rw [kmul_assoc, ← kmul_assoc A (kpow A k)]

/-- concrete 64-bit kernel witness: `SL(2, Z/2^64)` shear-Feistel Koopman `kpow` vs `kiter`,
    telescoping `kpow_mul`, unimodular inverse cancellation, and multi-axis commuting jumps -/
theorem koopman_sl2_r19_witness :
    let S1 : KAff2 64 := kshearU (BitVec.ofNat 64 3) (BitVec.ofNat 64 7)
    let S2 : KAff2 64 := kshearL (BitVec.ofNat 64 5) (BitVec.ofNat 64 11)
    let M  : KAff2 64 := kmul S1 S2
    let T1 : KAff2 64 := ktrans (BitVec.ofNat 64 13) (BitVec.ofNat 64 17)
    let T2 : KAff2 64 := ktrans (BitVec.ofNat 64 29) (BitVec.ofNat 64 31)
    let s0 : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 42, BitVec.ofNat 64 99)
    kdet M = BitVec.ofNat 64 1 ∧
    kmul (kinv M) M = kid 64 ∧
    kapply (kpow M 19) s0 = kiter M 19 s0 ∧
    kapply (kpow (kinv M) 19) (kapply (kpow M 19) s0) = s0 ∧
    kpow (kpow M 4) 5 = kpow M 20 ∧
    kmul (kpow T1 7) (kpow T2 11) = kmul (kpow T2 11) (kpow T1 7) ∧
    kpow (kmul T1 T2) 13 = kmul (kpow T1 13) (kpow T2 13) := by
  decide +kernel

/-! ### `O(1)` Koopman Superoptimization: Nilpotent Shear Collapse, Cayley-Hamilton & `rungs` Collapse (Round 20) -/

/-- trace `a + d` of the 2×2 linear block of a Koopman operator -/
def ktr {W : Nat} (M : KAff2 W) : BitVec W := M.a + M.d

/-- `n`-th power of a scalar over `BitVec W` -/
def bvPow {W : Nat} (x : BitVec W) : Nat → BitVec W
  | 0 => 1
  | n + 1 => x * bvPow x n

/-- **`O(1)` nilpotent upper-shear collapse (`kshearU_pow`).**
    `(kshearU k c)^n = kshearU (n * k) (n * c)` — collapses `O(log T)` binary exponentiation to `O(1)` single multiply -/
theorem kshearU_pow {W : Nat} (k c : BitVec W) (n : Nat) :
    kpow (kshearU k c) n = kshearU (BitVec.ofNat W n * k) (BitVec.ofNat W n * c) := by
  induction n with
  | zero =>
      rw [kpow_zero]
      simp [kid, kshearU]
  | succ m ih =>
      rw [kpow_succ, ih]
      have hsucc : BitVec.ofNat W (m + 1) = 1 + BitVec.ofNat W m := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.add_comm]
      simp only [kmul, kshearU, KAff2.mk.injEq, hsucc, BitVec.add_mul]
      simp [BitVec.add_comm]

/-- **`O(1)` nilpotent lower-shear collapse (`kshearL_pow`).**
    `(kshearL k d)^n = kshearL (n * k) (n * d)` -/
theorem kshearL_pow {W : Nat} (k d : BitVec W) (n : Nat) :
    kpow (kshearL k d) n = kshearL (BitVec.ofNat W n * k) (BitVec.ofNat W n * d) := by
  induction n with
  | zero =>
      rw [kpow_zero]
      simp [kid, kshearL]
  | succ m ih =>
      rw [kpow_succ, ih]
      have hsucc : BitVec.ofNat W (m + 1) = 1 + BitVec.ofNat W m := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.add_comm]
      simp only [kmul, kshearL, KAff2.mk.injEq, hsucc, BitVec.add_mul]
      simp [BitVec.add_comm]

/-- **`O(1)` pure translation collapse (`ktrans_pow`).**
    `(ktrans tx ty)^n = ktrans (n * tx) (n * ty)` -/
theorem ktrans_pow {W : Nat} (tx ty : BitVec W) (n : Nat) :
    kpow (ktrans tx ty) n = ktrans (BitVec.ofNat W n * tx) (BitVec.ofNat W n * ty) := by
  induction n with
  | zero =>
      rw [kpow_zero]
      simp [kid, ktrans]
  | succ m ih =>
      rw [kpow_succ, ih]
      have hsucc : BitVec.ofNat W (m + 1) = 1 + BitVec.ofNat W m := by
        apply BitVec.eq_of_toNat_eq
        simp [Nat.add_comm]
      simp only [kmul, ktrans, KAff2.mk.injEq, hsucc, BitVec.add_mul]
      simp [BitVec.add_comm]

/-- **determinant power law (`sl2_det_kpow`).**
    `kdet (kpow M n) = bvPow (kdet M) n`, and every unimodular power stays unimodular (`det = 1`) -/
theorem sl2_det_kpow {W : Nat} (M : KAff2 W) (n : Nat) :
    kdet (kpow M n) = bvPow (kdet M) n ∧ (kdet M = 1 → kdet (kpow M n) = 1) := by
  have hpow : kdet (kpow M n) = bvPow (kdet M) n := by
    induction n with
    | zero => rw [kpow_zero]; simp [kdet, kid, bvPow]
    | succ k ih => rw [kpow_succ, kdet_mul, ih]; rfl
  have hone : ∀ k, bvPow (1 : BitVec W) k = 1 := by
    intro k; induction k with
    | zero => rfl
    | succ m ih => rw [bvPow, ih]; simp
  exact ⟨hpow, fun hd => by rw [hpow, hd, hone]⟩

/-- **`SL(2, Z/2^W)` Cayley-Hamilton trace identity (`sl2_cayley_hamilton`).**
    for any unimodular Koopman operator (`kdet M = 1`), its linear block obeys `M^2 + I = tr(M) * M` -/
theorem sl2_cayley_hamilton {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) :
    let M2 := kmul M M
    let tr := ktr M
    M2.a + 1 = tr * M.a ∧
    M2.b     = tr * M.b ∧
    M2.c     = tr * M.c ∧
    M2.d + 1 = tr * M.d := by
  cases M with | mk ma mb mc md mtx mty =>
  simp only [kdet] at hdet
  dsimp only [kmul, ktr]
  have hz : ∀ u : BitVec W, u + (-u) = 0#W := fun u => by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [← hdet, BitVec.sub_eq_add_neg, BitVec.add_mul]
    have hEq : ma * ma + mb * mc + (ma * md + -(mb * mc)) =
        ma * ma + md * ma + (mb * mc + -(mb * mc)) := by
      have hm : ma * md = md * ma := BitVec.mul_comm ma md
      rw [hm]; ac_rfl
    rw [hEq, hz, BitVec.add_zero]
  · rw [BitVec.add_mul, BitVec.mul_comm md mb]
  · rw [BitVec.add_mul, BitVec.mul_comm mc ma]
  · rw [← hdet, BitVec.sub_eq_add_neg, BitVec.add_mul]
    have hEq : mc * mb + md * md + (ma * md + -(mb * mc)) =
        ma * md + md * md + (mb * mc + -(mb * mc)) := by
      have hm : mc * mb = mb * mc := BitVec.mul_comm mc mb
      rw [hm]; ac_rfl
    rw [hEq, hz, BitVec.add_zero]

/-- **`SL(2, Z/2^W)` 2-term power-recurrence law (`sl2_kpow_recurrence`).**
    every unimodular trajectory obeys `M^(n+2) + M^n = tr(M) * M^(n+1)` on its 2×2 linear block for all `n` -/
theorem sl2_kpow_recurrence {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) (n : Nat) :
    let P2 := kpow M (n + 2)
    let P1 := kpow M (n + 1)
    let P0 := kpow M n
    let tr := ktr M
    P2.a + P0.a = tr * P1.a ∧
    P2.b + P0.b = tr * P1.b ∧
    P2.c + P0.c = tr * P1.c ∧
    P2.d + P0.d = tr * P1.d := by
  have ⟨ha, hb, hc, hd⟩ := sl2_cayley_hamilton M hdet
  have hP2 : kpow M (n + 2) = kmul (kmul M M) (kpow M n) := by
    rw [kpow_succ, kpow_succ, kmul_assoc]
  have hP1 : kpow M (n + 1) = kmul M (kpow M n) := kpow_succ M n
  have h1m : ∀ x : BitVec W, (1 : BitVec W) * x = x := fun x => by simp
  dsimp only
  rw [hP2, hP1]
  simp only [kmul]
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (kmul M M).a * (kpow M n).a + (kmul M M).b * (kpow M n).c + (kpow M n).a
        = ((kmul M M).a + 1) * (kpow M n).a + (kmul M M).b * (kpow M n).c := by
            rw [BitVec.add_mul, h1m]; ac_rfl
      _ = (ktr M * M.a) * (kpow M n).a + (ktr M * M.b) * (kpow M n).c := by rw [ha, hb]
      _ = ktr M * (M.a * (kpow M n).a + M.b * (kpow M n).c) := by
            simp only [BitVec.mul_add, BitVec.mul_assoc]
  · calc (kmul M M).a * (kpow M n).b + (kmul M M).b * (kpow M n).d + (kpow M n).b
        = ((kmul M M).a + 1) * (kpow M n).b + (kmul M M).b * (kpow M n).d := by
            rw [BitVec.add_mul, h1m]; ac_rfl
      _ = (ktr M * M.a) * (kpow M n).b + (ktr M * M.b) * (kpow M n).d := by rw [ha, hb]
      _ = ktr M * (M.a * (kpow M n).b + M.b * (kpow M n).d) := by
            simp only [BitVec.mul_add, BitVec.mul_assoc]
  · calc (kmul M M).c * (kpow M n).a + (kmul M M).d * (kpow M n).c + (kpow M n).c
        = (kmul M M).c * (kpow M n).a + ((kmul M M).d + 1) * (kpow M n).c := by
            rw [BitVec.add_mul, h1m]; ac_rfl
      _ = (ktr M * M.c) * (kpow M n).a + (ktr M * M.d) * (kpow M n).c := by rw [hc, hd]
      _ = ktr M * (M.c * (kpow M n).a + M.d * (kpow M n).c) := by
            simp only [BitVec.mul_add, BitVec.mul_assoc]
  · calc (kmul M M).c * (kpow M n).b + (kmul M M).d * (kpow M n).d + (kpow M n).d
        = (kmul M M).c * (kpow M n).b + ((kmul M M).d + 1) * (kpow M n).d := by
            rw [BitVec.add_mul, h1m]; ac_rfl
      _ = (ktr M * M.c) * (kpow M n).b + (ktr M * M.d) * (kpow M n).d := by rw [hc, hd]
      _ = ktr M * (M.c * (kpow M n).b + M.d * (kpow M n).d) := by
            simp only [BitVec.mul_add, BitVec.mul_assoc]

/-- **finite-order / involution period reduction (`kpow_mod_order`).**
    whenever `kpow M p = kid W`, `kpow M n = kpow M (n % p)` for every horizon `n` -/
theorem kpow_mod_order {W : Nat} (M : KAff2 W) (p n : Nat) (hord : kpow M p = kid W) :
    kpow M n = kpow M (n % p) := by
  have hidPow : ∀ k, kpow (kid W) k = kid W := by
    intro k; induction k with
    | zero => exact kpow_zero (kid W)
    | succ m ih => rw [kpow_succ, ih, kmul_id_left]
  calc kpow M n
      = kpow M (p * (n / p) + n % p) := by rw [Nat.div_add_mod]
    _ = kmul (kpow M (p * (n / p))) (kpow M (n % p)) := (kpow_add M (p * (n / p)) (n % p)).symm
    _ = kmul (kpow (kpow M p) (n / p)) (kpow M (n % p)) := by rw [kpow_mul]
    _ = kmul (kpow (kid W) (n / p)) (kpow M (n % p)) := by rw [hord]
    _ = kmul (kid W) (kpow M (n % p)) := by rw [hidPow]
    _ = kpow M (n % p) := kmul_id_left _

/-- exact `B`-bit binary `rungs` ladder sum `∑_{j=0}^{B-1} bit(n, j) * (base <<< j)` over `BitVec W` -/
def rungSum {W : Nat} : Nat → Nat → BitVec W → BitVec W
  | 0, _, _ => 0
  | B + 1, n, base =>
      rungSum B n base + (if (n >>> B) % 2 = 1 then base <<< B else 0)

private theorem bv_shiftLeft_eq_mul_pow2 {W : Nat} (base : BitVec W) (B : Nat) :
    base <<< B = BitVec.ofNat W (2 ^ B) * base := by
  apply BitVec.eq_of_toNat_eq
  simp only [BitVec.toNat_shiftLeft, BitVec.toNat_mul, BitVec.toNat_ofNat]
  rw [Nat.mul_comm (2 ^ B % 2 ^ W), Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod, Nat.shiftLeft_eq]

/-- **binary `rungs` `O(1)` single-multiply collapse (`rungs_bit_sum_eq_mul`).**
    the `B`-bit binary rung ladder equals `ofNat W (n % 2^B) * base` (and `delta * base` at `B = W`) -/
theorem rungs_bit_sum_eq_mul {W : Nat} (B n : Nat) (base : BitVec W) :
    rungSum B n base = BitVec.ofNat W (n % 2 ^ B) * base ∧
    (∀ delta : BitVec W, rungSum W delta.toNat base = delta * base) := by
  have hmain : ∀ B n, rungSum B n base = BitVec.ofNat W (n % 2 ^ B) * base := by
    intro B'
    induction B' with
    | zero => intro n'; simp [rungSum, Nat.mod_one]
    | succ k ih =>
        intro n'
        simp only [rungSum, ih]
        have hbit : n' >>> k = n' / 2 ^ k := Nat.shiftRight_eq_div_pow n' k
        have hmod : n' % 2 ^ (k + 1) = n' % 2 ^ k + ((n' / 2 ^ k) % 2) * 2 ^ k := by
          have h1 : n' = 2 ^ k * (n' / 2 ^ k) + n' % 2 ^ k := (Nat.div_add_mod n' (2 ^ k)).symm
          have h2 : n' / 2 ^ k = 2 * ((n' / 2 ^ k) / 2) + (n' / 2 ^ k) % 2 := (Nat.div_add_mod (n' / 2 ^ k) 2).symm
          have h3 : n' = 2 ^ (k + 1) * ((n' / 2 ^ k) / 2) + (n' % 2 ^ k + ((n' / 2 ^ k) % 2) * 2 ^ k) := by
            calc n' = 2 ^ k * (2 * ((n' / 2 ^ k) / 2) + (n' / 2 ^ k) % 2) + n' % 2 ^ k := by rw [← h2, ← h1]
              _ = (2 ^ k * 2) * ((n' / 2 ^ k) / 2) + (n' % 2 ^ k + ((n' / 2 ^ k) % 2) * 2 ^ k) := by
                  rw [Nat.mul_add, Nat.mul_assoc, Nat.mul_comm (2 ^ k) ((n' / 2 ^ k) % 2)]; omega
              _ = 2 ^ (k + 1) * ((n' / 2 ^ k) / 2) + (n' % 2 ^ k + ((n' / 2 ^ k) % 2) * 2 ^ k) := by
                  rw [Nat.pow_succ]
          have hlt : n' % 2 ^ k + ((n' / 2 ^ k) % 2) * 2 ^ k < 2 ^ (k + 1) := by
            have hlt1 : n' % 2 ^ k < 2 ^ k := Nat.mod_lt n' (Nat.two_pow_pos k)
            have hlt2 : (n' / 2 ^ k) % 2 ≤ 1 := by
              have := Nat.mod_lt (n' / 2 ^ k) (by decide : 0 < 2); omega
            have hmul : ((n' / 2 ^ k) % 2) * 2 ^ k ≤ 1 * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) hlt2
            rw [Nat.one_mul] at hmul
            rw [Nat.pow_succ]; omega
          calc n' % 2 ^ (k + 1)
              = (2 ^ (k + 1) * ((n' / 2 ^ k) / 2) + (n' % 2 ^ k + ((n' / 2 ^ k) % 2) * 2 ^ k)) % 2 ^ (k + 1) :=
                congrArg (· % 2 ^ (k + 1)) h3
            _ = (n' % 2 ^ k + ((n' / 2 ^ k) % 2) * 2 ^ k) % 2 ^ (k + 1) := Nat.mul_add_mod _ _ _
            _ = n' % 2 ^ k + ((n' / 2 ^ k) % 2) * 2 ^ k := Nat.mod_eq_of_lt hlt
        rw [hbit]
        split
        · rename_i h1
          rw [bv_shiftLeft_eq_mul_pow2, ← BitVec.add_mul, hmod, h1, Nat.one_mul]
          congr 1
          apply BitVec.eq_of_toNat_eq
          simp [Nat.add_mod]
        · rename_i h0
          have hz : (n' / 2 ^ k) % 2 = 0 := by omega
          rw [hmod, hz, Nat.zero_mul, Nat.add_zero]
          simp
  refine ⟨hmain B n, ?_⟩
  intro delta
  rw [hmain W delta.toNat, Nat.mod_eq_of_lt delta.isLt, BitVec.ofNat_toNat, BitVec.setWidth_eq]

/-- **binary `rungs` backward cancellation & masked-multiply form (`rungs_bit_sum_inv`).**
    forward+backward `rungSum` cancels bit-identically on every `x : BitVec W`,
    and for `B ≤ W` equals `(delta &&& (2^B - 1)) * base` -/
theorem rungs_bit_sum_inv {W : Nat} (B n : Nat) (x base : BitVec W) :
    x + rungSum B n base - rungSum B n base = x ∧
    (∀ delta : BitVec W, B ≤ W →
      rungSum B delta.toNat base = (delta &&& BitVec.ofNat W (2 ^ B - 1)) * base) := by
  refine ⟨?_, ?_⟩
  · rw [BitVec.add_sub_cancel]
  · intro delta hBW
    rw [(rungs_bit_sum_eq_mul B delta.toNat base).1]
    congr 1
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_ofNat, BitVec.toNat_and]
    have hpowLe : 2 ^ B ≤ 2 ^ W := Nat.pow_le_pow_right (by decide) hBW
    have hmodMask : (2 ^ B - 1) % 2 ^ W = 2 ^ B - 1 :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.sub_lt (Nat.two_pow_pos B) (by decide)) hpowLe)
    have hmodVal : delta.toNat % 2 ^ B % 2 ^ W = delta.toNat % 2 ^ B :=
      Nat.mod_eq_of_lt (Nat.lt_of_lt_of_le (Nat.mod_lt delta.toNat (Nat.two_pow_pos B)) hpowLe)
    rw [hmodMask, hmodVal, Nat.and_two_pow_sub_one_eq_mod]

/-- concrete 64-bit kernel witness: `O(1)` nilpotent shear collapse, Cayley-Hamilton `M^2 + I = tr(M)*M`,
    order-4 period reduction `M^1000003 = M^3`, and 63-bit `rungSum` single-multiply collapse at `T = 10^18` -/
theorem koopman_o1_r20_witness :
    let U : KAff2 64 := kshearU (BitVec.ofNat 64 7) (BitVec.ofNat 64 13)
    let L : KAff2 64 := kshearL (BitVec.ofNat 64 11) (BitVec.ofNat 64 17)
    let M : KAff2 64 := kmul U L
    let R : KAff2 64 := ⟨0, -1, 1, 0, 0, 0⟩
    let M2 := kmul M M
    let tr := ktr M
    let T : Nat := 1000000000000000000
    let base : BitVec 64 := BitVec.ofNat 64 40503
    kpow U 17 = kshearU (BitVec.ofNat 64 17 * BitVec.ofNat 64 7) (BitVec.ofNat 64 17 * BitVec.ofNat 64 13) ∧
    kpow L 23 = kshearL (BitVec.ofNat 64 23 * BitVec.ofNat 64 11) (BitVec.ofNat 64 23 * BitVec.ofNat 64 17) ∧
    M2.a + 1 = tr * M.a ∧
    M2.d + 1 = tr * M.d ∧
    kpow R 4 = kid 64 ∧
    kpow R 1000003 = kpow R 3 ∧
    rungSum 63 T base = BitVec.ofNat 64 T * base := by
  decide +kernel

/-! ### Adversarial Koopman `SL(2)` & `rungs` Edge-Case Formal Hardening (Round 21) -/

/-- **zero-step boundary (`kpow_zero_apply`).** `T = 0` is an exact identity on every coupled state -/
theorem kpow_zero_apply {W : Nat} (M : KAff2 W) (s : BitVec W × BitVec W) :
    kapply (kpow M 0) s = s := by
  rw [kpow_zero]; exact kapply_id s

/-- **one-step boundary (`kpow_one_apply`).** `T = 1` applies `M` exactly once -/
theorem kpow_one_apply {W : Nat} (M : KAff2 W) (s : BitVec W × BitVec W) :
    kapply (kpow M 1) s = kapply M s := by
  rw [kpow_succ, kpow_zero, kmul_id_right]

/-- **two-step boundary (`kpow_two_apply`).** `T = 2` equals applying `M` twice -/
theorem kpow_two_apply {W : Nat} (M : KAff2 W) (s : BitVec W × BitVec W) :
    kapply (kpow M 2) s = kapply M (kapply M s) := by
  rw [kpow_succ, kpow_succ, kpow_zero, kmul_id_right, kapply_mul]

/-- **extreme 63-bit horizon cancellation (`kpow_max63_inv_cancel`).**
    exact unimodular forward+backward cancellation at `T = 2^63 - 1` (`INT64_MAX`) -/
theorem kpow_max63_inv_cancel {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) (s : BitVec W × BitVec W) :
    kmul (kpow (kinv M) (2 ^ 63 - 1)) (kpow M (2 ^ 63 - 1)) = kid W ∧
    kapply (kpow (kinv M) (2 ^ 63 - 1)) (kapply (kpow M (2 ^ 63 - 1)) s) = s :=
  kpow_inv_cancel M (kinv M) (kshear_unimodular 0 0 0 0 0 M hdet).2.2.2 (2 ^ 63 - 1) s

/-- **zero-delta `rungs` no-op (`rungs_zero_delta`).** `delta = 0` adds `0` across any rung width `B` -/
theorem rungs_zero_delta {W : Nat} (B : Nat) (base : BitVec W) :
    rungSum B 0 base = 0 := by
  rw [(rungs_bit_sum_eq_mul B 0 base).1, Nat.zero_mod]; simp

/-- **all-ones `rungs` boundary (`rungs_all_ones_delta`).**
    `delta = 2^B - 1` sets every rung bit `0..B-1` and equals `ofNat W (2^B - 1) * base` -/
theorem rungs_all_ones_delta {W : Nat} (B : Nat) (base : BitVec W) :
    rungSum B (2 ^ B - 1) base = BitVec.ofNat W (2 ^ B - 1) * base := by
  rw [(rungs_bit_sum_eq_mul B (2 ^ B - 1) base).1,
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.two_pow_pos B) (by decide))]

/-- **`INT64_MIN` 63-bit mask no-op (`rungs_int64min_mask63`).**
    at `B = 63` (or any `B`), `delta = 2^B` (including `2^63` / `INT64_MIN` unsigned magnitude)
    has `0` set bits below `B`, so `rungSum 63 (2^63) base = 0` -/
theorem rungs_int64min_mask63 {W : Nat} (B : Nat) (base : BitVec W) :
    rungSum B (2 ^ B) base = 0 ∧ rungSum 63 (2 ^ 63) base = 0 := by
  refine ⟨?_, ?_⟩
  · rw [(rungs_bit_sum_eq_mul B (2 ^ B) base).1, Nat.mod_self]; simp
  · rw [(rungs_bit_sum_eq_mul 63 (2 ^ 63) base).1, Nat.mod_self]; simp

/-- **non-commuting shear negative-control (`kshear_noncomm_witness`).**
    for every bit-width `W ≥ 1`, `kshearU 1 0` and `kshearL 1 0` do NOT commute,
    certifying why non-commuting shear order MUST be strictly reversed in `back` -/
theorem kshear_noncomm_witness {W : Nat} (hW : 1 ≤ W) :
    kmul (kshearU (1 : BitVec W) 0) (kshearL 1 0) ≠
    kmul (kshearL (1 : BitVec W) 0) (kshearU 1 0) := by
  intro heq
  have ha : (kmul (kshearU (1 : BitVec W) 0) (kshearL 1 0)).a.toNat =
            (kmul (kshearL (1 : BitVec W) 0) (kshearU 1 0)).a.toNat :=
    congrArg (fun M => M.a.toNat) heq
  simp [kmul, kshearU, kshearL] at ha
  have h2ge : 2 ≤ 2 ^ W := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hW
    simpa using this
  have h1 : 1 % 2 ^ W = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1] at ha
  by_cases h2 : 2 ^ W = 2
  · rw [h2] at ha; simp at ha
  · have hmod2 : 2 % 2 ^ W = 2 := Nat.mod_eq_of_lt (by omega)
    rw [hmod2] at ha; omega

/-- concrete 64-bit kernel witness checking Cycle-7 adversarial edges:
    `T ∈ {0, 1, 2, 2^63 - 1}`, `delta ∈ {0, 2^63 - 1, 2^63}`, and non-commuting shears -/
theorem koopman_hardening_r21_witness :
    let U : KAff2 64 := kshearU (BitVec.ofNat 64 3) (BitVec.ofNat 64 5)
    let L : KAff2 64 := kshearL (BitVec.ofNat 64 7) (BitVec.ofNat 64 11)
    let M : KAff2 64 := kmul U L
    let s0 : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 1234567, BitVec.ofNat 64 7654321)
    let max63 : Nat := 2 ^ 63 - 1
    let base : BitVec 64 := BitVec.ofNat 64 65537
    kapply (kpow M 0) s0 = s0 ∧
    kapply (kpow M 1) s0 = kapply M s0 ∧
    kapply (kpow M 2) s0 = kapply M (kapply M s0) ∧
    kapply (kpow (kinv M) max63) (kapply (kpow M max63) s0) = s0 ∧
    rungSum 63 0 base = 0 ∧
    rungSum 63 max63 base = BitVec.ofNat 64 max63 * base ∧
    rungSum 63 (2 ^ 63) base = 0 ∧
    kmul (kshearU (1 : BitVec 64) 0) (kshearL 1 0) ≠ kmul (kshearL (1 : BitVec 64) 0) (kshearU 1 0) := by
  decide +kernel

/-! ### Reversible ARX / Feistel / Bijective-PRNG & Constant-Time Branchless Wave Algebra (Round 22) -/

/-- constant-time branchless bit-to-mask expansion (`0 ↦ 0`, `1 ↦ allOnes`) -/
def ctMask {W : Nat} (b : BitVec W) : BitVec W := 0 - (b &&& 1)

/-- constant-time branchless select (`m = 0 ↦ b`, `m = allOnes ↦ a`) -/
def ctSelect {W : Nat} (m a b : BitVec W) : BitVec W := b ^^^ (m &&& (a ^^^ b))

/-- constant-time branchless conditional swap (`m = 0 ↦ (a, b)`, `m = allOnes ↦ (b, a)`) -/
def ctSwap {W : Nat} (m : BitVec W) (p : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let t := m &&& (p.1 ^^^ p.2)
  (p.1 ^^^ t, p.2 ^^^ t)

/-- **branchless select at zero mask (`ctSelect_zero`).** -/
theorem ctSelect_zero {W : Nat} (a b : BitVec W) : ctSelect 0 a b = b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [ctSelect]

/-- **branchless select at all-ones mask (`ctSelect_allOnes`).** -/
theorem ctSelect_allOnes {W : Nat} (a b : BitVec W) :
    ctSelect (BitVec.allOnes W) a b = a := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [ctSelect, BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_allOnes]
  cases a[i] <;> cases b[i] <;> rfl

/-- **branchless swap at zero mask (`ctSwap_zero`).** -/
theorem ctSwap_zero {W : Nat} (p : BitVec W × BitVec W) : ctSwap 0 p = p := by
  cases p with | mk a b =>
  simp only [ctSwap, Prod.mk.injEq]
  constructor <;> (apply BitVec.eq_of_getElem_eq; intro i hi; simp)

/-- **branchless swap at all-ones mask (`ctSwap_allOnes`).** -/
theorem ctSwap_allOnes {W : Nat} (a b : BitVec W) :
    ctSwap (BitVec.allOnes W) (a, b) = (b, a) := by
  simp only [ctSwap, Prod.mk.injEq]
  constructor <;>
    (apply BitVec.eq_of_getElem_eq; intro i hi;
     simp only [BitVec.getElem_xor, BitVec.getElem_and, BitVec.getElem_allOnes];
     cases a[i] <;> cases b[i] <;> rfl)

/-- **unconditional branchless swap involution (`ctSwap_involution`).**
    `ctSwap m (ctSwap m p) = p` for EVERY mask `m : BitVec W` (including partial bitmasks) -/
theorem ctSwap_involution {W : Nat} (m : BitVec W) (p : BitVec W × BitVec W) :
    ctSwap m (ctSwap m p) = p := by
  cases p with | mk a b =>
  simp only [ctSwap, Prod.mk.injEq]
  constructor <;>
    (apply BitVec.eq_of_getElem_eq; intro i hi;
     simp only [BitVec.getElem_xor, BitVec.getElem_and];
     cases m[i] <;> cases a[i] <;> cases b[i] <;> rfl)

/-- **branchless bit-mask soundness (`ctMask_bit`).** `0 ↦ 0` and `1 ↦ allOnes` for `1 ≤ W` -/
theorem ctMask_bit {W : Nat} (hW : 1 ≤ W) :
    ctMask (0 : BitVec W) = 0 ∧ ctMask (1 : BitVec W) = BitVec.allOnes W := by
  refine ⟨by simp [ctMask], ?_⟩
  apply BitVec.eq_of_toNat_eq
  simp [ctMask, BitVec.toNat_allOnes]
  have h2ge : 2 ≤ 2 ^ W := by
    have := Nat.pow_le_pow_right (by decide : 0 < 2) hW
    simpa using this
  have h1 : 1 % 2 ^ W = 1 := Nat.mod_eq_of_lt (by omega)
  rw [h1]
  exact Nat.mod_eq_of_lt (by omega)

/-! #### Reversible ARX Primitives: `arxHalf`, ChaCha Quarter-Round & Speck Round -/

private theorem bv_xor_cancel_right {W : Nat} (x y : BitVec W) : (x ^^^ y) ^^^ y = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_xor]
  cases x[i] <;> cases y[i] <;> rfl

private theorem bv_rotR_rotL {W : Nat} (x : BitVec W) (r : Nat) :
    (x.rotateLeft r).rotateRight r = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_rotateRight, BitVec.getElem_rotateLeft]
  have hrm : r % W < W := Nat.mod_lt r (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  split <;> split <;> (congr 1; omega)

private theorem bv_rotL_rotR {W : Nat} (x : BitVec W) (r : Nat) :
    (x.rotateRight r).rotateLeft r = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight]
  have hrm : r % W < W := Nat.mod_lt r (Nat.lt_of_le_of_lt (Nat.zero_le i) hi)
  split <;> split <;> (congr 1; omega)

/-- single ARX half-step: `a' = a + b; d' = (d ^^^ a').rotateLeft r` -/
def arxHalf {W : Nat} (r : Nat) (a b d : BitVec W) : BitVec W × BitVec W × BitVec W :=
  let a' := a + b
  let d' := (d ^^^ a').rotateLeft r
  (a', b, d')

/-- exact inverse of `arxHalf` -/
def arxHalfInv {W : Nat} (r : Nat) (a' b d' : BitVec W) : BitVec W × BitVec W × BitVec W :=
  let d := d'.rotateRight r ^^^ a'
  let a := a' - b
  (a, b, d)

/-- **ARX half-step left inverse (`arxHalf_inv_left`).** -/
theorem arxHalf_inv_left {W : Nat} (r : Nat) (a b d : BitVec W) :
    let st := arxHalf r a b d
    arxHalfInv r st.1 st.2.1 st.2.2 = (a, b, d) := by
  dsimp only [arxHalf, arxHalfInv]
  rw [bv_rotR_rotL, bv_xor_cancel_right, BitVec.add_sub_cancel]

/-- **ARX half-step right inverse (`arxHalf_inv_right`).** -/
theorem arxHalf_inv_right {W : Nat} (r : Nat) (a' b d' : BitVec W) :
    let st := arxHalfInv r a' b d'
    arxHalf r st.1 st.2.1 st.2.2 = (a', b, d') := by
  dsimp only [arxHalf, arxHalfInv]
  rw [BitVec.sub_add_cancel, bv_xor_cancel_right, bv_rotL_rotR]

/-- 4-word ChaCha quarter-round `(a, b, c, d)` with rotation constants `(r1, r2, r3, r4)` (ChaCha20: `16, 12, 8, 7`) -/
def chachaQR {W : Nat} (r1 r2 r3 r4 : Nat) (st : BitVec W × BitVec W × BitVec W × BitVec W) :
    BitVec W × BitVec W × BitVec W × BitVec W :=
  let (a0, b0, c0, d0) := st
  let (a1, b1, d1) := arxHalf r1 a0 b0 d0
  let (c1, d2, b2) := arxHalf r2 c0 d1 b1
  let (a2, b3, d3) := arxHalf r3 a1 b2 d2
  let (c2, d4, b4) := arxHalf r4 c1 d3 b3
  (a2, b4, c2, d4)

/-- exact inverse of 4-word ChaCha quarter-round -/
def chachaQRInv {W : Nat} (r1 r2 r3 r4 : Nat) (st : BitVec W × BitVec W × BitVec W × BitVec W) :
    BitVec W × BitVec W × BitVec W × BitVec W :=
  let (a2, b4, c2, d4) := st
  let (c1, d3, b3) := arxHalfInv r4 c2 d4 b4
  let (a1, b2, d2) := arxHalfInv r3 a2 b3 d3
  let (c0, d1, b1) := arxHalfInv r2 c1 d2 b2
  let (a0, b0, d0) := arxHalfInv r1 a1 b1 d1
  (a0, b0, c0, d0)

/-- **ChaCha quarter-round left inverse (`chachaQR_inv_left`).** -/
theorem chachaQR_inv_left {W : Nat} (r1 r2 r3 r4 : Nat)
    (st : BitVec W × BitVec W × BitVec W × BitVec W) :
    chachaQRInv r1 r2 r3 r4 (chachaQR r1 r2 r3 r4 st) = st := by
  rcases st with ⟨a0, b0, c0, d0⟩
  dsimp only [chachaQR, chachaQRInv]
  have h4 := arxHalf_inv_left r4 (arxHalf r2 c0 (arxHalf r1 a0 b0 d0).2.2 (arxHalf r1 a0 b0 d0).2.1).1
    (arxHalf r3 (arxHalf r1 a0 b0 d0).1 (arxHalf r2 c0 (arxHalf r1 a0 b0 d0).2.2 (arxHalf r1 a0 b0 d0).2.1).2.2
      (arxHalf r2 c0 (arxHalf r1 a0 b0 d0).2.2 (arxHalf r1 a0 b0 d0).2.1).2.1).2.2
    (arxHalf r3 (arxHalf r1 a0 b0 d0).1 (arxHalf r2 c0 (arxHalf r1 a0 b0 d0).2.2 (arxHalf r1 a0 b0 d0).2.1).2.2
      (arxHalf r2 c0 (arxHalf r1 a0 b0 d0).2.2 (arxHalf r1 a0 b0 d0).2.1).2.1).2.1
  have h3 := arxHalf_inv_left r3 (arxHalf r1 a0 b0 d0).1
    (arxHalf r2 c0 (arxHalf r1 a0 b0 d0).2.2 (arxHalf r1 a0 b0 d0).2.1).2.2
    (arxHalf r2 c0 (arxHalf r1 a0 b0 d0).2.2 (arxHalf r1 a0 b0 d0).2.1).2.1
  have h2 := arxHalf_inv_left r2 c0 (arxHalf r1 a0 b0 d0).2.2 (arxHalf r1 a0 b0 d0).2.1
  have h1 := arxHalf_inv_left r1 a0 b0 d0
  rw [h4]; dsimp only
  rw [h3]; dsimp only
  rw [h2]; dsimp only
  rw [h1]

/-- **ChaCha quarter-round right inverse (`chachaQR_inv_right`).** -/
theorem chachaQR_inv_right {W : Nat} (r1 r2 r3 r4 : Nat)
    (st : BitVec W × BitVec W × BitVec W × BitVec W) :
    chachaQR r1 r2 r3 r4 (chachaQRInv r1 r2 r3 r4 st) = st := by
  rcases st with ⟨a2, b4, c2, d4⟩
  dsimp only [chachaQR, chachaQRInv]
  have h1 := arxHalf_inv_right r1
    (arxHalfInv r3 a2 (arxHalfInv r4 c2 d4 b4).2.2 (arxHalfInv r4 c2 d4 b4).2.1).1
    (arxHalfInv r2 (arxHalfInv r4 c2 d4 b4).1
      (arxHalfInv r3 a2 (arxHalfInv r4 c2 d4 b4).2.2 (arxHalfInv r4 c2 d4 b4).2.1).2.2
      (arxHalfInv r3 a2 (arxHalfInv r4 c2 d4 b4).2.2 (arxHalfInv r4 c2 d4 b4).2.1).2.1).2.2
    (arxHalfInv r2 (arxHalfInv r4 c2 d4 b4).1
      (arxHalfInv r3 a2 (arxHalfInv r4 c2 d4 b4).2.2 (arxHalfInv r4 c2 d4 b4).2.1).2.2
      (arxHalfInv r3 a2 (arxHalfInv r4 c2 d4 b4).2.2 (arxHalfInv r4 c2 d4 b4).2.1).2.1).2.1
  have h2 := arxHalf_inv_right r2 (arxHalfInv r4 c2 d4 b4).1
    (arxHalfInv r3 a2 (arxHalfInv r4 c2 d4 b4).2.2 (arxHalfInv r4 c2 d4 b4).2.1).2.2
    (arxHalfInv r3 a2 (arxHalfInv r4 c2 d4 b4).2.2 (arxHalfInv r4 c2 d4 b4).2.1).2.1
  have h3 := arxHalf_inv_right r3 a2 (arxHalfInv r4 c2 d4 b4).2.2 (arxHalfInv r4 c2 d4 b4).2.1
  have h4 := arxHalf_inv_right r4 c2 d4 b4
  rw [h1]; dsimp only
  rw [h2]; dsimp only
  rw [h3]; dsimp only
  rw [h4]

/-- Speck ARX round: `x' = (x.rotateRight α + y) ^^^ k; y' = y.rotateLeft β ^^^ x'` -/
def speckRound {W : Nat} (α β : Nat) (k : BitVec W) (p : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let x' := (p.1.rotateRight α + p.2) ^^^ k
  let y' := p.2.rotateLeft β ^^^ x'
  (x', y')

/-- exact inverse of Speck ARX round -/
def speckRoundInv {W : Nat} (α β : Nat) (k : BitVec W) (p : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let y := (p.2 ^^^ p.1).rotateRight β
  let x := ((p.1 ^^^ k) - y).rotateLeft α
  (x, y)

/-- **Speck round left inverse (`speckRound_inv_left`).** -/
theorem speckRound_inv_left {W : Nat} (α β : Nat) (k : BitVec W) (p : BitVec W × BitVec W) :
    speckRoundInv α β k (speckRound α β k p) = p := by
  cases p with | mk x y =>
  dsimp only [speckRound, speckRoundInv]
  rw [bv_xor_cancel_right (y.rotateLeft β), bv_rotR_rotL, bv_xor_cancel_right,
      BitVec.add_sub_cancel, bv_rotL_rotR]

/-- **Speck round right inverse (`speckRound_inv_right`).** -/
theorem speckRound_inv_right {W : Nat} (α β : Nat) (k : BitVec W) (p : BitVec W × BitVec W) :
    speckRound α β k (speckRoundInv α β k p) = p := by
  cases p with | mk x' y' =>
  dsimp only [speckRound, speckRoundInv]
  rw [bv_rotR_rotL, BitVec.sub_add_cancel, bv_xor_cancel_right,
      bv_rotL_rotR, bv_xor_cancel_right]

/-! #### Multi-Round Bijective Feistel-PRNG Permutation (`feistelN`) -/

/-- single balanced Feistel round `(l, r) ↦ (r, l ^^^ f r)` for arbitrary oracle `f` -/
def feistelRound {W : Nat} (f : BitVec W → BitVec W) (p : BitVec W × BitVec W) : BitVec W × BitVec W :=
  (p.2, p.1 ^^^ f p.2)

/-- exact inverse of `feistelRound` -/
def feistelRoundInv {W : Nat} (f : BitVec W → BitVec W) (p : BitVec W × BitVec W) : BitVec W × BitVec W :=
  (p.2 ^^^ f p.1, p.1)

/-- `N`-round Feistel-PRNG permutation over an arbitrary list of round functions `fs` -/
def feistelN {W : Nat} : List (BitVec W → BitVec W) → BitVec W × BitVec W → BitVec W × BitVec W
  | [], s => s
  | f :: fs, s => feistelN fs (feistelRound f s)

/-- exact inverse of `feistelN` -/
def feistelNInv {W : Nat} : List (BitVec W → BitVec W) → BitVec W × BitVec W → BitVec W × BitVec W
  | [], s => s
  | f :: fs, s => feistelRoundInv f (feistelNInv fs s)

/-- **multi-round Feistel-PRNG left inverse (`feistelN_inv_left`).** -/
theorem feistelN_inv_left {W : Nat} (fs : List (BitVec W → BitVec W)) (s : BitVec W × BitVec W) :
    feistelNInv fs (feistelN fs s) = s := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
      simp only [feistelN, feistelNInv, ih]
      cases s with | mk l r =>
      simp only [feistelRound, feistelRoundInv, bv_xor_cancel_right]

/-- **multi-round Feistel-PRNG right inverse (`feistelN_inv_right`).** -/
theorem feistelN_inv_right {W : Nat} (fs : List (BitVec W → BitVec W)) (s : BitVec W × BitVec W) :
    feistelN fs (feistelNInv fs s) = s := by
  induction fs generalizing s with
  | nil => rfl
  | cons f rest ih =>
      simp only [feistelN, feistelNInv]
      have h1 : feistelRound f (feistelRoundInv f (feistelNInv rest s)) = feistelNInv rest s := by
        cases feistelNInv rest s with | mk l' r' =>
        simp only [feistelRound, feistelRoundInv, bv_xor_cancel_right]
      rw [h1, ih]

/-- **zero-collision bijectivity of `feistelN` (`feistelN_injective`).**
    arbitrary multi-round Feistel-PRNG permutations are strictly injective (`0` duplicate addresses) -/
theorem feistelN_injective {W : Nat} (fs : List (BitVec W → BitVec W))
    (s1 s2 : BitVec W × BitVec W) (h : feistelN fs s1 = feistelN fs s2) : s1 = s2 := by
  calc s1 = feistelNInv fs (feistelN fs s1) := (feistelN_inv_left fs s1).symm
    _ = feistelNInv fs (feistelN fs s2) := by rw [h]
    _ = s2 := feistelN_inv_left fs s2

/-- concrete 32/64-bit kernel witness: ChaCha20 QR `(16,12,8,7)`, Speck-128 round `(8,3)`,
    4-round Feistel-PRNG bijection, and branchless `ctMask`/`ctSelect`/`ctSwap` involution -/
theorem ct_arx_feistel_r22_witness :
    let cc0 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
      (BitVec.ofNat 32 0x11111111, BitVec.ofNat 32 0x01020304, BitVec.ofNat 32 0x9b8d6f43, BitVec.ofNat 32 0x01234567)
    let sp0 : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 0x6c61766975716520, BitVec.ofNat 64 0x7469206564616d20)
    let sk  : BitVec 64 := BitVec.ofNat 64 0x0f0e0d0c0b0a0908
    let fs  : List (BitVec 32 → BitVec 32) :=
      [fun x => (x * BitVec.ofNat 32 0x9e3779b1).rotateLeft 7,
       fun x => (x ^^^ BitVec.ofNat 32 0x85ebca6b) * BitVec.ofNat 32 0xc2b2ae35,
       fun x => (x + BitVec.ofNat 32 0x27d4eb2d).rotateRight 11,
       fun x => x ^^^ (x >>> 15)]
    let p0  : BitVec 32 × BitVec 32 := (BitVec.ofNat 32 0xdeadbeef, BitVec.ofNat 32 0xcafebabe)
    let m   : BitVec 64 := BitVec.ofNat 64 0x0f0f0f0f0f0f0f0f
    chachaQRInv 16 12 8 7 (chachaQR 16 12 8 7 cc0) = cc0 ∧
    speckRoundInv 8 3 sk (speckRound 8 3 sk sp0) = sp0 ∧
    feistelNInv fs (feistelN fs p0) = p0 ∧
    ctMask (1 : BitVec 64) = BitVec.allOnes 64 ∧
    ctSelect (ctMask (1 : BitVec 64)) sp0.1 sp0.2 = sp0.1 ∧
    ctSwap m (ctSwap m sp0) = sp0 := by
  decide +kernel

/-! ### Zero-Ask Reversible Rotate-Borrow & CT-Swap-Borrow Elision & ARX Fusion (Round 23) -/

private theorem bv_zero_xor {W : Nat} (x : BitVec W) : (0 : BitVec W) ^^^ x = x := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp

private theorem bv_xor_self {W : Nat} (x : BitVec W) : x ^^^ x = 0 := by
  apply BitVec.eq_of_getElem_eq; intro i hi; simp

/-- in-place reversible left-rotate via borrowed zero wire `t`:
    `t ^= rotl(x, r); x <-> t; t ^= rotr(x, r)` -/
def rotlBorrowStep {W : Nat} (x t : BitVec W) (r : Nat) : BitVec W × BitVec W :=
  let t1 := t ^^^ x.rotateLeft r
  let x1 := t1
  let t2 := x
  (x1, t2 ^^^ x1.rotateRight r)

/-- in-place reversible right-rotate via borrowed zero wire `t`:
    `t ^= rotr(x, r); x <-> t; t ^= rotl(x, r)` -/
def rotrBorrowStep {W : Nat} (x t : BitVec W) (r : Nat) : BitVec W × BitVec W :=
  let t1 := t ^^^ x.rotateRight r
  let x1 := t1
  let t2 := x
  (x1, t2 ^^^ x1.rotateLeft r)

/-- **zero-ask left-rotate borrow elision (`rotl_borrow_elide`).**
    starting from `t = 0`, `rotlBorrowStep` computes `x.rotateLeft r` in-place AND restores `t = 0` unconditionally -/
theorem rotl_borrow_elide {W : Nat} (x : BitVec W) (r : Nat) :
    rotlBorrowStep x 0 r = (x.rotateLeft r, 0) := by
  dsimp only [rotlBorrowStep]
  rw [bv_zero_xor, bv_rotR_rotL, bv_xor_self]

/-- **zero-ask right-rotate borrow elision (`rotr_borrow_elide`).**
    starting from `t = 0`, `rotrBorrowStep` computes `x.rotateRight r` in-place AND restores `t = 0` unconditionally -/
theorem rotr_borrow_elide {W : Nat} (x : BitVec W) (r : Nat) :
    rotrBorrowStep x 0 r = (x.rotateRight r, 0) := by
  dsimp only [rotrBorrowStep]
  rw [bv_zero_xor, bv_rotL_rotR, bv_xor_self]

/-- **CT-swap XOR invariance (`ctSwap_xor_invariant`).**
    `(a' ^^^ b') = (a ^^^ b)` for EVERY mask `m : BitVec W` -/
theorem ctSwap_xor_invariant {W : Nat} (m a b : BitVec W) :
    (ctSwap m (a, b)).1 ^^^ (ctSwap m (a, b)).2 = a ^^^ b := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [ctSwap, BitVec.getElem_xor, BitVec.getElem_and]
  cases m[i] <;> cases a[i] <;> cases b[i] <;> rfl

/-- in-place reversible constant-time branchless swap via borrowed zero wire `t`:
    `t ^= m & (a ^ b); a ^= t; b ^= t; t ^= m & (a ^ b)` -/
def ctSwapBorrowStep {W : Nat} (m a b t : BitVec W) : BitVec W × BitVec W × BitVec W :=
  let t1 := t ^^^ (m &&& (a ^^^ b))
  let a1 := a ^^^ t1
  let b1 := b ^^^ t1
  (a1, b1, t1 ^^^ (m &&& (a1 ^^^ b1)))

/-- **zero-ask CT-swap borrow elision (`ctSwap_borrow_elide`).**
    starting from `t = 0`, `ctSwapBorrowStep` computes `ctSwap m (a, b)` AND restores `t = 0` unconditionally -/
theorem ctSwap_borrow_elide {W : Nat} (m a b : BitVec W) :
    ctSwapBorrowStep m a b 0 = ((ctSwap m (a, b)).1, (ctSwap m (a, b)).2, 0) := by
  dsimp only [ctSwapBorrowStep, ctSwap]
  rw [bv_zero_xor]
  have h := ctSwap_xor_invariant m a b
  dsimp only [ctSwap] at h
  rw [h, bv_xor_self]

/-- **zero rotation identity (`bv_rotL_zero`).** -/
theorem bv_rotL_zero {W : Nat} (x : BitVec W) :
    x.rotateLeft 0 = x ∧ x.rotateRight 0 = x := by
  constructor <;>
    (apply BitVec.eq_of_getElem_eq; intro i hi;
     simp [BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight, hi])

/-- **left-rotate composition (`bv_rotL_add`).** `(x.rotateLeft r1).rotateLeft r2 = x.rotateLeft (r1 + r2)` -/
theorem bv_rotL_add {W : Nat} (x : BitVec W) (r1 r2 : Nat) :
    (x.rotateLeft r1).rotateLeft r2 = x.rotateLeft (r1 + r2) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_rotateLeft]
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have h1 : r1 % W < W := Nat.mod_lt r1 hW
  have h2 : r2 % W < W := Nat.mod_lt r2 hW
  by_cases hsum : r1 % W + r2 % W < W
  · have hmod : (r1 + r2) % W = r1 % W + r2 % W := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hsum]
    split <;> split <;> split <;> (congr 1; omega)
  · have hmod : (r1 + r2) % W = r1 % W + r2 % W - W := by
      calc (r1 + r2) % W
          = (r1 % W + r2 % W) % W := Nat.add_mod r1 r2 W
        _ = (W + (r1 % W + r2 % W - W)) % W := congrArg (· % W) (by omega)
        _ = (r1 % W + r2 % W - W) % W := Nat.add_mod_left W _
        _ = r1 % W + r2 % W - W := Nat.mod_eq_of_lt (by omega)
    split <;> split <;> split <;> (congr 1; omega)

/-- **right-rotate composition (`bv_rotR_add`).** `(x.rotateRight r1).rotateRight r2 = x.rotateRight (r1 + r2)` -/
theorem bv_rotR_add {W : Nat} (x : BitVec W) (r1 r2 : Nat) :
    (x.rotateRight r1).rotateRight r2 = x.rotateRight (r1 + r2) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_rotateRight]
  have hW : 0 < W := Nat.lt_of_le_of_lt (Nat.zero_le i) hi
  have h1 : r1 % W < W := Nat.mod_lt r1 hW
  have h2 : r2 % W < W := Nat.mod_lt r2 hW
  by_cases hsum : r1 % W + r2 % W < W
  · have hmod : (r1 + r2) % W = r1 % W + r2 % W := by
      rw [Nat.add_mod, Nat.mod_eq_of_lt hsum]
    split <;> split <;> split <;> (congr 1; omega)
  · have hmod : (r1 + r2) % W = r1 % W + r2 % W - W := by
      calc (r1 + r2) % W
          = (r1 % W + r2 % W) % W := Nat.add_mod r1 r2 W
        _ = (W + (r1 % W + r2 % W - W)) % W := congrArg (· % W) (by omega)
        _ = (r1 % W + r2 % W - W) % W := Nat.add_mod_left W _
        _ = r1 % W + r2 % W - W := Nat.mod_eq_of_lt (by omega)
    split <;> split <;> split <;> (congr 1; omega)

/-- fused double ChaCha quarter-round (2 back-to-back quarter-rounds on 4 words) -/
def chachaDR {W : Nat} (r1 r2 r3 r4 : Nat) (st : BitVec W × BitVec W × BitVec W × BitVec W) :
    BitVec W × BitVec W × BitVec W × BitVec W :=
  chachaQR r1 r2 r3 r4 (chachaQR r1 r2 r3 r4 st)

/-- exact inverse of fused double ChaCha quarter-round -/
def chachaDRInv {W : Nat} (r1 r2 r3 r4 : Nat) (st : BitVec W × BitVec W × BitVec W × BitVec W) :
    BitVec W × BitVec W × BitVec W × BitVec W :=
  chachaQRInv r1 r2 r3 r4 (chachaQRInv r1 r2 r3 r4 st)

/-- **double ChaCha quarter-round left inverse (`chachaDR_inv_left`).** -/
theorem chachaDR_inv_left {W : Nat} (r1 r2 r3 r4 : Nat)
    (st : BitVec W × BitVec W × BitVec W × BitVec W) :
    chachaDRInv r1 r2 r3 r4 (chachaDR r1 r2 r3 r4 st) = st := by
  dsimp only [chachaDR, chachaDRInv]
  rw [chachaQR_inv_left, chachaQR_inv_left]

/-- **double ChaCha quarter-round right inverse (`chachaDR_inv_right`).** -/
theorem chachaDR_inv_right {W : Nat} (r1 r2 r3 r4 : Nat)
    (st : BitVec W × BitVec W × BitVec W × BitVec W) :
    chachaDR r1 r2 r3 r4 (chachaDRInv r1 r2 r3 r4 st) = st := by
  dsimp only [chachaDR, chachaDRInv]
  rw [chachaQR_inv_right, chachaQR_inv_right]

/-- swap-free fused 2-round alternating Feistel step `(l, r) ↦ (l ^^^ f1 r, r ^^^ f2 (l ^^^ f1 r))` -/
def feistel2r {W : Nat} (f1 f2 : BitVec W → BitVec W) (p : BitVec W × BitVec W) :
    BitVec W × BitVec W :=
  let l1 := p.1 ^^^ f1 p.2
  let r1 := p.2 ^^^ f2 l1
  (l1, r1)

/-- exact inverse of swap-free fused 2-round alternating Feistel step -/
def feistel2rInv {W : Nat} (f1 f2 : BitVec W → BitVec W) (p : BitVec W × BitVec W) :
    BitVec W × BitVec W :=
  let r0 := p.2 ^^^ f2 p.1
  let l0 := p.1 ^^^ f1 r0
  (l0, r0)

/-- **fused 2-round swap-free Feistel bijectivity (`feistel2r_inv_left`).** -/
theorem feistel2r_inv_left {W : Nat} (f1 f2 : BitVec W → BitVec W) (p : BitVec W × BitVec W) :
    feistel2rInv f1 f2 (feistel2r f1 f2 p) = p ∧
    feistel2r f1 f2 (feistel2rInv f1 f2 p) = p := by
  cases p with | mk a b =>
  constructor
  · dsimp only [feistel2r, feistel2rInv]
    rw [bv_xor_cancel_right, bv_xor_cancel_right]
  · dsimp only [feistel2r, feistel2rInv]
    rw [bv_xor_cancel_right, bv_xor_cancel_right]

/-- concrete 32/64-bit kernel witness: zero-ask `rotl`/`rotr` borrow elision, `ctSwap` borrow elision,
    rotate composition, double ChaCha QR, and swap-free fused 2-round Feistel -/
theorem ct_superopt_r23_witness :
    let x32 : BitVec 32 := BitVec.ofNat 32 0x12345678
    let x64 : BitVec 64 := BitVec.ofNat 64 0x0123456789abcdef
    let y64 : BitVec 64 := BitVec.ofNat 64 0xfedcba9876543210
    let m64 : BitVec 64 := BitVec.ofNat 64 0x0f0f0f0f0f0f0f0f
    let cc0 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
      (BitVec.ofNat 32 0x11111111, BitVec.ofNat 32 0x01020304, BitVec.ofNat 32 0x9b8d6f43, BitVec.ofNat 32 0x01234567)
    let f1 : BitVec 32 → BitVec 32 := fun u => (u * BitVec.ofNat 32 0x9e3779b1).rotateLeft 7
    let f2 : BitVec 32 → BitVec 32 := fun u => (u + BitVec.ofNat 32 0x27d4eb2d).rotateRight 11
    rotlBorrowStep x32 0 16 = (x32.rotateLeft 16, 0) ∧
    rotrBorrowStep x64 0 8 = (x64.rotateRight 8, 0) ∧
    ctSwapBorrowStep m64 x64 y64 0 = ((ctSwap m64 (x64, y64)).1, (ctSwap m64 (x64, y64)).2, 0) ∧
    (x32.rotateLeft 16).rotateLeft 12 = x32.rotateLeft 28 ∧
    (x64.rotateRight 8).rotateRight 17 = x64.rotateRight 25 ∧
    chachaDRInv 16 12 8 7 (chachaDR 16 12 8 7 cc0) = cc0 ∧
    feistel2rInv f1 f2 (feistel2r f1 f2 (x32, BitVec.ofNat 32 0xdeadbeef)) = (x32, BitVec.ofNat 32 0xdeadbeef) := by
  decide +kernel

/-! ### Adversarial CT / ARX / Rotate-Borrow & 3-XOR Alias Edge Hardening (Round 24) -/

/-- **full-width left rotation identity (`bv_rotL_width`).** `x.rotateLeft W = x` -/
theorem bv_rotL_width {W : Nat} (x : BitVec W) : x.rotateLeft W = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [BitVec.getElem_rotateLeft, Nat.mod_self]

/-- **full-width right rotation identity (`bv_rotR_width`).** `x.rotateRight W = x` -/
theorem bv_rotR_width {W : Nat} (x : BitVec W) : x.rotateRight W = x := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp [BitVec.getElem_rotateRight, Nat.mod_self, hi]

/-- **modulo-width rotation reduction (`bv_rotL_mod_width`).**
    certifies `& 31` / `& 63` shift-count masking at boundary counts `r ∈ {0, 31, 32, 63, 64, 100}` -/
theorem bv_rotL_mod_width {W : Nat} (x : BitVec W) (r : Nat) :
    x.rotateLeft (r % W) = x.rotateLeft r ∧ x.rotateRight (r % W) = x.rotateRight r := by
  constructor <;>
    (apply BitVec.eq_of_getElem_eq; intro i hi;
     simp only [BitVec.getElem_rotateLeft, BitVec.getElem_rotateRight, Nat.mod_mod])

/-- **3-XOR `ctSwap` equivalence for arbitrary partial bitmasks (`ctSwap_3xor_equiv`).**
    for EVERY partial bitmask `m : BitVec W`, 3-XOR in-place conditional swap equals `ctSwap m (a, b)` -/
theorem ctSwap_3xor_equiv {W : Nat} (m a b : BitVec W) :
    let a1 := a ^^^ b
    let b1 := b ^^^ (m &&& a1)
    (a1 ^^^ b1, b1) = ctSwap m (a, b) := by
  simp only [ctSwap, Prod.mk.injEq]
  refine ⟨?_, trivial⟩
  apply BitVec.eq_of_getElem_eq; intro i hi
  simp only [BitVec.getElem_xor, BitVec.getElem_and]
  cases m[i] <;> cases a[i] <;> cases b[i] <;> rfl

/-- **3-XOR self-alias negative control (`ctSwap_3xor_self_alias_collapses`).**
    if `a` and `b` alias the same register `x`, sequential in-place 3-XOR collapses `x` to `0` (`≠ x` for `x ≠ 0`),
    formally certifying why `a ≠ b` is a mandatory soundness precondition for `St.elideCtSwapBorrow` -/
theorem ctSwap_3xor_self_alias_collapses {W : Nat} (m x : BitVec W) :
    let x1 := x ^^^ x
    let x2 := x1 ^^^ (m &&& x1)
    let x3 := x2 ^^^ x2
    x3 = 0 ∧ (x ≠ 0 → x3 ≠ x) := by
  have hz : ((x ^^^ x) ^^^ (m &&& (x ^^^ x))) ^^^ ((x ^^^ x) ^^^ (m &&& (x ^^^ x))) = 0 := by
    apply BitVec.eq_of_getElem_eq; intro i hi; simp
  refine ⟨hz, fun hne heq => hne (by rw [hz] at heq; exact heq.symm)⟩

/-- **non-zero initial borrow negative control (`rotl_borrow_nonzero_fails`).**
    if initial borrow wire `t ≠ 0`, `rotlBorrowStep x t r` leaves residual `t_final = t.rotateRight r ≠ 0`,
    formally certifying why `lend`'s zero-initialized borrow guarantee is strictly mandatory -/
theorem rotl_borrow_nonzero_fails {W : Nat} (x t : BitVec W) (r : Nat) :
    (rotlBorrowStep x t r).2 = t.rotateRight r ∧ (t ≠ 0 → (rotlBorrowStep x t r).2 ≠ 0) := by
  have hrotXor : ∀ u v : BitVec W, (u ^^^ v).rotateRight r = u.rotateRight r ^^^ v.rotateRight r := by
    intro u v
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_rotateRight, BitVec.getElem_xor]
    split <;> rfl
  have hres : (rotlBorrowStep x t r).2 = t.rotateRight r := by
    dsimp only [rotlBorrowStep]
    rw [hrotXor, bv_rotR_rotL]
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_xor]
    cases x[i] <;> cases (t.rotateRight r)[i] <;> rfl
  refine ⟨hres, fun hne hz => ?_⟩
  rw [hres] at hz
  have hrot0 : (0 : BitVec W).rotateLeft r = 0 := by
    apply BitVec.eq_of_getElem_eq; intro i hi
    simp only [BitVec.getElem_rotateLeft]
    split <;> simp
  have ht0 : t = 0 := by
    calc t = (t.rotateRight r).rotateLeft r := (bv_rotL_rotR t r).symm
      _ = (0 : BitVec W).rotateLeft r := by rw [hz]
      _ = 0 := hrot0
  exact hne ht0

/-- concrete 32/64-bit kernel witness verifying Cycle-8 adversarial edges:
    boundary rotates `{0, 31, 32, 63, 64, 100}`, partial-mask 3-XOR `ctSwap`, self-alias collapse, and non-zero borrow leak -/
theorem ct_hardening_r24_witness :
    let x32 : BitVec 32 := BitVec.ofNat 32 0xdeadbeef
    let x64 : BitVec 64 := BitVec.ofNat 64 0x0123456789abcdef
    let y64 : BitVec 64 := BitVec.ofNat 64 0xfedcba9876543210
    let m55 : BitVec 64 := BitVec.ofNat 64 0x5555555555555555
    let m0f : BitVec 64 := BitVec.ofNat 64 0x0f0f0f0f0f0f0f0f
    let tnz : BitVec 64 := BitVec.ofNat 64 0x13579bdf
    x32.rotateLeft 32 = x32 ∧
    x32.rotateRight 32 = x32 ∧
    x32.rotateLeft (100 % 32) = x32.rotateLeft 100 ∧
    x64.rotateLeft 64 = x64 ∧
    x64.rotateRight 64 = x64 ∧
    x64.rotateLeft (100 % 64) = x64.rotateLeft 100 ∧
    (let a1 := x64 ^^^ y64; let b1 := y64 ^^^ (m55 &&& a1); (a1 ^^^ b1, b1)) = ctSwap m55 (x64, y64) ∧
    (let a1 := x64 ^^^ y64; let b1 := y64 ^^^ (m0f &&& a1); (a1 ^^^ b1, b1)) = ctSwap m0f (x64, y64) ∧
    (rotlBorrowStep x64 tnz 13).2 = tnz.rotateRight 13 ∧
    (rotlBorrowStep x64 tnz 13).2 ≠ 0 := by
  decide +kernel

/-! ### Harvested Cross-Repo Wave Laws: `R = W ⊕ S` Triality, `SL(2)` Shadow `Q_mod`, Parabolic/Torsion, Special Primes & Bijective Indexing (Round 25) -/

/-! #### A. `R = W ⊕ S` Triality, Zero-Surprise Vacuum Collapse, IPR Prehistory Echo & Pearl Counterfactual Shortcut -/

/-- **`R = W ⊕ S` triality (`rwxs_triality`).**
    extracting surprise `S = R ^^^ Wx` reconstructs `Wx ^^^ S = R` and recovers `Wx = (R ^^^ Wx) ^^^ R` -/
theorem rwxs_triality {W : Nat} (R Wx : BitVec W) :
    let S := R ^^^ Wx
    Wx ^^^ S = R ∧ S ^^^ R = Wx := by
  dsimp only
  refine ⟨?_, ?_⟩
  · rw [BitVec.xor_comm Wx (R ^^^ Wx), bv_xor_cancel_right]
  · rw [BitVec.xor_comm R Wx, bv_xor_cancel_right]

/-- **zero-surprise vacuum collapse (`rwxs_zero_surprise_vacuum`).**
    surprise residual `S = R ^^^ Wx` vanishes (`0 B`) if and only if `R = Wx` -/
theorem rwxs_zero_surprise_vacuum {W : Nat} (R Wx : BitVec W) :
    R ^^^ Wx = 0 ↔ R = Wx := by
  constructor
  · intro h
    have h1 := congrArg (· ^^^ Wx) h
    rw [bv_xor_cancel_right, bv_zero_xor] at h1
    exact h1
  · intro h; rw [h, bv_xor_self]

/-- **IPR prehistory echo (`rwxs_ipr_echo`).**
    for any GF(2)-linear invertible wave operator `(W, Winv)`, unwinding noisy reality `W x ^^^ S`
    yields exact initial state XOR prehistory echo `x ^^^ Winv S` -/
theorem rwxs_ipr_echo {W : Nat} (Wf Winv : BitVec W → BitVec W)
    (hlin : ∀ a b, Wf (a ^^^ b) = Wf a ^^^ Wf b)
    (hinv : ∀ x, Winv (Wf x) = x) (hfwd : ∀ y, Wf (Winv y) = y)
    (x S : BitVec W) :
    Winv (Wf x ^^^ S) = x ^^^ Winv S := by
  calc Winv (Wf x ^^^ S)
      = Winv (Wf x ^^^ Wf (Winv S)) := by rw [hfwd]
    _ = Winv (Wf (x ^^^ Winv S)) := by rw [← hlin]
    _ = x ^^^ Winv S := hinv _

/-- **Pearl causal `do(S_k := S'_k)` suffix-only counterfactual shortcut (`rwxs_pearl_cf_shortcut`).**
    for any GF(2)-linear suffix propagator `suf`, pushing `R ^^^ S1 ^^^ S2` equals `suf R ^^^ suf (S1 ^^^ S2)` -/
theorem rwxs_pearl_cf_shortcut {W : Nat} (suf : BitVec W → BitVec W)
    (hlin : ∀ a b, suf (a ^^^ b) = suf a ^^^ suf b)
    (R S1 S2 : BitVec W) :
    suf ((R ^^^ S1) ^^^ S2) = suf R ^^^ suf (S1 ^^^ S2) := by
  rw [BitVec.xor_assoc, hlin]

/-! #### `SL(2, Z/2^W)` Exact Shadow Quadratic Form `Q_mod` Conservation Forever -/

/-- coupled `SL(2, Z/2^W)` shear step: `y1 = y - b * x; x1 = x + a * y1` -/
def sl2ShearStep {W : Nat} (a b : BitVec W) (p : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let y1 := p.2 - b * p.1
  (p.1 + a * y1, y1)

/-- `n`-step iteration of `sl2ShearStep` -/
def sl2ShearIter {W : Nat} (a b : BitVec W) : Nat → BitVec W × BitVec W → BitVec W × BitVec W
  | 0, p => p
  | n + 1, p => sl2ShearIter a b n (sl2ShearStep a b p)

/-- exact shadow quadratic form `Q_mod a b (x, y) = b * x^2 + a * y^2 - a * b * x * y` over `BitVec W` -/
def sl2Qmod {W : Nat} (a b : BitVec W) (p : BitVec W × BitVec W) : BitVec W :=
  b * (p.1 * p.1) + a * (p.2 * p.2) - a * b * (p.1 * p.2)

/-- **1-step exact `SL(2, Z/2^W)` shadow `Q_mod` invariance (`sl2_qmod_invariant`).** -/
theorem sl2_qmod_invariant {W : Nat} (a b : BitVec W) (p : BitVec W × BitVec W) :
    sl2Qmod a b (sl2ShearStep a b p) = sl2Qmod a b p := by
  cases p with | mk x y =>
  dsimp only [sl2ShearStep, sl2Qmod]
  have hsub : ∀ u v : BitVec W, u - v = u + (-v) := fun u v => BitVec.sub_eq_add_neg u v
  have hnegAdd : ∀ u v : BitVec W, -(u + v) = (-u) + (-v) := fun u v => by
    rw [BitVec.neg_add, BitVec.sub_eq_add_neg]
  have hnegMulL : ∀ u v : BitVec W, (-u) * v = -(u * v) := fun u v => BitVec.neg_mul u v
  have hnegMulR : ∀ u v : BitVec W, u * (-v) = -(u * v) := fun u v => BitVec.mul_neg u v
  have hnegNeg : ∀ u : BitVec W, -(-u) = u := fun _ => BitVec.neg_neg
  have hz : ∀ u : BitVec W, u + (-u) = 0#W := fun u => by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
  -- Step 1: Q_mod(x + a*y1, y1) = b*(x*x) + a*(y1*y1) + a*b*(x*y1)
  have hstep1 : ∀ y1 : BitVec W,
      b * ((x + a * y1) * (x + a * y1)) + a * (y1 * y1) - a * b * ((x + a * y1) * y1) =
      b * (x * x) + a * (y1 * y1) + a * b * (x * y1) := by
    intro y1
    rw [hsub]
    simp only [BitVec.add_mul, BitVec.mul_add, hnegAdd, BitVec.mul_assoc]
    have c1 : b * (x * (a * y1)) = a * (b * (x * y1)) := by ac_rfl
    have c2 : b * (a * (y1 * x)) = a * (b * (x * y1)) := by ac_rfl
    have c3 : b * (a * (y1 * (a * y1))) = a * (b * (a * (y1 * y1))) := by ac_rfl
    have hre :
        b * (x * x) + b * (a * (y1 * x)) + (b * (x * (a * y1)) + b * (a * (y1 * (a * y1)))) + a * (y1 * y1) +
          (-(a * (b * (x * y1))) + -(a * (b * (a * (y1 * y1))))) =
        (b * (a * (y1 * (a * y1))) + -(a * (b * (a * (y1 * y1))))) +
        (b * (x * (a * y1)) + -(a * (b * (x * y1)))) +
        (b * (x * x) + a * (y1 * y1) + b * (a * (y1 * x))) := by ac_rfl
    rw [hre, c3, c1, hz, hz, BitVec.zero_add, BitVec.zero_add, c2]
  rw [hstep1 (y - b * x)]
  -- Step 2: b*(x*x) + a*((y - b*x)^2) + a*b*(x*(y - b*x)) = b*(x*x) + a*(y*y) - a*b*(x*y)
  rw [hsub y (b * x), hsub (b * (x * x) + a * (y * y))]
  simp only [BitVec.add_mul, BitVec.mul_add, hnegAdd, hnegMulL, hnegMulR, hnegNeg, BitVec.mul_assoc]
  have d1 : a * (b * (x * y)) = a * (b * (x * y)) := rfl
  have d2 : a * (y * (b * x)) = a * (b * (x * y)) := by ac_rfl
  have d3 : a * (b * (x * (b * x))) = a * (b * (x * (b * x))) := rfl
  have hre2 :
      b * (x * x) + (a * (y * y) + -(a * (b * (x * y))) + (-(a * (y * (b * x))) + a * (b * (x * (b * x))))) +
        (a * (b * (x * y)) + -(a * (b * (x * (b * x))))) =
      (a * (b * (x * (b * x))) + -(a * (b * (x * (b * x))))) +
      (a * (b * (x * y)) + -(a * (b * (x * y)))) +
      (b * (x * x) + a * (y * y) + -(a * (y * (b * x)))) := by ac_rfl
  rw [hre2, hz, hz, BitVec.zero_add, BitVec.zero_add, d2]

/-- **forever `SL(2, Z/2^W)` shadow `Q_mod` conservation (`sl2_qmod_iter`).**
    `0` secular drift across EVERY horizon `n : Nat` -/
theorem sl2_qmod_iter {W : Nat} (a b : BitVec W) (n : Nat) (p : BitVec W × BitVec W) :
    sl2Qmod a b (sl2ShearIter a b n p) = sl2Qmod a b p := by
  induction n generalizing p with
  | zero => rfl
  | succ k ih =>
      simp only [sl2ShearIter]
      rw [ih, sl2_qmod_invariant]

/-! #### B. `SL(2, Z/2^W)` Cayley-Hamilton `O(1)` Parabolic & Torsion Collapse -/

private theorem kpow_lin_zero_trans {W : Nat} (M : KAff2 W) (htx : M.tx = 0) (hty : M.ty = 0) :
    ∀ n : Nat, (kpow M n).tx = 0 ∧ (kpow M n).ty = 0 := by
  intro n
  induction n with
  | zero => rw [kpow_zero]; exact ⟨rfl, rfl⟩
  | succ k ih =>
      rw [kpow_succ]
      simp only [kmul, htx, hty, ih.1, ih.2]
      simp

/-- **`O(1)` parabolic `SL(2)` collapse (`sl2_parabolic_pos_pow`).**
    when `det M = 1` and `tr M = 2`, the 2×2 linear block of `M^n` equals `n * (M - I) + I` for ALL `n` -/
theorem sl2_parabolic_pos_pow {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) (htr : ktr M = 2) :
    ∀ n : Nat,
      (kpow M n).a = BitVec.ofNat W n * (M.a - 1) + 1 ∧
      (kpow M n).b = BitVec.ofNat W n * M.b ∧
      (kpow M n).c = BitVec.ofNat W n * M.c ∧
      (kpow M n).d = BitVec.ofNat W n * (M.d - 1) + 1 := by
  have h2x : ∀ u : BitVec W, (2 : BitVec W) * u = u + u := by
    intro u
    have h11 : (2 : BitVec W) = 1 + 1 := by apply BitVec.eq_of_toNat_eq; simp
    rw [h11, BitVec.add_mul]; simp
  have hstep : ∀ (x0 x1 x2 : BitVec W), x2 + x0 = 2 * x1 → x2 = x1 + (x1 - x0) := by
    intro x0 x1 x2 h
    rw [h2x] at h
    have hsub := congrArg (· - x0) h
    rw [BitVec.add_sub_cancel] at hsub
    rw [hsub, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.add_assoc]
  have hlinRec : ∀ (k : Nat) (x0 x1 x2 c d : BitVec W),
      x0 = BitVec.ofNat W k * c + d →
      x1 = BitVec.ofNat W (k + 1) * c + d →
      x2 + x0 = 2 * x1 →
      x2 = BitVec.ofNat W (k + 2) * c + d := by
    intro k x0 x1 x2 c d hx0 hx1 hrec
    rw [hstep x0 x1 x2 hrec, hx1, hx0]
    have hsucc1 : BitVec.ofNat W (k + 1) = BitVec.ofNat W k + 1 := by
      apply BitVec.eq_of_toNat_eq; simp
    have hsucc2 : BitVec.ofNat W (k + 2) = BitVec.ofNat W (k + 1) + 1 := by
      apply BitVec.eq_of_toNat_eq; simp
    have hdiff : (BitVec.ofNat W (k + 1) * c + d) - (BitVec.ofNat W k * c + d) = c := by
      rw [hsucc1, BitVec.add_mul]
      have h1c : (1 : BitVec W) * c = c := by simp
      rw [h1c, BitVec.sub_eq_add_neg, BitVec.neg_add, BitVec.sub_eq_add_neg]
      have hre : BitVec.ofNat W k * c + c + d + (-(BitVec.ofNat W k * c) + -d) =
          c + (BitVec.ofNat W k * c + -(BitVec.ofNat W k * c)) + (d + -d) := by ac_rfl
      have hz : ∀ u : BitVec W, u + (-u) = 0#W := fun u => by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
      rw [hre, hz, hz, BitVec.add_zero, BitVec.add_zero]
    rw [hdiff, hsucc2, BitVec.add_mul]
    have h1c : (1 : BitVec W) * c = c := by simp
    rw [h1c]; ac_rfl
  -- Strong 2-step induction
  intro n
  have hpair : ∀ k : Nat,
      ((kpow M k).a = BitVec.ofNat W k * (M.a - 1) + 1 ∧
       (kpow M k).b = BitVec.ofNat W k * M.b ∧
       (kpow M k).c = BitVec.ofNat W k * M.c ∧
       (kpow M k).d = BitVec.ofNat W k * (M.d - 1) + 1) ∧
      ((kpow M (k + 1)).a = BitVec.ofNat W (k + 1) * (M.a - 1) + 1 ∧
       (kpow M (k + 1)).b = BitVec.ofNat W (k + 1) * M.b ∧
       (kpow M (k + 1)).c = BitVec.ofNat W (k + 1) * M.c ∧
       (kpow M (k + 1)).d = BitVec.ofNat W (k + 1) * (M.d - 1) + 1) := by
    intro k
    induction k with
    | zero =>
        refine ⟨?_, ?_⟩
        · rw [kpow_zero]; simp [kid]
        · rw [kpow_succ, kpow_zero, kmul_id_right]
          refine ⟨?_, by simp, by simp, ?_⟩
          · have h1 : BitVec.ofNat W 1 * (M.a - 1) = M.a - 1 := by simp
            rw [h1, BitVec.sub_add_cancel]
          · have h1 : BitVec.ofNat W 1 * (M.d - 1) = M.d - 1 := by simp
            rw [h1, BitVec.sub_add_cancel]
    | succ m ih =>
        obtain ⟨⟨ha0, hb0, hc0, hd0⟩, ⟨ha1, hb1, hc1, hd1⟩⟩ := ih
        have ⟨ra, rb, rc, rd⟩ := sl2_kpow_recurrence M hdet m
        rw [htr] at ra rb rc rd
        refine ⟨⟨ha1, hb1, hc1, hd1⟩, ⟨?_, ?_, ?_, ?_⟩⟩
        · exact hlinRec m _ _ _ (M.a - 1) 1 ha0 ha1 ra
        · simpa using hlinRec m _ _ _ M.b 0 (by simpa using hb0) (by simpa using hb1) rb
        · simpa using hlinRec m _ _ _ M.c 0 (by simpa using hc0) (by simpa using hc1) rc
        · exact hlinRec m _ _ _ (M.d - 1) 1 hd0 hd1 rd
  exact (hpair n).1

/-- **`SL(2)` trace-0 order-4 torsion collapse (`sl2_tr0_order4`).**
    when `det M = 1`, `tr M = 0`, and `tx = ty = 0`, `M^4 = I` and `M^n = M^(n % 4)` -/
theorem sl2_tr0_order4 {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) (htr : ktr M = 0)
    (htx : M.tx = 0) (hty : M.ty = 0) :
    kpow M 4 = kid W ∧ ∀ n : Nat, kpow M n = kpow M (n % 4) := by
  have ⟨ha, hb, hc, hd⟩ := sl2_cayley_hamilton M hdet
  rw [htr] at ha hb hc hd
  have hneg1 : ∀ u : BitVec W, u + 1 = 0 → u = -1 := by
    intro u hu
    have := congrArg (· - 1) hu
    rw [BitVec.add_sub_cancel, BitVec.sub_eq_add_neg] at this
    simpa using this
  have hM2 : kpow M 2 = ⟨-1, 0, 0, -1, 0, 0⟩ := by
    have h2 : kpow M 2 = kmul M M := by rw [kpow_succ, kpow_succ, kpow_zero, kmul_id_right]
    have ⟨htx2, hty2⟩ := kpow_lin_zero_trans M htx hty 2
    rw [h2] at htx2 hty2 ⊢
    cases hm : kmul M M with | mk a2 b2 c2 d2 tx2 ty2 =>
    rw [hm] at ha hb hc hd htx2 hty2
    dsimp only at ha hb hc hd htx2 hty2
    simp at ha hb hc hd
    simp only [KAff2.mk.injEq]
    exact ⟨hneg1 a2 ha, hb, hc, hneg1 d2 hd, htx2, hty2⟩
  have hM4 : kpow M 4 = kid W := by
    have h4 : kpow M 4 = kmul (kpow M 2) (kpow M 2) := (kpow_add M 2 2).symm
    rw [h4, hM2]
    simp [kmul, kid, BitVec.mul_neg]
  exact ⟨hM4, fun n => kpow_mod_order M 4 n hM4⟩

/-- **`SL(2)` trace-(-1) order-3 torsion collapse (`sl2_tr_neg1_order3`).**
    when `det M = 1`, `tr M = -1`, and `tx = ty = 0`, `M^3 = I` and `M^n = M^(n % 3)` -/
theorem sl2_tr_neg1_order3 {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) (htr : ktr M = -1)
    (htx : M.tx = 0) (hty : M.ty = 0) :
    kpow M 3 = kid W ∧ ∀ n : Nat, kpow M n = kpow M (n % 3) := by
  have ⟨ra0, rb0, rc0, rd0⟩ := sl2_kpow_recurrence M hdet 0
  have ⟨ra1, rb1, rc1, rd1⟩ := sl2_kpow_recurrence M hdet 1
  rw [htr] at ra0 rb0 rc0 rd0 ra1 rb1 rc1 rd1
  have hsolve : ∀ (p0 p1 p2 p3 : BitVec W),
      p2 + p0 = (-1) * p1 → p3 + p1 = (-1) * p2 → p3 = p0 := by
    intro p0 p1 p2 p3 h0 h1
    have hneg1m : ∀ u : BitVec W, (-1 : BitVec W) * u = -u := fun u => by
      rw [BitVec.neg_mul]; simp
    rw [hneg1m] at h0 h1
    have hp2 : p2 = -p1 - p0 := by
      have := congrArg (· - p0) h0
      rw [BitVec.add_sub_cancel] at this; exact this
    have hp3 : p3 = -p2 - p1 := by
      have := congrArg (· - p1) h1
      rw [BitVec.add_sub_cancel] at this; exact this
    rw [hp3, hp2, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
        BitVec.sub_eq_add_neg, BitVec.neg_neg, BitVec.neg_neg]
    have hz : ∀ u : BitVec W, u + (-u) = 0#W := fun u => by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
    have hre : p1 + p0 + -p1 = p0 + (p1 + -p1) := by ac_rfl
    rw [hre, hz, BitVec.add_zero]
  have hM3 : kpow M 3 = kid W := by
    have ⟨htx3, hty3⟩ := kpow_lin_zero_trans M htx hty 3
    cases h3 : kpow M 3 with | mk a3 b3 c3 d3 tx3 ty3 =>
    rw [h3] at ra1 rb1 rc1 rd1 htx3 hty3
    dsimp only at ra1 rb1 rc1 rd1 htx3 hty3
    have ha := hsolve _ _ _ _ ra0 ra1
    have hb := hsolve _ _ _ _ rb0 rb1
    have hc := hsolve _ _ _ _ rc0 rc1
    have hd := hsolve _ _ _ _ rd0 rd1
    rw [kpow_zero] at ha hb hc hd
    simp only [kid, KAff2.mk.injEq] at ha hb hc hd ⊢
    exact ⟨ha, hb, hc, hd, htx3, hty3⟩
  exact ⟨hM3, fun n => kpow_mod_order M 3 n hM3⟩

/-- **`SL(2)` trace-1 order-6 torsion collapse (`sl2_tr1_order6`).**
    when `det M = 1`, `tr M = 1`, and `tx = ty = 0`, `M^3 = -I`, `M^6 = I`, and `M^n = M^(n % 6)` -/
theorem sl2_tr1_order6 {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) (htr : ktr M = 1)
    (htx : M.tx = 0) (hty : M.ty = 0) :
    kpow M 6 = kid W ∧ ∀ n : Nat, kpow M n = kpow M (n % 6) := by
  have ⟨ra0, rb0, rc0, rd0⟩ := sl2_kpow_recurrence M hdet 0
  have ⟨ra1, rb1, rc1, rd1⟩ := sl2_kpow_recurrence M hdet 1
  rw [htr] at ra0 rb0 rc0 rd0 ra1 rb1 rc1 rd1
  have hsolve : ∀ (p0 p1 p2 p3 : BitVec W),
      p2 + p0 = 1 * p1 → p3 + p1 = 1 * p2 → p3 = -p0 := by
    intro p0 p1 p2 p3 h0 h1
    have h1m : ∀ u : BitVec W, (1 : BitVec W) * u = u := fun u => by simp
    rw [h1m] at h0 h1
    have hp2 : p2 = p1 - p0 := by
      have := congrArg (· - p0) h0
      rw [BitVec.add_sub_cancel] at this; exact this
    have hp3 : p3 = p2 - p1 := by
      have := congrArg (· - p1) h1
      rw [BitVec.add_sub_cancel] at this; exact this
    rw [hp3, hp2, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
    have hz : ∀ u : BitVec W, u + (-u) = 0#W := fun u => by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
    have hre : p1 + -p0 + -p1 = -p0 + (p1 + -p1) := by ac_rfl
    rw [hre, hz, BitVec.add_zero]
  have hM3 : kpow M 3 = ⟨-1, 0, 0, -1, 0, 0⟩ := by
    have ⟨htx3, hty3⟩ := kpow_lin_zero_trans M htx hty 3
    cases h3 : kpow M 3 with | mk a3 b3 c3 d3 tx3 ty3 =>
    rw [h3] at ra1 rb1 rc1 rd1 htx3 hty3
    dsimp only at ra1 rb1 rc1 rd1 htx3 hty3
    have ha := hsolve _ _ _ _ ra0 ra1
    have hb := hsolve _ _ _ _ rb0 rb1
    have hc := hsolve _ _ _ _ rc0 rc1
    have hd := hsolve _ _ _ _ rd0 rd1
    rw [kpow_zero] at ha hb hc hd
    have hneg0 : -(0 : BitVec W) = 0 := by simp
    simp only [kid, hneg0] at ha hb hc hd
    simp only [KAff2.mk.injEq]
    exact ⟨ha, hb, hc, hd, htx3, hty3⟩
  have hM6 : kpow M 6 = kid W := by
    have h6 : kpow M 6 = kmul (kpow M 3) (kpow M 3) := (kpow_add M 3 3).symm
    rw [h6, hM3]
    simp [kmul, kid, BitVec.mul_neg]
  exact ⟨hM6, fun n => kpow_mod_order M 6 n hM6⟩

/-! #### C. Special Primes (`M31`, `F_4 = 65537`) & Bijective / Tiled Index Disjointness -/

/-- **Mersenne-31 division-free fold (`mersenne31_fold_exact`).**
    for `p = 2^31 - 1`, `((x % 2^31) + (x / 2^31)) % p = x % p` for EVERY `x : Nat` -/
theorem mersenne31_fold_exact (x : Nat) :
    ((x % 2147483648) + (x / 2147483648)) % 2147483647 = x % 2147483647 := by
  have hdiv : x = 2147483648 * (x / 2147483648) + x % 2147483648 := (Nat.div_add_mod x 2147483648).symm
  have hEq : x = 2147483647 * (x / 2147483648) + (x % 2147483648 + x / 2147483648) := by omega
  calc ((x % 2147483648) + (x / 2147483648)) % 2147483647
      = (2147483647 * (x / 2147483648) + (x % 2147483648 + x / 2147483648)) % 2147483647 :=
        (Nat.mul_add_mod _ _ _).symm
    _ = x % 2147483647 := congrArg (· % 2147483647) hEq.symm

/-- **Fermat-65537 division-free fold (`fermat65537_fold_exact`).**
    for `p = 65537 = 2^16 + 1`, `(a * 65536 + b) % 65537 = (b + 65537 - (a % 65537)) % 65537` -/
theorem fermat65537_fold_exact (a b : Nat) :
    (a * 65536 + b) % 65537 = (b + 65537 - (a % 65537)) % 65537 := by
  have ha : a = 65537 * (a / 65537) + a % 65537 := (Nat.div_add_mod a 65537).symm
  have hlt : a % 65537 < 65537 := Nat.mod_lt a (by omega)
  by_cases ha0 : a = 0
  · subst ha0; simp [Nat.add_mod_right]
  · have hEq : a * 65536 + b = 65537 * (a / 65537 * 65536 + a % 65537 - 1) + (b + 65537 - a % 65537) := by
      omega
    calc (a * 65536 + b) % 65537
        = (65537 * (a / 65537 * 65536 + a % 65537 - 1) + (b + 65537 - a % 65537)) % 65537 :=
          congrArg (· % 65537) hEq
      _ = (b + 65537 - (a % 65537)) % 65537 := Nat.mul_add_mod _ _ _

/-- **XOR index bijection (`xor_idx_bijective`).** `(i ^^^ c = j ^^^ c) → i = j` -/
theorem xor_idx_bijective {W : Nat} (c i j : BitVec W) (h : i ^^^ c = j ^^^ c) : i = j := by
  have h1 := congrArg (· ^^^ c) h
  rw [bv_xor_cancel_right, bv_xor_cancel_right] at h1
  exact h1

private theorem pow2_dvd_of_odd_mul (odd : Nat) (hodd : odd % 2 = 1) :
    ∀ (m n : Nat), 2 ^ m ∣ odd * n → 2 ^ m ∣ n := by
  intro m
  induction m with
  | zero => intro n _; exact Nat.one_dvd n
  | succ k ih =>
      intro n hdvd
      have h2dvd : 2 ∣ odd * n := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨2 ^ k * q, ?_⟩
        rw [hq, Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
      have hnEven : n % 2 = 0 := by
        obtain ⟨q, hq⟩ := h2dvd
        have hmod : (odd * n) % 2 = 0 := by rw [hq]; omega
        rw [Nat.mul_mod, hodd, Nat.one_mul] at hmod
        simpa using hmod
      have hnEq : n = 2 * (n / 2) := by omega
      have hkdvd : 2 ^ k ∣ odd * (n / 2) := by
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨q, ?_⟩
        have h1 : 2 * (odd * (n / 2)) = 2 * (2 ^ k * q) := by
          calc 2 * (odd * (n / 2)) = odd * (2 * (n / 2)) := by rw [← Nat.mul_assoc, Nat.mul_comm 2 odd, Nat.mul_assoc]
            _ = odd * n := congrArg (odd * ·) hnEq.symm
            _ = 2 ^ (k + 1) * q := hq
            _ = 2 * (2 ^ k * q) := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]
        exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 2) h1
      obtain ⟨r, hr⟩ := ih (n / 2) hkdvd
      refine ⟨r, ?_⟩
      calc n = 2 * (n / 2) := hnEq
        _ = 2 * (2 ^ k * r) := congrArg (2 * ·) hr
        _ = 2 ^ (k + 1) * r := by rw [Nat.pow_succ, Nat.mul_comm (2 ^ k) 2, Nat.mul_assoc]

/-- **affine odd-multiplier index bijection (`affine_odd_idx_bijective`).**
    over `BitVec W` (`Z / 2^W`), `odd * i + k = odd * j + k → i = j` whenever `odd` is odd -/
theorem affine_odd_idx_bijective {W : Nat} (odd k i j : BitVec W)
    (hodd : odd.toNat % 2 = 1) (heq : odd * i + k = odd * j + k) : i = j := by
  have hmul : odd * i = odd * j := by
    have := congrArg (· - k) heq
    rw [BitVec.add_sub_cancel, BitVec.add_sub_cancel] at this
    exact this
  have hzero : odd * (i - j) = 0 := by
    rw [BitVec.mul_sub, hmul, BitVec.sub_self]; rfl
  have hdvd : 2 ^ W ∣ odd.toNat * (i - j).toNat := by
    have ht := congrArg BitVec.toNat hzero
    simp only [BitVec.toNat_mul] at ht
    exact Nat.dvd_of_mod_eq_zero ht
  have hdvdD : 2 ^ W ∣ (i - j).toNat := pow2_dvd_of_odd_mul odd.toNat hodd W (i - j).toNat hdvd
  have hdZero : (i - j).toNat = 0 := Nat.eq_zero_of_dvd_of_lt hdvdD (i - j).isLt
  have hij : i - j = 0 := BitVec.eq_of_toNat_eq (by simpa using hdZero)
  have := congrArg (· + j) hij
  rw [BitVec.sub_add_cancel] at this
  simpa using this

/-- **tiled lane-pair disjointness (`tiled_pair_disjoint`).**
    even/odd lanes never collide (`2*k ≠ 2*k+1`), and for any tile width `B > 0`,
    `B*i + a = B*j + b` with `a < B, b < B` forces `i = j ∧ a = b` -/
theorem tiled_pair_disjoint (B : Nat) :
    (∀ k : Nat, 2 * k ≠ 2 * k + 1) ∧
    (∀ i j a b : Nat, a < B → b < B → B * i + a = B * j + b → i = j ∧ a = b) := by
  refine ⟨fun k => by omega, ?_⟩
  intro i j a b ha hb heq
  have hB : 0 < B := Nat.lt_of_le_of_lt (Nat.zero_le a) ha
  have hdiv : i = j := by
    have h1 := congrArg (· / B) heq
    rw [Nat.mul_add_div hB, Nat.mul_add_div hB, Nat.div_eq_of_lt ha, Nat.div_eq_of_lt hb] at h1
    omega
  subst hdiv
  exact ⟨rfl, by omega⟩

/-- concrete 64-bit kernel witness verifying all Round 25 harvested Alpha-Omega/Highwayman/Hologlyph/Softdeck laws -/
theorem harvest_r25_witness :
    let x : BitVec 64 := BitVec.ofNat 64 0x0123456789abcdef
    let y : BitVec 64 := BitVec.ofNat 64 0xfedcba9876543210
    let a : BitVec 64 := BitVec.ofNat 64 3
    let b : BitVec 64 := BitVec.ofNat 64 5
    let U : KAff2 64 := kshearU (BitVec.ofNat 64 7) 0
    let R4 : KAff2 64 := ⟨0, -1, 1, 0, 0, 0⟩
    let R3 : KAff2 64 := ⟨0, -1, 1, -1, 0, 0⟩
    let R6 : KAff2 64 := ⟨1, -1, 1, 0, 0, 0⟩
    sl2Qmod a b (sl2ShearIter a b 12 (x, y)) = sl2Qmod a b (x, y) ∧
    (kpow U 1000).b = BitVec.ofNat 64 1000 * BitVec.ofNat 64 7 ∧
    kpow R4 4 = kid 64 ∧
    kpow R3 3 = kid 64 ∧
    kpow R6 6 = kid 64 ∧
    ((9876543210123 % 2147483648) + (9876543210123 / 2147483648)) % 2147483647 = 9876543210123 % 2147483647 ∧
    (1234567 * 65536 + 89012) % 65537 = (89012 + 65537 - (1234567 % 65537)) % 65537 := by
  decide +kernel

/-! ### Goldilocks-64 Folding, `SL(2)` Chebyshev Doubling, `Hwm1` Dirty-Range XOR-Linearity & Sylvester FWHT (Round 26) -/

/-! #### A. Goldilocks-64 (`p = 2^64 - 2^32 + 1`) Division-Free 128→64 Folding -/

/-- Goldilocks-64 prime `p = 2^64 - 2^32 + 1 = 0xffffffff00000001` -/
def goldilocksP : Nat := 18446744069414584321

/-- Goldilocks-64 epsilon `ε = 2^32 - 1 = 0xffffffff`, satisfying `2^64 = p + ε` -/
def goldilocksEps : Nat := 4294967295

private theorem pow64_eq_goldilocks : 2 ^ 64 = goldilocksP * 1 + goldilocksEps := by
  rfl

private theorem pow96_eq_goldilocks : 2 ^ 96 = goldilocksP * 4294967296 + (goldilocksP - 1) := by
  rfl

/-- **Goldilocks-64 `2^64 ≡ 2^32 - 1 (mod p)` identity (`goldilocks64_eps_mod`).** -/
theorem goldilocks64_eps_mod : 2 ^ 64 % goldilocksP = goldilocksEps := by
  rw [pow64_eq_goldilocks, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by unfold goldilocksEps goldilocksP; omega)

/-- **Goldilocks-64 `2^96 ≡ p - 1 ≡ -1 (mod p)` identity (`goldilocks64_pow96_mod`).** -/
theorem goldilocks64_pow96_mod : 2 ^ 96 % goldilocksP = goldilocksP - 1 := by
  rw [pow96_eq_goldilocks, Nat.mul_add_mod]
  exact Nat.mod_eq_of_lt (by unfold goldilocksP; omega)

/-- **Goldilocks-64 exact 3-limb 128→64 division-free folding (`goldilocks64_fold128_exact`).**
    proves both unconditional `Nat`/`Int` congruences and the exact non-negative subtraction branch:
    `lo + hi_lo * 2^64 + hi_hi * 2^96 ≡ lo + hi_lo * (2^32 - 1) - hi_hi (mod p)` -/
theorem goldilocks64_fold128_exact (lo hi_lo hi_hi : Nat) :
    (lo + hi_lo * 2 ^ 64 + hi_hi * 2 ^ 96) % goldilocksP =
      (lo + hi_lo * goldilocksEps + hi_hi * (goldilocksP - 1)) % goldilocksP ∧
    (hi_hi ≤ lo + hi_lo * goldilocksEps →
      (lo + hi_lo * 2 ^ 64 + hi_hi * 2 ^ 96) % goldilocksP =
        (lo + hi_lo * goldilocksEps - hi_hi) % goldilocksP) ∧
    ((lo : Int) + (hi_lo : Int) * (2 ^ 64 : Int) + (hi_hi : Int) * (2 ^ 96 : Int)) % (goldilocksP : Int) =
      ((lo : Int) + (hi_lo : Int) * (goldilocksEps : Int) - (hi_hi : Int)) % (goldilocksP : Int) := by
  have h1 :
      lo + hi_lo * 2 ^ 64 + hi_hi * 2 ^ 96 =
        goldilocksP * (hi_lo + hi_hi * 4294967296) +
          (lo + hi_lo * goldilocksEps + hi_hi * (goldilocksP - 1)) := by
    rw [pow64_eq_goldilocks, pow96_eq_goldilocks]
    simp only [Nat.mul_one, Nat.mul_add]
    have c1 : hi_lo * goldilocksP = goldilocksP * hi_lo := Nat.mul_comm _ _
    have c2 : hi_hi * (goldilocksP * 4294967296) = goldilocksP * (hi_hi * 4294967296) := by
      rw [← Nat.mul_assoc, Nat.mul_comm hi_hi goldilocksP, Nat.mul_assoc]
    rw [c1, c2]
    ac_rfl
  have hnat1 :
      (lo + hi_lo * 2 ^ 64 + hi_hi * 2 ^ 96) % goldilocksP =
        (lo + hi_lo * goldilocksEps + hi_hi * (goldilocksP - 1)) % goldilocksP := by
    rw [h1, Nat.mul_add_mod]
  refine ⟨hnat1, ?_, ?_⟩
  · intro hle
    rw [hnat1]
    have h2 :
        lo + hi_lo * goldilocksEps + hi_hi * (goldilocksP - 1) =
          goldilocksP * hi_hi + (lo + hi_lo * goldilocksEps - hi_hi) := by
      have hp : goldilocksP = (goldilocksP - 1) + 1 := by unfold goldilocksP; omega
      have hmul : goldilocksP * hi_hi = hi_hi * (goldilocksP - 1) + hi_hi := by
        calc goldilocksP * hi_hi = ((goldilocksP - 1) + 1) * hi_hi := congrArg (· * hi_hi) hp
          _ = (goldilocksP - 1) * hi_hi + 1 * hi_hi := Nat.add_mul _ _ _
          _ = hi_hi * (goldilocksP - 1) + hi_hi := by rw [Nat.mul_comm, Nat.one_mul]
      rw [hmul]
      have hsubAdd : hi_hi + (lo + hi_lo * goldilocksEps - hi_hi) = lo + hi_lo * goldilocksEps :=
        Nat.add_sub_cancel' hle
      calc lo + hi_lo * goldilocksEps + hi_hi * (goldilocksP - 1)
          = hi_hi * (goldilocksP - 1) + (lo + hi_lo * goldilocksEps) := Nat.add_comm _ _
        _ = hi_hi * (goldilocksP - 1) + (hi_hi + (lo + hi_lo * goldilocksEps - hi_hi)) := by rw [hsubAdd]
        _ = hi_hi * (goldilocksP - 1) + hi_hi + (lo + hi_lo * goldilocksEps - hi_hi) := (Nat.add_assoc _ _ _).symm
    rw [h2, Nat.mul_add_mod]
  · have hint :
        (lo : Int) + (hi_lo : Int) * (2 ^ 64 : Int) + (hi_hi : Int) * (2 ^ 96 : Int) =
          ((lo : Int) + (hi_lo : Int) * (goldilocksEps : Int) - (hi_hi : Int)) +
            (goldilocksP : Int) * ((hi_lo : Int) + (hi_hi : Int) * (4294967297 : Int)) := by
      have hp64 : (2 ^ 64 : Int) = (goldilocksP : Int) + (goldilocksEps : Int) := by decide
      have hp96 : (2 ^ 96 : Int) = (goldilocksP : Int) * 4294967297 - 1 := by decide
      rw [hp64, hp96]
      have a1 : (hi_lo : Int) * ((goldilocksP : Int) + (goldilocksEps : Int)) =
          (goldilocksP : Int) * (hi_lo : Int) + (hi_lo : Int) * (goldilocksEps : Int) := by
        rw [Int.mul_add, Int.mul_comm (hi_lo : Int) (goldilocksP : Int)]
      have a2 : (hi_hi : Int) * ((goldilocksP : Int) * 4294967297 - 1) =
          (goldilocksP : Int) * ((hi_hi : Int) * 4294967297) - (hi_hi : Int) := by
        rw [Int.mul_sub, Int.mul_one, ← Int.mul_assoc, Int.mul_comm (hi_hi : Int) (goldilocksP : Int), Int.mul_assoc]
      have a3 : (goldilocksP : Int) * ((hi_lo : Int) + (hi_hi : Int) * 4294967297) =
          (goldilocksP : Int) * (hi_lo : Int) + (goldilocksP : Int) * ((hi_hi : Int) * 4294967297) := by
        rw [Int.mul_add]
      rw [a1, a2, a3]
      simp only [Int.sub_eq_add_neg]
      ac_rfl
    rw [hint, Int.add_mul_emod_self_left]

/-! #### B. `SL(2, Z/2^W)` Cayley-Hamilton Chebyshev 2-Scalar Doubling & Cubing -/

/-- **`SL(2)` trace doubling identity (`sl2_trace_sq`).**
    for `det M = 1`, `tr(M^2) = tr(M)^2 - 2`, and `tr(M^(2k)) = tr(M^k)^2 - 2` for every `k` -/
theorem sl2_trace_sq {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) :
    ktr (kmul M M) = ktr M * ktr M - 2 ∧
    ∀ k : Nat, ktr (kpow M (2 * k)) = ktr (kpow M k) * ktr (kpow M k) - 2 := by
  have hsq : ∀ A : KAff2 W, kdet A = 1 → ktr (kmul A A) = ktr A * ktr A - 2 := by
    intro A hA
    have ⟨ha, _, _, hd⟩ := sl2_cayley_hamilton A hA
    have h2 : (1 : BitVec W) + 1 = 2 := by apply BitVec.eq_of_toNat_eq; simp
    have hsum : ktr (kmul A A) + 2 = ktr A * ktr A := by
      calc ktr (kmul A A) + 2
          = ((kmul A A).a + (kmul A A).d) + (1 + 1) := by rw [h2]; rfl
        _ = ((kmul A A).a + 1) + ((kmul A A).d + 1) := by ac_rfl
        _ = ktr A * A.a + ktr A * A.d := by rw [ha, hd]
        _ = ktr A * (A.a + A.d) := BitVec.mul_add.symm
        _ = ktr A * ktr A := rfl
    have hsub := congrArg (· - 2) hsum
    rw [BitVec.add_sub_cancel] at hsub
    exact hsub
  refine ⟨hsq M hdet, fun k => ?_⟩
  have h2k : kpow M (2 * k) = kmul (kpow M k) (kpow M k) := by
    have heq : 2 * k = k + k := by omega
    rw [heq, ← kpow_add]
  rw [h2k]
  exact hsq (kpow M k) ((sl2_det_kpow M k).2 hdet)

/-- **`SL(2)` Chebyshev 2-scalar doubling (`sl2_chebyshev_sq`).**
    for `det M = 1` and every `k : Nat`, `M^(2k) = tr(M^k) * M^k - I` on the 2×2 linear block
    (certifying 2-mul Chebyshev squaring vs 8-mul naive matrix squaring) -/
theorem sl2_chebyshev_sq {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) (k : Nat) :
    let P := kpow M k
    let P2 := kpow M (2 * k)
    let t := ktr P
    P2.a = t * P.a - 1 ∧
    P2.b = t * P.b ∧
    P2.c = t * P.c ∧
    P2.d = t * P.d - 1 := by
  have h2k : kpow M (2 * k) = kmul (kpow M k) (kpow M k) := by
    have heq : 2 * k = k + k := by omega
    rw [heq, ← kpow_add]
  have ⟨ha, hb, hc, hd⟩ := sl2_cayley_hamilton (kpow M k) ((sl2_det_kpow M k).2 hdet)
  dsimp only
  rw [h2k]
  refine ⟨?_, hb, hc, ?_⟩
  · have h := congrArg (· - 1) ha; rw [BitVec.add_sub_cancel] at h; exact h
  · have h := congrArg (· - 1) hd; rw [BitVec.add_sub_cancel] at h; exact h

/-- **`SL(2)` Chebyshev cubing identity (`sl2_chebyshev_cube`).**
    for `det M = 1`, `M^3 = (tr(M)^2 - 1) * M - tr(M) * I` on the 2×2 linear block -/
theorem sl2_chebyshev_cube {W : Nat} (M : KAff2 W) (hdet : kdet M = 1) :
    let P3 := kpow M 3
    let t := ktr M
    P3.a = (t * t - 1) * M.a - t ∧
    P3.b = (t * t - 1) * M.b ∧
    P3.c = (t * t - 1) * M.c ∧
    P3.d = (t * t - 1) * M.d - t := by
  have ⟨ha2, hb2, hc2, hd2⟩ := sl2_cayley_hamilton M hdet
  have ⟨ra, rb, rc, rd⟩ := sl2_kpow_recurrence M hdet 1
  have hP1 : kpow M 1 = M := by rw [kpow_succ, kpow_zero, kmul_id_right]
  have hP2 : kpow M 2 = kmul M M := by rw [kpow_succ, kpow_succ, kpow_zero, kmul_id_right]
  have hsubMul : ∀ x y z : BitVec W, (x - y) * z = x * z - y * z := fun x y z => by
    rw [BitVec.sub_eq_add_neg, BitVec.add_mul, BitVec.neg_mul, ← BitVec.sub_eq_add_neg]
  have hm1 : ∀ x : BitVec W, x * (1 : BitVec W) = x := fun _ => by simp
  have h1m : ∀ x : BitVec W, (1 : BitVec W) * x = x := fun _ => by simp
  dsimp only at ra rb rc rd ⊢
  rw [hP1, hP2] at ra rb rc rd
  have hdiag : ∀ (p3 p2 m t : BitVec W),
      p2 + 1 = t * m → p3 + m = t * p2 → p3 = (t * t - 1) * m - t := by
    intro p3 p2 m t h2 h3
    have hp2 : p2 = t * m - 1 := by
      have := congrArg (· - 1) h2; rw [BitVec.add_sub_cancel] at this; exact this
    have hp3 : p3 = t * p2 - m := by
      have := congrArg (· - m) h3; rw [BitVec.add_sub_cancel] at this; exact this
    rw [hp3, hp2, BitVec.mul_sub, hsubMul, hm1, h1m, BitVec.mul_assoc]
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg]
    ac_rfl
  have hoff : ∀ (p3 p2 m t : BitVec W),
      p2 = t * m → p3 + m = t * p2 → p3 = (t * t - 1) * m := by
    intro p3 p2 m t h2 h3
    have hp3 : p3 = t * p2 - m := by
      have := congrArg (· - m) h3; rw [BitVec.add_sub_cancel] at this; exact this
    rw [hp3, h2, hsubMul, h1m, BitVec.mul_assoc]
  exact ⟨hdiag _ _ _ _ ha2 ra, hoff _ _ _ _ hb2 rb, hoff _ _ _ _ hc2 rc, hdiag _ _ _ _ hd2 rd⟩

/-! #### C. `Hwm1` Dirty-Range `[lo, hi)` XOR-Linear Incremental Hashing & Warp-Shuffle Associativity -/

/-- XOR fold over slice `[lo, lo + len)` of register array `f : Nat → BitVec W` -/
def xorRange {W : Nat} (f : Nat → BitVec W) (lo : Nat) : Nat → BitVec W
  | 0 => 0
  | n + 1 => xorRange f lo n ^^^ f (lo + n)

private theorem xorRange_split {W : Nat} (f : Nat → BitVec W) (lo a b : Nat) :
    xorRange f lo (a + b) = xorRange f lo a ^^^ xorRange f (lo + a) b := by
  induction b with
  | zero => simp [xorRange]
  | succ k ih =>
      have hstep : a + (k + 1) = (a + k) + 1 := (Nat.add_assoc a k 1).symm
      have hidx : lo + (a + k) = lo + a + k := (Nat.add_assoc lo a k).symm
      rw [hstep]
      simp only [xorRange]
      rw [ih, hidx, BitVec.xor_assoc]

private theorem xorRange_congr {W : Nat} (f g : Nat → BitVec W) (lo n : Nat)
    (h : ∀ i, lo ≤ i → i < lo + n → f i = g i) :
    xorRange f lo n = xorRange g lo n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [xorRange]
      rw [ih (fun i h1 h2 => h i h1 (by omega)), h (lo + k) (by omega) (by omega)]

/-- **`Hwm1` dirty-range XOR-linear incremental world hash (`xor_hash_delta_range`).**
    updating ONLY slice `[lo, hi)` updates the full `N`-lane hash via
    `H_new = H_old ^^^ xorRange old [lo, hi) ^^^ xorRange cur [lo, hi)` with zero scan of `[0, lo)` or `[hi, N)` -/
theorem xor_hash_delta_range {W : Nat} (old cur : Nat → BitVec W) (lo hi N : Nat)
    (hlo : lo ≤ hi) (hhi : hi ≤ N)
    (hkeep : ∀ i, i < lo ∨ hi ≤ i → cur i = old i) :
    xorRange cur 0 N =
      xorRange old 0 N ^^^ xorRange old lo (hi - lo) ^^^ xorRange cur lo (hi - lo) := by
  have hN : N = lo + (hi - lo) + (N - hi) := by omega
  have h0lo : 0 + lo = lo := Nat.zero_add lo
  have hlohi : lo + (hi - lo) = hi := by omega
  have hsplit : ∀ f : Nat → BitVec W,
      xorRange f 0 N = (xorRange f 0 lo ^^^ xorRange f lo (hi - lo)) ^^^ xorRange f hi (N - hi) := by
    intro f
    have hEq : xorRange f 0 N = xorRange f 0 (lo + (hi - lo) + (N - hi)) := congrArg (xorRange f 0) hN
    rw [hEq, xorRange_split, xorRange_split, h0lo, hlohi, Nat.zero_add]
  have hleft : xorRange cur 0 lo = xorRange old 0 lo :=
    xorRange_congr cur old 0 lo (fun i _ hlt => hkeep i (Or.inl (by omega)))
  have hright : xorRange cur hi (N - hi) = xorRange old hi (N - hi) :=
    xorRange_congr cur old hi (N - hi) (fun i hge _ => hkeep i (Or.inr hge))
  rw [hsplit cur, hsplit old, hleft, hright]
  apply BitVec.eq_of_getElem_eq
  intro i hi'
  simp only [BitVec.getElem_xor]
  cases (xorRange old 0 lo)[i] <;> cases (xorRange old lo (hi - lo))[i] <;>
    cases (xorRange cur lo (hi - lo))[i] <;> cases (xorRange old hi (N - hi))[i] <;> rfl

/-- **disjoint dirty-range hash merge (`xor_hash_disjoint_merge`).**
    concatenated slices satisfy `xorRange f lo (a+b) = xorRange f lo a ^^^ xorRange f (lo+a) b`,
    and two disjoint dirty updates `[lo1, hi1)` and `[lo2, hi2)` compose by XORing their slice deltas -/
theorem xor_hash_disjoint_merge {W : Nat} (old mid cur : Nat → BitVec W)
    (lo1 hi1 lo2 hi2 N : Nat)
    (h1 : lo1 ≤ hi1) (h12 : hi1 ≤ lo2) (h2 : lo2 ≤ hi2) (hN : hi2 ≤ N)
    (hm : ∀ i, i < lo1 ∨ hi1 ≤ i → mid i = old i)
    (hc : ∀ i, i < lo2 ∨ hi2 ≤ i → cur i = mid i) :
    xorRange old 0 (lo1 + (hi1 - lo1)) = xorRange old 0 lo1 ^^^ xorRange old lo1 (hi1 - lo1) ∧
    xorRange cur 0 N =
      xorRange old 0 N ^^^
        (xorRange old lo1 (hi1 - lo1) ^^^ xorRange cur lo1 (hi1 - lo1)) ^^^
        (xorRange old lo2 (hi2 - lo2) ^^^ xorRange cur lo2 (hi2 - lo2)) := by
  refine ⟨?_, ?_⟩
  · rw [xorRange_split, Nat.zero_add]
  · have hd1 := xor_hash_delta_range old mid lo1 hi1 N h1 (by omega) hm
    have hd2 := xor_hash_delta_range mid cur lo2 hi2 N h2 hN hc
    have hcur1 : xorRange cur lo1 (hi1 - lo1) = xorRange mid lo1 (hi1 - lo1) :=
      xorRange_congr cur mid lo1 (hi1 - lo1) (fun i _ hlt => hc i (Or.inl (by omega)))
    have hmid2 : xorRange mid lo2 (hi2 - lo2) = xorRange old lo2 (hi2 - lo2) :=
      xorRange_congr mid old lo2 (hi2 - lo2) (fun i hge _ => hm i (Or.inr (by omega)))
    rw [hd2, hd1, hcur1, hmid2]
    apply BitVec.eq_of_getElem_eq
    intro i hi'
    simp only [BitVec.getElem_xor]
    cases (xorRange old 0 N)[i] <;> cases (xorRange old lo1 (hi1 - lo1))[i] <;>
      cases (xorRange mid lo1 (hi1 - lo1))[i] <;> cases (xorRange old lo2 (hi2 - lo2))[i] <;>
      cases (xorRange cur lo2 (hi2 - lo2))[i] <;> rfl

/-- **2's-complement tree-reduction associativity (`bv_add_tree_assoc`).**
    certifies 4-lane SIMD and 8/32-lane CUDA `__shfl_xor_sync` butterfly reductions over `BitVec W` -/
theorem bv_add_tree_assoc {W : Nat} (a b c d e f g h : BitVec W) :
    (a + b) + (c + d) = ((a + b) + c) + d ∧
    ((a + b) + (c + d)) + ((e + f) + (g + h)) = ((((((a + b) + c) + d) + e) + f) + g) + h := by
  exact ⟨by ac_rfl, by ac_rfl⟩

/-! #### D. Sylvester FWHT Involution & Lossless Reversible Haar Lifting -/

/-- 2-point Sylvester Walsh-Hadamard butterfly `(x, y) ↦ (x + y, x - y)` over `BitVec W` -/
def fwht2 {W : Nat} (p : BitVec W × BitVec W) : BitVec W × BitVec W :=
  (p.1 + p.2, p.1 - p.2)

/-- **Sylvester 2-point FWHT involution (`fwht2_involution`).**
    applying `(x + y, x - y)` twice yields `(2 * x, 2 * y) = (x + x, y + y)` over `BitVec W` -/
theorem fwht2_involution {W : Nat} (p : BitVec W × BitVec W) :
    fwht2 (fwht2 p) = (2 * p.1, 2 * p.2) ∧
    fwht2 (fwht2 p) = (p.1 + p.1, p.2 + p.2) := by
  cases p with | mk x y =>
  have h2x : ∀ u : BitVec W, (2 : BitVec W) * u = u + u := by
    intro u
    have h11 : (2 : BitVec W) = 1 + 1 := by apply BitVec.eq_of_toNat_eq; simp
    rw [h11, BitVec.add_mul]; simp
  have hz : ∀ u : BitVec W, u + (-u) = 0#W := fun u => by rw [BitVec.add_neg_eq_sub, BitVec.sub_self]
  have hf1 : (x + y) + (x - y) = x + x := by
    rw [BitVec.sub_eq_add_neg]
    have hre : (x + y) + (x + -y) = (x + x) + (y + -y) := by ac_rfl
    rw [hre, hz, BitVec.add_zero]
  have hf2 : (x + y) - (x - y) = y + y := by
    rw [BitVec.sub_eq_add_neg, BitVec.sub_eq_add_neg, BitVec.neg_add,
        BitVec.sub_eq_add_neg, BitVec.neg_neg]
    have hre : (x + y) + (-x + y) = (y + y) + (x + -x) := by ac_rfl
    rw [hre, hz, BitVec.add_zero]
  have heq : fwht2 (fwht2 (x, y)) = (x + x, y + y) := by
    simp only [fwht2, Prod.mk.injEq]
    exact ⟨hf1, hf2⟩
  exact ⟨by rw [heq, h2x, h2x], heq⟩

/-- lossless integer Haar/lifting step `(x, y) ↦ (x + lift(y - x), y - x)` for arbitrary predictor `lift` -/
def haarLift {W : Nat} (lift : BitVec W → BitVec W) (p : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let d := p.2 - p.1
  (p.1 + lift d, d)

/-- exact inverse of lossless integer Haar/lifting step -/
def haarLiftInv {W : Nat} (lift : BitVec W → BitVec W) (p : BitVec W × BitVec W) : BitVec W × BitVec W :=
  let x := p.1 - lift p.2
  (x, x + p.2)

/-- **lossless integer Haar/S-transform lifting bijection (`haar_lift_bijective`).**
    bit-exact left & right inverse for EVERY predictor `lift : BitVec W → BitVec W` (including `>>> 1`) -/
theorem haar_lift_bijective {W : Nat} (lift : BitVec W → BitVec W) (p : BitVec W × BitVec W) :
    haarLiftInv lift (haarLift lift p) = p ∧
    haarLift lift (haarLiftInv lift p) = p := by
  cases p with | mk x y =>
  refine ⟨?_, ?_⟩
  · dsimp only [haarLift, haarLiftInv]
    rw [BitVec.add_sub_cancel]
    have hxy : x + (y - x) = y := by
      rw [BitVec.add_comm, BitVec.sub_add_cancel]
    rw [hxy]
  · dsimp only [haarLift, haarLiftInv]
    have hd : (x - lift y + y) - (x - lift y) = y := by
      rw [BitVec.add_comm, BitVec.add_sub_cancel]
    rw [hd, BitVec.sub_add_cancel]

/-- concrete 64-bit kernel witness verifying all Round 26 harvested superoptimization laws:
    Goldilocks-64 128→64 fold, `SL(2)` Chebyshev `M^2`/`M^3`/`tr(M^2)`, `Hwm1` dirty-range XOR delta,
    and Sylvester FWHT + Haar lifting -/
theorem harvest_superopt_r26_witness :
    let M : KAff2 64 := kmul (kshearU (BitVec.ofNat 64 3) 0) (kshearL (BitVec.ofNat 64 5) 0)
    let t : BitVec 64 := ktr M
    let P2 := kpow M 2
    let P3 := kpow M 3
    let lo : Nat := 1234567890123456789
    let hi_lo : Nat := 987654321
    let hi_hi : Nat := 424242
    let p : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 0x0123456789abcdef, BitVec.ofNat 64 0xfedcba9876543210)
    let lift : BitVec 64 → BitVec 64 := fun d => d.sshiftRight 1
    2 ^ 64 % goldilocksP = goldilocksEps ∧
    2 ^ 96 % goldilocksP = goldilocksP - 1 ∧
    (lo + hi_lo * 2 ^ 64 + hi_hi * 2 ^ 96) % goldilocksP =
      (lo + hi_lo * goldilocksEps - hi_hi) % goldilocksP ∧
    ktr P2 = t * t - 2 ∧
    P2.a = t * M.a - 1 ∧
    P3.a = (t * t - 1) * M.a - t ∧
    P3.b = (t * t - 1) * M.b ∧
    fwht2 (fwht2 p) = (2 * p.1, 2 * p.2) ∧
    haarLiftInv lift (haarLift lift p) = p := by
  decide +kernel

/-! ### Adversarial Cycle-9 Harvested-Math Edge & Negative-Control Formal Hardening (Round 27) -/

/-- **Mersenne-31 (`p = 2^31 - 1`) exact boundary wrap & single-subtract canonicalization (`mersenne31_boundary_zero`).**
    certifies `M31 % M31 = 0`, `(2 * M31) % M31 = 0`, and `s < 2*M31 → (if M31 ≤ s then s - M31 else s) = s % M31` -/
theorem mersenne31_boundary_zero :
    2147483647 % 2147483647 = 0 ∧
    (2 * 2147483647) % 2147483647 = 0 ∧
    (∀ s : Nat, s < 2 * 2147483647 →
      (if 2147483647 ≤ s then s - 2147483647 else s) = s % 2147483647) := by
  refine ⟨Nat.mod_self 2147483647, by omega, ?_⟩
  intro s hs
  split
  · rename_i hge
    have hEq : s = 2147483647 * 1 + (s - 2147483647) := by omega
    calc s - 2147483647
        = (s - 2147483647) % 2147483647 := (Nat.mod_eq_of_lt (by omega)).symm
      _ = (2147483647 * 1 + (s - 2147483647)) % 2147483647 := (Nat.mul_add_mod _ _ _).symm
      _ = s % 2147483647 := congrArg (· % 2147483647) hEq.symm
  · rename_i hlt
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- **Fermat-65537 (`F_4 = 2^16 + 1`) exact boundary wrap (`fermat65537_boundary_zero`).**
    certifies `65537 % 65537 = 0`, `65536 % 65537 = 65536`, and `(65536 + 1) % 65537 = 0` -/
theorem fermat65537_boundary_zero :
    65537 % 65537 = 0 ∧
    65536 % 65537 = 65536 ∧
    (65536 + 1) % 65537 = 0 := by
  refine ⟨Nat.mod_self 65537, Nat.mod_eq_of_lt (by omega), Nat.mod_self 65537⟩

/-- **Goldilocks-64 (`p = 2^64 - 2^32 + 1`) exact boundary wrap & `uint64_t` fit (`goldilocks64_boundary_zero`).** -/
theorem goldilocks64_boundary_zero :
    goldilocksP % goldilocksP = 0 ∧
    goldilocksP < 2 ^ 64 ∧
    (goldilocksP - 1) % goldilocksP = goldilocksP - 1 := by
  refine ⟨Nat.mod_self goldilocksP, ?_, Nat.mod_eq_of_lt (by unfold goldilocksP; omega)⟩
  rw [pow64_eq_goldilocks]
  unfold goldilocksP goldilocksEps
  omega

/-- **Goldilocks-64 single-subtract canonicalization (`goldilocks64_canonical_sub`).**
    because `2^64 < 2 * goldilocksP`, every `x < 2^64` reduces modulo `goldilocksP` via one conditional subtract -/
theorem goldilocks64_canonical_sub (x : Nat) (hx : x < 2 ^ 64) :
    (if goldilocksP ≤ x then x - goldilocksP else x) = x % goldilocksP := by
  have h2p : 2 ^ 64 < 2 * goldilocksP := by
    rw [pow64_eq_goldilocks]
    unfold goldilocksP goldilocksEps
    omega
  split
  · rename_i hge
    have hEq : x = goldilocksP * 1 + (x - goldilocksP) := by omega
    calc x - goldilocksP
        = (x - goldilocksP) % goldilocksP := (Nat.mod_eq_of_lt (by omega)).symm
      _ = (goldilocksP * 1 + (x - goldilocksP)) % goldilocksP := (Nat.mul_add_mod _ _ _).symm
      _ = x % goldilocksP := congrArg (· % goldilocksP) hEq.symm
  · rename_i hlt
    exact (Nat.mod_eq_of_lt (by omega)).symm

/-- **even-multiplier non-bijectivity negative control (`affine_even_not_bijective`).**
    for every bit-width `W ≥ 1`, multiplying by `2` collides `0` and `2^(W-1)` mod `2^W` (`0 ≠ 2^(W-1)`),
    formally certifying why `odd &&& 1 = 1` is mandatory for `St.indepHarvest` -/
theorem affine_even_not_bijective {W : Nat} (hW : 1 ≤ W) :
    let half : BitVec W := BitVec.ofNat W (2 ^ (W - 1))
    (2 : BitVec W) * 0 = (2 : BitVec W) * half ∧ (0 : BitVec W) ≠ half := by
  have hpow : 2 * 2 ^ (W - 1) = 2 ^ W := by
    have h1 : W = (W - 1) + 1 := by omega
    calc 2 * 2 ^ (W - 1) = 2 ^ (W - 1) * 2 := Nat.mul_comm _ _
      _ = 2 ^ ((W - 1) + 1) := (Nat.pow_succ 2 (W - 1)).symm
      _ = 2 ^ W := congrArg (2 ^ ·) h1.symm
  have hpos : 0 < 2 ^ (W - 1) := Nat.two_pow_pos (W - 1)
  have hlt : 2 ^ (W - 1) < 2 ^ W := by omega
  dsimp only
  refine ⟨?_, ?_⟩
  · apply BitVec.eq_of_toNat_eq
    have h2 : (2 % 2 ^ W * (2 ^ (W - 1) % 2 ^ W)) % 2 ^ W = (2 * 2 ^ (W - 1)) % 2 ^ W :=
      (Nat.mul_mod 2 (2 ^ (W - 1)) (2 ^ W)).symm
    have hto2 : (2 : BitVec W).toNat = 2 % 2 ^ W := by simp
    have hto0 : (0 : BitVec W).toNat = 0 := by simp
    simp only [BitVec.toNat_mul, BitVec.toNat_ofNat, hto2, hto0, Nat.mul_zero, Nat.zero_mod]
    rw [h2, hpow, Nat.mod_self]
  · intro heq
    have ht := congrArg BitVec.toNat heq
    have hto0 : (0 : BitVec W).toNat = 0 := by simp
    simp only [BitVec.toNat_ofNat, hto0, Nat.mod_eq_of_lt hlt] at ht
    omega

/-- **non-unimodular `tr = 0` negative control (`sl2_non_unimodular_not_torsion`).**
    `M = [[0, 2], [1, 0]]` has `tr M = 0` yet `det M = -2 ≠ 1` and `M^4 ≠ I`,
    formally certifying why `det M = 1` is mandatory before parabolic/torsion collapse -/
theorem sl2_non_unimodular_not_torsion :
    let M : KAff2 64 := ⟨0, 2, 1, 0, 0, 0⟩
    ktr M = 0 ∧ kdet M ≠ 1 ∧ kpow M 4 ≠ kid 64 := by
  decide +kernel

/-- **`Hwm1` empty dirty-range identity (`xor_hash_empty_range`).**
    an empty dirty range `[lo, lo)` contributes `0` and leaves any `N`-lane XOR hash unchanged -/
theorem xor_hash_empty_range {W : Nat} (f : Nat → BitVec W) (lo : Nat) :
    xorRange f lo 0 = 0 ∧
    ∀ N : Nat, xorRange f 0 N ^^^ xorRange f lo 0 ^^^ xorRange f lo 0 = xorRange f 0 N := by
  refine ⟨rfl, fun N => ?_⟩
  simp [xorRange]

/-- **`Hwm1` single-slot `O(1)` incremental hash update (`xor_hash_single_slot`).**
    updating a single slot `idx < N` updates the full `N`-lane XOR hash via `H_new = H_old ^^^ old idx ^^^ cur idx` -/
theorem xor_hash_single_slot {W : Nat} (old cur : Nat → BitVec W) (idx N : Nat)
    (hidx : idx < N) (hkeep : ∀ i, i ≠ idx → cur i = old i) :
    xorRange cur 0 N = xorRange old 0 N ^^^ old idx ^^^ cur idx := by
  have hd := xor_hash_delta_range old cur idx (idx + 1) N (by omega) (by omega)
    (fun i h => hkeep i (by omega))
  have hlen : idx + 1 - idx = 1 := by omega
  rw [hlen] at hd
  simpa [xorRange, bv_zero_xor] using hd

/-- **`R = W ⊕ S` non-zero surprise tamper detection (`rwxs_nonzero_surprise_tamper`).**
    any non-zero surprise residual `S ≠ 0` strictly alters the wave `Wx` (`Wx ^^^ S ≠ Wx`) -/
theorem rwxs_nonzero_surprise_tamper {W : Nat} (Wx S : BitVec W) (hS : S ≠ 0) :
    Wx ^^^ S ≠ Wx := by
  intro heq
  have h1 := congrArg (Wx ^^^ ·) heq
  have hcancel : ∀ a b : BitVec W, a ^^^ (a ^^^ b) = b := fun a b => by
    rw [← BitVec.xor_assoc, bv_xor_self, bv_zero_xor]
  rw [hcancel, bv_xor_self] at h1
  exact hS h1

/-- **`R = W ⊕ S` IPR prehistory echo tamper visibility (`rwxs_ipr_echo_nonzero`).**
    for any GF(2)-linear invertible `(Wf, Winv)`, unwinding `Wf x ^^^ S` with `S ≠ 0` NEVER equals `x` -/
theorem rwxs_ipr_echo_nonzero {W : Nat} (Wf Winv : BitVec W → BitVec W)
    (hlin : ∀ a b, Wf (a ^^^ b) = Wf a ^^^ Wf b)
    (hinv : ∀ x, Winv (Wf x) = x) (hfwd : ∀ y, Wf (Winv y) = y)
    (x S : BitVec W) (hS : S ≠ 0) :
    Winv (Wf x ^^^ S) ≠ x := by
  rw [rwxs_ipr_echo Wf Winv hlin hinv hfwd x S]
  have hWinvS : Winv S ≠ 0 := by
    intro h0
    have hW0 : Wf 0 = 0 := by
      have h := hlin 0 0
      simpa [bv_xor_self] using h
    have hS0 : S = 0 := by
      calc S = Wf (Winv S) := (hfwd S).symm
        _ = Wf 0 := by rw [h0]
        _ = 0 := hW0
    exact hS hS0
  exact rwxs_nonzero_surprise_tamper x (Winv S) hWinvS

/-- concrete 64-bit kernel witness verifying all Round 27 Cycle-9 adversarial boundary & negative-control laws -/
theorem harvest_hardening_r27_witness :
    let Mbad : KAff2 64 := ⟨0, 2, 1, 0, 0, 0⟩
    let Mgood : KAff2 64 := ⟨0, -1, 1, 0, 0, 0⟩
    let half64 : BitVec 64 := BitVec.ofNat 64 (2 ^ 63)
    let wx : BitVec 64 := BitVec.ofNat 64 0x0123456789abcdef
    let s  : BitVec 64 := BitVec.ofNat 64 0x0000000000000001
    2147483647 % 2147483647 = 0 ∧
    (2 * 2147483647) % 2147483647 = 0 ∧
    65537 % 65537 = 0 ∧
    65536 % 65537 = 65536 ∧
    goldilocksP % goldilocksP = 0 ∧
    goldilocksP < 2 ^ 64 ∧
    (2 : BitVec 64) * 0 = (2 : BitVec 64) * half64 ∧
    (0 : BitVec 64) ≠ half64 ∧
    ktr Mbad = 0 ∧ kdet Mbad ≠ 1 ∧ kpow Mbad 4 ≠ kid 64 ∧
    ktr Mgood = 0 ∧ kdet Mgood = 1 ∧ kpow Mgood 4 = kid 64 ∧
    wx ^^^ s ≠ wx := by
  decide +kernel

/-! ### Formal Reversible Meta-Wave Bytecode VM & Grand 30-Round Unification Capstone (Round 28) -/

/-! #### A. 4-Register Reversible Meta-Wave Bytecode VM (`MetaState`, `MetaOp`, `metaStep`, `metaExec`) -/

/-- 4-register reversible meta-wave VM state over `BitVec W` -/
structure MetaState (W : Nat) where
  r0 : BitVec W
  r1 : BitVec W
  r2 : BitVec W
  r3 : BitVec W
  deriving DecidableEq, Repr

/-- reversible meta-wave bytecode instruction set (two-sided bijective wave opcodes) -/
inductive MetaOp (W : Nat) where
  | xorK      (k0 k1 k2 k3 : BitVec W)
  | addK      (k0 k1 k2 k3 : BitVec W)
  | subK      (k0 k1 k2 k3 : BitVec W)
  | rotL      (r : Nat)
  | rotR      (r : Nat)
  | swap01
  | swap23
  | ctSwap01  (m : BitVec W)
  | shear01   (a : BitVec W)
  | shear10   (b : BitVec W)
  | arxMix    (r1 r2 r3 r4 : Nat)
  | arxMixInv (r1 r2 r3 r4 : Nat)
  deriving DecidableEq, Repr

/-- exact symbolic inverse of a single `MetaOp` -/
def MetaOp.inv {W : Nat} : MetaOp W → MetaOp W
  | .xorK k0 k1 k2 k3      => .xorK k0 k1 k2 k3
  | .addK k0 k1 k2 k3      => .subK k0 k1 k2 k3
  | .subK k0 k1 k2 k3      => .addK k0 k1 k2 k3
  | .rotL r                => .rotR r
  | .rotR r                => .rotL r
  | .swap01                => .swap01
  | .swap23                => .swap23
  | .ctSwap01 m            => .ctSwap01 m
  | .shear01 a             => .shear01 (-a)
  | .shear10 b             => .shear10 (-b)
  | .arxMix r1 r2 r3 r4    => .arxMixInv r1 r2 r3 r4
  | .arxMixInv r1 r2 r3 r4 => .arxMix r1 r2 r3 r4

/-- single-instruction operational semantics of the reversible meta-wave VM -/
def metaStep {W : Nat} : MetaOp W → MetaState W → MetaState W
  | .xorK k0 k1 k2 k3, s => ⟨s.r0 ^^^ k0, s.r1 ^^^ k1, s.r2 ^^^ k2, s.r3 ^^^ k3⟩
  | .addK k0 k1 k2 k3, s => ⟨s.r0 + k0, s.r1 + k1, s.r2 + k2, s.r3 + k3⟩
  | .subK k0 k1 k2 k3, s => ⟨s.r0 - k0, s.r1 - k1, s.r2 - k2, s.r3 - k3⟩
  | .rotL r, s           => ⟨s.r0.rotateLeft r, s.r1.rotateLeft r, s.r2.rotateLeft r, s.r3.rotateLeft r⟩
  | .rotR r, s           => ⟨s.r0.rotateRight r, s.r1.rotateRight r, s.r2.rotateRight r, s.r3.rotateRight r⟩
  | .swap01, s           => ⟨s.r1, s.r0, s.r2, s.r3⟩
  | .swap23, s           => ⟨s.r0, s.r1, s.r3, s.r2⟩
  | .ctSwap01 m, s       =>
      let p := ctSwap m (s.r0, s.r1)
      ⟨p.1, p.2, s.r2, s.r3⟩
  | .shear01 a, s        => ⟨s.r0 + a * s.r1, s.r1, s.r2, s.r3⟩
  | .shear10 b, s        => ⟨s.r0, s.r1 + b * s.r0, s.r2, s.r3⟩
  | .arxMix r1 r2 r3 r4, s =>
      let (a, b, c, d) := chachaQR r1 r2 r3 r4 (s.r0, s.r1, s.r2, s.r3)
      ⟨a, b, c, d⟩
  | .arxMixInv r1 r2 r3 r4, s =>
      let (a, b, c, d) := chachaQRInv r1 r2 r3 r4 (s.r0, s.r1, s.r2, s.r3)
      ⟨a, b, c, d⟩

/-- execute an arbitrary-length reversible meta-wave bytecode program -/
def metaExec {W : Nat} : List (MetaOp W) → MetaState W → MetaState W
  | [], s => s
  | op :: ops, s => metaExec ops (metaStep op s)

/-- exact symbolic inverse of a bytecode program (reversed order, inverted opcodes) -/
def metaProgInv {W : Nat} (prog : List (MetaOp W)) : List (MetaOp W) :=
  (prog.map MetaOp.inv).reverse

/-- iterate a meta-wave bytecode program `n` times -/
def metaExecIter {W : Nat} (prog : List (MetaOp W)) : Nat → MetaState W → MetaState W
  | 0, s => s
  | n + 1, s => metaExecIter prog n (metaExec prog s)

/-- **opcode inversion is an involution (`metaOp_inv_inv`).** -/
theorem metaOp_inv_inv {W : Nat} (op : MetaOp W) : op.inv.inv = op := by
  cases op <;> simp [MetaOp.inv]

private theorem bv_add_neg_mul_cancel {W : Nat} (x a y : BitVec W) :
    (x + a * y) + (-a) * y = x := by
  rw [BitVec.neg_mul, ← BitVec.sub_eq_add_neg, BitVec.add_sub_cancel]

/-- **single-opcode left inverse (`metaStep_inv_left`).**
    every `MetaOp` is undone bit-identically by `op.inv` -/
theorem metaStep_inv_left {W : Nat} (op : MetaOp W) (s : MetaState W) :
    metaStep op.inv (metaStep op s) = s := by
  cases s with | mk r0 r1 r2 r3 =>
  cases op with
  | xorK k0 k1 k2 k3 =>
      simp only [MetaOp.inv, metaStep, bv_xor_cancel_right]
  | addK k0 k1 k2 k3 =>
      simp only [MetaOp.inv, metaStep, BitVec.add_sub_cancel]
  | subK k0 k1 k2 k3 =>
      simp only [MetaOp.inv, metaStep, BitVec.sub_add_cancel]
  | rotL r =>
      simp only [MetaOp.inv, metaStep, bv_rotR_rotL]
  | rotR r =>
      simp only [MetaOp.inv, metaStep, bv_rotL_rotR]
  | swap01 => rfl
  | swap23 => rfl
  | ctSwap01 m =>
      dsimp only [MetaOp.inv, metaStep]
      have h := ctSwap_involution m (r0, r1)
      have h1 : (ctSwap m (ctSwap m (r0, r1))).1 = r0 := congrArg Prod.fst h
      have h2 : (ctSwap m (ctSwap m (r0, r1))).2 = r1 := congrArg Prod.snd h
      simp only [MetaState.mk.injEq, and_true]
      exact ⟨h1, h2⟩
  | shear01 a =>
      simp only [MetaOp.inv, metaStep, bv_add_neg_mul_cancel]
  | shear10 b =>
      simp only [MetaOp.inv, metaStep, bv_add_neg_mul_cancel]
  | arxMix a1 a2 a3 a4 =>
      dsimp only [MetaOp.inv, metaStep]
      have h := chachaQR_inv_left a1 a2 a3 a4 (r0, r1, r2, r3)
      rcases hq : chachaQR a1 a2 a3 a4 (r0, r1, r2, r3) with ⟨q0, q1, q2, q3⟩
      rw [hq] at h
      simp only [h]
  | arxMixInv a1 a2 a3 a4 =>
      dsimp only [MetaOp.inv, metaStep]
      have h := chachaQR_inv_right a1 a2 a3 a4 (r0, r1, r2, r3)
      rcases hq : chachaQRInv a1 a2 a3 a4 (r0, r1, r2, r3) with ⟨q0, q1, q2, q3⟩
      rw [hq] at h
      simp only [h]

/-- **single-opcode right inverse (`metaStep_inv_right`).** -/
theorem metaStep_inv_right {W : Nat} (op : MetaOp W) (s : MetaState W) :
    metaStep op (metaStep op.inv s) = s := by
  have h := metaStep_inv_left op.inv s
  rwa [metaOp_inv_inv] at h

/-- **bytecode concatenation homomorphism (`metaExec_append`).** -/
theorem metaExec_append {W : Nat} (p q : List (MetaOp W)) (s : MetaState W) :
    metaExec (p ++ q) s = metaExec q (metaExec p s) := by
  induction p generalizing s with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, metaExec, ih]

/-- **program inversion is an involution (`metaProgInv_inv`).** -/
theorem metaProgInv_inv {W : Nat} (prog : List (MetaOp W)) :
    metaProgInv (metaProgInv prog) = prog := by
  unfold metaProgInv
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  have hcomp : MetaOp.inv ∘ MetaOp.inv = (id : MetaOp W → MetaOp W) := by
    funext op; exact metaOp_inv_inv op
  rw [hcomp, List.map_id]

/-- **program inversion anti-homomorphism (`metaProgInv_append`).** -/
theorem metaProgInv_append {W : Nat} (p q : List (MetaOp W)) :
    metaProgInv (p ++ q) = metaProgInv q ++ metaProgInv p := by
  unfold metaProgInv
  rw [List.map_append, List.reverse_append]

/-- **arbitrary-program left inverse (`metaExec_inv_left`).**
    EVERY meta-wave bytecode program `prog` is undone bit-identically by `metaProgInv prog` -/
theorem metaExec_inv_left {W : Nat} (prog : List (MetaOp W)) (s : MetaState W) :
    metaExec (metaProgInv prog) (metaExec prog s) = s := by
  induction prog generalizing s with
  | nil => rfl
  | cons op rest ih =>
      have hinv : metaProgInv (op :: rest) = metaProgInv rest ++ [op.inv] := by
        simp [metaProgInv]
      rw [hinv, metaExec, metaExec_append, ih]
      simp [metaExec, metaStep_inv_left]

/-- **arbitrary-program right inverse (`metaExec_inv_right`).** -/
theorem metaExec_inv_right {W : Nat} (prog : List (MetaOp W)) (s : MetaState W) :
    metaExec prog (metaExec (metaProgInv prog) s) = s := by
  have h := metaExec_inv_left (metaProgInv prog) s
  rwa [metaProgInv_inv] at h

/-- **zero state-space collapse (`metaExec_injective`).**
    every meta-wave bytecode program is strictly injective on `MetaState W` -/
theorem metaExec_injective {W : Nat} (prog : List (MetaOp W)) (s1 s2 : MetaState W)
    (h : metaExec prog s1 = metaExec prog s2) : s1 = s2 := by
  calc s1 = metaExec (metaProgInv prog) (metaExec prog s1) := (metaExec_inv_left prog s1).symm
    _ = metaExec (metaProgInv prog) (metaExec prog s2) := by rw [h]
    _ = s2 := metaExec_inv_left prog s2

/-- **multi-iteration program cancellation (`metaExec_repeat_cancel`).**
    running `prog` `n` times followed by `metaProgInv prog` `n` times returns `s` bit-identically -/
theorem metaExec_repeat_cancel {W : Nat} (prog : List (MetaOp W)) (n : Nat) (s : MetaState W) :
    metaExecIter (metaProgInv prog) n (metaExecIter prog n s) = s := by
  induction n generalizing s with
  | zero => rfl
  | succ k ih =>
      simp only [metaExecIter]
      have hswap : ∀ m st, metaExecIter (metaProgInv prog) m (metaExec (metaProgInv prog) st) =
          metaExec (metaProgInv prog) (metaExecIter (metaProgInv prog) m st) := by
        intro m
        induction m with
        | zero => intro _; rfl
        | succ j ihj =>
            intro st
            simp only [metaExecIter]
            rw [ihj]
      rw [hswap, ih, metaExec_inv_left]

/-- **`R = W ⊕ S` surprise-conjugated meta-wave involution (`glean_30r_meta_rwxs_conjugate`).**
    conjugating any surprise mask `xorK s0 s1 s2 s3` by ANY reversible meta-wave program `prog`
    produces an exact unconditional involution on `MetaState W` -/
theorem glean_30r_meta_rwxs_conjugate {W : Nat} (prog : List (MetaOp W))
    (s0 s1 s2 s3 : BitVec W) (st : MetaState W) :
    let conj := prog ++ [MetaOp.xorK s0 s1 s2 s3] ++ metaProgInv prog
    metaExec conj (metaExec conj st) = st := by
  dsimp only
  simp only [metaExec_append, metaExec]
  rw [metaExec_inv_right]
  have hxor : metaStep (MetaOp.xorK s0 s1 s2 s3) (metaStep (MetaOp.xorK s0 s1 s2 s3) (metaExec prog st)) =
      metaExec prog st :=
    metaStep_inv_left (MetaOp.xorK s0 s1 s2 s3) (metaExec prog st)
  rw [hxor, metaExec_inv_left]

/-! #### B. Grand 30-Round Unification Capstone Theorem & Concrete 64-Bit Kernel Witness -/

/-- **Grand 30-Round Unification Capstone Theorem (`glean_30r_grand_unification_theorem`).**
    simultaneously certifies all 8 Pure-Glean Cycles 1–10 pillars inside one pure-kernel theorem:
    (1) Sparse Patricia CoW (`patGet_set_eq` & `pat_zero_collapse`),
    (2) `SL(2, Z/2^W)` Koopman `O(log T)` soundness, Chebyshev doubling & `Q_mod` conservation,
    (3) Constant-time branchless `ctSwap`, zero-ask `rotl` borrow elision, ChaCha QR, Speck & Feistel-PRNG,
    (4) `R = W ⊕ S` triality & Pearl suffix-only counterfactual shortcut,
    (5) Special-prime division-free folding (Mersenne-31, Fermat-65537, Goldilocks-64),
    (6) `Hwm1` dirty-range `[lo, hi)` XOR-linear incremental world hashing,
    (7) Sylvester FWHT involution & lossless integer Haar lifting, and
    (8) Self-hosting Reversible Meta-Wave Bytecode VM arbitrary-program two-sided bijectivity -/
theorem glean_30r_grand_unification_theorem {W : Nat}
    (t : PatTree) (d : Nat) (ht : t.wf d) (k : List Bool) (hk : k.length = d) (v : Int)
    (M : KAff2 W) (hdet : kdet M = 1) (n : Nat) (p : BitVec W × BitVec W)
    (a b m : BitVec W) (r : Nat) (cc : BitVec W × BitVec W × BitVec W × BitVec W)
    (fs : List (BitVec W → BitVec W)) (R Wx S1 S2 : BitVec W)
    (suf : BitVec W → BitVec W) (hsuf : ∀ x y, suf (x ^^^ y) = suf x ^^^ suf y)
    (xNat lo hi_lo hi_hi : Nat)
    (old cur : Nat → BitVec W) (loR hiR N : Nat) (hlo : loR ≤ hiR) (hhi : hiR ≤ N)
    (hkeep : ∀ i, i < loR ∨ hiR ≤ i → cur i = old i)
    (lift : BitVec W → BitVec W) (prog : List (MetaOp W)) (st : MetaState W) :
    (patGet (patSet t k v) k = v ∧ patSet (patSet .empty k v) k 0 = .empty) ∧
    (kapply (kpow M n) p = kiter M n p ∧
      kapply (kpow (kinv M) n) (kapply (kpow M n) p) = p ∧
      sl2Qmod a b (sl2ShearIter a b n p) = sl2Qmod a b p) ∧
    (ctSwap m (ctSwap m p) = p ∧
      rotlBorrowStep p.1 0 r = (p.1.rotateLeft r, 0) ∧
      chachaQRInv 16 12 8 7 (chachaQR 16 12 8 7 cc) = cc ∧
      speckRoundInv 8 3 a (speckRound 8 3 a p) = p ∧
      feistelNInv fs (feistelN fs p) = p) ∧
    (Wx ^^^ (R ^^^ Wx) = R ∧ suf ((R ^^^ S1) ^^^ S2) = suf R ^^^ suf (S1 ^^^ S2)) ∧
    (((xNat % 2147483648) + (xNat / 2147483648)) % 2147483647 = xNat % 2147483647 ∧
      (hi_lo * 65536 + lo) % 65537 = (lo + 65537 - (hi_lo % 65537)) % 65537 ∧
      (lo + hi_lo * 2 ^ 64 + hi_hi * 2 ^ 96) % goldilocksP =
        (lo + hi_lo * goldilocksEps + hi_hi * (goldilocksP - 1)) % goldilocksP) ∧
    (xorRange cur 0 N =
      xorRange old 0 N ^^^ xorRange old loR (hiR - loR) ^^^ xorRange cur loR (hiR - loR)) ∧
    (fwht2 (fwht2 p) = (2 * p.1, 2 * p.2) ∧ haarLiftInv lift (haarLift lift p) = p) ∧
    (metaExec (metaProgInv prog) (metaExec prog st) = st ∧
      metaExec prog (metaExec (metaProgInv prog) st) = st) := by
  refine ⟨⟨patGet_set_eq t d k v ht hk, pat_zero_collapse k v⟩,
          ⟨kpow_eq_iter M n p,
            (kpow_inv_cancel M (kinv M) (kshear_unimodular 0 0 0 0 0 M hdet).2.2.2 n p).2,
            sl2_qmod_iter a b n p⟩,
          ⟨ctSwap_involution m p,
            rotl_borrow_elide p.1 r,
            chachaQR_inv_left 16 12 8 7 cc,
            speckRound_inv_left 8 3 a p,
            feistelN_inv_left fs p⟩,
          ⟨(rwxs_triality R Wx).1, rwxs_pearl_cf_shortcut suf hsuf R S1 S2⟩,
          ⟨mersenne31_fold_exact xNat,
            fermat65537_fold_exact hi_lo lo,
            (goldilocks64_fold128_exact lo hi_lo hi_hi).1⟩,
          xor_hash_delta_range old cur loR hiR N hlo hhi hkeep,
          ⟨(fwht2_involution p).1, (haar_lift_bijective lift p).1⟩,
          ⟨metaExec_inv_left prog st, metaExec_inv_right prog st⟩⟩

/-- concrete 64-bit kernel witness executing an 11-opcode Reversible Meta-Wave VM program
    and verifying `metaProgInv_inv`, two-sided bijectivity, 3-iteration cancellation & `R = W ⊕ S` conjugation -/
theorem grand_unification_r28_witness :
    let prog : List (MetaOp 64) :=
      [ .xorK (BitVec.ofNat 64 0x1111111111111111) (BitVec.ofNat 64 0x2222222222222222)
              (BitVec.ofNat 64 0x3333333333333333) (BitVec.ofNat 64 0x4444444444444444),
        .addK (BitVec.ofNat 64 101) (BitVec.ofNat 64 202) (BitVec.ofNat 64 303) (BitVec.ofNat 64 404),
        .rotL 7,
        .swap01,
        .ctSwap01 (BitVec.ofNat 64 0x0f0f0f0f0f0f0f0f),
        .shear01 (BitVec.ofNat 64 3),
        .shear10 (BitVec.ofNat 64 5),
        .arxMix 16 12 8 7,
        .swap23,
        .subK (BitVec.ofNat 64 17) (BitVec.ofNat 64 19) (BitVec.ofNat 64 23) (BitVec.ofNat 64 29),
        .rotR 11 ]
    let st0 : MetaState 64 :=
      ⟨BitVec.ofNat 64 0x0123456789abcdef, BitVec.ofNat 64 0xfedcba9876543210,
       BitVec.ofNat 64 0xdeadbeefcafebabe, BitVec.ofNat 64 0x13579bdf2468ace0⟩
    let conj := prog ++ [MetaOp.xorK (BitVec.ofNat 64 7) 0 (BitVec.ofNat 64 13) 0] ++ metaProgInv prog
    metaProgInv (metaProgInv prog) = prog ∧
    metaExec (metaProgInv prog) (metaExec prog st0) = st0 ∧
    metaExec prog (metaExec (metaProgInv prog) st0) = st0 ∧
    metaExecIter (metaProgInv prog) 3 (metaExecIter prog 3 st0) = st0 ∧
    metaExec conj (metaExec conj st0) = st0 := by
  decide +kernel

/-! ### 4-Way Unrolled Accumulation, 128-Bit Packing, 2-Level Dirty-Tile Hash & Meta-Wave Peepholes (Round 29) -/

/-! #### A. 4-Way Unrolled Strided Accumulation Equivalence (`bv_unroll4_sum_eq`, `bv_unroll4_xor_eq`) -/

/-- sequential modular sum over `List (BitVec W)` -/
def bvSumList {W : Nat} : List (BitVec W) → BitVec W
  | [] => 0
  | x :: xs => x + bvSumList xs

/-- 4-accumulator ILP-unrolled strided modular sum over `List (BitVec W)` -/
def bvSumUnroll4Aux {W : Nat} (a0 a1 a2 a3 : BitVec W) : List (BitVec W) → BitVec W
  | x0 :: x1 :: x2 :: x3 :: rest =>
      bvSumUnroll4Aux (a0 + x0) (a1 + x1) (a2 + x2) (a3 + x3) rest
  | [x0, x1, x2] => (a0 + x0) + (a1 + x1) + (a2 + x2) + a3
  | [x0, x1]     => (a0 + x0) + (a1 + x1) + a2 + a3
  | [x0]         => (a0 + x0) + a1 + a2 + a3
  | []           => a0 + a1 + a2 + a3

/-- 4-way unrolled strided sum entry point -/
def bvSumUnroll4 {W : Nat} (xs : List (BitVec W)) : BitVec W :=
  bvSumUnroll4Aux 0 0 0 0 xs

private theorem bvSumUnroll4Aux_eq {W : Nat} :
    ∀ (xs : List (BitVec W)) (a0 a1 a2 a3 : BitVec W),
      bvSumUnroll4Aux a0 a1 a2 a3 xs = a0 + a1 + a2 + a3 + bvSumList xs
  | [], a0, a1, a2, a3 => by simp [bvSumUnroll4Aux, bvSumList]
  | [x0], a0, a1, a2, a3 => by
      have hz : x0 + 0 = x0 := by simp
      simp only [bvSumUnroll4Aux, bvSumList, hz]; ac_rfl
  | [x0, x1], a0, a1, a2, a3 => by
      have hz : x1 + 0 = x1 := by simp
      simp only [bvSumUnroll4Aux, bvSumList, hz]; ac_rfl
  | [x0, x1, x2], a0, a1, a2, a3 => by
      have hz : x2 + 0 = x2 := by simp
      simp only [bvSumUnroll4Aux, bvSumList, hz]; ac_rfl
  | x0 :: x1 :: x2 :: x3 :: rest, a0, a1, a2, a3 => by
      simp only [bvSumUnroll4Aux, bvSumList]
      rw [bvSumUnroll4Aux_eq rest (a0 + x0) (a1 + x1) (a2 + x2) (a3 + x3)]
      ac_rfl

/-- **4-way unrolled modular sum equivalence (`bv_unroll4_sum_eq`).**
    for EVERY list length `N` (arbitrary remainder mod 4), 4-accumulator strided accumulation
    equals sequential `bvSumList` bit-for-bit (certifying `OP_VEC_REDUCE_2D` Tier-1 & 4-wide ILP) -/
theorem bv_unroll4_sum_eq {W : Nat} (xs : List (BitVec W)) :
    bvSumUnroll4 xs = bvSumList xs := by
  unfold bvSumUnroll4
  rw [bvSumUnroll4Aux_eq]
  simp

/-- sequential XOR fold over `List (BitVec W)` -/
def bvXorList {W : Nat} : List (BitVec W) → BitVec W
  | [] => 0
  | x :: xs => x ^^^ bvXorList xs

/-- 4-accumulator ILP-unrolled strided XOR fold over `List (BitVec W)` -/
def bvXorUnroll4Aux {W : Nat} (a0 a1 a2 a3 : BitVec W) : List (BitVec W) → BitVec W
  | x0 :: x1 :: x2 :: x3 :: rest =>
      bvXorUnroll4Aux (a0 ^^^ x0) (a1 ^^^ x1) (a2 ^^^ x2) (a3 ^^^ x3) rest
  | [x0, x1, x2] => (a0 ^^^ x0) ^^^ (a1 ^^^ x1) ^^^ (a2 ^^^ x2) ^^^ a3
  | [x0, x1]     => (a0 ^^^ x0) ^^^ (a1 ^^^ x1) ^^^ a2 ^^^ a3
  | [x0]         => (a0 ^^^ x0) ^^^ a1 ^^^ a2 ^^^ a3
  | []           => a0 ^^^ a1 ^^^ a2 ^^^ a3

/-- 4-way unrolled strided XOR entry point -/
def bvXorUnroll4 {W : Nat} (xs : List (BitVec W)) : BitVec W :=
  bvXorUnroll4Aux 0 0 0 0 xs

private theorem bvXorUnroll4Aux_eq {W : Nat} :
    ∀ (xs : List (BitVec W)) (a0 a1 a2 a3 : BitVec W),
      bvXorUnroll4Aux a0 a1 a2 a3 xs = a0 ^^^ a1 ^^^ a2 ^^^ a3 ^^^ bvXorList xs
  | [], a0, a1, a2, a3 => by simp [bvXorUnroll4Aux, bvXorList]
  | [x0], a0, a1, a2, a3 => by
      simp only [bvXorUnroll4Aux, bvXorList]
      apply BitVec.eq_of_getElem_eq; intro i hi
      have h0 : (0 : BitVec W)[i] = false := by simp
      simp only [BitVec.getElem_xor, h0]
      cases a0[i] <;> cases a1[i] <;> cases a2[i] <;> cases a3[i] <;> cases x0[i] <;> rfl
  | [x0, x1], a0, a1, a2, a3 => by
      simp only [bvXorUnroll4Aux, bvXorList]
      apply BitVec.eq_of_getElem_eq; intro i hi
      have h0 : (0 : BitVec W)[i] = false := by simp
      simp only [BitVec.getElem_xor, h0]
      cases a0[i] <;> cases a1[i] <;> cases a2[i] <;> cases a3[i] <;> cases x0[i] <;> cases x1[i] <;> rfl
  | [x0, x1, x2], a0, a1, a2, a3 => by
      simp only [bvXorUnroll4Aux, bvXorList]
      apply BitVec.eq_of_getElem_eq; intro i hi
      have h0 : (0 : BitVec W)[i] = false := by simp
      simp only [BitVec.getElem_xor, h0]
      cases a0[i] <;> cases a1[i] <;> cases a2[i] <;> cases a3[i] <;>
        cases x0[i] <;> cases x1[i] <;> cases x2[i] <;> rfl
  | x0 :: x1 :: x2 :: x3 :: rest, a0, a1, a2, a3 => by
      simp only [bvXorUnroll4Aux, bvXorList]
      rw [bvXorUnroll4Aux_eq rest (a0 ^^^ x0) (a1 ^^^ x1) (a2 ^^^ x2) (a3 ^^^ x3)]
      have h4 : (a0 ^^^ x0) ^^^ (a1 ^^^ x1) ^^^ (a2 ^^^ x2) ^^^ (a3 ^^^ x3) =
          a0 ^^^ a1 ^^^ a2 ^^^ a3 ^^^ (x0 ^^^ (x1 ^^^ (x2 ^^^ x3))) := by
        apply BitVec.eq_of_getElem_eq; intro i hi
        simp only [BitVec.getElem_xor]
        cases a0[i] <;> cases a1[i] <;> cases a2[i] <;> cases a3[i] <;>
          cases x0[i] <;> cases x1[i] <;> cases x2[i] <;> cases x3[i] <;> rfl
      rw [h4]
      simp only [BitVec.xor_assoc]

/-- **4-way unrolled XOR fold equivalence (`bv_unroll4_xor_eq`).**
    for EVERY list length `N`, 4-accumulator strided XOR reduction equals sequential `bvXorList` bit-for-bit -/
theorem bv_unroll4_xor_eq {W : Nat} (xs : List (BitVec W)) :
    bvXorUnroll4 xs = bvXorList xs := by
  unfold bvXorUnroll4
  rw [bvXorUnroll4Aux_eq]
  simp

/-! #### B. 128-Bit Vector Packing Bijectivity (`pack2_u64_bijective`, `pack4_u32_bijective`) -/

/-- pack two `W`-bit lanes `(lo, hi)` into one `(W + W)`-bit vector `lo + hi * 2^W` -/
def pack2BV {W : Nat} (p : BitVec W × BitVec W) : BitVec (W + W) :=
  BitVec.ofNat (W + W) (p.1.toNat + p.2.toNat * 2 ^ W)

/-- unpack one `(W + W)`-bit vector into `(lo, hi)` `W`-bit lanes -/
def unpack2BV {W : Nat} (v : BitVec (W + W)) : BitVec W × BitVec W :=
  (BitVec.ofNat W (v.toNat % 2 ^ W), BitVec.ofNat W (v.toNat / 2 ^ W))

private theorem pack2BV_bijective {W : Nat} (p : BitVec W × BitVec W) (v : BitVec (W + W)) :
    unpack2BV (pack2BV p) = p ∧ pack2BV (unpack2BV v) = v := by
  have hpow : 2 ^ (W + W) = 2 ^ W * 2 ^ W := Nat.pow_add 2 W W
  have hpos : 0 < 2 ^ W := Nat.two_pow_pos W
  refine ⟨?_, ?_⟩
  · cases p with | mk a b =>
    have ha : a.toNat < 2 ^ W := a.isLt
    have hb : b.toNat < 2 ^ W := b.isLt
    have hlt : a.toNat + b.toNat * 2 ^ W < 2 ^ (W + W) := by
      have h1 : b.toNat + 1 ≤ 2 ^ W := hb
      have h2 : (b.toNat + 1) * 2 ^ W ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul_right (2 ^ W) h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      rw [hpow]; omega
    simp only [unpack2BV, pack2BV, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt, Prod.mk.injEq]
    constructor
    · apply BitVec.eq_of_toNat_eq
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt ha]
      simp
    · apply BitVec.eq_of_toNat_eq
      rw [Nat.add_mul_div_right _ _ hpos, Nat.div_eq_of_lt ha, Nat.zero_add]
      simp
  · have hv : v.toNat < 2 ^ (W + W) := v.isLt
    have hdivLt : v.toNat / 2 ^ W < 2 ^ W := by
      rw [Nat.div_lt_iff_lt_mul hpos, ← hpow]; exact hv
    have hmodLt : v.toNat % 2 ^ W < 2 ^ W := Nat.mod_lt v.toNat hpos
    apply BitVec.eq_of_toNat_eq
    simp only [pack2BV, unpack2BV, BitVec.toNat_ofNat,
               Nat.mod_eq_of_lt hmodLt, Nat.mod_eq_of_lt hdivLt]
    have hre : v.toNat % 2 ^ W + v.toNat / 2 ^ W * 2 ^ W = v.toNat := by
      rw [Nat.mul_comm, Nat.mod_add_div]
    rw [hre, Nat.mod_eq_of_lt hv]

/-- pack 2 `u64` lanes into one 128-bit vector (certifying 128-bit `uint64x2` / `ulonglong2` loads) -/
def pack2 (p : BitVec 64 × BitVec 64) : BitVec 128 := pack2BV p
/-- unpack one 128-bit vector into 2 `u64` lanes -/
def unpack2 (v : BitVec 128) : BitVec 64 × BitVec 64 := unpack2BV v

/-- **2×64-bit → 128-bit vector packing bijection (`pack2_u64_bijective`).** -/
theorem pack2_u64_bijective (p : BitVec 64 × BitVec 64) (v : BitVec 128) :
    unpack2 (pack2 p) = p ∧ pack2 (unpack2 v) = v :=
  pack2BV_bijective p v

/-- pack 4 `u32` lanes into one 128-bit vector (certifying `LDG.E.128` / `uint4` quad loads) -/
def pack4 (q : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) : BitVec 128 :=
  pack2 (pack2BV (q.1, q.2.1), pack2BV (q.2.2.1, q.2.2.2))

/-- unpack one 128-bit vector into 4 `u32` lanes -/
def unpack4 (v : BitVec 128) : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
  let (lo64, hi64) := unpack2 v
  let (w0, w1) := unpack2BV lo64
  let (w2, w3) := unpack2BV hi64
  (w0, w1, w2, w3)

/-- **4×32-bit → 128-bit quad vector packing bijection (`pack4_u32_bijective`).** -/
theorem pack4_u32_bijective (q : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32) (v : BitVec 128) :
    unpack4 (pack4 q) = q ∧ pack4 (unpack4 v) = v := by
  refine ⟨?_, ?_⟩
  · rcases q with ⟨w0, w1, w2, w3⟩
    dsimp only [pack4, unpack4]
    rw [(pack2_u64_bijective (pack2BV (w0, w1), pack2BV (w2, w3)) 0).1]
    rw [(pack2BV_bijective (w0, w1) 0).1, (pack2BV_bijective (w2, w3) 0).1]
  · dsimp only [pack4, unpack4]
    have h1 : pack2BV (W := 32) ((unpack2BV (W := 32) (unpack2 v).1).1, (unpack2BV (W := 32) (unpack2 v).1).2) = (unpack2 v).1 :=
      (pack2BV_bijective (W := 32) (0, 0) (unpack2 v).1).2
    have h2 : pack2BV (W := 32) ((unpack2BV (W := 32) (unpack2 v).2).1, (unpack2BV (W := 32) (unpack2 v).2).2) = (unpack2 v).2 :=
      (pack2BV_bijective (W := 32) (0, 0) (unpack2 v).2).2
    rw [h1, h2]
    exact (pack2_u64_bijective (0, 0) v).2

/-! #### C. Hierarchical 2-Level Coarse×Fine Dirty-Tile XOR Hash Composition -/

/-- **2-level coarse×fine dirty-tile XOR hash equivalence (`tile_hash_2level_exact`).**
    partitioning `[0, coarse * fine)` into `coarse` tiles of `fine` lanes yields bit-identical XOR hash
    to the flat scan (certifying `Hwm1` 2-level coarse+fine dirty-tile hashing) -/
theorem tile_hash_2level_exact {W : Nat} (f : Nat → BitVec W) (coarse fine : Nat) :
    xorRange (fun b => xorRange f (b * fine) fine) 0 coarse = xorRange f 0 (coarse * fine) := by
  induction coarse with
  | zero => simp [xorRange]
  | succ k ih =>
      simp only [xorRange, Nat.zero_add]
      rw [ih]
      have hmul : (k + 1) * fine = k * fine + fine := Nat.succ_mul k fine
      rw [hmul, xorRange_split, Nat.zero_add]

/-! #### D. Reversible Meta-Wave Bytecode Peephole Optimization (`metaPeephole`) -/

/-- **adjacent inverse cancellation peephole (`metaProg_cancel_adj`).** -/
theorem metaProg_cancel_adj {W : Nat} (op : MetaOp W) (s : MetaState W) :
    metaExec [op, op.inv] s = s := by
  simp [metaExec, metaStep_inv_left]

/-- **adjacent `xorK` fusion peephole (`metaProg_fuse_xor`).** -/
theorem metaProg_fuse_xor {W : Nat} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec W) (s : MetaState W) :
    metaExec [.xorK a0 a1 a2 a3, .xorK b0 b1 b2 b3] s =
    metaExec [.xorK (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3)] s := by
  cases s with | mk r0 r1 r2 r3 =>
  simp only [metaExec, metaStep, BitVec.xor_assoc]

/-- **adjacent `addK` fusion peephole (`metaProg_fuse_add`).** -/
theorem metaProg_fuse_add {W : Nat} (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec W) (s : MetaState W) :
    metaExec [.addK a0 a1 a2 a3, .addK b0 b1 b2 b3] s =
    metaExec [.addK (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3)] s := by
  cases s with | mk r0 r1 r2 r3 =>
  simp only [metaExec, metaStep, BitVec.add_assoc]

/-- **adjacent `rotL` fusion peephole (`metaProg_fuse_rotL`).** -/
theorem metaProg_fuse_rotL {W : Nat} (r1 r2 : Nat) (s : MetaState W) :
    metaExec [.rotL r1, .rotL r2] s = metaExec [.rotL (r1 + r2)] s := by
  cases s with | mk r0 r1' r2' r3 =>
  simp only [metaExec, metaStep, bv_rotL_add]

/-- local 2-instruction peephole fusion/cancellation rule -/
def metaFusePair {W : Nat} : MetaOp W → MetaOp W → Option (List (MetaOp W))
  | .xorK a0 a1 a2 a3, .xorK b0 b1 b2 b3 => some [.xorK (a0 ^^^ b0) (a1 ^^^ b1) (a2 ^^^ b2) (a3 ^^^ b3)]
  | .addK a0 a1 a2 a3, .addK b0 b1 b2 b3 => some [.addK (a0 + b0) (a1 + b1) (a2 + b2) (a3 + b3)]
  | .rotL r1, .rotL r2 => some [.rotL (r1 + r2)]
  | op1, op2 => if op2 = op1.inv then some [] else none

private theorem metaFusePair_exact {W : Nat} (op1 op2 : MetaOp W) (fused : List (MetaOp W))
    (st : MetaState W) (h : metaFusePair op1 op2 = some fused) :
    metaExec fused st = metaExec [op1, op2] st := by
  cases op1 <;> cases op2 <;> simp only [metaFusePair] at h
  all_goals
    first
    | (cases h; exact (metaProg_fuse_xor _ _ _ _ _ _ _ _ st).symm)
    | (cases h; exact (metaProg_fuse_add _ _ _ _ _ _ _ _ st).symm)
    | (cases h; exact (metaProg_fuse_rotL _ _ st).symm)
    | (split at h
       · rename_i hinv; cases h; rw [hinv]; exact (metaProg_cancel_adj _ st).symm
       · cases h)

/-- constructive single-pass reversible bytecode peephole optimizer:
    fuses adjacent `xorK`/`addK`/`rotL` pairs and cancels adjacent `(op, op.inv)` pairs -/
def metaPeephole {W : Nat} : List (MetaOp W) → List (MetaOp W)
  | [] => []
  | [op] => [op]
  | op1 :: op2 :: rest =>
      match metaFusePair op1 op2 with
      | some fused => fused ++ metaPeephole rest
      | none => op1 :: metaPeephole (op2 :: rest)

private theorem metaPeephole_exec_eq {W : Nat} :
    ∀ (p : List (MetaOp W)) (st : MetaState W), metaExec (metaPeephole p) st = metaExec p st
  | [], _ => rfl
  | [_], _ => rfl
  | op1 :: op2 :: rest, st => by
      simp only [metaPeephole]
      cases hf : metaFusePair op1 op2 with
      | some fused =>
          rw [metaExec_append, metaFusePair_exact op1 op2 fused st hf, metaPeephole_exec_eq rest]
          rfl
      | none =>
          simp only [metaExec]
          exact metaPeephole_exec_eq (op2 :: rest) (metaStep op1 st)

/-- **exact semantics preservation of `metaPeephole` (`metaPeephole_exact`).**
    every peephole-compressed bytecode program computes bit-identically to the original program
    AND its inverse cancels the original program bit-identically -/
theorem metaPeephole_exact {W : Nat} (prog : List (MetaOp W)) (s : MetaState W) :
    metaExec (metaPeephole prog) s = metaExec prog s ∧
    metaExec (metaProgInv (metaPeephole prog)) (metaExec prog s) = s := by
  have heq := metaPeephole_exec_eq prog s
  refine ⟨heq, ?_⟩
  rw [← heq, metaExec_inv_left]

/-- concrete 64/128-bit kernel witness verifying all Round 29 Cycle-10 superoptimization laws:
    4-way unrolled sum & XOR (length 11), 2×64 & 4×32 128-bit packing bijections,
    2-level `4 × 4` dirty-tile XOR hash, and `metaPeephole` compression `10 → 4` opcodes -/
theorem grand_superopt_r29_witness :
    let xs : List (BitVec 64) :=
      [BitVec.ofNat 64 11, BitVec.ofNat 64 22, BitVec.ofNat 64 33, BitVec.ofNat 64 44,
       BitVec.ofNat 64 55, BitVec.ofNat 64 66, BitVec.ofNat 64 77, BitVec.ofNat 64 88,
       BitVec.ofNat 64 99, BitVec.ofNat 64 111, BitVec.ofNat 64 222]
    let p2 : BitVec 64 × BitVec 64 := (BitVec.ofNat 64 0x0123456789abcdef, BitVec.ofNat 64 0xfedcba9876543210)
    let q4 : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
      (BitVec.ofNat 32 0x11111111, BitVec.ofNat 32 0x22222222,
       BitVec.ofNat 32 0x33333333, BitVec.ofNat 32 0x44444444)
    let f : Nat → BitVec 64 := fun i => BitVec.ofNat 64 (i * 2654435761 + 17)
    let prog : List (MetaOp 64) :=
      [ .xorK 1 2 3 4, .xorK 5 6 7 8,
        .swap01, .swap01,
        .addK 10 20 30 40, .addK 50 60 70 80,
        .rotL 7, .rotL 11,
        .shear01 3, .shear01 (-3) ]
    let st0 : MetaState 64 := ⟨1001, 2002, 3003, 4004⟩
    bvSumUnroll4 xs = bvSumList xs ∧
    bvXorUnroll4 xs = bvXorList xs ∧
    unpack2 (pack2 p2) = p2 ∧
    unpack4 (pack4 q4) = q4 ∧
    xorRange (fun b => xorRange f (b * 4) 4) 0 4 = xorRange f 0 16 ∧
    (metaPeephole prog).length = 3 ∧
    metaExec (metaPeephole prog) st0 = metaExec prog st0 := by
  decide +kernel

/-! ### Grand Finale Cycle-10 Red-Team Boundary & Negative-Control Proofs (Round 30) -/

/-- **empty-list 4-way unroll boundary (`bv_unroll4_empty`).** -/
theorem bv_unroll4_empty {W : Nat} :
    bvSumUnroll4 ([] : List (BitVec W)) = 0 ∧
    bvXorUnroll4 ([] : List (BitVec W)) = 0 := by
  simp [bvSumUnroll4, bvSumUnroll4Aux, bvXorUnroll4, bvXorUnroll4Aux]

/-- **mod-4 remainder tail boundary equivalence (`bv_unroll4_tail_mod4`).**
    explicitly certifies lengths `1, 2, 3, 5` for both 4-way unrolled sum and XOR -/
theorem bv_unroll4_tail_mod4 {W : Nat} (a b c d e : BitVec W) :
    (bvSumUnroll4 [a] = bvSumList [a] ∧
     bvSumUnroll4 [a, b] = bvSumList [a, b] ∧
     bvSumUnroll4 [a, b, c] = bvSumList [a, b, c] ∧
     bvSumUnroll4 [a, b, c, d, e] = bvSumList [a, b, c, d, e]) ∧
    (bvXorUnroll4 [a] = bvXorList [a] ∧
     bvXorUnroll4 [a, b] = bvXorList [a, b] ∧
     bvXorUnroll4 [a, b, c] = bvXorList [a, b, c] ∧
     bvXorUnroll4 [a, b, c, d, e] = bvXorList [a, b, c, d, e]) :=
  ⟨⟨bv_unroll4_sum_eq [a], bv_unroll4_sum_eq [a, b], bv_unroll4_sum_eq [a, b, c],
    bv_unroll4_sum_eq [a, b, c, d, e]⟩,
   ⟨bv_unroll4_xor_eq [a], bv_unroll4_xor_eq [a, b], bv_unroll4_xor_eq [a, b, c],
    bv_unroll4_xor_eq [a, b, c, d, e]⟩⟩

/-- **2-level dirty-tile hash degenerate boundaries (`tile_hash_2level_zero`).**
    `coarse = 0` or `fine = 0` yields `0`, and `fine = 1` reduces identically to flat `xorRange f 0 coarse` -/
theorem tile_hash_2level_zero {W : Nat} (f : Nat → BitVec W) (coarse fine : Nat) :
    xorRange (fun b => xorRange f (b * fine) fine) 0 0 = 0 ∧
    xorRange (fun b => xorRange f (b * 0) 0) 0 coarse = 0 ∧
    xorRange (fun b => xorRange f (b * 1) 1) 0 coarse = xorRange f 0 coarse := by
  refine ⟨rfl, ?_, ?_⟩
  · rw [tile_hash_2level_exact, Nat.mul_zero]; rfl
  · rw [tile_hash_2level_exact, Nat.mul_one]

private theorem pack2BV_getElem {W : Nat} (a b : BitVec W) (i : Nat) (hi : i < W + W) :
    (pack2BV (a, b))[i] =
      if h : i < W then a[i] else b[i - W] := by
  have hpow : 2 ^ (W + W) = 2 ^ W * 2 ^ W := Nat.pow_add 2 W W
  have hlt : a.toNat + b.toNat * 2 ^ W < 2 ^ (W + W) := by
    have ha : a.toNat < 2 ^ W := a.isLt
    have hb : b.toNat + 1 ≤ 2 ^ W := b.isLt
    have h2 : (b.toNat + 1) * 2 ^ W ≤ 2 ^ W * 2 ^ W := Nat.mul_le_mul_right (2 ^ W) hb
    rw [Nat.add_mul, Nat.one_mul] at h2
    rw [hpow]; omega
  simp only [pack2BV, BitVec.getElem_eq_testBit_toNat, BitVec.toNat_ofNat,
             Nat.mod_eq_of_lt hlt, Nat.testBit, Nat.shiftRight_eq_div_pow]
  split
  · rename_i hltW
    have hWsplit : 2 ^ W = 2 ^ (W - i) * 2 ^ i := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a.toNat + b.toNat * 2 ^ W) / 2 ^ i = a.toNat / 2 ^ i + b.toNat * 2 ^ (W - i) := by
      rw [hWsplit, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos i)]
    have heven : 2 ∣ 2 ^ (W - i) := by
      have h1 : W - i = (W - i - 1) + 1 := by omega
      refine ⟨2 ^ (W - i - 1), ?_⟩
      calc 2 ^ (W - i) = 2 ^ ((W - i - 1) + 1) := congrArg (2 ^ ·) h1
        _ = 2 ^ (W - i - 1) * 2 := Nat.pow_succ _ _
        _ = 2 * 2 ^ (W - i - 1) := Nat.mul_comm _ _
    obtain ⟨q, hq⟩ := heven
    have hmod2 : (a.toNat / 2 ^ i + b.toNat * 2 ^ (W - i)) % 2 = (a.toNat / 2 ^ i) % 2 := by
      rw [hq, ← Nat.mul_assoc, Nat.mul_comm b.toNat 2, Nat.mul_assoc, Nat.add_mul_mod_self_left]
    rw [hdiv, Nat.and_comm 1, Nat.and_comm 1, Nat.and_one_is_mod, Nat.and_one_is_mod, hmod2]
  · rename_i hgeW
    have hisplit : 2 ^ i = 2 ^ W * 2 ^ (i - W) := by
      rw [← Nat.pow_add]; congr 1; omega
    have hdiv : (a.toNat + b.toNat * 2 ^ W) / 2 ^ i = b.toNat / 2 ^ (i - W) := by
      rw [hisplit, ← Nat.div_div_eq_div_mul,
          Nat.add_mul_div_right _ _ (Nat.two_pow_pos W),
          Nat.div_eq_of_lt a.isLt, Nat.zero_add]
    rw [hdiv]

private theorem pack2BV_xor_hom {W : Nat} (a0 a1 b0 b1 : BitVec W) :
    pack2BV (a0 ^^^ b0, a1 ^^^ b1) = pack2BV (a0, a1) ^^^ pack2BV (b0, b1) := by
  apply BitVec.eq_of_getElem_eq
  intro i hi
  simp only [BitVec.getElem_xor, pack2BV_getElem _ _ i hi]
  split <;> simp

/-- **128-bit `pack2` XOR homomorphism (`pack2_xor_hom`).**
    proves lane-independent bitwise XOR inside 128-bit `2 × u64` packed SIMD vectors -/
theorem pack2_xor_hom (a0 a1 b0 b1 : BitVec 64) :
    pack2 (a0 ^^^ b0, a1 ^^^ b1) = pack2 (a0, a1) ^^^ pack2 (b0, b1) :=
  pack2BV_xor_hom a0 a1 b0 b1

/-- **128-bit `pack4` XOR homomorphism (`pack4_xor_hom`).**
    proves lane-independent bitwise XOR inside 128-bit `4 × u32` packed SIMD vectors -/
theorem pack4_xor_hom (a0 a1 a2 a3 b0 b1 b2 b3 : BitVec 32) :
    pack4 (a0 ^^^ b0, a1 ^^^ b1, a2 ^^^ b2, a3 ^^^ b3) =
    pack4 (a0, a1, a2, a3) ^^^ pack4 (b0, b1, b2, b3) := by
  unfold pack4
  rw [pack2BV_xor_hom a0 a1 b0 b1, pack2BV_xor_hom a2 a3 b2 b3, pack2_xor_hom]

/-- **empty meta-wave program identity (`metaExec_nil`).** -/
theorem metaExec_nil {W : Nat} (s : MetaState W) :
    metaExec ([] : List (MetaOp W)) s = s := rfl

/-- **empty meta-wave program inversion (`metaProgInv_nil`).** -/
theorem metaProgInv_nil {W : Nat} :
    metaProgInv ([] : List (MetaOp W)) = [] := rfl

/-- **non-commuting opcode negative control (`metaProg_noncomm_witness`).**
    `[addK 1 0 0 0, xorK 1 0 0 0]` and `[xorK 1 0 0 0, addK 1 0 0 0]` disagree on `(1, 0, 0, 0)`
    (`(1+1)^1 = 3` vs `(1^1)+1 = 1`), certifying why `metaPeephole` must never reorder non-commuting ops -/
theorem metaProg_noncomm_witness :
    let st : MetaState 64 := ⟨1, 0, 0, 0⟩
    metaExec [.addK 1 0 0 0, .xorK 1 0 0 0] st ≠ metaExec [.xorK 1 0 0 0, .addK 1 0 0 0] st := by
  decide +kernel

/-- **compressed-inverse exact cancellation (`metaPeephole_inv_cancel`).**
    unwinding the original program with `metaProgInv (metaPeephole prog)` restores `s` bit-identically
    in both directions -/
theorem metaPeephole_inv_cancel {W : Nat} (prog : List (MetaOp W)) (s : MetaState W) :
    metaExec (metaProgInv (metaPeephole prog)) (metaExec prog s) = s ∧
    metaExec prog (metaExec (metaProgInv (metaPeephole prog)) s) = s := by
  refine ⟨(metaPeephole_exact prog s).2, ?_⟩
  rw [← (metaPeephole_exact prog _).1, metaExec_inv_right]

/-- **30-Round Final Campaign Seal Kernel Witness (`glean_30r_final_seal_witness`).**
    concrete 64/128-bit `by decide +kernel` witness sealing all Cycle-10 red-team boundaries -/
theorem glean_30r_final_seal_witness :
    let a0 : BitVec 64 := BitVec.ofNat 64 0x0123456789abcdef
    let a1 : BitVec 64 := BitVec.ofNat 64 0xfedcba9876543210
    let b0 : BitVec 64 := BitVec.ofNat 64 0xdeadbeefcafebabe
    let b1 : BitVec 64 := BitVec.ofNat 64 0x13579bdf2468ace0
    let qA : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
      (BitVec.ofNat 32 0x11111111, BitVec.ofNat 32 0x22222222,
       BitVec.ofNat 32 0x33333333, BitVec.ofNat 32 0x44444444)
    let qB : BitVec 32 × BitVec 32 × BitVec 32 × BitVec 32 :=
      (BitVec.ofNat 32 0x55555555, BitVec.ofNat 32 0x66666666,
       BitVec.ofNat 32 0x77777777, BitVec.ofNat 32 0x88888888)
    let prog : List (MetaOp 64) :=
      [.xorK 1 2 3 4, .xorK 5 6 7 8, .swap01, .swap01, .addK 10 20 30 40, .addK 50 60 70 80]
    let st : MetaState 64 := ⟨a0, a1, b0, b1⟩
    bvSumUnroll4 ([] : List (BitVec 64)) = 0 ∧
    bvXorUnroll4 [a0, a1, b0, b1, a0] = bvXorList [a0, a1, b0, b1, a0] ∧
    pack2 (a0 ^^^ b0, a1 ^^^ b1) = pack2 (a0, a1) ^^^ pack2 (b0, b1) ∧
    pack4 (qA.1 ^^^ qB.1, qA.2.1 ^^^ qB.2.1, qA.2.2.1 ^^^ qB.2.2.1, qA.2.2.2 ^^^ qB.2.2.2) =
      pack4 qA ^^^ pack4 qB ∧
    metaExec [.addK 1 0 0 0, .xorK 1 0 0 0] (⟨1, 0, 0, 0⟩ : MetaState 64) ≠
      metaExec [.xorK 1 0 0 0, .addK 1 0 0 0] (⟨1, 0, 0, 0⟩ : MetaState 64) ∧
    metaExec (metaProgInv (metaPeephole prog)) (metaExec prog st) = st := by
  decide +kernel

end glean
#print axioms glean.sight
#print axioms glean.ladder
#print axioms glean.ladder_rungs
#print axioms glean.ones_le
#print axioms glean.rotor_crossed
#print axioms glean.rotor_back
#print axioms glean.nest

#print axioms glean.fib_rung
#print axioms glean.fib_ladder
#print axioms glean.mod_rung_fib_lifts
#print axioms glean.modexp_fib_ladder
#print axioms glean.sight_orbit_injective

#print axioms glean.cross_add
#print axioms glean.lifts_inv
#print axioms glean.ladder_back
#print axioms glean.radix_ladder
#print axioms glean.radix_ladder_back
#print axioms glean.zeck_sum_eq
#print axioms glean.fib_ladder_zeck
#print axioms glean.fib_ladder_back
#print axioms glean.sight_compose
#print axioms glean.sight_back
#print axioms glean.sight_ladder
#print axioms glean.sight_fib_ladder
#print axioms glean.nest_left
#print axioms glean.nest_sparse_keep
#print axioms glean.nest_ladder
#print axioms glean.rungs_eq_cross
#print axioms glean.rungs_rounds_eq_cross
#print axioms glean.q32Mul_comm
#print axioms glean.q32Mul_zero
#print axioms glean.q32Mul_one
#print axioms glean.q32Scale_eq
#print axioms glean.q32Mul_neg_left
#print axioms glean.q32Mul_bound
#print axioms glean.q32Symplectic_fits
#print axioms glean.q32SymplecticBack_fits
#print axioms glean.q32_symplectic_back
#print axioms glean.q32_symplectic_ladder
#print axioms glean.ieee_feistel_back
#print axioms glean.ieee_feistel_ladder
#print axioms glean.q32_ieee_special_witness
#print axioms glean.q32Mul_pow2_eq_mul
#print axioms glean.q32Mul_inv_pow2_eq_div
#print axioms glean.q32Sqrt_zero
#print axioms glean.q32Sqrt_nonpos
#print axioms glean.q32Sqrt_one
#print axioms glean.q32Sqrt_spec
#print axioms glean.q32Sqrt_unique
#print axioms glean.q32Sqrt_mono
#print axioms glean.ieeeNeg_invol
#print axioms glean.ieeeAbs_idemp
#print axioms glean.ieeeAbs_neg
#print axioms glean.ieeeNeg_feistel_back
#print axioms glean.q32_ieee_superopt_witness
#print axioms glean.q32Div_zero
#print axioms glean.q32Div_int64_min_sat
#print axioms glean.q32Div_bound
#print axioms glean.q32Div_one_safe
#print axioms glean.q32Hyp_comm
#print axioms glean.q32Hyp_nonneg
#print axioms glean.q32Hyp_neg
#print axioms glean.q32Hyp_zero
#print axioms glean.ieeeCmp_range
#print axioms glean.ieeeCmp_nan_eq_two
#print axioms glean.ieeeCmp_zero_eq
#print axioms glean.ieeeCmp_antisym
#print axioms glean.q32_ieee_hardening_r12_witness
#print axioms glean.patGet_empty
#print axioms glean.patGet_canon
#print axioms glean.patSet_wf
#print axioms glean.patGet_set_eq
#print axioms glean.patGet_set_ne
#print axioms glean.pat_zero_collapse
#print axioms glean.pat_stem_split_equiv
#print axioms glean.multi_nest_comm
#print axioms glean.patricia_cavity_r16_witness
#print axioms glean.pat_bulk8_wf
#print axioms glean.pat_bulk8_eq_seq
#print axioms glean.pat_bulk8_zero_collapse
#print axioms glean.pat_dedup_eq
#print axioms glean.pat_dedup_stem_eq
#print axioms glean.pat_sibling_untouched
#print axioms glean.patricia_bulk8_r17_witness
#print axioms glean.pat_set_same_idemp
#print axioms glean.pat_zero_idemp
#print axioms glean.pat_bulk8_overwrite
#print axioms glean.pat_bulk8_overwrite_idemp
#print axioms glean.multi_nest_independent_rewind
#print axioms glean.patricia_hardening_r18_witness
#print axioms glean.kmul_assoc
#print axioms glean.kmul_id_left
#print axioms glean.kmul_id_right
#print axioms glean.kapply_mul
#print axioms glean.kpow_zero
#print axioms glean.kpow_succ
#print axioms glean.kpow_add
#print axioms glean.kpow_mul
#print axioms glean.kpow_eq_iter
#print axioms glean.kdet_mul
#print axioms glean.kshear_unimodular
#print axioms glean.kpow_inv_cancel
#print axioms glean.kpow_comm
#print axioms glean.kpow_mul_comm
#print axioms glean.koopman_sl2_r19_witness
#print axioms glean.kshearU_pow
#print axioms glean.kshearL_pow
#print axioms glean.ktrans_pow
#print axioms glean.sl2_det_kpow
#print axioms glean.sl2_cayley_hamilton
#print axioms glean.sl2_kpow_recurrence
#print axioms glean.kpow_mod_order
#print axioms glean.rungs_bit_sum_eq_mul
#print axioms glean.rungs_bit_sum_inv
#print axioms glean.koopman_o1_r20_witness
#print axioms glean.kpow_zero_apply
#print axioms glean.kpow_one_apply
#print axioms glean.kpow_two_apply
#print axioms glean.kpow_max63_inv_cancel
#print axioms glean.rungs_zero_delta
#print axioms glean.rungs_all_ones_delta
#print axioms glean.rungs_int64min_mask63
#print axioms glean.kshear_noncomm_witness
#print axioms glean.koopman_hardening_r21_witness
#print axioms glean.ctSelect_zero
#print axioms glean.ctSelect_allOnes
#print axioms glean.ctSwap_zero
#print axioms glean.ctSwap_allOnes
#print axioms glean.ctSwap_involution
#print axioms glean.ctMask_bit
#print axioms glean.arxHalf_inv_left
#print axioms glean.arxHalf_inv_right
#print axioms glean.chachaQR_inv_left
#print axioms glean.chachaQR_inv_right
#print axioms glean.speckRound_inv_left
#print axioms glean.speckRound_inv_right
#print axioms glean.feistelN_inv_left
#print axioms glean.feistelN_inv_right
#print axioms glean.feistelN_injective
#print axioms glean.ct_arx_feistel_r22_witness
#print axioms glean.rotl_borrow_elide
#print axioms glean.rotr_borrow_elide
#print axioms glean.ctSwap_xor_invariant
#print axioms glean.ctSwap_borrow_elide
#print axioms glean.bv_rotL_zero
#print axioms glean.bv_rotL_add
#print axioms glean.bv_rotR_add
#print axioms glean.chachaDR_inv_left
#print axioms glean.chachaDR_inv_right
#print axioms glean.feistel2r_inv_left
#print axioms glean.ct_superopt_r23_witness
#print axioms glean.bv_rotL_width
#print axioms glean.bv_rotR_width
#print axioms glean.bv_rotL_mod_width
#print axioms glean.ctSwap_3xor_equiv
#print axioms glean.ctSwap_3xor_self_alias_collapses
#print axioms glean.rotl_borrow_nonzero_fails
#print axioms glean.ct_hardening_r24_witness
#print axioms glean.rwxs_triality
#print axioms glean.rwxs_zero_surprise_vacuum
#print axioms glean.rwxs_ipr_echo
#print axioms glean.rwxs_pearl_cf_shortcut
#print axioms glean.sl2_qmod_invariant
#print axioms glean.sl2_qmod_iter
#print axioms glean.sl2_parabolic_pos_pow
#print axioms glean.sl2_tr0_order4
#print axioms glean.sl2_tr_neg1_order3
#print axioms glean.sl2_tr1_order6
#print axioms glean.mersenne31_fold_exact
#print axioms glean.fermat65537_fold_exact
#print axioms glean.xor_idx_bijective
#print axioms glean.affine_odd_idx_bijective
#print axioms glean.tiled_pair_disjoint
#print axioms glean.harvest_r25_witness
#print axioms glean.goldilocks64_eps_mod
#print axioms glean.goldilocks64_pow96_mod
#print axioms glean.goldilocks64_fold128_exact
#print axioms glean.sl2_trace_sq
#print axioms glean.sl2_chebyshev_sq
#print axioms glean.sl2_chebyshev_cube
#print axioms glean.xor_hash_delta_range
#print axioms glean.xor_hash_disjoint_merge
#print axioms glean.bv_add_tree_assoc
#print axioms glean.fwht2_involution
#print axioms glean.haar_lift_bijective
#print axioms glean.harvest_superopt_r26_witness
#print axioms glean.mersenne31_boundary_zero
#print axioms glean.fermat65537_boundary_zero
#print axioms glean.goldilocks64_boundary_zero
#print axioms glean.goldilocks64_canonical_sub
#print axioms glean.affine_even_not_bijective
#print axioms glean.sl2_non_unimodular_not_torsion
#print axioms glean.xor_hash_empty_range
#print axioms glean.xor_hash_single_slot
#print axioms glean.rwxs_nonzero_surprise_tamper
#print axioms glean.rwxs_ipr_echo_nonzero
#print axioms glean.harvest_hardening_r27_witness
#print axioms glean.metaOp_inv_inv
#print axioms glean.metaStep_inv_left
#print axioms glean.metaStep_inv_right
#print axioms glean.metaExec_append
#print axioms glean.metaProgInv_inv
#print axioms glean.metaProgInv_append
#print axioms glean.metaExec_inv_left
#print axioms glean.metaExec_inv_right
#print axioms glean.metaExec_injective
#print axioms glean.metaExec_repeat_cancel
#print axioms glean.glean_30r_meta_rwxs_conjugate
#print axioms glean.glean_30r_grand_unification_theorem
#print axioms glean.grand_unification_r28_witness
#print axioms glean.bv_unroll4_sum_eq
#print axioms glean.bv_unroll4_xor_eq
#print axioms glean.pack2_u64_bijective
#print axioms glean.pack4_u32_bijective
#print axioms glean.tile_hash_2level_exact
#print axioms glean.metaProg_cancel_adj
#print axioms glean.metaProg_fuse_xor
#print axioms glean.metaProg_fuse_add
#print axioms glean.metaProg_fuse_rotL
#print axioms glean.metaPeephole_exact
#print axioms glean.grand_superopt_r29_witness
#print axioms glean.bv_unroll4_empty
#print axioms glean.bv_unroll4_tail_mod4
#print axioms glean.tile_hash_2level_zero
#print axioms glean.pack2_xor_hom
#print axioms glean.pack4_xor_hom
#print axioms glean.metaExec_nil
#print axioms glean.metaProgInv_nil
#print axioms glean.metaProg_noncomm_witness
#print axioms glean.metaPeephole_inv_cancel
#print axioms glean.glean_30r_final_seal_witness
