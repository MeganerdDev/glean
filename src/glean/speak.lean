import Lean.Elab.Command
import Lean.Meta.Eval
import glean.protocol
import glean.opt

/-!
# how a step is written, and how it is said in c

`world` names the registers a law is about, the tables it finds and the looks it may ask. `law` writes a law, once and forward. a
law that would lose anything is refused where it stands, in words. what is not refused is a theorem, and it is printed as c for the
way out and for the way back.
-/

namespace glean

/-! ### the world -/

structure Table where
  name : String
  index : List String
  place : String
  all : String                                         -- the whole of it, for the count of what a look saw
deriving Repr, Inhabited
structure Look where
  name : String
  index : List String
  call : String
  reads : List String
  makes : List String
deriving Repr, Inhabited
/-- what is worked out from numbers alone: it holds nothing, so it loses nothing, and it is written here like everything else -/
structure Fn where
  name : String
  args : List String
  body : Ex
deriving Repr, Inhabited
structure Place where
  name : String
  regs : Layout                                          -- with the sizes, where glean lays the memory out
  tables : List Table
  looks : List Look
  fns : List Fn
  closed : Bool                                        -- all of it is written here: no table, no look, no place and no call that glean did not print
  nested : Bool := false                                 -- closed cursor with a fixed boundary
  counts : List (List Int) := []                         -- how many of each register there are, in the order they are written
  soa : Bool := false                                    -- opt-in structure-of-arrays transposition for 2d registers
  shared : List (Reg × List String) := []                -- opt-in immutable shared N4 slabs (read-only across 100M+ agents, 0 B per-agent copy)
deriving Repr, Inhabited
def Place.sharedNames (p : Place) : List String := p.shared.map (·.1.name)
def Place.decl (p : Place) : Decl := (p.regs ++ p.shared).map (·.1)
/-- a wire: it is nothing before it is borrowed and nothing after, so it is laid where it is borrowed and nowhere else -/
def Place.lent (p : Place) : List String := (p.regs.filter fun (r, n) => n = [] && r.place == r.name ++ String.join (r.index.map (s!"[${·}]"))).map (·.1.name)
/-- the registers of the nest, in the order they are written: one address each and no extent. the cursor reaches them and does not hold them -/
def Place.nests (p : Place) : List String := if p.nested then (p.regs.filter (·.2 == [])).map (·.1.name) else []
/-- the number a register of the nest is known by: its name, folded. a register of that name is the same register in every world that reaches the same nest -/
def nestName (s : String) : Nat := s.foldl (fun h c => ((h ^^^ c.toNat) * 1099511628211) % 18446744073709551616) 14695981039346656037
/-- how a register is read: where it is laid, or through the cursor where it is of the nest -/
def Place.read (p : Place) (r : Reg) : String :=
  match p.nests.contains r.name, r.index with
  | true, [x] => s!"(({r.type})glean_nest_get(w, UINT64_C({nestName r.name}), (uint64_t)(${x})))"
  | _, _ => r.place
def Place.look (p : Place) (f : String) : Look := (p.looks.find? (·.name == f)).getD ⟨f, [], f ++ "?", [], []⟩
def St.with (p : Place) (f : String) (args : List Ex) (s : St) : St := .given f args (p.look f).reads (p.look f).makes s

/-- how many: a number worked out from numbers alone -/
partial def Ex.count : Ex → Int
  | .num n => n
  | .seen "+" [a, b] => a.count + b.count | .seen "-" [a, b] => a.count - b.count | .seen "*" [a, b] => a.count * b.count
  | .seen "/" [a, b] => a.count / b.count | .seen "%" [a, b] => a.count % b.count
  | .seen "<<" [a, b] => a.count * 2 ^ b.count.toNat | .seen ">>" [a, b] => a.count / 2 ^ b.count.toNat
  | .seen "-" [a] => - a.count
  | _ => 0

def machine : String → Option (Ring × String)
  | "i8" => some (⟨-2 ^ 7, 2 ^ 8⟩, "int8_t") | "i16" => some (⟨-2 ^ 15, 2 ^ 16⟩, "int16_t") | "i32" => some (⟨-2 ^ 31, 2 ^ 32⟩, "int32_t") | "i64" => some (⟨-2 ^ 63, 2 ^ 64⟩, "int64_t")
  | "u8" => some (⟨0, 2 ^ 8⟩, "uint8_t") | "u16" => some (⟨0, 2 ^ 16⟩, "uint16_t") | "u32" => some (⟨0, 2 ^ 32⟩, "uint32_t") | "u64" => some (⟨0, 2 ^ 64⟩, "uint64_t") | _ => none

/-! ### in c -/

def ops : List String := ["*", "/", "%", "+", "-", "<<", ">>", "<", "<=", ">", ">=", "==", "!=", "&", "^", "|", "&&", "||"]
/-- for numbers with thirty-two bits after the point: their product, their quotient, a root, a logarithm, the long side of a corner and the root of a product, exact and printed here.
for numbers the way a machine holds them, a single as its thirty-two bits with the sign carried up and a double as its sixty-four: a sum, a difference, a product, a quotient,
what is left, which of two is more, a product and a sum made at once, a root, and each kind made from another. each is the one answer the standard names.
for a whole number of sixty-four bits: a sum, a difference and a product carried around at the ends, and its bits moved up or down with nothing brought in -/
def exact : List (String × Nat) := [("mulq", 2), ("divq", 2), ("sqrtq", 1), ("log2q", 1), ("hypq", 2), ("rootq", 2),
  ("addf", 2), ("subf", 2), ("mulf", 2), ("divf", 2), ("remf", 2), ("cmpf", 2), ("fmaf", 3), ("addd", 2), ("subd", 2), ("muld", 2), ("divd", 2), ("remd", 2), ("cmpd", 2), ("fmad", 3),
  ("sqrtd", 1), ("ftod", 1), ("dtof", 1), ("itof", 1), ("ltof", 1), ("itod", 1), ("ltod", 1), ("ftoi", 1), ("ftol", 1), ("dtoi", 1), ("dtol", 1),
  ("addl", 2), ("subl", 2), ("mull", 2), ("shll", 2), ("shrl", 2), ("mulhi64", 2), ("mod_add", 3), ("mod_sub", 3),
  ("rotl32", 2), ("rotr32", 2), ("rotl64", 2), ("rotr64", 2), ("clz32", 1), ("clz64", 1), ("ctz32", 1), ("ctz64", 1), ("popc32", 1), ("popc64", 1)]
/-- `$b` in a place is the b it is asked for -/
def fill (f : String) (names vals : List String) : String :=
  ((names.zip vals).mergeSort (fun a b => a.1.length ≥ b.1.length)).foldl (fun s (n, v) => s.replace s!"${n}" v) f
abbrev Said := List (String × String)
def saying (p : Place) (f : String) (i : List String) : String :=
  match f, i with
  | "-", [a] | "!", [a] | "~", [a] => s!"({f}{a})" | "?", [c, a, b] => s!"({c} ? {a} : {b})"
  | "__glean_mulu32", [a, b] => s!"glean_mulu32((uint32_t)({a}), (uint32_t)({b}))"
  | _, _ => match ops.contains f, i with
    | true, [a, b] => s!"({a} {f} {b})"
    | false, _ => if exact.contains (f, i.length) && !p.fns.any (·.name == f) then s!"glean_{f}({", ".intercalate i})" else
      match p.tables.find? (·.name == f) with | some t => fill t.place t.index i | none => s!"{f}({", ".intercalate i})"
    | _, _ => match p.tables.find? (·.name == f) with | some t => fill t.place t.index i | none => s!"{f}({", ".intercalate i})"
/-- the words the printed form keeps for itself inside a law: the world, the ends of its loops, what it calls its own, and the
words of c -/
def cWords : List String := ["w", "auto", "break", "case", "char", "const", "continue", "default", "do", "double", "else", "enum", "extern", "float", "for", "goto",
  "if", "inline", "int", "long", "register", "restrict", "return", "short", "signed", "sizeof", "static", "struct", "switch", "typedef", "union", "unsigned", "void", "volatile", "while"]
/-- the name a number is printed by. a program may give a number any name. one that the printed form keeps for itself is printed
with a stroke after it, and so is one that is such a name with strokes after it, so no two names are printed as one -/
def cname (x : String) : String :=
  let base := String.ofList (x.toList.reverse.dropWhile (· == '_')).reverse
  if cWords.contains base || base.startsWith "glean_" || base.startsWith "GLEAN_" || (base.startsWith "end" && base.length > 3 && (base.drop 3).all Char.isDigit) then x ++ "_" else x

/-- Pick a fresh C identifier for a `let` binding `x` whenever `x` shadows an in-scope variable or
    appears in its own initializer `rhs`, preventing C11/C++/CUDA self-initialization UB
    (`const T t = t * 3;` enters scope before its initializer!) and `-Werror=unused-variable`. -/
private def freshLetCName (p : Place) (names : Said) (env : AbsEnv) (k : Nat) (x : String) (rhs : Ex) : String :=
  let shadowed := env.any (·.1 == x) || names.any (·.1 == x) || rhs.names.contains x
  if (x == "sh" && !p.shared.isEmpty) || shadowed then
    let base := cname x
    let rec pick (n : Nat) : Nat → String
      | 0 => s!"glean_let_{base}_{n}"
      | fuel + 1 =>
          let cand := s!"glean_let_{base}_{n}"
          if !names.any (·.2 == cand) && !names.any (·.1 == cand) then cand
          else pick (n + 1) fuel
    pick k 64
  else cname x
private def hexByteU (n : Nat) : String :=
  let digits := "0123456789ABCDEF".toList
  let hi := digits.getD ((n / 16) % 16) '0'
  let lo := digits.getD (n % 16) '0'
  s!"0x{hi}{lo}u"

private def isBitwiseOp (f : String) : Bool :=
  f == "&" || f == "|" || f == "^" || f == "~"

/-- bitmask of bits provably `0` for any integer in `[lo, hi]` when `0 <= lo <= hi < 2^64`. -/
private def nonNegKnownZero (lo hi : Int) : UInt64 :=
  if 0 ≤ lo && lo ≤ hi && hi < 2 ^ 64 then
    let hiU := hi.toNat
    let mask : UInt64 := if hiU == 0 then 0 else ((1 <<< (hiU.log2 + 1)) - 1).toUInt64
    ~~~mask
  else 0

private def strengthenAbs (a : AbsVal) : AbsVal :=
  if a.bounded && 0 ≤ a.lo && a.lo ≤ a.hi && a.hi < 2 ^ 64 then
    { a with kZero := a.kZero ||| nonNegKnownZero a.lo a.hi }
  else a

/-- `ARCH-4` extended interval + `kZero`/`kOne` bitmask transfer across `&`, `|`, `^`, `>>`, `%`, `?:`, and bit intrinsics. -/
private def absSeenEx (f : String) : List AbsVal → AbsVal
  | [a] =>
      if f == "-" then strengthenAbs a.neg
      else if f == "!" then ⟨0, 1, true, nonNegKnownZero 0 1, 0⟩
      else if f == "clz32" || f == "ctz32" || f == "popc32" then ⟨0, 32, true, nonNegKnownZero 0 32, 0⟩
      else if f == "clz64" || f == "ctz64" || f == "popc64" then ⟨0, 64, true, nonNegKnownZero 0 64, 0⟩
      else if f == "ftoi" || f == "dtoi" then ⟨-2147483648, 2147483647, true, 0, 0⟩
      else if f == "sqrtq" then ⟨0, 9223372036854775807, true, 0x8000000000000000, 0⟩
      else if f == "log2q" then ⟨-(64 * 4294967296), 32 * 4294967296, true, 0, 0⟩
      else AbsVal.top
  | [a, b] =>
      let a := strengthenAbs a
      let b := strengthenAbs b
      if f == "+" then strengthenAbs (a.add b)
      else if f == "-" then strengthenAbs (a.sub b)
      else if f == "*" then strengthenAbs (a.mul b)
      else if f == "rotl32" || f == "rotr32" then ⟨0, 2 ^ 32 - 1, true, nonNegKnownZero 0 (2 ^ 32 - 1), 0⟩
      else if f == "<" || f == "<=" || f == ">" || f == ">=" || f == "==" || f == "!=" || f == "&&" || f == "||" then ⟨0, 1, true, nonNegKnownZero 0 1, 0⟩
      else if f == "cmpf" || f == "cmpd" then ⟨-1, 2, true, 0, 0⟩
      else if f == "hypq" || f == "rootq" then ⟨0, 9223372036854775807, true, 0x8000000000000000, 0⟩
      else if f == "&" then
        let aNN := a.bounded && 0 ≤ a.lo && a.hi < 2 ^ 64
        let bNN := b.bounded && 0 ≤ b.lo && b.hi < 2 ^ 64
        let aPos63 := a.bounded && 0 ≤ a.lo && a.hi < 2 ^ 63
        let bPos63 := b.bounded && 0 ≤ b.lo && b.hi < 2 ^ 63
        if aPos63 || bPos63 || (aNN && bNN) then
          let kzA := if aNN then a.kZero else 0
          let kzB := if bNN then b.kZero else 0
          let kz := kzA ||| kzB
          let ko := (if aNN then a.kOne else 0) &&& (if bNN then b.kOne else 0)
          let hiBits : Int := Int.ofNat (~~~kz).toNat
          let hi1 := if aNN then min hiBits a.hi else hiBits
          let hi2 := if bNN then min hi1 b.hi else hi1
          let lo := Int.ofNat ko.toNat
          ⟨lo, max lo hi2, true, kz ||| nonNegKnownZero lo (max lo hi2), ko⟩
        else AbsVal.top
      else if f == "|" then
        if a.bounded && b.bounded && 0 ≤ a.lo && 0 ≤ b.lo && a.hi < 2 ^ 64 && b.hi < 2 ^ 64 then
          let kz := a.kZero &&& b.kZero
          let ko := a.kOne ||| b.kOne
          let lo := max (max a.lo b.lo) (Int.ofNat ko.toNat)
          let hi := min (a.hi + b.hi) (Int.ofNat (~~~kz).toNat)
          ⟨lo, max lo hi, true, kz ||| nonNegKnownZero lo (max lo hi), ko⟩
        else AbsVal.top
      else if f == "^" then
        if a.bounded && b.bounded && 0 ≤ a.lo && 0 ≤ b.lo && a.hi < 2 ^ 64 && b.hi < 2 ^ 64 then
          let kz := (a.kZero &&& b.kZero) ||| (a.kOne &&& b.kOne)
          let ko := (a.kZero &&& b.kOne) ||| (a.kOne &&& b.kZero)
          let lo := Int.ofNat ko.toNat
          let hi := Int.ofNat (~~~kz).toNat
          ⟨lo, max lo hi, true, kz ||| nonNegKnownZero lo (max lo hi), ko⟩
        else AbsVal.top
      else if f == "<<" then
        if a.bounded && b.bounded && 0 ≤ b.lo && b.hi ≤ 30 then
          let mulLo : Int := (2 ^ b.lo.toNat : Nat)
          let mulHi : Int := (2 ^ b.hi.toNat : Nat)
          let lo := if a.lo < 0 then a.lo * mulHi else a.lo * mulLo
          let hi := if a.hi < 0 then a.hi * mulLo else a.hi * mulHi
          strengthenAbs ⟨lo, max lo hi, true, 0, 0⟩
        else AbsVal.top
      else if f == ">>" then
        if a.bounded && b.bounded && 0 ≤ b.lo && b.hi ≤ 62 then
          let lo := if a.lo < 0 then a.lo / (2 ^ b.lo.toNat : Int) else a.lo / (2 ^ b.hi.toNat : Int)
          let hi := if a.hi < 0 then a.hi / (2 ^ b.hi.toNat : Int) else a.hi / (2 ^ b.lo.toNat : Int)
          if 0 ≤ a.lo && a.hi < 2 ^ 64 && b.lo == b.hi then
            let s := b.lo.toNat
            let sU := s.toUInt64
            let hiFill : UInt64 := if s == 0 then 0 else ~~~((1 <<< (64 - s)) - 1).toUInt64
            let kz := ((a.kZero >>> sU) ||| hiFill) ||| nonNegKnownZero lo hi
            let ko := a.kOne >>> sU
            ⟨lo, max lo hi, true, kz, ko⟩
          else strengthenAbs ⟨lo, max lo hi, true, 0, 0⟩
        else AbsVal.top
      else if f == "%" then
        if b.bounded && 0 < b.lo then
          let maxR := b.hi - 1
          if a.bounded && 0 ≤ a.lo then
            let hi := min a.hi maxR
            ⟨0, max 0 hi, true, nonNegKnownZero 0 (max 0 hi), 0⟩
          else ⟨-maxR, maxR, true, 0, 0⟩
        else AbsVal.top
      else AbsVal.top
  | [_, t, f_] =>
      if f == "?" then
        let t := strengthenAbs t
        let f_ := strengthenAbs f_
        if t.bounded && f_.bounded then
          let lo := min t.lo f_.lo
          let hi := max t.hi f_.hi
          if 0 ≤ lo && hi < 2 ^ 64 then
            ⟨lo, hi, true, (t.kZero &&& f_.kZero) ||| nonNegKnownZero lo hi, t.kOne &&& f_.kOne⟩
          else ⟨lo, hi, true, 0, 0⟩
        else AbsVal.top
      else AbsVal.top
  | _ => AbsVal.top

mutual
private def absValEx (D : Decl) (env : AbsEnv) : Ex → AbsVal
  | .num k => strengthenAbs (AbsVal.const k)
  | .var x => strengthenAbs (env.get x)
  | .at a _ => strengthenAbs (AbsVal.ofRing (D.reg a).ring)
  | .seen f args => absSeenEx f (absValExs D env args)
private def absValExs (D : Decl) (env : AbsEnv) : List Ex → List AbsVal
  | [] => []
  | e :: l => absValEx D env e :: absValExs D env l
end

/-- whether `e` is a sub-int (`i8`/`u8`/`i16`/`u16`) register load whose C type would change if `& int_mask` were elided. -/
private def isSubIntReg (D : Decl) : Ex → Bool
  | .at a _ =>
      let t := (D.reg a).type
      t == "int8_t" || t == "uint8_t" || t == "int16_t" || t == "uint16_t"
  | _ => false

private def numLitC (k : Int) : String :=
  if k < 0 then
    if k == -9223372036854775808 then "(-INT64_C(9223372036854775807) - 1)"
    else if k >= -2147483647 then s!"({k})"
    else if k > -9223372036854775808 then s!"(-INT64_C({-k}))"
    else s!"((int64_t)UINT64_C({(k % (2 ^ 64 : Int)).toNat}))"
  else if k < 2147483648 then toString k
  else if k <= 9223372036854775807 then s!"INT64_C({k})"
  else s!"((int64_t)UINT64_C({k}))"

mutual
def Ex.c (p : Place) (n : Said) (scalars : List (String × Nat) := []) (optMode : Bool := false) : Ex → String
  | .num k => numLitC k
  | .var x => (n.lookup x).getD (cname x)
  | .at a i =>
      match scalars.lookup a, i with
      | some _, [.num k] => s!"{a}_{k}"
      | _, _ => let r := p.decl.reg a; fill (p.read r) r.index (cs p n scalars optMode i)
  | .seen "-" [.num k] => numLitC (-k)
  | .seen "%" [lhs, .num m] =>
      if optMode then
        if m == 2147483647 then s!"GLEAN_M31_MOD(({lhs.c p n scalars true}))"
        else if m == 65537 then s!"GLEAN_F65537_MOD(({lhs.c p n scalars true}))"
        else match barrettMu m with
          | some mu => s!"GLEAN_BMOD(({lhs.c p n scalars true}), UINT64_C({m}), UINT64_C({mu}))"
          | none => saying p "%" [lhs.c p n scalars true, (Ex.num m).c p n scalars true]
      else saying p "%" [lhs.c p n scalars false, (Ex.num m).c p n scalars false]
  | .seen f i => saying p f (cs p n scalars optMode i)
def cs (p : Place) (n : Said) (scalars : List (String × Nat) := []) (optMode : Bool := false) : List Ex → List String
  | [] => [] | e :: l => e.c p n scalars optMode :: cs p n scalars optMode l
end

/-- Standard ISO C11 / C++17 / MSVC / wasm32 / CUDA explicit scalar type for `exCType` rank (zero GNU `__auto_type`). -/
private def cTypeOfRank : Nat → String
  | 0 => "int32_t"
  | 1 => "uint32_t"
  | 3 => "uint64_t"
  | _ => "int64_t"

/-- C usual arithmetic type rank (`0=I32, 1=U32, 2=I64, 3=U64`) matching `numLitC`, `machine.c` & C11 promotion.
    Note: `numLitC` emits `int64_t` (`((int64_t)UINT64_C(...))`) for literals outside `int32_t`, never `uint64_t` (`BUG-R24-6`). -/
private def exCType (p : Place) (tyEnv : List (String × Nat)) : Ex → Nat
  | .num k =>
      if -2147483647 ≤ k && k ≤ 2147483647 then 0 else 2
  | .var x => (tyEnv.lookup x).getD 2
  | .at a _ =>
      match (p.decl.reg a).type with
      | "uint32_t" => 1
      | "int64_t" => 2
      | "uint64_t" => 3
      | _ => 0
  | .seen f args =>
      match f, args with
      | "-", [.num k] =>
          let v := -k
          if -2147483647 ≤ v && v ≤ 2147483647 then 0 else 2
      | "-", [a] | "~", [a] => exCType p tyEnv a
      | "!", [_] => 0
      | "?", [_, a, b] => max (exCType p tyEnv a) (exCType p tyEnv b)
      | "<<", [a, _] | ">>", [a, _] => exCType p tyEnv a
      | "<", _ | "<=", _ | ">", _ | ">=", _ | "==", _ | "!=", _ | "&&", _ | "||", _ => 0
      | "+", [a, b] | "-", [a, b] | "*", [a, b] | "/", [a, b] | "%", [a, b] | "&", [a, b] | "^", [a, b] | "|", [a, b] =>
          max (exCType p tyEnv a) (exCType p tyEnv b)
      | _, _ => 2

/-- 2D `__shared__` halo tile descriptor for 5-point / 9-point read-only stencil caching (`sm_86` R8). -/
private structure Tile2DInfo where
  reg : String
  yVar : String
  xVar : String
  baseY : Int
  baseX : Int
  minY : Int
  maxY : Int
  minX : Int
  maxX : Int
  dimY : Int
  dimX : Int
deriving Repr

/-- CUDA read-only caching context: read-only arrays routed through `GLEAN_LDG`, plus optional 2D shared halo tile. -/
private structure CudaReadOpt where
  roRegs : List String := []
  tile2D : Option Tile2DInfo := none

-- whether an expression is a pure, trap-free scalar expression (zero memory loads, zero `/`/`%`,
-- zero variable shifts that could overflow width, only pure CT-safe `p.fns` calls) safe for eager branchless
-- constant-time `glean_ct_select_*` evaluation (`ARCH-14` + R26 `BUG-25` pure-`fn` closure).
mutual
private def exCtSafeScalarFns (safeFns : List String) : Ex → Bool
  | .num _ | .var _ => true
  | .at _ _ => false
  | .seen "<<" [a, .num sh] => 0 ≤ sh && sh ≤ 31 && exCtSafeScalarFns safeFns a
  | .seen ">>" [a, .num sh] => 0 ≤ sh && sh ≤ 31 && exCtSafeScalarFns safeFns a
  | .seen "<<" _ | .seen ">>" _ => false
  | .seen f i =>
      (["+", "-", "*", "&", "|", "^", "~", "!", "<", "<=", ">", ">=", "==", "!=", "?",
        "addl", "subl", "mull", "shll", "shrl", "mulhi64", "mulq",
        "rotl32", "rotr32", "rotl64", "rotr64",
        "clz32", "clz64", "ctz32", "ctz64", "popc32", "popc64"].contains f ||
       safeFns.contains f) &&
      exCtSafeScalarsFns safeFns i
private def exCtSafeScalarsFns (safeFns : List String) : List Ex → Bool
  | [] => true
  | e :: l => exCtSafeScalarFns safeFns e && exCtSafeScalarsFns safeFns l
end

private def placeSafeCtFns (p : Place) : List String :=
  p.fns.foldl (fun ok f => if f.body.reads.isEmpty && exCtSafeScalarFns ok f.body then f.name :: ok else ok) []

private def exCtSafeScalar (p : Place) (e : Ex) : Bool :=
  exCtSafeScalarFns (placeSafeCtFns p) e

mutual
partial def Ex.cWith (p : Place) (n : Said) (scalars : List (String × Nat)) (optMode : Bool) (env : AbsEnv)
    (u32Ctx : Bool) (bfly : List (String × String × String)) (tyEnv : List (String × Nat) := [])
    (cudaRo : CudaReadOpt := {}) : Ex → String
  | .num k => numLitC k
  | .var x => (n.lookup x).getD (cname x)
  | .at a i =>
      let bflyHit : Option String :=
        if !optMode || bfly.isEmpty then none
        else
          match i with
          | [.var y] =>
              (bfly.find? fun (ra, rx, _) => ra == a && rx == y).map fun (_, _, laneVar) => laneVar
          | [.seen "^" [.var y, .num m]] | [.seen "^" [.num m, .var y]] =>
              if 1 ≤ m && m < 32 then
                (bfly.find? fun (ra, rx, _) => ra == a && rx == y).map fun (_, _, laneVar) =>
                  let r := p.decl.reg a
                  s!"(({r.type})glean_shfl_xor_i32((int32_t){laneVar}, {m}))"
              else none
          | _ => none
      match bflyHit with
      | some s => s
      | none =>
          let tileHit : Option String :=
            if !optMode then none
            else match cudaRo.tile2D, i with
              | some ti, [e0, e1] =>
                  if a == ti.reg then
                    match idxOffset ti.yVar e0, idxOffset ti.xVar e1 with
                    | some cy, some cx =>
                        if ti.minY ≤ cy && cy ≤ ti.maxY && ti.minX ≤ cx && cx ≤ ti.maxX then
                          some s!"_g_tile[(int32_t)threadIdx.y + {cy - ti.baseY}][(int32_t)threadIdx.x + {cx - ti.baseX}]"
                        else none
                    | _, _ => none
                  else none
              | _, _ => none
          match tileHit with
          | some s => s
          | none =>
              match scalars.lookup a, i with
              | some _, [.num k] => s!"{a}_{k}"
              | _, _ =>
                  let r := p.decl.reg a
                  let raw := fill (p.read r) r.index (csWith p n scalars optMode env false bfly tyEnv cudaRo i)
                  if optMode && cudaRo.roRegs.contains a && (raw.startsWith "w->" || raw.startsWith "sh->") then
                    s!"GLEAN_LDG({raw})"
                  else raw
  | .seen "-" [.num k] => numLitC (-k)
  | .seen "%" [lhs, .num m] =>
      if optMode then
        if m == 2147483647 then s!"GLEAN_M31_MOD(({lhs.cWith p n scalars true env false bfly tyEnv cudaRo}))"
        else if m == 65537 then s!"GLEAN_F65537_MOD(({lhs.cWith p n scalars true env false bfly tyEnv cudaRo}))"
        else match barrettMu m with
          | some mu => s!"GLEAN_BMOD(({lhs.cWith p n scalars true env false bfly tyEnv cudaRo}), UINT64_C({m}), UINT64_C({mu}))"
          | none => saying p "%" [lhs.cWith p n scalars true env false bfly tyEnv cudaRo, (Ex.num m).cWith p n scalars true env false bfly tyEnv cudaRo]
      else saying p "%" [lhs.cWith p n scalars false env false bfly tyEnv cudaRo, (Ex.num m).cWith p n scalars false env false bfly tyEnv cudaRo]
  | .seen f i =>
      let e := Ex.seen f i
      let maskElide : Option String :=
        if !optMode then none
        else
          match f, i with
          | "&", [lhs, .num m] | "&", [.num m, lhs] =>
              if u32Ctx && m ≥ 0 && (m.toNat &&& 0xFFFFFFFF) == 0xFFFFFFFF then
                some (lhs.cWith p n scalars true env true bfly tyEnv cudaRo)
              else if 0 ≤ m && m < 2 ^ 31 && !isSubIntReg p.decl lhs then
                let av := absValEx p.decl env lhs
                if av.bounded && 0 ≤ av.lo && av.hi < 2 ^ 64 &&
                    ((~~~av.kZero) &&& (~~~m.toNat.toUInt64)) == 0 then
                  some (lhs.cWith p n scalars true env u32Ctx bfly tyEnv cudaRo)
                else none
              else none
          | _, _ => none
      match maskElide with
      | some s => s
      | none =>
      let ctSelectHit : Option String :=
        if !optMode then none
        else
          match f, i with
          | "?", [c, a, b] =>
              if exCtSafeScalar p a && exCtSafeScalar p b then
                let tyE := exCType p tyEnv e
                let cS := c.cWith p n scalars true env false bfly tyEnv cudaRo
                let aS := a.cWith p n scalars true env (tyE == 1) bfly tyEnv cudaRo
                let bS := b.cWith p n scalars true env (tyE == 1) bfly tyEnv cudaRo
                match tyE with
                | 0 => some s!"((int32_t)glean_ct_select_u32((uint64_t)({cS}), (uint32_t)(int32_t)({aS}), (uint32_t)(int32_t)({bS})))"
                | 1 => some s!"glean_ct_select_u32((uint64_t)({cS}), (uint32_t)({aS}), (uint32_t)({bS}))"
                | 3 => some s!"glean_ct_select64((uint64_t)({cS}), (uint64_t)({aS}), (uint64_t)({bS}))"
                | _ => some s!"glean_ct_select_i64((uint64_t)({cS}), (int64_t)({aS}), (int64_t)({bS}))"
              else none
          | _, _ => none
      match ctSelectHit with
      | some s => s
      | none =>
      let lopMask32 : Option String :=
        if !optMode then none
        else
          match f, i with
          | "&", [lhs, .num 4294967295] | "&", [.num 4294967295, lhs] =>
              match matchLop3 lhs with
              | some (la, lb, lc, imm) =>
                  let tyE := exCType p tyEnv e
                  let aS := la.cWith p n scalars true env true bfly tyEnv cudaRo
                  let bS := lb.cWith p n scalars true env true bfly tyEnv cudaRo
                  let cS := lc.cWith p n scalars true env true bfly tyEnv cudaRo
                  let call := s!"glean_lop3_u32((uint32_t)({aS}), (uint32_t)({bS}), (uint32_t)({cS}), {hexByteU imm})"
                  some (if u32Ctx || tyE == 1 then call else if tyE == 0 then s!"((int32_t){call})" else if tyE == 3 then s!"((uint64_t){call})" else s!"((int64_t)(uint64_t){call})")
              | none => none
          | _, _ => none
      match lopMask32 with
      | some s => s
      | none =>
          let lopHit : Option String :=
            if !optMode then none
            else
              match matchLop3 e with
              | some (la, lb, lc, imm) =>
                  let avE := absValEx p.decl env e
                  let u32Ok := u32Ctx || e.isU32Safe p.decl env || (avE.bounded && 0 ≤ avE.lo && avE.hi < 2 ^ 32)
                  if u32Ok then
                    let tyE := exCType p tyEnv e
                    let aS := la.cWith p n scalars true env true bfly tyEnv cudaRo
                    let bS := lb.cWith p n scalars true env true bfly tyEnv cudaRo
                    let cS := lc.cWith p n scalars true env true bfly tyEnv cudaRo
                    let call := s!"glean_lop3_u32((uint32_t)({aS}), (uint32_t)({bS}), (uint32_t)({cS}), {hexByteU imm})"
                    some (if u32Ctx || tyE == 1 then call else if tyE == 0 then s!"((int32_t){call})" else if tyE == 3 then s!"((uint64_t){call})" else s!"((int64_t)(uint64_t){call})")
                  else none
              | none => none
          match lopHit with
          | some s => s
          | none =>
              let rot32Fast : Option String :=
                if !optMode || !u32Ctx then none
                else
                  match f, i with
                  | "rotl32", [a, r] =>
                      let aS := a.cWith p n scalars true env true bfly tyEnv cudaRo
                      let rS := r.cWith p n scalars true env true bfly tyEnv cudaRo
                      some s!"glean_rotl32_u32((uint32_t)({aS}), (uint32_t)({rS}))"
                  | "rotr32", [a, r] =>
                      let aS := a.cWith p n scalars true env true bfly tyEnv cudaRo
                      let rS := r.cWith p n scalars true env true bfly tyEnv cudaRo
                      some s!"glean_rotr32_u32((uint32_t)({aS}), (uint32_t)({rS}))"
                  | _, _ => none
              match rot32Fast with
              | some s => s
              | none =>
              -- BUG-09 & BUG-15: prevent signed 32-bit and 64-bit C11 UB (wrapping 2's-complement matches `machine.c` bit-for-bit).
              let tyE := exCType p tyEnv e
              let safeSigned : Option String :=
                if tyE == 0 then
                  match f, i with
                  | "+", [a, b] | "-", [a, b] | "*", [a, b] =>
                      if (absValEx p.decl env e).fitsI32 then none
                      else
                        let aS := a.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        let bS := b.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        some s!"((int32_t)((uint32_t)({aS}) {f} (uint32_t)({bS})))"
                  | "<<", [a, b] =>
                      let avA := absValEx p.decl env a
                      let avB := absValEx p.decl env b
                      let avE := absValEx p.decl env e
                      if avA.bounded && 0 ≤ avA.lo && avB.bounded && 0 ≤ avB.lo && avB.hi ≤ 30 && avE.fitsI32 then none
                      else
                        let aS := a.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        let bS := b.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        some s!"glean_shl_i32_wrap((uint32_t)({aS}), (uint32_t)({bS}))"
                  | "-", [a] =>
                      if (absValEx p.decl env e).fitsI32 then none
                      else
                        let aS := a.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        some s!"((int32_t)(0u - (uint32_t)({aS})))"
                  | _, _ => none
                else if tyE == 2 then
                  let avE := absValEx p.decl env e
                  let fitsI64 := avE.bounded && -9223372036854775808 ≤ avE.lo && avE.hi ≤ 9223372036854775807
                  match f, i with
                  | "+", [a, b] | "-", [a, b] | "*", [a, b] =>
                      if fitsI64 then none
                      else
                        let aS := a.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        let bS := b.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        some s!"((int64_t)((uint64_t)({aS}) {f} (uint64_t)({bS})))"
                  | "<<", [a, b] =>
                      let avA := absValEx p.decl env a
                      let avB := absValEx p.decl env b
                      if avA.bounded && 0 ≤ avA.lo && avB.bounded && 0 ≤ avB.lo && avB.hi ≤ 62 && fitsI64 then none
                      else
                        let aS := a.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        let bS := b.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        some s!"((int64_t)((uint64_t)({aS}) << ((uint32_t)({bS}) & 63u)))"
                  | "-", [a] =>
                      if fitsI64 then none
                      else
                        let aS := a.cWith p n scalars optMode env false bfly tyEnv cudaRo
                        some s!"((int64_t)(UINT64_C(0) - (uint64_t)({aS})))"
                  | _, _ => none
                else none
              match safeSigned with
              | some s => s
              | none =>
                  -- BUG-R24-5: avoid GCC `-Werror=sign-compare` on mixed signed/unsigned `?:` ternaries while matching C11 rank promotion 100%.
                  let safeTernary : Option String :=
                    match f, i with
                    | "?", [c, a, b] =>
                        let tyA := exCType p tyEnv a
                        let tyB := exCType p tyEnv b
                        if tyA != tyB && (tyE == 1 || tyE == 3) then
                          let castT := if tyE == 1 then "uint32_t" else "uint64_t"
                          let cS := c.cWith p n scalars optMode env false bfly tyEnv cudaRo
                          let aS := a.cWith p n scalars optMode env false bfly tyEnv cudaRo
                          let bS := b.cWith p n scalars optMode env false bfly tyEnv cudaRo
                          some s!"(({cS}) ? ({castT})({aS}) : ({castT})({bS}))"
                        else none
                    | _, _ => none
                  match safeTernary with
                  | some s => s
                  | none =>
                      let childU32 := u32Ctx && isBitwiseOp f
                      saying p f (csWith p n scalars optMode env childU32 bfly tyEnv cudaRo i)
partial def csWith (p : Place) (n : Said) (scalars : List (String × Nat)) (optMode : Bool) (env : AbsEnv)
    (u32Ctx : Bool) (bfly : List (String × String × String)) (tyEnv : List (String × Nat) := [])
    (cudaRo : CudaReadOpt := {}) : List Ex → List String
  | [] => [] | e :: l => e.cWith p n scalars optMode env u32Ctx bfly tyEnv cudaRo :: csWith p n scalars optMode env u32Ctx bfly tyEnv cudaRo l
end

def regOrigin (r : Reg) : Int :=
  if r.ring.lo ≤ 0 && 0 < r.ring.lo + r.ring.m then 0 else r.ring.lo

def bits (r : Reg) : Bool := r.ring.m == (2 ^ r.ring.m.toNat.log2 : Nat)
def whole (r : Reg) : Bool := match ["i8", "i16", "i32", "i64", "u8", "u16", "u32", "u64"].filterMap machine |>.find? (·.2 == r.type) with | some (t, _) => t == r.ring | none => false

/-- strip provably redundant outer `& (2^k - 1)` mask on a `whole` register target (`u8`/`i8`/`u16`/`i16`/`u32`/`i32`). -/
private def stripWholeTargetMask (r : Reg) (o : Act) (e : Ex) : Ex :=
  if whole r && (o == .add || o == .sub || o == .flip) && r.ring.m > 0 && r.ring.m ≤ 2 ^ 32 then
    match e with
    | .seen "&" [inner, .num m] | .seen "&" [.num m, inner] =>
        if m ≥ 0 && (m + 1) % r.ring.m == 0 then inner else e
    | _ => e
  else e
/-- a change of a register as the machine makes it: the numbers go round where the register does -/
def Reg.change (r : Reg) (o : Act) (at_ e : String) (optMode : Bool := false) (av : AbsVal := AbsVal.top) : String :=
  let u := if r.type == "int64_t" || r.type == "uint64_t" then "uint64_t" else "uint32_t"
  let v := match o with | .add => s!"({u}){at_} + ({u})({e})" | .sub => s!"({u}){at_} - ({u})({e})" | .flip => s!"({u}){at_} ^ ({u})({e})" | .turn => s!"0u - ({u}){at_}"
  if whole r then s!"{at_} = ({r.type})({v});"
  else if bits r && r.ring.lo == 0 then
    let maskS := if u == "uint64_t" then s!"UINT64_C({r.ring.m - 1})" else s!"{r.ring.m - 1}u"
    s!"{at_} = ({r.type})(({v}) & {maskS});"
  else if optMode && bits r && r.ring.m > 0 then
    let maskS := s!"UINT64_C({r.ring.m - 1})"
    let fits32 : Bool := av.fitsI32
    let chk := if fits32 || o == .flip || o == .turn then "" else s!"glean_true((int64_t)({e}) == (int32_t)({e})); "
    match o with
    | .add => s!"{chk}{at_} = ({r.type})({r.ring.lo} + (int64_t)(((uint64_t)((int64_t){at_} - ({r.ring.lo})) + (uint64_t)(int64_t)({e})) & {maskS}));"
    | .sub => s!"{chk}{at_} = ({r.type})({r.ring.lo} + (int64_t)(((uint64_t)((int64_t){at_} - ({r.ring.lo})) - (uint64_t)(int64_t)({e})) & {maskS}));"
    | .flip => s!"{at_} = ({r.type})({r.ring.lo} + (int64_t)(((uint64_t)((int64_t){at_} - ({r.ring.lo})) ^ (uint64_t)(int64_t)({e})) & {maskS}));"
    | .turn => s!"{at_} = ({r.type})({r.ring.lo} + (int64_t)(((uint64_t)(-(int64_t){at_} - ({r.ring.lo}))) & {maskS}));"
  else
    let useBarrett : Option Nat := if optMode then barrettMu r.ring.m else none
    let constStep : Option Int :=
      if optMode && av.bounded && av.lo == av.hi && r.ring.m > 0 && (o == .add || o == .sub) then
        let k := av.lo
        let kMod := ((k % r.ring.m) + r.ring.m) % r.ring.m
        some kMod
      else none
    let smallStep : Bool := optMode && av.bounded && (-r.ring.m) < av.lo && av.hi < r.ring.m
    let fits32 : Bool := optMode && av.fitsI32
    let chk := if fits32 then "" else s!"glean_true((int64_t)({e}) == (int32_t)({e})); "
    match constStep, useBarrett, o with
    | some 0, _, .add | some 0, _, .sub =>
        if fits32 then "/* noop ring step */" else s!"glean_true((int64_t)({e}) == (int32_t)({e}));"
    | some km, _, .add =>
        s!"{chk}{at_} = ({r.type})glean_round_small({at_}, {km}, {r.ring.lo}, {r.ring.m});"
    | some km, _, .sub =>
        s!"{chk}{at_} = ({r.type})glean_round_small({at_}, -{km}, {r.ring.lo}, {r.ring.m});"
    | _, _, .flip =>
        s!"{at_} = ({r.type})({r.ring.lo} + (int64_t)((uint64_t)((int64_t){at_} - ({r.ring.lo})) ^ (uint64_t)glean_rest((int64_t)({e}), {r.ring.m})));"
    | _, some mu, .turn =>
        s!"{at_} = ({r.type})glean_round_barrett({r.ring.lo}, -(int64_t){at_} - ({r.ring.lo}), {r.ring.lo}, {r.ring.m}, UINT64_C({mu}));"
    | _, some mu, _ =>
        if smallStep then
          s!"{chk}{at_} = ({r.type})glean_round_small({at_}, {if o == .sub then "-" else ""}(int64_t)({e}), {r.ring.lo}, {r.ring.m});"
        else
          s!"{chk}{at_} = ({r.type})glean_round_barrett({at_}, {if o == .sub then "-" else ""}(int64_t)({e}), {r.ring.lo}, {r.ring.m}, UINT64_C({mu}));"
    | _, none, .turn => s!"{at_} = ({r.type})glean_round({r.ring.lo}, -(int64_t){at_} - ({r.ring.lo}), {r.ring.lo}, {r.ring.m});"
    | _, none, _ =>
        if smallStep then
          s!"{chk}{at_} = ({r.type})glean_round_small({at_}, {if o == .sub then "-" else ""}(int64_t)({e}), {r.ring.lo}, {r.ring.m});"
        else
          s!"{chk}{at_} = ({r.type})glean_round({at_}, {if o == .sub then "-" else ""}(int64_t)({e}), {r.ring.lo}, {r.ring.m});"

/-- without the brackets that stand round all of it -/
def bare (s : String) : String :=
  let l := s.toList
  let rec go (d : Nat) : List Char → Bool
    | [] => false | [')'] => d == 1 | '(' :: r => go (d + 1) r | ')' :: r => d > 1 && go (d - 1) r | _ :: r => d > 0 && go d r
  if l.head? == some '(' && go 0 l then String.ofList (l.drop 1).dropLast else s

/-- exact power-of-two exponent if `e` is a literal `2^k` with `1 <= k <= 62`. -/
def pow2Shift : Ex → Option Nat
  | .num k =>
      if k > 1 then
        let n := k.toNat
        let s := n.log2
        if s >= 1 && s <= 62 && (2 ^ s : Nat) == n then some s else none
      else none
  | _ => none

/-- whether a step contains any nested `each` loop. -/
def St.hasEach : St → Bool
  | .each .. => true
  | .seq s t => s.hasEach || t.hasEach
  | .when _ s | .let _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.hasEach
  | _ => false

mutual
/-- whether every access to borrowed wire `a` in `e` uses a constant literal index `0 <= k < n`. -/
def Ex.constWire (a : String) (n : Nat) : Ex → Bool
  | .num _ | .var _ => true
  | .at b i => constWires a n i && (b != a || match i with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false)
  | .seen _ i => constWires a n i
def constWires (a : String) (n : Nat) : List Ex → Bool
  | [] => true | e :: l => e.constWire a n && constWires a n l
end

def St.constWire (a : String) (n : Nat) : St → Bool
  | .skip => true
  | .act _ b i e => (b != a || match i with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) && constWires a n i && e.constWire a n
  | .swap b i c j =>
      (b != a || match i with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) &&
      (c != a || match j with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) &&
      constWires a n i && constWires a n j
  | .trade b i m c j o =>
      (b != a || match i with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) &&
      (c != a || match j with | [.num k] => decide (0 ≤ k ∧ k < n) | _ => false) &&
      constWires a n i && constWires a n j && m.constWire a n && o.constWire a n
  | .seq s t => s.constWire a n && t.constWire a n
  | .when c s => c.constWire a n && s.constWire a n
  | .let _ e s => e.constWire a n && s.constWire a n
  | .each _ _ e s => e.constWire a n && s.constWire a n
  | .once _ b i c s => (b != a) && constWires a n i && c.constWire a n && s.constWire a n
  | .given _ l _ _ s => constWires a n l && s.constWire a n
  | .lend _ _ s => s.constWire a n

mutual
private def Ex.substVar (x : String) (v : Ex) : Ex → Ex
  | .num k => .num k
  | .var y => if y == x then v else .var y
  | .at a i => .at a (exSubstVars x v i)
  | .seen f i => .seen f (exSubstVars x v i)
private def exSubstVars (x : String) (v : Ex) : List Ex → List Ex
  | [] => []
  | e :: l => Ex.substVar x v e :: exSubstVars x v l
end

private def St.substVar (x : String) (v : Ex) : St → St
  | .skip => .skip
  | .act o a i e => .act o a (exSubstVars x v i) (Ex.substVar x v e)
  | .swap a i b j => .swap a (exSubstVars x v i) b (exSubstVars x v j)
  | .trade a i m b j o => .trade a (exSubstVars x v i) (Ex.substVar x v m) b (exSubstVars x v j) (Ex.substVar x v o)
  | .seq s t => .seq (St.substVar x v s) (St.substVar x v t)
  | .when c s => .when (Ex.substVar x v c) (St.substVar x v s)
  | .let y e s => .let y (Ex.substVar x v e) (if y == x then s else St.substVar x v s)
  | .each u y e s => .each u y (Ex.substVar x v e) (if y == x then s else St.substVar x v s)
  | .once out a i c s => .once out a (exSubstVars x v i) (Ex.substVar x v c) (St.substVar x v s)
  | .given f a r w s => .given f (exSubstVars x v a) r w (St.substVar x v s)
  | .lend a n s => .lend a n (St.substVar x v s)

/-- unroll small constant leaf loops (`1 <= m <= 8`) inside a `borrow` block so `t[j]`
    resolves to literal indices `t[0]..t[m-1]` and scalarizes into private GPU registers. -/
private def St.unrollSmallForWire : St → St
  | .seq s t => .seq s.unrollSmallForWire t.unrollSmallForWire
  | .when c s => .when c s.unrollSmallForWire
  | .let y e s => .let y e s.unrollSmallForWire
  | .each u x (.num m) s =>
      if 1 ≤ m && m ≤ 8 && !s.hasEach then
        let idxs := if u then List.range m.toNat else (List.range m.toNat).reverse
        idxs.foldr (fun j acc => .seq (s.substVar x (.num (Int.ofNat j))) acc) .skip
      else .each u x (.num m) s
  | .lend a n s => .lend a n s.unrollSmallForWire
  | s => s

def St.hasTrade : St → Bool
  | .trade .. => true
  | .seq s t => s.hasTrade || t.hasTrade
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.hasTrade
  | _ => false

def St.hasBranch : St → Bool
  | .when .. | .once .. | .given .. => true
  | .seq s t => s.hasBranch || t.hasBranch
  | .let _ _ s | .each _ _ _ s | .lend _ _ s => s.hasBranch
  | _ => false

-- Inline pure scalar `.let` index aliases (e.g. `let idx = k ^ 10922`, `let p0 = ((i >> 4) << 5) | (i & 15); let p1 = p0 + 16`)
-- and recognize bijective additive-affine `((x * odd) + c) & mask` strictly as a soundness-preserving probe for `St.indepHarvest`.
mutual
private def exNormHarvestIdx (x : String) (m : List (String × Ex)) : Ex → Ex
  | .num k => .num k
  | .var y => (m.lookup y).getD (.var y)
  | .at a i => .at a (exsNormHarvestIdx x m i)
  | .seen f i =>
      let args' := exsNormHarvestIdx x m i
      match f, args' with
      | "&", [.seen "+" [.seen op [u, v], c], .num mask]
      | "&", [.seen "+" [c, .seen op [u, v]], .num mask] =>
          if (op == "*" || op == "mull") && c.reads.isEmpty && !c.hasVar x then
            .seen "&" [.seen "^" [.seen op [u, v], .seen "+" [c, .num 0]], .num mask]
          else .seen f args'
      | _, _ => .seen f args'
private def exsNormHarvestIdx (x : String) (m : List (String × Ex)) : List Ex → List Ex
  | [] => []
  | e :: es => exNormHarvestIdx x m e :: exsNormHarvestIdx x m es
end

private def stNormHarvestIdx (x : String) (m : List (String × Ex)) : St → St
  | .skip => .skip
  | .act o a i e => .act o a (exsNormHarvestIdx x m i) (exNormHarvestIdx x m e)
  | .swap a i b j => .swap a (exsNormHarvestIdx x m i) b (exsNormHarvestIdx x m j)
  | .trade a i dm b j dn =>
      .trade a (exsNormHarvestIdx x m i) (exNormHarvestIdx x m dm) b (exsNormHarvestIdx x m j) (exNormHarvestIdx x m dn)
  | .seq s t => .seq (stNormHarvestIdx x m s) (stNormHarvestIdx x m t)
  | .when c s => .when (exNormHarvestIdx x m c) (stNormHarvestIdx x m s)
  | .let y e s =>
      let e' := exNormHarvestIdx x m e
      if y != x && e'.reads.isEmpty && !e'.names.contains y then
        stNormHarvestIdx x ((y, e') :: m.filter (·.1 != y)) s
      else
        .let y e' (stNormHarvestIdx x (m.filter (·.1 != y)) s)
  | .each u y n s =>
      .each u y (exNormHarvestIdx x m n) (stNormHarvestIdx x (m.filter (·.1 != y)) s)
  | .once u a i c s => .once u a (exsNormHarvestIdx x m i) (exNormHarvestIdx x m c) (stNormHarvestIdx x m s)
  | .given f l r ts s => .given f (exsNormHarvestIdx x m l) r ts (stNormHarvestIdx x m s)
  | .lend a n s => .lend a n (stNormHarvestIdx x m s)

-- Guard `.affineOdd` harvest coordinates (`((x * odd) ^ k) & mask`) against cross-lane wraparound aliasing
-- whenever loop bound `n` is not a literal `0 <= lim <= mask + 1` (mirrors `St.indepHarvestEach`).
mutual
private def exAffineMaskOk (x : String) (n : Ex) : Ex → Bool
  | .num _ | .var _ => true
  | .at _ i => exsAffineMaskOk x n i
  | .seen "&" [lhs, .num mask] | .seen "&" [.num mask, lhs] =>
      let hasMulX : Ex → Bool
        | .seen op [u, v] => ((op == "*" || op == "mull") && (u.hasVar x || v.hasVar x)) || exsHasMulX [u, v]
        | .seen _ args => exsHasMulX args
        | .at _ args => exsHasMulX args
        | _ => false
      let boundOk :=
        if !hasMulX lhs then true
        else match n with
          | .num lim => decide (0 ≤ lim) && decide (lim ≤ mask + 1)
          | _ => false
      boundOk && exAffineMaskOk x n lhs
  | .seen _ i => exsAffineMaskOk x n i
where
  exsHasMulX : List Ex → Bool
    | [] => false
    | e :: es =>
        (match e with
         | .seen op [u, v] => ((op == "*" || op == "mull") && (u.hasVar x || v.hasVar x)) || exsHasMulX [u, v]
         | .seen _ args => exsHasMulX args
         | .at _ args => exsHasMulX args
         | _ => false) || exsHasMulX es
private def exsAffineMaskOk (x : String) (n : Ex) : List Ex → Bool
  | [] => true
  | e :: es => exAffineMaskOk x n e && exsAffineMaskOk x n es
end

private def stAffineMaskOk (x : String) (n : Ex) : St → Bool
  | .skip => true
  | .act _ _ i _ => exsAffineMaskOk x n i
  | .swap _ i _ j => exsAffineMaskOk x n i && exsAffineMaskOk x n j
  | .trade _ i _ _ j _ => exsAffineMaskOk x n i && exsAffineMaskOk x n j
  | .seq s t => stAffineMaskOk x n s && stAffineMaskOk x n t
  | .when _ s | .let _ _ s | .lend _ _ s | .once _ _ _ _ s | .given _ _ _ _ s => stAffineMaskOk x n s
  | .each _ y _ s => if y == x then true else stAffineMaskOk x n s

private def stIndepAll (D : Decl) (x : String) (n : Ex) (s : St) : Bool :=
  s.indep D x ||
  (stAffineMaskOk x n s && (s.indepHarvest D x || s.butterflyIndep D x)) ||
  (let sn := stNormHarvestIdx x [] s; stAffineMaskOk x n sn && sn.indepHarvest D x)

def St.indepCount (D : Decl) : St → Nat
  | .each _ x n s => (if stIndepAll D x n s then 1 else 0) + s.indepCount D
  | .seq s t => s.indepCount D + t.indepCount D
  | .when _ s | .let _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.indepCount D
  | _ => 0

def Look.c (l : Look) (args : List String) : String := fill l.call l.index (args.map bare) ++ ";"
def placeAt (p : Place) (names : Said) (scalars : List (String × Nat)) (optMode : Bool) (a : String) (i : List Ex)
    (env : AbsEnv := []) (tyEnv : List (String × Nat) := []) (bfly : List (String × String × String) := [])
    (cudaRo : CudaReadOpt := {}) : String :=
  match scalars.lookup a, i with
  | some _, [.num k] => s!"{a}_{k}"
  | _, _ => let r := p.decl.reg a; fill r.place r.index (csWith p names scalars optMode env false bfly tyEnv cudaRo i)

private def tradeSideBarrettOrUnit : Ex → Bool
  | .num 1 => true
  | .num mv => (barrettMu mv).isSome
  | _ => false

private def tradeDivSide (v qv rv mVar : String) (e : Ex) : String :=
  match pow2Shift e with
  | some k => s!"({rv} = (int64_t)((uint64_t){v} & ((uint64_t){mVar} - 1u)), {qv} = glean_ashr64({v}, {k}u))"
  | none =>
      match e with
      | .num 1 => s!"({rv} = 0, {qv} = {v})"
      | .num mv =>
          match barrettMu mv with
          | some mu => s!"({qv} = glean_ediv_barrett({v}, UINT64_C({mv}), UINT64_C({mu}), &{rv}))"
          | none => s!"({qv} = glean_ediv({v}, {mVar}, &{rv}))"
      | _ => s!"({qv} = glean_ediv({v}, {mVar}, &{rv}))"

def tradeC (r q : Reg) (aAt bAt mS nS : String) (m eN : Ex) (optMode : Bool := false)
    (posM : Bool := false) (posN : Bool := false) : String :=
  if !optMode then
    s!"GLEAN_TRADE({r.type}, {aAt}, {mS}, {q.type}, {bAt}, {nS});"
  else
  let fitA : Bool :=
    match m, eN with
      | .num mv, .num nv => tradeSideFits r.ring mv nv
      | _, _ => false
  let fitB : Bool :=
    match m, eN with
      | .num mv, .num nv => tradeSideFits q.ring nv mv
      | _, _ => false
  let suf := if fitA && fitB then "_FAB" else if fitA then "_FA" else if fitB then "_FB" else ""
  let bothPos := (m.posLit || posM) && (eN.posLit || posN)
  if bothPos && (tradeSideBarrettOrUnit m || tradeSideBarrettOrUnit eN) then
    let divA := tradeDivSide "a_" "qa_" "r_" "m_" m
    let divB := tradeDivSide "b_" "qb_" "s_" "n_" eN
    s!"GLEAN_TRADE_OPT({r.type}, {aAt}, {mS}, {q.type}, {bAt}, {nS}, {divA}, {divB}, GLEAN_TRADE_BODY{suf});"
  else
  match bothPos, pow2Shift m, pow2Shift eN with
  | true, some km, some kn =>
      s!"GLEAN_TRADE_P2B{suf}({r.type}, {aAt}, {km}u, {mS}, {q.type}, {bAt}, {kn}u, {nS});"
  | true, some km, none =>
      s!"GLEAN_TRADE_P2L{suf}({r.type}, {aAt}, {km}u, {mS}, {q.type}, {bAt}, {nS});"
  | true, none, some kn =>
      s!"GLEAN_TRADE_P2R{suf}({r.type}, {aAt}, {mS}, {q.type}, {bAt}, {kn}u, {nS});"
  | true, none, none =>
      s!"GLEAN_TRADE_POS{suf}({r.type}, {aAt}, {mS}, {q.type}, {bAt}, {nS});"
  | false, _, _ =>
      s!"GLEAN_TRADE({r.type}, {aAt}, {mS}, {q.type}, {bAt}, {nS});"

private def cseSafeNode (f : String) (i : List Ex) : Bool :=
  cseSafeOp f ||
  match f, i with
  | "%", [_, .num m] | "/", [_, .num m] => decide (0 < m)
  | _, _ => false

mutual
private def csePureSafe : Ex → Bool
  | .num _ | .var _ => true
  | .at _ i => csePureSafes i
  | .seen f i => cseSafeNode f i && csePureSafes i
private def csePureSafes : List Ex → Bool
  | [] => true | e :: l => csePureSafe e && csePureSafes l
end

mutual
private def cseCount (target : Ex) : Ex → Nat
  | .num k => if (Ex.num k).eqSyn target then 1 else 0
  | .var y => if (Ex.var y).eqSyn target then 1 else 0
  | .at a i => if (Ex.at a i).eqSyn target then 1 else 0
  | .seen f i =>
      if (Ex.seen f i).eqSyn target then 1
      else if cseSafeNode f i then cseCounts target i else 0
termination_by e => sizeOf e
private def cseCounts (target : Ex) : List Ex → Nat
  | [] => 0 | e :: l => cseCount target e + cseCounts target l
termination_by l => sizeOf l
end

mutual
private def cseCollect : Ex → List Ex
  | .seen f i =>
      if cseSafeNode f i then
        let self := if csePureSafe (Ex.seen f i) then [Ex.seen f i] else []
        self ++ cseCollects i
      else []
  | .at _ i => cseCollects i
  | _ => []
private def cseCollects : List Ex → List Ex
  | [] => [] | e :: l => cseCollect e ++ cseCollects l
end

mutual
private def cseReplace (target : Ex) (x : String) : Ex → Ex
  | .num k => if (Ex.num k).eqSyn target then .var x else .num k
  | .var y => if (Ex.var y).eqSyn target then .var x else .var y
  | .at a i => if (Ex.at a i).eqSyn target then .var x else .at a i
  | .seen f i =>
      if (Ex.seen f i).eqSyn target then .var x
      else if cseSafeNode f i then .seen f (cseReplaces target x i) else .seen f i
termination_by e => sizeOf e
private def cseReplaces (target : Ex) (x : String) : List Ex → List Ex
  | [] => [] | e :: l => cseReplace target x e :: cseReplaces target x l
termination_by l => sizeOf l
end

private def cseDedup : List Ex → List Ex
  | [] => []
  | e :: rest =>
      let tail := cseDedup rest
      if tail.any (·.eqSyn e) then tail else e :: tail

/-- find next fresh `_glean_c{idx}` identifier not colliding with `used` or `cur`. -/
private def cseFreshName (used : List String) (cur : Ex) (startIdx : Nat) : Option (String × Nat) :=
  let rec scan (tries idx : Nat) : Option (String × Nat) :=
    match tries with
    | 0 => none
    | t + 1 =>
        let nm := s!"_glean_c{idx}"
        if used.contains nm || cur.hasVar nm then scan t (idx + 1)
        else some (nm, idx + 1)
  scan 64 startIdx

/-- bottom-up DAG common-subexpression hoisting for pure `fns` & statement expressions
    (proved sound by `glean.cse_subst_val`), capped at `maxTemps` to avoid register spills under `--cuda-occ`. -/
private def cseHoist (e : Ex) (used : List String) (maxTemps : Nat := 12) : List (String × Ex) × Ex :=
  let rec go (fuel : Nat) (cur : Ex) (idx : Nat) (binds : List (String × Ex)) : List (String × Ex) × Ex :=
    match fuel with
    | 0 => (binds.reverse, cur)
    | fuel' + 1 =>
        let cands := (cseDedup (cseCollect cur)).filter fun sub => cseSize sub >= 3 && cseCount sub cur >= 2
        let best := cands.foldl (fun acc sub =>
          match acc with
          | none => some sub
          | some b => if cseSize sub < cseSize b then some sub else some b) none
        match best with
        | none => (binds.reverse, cur)
        | some sub =>
            match cseFreshName used cur idx with
            | none => (binds.reverse, cur)
            | some (name, nextIdx) =>
                go fuel' (cseReplace sub name cur) nextIdx ((name, sub) :: binds)
  go maxTemps e 0 []

-- whether narrowing `int64_t` variable `x` to `int32_t` risks shift-width UB (`(int32_t)x >> 32` or dynamic shift).
mutual
private def exHasShiftRisk (x : String) : Ex → Bool
  | .num _ | .var _ => false
  | .at _ i => exsHasShiftRisk x i
  | .seen ">>" [a, b] | .seen "<<" [a, b] =>
      let badSh := match b with | .num sh => sh < 0 || sh ≥ 31 | _ => true
      (badSh && a.hasValVar x) || exHasShiftRisk x a || exHasShiftRisk x b
  | .seen _ i => exsHasShiftRisk x i
private def exsHasShiftRisk (x : String) : List Ex → Bool
  | [] => false
  | e :: l => exHasShiftRisk x e || exsHasShiftRisk x l
end

private def stHasShiftRisk (x : String) : St → Bool
  | .skip => false
  | .act _ _ i e => exsHasShiftRisk x i || exHasShiftRisk x e
  | .swap _ i _ j => exsHasShiftRisk x i || exsHasShiftRisk x j
  | .trade _ i m _ j n => exsHasShiftRisk x i || exsHasShiftRisk x j || exHasShiftRisk x m || exHasShiftRisk x n
  | .seq s t => stHasShiftRisk x s || stHasShiftRisk x t
  | .when c s => exHasShiftRisk x c || stHasShiftRisk x s
  | .let y e s => exHasShiftRisk x e || (y != x && stHasShiftRisk x s)
  | .each _ y n s => exHasShiftRisk x n || (y != x && stHasShiftRisk x s)
  | .once _ _ i c s => exsHasShiftRisk x i || exHasShiftRisk x c || stHasShiftRisk x s
  | .given _ l _ _ s => exsHasShiftRisk x l || stHasShiftRisk x s
  | .lend _ _ s => stHasShiftRisk x s

/-- choose `int32_t` vs `int64_t` for a hoisted CSE binding using kernel-proved `AbsVal.fitsI32`
    guarded by `noWideI32Risk` and `exHasShiftRisk` across all downstream expressions (never overflows `i32 * i32` or shifts `i32 >> 32`). -/
private def cseEmitBinds (p : Place) (names : Said) (scalars : List (String × Nat)) (env : AbsEnv)
    (binds : List (String × Ex)) (tailExs : List Ex) (pfx sep : String)
    (bfly : List (String × String × String) := []) (tyEnv : List (String × Nat) := [])
    (cudaRo : CudaReadOpt := {}) : String × AbsEnv × List (String × Nat) :=
  let rec go (bs : List (String × Ex)) (curEnv : AbsEnv) (curTy : List (String × Nat)) (acc : String) :
      String × AbsEnv × List (String × Nat) :=
    match bs with
    | [] => (acc, curEnv, curTy)
    | (nm, ex) :: rest =>
        let av := absValEx p.decl curEnv ex
        let nextEnv := (nm, av) :: curEnv
        let remExs := rest.map (·.2) ++ tailExs
        let tyRaw := exCType p curTy ex
        let narrow := tyRaw != 1 && tyRaw != 3 && av.fitsI32 &&
          !(tyRaw == 2 && exsHasShiftRisk nm remExs) &&
          remExs.all (fun e => e.noWideI32Risk nm p.decl nextEnv)
        let (decl, nextTyRank) :=
          match ex with
          | .at a _ =>
              let ra := p.decl.reg a
              let rk : Nat := match ra.type with | "uint32_t" => 1 | "int64_t" => 2 | "uint64_t" => 3 | _ => 0
              (s!"{pfx}const {ra.type} {nm} = {bare (ex.cWith p names scalars true curEnv false bfly curTy cudaRo)};{sep}", rk)
          | _ =>
              if tyRaw == 1 then
                (s!"{pfx}const uint32_t {nm} = (uint32_t)({bare (ex.cWith p names scalars true curEnv true bfly curTy cudaRo)});{sep}", 1)
              else if tyRaw == 3 then
                (s!"{pfx}const uint64_t {nm} = (uint64_t)({bare (ex.cWith p names scalars true curEnv false bfly curTy cudaRo)});{sep}", 3)
              else if narrow then
                (s!"{pfx}const int32_t {nm} = (int32_t)({bare (ex.cWith p names scalars true curEnv false bfly curTy cudaRo)});{sep}", 0)
              else
                (s!"{pfx}const int64_t {nm} = {bare (ex.cWith p names scalars true curEnv false bfly curTy cudaRo)};{sep}", 2)
        let nextTy := (nm, nextTyRank) :: curTy
        go rest nextEnv nextTy (acc ++ decl)
  go binds env tyEnv ""

private def stAtomicExs : St → List Ex
  | .act _ _ i e => e :: i
  | .swap _ i _ j => i ++ j
  | .trade _ i m _ j n => m :: n :: i ++ j
  | _ => []

private def isAtomicSt : St → Bool
  | .act .. | .swap .. | .trade .. => true
  | _ => false

-- collect repeated immutable `shared` N4 slab reads `.at a i` (pure index) for block CSE hoisting.
mutual
private def cseCollectShared (shNames : List String) : Ex → List Ex
  | .at a i =>
      let inner := cseCollectShareds shNames i
      if shNames.contains a && csePureSafes i then (.at a i) :: inner else inner
  | .seen f i => if cseSafeNode f i then cseCollectShareds shNames i else []
  | _ => []
private def cseCollectShareds (shNames : List String) : List Ex → List Ex
  | [] => [] | e :: l => cseCollectShared shNames e ++ cseCollectShareds shNames l
end

mutual
private def cseExCalls : Ex → List String
  | .num _ | .var _ => []
  | .at _ i => cseExCallss i
  | .seen f i => f :: cseExCallss i
private def cseExCallss : List Ex → List String
  | [] => [] | e :: l => cseExCalls e ++ cseExCallss l
end

/-- collect pure CSE subexpressions (and repeated immutable `shared` N4 reads) shared `>= 2` times across a
    straight-line run of atomic statements, strictly invariant w.r.t. every register written anywhere in the run. -/
private def cseHoistBlock (stmts : List St) (used : List String) (startIdx : Nat) (maxTemps : Nat := 8)
    (shNames : List String := []) : List (String × Ex) × List St :=
  let allWrites := (stmts.map St.writes).flatten
  let rec go (fuel idx : Nat) (cur : List St) (binds : List (String × Ex)) : List (String × Ex) × List St :=
    match fuel with
    | 0 => (binds.reverse, cur)
    | fuel' + 1 =>
        let exs := (cur.map stAtomicExs).flatten
        let exprCands := (exs.map cseCollect).flatten
        let shCands := if shNames.isEmpty then [] else (exs.map (cseCollectShared shNames)).flatten
        let allCands := cseDedup (shCands ++ exprCands)
        let cands := allCands.filter fun sub =>
          let isSh := match sub with | .at a _ => shNames.contains a | _ => false
          (isSh || cseSize sub >= 3) && apart allWrites sub.reads &&
          (exs.foldl (fun n e => n + cseCount sub e) 0) >= 2
        let best := cands.foldl (fun acc sub =>
          match acc with
          | none => some sub
          | some b =>
              let subSh := match sub with | .at a _ => shNames.contains a | _ => false
              let bSh := match b with | .at a _ => shNames.contains a | _ => false
              if subSh && !bSh then some sub
              else if bSh && !subSh then some b
              else if cseSize sub < cseSize b then some sub else some b) none
        match best with
        | none => (binds.reverse, cur)
        | some sub =>
            let usedNow := used ++ binds.map (·.1) ++ (cur.map St.allNames).flatten ++ (exs.map cseExCalls).flatten
            let rec pick (tries j : Nat) : Option (String × Nat) :=
              match tries with
              | 0 => none
              | t + 1 =>
                  let nm := s!"_glean_bc{j}"
                  if usedNow.contains nm then pick t (j + 1) else some (nm, j + 1)
            match pick 64 idx with
            | none => (binds.reverse, cur)
            | some (nm, nextIdx) =>
                let cur' := cur.map (fun st => st.substEx sub nm)
                go fuel' nextIdx cur' ((nm, sub) :: binds)
  go maxTemps startIdx stmts []

/-- find 16-byte-aligned 1D `uint32_t`/`int32_t` shared registers (proved safe by `glean.shared_quad_aligned`)
    returning `(reg, byteOffset, elemCount)` for coalesced `glean_ldg128_u32x4` vectorization. -/
private def alignedSharedU32 (p : Place) : List (Reg × Nat × Nat) :=
  let rec go : List (Reg × List String) → Nat → List (Reg × Nat × Nat)
    | [], _ => []
    | (r, szs) :: rest, off =>
        match szs with
        | [s] =>
            match s.toNat? with
            | some cnt =>
                let nextOff := off + cnt * r.octets
                let keep := (r.type == "uint32_t" || r.type == "int32_t") && off % 16 == 0 && cnt % 4 == 0 && cnt ≥ 4
                (if keep then [(r, off, cnt)] else []) ++ go rest nextOff
            | none => []
        | _ =>
            let cellsOpt := szs.foldl (fun acc s => acc.bind fun a => s.toNat?.map (a * ·)) (some 1)
            match cellsOpt with
            | some cnt => go rest (off + cnt * r.octets)
            | none => []
  go p.shared 0

/-- recognize a provably 4-aligned non-negative base index expression (`0`, `4*q`, `q*4`, `q<<2`, `8*q`, `(q<<3)+4`, etc.). -/
private def isAlignedQuadBase : Ex → Bool
  | .num k => k ≥ 0 && k % 4 == 0
  | .seen "*" [.num m, _] | .seen "*" [_, .num m] => m > 0 && m % 4 == 0
  | .seen "<<" [_, .num sh] => 2 ≤ sh && sh ≤ 30
  | .seen "+" [a, b] => isAlignedQuadBase a && isAlignedQuadBase b
  | _ => false

/-- extract `q` when `base` is exactly `4 * q`, `q * 4`, or `q << 2` for `glean_sh_load4_<reg>(sh, q)`. -/
private def quadIdxDiv4 : Ex → Option Ex
  | .seen "*" [.num 4, q] | .seen "*" [q, .num 4] | .seen "<<" [q, .num 2] => some q
  | _ => none

/-- all syntactic forms of `base + lane` for a 4-aligned `base` and `lane ∈ {0, 1, 2, 3}` (including `base | lane`, `+ 0`, and folded `(a + c) + lane`). -/
private def quadLaneForms (base : Ex) (lane : Int) : List Ex :=
  if lane == 0 then
    [base, .seen "+" [base, .num 0], .seen "+" [.num 0, base], .seen "|" [base, .num 0], .seen "|" [.num 0, base]]
  else
    match base with
    | .num k => [.num (k + lane)]
    | .seen "+" [a, .num c] =>
        [.seen "+" [base, .num lane], .seen "+" [.num lane, base],
         .seen "|" [base, .num lane], .seen "|" [.num lane, base],
         .seen "+" [a, .num (c + lane)], .seen "+" [.num (c + lane), a]]
    | .seen "+" [.num c, a] =>
        [.seen "+" [base, .num lane], .seen "+" [.num lane, base],
         .seen "|" [base, .num lane], .seen "|" [.num lane, base],
         .seen "+" [a, .num (c + lane)], .seen "+" [.num (c + lane), a]]
    | _ =>
        [.seen "+" [base, .num lane], .seen "+" [.num lane, base],
         .seen "|" [base, .num lane], .seen "|" [.num lane, base]]

/-- detect contiguous 4-word reads `sh_reg[base + 0..3]` of an aligned `u32`/`i32` shared register
    inside a straight-line atomic block, strictly guarding against RAW hazards on `base` (`apart allWrites base.reads`),
    hoisting ONE `glean_sh_load4_*` / `glean_ldg128_u32x4` load (`LDG.E.128`). -/
private def vecSharedQuad (p : Place) (stmts : List St) (idx : Nat) :
    Option (String × Reg × Ex × List St) :=
  let aligned := alignedSharedU32 p
  if aligned.isEmpty then none
  else
    let allWrites := (stmts.map St.writes).flatten
    let exs := (stmts.map stAtomicExs).flatten
    let rec findReads : Ex → List (String × Ex)
      | .at a [i] => (if aligned.any (·.1.name == a) then [(a, i)] else []) ++ findReads i
      | .at _ is => (is.map findReads).flatten
      | .seen _ is => (is.map findReads).flatten
      | _ => []
    let reads := (exs.map findReads).flatten
    let hasAnyRead (a : String) (forms : List Ex) : Bool :=
      forms.any fun e => reads.any fun (ra, ri) => ra == a && ri.eqSyn e
    let cand := reads.findSome? fun (a, i) =>
      if !isAlignedQuadBase i || !apart allWrites i.reads then none
      else if hasAnyRead a (quadLaneForms i 1) && hasAnyRead a (quadLaneForms i 2) && hasAnyRead a (quadLaneForms i 3) then
        (aligned.find? (·.1.name == a)).map fun (r, _, _) => (r, i)
      else none
    cand.map fun (r, base) =>
      let vnm := s!"_g_v4_{idx}"
      let subLane (cur : List St) (lane : Int) (suf : String) : List St :=
        (quadLaneForms base lane).foldl (fun acc f => acc.map (·.substEx (.at r.name [f]) s!"{vnm}_{suf}")) cur
      let st1 := subLane stmts 0 "x"
      let st2 := subLane st1 1 "y"
      let st3 := subLane st2 2 "z"
      let st4 := subLane st3 3 "w"
      (vnm, r, base, st4)

/-- hoist up to `maxQuads` coalesced 128-bit shared `N4` quad loads (`glean_sh_load4_<world>_<reg>` / `glean_ldg128_u32x4`)
    for a straight-line atomic run or single statement, preserving exact `AbsEnv` and `tyEnv` ranges. -/
private def emitVecSharedQuads (p : Place) (names : Said) (d : String) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String)) (tyEnv : List (String × Nat))
    (cudaRo : CudaReadOpt) (stmts : List St) (startIdx : Nat) (maxQuads : Nat := 2) :
    String × Said × AbsEnv × List (String × Nat) × List St :=
  let rec go (fuel idx : Nat) (curSts : List St) (accDecl : String) (accNames : Said)
      (accEnv : AbsEnv) (accTy : List (String × Nat)) :
      String × Said × AbsEnv × List (String × Nat) × List St :=
    match fuel with
    | 0 => (accDecl, accNames, accEnv, accTy, curSts)
    | fuel' + 1 =>
        match vecSharedQuad p curSts idx with
        | none => (accDecl, accNames, accEnv, accTy, curSts)
        | some (vnm, r, base, stsNext) =>
            let loadCall :=
              match quadIdxDiv4 base with
              | some qEx =>
                  let qC := qEx.cWith p (accNames ++ names) scalars true accEnv false bfly accTy cudaRo
                  s!"glean_sh_load4_{p.name}_{r.name}(sh, (int32_t)({qC}))"
              | none =>
                  let bC := base.cWith p (accNames ++ names) scalars true accEnv false bfly accTy cudaRo
                  s!"glean_ldg128_u32x4((const uint32_t *)&sh->{r.name}[{bC}])"
            let decl := s!"{d}    const glean_u32x4 {vnm} = {loadCall};\n"
            let avR := strengthenAbs (AbsVal.ofRing r.ring)
            let tyR : Nat := if r.type == "uint32_t" then 1 else 0
            let ns := [
              (s!"{vnm}_x", s!"(({r.type}){vnm}.x)"),
              (s!"{vnm}_y", s!"(({r.type}){vnm}.y)"),
              (s!"{vnm}_z", s!"(({r.type}){vnm}.z)"),
              (s!"{vnm}_w", s!"(({r.type}){vnm}.w)")
            ]
            let es := [(s!"{vnm}_x", avR), (s!"{vnm}_y", avR), (s!"{vnm}_z", avR), (s!"{vnm}_w", avR)]
            let ts := [(s!"{vnm}_x", tyR), (s!"{vnm}_y", tyR), (s!"{vnm}_z", tyR), (s!"{vnm}_w", tyR)]
            go fuel' (idx + 1) stsNext (accDecl ++ decl) (ns ++ accNames) (es ++ accEnv) (ts ++ accTy)
  go maxQuads startIdx stmts "" [] env tyEnv

/-- split flat statements into maximal straight-line runs of atomic statements vs non-atomic statements. -/
private def splitAtomicRuns : List St → List (Bool × List St)
  | [] => []
  | s :: rest =>
      if isAtomicSt s then
        match splitAtomicRuns rest with
        | (true, run) :: tail => (true, s :: run) :: tail
        | other => (true, [s]) :: other
      else (false, [s]) :: splitAtomicRuns rest

/-- whether variable `x` is referenced free in `s` (respecting inner `let` / `each` shadowing). -/
private def stUsesVar (x : String) : St → Bool
  | .skip => false
  | .act _ _ i e => (namess i).contains x || e.names.contains x
  | .swap _ i _ j => (namess i).contains x || (namess j).contains x
  | .trade _ i m _ j o => (namess i).contains x || m.names.contains x || (namess j).contains x || o.names.contains x
  | .seq s t => stUsesVar x s || stUsesVar x t
  | .when c s => c.names.contains x || stUsesVar x s
  | .let y e s => e.names.contains x || (if y == x then false else stUsesVar x s)
  | .each _ y e s => e.names.contains x || (if y == x then false else stUsesVar x s)
  | .once _ _ i c s => (namess i).contains x || c.names.contains x || stUsesVar x s
  | .given _ a _ _ s => (namess a).contains x || stUsesVar x s
  | .lend _ _ s => stUsesVar x s

-- collect all nested-register reads `.at b [idx]` inside `e` (excluding `dst`).
mutual
private def collectNestReads (p : Place) (dst : String) : Ex → List Ex
  | .at b i =>
      let inner := collectNestReadss p dst i
      if b != dst && p.nests.contains b && i.length == 1 then (.at b i) :: inner else inner
  | .seen _ i => collectNestReadss p dst i
  | _ => []
private def collectNestReadss (p : Place) (dst : String) : List Ex → List Ex
  | [] => []
  | e :: l => collectNestReads p dst e ++ collectNestReadss p dst l
end

-- count exact syntactic occurrences of `target` anywhere inside `e`.
mutual
private def countSynAll (target : Ex) : Ex → Nat
  | .num k => if (Ex.num k).eqSyn target then 1 else 0
  | .var y => if (Ex.var y).eqSyn target then 1 else 0
  | .at a i => if (Ex.at a i).eqSyn target then 1 else countSynAlls target i
  | .seen f i => if (Ex.seen f i).eqSyn target then 1 else countSynAlls target i
private def countSynAlls (target : Ex) : List Ex → Nat
  | [] => 0
  | e :: l => countSynAll target e + countSynAlls target l
end

-- replace all exact syntactic occurrences of `target` with `.var nm` anywhere inside `e`.
mutual
private def substSynAll (target : Ex) (nm : String) : Ex → Ex
  | .num k => if (Ex.num k).eqSyn target then .var nm else .num k
  | .var y => if (Ex.var y).eqSyn target then .var nm else .var y
  | .at a i => if (Ex.at a i).eqSyn target then .var nm else .at a (substSynAlls target nm i)
  | .seen f i => if (Ex.seen f i).eqSyn target then .var nm else .seen f (substSynAlls target nm i)
private def substSynAlls (target : Ex) (nm : String) : List Ex → List Ex
  | [] => []
  | e :: l => substSynAll target nm e :: substSynAlls target nm l
end

/-- hoist repeated nested-register reads (`>= 2` occurrences across `[idxEx, rhsEx]`, avoiding collisions with `used`). -/
private def hoistNestReads (p : Place) (dst : String) (idxEx rhsEx : Ex) (used : List String) : List (String × Ex) × Ex × Ex :=
  let rec pickFresh (tries idx : Nat) (taken : List String) : Option (String × Nat) :=
    match tries with
    | 0 => none
    | t + 1 =>
        let nm := s!"_gn_r{idx}"
        if taken.contains nm then pickFresh t (idx + 1) taken else some (nm, idx + 1)
  let rec go (fuel idx : Nat) (curI curE : Ex) (binds : List (String × Ex)) : List (String × Ex) × Ex × Ex :=
    match fuel with
    | 0 => (binds.reverse, curI, curE)
    | fuel' + 1 =>
        let cands := cseDedup (collectNestReads p dst curI ++ collectNestReads p dst curE)
        let hit := cands.find? fun sub => countSynAll sub curI + countSynAll sub curE ≥ 2
        match hit with
        | none => (binds.reverse, curI, curE)
        | some sub =>
            let taken := used ++ binds.map (·.1) ++ curI.names ++ curE.names
            match pickFresh 64 idx taken with
            | none => (binds.reverse, curI, curE)
            | some (nm, nextIdx) =>
                go fuel' nextIdx (substSynAll sub nm curI) (substSynAll sub nm curE) ((nm, sub) :: binds)
  go 4 0 idxEx rhsEx []

/-- bulk-8 cache-line lowering (`glean_nest_act_block8*` / `glean_nest_get_block8_direct`) for linear 0-based `each`
    sweeps over 64-bit `world nested` registers in `--opt` mode (const-update, nest-to-nest, and nest-to-cursor reduction). -/
private def nestBulk8LoopC (p : Place) (names : Said) (d : String) (k : Nat) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String)) (tyEnv : List (String × Nat))
    (x : String) (bound : Ex) (body : St) : Option String :=
  if !p.nested then none
  else
    match body.flat with
    | [.act o dst dstIdx rhs] =>
        if o != .add && o != .sub && o != .flip then none
        else
          let actCode : Nat := match o with | .add => 0 | .sub => 1 | .flip => 2 | .turn => 3
          let actOp : String := match o with | .add => "+" | .sub => "-" | .flip => "^" | .turn => "+"
          let rDst := p.decl.reg dst
          let endC := bound.cWith p names scalars true env false bfly tyEnv
          -- Pattern 1: `each v < N { dst[v] (+|-|^)= inv_expr }` (`dst` is 64-bit whole nest register)
          if p.nests.contains dst && whole rDst && rDst.octets == 8 && dstIdx == [.var x] &&
             !rhs.names.contains x && !rhs.reads.contains dst then
            let dKey := nestName dst
            let valC := rhs.cWith p names scalars true env false bfly tyEnv
            some (
              s!"{d}\{\n" ++
              s!"{d}    const int64_t end{k} = (int64_t)({endC});\n" ++
              s!"{d}    const uint64_t val{k} = (uint64_t)({valC});\n" ++
              s!"{d}    if (end{k} > 0 && val{k} != 0u) \{\n" ++
              s!"{d}        const uint64_t uend{k} = (uint64_t)end{k}, blks{k} = uend{k} >> 3;\n" ++
              s!"#ifdef GLEAN_NEST_HERE\n" ++
              s!"{d}        glean_nest * const gn{k} = gn_of(w);\n" ++
              s!"{d}        if (blks{k}) glean_nest_act_const_blocks_u64_direct(gn{k}, UINT64_C({dKey}), blks{k}, val{k}, {actCode});\n" ++
              s!"{d}        for (uint64_t v{k} = blks{k} << 3; v{k} < uend{k}; v{k}++) \{\n" ++
              s!"{d}            uint64_t * const dp{k} = glean_nest_put_direct(gn{k}, UINT64_C({dKey}), v{k});\n" ++
              s!"{d}            *dp{k} = *dp{k} {actOp} val{k};\n" ++
              s!"{d}        }\n" ++
              s!"#else\n" ++
              s!"{d}        const uint64_t buf{k}[8] = \{ val{k}, val{k}, val{k}, val{k}, val{k}, val{k}, val{k}, val{k} };\n" ++
              s!"{d}        for (uint64_t blk{k} = 0; blk{k} < blks{k}; blk{k}++)\n" ++
              s!"{d}            glean_nest_act_block8(w, UINT64_C({dKey}), blk{k}, buf{k}, {actCode});\n" ++
              s!"{d}        for (uint64_t v{k} = blks{k} << 3; v{k} < uend{k}; v{k}++) \{\n" ++
              s!"{d}            uint64_t * const dp{k} = glean_nest_put(w, UINT64_C({dKey}), v{k});\n" ++
              s!"{d}            *dp{k} = *dp{k} {actOp} val{k};\n" ++
              s!"{d}        }\n" ++
              s!"#endif\n" ++
              s!"{d}    }\n" ++
              s!"{d}}\n")
          -- Pattern 2: `each v < N { dst[v] (+|-|^)= src[v] }` (both 64-bit whole nest registers, `src != dst`)
          else if p.nests.contains dst && whole rDst && rDst.octets == 8 && dstIdx == [.var x] then
            match rhs with
            | .at src [.var x'] =>
                let rSrc := p.decl.reg src
                if x' == x && src != dst && p.nests.contains src && whole rSrc && rSrc.octets == 8 then
                  let dKey := nestName dst
                  let sKey := nestName src
                  some (
                    s!"{d}\{\n" ++
                    s!"{d}    const int64_t end{k} = (int64_t)({endC});\n" ++
                    s!"{d}    if (end{k} > 0) \{\n" ++
                    s!"{d}        const uint64_t uend{k} = (uint64_t)end{k}, blks{k} = uend{k} >> 3;\n" ++
                    s!"#ifdef GLEAN_NEST_HERE\n" ++
                    s!"{d}        glean_nest * const gn{k} = gn_of(w);\n" ++
                    s!"{d}        for (uint64_t blk{k} = 0; blk{k} < blks{k}; blk{k}++) \{\n" ++
                    s!"{d}            const uint64_t * const sp{k} = glean_nest_get_block8_direct(gn{k}, UINT64_C({sKey}), blk{k});\n" ++
                    s!"{d}            if (!sp{k}) continue;\n" ++
                    s!"{d}            const uint64_t sv{k}[8] = \{ sp{k}[0], sp{k}[1], sp{k}[2], sp{k}[3], sp{k}[4], sp{k}[5], sp{k}[6], sp{k}[7] };\n" ++
                    s!"{d}            glean_nest_act_block8_direct(gn{k}, UINT64_C({dKey}), blk{k}, sv{k}, {actCode});\n" ++
                    s!"{d}        }\n" ++
                    s!"{d}        for (uint64_t v{k} = blks{k} << 3; v{k} < uend{k}; v{k}++) \{\n" ++
                    s!"{d}            const uint64_t sv{k} = glean_nest_get_direct(gn{k}, UINT64_C({sKey}), v{k});\n" ++
                    s!"{d}            if (sv{k}) \{\n" ++
                    s!"{d}                uint64_t * const dp{k} = glean_nest_put_direct(gn{k}, UINT64_C({dKey}), v{k});\n" ++
                    s!"{d}                *dp{k} = *dp{k} {actOp} sv{k};\n" ++
                    s!"{d}            }\n" ++
                    s!"{d}        }\n" ++
                    s!"#else\n" ++
                    s!"{d}        for (uint64_t blk{k} = 0; blk{k} < blks{k}; blk{k}++) \{\n" ++
                    s!"{d}            const uint64_t base{k} = blk{k} << 3;\n" ++
                    s!"{d}            const uint64_t sv{k}[8] = \{\n" ++
                    s!"{d}                glean_nest_get(w, UINT64_C({sKey}), base{k} + 0u), glean_nest_get(w, UINT64_C({sKey}), base{k} + 1u),\n" ++
                    s!"{d}                glean_nest_get(w, UINT64_C({sKey}), base{k} + 2u), glean_nest_get(w, UINT64_C({sKey}), base{k} + 3u),\n" ++
                    s!"{d}                glean_nest_get(w, UINT64_C({sKey}), base{k} + 4u), glean_nest_get(w, UINT64_C({sKey}), base{k} + 5u),\n" ++
                    s!"{d}                glean_nest_get(w, UINT64_C({sKey}), base{k} + 6u), glean_nest_get(w, UINT64_C({sKey}), base{k} + 7u)\n" ++
                    s!"{d}            };\n" ++
                    s!"{d}            glean_nest_act_block8(w, UINT64_C({dKey}), blk{k}, sv{k}, {actCode});\n" ++
                    s!"{d}        }\n" ++
                    s!"{d}        for (uint64_t v{k} = blks{k} << 3; v{k} < uend{k}; v{k}++) \{\n" ++
                    s!"{d}            const uint64_t sv{k} = glean_nest_get(w, UINT64_C({sKey}), v{k});\n" ++
                    s!"{d}            if (sv{k}) \{\n" ++
                    s!"{d}                uint64_t * const dp{k} = glean_nest_put(w, UINT64_C({dKey}), v{k});\n" ++
                    s!"{d}                *dp{k} = *dp{k} {actOp} sv{k};\n" ++
                    s!"{d}            }\n" ++
                    s!"{d}        }\n" ++
                    s!"#endif\n" ++
                    s!"{d}    }\n" ++
                    s!"{d}}\n")
                else none
            | _ => none
          -- Pattern 3: `each v < N { sum[inv_idx] (+|-|^)= src[v] }` (bulk-8 nest-to-cursor 64-bit reduction)
          else if !p.nests.contains dst && whole rDst && rDst.octets == 8 &&
                  !(namess dstIdx).contains x && !(dstIdx.any fun ie => ie.reads.contains dst) then
            match rhs with
            | .at src [.var x'] =>
                let rSrc := p.decl.reg src
                if x' == x && p.nests.contains src && whole rSrc && rSrc.octets == 8 then
                  let sKey := nestName src
                  let accOp : String := if o == .flip then "^" else "+"
                  let isXor : Nat := if o == .flip then 1 else 0
                  let dstAt := placeAt p names scalars true dst dstIdx env tyEnv bfly
                  some (
                    s!"{d}\{\n" ++
                    s!"{d}    const int64_t end{k} = (int64_t)({endC});\n" ++
                    s!"{d}    if (end{k} > 0) \{\n" ++
                    s!"{d}        const uint64_t uend{k} = (uint64_t)end{k};\n" ++
                    s!"{d}        uint64_t acc{k} = 0u;\n" ++
                    s!"#ifdef GLEAN_NEST_HERE\n" ++
                    s!"{d}        const uint64_t blks{k} = uend{k} >> 3;\n" ++
                    s!"{d}        glean_nest * const gn{k} = gn_of(w);\n" ++
                    s!"{d}        if (blks{k}) acc{k} = glean_nest_sum_blocks_u64_direct(gn{k}, UINT64_C({sKey}), blks{k}, {isXor});\n" ++
                    s!"{d}        for (uint64_t v{k} = blks{k} << 3; v{k} < uend{k}; v{k}++)\n" ++
                    s!"{d}            acc{k} {accOp}= glean_nest_get_direct(gn{k}, UINT64_C({sKey}), v{k});\n" ++
                    s!"#else\n" ++
                    s!"{d}        for (uint64_t v{k} = 0; v{k} < uend{k}; v{k}++)\n" ++
                    s!"{d}            acc{k} {accOp}= glean_nest_get(w, UINT64_C({sKey}), v{k});\n" ++
                    s!"#endif\n" ++
                    s!"{d}        {dstAt} = ({rDst.type})((uint64_t){dstAt} {actOp} acc{k});\n" ++
                    s!"{d}    }\n" ++
                    s!"{d}}\n")
                else none
            | _ => none
          else none
    | _ => none

mutual
def St.cAtom (p : Place) (names : Said) (d : String) (scalars : List (String × Nat)) (optMode : Bool) (env : AbsEnv)
    (cudaOcc : Bool := false) (bfly : List (String × String × String) := []) (tyEnv : List (String × Nat) := [])
    (cudaRo : CudaReadOpt := {}) : St → String
  | .act o a i e =>
      let r := p.decl.reg a
      if optMode && p.nests.contains a then
        match i with
        | [idxEx] =>
            let usedNr := names.map (·.1) ++ names.map (·.2) ++ e.names ++ idxEx.names ++ [a]
            let (nrBinds, idxEx', e') := hoistNestReads p a idxEx e usedNr
            let emitNest (curEnv : AbsEnv) (curTy : List (String × Nat)) (nrDecls : String) (pad : String) : String :=
              let idxC := idxEx'.cWith p names scalars true curEnv false bfly curTy cudaRo
              let key := nestName a
              let rhsC := e'.cWith p names scalars true curEnv false bfly curTy cudaRo
              let avEx := absValEx p.decl curEnv e'
              if whole r && (o == .add || o == .sub || o == .flip) && (r.octets == 8 || r.octets == 4) then
                let u := if r.octets == 8 then "uint64_t" else "uint32_t"
                let opS := match o with | .add => "+" | .sub => "-" | .flip => "^" | .turn => "+"
                s!"{d}\{\n{nrDecls}{pad}const {u} _gn_v = ({u})({rhsC});\n{pad}if (_gn_v != 0u) \{\n{pad}    uint64_t * const _gn_p = glean_nest_put(w, UINT64_C({key}), (uint64_t)({idxC}));\n{pad}    (*_gn_p) = ({r.type})(({u})(*_gn_p) {opS} _gn_v);\n{pad}}\n{d}}\n"
              else
                s!"{d}\{\n{nrDecls}{pad}uint64_t * const _gn_p = glean_nest_put(w, UINT64_C({key}), (uint64_t)({idxC}));\n{pad}{r.change o "(*_gn_p)" rhsC true avEx}\n{d}}\n"
            let (nrDecls, nrEnv, nrTy) := nrBinds.foldl (fun (accS, accE, accT) (nm, sub) =>
              let (tyStr, tyRank, avSub) :=
                match sub with
                | .at b _ =>
                    let rb := p.decl.reg b
                    let rk : Nat := match rb.type with | "uint32_t" => 1 | "int64_t" => 2 | "uint64_t" => 3 | _ => 0
                    (rb.type, rk, strengthenAbs (AbsVal.ofRing rb.ring))
                | _ => ("int64_t", 2, AbsVal.top)
              let subC := sub.cWith p names scalars true accE false bfly accT cudaRo
              (accS ++ s!"{d}    const {tyStr} {nm} = {subC};\n", (nm, avSub) :: accE, (nm, tyRank) :: accT))
              ("", env, tyEnv)
            emitNest nrEnv nrTy nrDecls (d ++ "    ")
        | _ =>
            let at_ := placeAt p names scalars true a i env tyEnv bfly cudaRo
            let avEx := absValEx p.decl env e
            s!"{d}{r.change o at_ (e.cWith p names scalars true env false bfly tyEnv cudaRo) true avEx}\n"
      else
      let at_ := placeAt p names scalars optMode a i env tyEnv bfly cudaRo
      let isW32 := whole r && (r.type == "uint32_t" || r.type == "int32_t")
      if !optMode then
        s!"{d}{r.change o at_ (e.cWith p names scalars false env false bfly tyEnv cudaRo) false}\n"
      else
        let used := names.map (·.1) ++ names.map (·.2) ++ e.names ++ namess i ++ [a]
        let cseCap := if cudaOcc then (4 - min 4 (env.length / 3)) else 12
        let (binds, finalEx) := cseHoist e used cseCap
        let emitAct (ex0 : Ex) (curEnv : AbsEnv) (curTy : List (String × Nat)) (pad : String) : String :=
          let ex := stripWholeTargetMask r o ex0
          match o, isW32, (matchLop3 ex).isNone, matchFlipLop3 ex with
          | .flip, true, true, some (lb, lc, imm) =>
              let bS := lb.cWith p names scalars true curEnv true bfly curTy cudaRo
              let cS := lc.cWith p names scalars true curEnv true bfly curTy cudaRo
              s!"{pad}{at_} = ({r.type})glean_lop3_u32((uint32_t){at_}, (uint32_t)({bS}), (uint32_t)({cS}), {hexByteU imm});\n"
          | _, _, _, _ =>
              let rhsU32 := isW32 && match ex with | .seen f _ => isBitwiseOp f | _ => false
              let avEx := absValEx p.decl curEnv ex
              s!"{pad}{r.change o at_ (ex.cWith p names scalars true curEnv rhsU32 bfly curTy cudaRo) true avEx}\n"
        if binds.isEmpty then
          emitAct finalEx env tyEnv d
        else
          let (decls, env', ty') := cseEmitBinds p names scalars env binds [finalEx] s!"{d}    " "\n" bfly tyEnv cudaRo
          s!"{d}\{\n{decls}{emitAct finalEx env' ty' (d ++ "    ")}{d}}\n"
  | .swap a i b j =>
      if optMode && p.nests.contains a && p.nests.contains b then
        match i, j with
        | [ia], [ib] =>
            let iaC := ia.cWith p names scalars true env false bfly tyEnv cudaRo
            let ibC := ib.cWith p names scalars true env false bfly tyEnv cudaRo
            let kA := nestName a; let kB := nestName b
            s!"{d}\{\n{d}    const uint64_t _gn_a = (uint64_t)({iaC}), _gn_b = (uint64_t)({ibC});\n{d}    const uint64_t _gn_va = glean_nest_get(w, UINT64_C({kA}), _gn_a), _gn_vb = glean_nest_get(w, UINT64_C({kB}), _gn_b);\n{d}    if (_gn_va != _gn_vb) \{ *glean_nest_put(w, UINT64_C({kA}), _gn_a) = _gn_vb; *glean_nest_put(w, UINT64_C({kB}), _gn_b) = _gn_va; }\n{d}}\n"
        | _, _ =>
            let r := p.decl.reg a
            s!"{d}GLEAN_SWAP({r.type}, {placeAt p names scalars optMode a i env tyEnv bfly cudaRo}, {placeAt p names scalars optMode b j env tyEnv bfly cudaRo});\n"
      else
        let r := p.decl.reg a
        s!"{d}GLEAN_SWAP({r.type}, {placeAt p names scalars optMode a i env tyEnv bfly cudaRo}, {placeAt p names scalars optMode b j env tyEnv bfly cudaRo});\n"
  | .trade a i m b j o =>
      let r := p.decl.reg a; let q := p.decl.reg b
      let avM := absValEx p.decl env m
      let avN := absValEx p.decl env o
      let posM := avM.bounded && 0 < avM.lo
      let posN := avN.bounded && 0 < avN.lo
      let line := tradeC r q (placeAt p names scalars optMode a i env tyEnv bfly cudaRo) (placeAt p names scalars optMode b j env tyEnv bfly cudaRo)
        (m.cWith p names scalars optMode env false bfly tyEnv cudaRo) (o.cWith p names scalars optMode env false bfly tyEnv cudaRo) m o optMode posM posN
      s!"{d}{line}\n"
  | _ => ""
end

/-- prune zero, unit, negated-unit, and power-of-two shift terms in modular Koopman matrix rows. -/
private def emitMulTerm (lit : String) (ringM c : Int) (var : String) : Option (Bool × String) :=
  let c' := ((c % ringM) + ringM) % ringM
  if c' == 0 then none
  else if c' == 1 then some (true, var)
  else if c' == ringM - 1 then some (false, var)
  else
    match pow2Shift (.num c') with
    | some s => some (true, s!"({var} << {s}u)")
    | none =>
        let negC := ringM - c'
        match pow2Shift (.num negC) with
        | some s => some (false, s!"({var} << {s}u)")
        | none => some (true, s!"{lit}({c'}) * {var}")

/-- format a pruned modular linear/affine row expression (`+ 0`, `* 0`, `* 1`, `* -1`, `* 2^s` simplified). -/
private def emitLinExpr (lit : String) (ringM : Int) (terms : List (Int × String)) (dc : Int) : String :=
  let ts0 := terms.filterMap fun (c, v) => emitMulTerm lit ringM c v
  let dc' := ((dc % ringM) + ringM) % ringM
  let ts :=
    if dc' == 0 then ts0
    else if ringM - dc' > 0 && ringM - dc' < 2 ^ 31 && ringM - dc' < dc' then
      ts0 ++ [(false, s!"{lit}({ringM - dc'})")]
    else ts0 ++ [(true, s!"{lit}({dc'})")]
  match ts with
  | [] => "0u"
  | (true, h) :: rest =>
      rest.foldl (fun acc (pos, s) => if pos then s!"{acc} + {s}" else s!"{acc} - {s}") h
  | (false, h) :: rest =>
      rest.foldl (fun acc (pos, s) => if pos then s!"{acc} + {s}" else s!"{acc} - {s}") s!"(0u - {h})"

/-- emit `O(1)` compile-time or `O(log K)` runtime modular `Aff2` (`SL(2)` / `ASL(2)`) lowering for one 2-channel pair,
    with sparse zero/identity/shift pruning and O(1) symbolic unipotent shear fast-path. -/
private def truncI32Bound (k : Int) : Int :=
  let m32 : Int := 4294967296
  let u := ((k % m32) + m32) % m32
  if u ≥ 2147483648 then u - m32 else u

private def emitAff2PairC (p : Place) (names : Said) (d : String) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String))
    (a : String) (i : List Ex) (b : String) (j : List Ex) (aff : Aff2) (bound : Ex)
    (boundI32 : Bool := false) : String :=
  let ra := p.decl.reg a
  let u := if ra.type == "int64_t" || ra.type == "uint64_t" then "uint64_t" else "uint32_t"
  let lit := if u == "uint64_t" then "UINT64_C" else "UINT32_C"
  let aAt := placeAt p names scalars true a i env [] bfly
  let bAt := placeAt p names scalars true b j env [] bfly
  let hasOff := aff.da != 0 || aff.db != 0
  match bound with
  | .num kRaw =>
      let k := if boundI32 then truncI32Bound kRaw else kRaw
      if k ≤ 0 then ""
      else
        let ak := aff.powMod k.toNat ra.ring.m
        let m := ra.ring.m
        let a00 := ((ak.m.a % m) + m) % m
        let a01 := ((ak.m.b % m) + m) % m
        let a10 := ((ak.m.c % m) + m) % m
        let a11 := ((ak.m.d % m) + m) % m
        let da := ((ak.da % m) + m) % m
        let db := ((ak.db % m) + m) % m
        let idA := a00 == 1 && a01 == 0 && da == 0
        let idB := a10 == 0 && a11 == 1 && db == 0
        if idA && idB then ""
        else
          let needA := (!idA && a00 != 0) || (!idB && a10 != 0)
          let needB := (!idA && a01 != 0) || (!idB && a11 != 0)
          let loads :=
            (if needA then s!"{d}    const {u} va_ = ({u}){aAt};\n" else "") ++
            (if needB then s!"{d}    const {u} vb_ = ({u}){bAt};\n" else "")
          let stA := if idA then "" else
            s!"{d}    {aAt} = ({ra.type})({emitLinExpr lit m [(a00, "va_"), (a01, "vb_")] da});\n"
          let stB := if idB then "" else
            s!"{d}    {bAt} = ({ra.type})({emitLinExpr lit m [(a10, "va_"), (a11, "vb_")] db});\n"
          s!"{d}\{\n{loads}{stA}{stB}{d}}\n"
  | _ =>
      let a0 := aff.mod ra.ring.m
      let bCRaw := bound.cWith p names scalars true env false bfly
      let bC := if boundI32 then s!"(int32_t)({bCRaw})" else bCRaw
      if !hasOff && a0.m.a == 1 && a0.m.d == 1 && a0.m.c == 0 then
        -- O(1) symbolic upper-triangular unipotent shear: [[1, b], [0, 1]]^K = [[1, K*b], [0, 1]]
        if a0.m.b == 0 then ""
        else
          let coef := match emitMulTerm lit ra.ring.m a0.m.b "g_n_" with
            | some (true, s) => s!" + ({u})({s}) * ({u}){bAt}"
            | some (false, s) => s!" - ({u})({s}) * ({u}){bAt}"
            | none => ""
          s!"{d}\{\n{d}    const int64_t g_k_ = (int64_t)({bC});\n{d}    const {u} g_n_ = (g_k_ > 0) ? ({u})g_k_ : 0u;\n{d}    {aAt} = ({ra.type})(({u}){aAt}{coef});\n{d}}\n"
      else if !hasOff && a0.m.a == 1 && a0.m.d == 1 && a0.m.b == 0 then
        -- O(1) symbolic lower-triangular unipotent shear: [[1, 0], [c, 1]]^K = [[1, 0], [K*c, 1]]
        if a0.m.c == 0 then ""
        else
          let coef := match emitMulTerm lit ra.ring.m a0.m.c "g_n_" with
            | some (true, s) => s!" + ({u})({s}) * ({u}){aAt}"
            | some (false, s) => s!" - ({u})({s}) * ({u}){aAt}"
            | none => ""
          s!"{d}\{\n{d}    const int64_t g_k_ = (int64_t)({bC});\n{d}    const {u} g_n_ = (g_k_ > 0) ? ({u})g_k_ : 0u;\n{d}    {bAt} = ({ra.type})(({u}){bAt}{coef});\n{d}}\n"
      else if !hasOff then
        s!"{d}\{\n" ++
        s!"{d}    const int64_t _kt = (int64_t)({bC});\n" ++
        s!"{d}    if (_kt > 0) \{\n" ++
        s!"{d}        {u} _kx = ({u}){aAt}, _ky = ({u}){bAt};\n" ++
        s!"{d}        glean_sl2_jump_{if u == "uint64_t" then "u64" else "u32"}(&_kx, &_ky, {lit}({a0.m.a}), {lit}({a0.m.b}), {lit}({a0.m.c}), {lit}({a0.m.d}), 0u, 0u, _kt);\n" ++
        s!"{d}        {aAt} = ({ra.type})_kx; {bAt} = ({ra.type})_ky;\n" ++
        s!"{d}    }\n" ++
        s!"{d}}\n"
      else
        s!"{d}\{\n" ++
        s!"{d}    const int64_t _kt = (int64_t)({bC});\n" ++
        s!"{d}    if (_kt > 0) \{\n" ++
        s!"{d}        {u} _kx = ({u}){aAt}, _ky = ({u}){bAt};\n" ++
        s!"{d}        glean_sl2_jump_{if u == "uint64_t" then "u64" else "u32"}(&_kx, &_ky, {lit}({a0.m.a}), {lit}({a0.m.b}), {lit}({a0.m.c}), {lit}({a0.m.d}), {lit}({a0.da}), {lit}({a0.db}), _kt);\n" ++
        s!"{d}        {aAt} = ({ra.type})_kx; {bAt} = ({ra.type})_ky;\n" ++
        s!"{d}    }\n" ++
        s!"{d}}\n"

/-- emit shared-exponent `O(log K)` lowering when both blocks of an `SL(2)×SL(2)` pair have identical `Aff2` & ring. -/
private def emitAff2PairSameC (p : Place) (names : Said) (d : String) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String))
    (a1 : String) (i1 : List Ex) (b1 : String) (j1 : List Ex)
    (a2 : String) (i2 : List Ex) (b2 : String) (j2 : List Ex)
    (aff : Aff2) (bound : Ex) (boundI32 : Bool := false) : String :=
  let ra := p.decl.reg a1
  let u := if ra.type == "int64_t" || ra.type == "uint64_t" then "uint64_t" else "uint32_t"
  let lit := if u == "uint64_t" then "UINT64_C" else "UINT32_C"
  let a1At := placeAt p names scalars true a1 i1 env [] bfly
  let b1At := placeAt p names scalars true b1 j1 env [] bfly
  let a2At := placeAt p names scalars true a2 i2 env [] bfly
  let b2At := placeAt p names scalars true b2 j2 env [] bfly
  let hasOff := aff.da != 0 || aff.db != 0
  let a0 := aff.mod ra.ring.m
  let bCRaw := bound.cWith p names scalars true env false bfly
  let bC := if boundI32 then s!"(int32_t)({bCRaw})" else bCRaw
  let suf := if u == "uint64_t" then "u64" else "u32"
  let md0 := if hasOff then s!"{lit}({a0.da})" else "0u"
  let md1 := if hasOff then s!"{lit}({a0.db})" else "0u"
  let addRd0 := if hasOff then " + _km.rd0" else ""
  let addRd1 := if hasOff then " + _km.rd1" else ""
  s!"{d}\{\n" ++
  s!"{d}    const glean_sl2_mat_{suf} _km = glean_sl2_pow_{suf}({lit}({a0.m.a}), {lit}({a0.m.b}), {lit}({a0.m.c}), {lit}({a0.m.d}), {md0}, {md1}, (int64_t)({bC}));\n" ++
  s!"{d}    \{\n" ++
  s!"{d}        const {u} va_ = ({u}){a1At}, vb_ = ({u}){b1At};\n" ++
  s!"{d}        {a1At} = ({ra.type})(_km.r00 * va_ + _km.r01 * vb_{addRd0});\n" ++
  s!"{d}        {b1At} = ({ra.type})(_km.r10 * va_ + _km.r11 * vb_{addRd1});\n" ++
  s!"{d}    }\n" ++
  s!"{d}    \{\n" ++
  s!"{d}        const {u} va_ = ({u}){a2At}, vb_ = ({u}){b2At};\n" ++
  s!"{d}        {a2At} = ({ra.type})(_km.r00 * va_ + _km.r01 * vb_{addRd0});\n" ++
  s!"{d}        {b2At} = ({ra.type})(_km.r10 * va_ + _km.r11 * vb_{addRd1});\n" ++
  s!"{d}    }\n" ++
  s!"{d}}\n"

private def emitMat4RowTerms (lit : String) (ringM c0 c1 c2 c3 dc : Int) : String :=
  emitLinExpr lit ringM [(c0, "v0_"), (c1, "v1_"), (c2, "v2_"), (c3, "v3_")] dc

/-- emit hoisted `O(log K)` `4×4` modular `Aff4` matrix binary exponentiation (`rm_[16]`, optional `rd_[4]`). -/
private def emitAff4PowCalcC (d u lit : String) (aff : Aff4) (ringM : Int) (stepsExpr : String) : String :=
  let a0 := aff.mod ringM
  let hasOff := aff.d0 != 0 || aff.d1 != 0 || aff.d2 != 0 || aff.d3 != 0
  let mInit :=
    s!"{lit}({a0.m.tl.a}), {lit}({a0.m.tl.b}), {lit}({a0.m.tr.a}), {lit}({a0.m.tr.b}), " ++
    s!"{lit}({a0.m.tl.c}), {lit}({a0.m.tl.d}), {lit}({a0.m.tr.c}), {lit}({a0.m.tr.d}), " ++
    s!"{lit}({a0.m.bl.a}), {lit}({a0.m.bl.b}), {lit}({a0.m.br.a}), {lit}({a0.m.br.b}), " ++
    s!"{lit}({a0.m.bl.c}), {lit}({a0.m.bl.d}), {lit}({a0.m.br.c}), {lit}({a0.m.br.d})"
  let dDecl := if hasOff then s!"{d}{u} rd_[4] = \{ 0u, 0u, 0u, 0u };\n{d}{u} md_[4] = \{ {lit}({a0.d0}), {lit}({a0.d1}), {lit}({a0.d2}), {lit}({a0.d3}) };\n" else ""
  let dStepR := if hasOff then
    s!"{d}        {u} td_[4];\n" ++
    s!"{d}        for (int r_ = 0; r_ < 4; r_++) td_[r_] = ({u})(rm_[r_*4+0]*md_[0] + rm_[r_*4+1]*md_[1] + rm_[r_*4+2]*md_[2] + rm_[r_*4+3]*md_[3] + rd_[r_]);\n" ++
    s!"{d}        for (int r_ = 0; r_ < 4; r_++) rd_[r_] = td_[r_];\n"
    else ""
  let dStepM := if hasOff then
    s!"{d}    {u} nd_[4];\n" ++
    s!"{d}    for (int r_ = 0; r_ < 4; r_++) nd_[r_] = ({u})(bm_[r_*4+0]*md_[0] + bm_[r_*4+1]*md_[1] + bm_[r_*4+2]*md_[2] + bm_[r_*4+3]*md_[3] + md_[r_]);\n" ++
    s!"{d}    for (int r_ = 0; r_ < 4; r_++) md_[r_] = nd_[r_];\n"
    else ""
  s!"{d}const int64_t g_k_ = (int64_t)({stepsExpr});\n" ++
  s!"{d}uint64_t g_n_ = (g_k_ > 0) ? (uint64_t)g_k_ : 0u;\n" ++
  s!"{d}{u} rm_[16] = \{ 1u,0u,0u,0u, 0u,1u,0u,0u, 0u,0u,1u,0u, 0u,0u,0u,1u };\n" ++
  s!"{d}{u} bm_[16] = \{ {mInit} };\n" ++
  dDecl ++
  s!"{d}while (g_n_ > 0u) \{\n" ++
  s!"{d}    if (g_n_ & 1u) \{\n" ++
  dStepR ++
  s!"{d}        {u} tm_[16];\n" ++
  s!"{d}        for (int r_ = 0; r_ < 4; r_++) for (int c_ = 0; c_ < 4; c_++)\n" ++
  s!"{d}            tm_[r_*4+c_] = ({u})(rm_[r_*4+0]*bm_[0+c_] + rm_[r_*4+1]*bm_[4+c_] + rm_[r_*4+2]*bm_[8+c_] + rm_[r_*4+3]*bm_[12+c_]);\n" ++
  s!"{d}        for (int q_ = 0; q_ < 16; q_++) rm_[q_] = tm_[q_];\n" ++
  s!"{d}    }\n" ++
  dStepM ++
  s!"{d}    {u} nm_[16];\n" ++
  s!"{d}    for (int r_ = 0; r_ < 4; r_++) for (int c_ = 0; c_ < 4; c_++)\n" ++
  s!"{d}        nm_[r_*4+c_] = ({u})(bm_[r_*4+0]*bm_[0+c_] + bm_[r_*4+1]*bm_[4+c_] + bm_[r_*4+2]*bm_[8+c_] + bm_[r_*4+3]*bm_[12+c_]);\n" ++
  s!"{d}    for (int q_ = 0; q_ < 16; q_++) bm_[q_] = nm_[q_];\n" ++
  s!"{d}    g_n_ >>= 1;\n" ++
  s!"{d}}\n"

/-- emit `O(1)` compile-time or `O(log K)` runtime coupled `4×4` symplectic Koopman lowering (`glean.mat4_powMod_eq`),
    pruning zero/unit/shift terms and skipping identity rows & unused register loads. -/
private def emitAff4CoupledC (p : Place) (names : Said) (d : String) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String))
    (s0 s1 s2 s3 : String × List Ex) (aff : Aff4) (bound : Ex)
    (boundI32 : Bool := false) : String :=
  let r0 := p.decl.reg s0.1
  let u := if r0.type == "int64_t" || r0.type == "uint64_t" then "uint64_t" else "uint32_t"
  let lit := if u == "uint64_t" then "UINT64_C" else "UINT32_C"
  let p0 := placeAt p names scalars true s0.1 s0.2 env [] bfly
  let p1 := placeAt p names scalars true s1.1 s1.2 env [] bfly
  let p2 := placeAt p names scalars true s2.1 s2.2 env [] bfly
  let p3 := placeAt p names scalars true s3.1 s3.2 env [] bfly
  match bound with
  | .num kRaw =>
      let k := if boundI32 then truncI32Bound kRaw else kRaw
      if k ≤ 0 then ""
      else
        let ak := aff.powMod k.toNat r0.ring.m
        let m := r0.ring.m
        let norm (x : Int) : Int := ((x % m) + m) % m
        let r00 := norm ak.m.tl.a; let r01 := norm ak.m.tl.b; let r02 := norm ak.m.tr.a; let r03 := norm ak.m.tr.b; let d0 := norm ak.d0
        let r10 := norm ak.m.tl.c; let r11 := norm ak.m.tl.d; let r12 := norm ak.m.tr.c; let r13 := norm ak.m.tr.d; let d1 := norm ak.d1
        let r20 := norm ak.m.bl.a; let r21 := norm ak.m.bl.b; let r22 := norm ak.m.br.a; let r23 := norm ak.m.br.b; let d2 := norm ak.d2
        let r30 := norm ak.m.bl.c; let r31 := norm ak.m.bl.d; let r32 := norm ak.m.br.c; let r33 := norm ak.m.br.d; let d3 := norm ak.d3
        let id0 := r00 == 1 && r01 == 0 && r02 == 0 && r03 == 0 && d0 == 0
        let id1 := r10 == 0 && r11 == 1 && r12 == 0 && r13 == 0 && d1 == 0
        let id2 := r20 == 0 && r21 == 0 && r22 == 1 && r23 == 0 && d2 == 0
        let id3 := r30 == 0 && r31 == 0 && r32 == 0 && r33 == 1 && d3 == 0
        if id0 && id1 && id2 && id3 then ""
        else
          let need0 := (!id0 && r00 != 0) || (!id1 && r10 != 0) || (!id2 && r20 != 0) || (!id3 && r30 != 0)
          let need1 := (!id0 && r01 != 0) || (!id1 && r11 != 0) || (!id2 && r21 != 0) || (!id3 && r31 != 0)
          let need2 := (!id0 && r02 != 0) || (!id1 && r12 != 0) || (!id2 && r22 != 0) || (!id3 && r32 != 0)
          let need3 := (!id0 && r03 != 0) || (!id1 && r13 != 0) || (!id2 && r23 != 0) || (!id3 && r33 != 0)
          let loads :=
            (if need0 then s!"{d}    const {u} v0_ = ({u}){p0};\n" else "") ++
            (if need1 then s!"{d}    const {u} v1_ = ({u}){p1};\n" else "") ++
            (if need2 then s!"{d}    const {u} v2_ = ({u}){p2};\n" else "") ++
            (if need3 then s!"{d}    const {u} v3_ = ({u}){p3};\n" else "")
          let st0 := if id0 then "" else s!"{d}    {p0} = ({r0.type})({emitMat4RowTerms lit m r00 r01 r02 r03 d0});\n"
          let st1 := if id1 then "" else s!"{d}    {p1} = ({r0.type})({emitMat4RowTerms lit m r10 r11 r12 r13 d1});\n"
          let st2 := if id2 then "" else s!"{d}    {p2} = ({r0.type})({emitMat4RowTerms lit m r20 r21 r22 r23 d2});\n"
          let st3 := if id3 then "" else s!"{d}    {p3} = ({r0.type})({emitMat4RowTerms lit m r30 r31 r32 r33 d3});\n"
          s!"{d}\{\n{loads}{st0}{st1}{st2}{st3}{d}}\n"
  | _ =>
      let bCRaw := bound.cWith p names scalars true env false bfly
      let bC := if boundI32 then s!"(int32_t)({bCRaw})" else bCRaw
      let hasOff := aff.d0 != 0 || aff.d1 != 0 || aff.d2 != 0 || aff.d3 != 0
      let addRd (r : Nat) := if hasOff then s!" + rd_[{r}]" else ""
      s!"{d}\{\n" ++
      emitAff4PowCalcC (d ++ "    ") u lit aff r0.ring.m bC ++
      s!"{d}    const {u} v0_ = ({u}){p0}, v1_ = ({u}){p1}, v2_ = ({u}){p2}, v3_ = ({u}){p3};\n" ++
      s!"{d}    {p0} = ({r0.type})(rm_[0]*v0_ + rm_[1]*v1_ + rm_[2]*v2_ + rm_[3]*v3_{addRd 0});\n" ++
      s!"{d}    {p1} = ({r0.type})(rm_[4]*v0_ + rm_[5]*v1_ + rm_[6]*v2_ + rm_[7]*v3_{addRd 1});\n" ++
      s!"{d}    {p2} = ({r0.type})(rm_[8]*v0_ + rm_[9]*v1_ + rm_[10]*v2_ + rm_[11]*v3_{addRd 2});\n" ++
      s!"{d}    {p3} = ({r0.type})(rm_[12]*v0_ + rm_[13]*v1_ + rm_[14]*v2_ + rm_[15]*v3_{addRd 3});\n" ++
      s!"{d}}\n"

/-- emit `O(1)` (constant `K`) or `O(log K)` (symbolic `K`) closed-form lowering for single `SL(2)` / `ASL(2)`,
    paired block-diagonal `SL(2)×SL(2)`, or coupled `4×4` symplectic Koopman loops
    (backed by `sl2_powMod_eq`, `sl2_pair_powMod_eq`, `aff2_powMod_eq`, `mat4_powMod_eq`). -/
private def emitSl2BlockLoopC (p : Place) (names : Said) (d : String) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String)) (blk : Sl2Block) (bound : Ex)
    (boundI32 : Bool := false) : String :=
  match blk with
  | .single a i b j aff =>
      emitAff2PairC p names d scalars env bfly a i b j aff bound boundI32
  | .pair a1 i1 b1 j1 aff1 a2 i2 b2 j2 aff2 =>
      match bound with
      | .num _ =>
          emitAff2PairC p names d scalars env bfly a1 i1 b1 j1 aff1 bound boundI32 ++
          emitAff2PairC p names d scalars env bfly a2 i2 b2 j2 aff2 bound boundI32
      | _ =>
          let r1 := p.decl.reg a1; let r2 := p.decl.reg a2
          if aff1 == aff2 && r1.ring == r2.ring && r1.type == r2.type then
            emitAff2PairSameC p names d scalars env bfly a1 i1 b1 j1 a2 i2 b2 j2 aff1 bound boundI32
          else
            emitAff2PairC p names d scalars env bfly a1 i1 b1 j1 aff1 bound boundI32 ++
            emitAff2PairC p names d scalars env bfly a2 i2 b2 j2 aff2 bound boundI32
  | .coupled s0 s1 s2 s3 aff =>
      emitAff4CoupledC p names d scalars env bfly s0 s1 s2 s3 aff bound boundI32

/-! ### ARCH-12: Symbolic / Dynamic-Coefficient `SL(2)` / `ASL(2)` `O(log T)` Koopman Jump Recognition & Codegen -/

/-- One symbolic affine shear step on a 2-slot state `(slot0, slot1)`:
    `isFirst = true`: `slot0 += alpha * slot1 + gamma`; `isFirst = false`: `slot1 += alpha * slot0 + gamma`. -/
private structure DynShearOp where
  isFirst : Bool
  alpha : Ex
  gamma : Ex

/-- Recognized symbolic 2-slot coupled `SL(2)` / `ASL(2)` shear sequence on two disjoint `whole` 32/64-bit slots. -/
private structure DynSl2Info where
  reg0 : String
  idx0 : List Ex
  reg1 : String
  idx1 : List Ex
  is64 : Bool
  ops : List DynShearOp

private def dynAddEx (a b : Ex) : Ex :=
  match a, b with
  | .num 0, x => x
  | x, .num 0 => x
  | _, _ => .seen "+" [a, b]

private def dynSubEx (a b : Ex) : Ex :=
  match b with
  | .num 0 => a
  | _ => .seen "-" [a, b]

private def dynNegEx : Ex → Ex
  | .num 0 => .num 0
  | .seen "-" [x] => x
  | x => .seen "-" [x]

private def dynMulEx (a b : Ex) : Ex :=
  match a, b with
  | .num 0, _ | _, .num 0 => .num 0
  | .num 1, x | x, .num 1 => x
  | _, _ => .seen "*" [a, b]

private def dynSlotDisjoint (a : String) (i : List Ex) (b : String) (j : List Ex) : Bool :=
  a != b || match i, j with | [.num k0], [.num k1] => k0 != k1 | _, _ => false

/-- Decompose `e` as `alpha * other + gamma` where neither `alpha` nor `gamma` reads any register in `forbid`. -/
private partial def extractDynAffine (other : Ex) (forbid : List String) (e : Ex) : Option (Ex × Ex) :=
  if !e.reads.any forbid.contains then some (.num 0, e)
  else if e.eqSyn other then some (.num 1, .num 0)
  else match e with
    | .seen "-" [x] => (extractDynAffine other forbid x).map fun (a, g) => (dynNegEx a, dynNegEx g)
    | .seen "+" [x, y] =>
        (extractDynAffine other forbid x).bind fun (a1, g1) =>
        (extractDynAffine other forbid y).map fun (a2, g2) => (dynAddEx a1 a2, dynAddEx g1 g2)
    | .seen "-" [x, y] =>
        (extractDynAffine other forbid x).bind fun (a1, g1) =>
        (extractDynAffine other forbid y).map fun (a2, g2) => (dynSubEx a1 a2, dynSubEx g1 g2)
    | .seen "*" [x, y] =>
        if !x.reads.any forbid.contains then
          (extractDynAffine other forbid y).map fun (a, g) => (dynMulEx x a, dynMulEx x g)
        else if !y.reads.any forbid.contains then
          (extractDynAffine other forbid x).map fun (a, g) => (dynMulEx y a, dynMulEx y g)
        else none
    | .seen "<<" [x, .num sh] =>
        if 0 ≤ sh && sh ≤ 62 then
          let f : Ex := .num (2 ^ sh.toNat : Nat)
          (extractDynAffine other forbid x).map fun (a, g) => (dynMulEx f a, dynMulEx f g)
        else none
    | _ => none

/-- Recognize a symbolic 2-slot coupled `SL(2)` / `ASL(2)` shear step (2+ additive/subtractive shears on two disjoint
    `whole` 32-bit or 64-bit slots with arbitrary invariant symbolic coefficients `a, b, c, d`). -/
private def dynSl2StepInfo (p : Place) (s : St) : Option DynSl2Info :=
  let flat := s.flat
  if flat.length < 2 || flat.length > 8 then none
  else
    let rec collect2 (l : List St) (acc : List (String × List Ex)) : Option (List (String × List Ex)) :=
      match l with
      | [] => some acc
      | .act o a i _ :: rest =>
          if o != .add && o != .sub then none
          else if acc.any (fun (b, j) => a == b && exListEqSyn i j) then collect2 rest acc
          else if acc.length ≥ 2 then none
          else if acc.all (fun (b, j) => dynSlotDisjoint a i b j) then collect2 rest (acc ++ [(a, i)])
          else none
      | _ => none
    match collect2 flat [] with
    | some [(a, i0), (b, i1)] =>
        let r0 := p.decl.reg a; let r1 := p.decl.reg b
        if !whole r0 || !whole r1 || r0.octets != r1.octets || (r0.octets != 4 && r0.octets != 8) then none
        else if p.nests.contains a || p.nests.contains b then none
        else
          let forbid := [a, b]
          if (readss i0).any forbid.contains || (readss i1).any forbid.contains then none
          else
            let ex0 := Ex.at a i0; let ex1 := Ex.at b i1
            let rec parseOps : List St → Option (List DynShearOp)
              | [] => some []
              | .act o t idx rhs :: rest =>
                  let is0 := t == a && exListEqSyn idx i0
                  let other := if is0 then ex1 else ex0
                  (extractDynAffine other forbid rhs).bind fun (al, ga) =>
                    let al' := if o == .sub then dynNegEx al else al
                    let ga' := if o == .sub then dynNegEx ga else ga
                    (parseOps rest).map fun tail => { isFirst := is0, alpha := al', gamma := ga' } :: tail
              | _ => none
            (parseOps flat).bind fun ops =>
              -- Require at least one genuine cross-coupling shear (`alpha != 0`) so pure independent counters stay simple.
              let hasCross := ops.any fun op => match op.alpha with | .num 0 => false | _ => true
              if !hasCross then none
              else some { reg0 := a, idx0 := i0, reg1 := b, idx1 := i1, is64 := r0.octets == 8, ops := ops }
    | _ => none

/-- Convert GW-2's kernel-certified `Shear2Info` (`St.koopmanShear2?`) into `DynSl2Info` for unified
    `glean_sl2_jump_u64`/`u32` and hoisted `glean_sl2_pow_u64`/`u32` emission. -/
private def shear2ToDynSl2 (sh : Shear2Info) : DynSl2Info :=
  { reg0 := sh.xReg, idx0 := sh.xIdx, reg1 := sh.yReg, idx1 := sh.yIdx,
    is64 := sh.ring.m == 2 ^ 64,
    ops := [{ isFirst := true, alpha := sh.a, gamma := sh.c },
            { isFirst := false, alpha := sh.b, gamma := sh.d }] }

/-- Recognize a symbolic `each x < bound { body }` loop eligible for `O(log T)` `glean_sl2_jump_u64`/`u32` lowering,
    consulting both `dynSl2StepInfo` (2–8 shears) and GW-2's kernel-certified `St.koopmanShear2?`. -/
private def dynSl2LoopInfo (p : Place) (x : String) (bound : Ex) (body : St) : Option DynSl2Info :=
  let fromDyn := (dynSl2StepInfo p body).bind fun info =>
    let forbid := [info.reg0, info.reg1]
    let inv :=
      !(namess info.idx0).contains x && !(namess info.idx1).contains x &&
      !bound.reads.any forbid.contains &&
      info.ops.all fun op => !op.alpha.names.contains x && !op.gamma.names.contains x
    if inv then some info else none
  match fromDyn with
  | some info => some info
  | none => (body.koopmanShear2? p.decl x bound).map shear2ToDynSl2

/-- Emit an affine shear coefficient expression in wrapping unsigned `{u}` (`uint64_t`/`uint32_t`) arithmetic
    so unary negation (`-a` on `INT64_MIN`) and `+`/`-`/`*` combinations never trigger signed-overflow UB. -/
private partial def emitDynCoeffU (p : Place) (names : Said) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String)) (tyEnv : List (String × Nat))
    (cudaRo : CudaReadOpt) (u : String) : Ex → String
  | .seen "-" [x] => s!"(({u})(0u - ({emitDynCoeffU p names scalars env bfly tyEnv cudaRo u x})))"
  | .seen "+" [x, y] => s!"(({u})(({emitDynCoeffU p names scalars env bfly tyEnv cudaRo u x}) + ({emitDynCoeffU p names scalars env bfly tyEnv cudaRo u y})))"
  | .seen "-" [x, y] => s!"(({u})(({emitDynCoeffU p names scalars env bfly tyEnv cudaRo u x}) - ({emitDynCoeffU p names scalars env bfly tyEnv cudaRo u y})))"
  | .seen "*" [x, y] => s!"(({u})(({emitDynCoeffU p names scalars env bfly tyEnv cudaRo u x}) * ({emitDynCoeffU p names scalars env bfly tyEnv cudaRo u y})))"
  | e => s!"(({u})({e.cWith p names scalars true env false bfly tyEnv cudaRo}))"

/-- Emit C matrix-composition statements building `_km00, _km01, _km10, _km11, _kmd0, _kmd1` for `info.ops`. -/
private def emitDynSl2MatBuildC (p : Place) (names : Said) (d : String) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String)) (tyEnv : List (String × Nat))
    (cudaRo : CudaReadOpt) (info : DynSl2Info) : String :=
  let u := if info.is64 then "uint64_t" else "uint32_t"
  let one := if info.is64 then "UINT64_C(1)" else "UINT32_C(1)"
  let zero := if info.is64 then "UINT64_C(0)" else "UINT32_C(0)"
  let init := s!"{d}{u} _km00 = {one}, _km01 = {zero}, _km10 = {zero}, _km11 = {one}, _kmd0 = {zero}, _kmd1 = {zero};\n"
  let steps := String.join (info.ops.map fun op =>
    let aZero := match op.alpha with | .num 0 => true | _ => false
    let gZero := match op.gamma with | .num 0 => true | _ => false
    let aC := if aZero then zero else emitDynCoeffU p names scalars env bfly tyEnv cudaRo u op.alpha
    let gC := if gZero then zero else emitDynCoeffU p names scalars env bfly tyEnv cudaRo u op.gamma
    if op.isFirst then
      if aZero && gZero then ""
      else if aZero then s!"{d}_kmd0 = ({u})(_kmd0 + {gC});\n"
      else if gZero then s!"{d}\{ const {u} _ka = {aC}; _km00 = ({u})(_km00 + _ka * _km10); _km01 = ({u})(_km01 + _ka * _km11); _kmd0 = ({u})(_kmd0 + _ka * _kmd1); }\n"
      else s!"{d}\{ const {u} _ka = {aC}, _kg = {gC}; _km00 = ({u})(_km00 + _ka * _km10); _km01 = ({u})(_km01 + _ka * _km11); _kmd0 = ({u})(_kmd0 + _ka * _kmd1 + _kg); }\n"
    else
      if aZero && gZero then ""
      else if aZero then s!"{d}_kmd1 = ({u})(_kmd1 + {gC});\n"
      else if gZero then s!"{d}\{ const {u} _kb = {aC}; _km10 = ({u})(_km10 + _kb * _km00); _km11 = ({u})(_km11 + _kb * _km01); _kmd1 = ({u})(_kmd1 + _kb * _kmd0); }\n"
      else s!"{d}\{ const {u} _kb = {aC}, _kd = {gC}; _km10 = ({u})(_km10 + _kb * _km00); _km11 = ({u})(_km11 + _kb * _km01); _kmd1 = ({u})(_kmd1 + _kb * _kmd0 + _kd); }\n")
  init ++ steps

/-- Emit `O(log T)` symbolic Koopman `SL(2)` / `ASL(2)` jump calling `glean_sl2_jump_u64`/`u32` (C11 & CUDA),
    strictly guarded by `_kt > 0` for zero-trip OOB safety & O(1) skip on `T <= 0` (including `INT64_MIN`). -/
private def emitDynSl2LoopC (p : Place) (names : Said) (d : String) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String)) (tyEnv : List (String × Nat))
    (cudaRo : CudaReadOpt) (info : DynSl2Info) (stepsExprC : String) (boundI32 : Bool := false) : String :=
  let r0 := p.decl.reg info.reg0; let r1 := p.decl.reg info.reg1
  let u := if info.is64 then "uint64_t" else "uint32_t"
  let suf := if info.is64 then "u64" else "u32"
  let aAt := placeAt p names scalars true info.reg0 info.idx0 env tyEnv bfly cudaRo
  let bAt := placeAt p names scalars true info.reg1 info.idx1 env tyEnv bfly cudaRo
  let stepsCast := if boundI32 then s!"(int64_t)(int32_t)({stepsExprC})" else s!"(int64_t)({stepsExprC})"
  s!"{d}\{\n" ++
  s!"{d}    const int64_t _kt = {stepsCast};\n" ++
  s!"{d}    if (_kt > 0) \{\n" ++
  emitDynSl2MatBuildC p names (d ++ "        ") scalars env bfly tyEnv cudaRo info ++
  s!"{d}        {u} _kx = ({u}){aAt}, _ky = ({u}){bAt};\n" ++
  s!"{d}        glean_sl2_jump_{suf}(&_kx, &_ky, _km00, _km01, _km10, _km11, _kmd0, _kmd1, _kt);\n" ++
  s!"{d}        {aAt} = ({r0.type})_kx; {bAt} = ({r1.type})_ky;\n" ++
  s!"{d}    }\n" ++
  s!"{d}}\n"

/-- Emit hoisted `O(log T + N)` outer-loop Koopman lowering for `each i < N { each t < T { p[i] += a*q[i]+c; q[i] += b*p[i]+d } }`
    when `a, b, c, d, T` are uniform across all `N` lanes (`glean_sl2_pow_u64`/`u32` computed ONCE before the SIMD loop!),
    strictly guarded on `N > 0 && T > 0` with shadow-safe `outerVar` binding. -/
private def emitHoistedDynSl2OuterC (p : Place) (names : Said) (d : String) (k : Nat) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String)) (tyEnv : List (String × Nat))
    (cudaRo : CudaReadOpt) (outerVar : String) (outerBound : Ex) (innerBody : St) : Option String :=
  match innerBody.flat with
  | [.each _ t innerBound shearBody] =>
      if outerVar == t || innerBound.names.contains outerVar then none
      else
        (dynSl2LoopInfo p t innerBound shearBody).bind fun info =>
          let coeffInvOuter :=
            info.ops.all fun op => !op.alpha.names.contains outerVar && !op.gamma.names.contains outerVar
          let outerIndep := stIndepAll p.decl outerVar outerBound innerBody
          if !coeffInvOuter || !outerIndep then none
          else
            let r0 := p.decl.reg info.reg0; let r1 := p.decl.reg info.reg1
            let u := if info.is64 then "uint64_t" else "uint32_t"
            let suf := if info.is64 then "u64" else "u32"
            let cx := if outerVar == "sh" && !p.shared.isEmpty then s!"glean_each_sh_{k}" else cname outerVar
            let namesLoop :=
              let base := names.filter (·.1 != outerVar)
              if cx == outerVar then base else (outerVar, cx) :: base
            let envLoop := (outerVar, AbsVal.loopIdx (absValEx p.decl env outerBound)) :: env
            let tyLoop := (outerVar, 0) :: tyEnv
            let aAt := placeAt p namesLoop scalars true info.reg0 info.idx0 envLoop tyLoop bfly cudaRo
            let bAt := placeAt p namesLoop scalars true info.reg1 info.idx1 envLoop tyLoop bfly cudaRo
            let outBC := outerBound.cWith p names scalars true env false bfly tyEnv cudaRo
            let inBC := innerBound.cWith p names scalars true env false bfly tyEnv cudaRo
            some (
              s!"{d}\{\n" ++
              s!"{d}    const int32_t end{k} = (int32_t)({outBC}), _kt{k} = (int32_t)({inBC});\n" ++
              s!"{d}    if (end{k} > 0 && _kt{k} > 0) \{\n" ++
              emitDynSl2MatBuildC p names (d ++ "        ") scalars env bfly tyEnv cudaRo info ++
              s!"{d}        const glean_sl2_mat_{suf} _kp = glean_sl2_pow_{suf}(_km00, _km01, _km10, _km11, _kmd0, _kmd1, (int64_t)_kt{k});\n" ++
              s!"{d}        #ifdef _OPENMP\n{d}        #ifndef __CUDA_ARCH__\n{d}        #pragma omp simd\n{d}        #endif\n{d}        #endif\n" ++
              s!"{d}        for (int32_t {cx} = 0; {cx} < end{k}; {cx}++) \{\n" ++
              s!"{d}            const {u} _vx = ({u}){aAt}, _vy = ({u}){bAt};\n" ++
              s!"{d}            {aAt} = ({r0.type})(_kp.r00 * _vx + _kp.r01 * _vy + _kp.rd0);\n" ++
              s!"{d}            {bAt} = ({r1.type})(_kp.r10 * _vx + _kp.r11 * _vy + _kp.rd1);\n" ++
              s!"{d}        }\n" ++
              s!"{d}    }\n" ++
              s!"{d}}\n")
  | _ => none

/-- Whether a statement actually executes an `O(log T)` Koopman binary-exp loop inside its body
    (used for CUDA `heavy` launch-bounds selection; single-step `SL(2)` kernels stay lightweight at 256 threads/CTA). -/
private def stHasKoopmanLoop (p : Place) (s : St) : Bool :=
  let rec go : St → Bool
    | .each _ x bound body =>
        (body.sl2BlockLoopInfo p.decl x bound).isSome ||
        (dynSl2LoopInfo p x bound body).isSome ||
        (match St.rungsInfo x bound body with
         | some (_, inner) => !stUsesVar x inner && (dynSl2StepInfo p inner).isSome
         | none => false) ||
        go body
    | .seq a b => go a || go b
    | .when _ b | .let _ _ b | .once _ _ _ _ b | .given _ _ _ _ b | .lend _ _ b => go b
    | _ => false
  !p.nested && go s

/-- Whether a statement requires `headKoopman` (`glean_sl2_pow_*` / `glean_sl2_jump_*`) in generated C/CUDA. -/
private def stNeedsKoopman (p : Place) (s : St) : Bool :=
  let topJump := match s.flat with
    | [.each _ _ _ body] => (body.sl2BlockStep p.decl).isSome || (dynSl2StepInfo p body).isSome
    | _ => false
  !p.nested && (topJump || (s.sl2BlockStep p.decl).isSome || (dynSl2StepInfo p s).isSome || stHasKoopmanLoop p s)

/-! ### wave d-a1: `rungs` `O(1)` linear-shift fusion & branch-free `ctz`/`clz` active-bit lowering -/

mutual
private def substExMap (m : List (String × Ex)) : Ex → Ex
  | .num k => .num k
  | .var x => (m.lookup x).getD (.var x)
  | .at a i => .at a (substExMaps m i)
  | .seen f i => .seen f (substExMaps m i)
private def substExMaps (m : List (String × Ex)) : List Ex → List Ex
  | [] => [] | e :: l => substExMap m e :: substExMaps m l
end

/-- 1-level pure world `Fn` expansion for `rungs` linear-shift & 32-bit cap recognition (capture-free: `Fn` bodies have no binders). -/
private def inlineFn1 (fns : List Fn) : Nat → Ex → Ex
  | 0, e => e
  | fuel + 1, e =>
      match e with
      | .seen f args =>
          match fns.find? fun fn => fn.name == f && fn.args.length == args.length with
          | some fn => inlineFn1 fns fuel (substExMap (fn.args.zip args) fn.body)
          | none => e
      | _ => e

/-- attempt to rewrite a linear-shift `rungs j of delta { inner }` body into an `O(1)`-per-element
    branch-free statement (`a[idx] ±= base * delta_masked`, proved exact by `glean.rungs_linear_jump_exact`). -/
private def emitRungsLinearC (p : Place) (names : Said) (d : String) (k : Nat) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String)) (tyEnv : List (String × Nat)) (cudaRo : CudaReadOpt)
    (j : String) (delta : Ex) (deltaVar : String) : St → Option String
  | .skip => some ""
  | .act o a idx e =>
      if o != .add && o != .sub then none
      else
        let r := p.decl.reg a
        let wBits : Nat := if r.ring.m == 2 ^ 64 then 64 else if r.ring.m == 2 ^ 32 then 32 else 0
        if !whole r || wBits == 0 || (namess idx).contains j then none
        else
          let eInl := inlineFn1 p.fns 2 e
          match eInl.rungsShiftBase j wBits with
          | none => none
          | some (base, cap) =>
              if base.reads.contains a then none
              else
                let u := if wBits == 64 then "uint64_t" else "uint32_t"
                let opS := if o == .add then "+" else "-"
                let at_ := placeAt p names scalars true a idx env tyEnv bfly cudaRo
                let baseS := base.cWith p names scalars true env false bfly tyEnv cudaRo
                let dmS :=
                  if wBits == 32 && cap ≥ 32 then s!"(uint32_t){deltaVar}"
                  else if cap ≥ 63 then deltaVar
                  else
                    let mask : Nat := (2 ^ cap) - 1
                    s!"(({u})({deltaVar} & UINT64_C({mask})))"
                some s!"{d}{at_} = ({r.type})(({u}){at_} {opS} ({u})({baseS}) * {dmS});\n"
  | .each u x bound body =>
      if x == j || bound.names.contains j then none
      else
        let cx := cname x
        let namesLoop := if names.any (·.1 == x) then (x, cx) :: names else names
        let envLoop := (x, AbsVal.loopIdx (absValEx p.decl env bound)) :: env
        let tyLoop := (x, 0) :: tyEnv
        match emitRungsLinearC p namesLoop (d ++ "        ") (k + 1) scalars envLoop bfly tyLoop cudaRo j delta deltaVar body with
        | none => none
        | some bodyC =>
            let indep := !p.nested && stIndepAll p.decl x bound body
            let bC := bound.cWith p names scalars true env false bfly tyEnv cudaRo
            if indep && !body.hasBranch then
              some (s!"{d}\{\n{d}    const int32_t end{k} = (int32_t)({bC});\n{d}    #ifdef _OPENMP\n{d}    #ifndef __CUDA_ARCH__\n{d}    #pragma omp simd\n{d}    #endif\n{d}    #endif\n{d}    for (int32_t {cx} = 0; {cx} < end{k}; {cx}++) \{\n{bodyC}{d}    }\n{d}}\n")
            else if u then
              some (s!"{d}\{\n{d}    const int32_t end{k} = (int32_t)({bC});\n{d}    for (int32_t {cx} = 0; {cx} < end{k}; {cx}++) \{\n{bodyC}{d}    }\n{d}}\n")
            else
              some (s!"{d}\{\n{d}    const int32_t end{k} = (int32_t)({bC});\n{d}    for (int32_t {cx} = end{k}; {cx}-- > 0;) \{\n{bodyC}{d}    }\n{d}}\n")
  | .let x le body =>
      if x == j || le.names.contains j then none
      else
        let cx := freshLetCName p names env k x le
        let names' := if cx == x && !names.any (·.1 == x) then names else (x, cx) :: names
        let av := absValEx p.decl env le
        let env' := (x, av) :: env
        let tyRaw := exCType p tyEnv le
        let ty' := (x, tyRaw) :: tyEnv
        let leC := le.cWith p names scalars true env false bfly tyEnv cudaRo
        let unusedLine := if !stUsesVar x body then s!"{d}    (void){cx};\n" else ""
        (emitRungsLinearC p names' (d ++ "    ") (k + 1) scalars env' bfly ty' cudaRo j delta deltaVar body).map fun bodyC =>
          s!"{d}\{\n{d}    const {cTypeOfRank tyRaw} {cx} = ({cTypeOfRank tyRaw})({leC});\n{unusedLine}{bodyC}{d}}\n"
  | .seq s t =>
      if apart s.writes (t.reads p.decl) && apart t.writes (s.reads p.decl) then
        (emitRungsLinearC p names d k scalars env bfly tyEnv cudaRo j delta deltaVar s).bind fun sC =>
        (emitRungsLinearC p names d (k + 1) scalars env bfly tyEnv cudaRo j delta deltaVar t).map fun tC =>
          sC ++ tC
      else none
  | _ => none

/-- Emit O(1) single-multiply multi-axis `rungs` from GW-2's kernel-certified `St.rungsInfoMulti?`,
    strictly guarded by `if (g_dm_ != 0u)` to preserve exact zero-delta OOB behavior. -/
private def emitRungsMultiC (p : Place) (names : Said) (d : String) (k : Nat) (scalars : List (String × Nat))
    (env : AbsEnv) (bfly : List (String × String × String)) (tyEnv : List (String × Nat))
    (cudaRo : CudaReadOpt) (info : RungsMultiInfo) : String :=
  let dvar := s!"g_dm_{k}"
  let deltaC := info.delta.cWith p names scalars true env false bfly tyEnv cudaRo
  let wMask : Nat := (2 ^ info.width) - 1
  let body := String.join (info.axes.map fun ax =>
    let r := p.decl.reg ax.reg
    let wBits : Nat := if r.ring.m == 2 ^ 64 then 64 else 32
    let u := if wBits == 64 then "uint64_t" else "uint32_t"
    let opS := if ax.op == .add then "+" else "-"
    let at_ := placeAt p names scalars true ax.reg ax.idx env tyEnv bfly cudaRo
    let baseS := ax.base.cWith p names scalars true env false bfly tyEnv cudaRo
    let dmS :=
      if wBits == 32 && ax.cap ≥ 32 then s!"(uint32_t){dvar}"
      else if ax.cap ≥ info.width then s!"(({u}){dvar})"
      else
        let mask : Nat := (2 ^ ax.cap) - 1
        s!"(({u})({dvar} & UINT64_C({mask})))"
    s!"{d}        {at_} = ({r.type})(({u}){at_} {opS} ({u})({baseS}) * {dmS});\n")
  s!"{d}\{\n{d}    const uint64_t {dvar} = (uint64_t)({deltaC}) & UINT64_C({wMask});\n{d}    if ({dvar} != 0u) \{\n{body}{d}    }\n{d}}\n"

/-- Rewrite GW-2's `RungsMultiInfo` into an OOB-safe `St.when` single-multiply AST for CUDA emission. -/
private def rungsMultiToSt (p : Place) (info : RungsMultiInfo) : St :=
  let wMask : Int := (2 ^ info.width : Int) - 1
  let maskedDelta : Ex := .seen "&" [info.delta, .num wMask]
  let acts := info.axes.map fun ax =>
    let r := p.decl.reg ax.reg
    let wBits : Nat := if r.ring.m == 2 ^ 64 then 64 else 32
    let effCap : Nat := min ax.cap info.width
    let prod : Ex :=
      if wBits == 32 then
        if effCap ≥ 32 then .seen "__glean_mulu32" [ax.base, maskedDelta]
        else .seen "__glean_mulu32" [ax.base, .seen "&" [info.delta, .num ((2 ^ effCap : Int) - 1)]]
      else
        let mask : Int := (2 ^ effCap : Int) - 1
        .seen "mull" [ax.base, .seen "&" [info.delta, .num mask]]
    St.act ax.op ax.reg ax.idx prod
  let seqSt := acts.foldr (fun s acc => match acc with | .skip => s | _ => .seq s acc) .skip
  St.when (.seen "!=" [maskedDelta, .num 0]) seqSt

/-- whether every use of `j` inside a `rungs` body is statically inactive for `j ≥ 32`
    (enabling compact 32-bit `uint32_t` mask + `glean_ctz32`/`glean_clz32` under `--opt --cuda-occ`). -/
private def stRungsCap32 (fns : List Fn) (j : String) : St → Bool
  | .skip => true
  | .act _ _ i e => !(namess i).contains j && (inlineFn1 fns 2 e).rungsCap32 j
  | .seq s t => stRungsCap32 fns j s && stRungsCap32 fns j t
  | .when (.seen "<" [.var y, .num k]) _ => y == j && 1 ≤ k && k ≤ 32
  | .when c s => !c.names.contains j && stRungsCap32 fns j s
  | .each _ x n s => x != j && !n.names.contains j && stRungsCap32 fns j s
  | _ => false

/-- strip a top-level `when j < 32` guard inside `rungs` once `uint32_t g_rm_` already guarantees `0 ≤ j < 32`. -/
private def stripCap32Guard (j : String) (s : St) : St :=
  match s.flat with
  | [.when (.seen "<" [.var y, .num 32]) inner'] => if y == j then inner' else s
  | _ => s

/-- active bit positions `< cap` of integer literal `k` in ascending order. -/
private def constActiveBits (k : Int) (cap : Nat) : List Nat :=
  let u : Nat := if k ≥ 0 then k.toNat else (k % (2 ^ 64 : Int)).toNat
  (List.range cap).filter fun b => ((u / (2 ^ b)) % 2) == 1

/-- rewrite a linear-shift `rungs` body into an AST statement for CUDA kernel stage fusion. -/
private def rungsLinearToSt (p : Place) (j : String) (delta : Ex) : St → Option St
  | .skip => some .skip
  | .act o a idx e =>
      if o != .add && o != .sub then none
      else
        let r := p.decl.reg a
        let wBits : Nat := if r.ring.m == 2 ^ 64 then 64 else if r.ring.m == 2 ^ 32 then 32 else 0
        if !whole r || wBits == 0 || (namess idx).contains j then none
        else
          let eInl := inlineFn1 p.fns 2 e
          match eInl.rungsShiftBase j wBits with
          | none => none
          | some (base, cap) =>
              if base.reads.contains a then none
              else
                let prod : Ex :=
                  if wBits == 32 then
                    if cap ≥ 32 then .seen "__glean_mulu32" [base, delta]
                    else .seen "__glean_mulu32" [base, .seen "&" [delta, .num ((2 ^ cap : Int) - 1)]]
                  else
                    let mask : Int := (2 ^ cap : Int) - 1
                    .seen "mull" [base, .seen "&" [delta, .num mask]]
                some (.act o a idx prod)
  | .each u x bound body =>
      if x == j || bound.names.contains j then none
      else (rungsLinearToSt p j delta body).map fun b' => .each u x bound b'
  | .let x le body =>
      if x == j || le.names.contains j then none
      else (rungsLinearToSt p j delta body).map fun b' => .let x le b'
  | .seq s t =>
      if apart s.writes (t.reads p.decl) && apart t.writes (s.reads p.decl) then
        (rungsLinearToSt p j delta s).bind fun s' =>
        (rungsLinearToSt p j delta t).map fun t' => .seq s' t'
      else none
  | _ => none

/-- flatten linear-shift & multi-axis `rungs` into independent `each` stages for CUDA kernel emission. -/
private def expandLinearRungsForCuda (p : Place) (s : St) : List St :=
  let rec go : St → List St
    | .seq a b => go a ++ go b
    | .each _ x bound body =>
        match body.rungsInfoMulti? p.decl x bound with
        | some minfo => (rungsMultiToSt p minfo).flat
        | none =>
            match St.rungsInfo x bound body with
            | some (delta, inner) =>
                match rungsLinearToSt p x delta inner with
                | some rewritten => rewritten.flat
                | none => [.each true x bound body]
            | none => [.each true x bound body]
    | other => [other]
  go s

partial def St.c (p : Place) (names : Said) (d : String) (k : Nat) (scalars : List (String × Nat) := [])
    (optMode : Bool := false) (env : AbsEnv := []) (cudaOcc : Bool := false)
    (bfly : List (String × String × String) := []) (tyEnv : List (String × Nat) := [])
    (cudaRo : CudaReadOpt := {}) : St → String
  | .skip => ""
  | .act o a i e =>
      if optMode && !p.shared.isEmpty then
        let (vecDecl, vecNames, envV, tyV, stsVec) := emitVecSharedQuads p names d scalars env bfly tyEnv cudaRo [.act o a i e] (k * 8) 2
        if vecDecl.isEmpty then
          St.cAtom p names d scalars true env cudaOcc bfly tyEnv cudaRo (.act o a i e)
        else
          let namesV := vecNames ++ names
          let body := String.join (stsVec.map fun st => St.cAtom p namesV (d ++ "    ") scalars true envV cudaOcc bfly tyV cudaRo st)
          s!"{d}\{\n{vecDecl}{body}{d}}\n"
      else
        St.cAtom p names d scalars optMode env cudaOcc bfly tyEnv cudaRo (.act o a i e)
  | .swap a i b j => St.cAtom p names d scalars optMode env cudaOcc bfly tyEnv cudaRo (.swap a i b j)
  | .trade a i m b j o => St.cAtom p names d scalars optMode env cudaOcc bfly tyEnv cudaRo (.trade a i m b j o)
  | .seq s t =>
      if !optMode then
        s.c p names d k scalars false env false [] tyEnv cudaRo ++ t.c p names d k scalars false env false [] tyEnv cudaRo
      else
        let flat := (St.seq s t).flat
        let runs := splitAtomicRuns flat
        let emitRun (idx : Nat) (isAtom : Bool) (sts : List St) : String :=
          if isAtom && sts.length >= 2 then
            let (vecDecl, vecNames, envV, tyV, stsVec) :=
              emitVecSharedQuads p names d scalars env bfly tyEnv cudaRo sts (k * 8 + idx * 2) 2
            let namesV := vecNames ++ names
            let used := namesV.map (·.1) ++ namesV.map (·.2)
            let blkCap := if cudaOcc then (4 - min 4 (envV.length / 3)) else 8
            let (binds, sts') := cseHoistBlock stsVec used (k * 8 + idx) blkCap p.sharedNames
            if vecDecl.isEmpty && binds.isEmpty then
              String.join (sts.map fun st => st.c p names d (k + idx) scalars true env cudaOcc bfly tyEnv cudaRo)
            else
              let tailExs := (sts'.map stAtomicExs).flatten
              let (decls, env', ty') := cseEmitBinds p namesV scalars envV binds tailExs s!"{d}    " "\n" bfly tyV cudaRo
              let body := String.join (sts'.map fun st => St.cAtom p namesV (d ++ "    ") scalars true env' cudaOcc bfly ty' cudaRo st)
              s!"{d}\{\n{vecDecl}{decls}{body}{d}}\n"
          else
            String.join (sts.map fun st => st.c p names d (k + idx) scalars true env cudaOcc bfly tyEnv cudaRo)
        String.join (((List.range runs.length).zip runs).map fun (idx, (isAtom, sts)) => emitRun idx isAtom sts)
  | .when c s => s!"{d}if ({bare (c.cWith p names scalars optMode env false bfly tyEnv cudaRo)}) \{\n{s.c p names (d ++ "    ") k scalars optMode env cudaOcc bfly tyEnv cudaRo}{d}}\n"
  | .let x e s =>
      let cx := freshLetCName p names env k x e
      let names' := if cx == x && !names.any (·.1 == x) then names else (x, cx) :: names
      let av := absValEx p.decl env e
      let env' := (x, av) :: env
      let bfly' := bfly.filter fun (_, rx, _) => rx != x
      let cudaRo' := match cudaRo.tile2D with
        | some ti => if x == ti.yVar || x == ti.xVar then { cudaRo with tile2D := none } else cudaRo
        | none => cudaRo
      let tyRaw := exCType p tyEnv e
      let narrowI32 := optMode && tyRaw != 1 && tyRaw != 3 && av.fitsI32 &&
        !(tyRaw == 2 && stHasShiftRisk x s) && s.noWideI32Risk x p.decl env'
      let ty' := (x, if narrowI32 then 0 else tyRaw) :: tyEnv
      let declLine :=
        if narrowI32 then s!"{d}    const int32_t {cx} = (int32_t)({e.cWith p names scalars optMode env false bfly tyEnv cudaRo});\n"
        else s!"{d}    const {cTypeOfRank tyRaw} {cx} = ({cTypeOfRank tyRaw})({e.cWith p names scalars optMode env false bfly tyEnv cudaRo});\n"
      let bodyC := s.c p names' (d ++ "    ") (k + 1) scalars optMode env' cudaOcc bfly' ty' cudaRo'
      let unusedLine :=
        if !stUsesVar x s || bodyC.toList.all (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r')
        then s!"{d}    (void){cx};\n" else ""
      s!"{d}\{\n{declLine}{unusedLine}{bodyC}{d}}\n"
  | .each u x e s =>
      let cudaRoLoop := match cudaRo.tile2D with
        | some ti => if x == ti.yVar || x == ti.xVar then { cudaRo with tile2D := none } else cudaRo
        | none => cudaRo
      let nestBulkOpt := if optMode && p.nested then nestBulk8LoopC p names d k scalars env bfly tyEnv x e s else none
      match nestBulkOpt with
      | some bulkC => bulkC
      | none =>
      let sl2Opt := if optMode && !p.nested then s.sl2BlockLoopInfo p.decl x e else none
      match sl2Opt with
      | some blk =>
          emitSl2BlockLoopC p names d scalars env bfly blk e true
      | none =>
      let dynSl2Opt := if optMode && !p.nested then dynSl2LoopInfo p x e s else none
      match dynSl2Opt with
      | some dinfo =>
          let stepsC := e.cWith p names scalars true env false bfly tyEnv cudaRo
          emitDynSl2LoopC p names d scalars env bfly tyEnv cudaRo dinfo stepsC true
      | none =>
      let hoistedDynOpt := if optMode && !p.nested then emitHoistedDynSl2OuterC p names d k scalars env bfly tyEnv cudaRo x e s else none
      match hoistedDynOpt with
      | some hoistedC => hoistedC
      | none =>
      let rungsMultiOpt := if optMode && !p.nested then s.rungsInfoMulti? p.decl x e else none
      match rungsMultiOpt with
      | some minfo =>
          emitRungsMultiC p names d k scalars env bfly tyEnv cudaRo minfo
      | none =>
        let rungsOpt := if optMode && !p.nested then St.rungsInfo x e s else none
        match rungsOpt with
        | some (delta, inner) =>
            let deltaC := delta.cWith p names scalars true env false bfly tyEnv cudaRo
            let dvar := s!"g_dm_{k}"
            match emitRungsLinearC p names (d ++ "        ") (k + 1) scalars env bfly tyEnv cudaRo x delta dvar inner with
            | some linC =>
                s!"{d}\{\n{d}    const uint64_t {dvar} = (uint64_t)({deltaC}) & UINT64_C(0x7fffffffffffffff);\n{d}    if ({dvar} != 0u) \{\n{linC}{d}    }\n{d}}\n"
            | none =>
                let rungDynOpt := if !stUsesVar x inner then dynSl2StepInfo p inner else none
                match rungDynOpt with
                | some dinfo =>
                    let popSteps := s!"glean_popc64((int64_t)((uint64_t)({deltaC}) & UINT64_C(0x7fffffffffffffff)))"
                    emitDynSl2LoopC p names d scalars env bfly tyEnv cudaRo dinfo popSteps
                | none =>
                let cap32 := stRungsCap32 p.fns x inner
                let capN := if cap32 then 32 else 63
                let innerEff := if cap32 then stripCap32Guard x inner else inner
                let unrollConst : Option String :=
                  match delta with
                  | .num kv =>
                      let bs := constActiveBits kv capN
                      if bs.isEmpty then some ""
                      else if bs.length ≤ 8 && !innerEff.hasEach then
                        let ord := if u then bs else bs.reverse
                        some (String.join (ord.map fun b =>
                          innerEff.c p ((x, toString b) :: names) d (k + 1) scalars true ((x, AbsVal.const (Int.ofNat b)) :: env) cudaOcc bfly ((x, 0) :: tyEnv) cudaRoLoop))
                      else none
                  | _ => none
                match unrollConst with
                | some code => code
                | none =>
                    let cx := cname x
                    let namesRung := if names.any (·.1 == x) then (x, cx) :: names else names
                    let rvar := s!"g_rm_{k}"
                    let envRung := (x, AbsVal.loopIdx (AbsVal.const (Int.ofNat capN))) :: env
                    let tyRung := (x, 0) :: tyEnv
                    let bodyC := innerEff.c p namesRung (d ++ "        ") (k + 1) scalars true envRung cudaOcc bfly tyRung cudaRoLoop
                    if cap32 then
                      if u then
                        s!"{d}\{\n{d}    uint32_t {rvar} = (uint32_t)(uint64_t)({deltaC});\n{d}    while ({rvar} != 0u) \{\n{d}        const int32_t {cx} = (int32_t)glean_ctz32((int64_t)(uint64_t){rvar});\n{d}        (void){cx};\n{d}        {rvar} &= {rvar} - 1u;\n{bodyC}{d}    }\n{d}}\n"
                      else
                        s!"{d}\{\n{d}    uint32_t {rvar} = (uint32_t)(uint64_t)({deltaC});\n{d}    while ({rvar} != 0u) \{\n{d}        const int32_t {cx} = (int32_t)(31 - glean_clz32((int64_t)(uint64_t){rvar}));\n{d}        (void){cx};\n{d}        {rvar} ^= UINT32_C(1) << (uint32_t){cx};\n{bodyC}{d}    }\n{d}}\n"
                    else
                      if u then
                        s!"{d}\{\n{d}    uint64_t {rvar} = (uint64_t)({deltaC}) & UINT64_C(0x7fffffffffffffff);\n{d}    while ({rvar} != 0u) \{\n{d}        const int32_t {cx} = (int32_t)glean_ctz64((int64_t){rvar});\n{d}        (void){cx};\n{d}        {rvar} &= {rvar} - 1u;\n{bodyC}{d}    }\n{d}}\n"
                      else
                        s!"{d}\{\n{d}    uint64_t {rvar} = (uint64_t)({deltaC}) & UINT64_C(0x7fffffffffffffff);\n{d}    while ({rvar} != 0u) \{\n{d}        const int32_t {cx} = (int32_t)(63 - glean_clz64((int64_t){rvar}));\n{d}        (void){cx};\n{d}        {rvar} ^= UINT64_C(1) << (uint32_t){cx};\n{bodyC}{d}    }\n{d}}\n"
        | none =>
          let cx := cname x
          let namesLoop := if names.any (·.1 == x) then (x, cx) :: names else names
          let envLoop := (x, AbsVal.loopIdx (absValEx p.decl env e)) :: env
          let tyLoop := (x, 0) :: tyEnv
          let bflyLoop := bfly.filter fun (_, rx, _) => rx != x
          let emitLoop : String :=
            let indep := !p.nested && stIndepAll p.decl x e s
            let simdOk := indep && !s.hasBranch
            if simdOk then
              -- By `glean.rounds_rev_eq_fwd`, cross-iteration independent loops commute identically in forward order,
              -- unlocking canonical `#pragma omp simd` and forward hardware prefetching on both `fwd` and `back`.
              let bodyStr := s.c p namesLoop (d ++ "        ") (k + 1) scalars optMode envLoop cudaOcc bflyLoop tyLoop cudaRoLoop
              if bodyStr.toList.all (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r') then "" else
              match e with
              | .num n =>
                  if n > 0 && n < 2 ^ 31 then
                    s!"{d}\{\n{d}    #ifdef _OPENMP\n{d}    #ifndef __CUDA_ARCH__\n{d}    #pragma omp simd\n{d}    #endif\n{d}    #endif\n{d}    for (int32_t {cx} = 0; {cx} < {n}; {cx}++) \{\n{bodyStr}{d}    }\n{d}}\n"
                  else
                    s!"{d}\{\n{d}    const int32_t end{k} = (int32_t)({e.cWith p names scalars optMode env false bfly tyEnv cudaRo});\n{d}    #ifdef _OPENMP\n{d}    #ifndef __CUDA_ARCH__\n{d}    #pragma omp simd\n{d}    #endif\n{d}    #endif\n{d}    for (int32_t {cx} = 0; {cx} < end{k}; {cx}++) \{\n{bodyStr}{d}    }\n{d}}\n"
              | _ =>
                  s!"{d}\{\n{d}    const int32_t end{k} = (int32_t)({e.cWith p names scalars optMode env false bfly tyEnv cudaRo});\n{d}    #ifdef _OPENMP\n{d}    #ifndef __CUDA_ARCH__\n{d}    #pragma omp simd\n{d}    #endif\n{d}    #endif\n{d}    for (int32_t {cx} = 0; {cx} < end{k}; {cx}++) \{\n{bodyStr}{d}    }\n{d}}\n"
            else if u then
              let bodyStr := s.c p namesLoop (d ++ "        ") (k + 1) scalars optMode envLoop cudaOcc bflyLoop tyLoop cudaRoLoop
              if bodyStr.toList.all (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r') then "" else
              s!"{d}\{\n{d}    const int32_t end{k} = (int32_t)({e.cWith p names scalars optMode env false bfly tyEnv cudaRo});\n{d}    for (int32_t {cx} = 0; {cx} < end{k}; {cx}++) \{\n{bodyStr}{d}    }\n{d}}\n"
            else
              let bodyStr := s.c p namesLoop (d ++ "        ") (k + 1) scalars optMode envLoop cudaOcc bflyLoop tyLoop cudaRoLoop
              if bodyStr.toList.all (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r') then "" else
              s!"{d}\{\n{d}    const int32_t end{k} = (int32_t)({e.cWith p names scalars optMode env false bfly tyEnv cudaRo});\n{d}    for (int32_t {cx} = end{k}; {cx}-- > 0;) \{\n{bodyStr}{d}    }\n{d}}\n"
          -- Unroll small constant inner leaf loops (`1 <= n <= 8`, proved exact by `rounds_unroll_*`).
          match e with
          | .num n =>
              if n ≥ 1 && n ≤ 8 && !s.hasEach then
                let idxs := if u then List.range n.toNat else (List.range n.toNat).reverse
                String.join (idxs.map fun j => s.c p ((x, toString j) :: names) d (k + 1) scalars optMode ((x, AbsVal.const (Int.ofNat j)) :: env) cudaOcc bflyLoop tyLoop cudaRoLoop)
              else emitLoop
          | _ => emitLoop
  | .once out a i c s =>
      let r := p.decl.reg a; let at_ := placeAt p names scalars optMode a i env tyEnv bfly cudaRo; let z := p.decl.before a
      let now := match r.clock with | some (_, e) => e.cWith p (r.index.zip (csWith p names scalars optMode env false bfly tyEnv cudaRo i) ++ names) scalars optMode env false bfly tyEnv cudaRo | none => "0"
      if out then s!"{d}\{\n{d}    const int64_t now{k} = {now};\n{d}    glean_true(now{k} != {z} && ({r.type})now{k} == now{k} && {at_} != now{k});\n{d}    if ({at_} == {z} && {c.cWith p names scalars optMode env false bfly tyEnv}) \{\n{d}        {at_} = ({r.type})now{k};\n{s.c p names (d ++ "        ") (k + 1) scalars optMode env cudaOcc bfly tyEnv}{d}    }\n{d}}\n"
      else s!"{d}if ({at_} == ({r.type})({now})) \{\n{s.c p names (d ++ "    ") (k + 1) scalars optMode env cudaOcc bfly tyEnv}{d}    {at_} = {z};\n{d}    glean_true({c.cWith p names scalars optMode env false bfly tyEnv});\n{d}} else glean_true(!({at_} == {z} && {c.cWith p names scalars optMode env false bfly tyEnv}));\n"
  | .given f l _ ts s =>
      let call := (p.look f).c (csWith p names scalars optMode env false bfly tyEnv cudaRo l)
      let sum := " + ".intercalate (ts.filterMap fun t => (p.tables.find? (·.name == t)).bind fun t => if t.all == "" then none else some s!"glean_sum(&{t.all}, sizeof({t.all}))")
      let body := s.c p names (d ++ "    ") (k + 1) scalars optMode env cudaOcc bfly tyEnv
      if sum == "" then s!"{d}\{\n{d}    {call}\n{body}{d}}\n"
      else s!"{d}\{\n{d}    {call}\n#ifdef GLEAN_TRUE\n{d}    const uint64_t saw{k} = {sum};\n#endif\n{body}#ifdef GLEAN_TRUE\n{d}    {call}\n{d}    glean_true(saw{k} == {sum});\n#endif\n{d}}\n"
  | .lend a n s =>
      -- R23 Superopt: zero-ask in-place hardware rotate-borrow & branchless CT-swap-borrow lowering
      -- Scans across `opt.lean`-merged multi-step `borrow t[1] { ... }` sequences too (`0` borrow slots, `0` asks)!
      let fastBorrow : Option String :=
        if !optMode || n != 1 then none
        else
          let parseMaskXor : Ex → Option (Ex × String × List Ex × String × List Ex)
            | .seen "&" [m, .seen "^" [.at xa ixa, .at xb ixb]]
            | .seen "&" [.seen "^" [.at xa ixa, .at xb ixb], m] => some (m, xa, ixa, xb, ixb)
            | _ => none
          let samePair (x1 : String) (ix1 : List Ex) (y1 : String) (iy1 : List Ex)
                       (x2 : String) (ix2 : List Ex) (y2 : String) (iy2 : List Ex) : Bool :=
            (x1 == x2 && exListEqSyn ix1 ix2 && y1 == y2 && exListEqSyn iy1 iy2) ||
            (x1 == y2 && exListEqSyn ix1 iy2 && y1 == x2 && exListEqSyn iy1 ix2)
          let tryRot3 (st1 st2 st3 : St) : Option String :=
            let isInvRotPair (o1 o2 : String) : Bool :=
              (o1 == "rotl32" && o2 == "rotr32") || (o1 == "rotr32" && o2 == "rotl32") ||
              (o1 == "rotl64" && o2 == "rotr64") || (o1 == "rotr64" && o2 == "rotl64")
            let emitRot (x1 : String) (ix1 : List Ex) (opOut : String) (r1 : Ex) : Option String :=
              let is32 := opOut == "rotl32" || opOut == "rotr32"
              let rx := p.decl.reg x1; let rt := p.decl.reg a
              let wOk := !p.nests.contains x1 && whole rx && whole rt && rx.octets == rt.octets &&
                ((is32 && rx.octets == 4) || (!is32 && rx.octets == 8))
              let pureOk := x1 != a &&
                !(readss ix1).contains x1 && !(readss ix1).contains a &&
                !r1.reads.contains x1 && !r1.reads.contains a
              if wOk && pureOk then
                let xAt := match scalars.lookup x1, ix1 with
                  | some _, [.num kk] => s!"{x1}_{kk}"
                  | _, _ => fill rx.place rx.index (csWith p names scalars true env false bfly tyEnv cudaRo ix1)
                let rC := r1.cWith p names scalars true env is32 bfly tyEnv cudaRo
                if is32 then
                  some s!"{d}{xAt} = ({rx.type})glean_{opOut}_u32((uint32_t){xAt}, (uint32_t)({rC}));\n"
                else
                  some s!"{d}{xAt} = ({rx.type})glean_{opOut}((int64_t){xAt}, (int64_t)({rC}));\n"
              else none
            match st1, st2, st3 with
            -- Order 1: `t[0] ^= op1(x, r); swap x t[0]; t[0] ^= op2(x, r)` => `x = op1(x, r)`
            | .act .flip t1 [.num 0] (.seen op1 [.at x1 ix1, r1]),
              .swap sa ia sb ib,
              .act .flip t2 [.num 0] (.seen op2 [.at x2 ix2, r2]) =>
                let swapMatch :=
                  (sa == x1 && exListEqSyn ia ix1 && sb == a && exListEqSyn ib [.num 0]) ||
                  (sb == x1 && exListEqSyn ib ix1 && sa == a && exListEqSyn ia [.num 0])
                if isInvRotPair op1 op2 && swapMatch && t1 == a && t2 == a && x2 == x1 && exListEqSyn ix2 ix1 && r2.eqSyn r1 then
                  emitRot x1 ix1 op1 r1
                else none
            -- Order 2 (Fwd): `t[0] ^= op1(x, r); x ^= op2(t[0], r); swap x t[0]` => `x = op1(x, r)`
            | .act .flip t1 [.num 0] (.seen op1 [.at x1 ix1, r1]),
              .act .flip x2 ix2 (.seen op2 [.at t2 [.num 0], r2]),
              .swap sa ia sb ib =>
                let swapMatch :=
                  (sa == x1 && exListEqSyn ia ix1 && sb == a && exListEqSyn ib [.num 0]) ||
                  (sb == x1 && exListEqSyn ib ix1 && sa == a && exListEqSyn ia [.num 0])
                if isInvRotPair op1 op2 && swapMatch && t1 == a && t2 == a && x2 == x1 && exListEqSyn ix2 ix1 && r2.eqSyn r1 then
                  emitRot x1 ix1 op1 r1
                else none
            -- Order 2 (Back): `swap x t[0]; x ^= op2(t[0], r); t[0] ^= op1(x, r)` => `x = op2(x, r)`
            | .swap sa ia sb ib,
              .act .flip x2 ix2 (.seen op2 [.at t2 [.num 0], r2]),
              .act .flip t1 [.num 0] (.seen op1 [.at x1 ix1, r1]) =>
                let swapMatch :=
                  (sa == x1 && exListEqSyn ia ix1 && sb == a && exListEqSyn ib [.num 0]) ||
                  (sb == x1 && exListEqSyn ib ix1 && sa == a && exListEqSyn ia [.num 0])
                if isInvRotPair op1 op2 && swapMatch && t1 == a && t2 == a && x2 == x1 && exListEqSyn ix2 ix1 && r2.eqSyn r1 then
                  emitRot x1 ix1 op2 r2
                else none
            | _, _, _ => none
          let tryCtSwap4 (st1 st2 st3 st4 : St) : Option String :=
            match st1, st2, st3, st4 with
            | .act .flip t1 [.num 0] e1,
              .act .flip p1 ip1 (.at t2 [.num 0]),
              .act .flip p2 ip2 (.at t3 [.num 0]),
              .act .flip t4 [.num 0] e2 =>
                if t1 != a || t2 != a || t3 != a || t4 != a then none
                else
                  (parseMaskXor e1).bind fun (m1, a1, ia1, b1, ib1) =>
                  (parseMaskXor e2).bind fun (m2, a2, ia2, b2, ib2) =>
                    let ra := p.decl.reg a1; let rb := p.decl.reg b1; let rt := p.decl.reg a
                    let wOk := !p.nests.contains a1 && !p.nests.contains b1 &&
                      whole ra && whole rb && whole rt &&
                      ra.octets == rb.octets && ra.octets == rt.octets && (ra.octets == 4 || ra.octets == 8)
                    let disj := a1 != a && b1 != a && a1 != b1
                    let pureOk := m1.eqSyn m2 &&
                      samePair a1 ia1 b1 ib1 a2 ia2 b2 ib2 &&
                      samePair a1 ia1 b1 ib1 p1 ip1 p2 ip2 &&
                      !m1.reads.contains a1 && !m1.reads.contains b1 && !m1.reads.contains a &&
                      !(readss ia1).contains a1 && !(readss ia1).contains b1 && !(readss ia1).contains a &&
                      !(readss ib1).contains a1 && !(readss ib1).contains b1 && !(readss ib1).contains a
                    if wOk && disj && pureOk then
                      let u := if ra.octets == 8 then "uint64_t" else "uint32_t"
                      let aAt := match scalars.lookup a1, ia1 with
                        | some _, [.num kk] => s!"{a1}_{kk}"
                        | _, _ => fill ra.place ra.index (csWith p names scalars true env false bfly tyEnv cudaRo ia1)
                      let bAt := match scalars.lookup b1, ib1 with
                        | some _, [.num kk] => s!"{b1}_{kk}"
                        | _, _ => fill rb.place rb.index (csWith p names scalars true env false bfly tyEnv cudaRo ib1)
                      let mC := m1.cWith p names scalars true env (ra.octets == 4) bfly tyEnv cudaRo
                      some (
                        s!"{d}\{\n" ++
                        s!"{d}    const {u} _ct = ({u})({mC}) & (({u}){aAt} ^ ({u}){bAt});\n" ++
                        s!"{d}    {aAt} = ({ra.type})(({u}){aAt} ^ _ct);\n" ++
                        s!"{d}    {bAt} = ({rb.type})(({u}){bAt} ^ _ct);\n" ++
                        s!"{d}}\n")
                    else none
            | _, _, _, _ => none
          let rec scan (sts : List St) (idx : Nat) (hit : Bool) (acc : String) : Option String :=
            match sts with
            | [] => if hit then some acc else none
            | s1 :: s2 :: s3 :: rest =>
                match tryRot3 s1 s2 s3 with
                | some code => scan rest (idx + 1) true (acc ++ code)
                | none =>
                    match rest with
                    | s4 :: rest4 =>
                        match tryCtSwap4 s1 s2 s3 s4 with
                        | some code => scan rest4 (idx + 1) true (acc ++ code)
                        | none =>
                            if !s1.writes.contains a && !(s1.reads p.decl).contains a then
                              let c1 := s1.c p names d (k + idx) scalars true env cudaOcc bfly tyEnv cudaRo
                              scan (s2 :: s3 :: s4 :: rest4) (idx + 1) hit (acc ++ c1)
                            else none
                    | [] =>
                        if !s1.writes.contains a && !(s1.reads p.decl).contains a then
                          let c1 := s1.c p names d (k + idx) scalars true env cudaOcc bfly tyEnv cudaRo
                          scan [s2, s3] (idx + 1) hit (acc ++ c1)
                        else none
            | s1 :: rest =>
                if !s1.writes.contains a && !(s1.reads p.decl).contains a then
                  let c1 := s1.c p names d (k + idx) scalars true env cudaOcc bfly tyEnv cudaRo
                  scan rest (idx + 1) hit (acc ++ c1)
                else none
          scan s.flat 0 false ""
      match fastBorrow with
      | some code => code
      | none =>
      let r := p.decl.reg a
      -- a strung borrowing gives back what it was lent as nothing by its form (`strung_nothing`), and its run is asked nothing
      let sWire := if n >= 1 && n <= 8 && !s.constWire a n then s.unrollSmallForWire else s
      if n >= 1 && n <= 8 && sWire.constWire a n then
        let decls := String.join ((List.range n).map fun j => s!"{d}    GLEAN_UNUSED {r.type} {a}_{j} = 0; (void){a}_{j};\n")
        let asks := if s.strung p.decl a then "" else String.join ((List.range n).map fun j => s!"{d}    glean_true({a}_{j} == 0);\n")
        s!"{d}\{\n{decls}{sWire.c p names (d ++ "    ") k ((a, n) :: scalars) optMode env cudaOcc bfly tyEnv cudaRo}{asks}{d}}\n"
      else
        let asks := if s.strung p.decl a then "" else String.join ((List.range n).map fun j => s!"{d}    glean_true({a}[{j}] == 0);\n")
        s!"{d}\{\n{d}    GLEAN_UNUSED {r.type} {a}[{n}] = \{ 0 }; (void){a};\n{s.c p names (d ++ "    ") k scalars optMode env cudaOcc bfly tyEnv cudaRo}{asks}{d}}\n"

/-- unwrap outer LICM-hoisted `.let` bindings around a CUDA-eligible statement. -/
private def unwrapCudaLets (s : St) : List (String × Ex) × St :=
  let rec go (seen : List String) : St → List (String × Ex) × St
    | .let x e rest =>
        if seen.contains x then ([], .let x e rest)
        else let (bs, inner) := go (x :: seen) rest; ((x, e) :: bs, inner)
    | st => ([], st)
  go [] s

/-- match affine 1D index `s * x + c` with nonzero constant stride `s != 0`. -/
private def idxAffine1D (x : String) : Ex → Option (Int × Int)
  | .var y => if y == x then some (1, 0) else none
  | .seen "*" [.var y, .num s] | .seen "*" [.num s, .var y] =>
      if y == x && s != 0 then some (s, 0) else none
  | .seen "<<" [.var y, .num sh] =>
      if y == x && 0 ≤ sh && sh ≤ 30 then some ((2 ^ sh.toNat : Nat), 0) else none
  | .seen "+" [e, .num c] | .seen "+" [.num c, e] =>
      (idxAffine1D x e).map fun (s, c0) => (s, c0 + c)
  | .seen "-" [e, .num c] =>
      (idxAffine1D x e).map fun (s, c0) => (s, c0 - c)
  | _ => none

/-- injective coordinate key for 2D-collapsed CUDA loops `(y, x)`:
    - `grid2 sy cy sx cx`: native 2D array `a[sy*y + cy, sx*x + cx]` (`sy != 0, sx != 0`)
    - `flat2 cy cx off`: linearized 2D / strided 1D array `a[cy*y + cx*x + off]` (`cx > 0, |cy| >= cx * W`). -/
private inductive IdxKey2D where
  | grid2 (sy cy sx cx : Int)
  | flat2 (cy cx off : Int)
deriving BEq

/-- extract exact linear form `cy * y + cx * x + off` from an index expression (inlining LICM `midLets`). -/
private def linCoeffs2D (y x : String) (wBound : Option Int) (letMap : List (String × Ex) := []) : Nat → Ex → Option (Int × Int × Int)
  | 0, _ => none
  | fuel + 1, e =>
    match e with
    | .num c => some (0, 0, c)
    | .var v =>
        if v == y then some (1, 0, 0)
        else if v == x then some (0, 1, 0)
        else match letMap.lookup v with
          | some le => linCoeffs2D y x wBound letMap fuel le
          | none => none
    | .seen "+" [a, b] =>
        (linCoeffs2D y x wBound letMap fuel a).bind fun (ay, ax, ac) =>
        (linCoeffs2D y x wBound letMap fuel b).map fun (by_, bx, bc) => (ay + by_, ax + bx, ac + bc)
    | .seen "-" [a, b] =>
        (linCoeffs2D y x wBound letMap fuel a).bind fun (ay, ax, ac) =>
        (linCoeffs2D y x wBound letMap fuel b).map fun (by_, bx, bc) => (ay - by_, ax - bx, ac - bc)
    | .seen "*" [a, .num k] | .seen "*" [.num k, a] =>
        (linCoeffs2D y x wBound letMap fuel a).map fun (ay, ax, ac) => (ay * k, ax * k, ac * k)
    | .seen "<<" [a, .num sh] =>
        if 0 ≤ sh && sh ≤ 30 then
          let f : Int := (2 ^ sh.toNat : Nat)
          (linCoeffs2D y x wBound letMap fuel a).map fun (ay, ax, ac) => (ay * f, ax * f, ac * f)
        else none
    | .seen "|" [a, b] =>
        match wBound, linCoeffs2D y x wBound letMap fuel a, linCoeffs2D y x wBound letMap fuel b with
        | some wVal, some (ay, 0, 0), some (0, 1, 0) =>
            if ay > 0 && ay == (2 ^ ay.toNat.log2 : Nat) && wVal ≤ ay then some (ay, 1, 0) else none
        | some wVal, some (0, 1, 0), some (ay, 0, 0) =>
            if ay > 0 && ay == (2 ^ ay.toNat.log2 : Nat) && wVal ≤ ay then some (ay, 1, 0) else none
        | _, _, _ => none
    | _ => none

private def idxKey2D (y x : String) (wBound : Option Int) (letMap : List (String × Ex) := []) : List Ex → Option IdxKey2D
  | e0 :: e1 :: _ =>
      match idxAffine1D y e0, idxAffine1D x e1 with
      | some (sy, cy), some (sx, cx) => some (.grid2 sy cy sx cx)
      | _, _ => none
  | [e0] =>
      match wBound, linCoeffs2D y x wBound letMap 12 e0 with
      | some wVal, some (cy, cx, off) =>
          if wVal > 0 && cx > 0 && (cy ≥ cx * wVal || -cy ≥ cx * wVal) then
            some (.flat2 cy cx off)
          else none
      | _, _ => none
  | [] => none

private def bindKey (α : Type) [BEq α] (a : String) (k : Option α) (acc : List (String × α)) : Option (List (String × α)) :=
  match k with
  | none => none
  | some kv =>
      match acc.lookup a with
      | none => some ((a, kv) :: acc)
      | some kv' => if kv == kv' then some acc else none

private def stCollectStrided1D (x : String) (locals : List String) (acc : List (String × (Int × Int))) :
    St → Option (List (String × (Int × Int)))
  | .skip => some acc
  | .act _ a i _ =>
      if locals.contains a then some acc
      else match i with | e0 :: _ => bindKey _ a (idxAffine1D x e0) acc | [] => none
  | .swap a i b j | .trade a i _ b j _ =>
      let s1 := if locals.contains a then some acc else match i with | e0 :: _ => bindKey _ a (idxAffine1D x e0) acc | [] => none
      s1.bind fun acc1 =>
        if locals.contains b then some acc1 else match j with | f0 :: _ => bindKey _ b (idxAffine1D x f0) acc1 | [] => none
  | .seq s u => (stCollectStrided1D x locals acc s).bind (stCollectStrided1D x locals · u)
  | .when _ s => stCollectStrided1D x locals acc s
  | .let y _ s | .each _ y _ s => if y == x then none else stCollectStrided1D x locals acc s
  | .once _ a i _ s =>
      let s1 := if locals.contains a then some acc else match i with | e0 :: _ => bindKey _ a (idxAffine1D x e0) acc | [] => none
      s1.bind (stCollectStrided1D x locals · s)
  | .given .. => none
  | .lend a _ s => stCollectStrided1D x (a :: locals) acc s

mutual
private def exStrided1DConfined (x : String) (W : List String) (keys : List (String × (Int × Int))) : Ex → Bool
  | .num _ | .var _ => true
  | .at a i => exsStrided1DConfined x W keys i &&
      (!W.contains a || match i, keys.lookup a with
        | e0 :: _, some kv => idxAffine1D x e0 == some kv
        | _, _ => false)
  | .seen _ i => exsStrided1DConfined x W keys i
private def exsStrided1DConfined (x : String) (W : List String) (keys : List (String × (Int × Int))) : List Ex → Bool
  | [] => true
  | e :: l => exStrided1DConfined x W keys e && exsStrided1DConfined x W keys l
end

private def stStrided1DConfined (D : Decl) (x : String) (W : List String) (keys : List (String × (Int × Int))) : St → Bool
  | .skip => true
  | .act _ _ i e => exsStrided1DConfined x W keys i && exStrided1DConfined x W keys e
  | .swap _ i _ j => exsStrided1DConfined x W keys i && exsStrided1DConfined x W keys j
  | .trade _ i m _ j n => exsStrided1DConfined x W keys i && exsStrided1DConfined x W keys j && exStrided1DConfined x W keys m && exStrided1DConfined x W keys n
  | .seq s u => stStrided1DConfined D x W keys s && stStrided1DConfined D x W keys u
  | .when c s => exStrided1DConfined x W keys c && stStrided1DConfined D x W keys s
  | .let y e s => y != x && exStrided1DConfined x W keys e && stStrided1DConfined D x W keys s
  | .each _ y n s => y != x && exStrided1DConfined x W keys n && stStrided1DConfined D x W keys s
  | .once _ a i c s =>
      let clkOk := match (D.reg a).clock with | none => true | some (_, ce) => ce.reads.all fun b => !W.contains b
      clkOk && exsStrided1DConfined x W keys i && exStrided1DConfined x W keys c && stStrided1DConfined D x W keys s
  | .given .. => false
  | .lend _ _ s => stStrided1DConfined D x W keys s

/-- sound 1D strided cross-lane independence certificate (`a[s * x + c]`, `s != 0`). -/
private def st1DStridedIndep (D : Decl) (x : String) (s : St) : Bool :=
  let W := s.sharedWrites
  let B := s.borrowedNames
  if W.any fun a => B.contains a then false
  else match stCollectStrided1D x [] [] s with
  | none => false
  | some keys => stStrided1DConfined D x W keys s

private def stCollect2D (y x : String) (wBound : Option Int) (locals : List String) (letMap : List (String × Ex))
    (acc : List (String × IdxKey2D)) : St → Option (List (String × IdxKey2D))
  | .skip => some acc
  | .act _ a i _ =>
      if locals.contains a then some acc
      else bindKey _ a (idxKey2D y x wBound letMap i) acc
  | .swap a i b j | .trade a i _ b j _ =>
      let s1 := if locals.contains a then some acc else bindKey _ a (idxKey2D y x wBound letMap i) acc
      s1.bind fun acc1 =>
        if locals.contains b then some acc1 else bindKey _ b (idxKey2D y x wBound letMap j) acc1
  | .seq s u => (stCollect2D y x wBound locals letMap acc s).bind (stCollect2D y x wBound locals letMap · u)
  | .when _ s => stCollect2D y x wBound locals letMap acc s
  | .let v e s =>
      if v == y || v == x then none else stCollect2D y x wBound locals ((v, e) :: letMap) acc s
  | .each _ v _ s => if v == y || v == x then none else stCollect2D y x wBound locals letMap acc s
  | .once _ a i _ s =>
      let s1 := if locals.contains a then some acc else bindKey _ a (idxKey2D y x wBound letMap i) acc
      s1.bind (stCollect2D y x wBound locals letMap · s)
  | .given .. => none
  | .lend a _ s => stCollect2D y x wBound (a :: locals) letMap acc s

mutual
private def ex2DConfined (y x : String) (wBound : Option Int) (letMap : List (String × Ex))
    (W : List String) (keys : List (String × IdxKey2D)) : Ex → Bool
  | .num _ | .var _ => true
  | .at a i => exs2DConfined y x wBound letMap W keys i &&
      (!W.contains a || match keys.lookup a with
        | some kv => idxKey2D y x wBound letMap i == some kv
        | none => false)
  | .seen _ i => exs2DConfined y x wBound letMap W keys i
private def exs2DConfined (y x : String) (wBound : Option Int) (letMap : List (String × Ex))
    (W : List String) (keys : List (String × IdxKey2D)) : List Ex → Bool
  | [] => true
  | e :: l => ex2DConfined y x wBound letMap W keys e && exs2DConfined y x wBound letMap W keys l
end

private def st2DConfined (D : Decl) (y x : String) (wBound : Option Int) (letMap : List (String × Ex))
    (W : List String) (keys : List (String × IdxKey2D)) : St → Bool
  | .skip => true
  | .act _ _ i e => exs2DConfined y x wBound letMap W keys i && ex2DConfined y x wBound letMap W keys e
  | .swap _ i _ j => exs2DConfined y x wBound letMap W keys i && exs2DConfined y x wBound letMap W keys j
  | .trade _ i m _ j n => exs2DConfined y x wBound letMap W keys i && exs2DConfined y x wBound letMap W keys j && ex2DConfined y x wBound letMap W keys m && ex2DConfined y x wBound letMap W keys n
  | .seq s u => st2DConfined D y x wBound letMap W keys s && st2DConfined D y x wBound letMap W keys u
  | .when c s => ex2DConfined y x wBound letMap W keys c && st2DConfined D y x wBound letMap W keys s
  | .let v e s => v != y && v != x && ex2DConfined y x wBound letMap W keys e && st2DConfined D y x wBound ((v, e) :: letMap) W keys s
  | .each _ v n s => v != y && v != x && ex2DConfined y x wBound letMap W keys n && st2DConfined D y x wBound letMap W keys s
  | .once _ a i c s =>
      let clkOk := match (D.reg a).clock with | none => true | some (_, ce) => ce.reads.all fun b => !W.contains b
      clkOk && exs2DConfined y x wBound letMap W keys i && ex2DConfined y x wBound letMap W keys c && st2DConfined D y x wBound letMap W keys s
  | .given .. => false
  | .lend _ _ s => st2DConfined D y x wBound letMap W keys s

/-- sound 2D cross-`(y, x)` independence certificate (`ARCH-7`):
    certifies native 2D grids `a[y+cy, x+cx]` AND linearized/strided 2D grids `a[y*S + x + c]` (`S >= W`)
    with zero cross-thread hazards and full per-thread private `borrow` support. -/
private def st2DIndep (D : Decl) (y x : String) (boundX : Ex) (body : St) : Bool :=
  if y == x || boundX.names.contains y then false
  else
    let W := body.sharedWrites
    let B := body.borrowedNames
    if W.isEmpty || W.any (fun a => B.contains a) || !boundX.reads.all (fun a => !W.contains a) then false
    else
      let wBound : Option Int := match boundX with | .num wv => if wv > 0 then some wv else none | _ => none
      match stCollect2D y x wBound [] [] [] body with
      | none => false
      | some keys => st2DConfined D y x wBound [] W keys body

/-- CUDA stage representation (`ARCH-7`): 1D lane-parallel or 2D `(y, x)` collapsed grid launch. -/
private inductive CudaStage where
  | oneD (bs : List (String × Ex)) (x : String) (bound : Ex) (body : St)
  | twoD (bs : List (String × Ex)) (y : String) (boundY : Ex) (x : String) (boundX : Ex) (body : St)

/-- extract a single CUDA 1D or 2D-collapsed stage if provably parallel-independent (`ARCH-7`). -/
private def cudaStageOf (p : Place) (st : St) : Option CudaStage :=
  let (bs, inner) := unwrapCudaLets st
  match inner with
  | .each _ y boundY outerBody =>
      let (midLets, inner2) := unwrapCudaLets outerBody
      let twoDHit : Option CudaStage :=
        match inner2 with
        | .each _ x boundX innerBody =>
            let midOk := midLets.all fun (lv, le) =>
              lv != y && lv != x && !boundX.names.contains lv && le.reads.all (fun a => !innerBody.sharedWrites.contains a)
            let wrapped := midLets.foldr (fun (lv, le) acc => St.let lv le acc) innerBody
            if midOk && !boundX.names.contains y && st2DIndep p.decl y x boundX wrapped then
              some (.twoD bs y boundY x boundX wrapped)
            else none
        | _ => none
      match twoDHit with
      | some st2 => some st2
      | none =>
          if stIndepAll p.decl y boundY outerBody || st1DStridedIndep p.decl y outerBody then
            some (.oneD bs y boundY outerBody)
          else none
  | _ => none

/-- choose adaptive `__launch_bounds__(blockDim, minBlocks)` attribute for `sm_86`/`sm_75` occupancy
    (1024 threads/SM = 64-reg cap on both `sm_75` and `sm_86`, trimming `kinds` `93r -> 64r` with `0 B` spills). -/
private def cudaLaunchBoundsAttr (bs : Int) (cudaOcc : Bool) (heavy : Bool) : String :=
  if cudaOcc && !heavy then
    if bs == 256 then " GLEAN_CUDA_LAUNCH_BOUNDS"
    else if bs == 128 then " GLEAN_CUDA_BOUNDS(128, 8)"
    else if bs == 64 then " GLEAN_CUDA_BOUNDS(64, 16)"
    else " GLEAN_CUDA_BOUNDS(32, 16)"
  else
    if bs == 256 then " GLEAN_CUDA_BOUNDS(256, 4)"
    else if bs == 128 then " GLEAN_CUDA_BOUNDS(128, 8)"
    else if bs == 64 then " GLEAN_CUDA_BOUNDS(64, 16)"
    else if bs == 32 then " GLEAN_CUDA_BOUNDS(32, 16)"
    else s!" GLEAN_CUDA_BOUNDS({bs}, 2)"

/-- choose SM-saturating 1D single-shot CTA block size (always a multiple of 32 for warp shuffles;
    avoids 46-SM tail quantization on 1K-16K grids while keeping 256-thread CTAs for light/large grids). -/
private def cuda1DBlockSize (n : Int) (heavy : Bool) : Int :=
  if n ≤ 32 then 32
  else if n ≤ 2048 then 64
  else if n ≤ 16384 || (heavy && n ≤ 32768) then 128
  else 256

/-- choose warp-coalesced 2D CTA tile `(bx, by)` (`bx * by <= 256`, coalesced along contiguous inner axis;
    under `soaSwap = true`, `y` is inner contiguous in `w->a[x][y]` so `(bx, by)` aligns with `(boundY, boundX)`). -/
private def cuda2DBlockDim (boundY boundX : Ex) (soaSwap : Bool := false) : Int × Int :=
  let (bOuter, bInner) := if soaSwap then (boundX, boundY) else (boundY, boundX)
  match bOuter, bInner with
  | .num h, .num w =>
      if w ≥ 32 && h ≥ 8 then (32, 8)
      else if w ≥ 16 && h ≥ 16 then (16, 16)
      else if w ≥ 32 && h ≥ 4 then (32, 4)
      else if w ≥ 32 && h ≥ 2 then (32, 2)
      else if w ≥ 32 then (32, 1)
      else if w ≥ 16 && h ≥ 8 then (16, 8)
      else if w ≥ 16 && h ≥ 4 then (16, 4)
      else if w ≥ 8 && h ≥ 8 then (8, 8)
      else (16, 16)
  | _, _ => (32, 8)

/-- emit CUDA let prelude bindings inside a kernel stage, tracking `AbsEnv`, routing `shared` reads through `GLEAN_LDG`,
    and guarding `int32_t` narrowing with `noWideI32Risk`. -/
private def emitCudaLets (p : Place) (bs : List (String × Ex)) (d : String) (optMode : Bool)
    (env : AbsEnv) (namesInit : Said := []) (tailSt : St := .skip) (tyInit : List (String × Nat) := [])
    (cudaRo : CudaReadOpt := {}) :
    String × Said × AbsEnv × List (String × Nat) :=
  let rec go (l : List (String × Ex)) (idx : Nat) (names : Said) (curEnv : AbsEnv) (curTy : List (String × Nat)) (acc : String) :
      String × Said × AbsEnv × List (String × Nat) :=
    match l with
    | [] => (acc, names, curEnv, curTy)
    | (x, e) :: rest =>
        let cx := freshLetCName p names curEnv idx x e
        let names' := if cx == x && !names.any (·.1 == x) then names else (x, cx) :: names
        let av := absValEx p.decl curEnv e
        let nextEnv := (x, av) :: curEnv
        let remSt := rest.foldr (fun (y, ey) accSt => St.let y ey accSt) tailSt
        let tyRaw := exCType p curTy e
        let narrowI32 := optMode && tyRaw != 1 && tyRaw != 3 && av.fitsI32 &&
          !(tyRaw == 2 && stHasShiftRisk x remSt) && remSt.noWideI32Risk x p.decl nextEnv
        let nextTy := (x, if narrowI32 then 0 else tyRaw) :: curTy
        let eC := e.cWith p names [] optMode curEnv false [] curTy cudaRo
        let decl := if narrowI32 then
          s!"{d}const int32_t {cx} = (int32_t)({eC});\n"
        else
          s!"{d}const {cTypeOfRank tyRaw} {cx} = ({cTypeOfRank tyRaw})({eC});\n"
        let unused := if !stUsesVar x remSt then s!"{d}(void){cx};\n" else ""
        go rest (idx + 1) names' nextEnv nextTy (acc ++ decl ++ unused)
  go bs 0 namesInit env tyInit ""

/-- read-only laid/shared register names within a CUDA stage (`reads \ writes`, eligible for `GLEAN_LDG`). -/
private def cudaRoRegs (p : Place) (body : St) : List String :=
  let ws := body.writes
  ((body.reads p.decl).filter fun a => !ws.contains a && !p.lent.contains a && !p.nests.contains a).eraseDups

/-- compile-time `(dimY, dimX)` of a 2D laid or shared register `a`. -/
private def regDims2D (p : Place) (a : String) : Option (Int × Int) :=
  let parse2 : List String → Option (Int × Int)
    | [sy, sx] => (sy.toInt?).bind fun dy => (sx.toInt?).map fun dx => (dy, dx)
    | _ => none
  let rec findLaid : Layout → List (List Int) → Option (Int × Int)
    | [], _ => none
    | (r, szs) :: rest, cs =>
        if r.name == a then
          match cs.headD [] with
          | [dy, dx] => if dy > 0 && dx > 0 then some (dy, dx) else parse2 szs
          | _ => parse2 szs
        else findLaid rest (if szs == [] then cs else cs.tail)
  match findLaid p.regs p.counts with
  | some d => some d
  | none =>
      match p.shared.find? (·.1.name == a) with
      | some (_, szs) => parse2 szs
      | none => none

mutual
private def collectReg2DOffsEx (reg y x : String) : Ex → Option (List (Int × Int))
  | .num _ | .var _ => some []
  | .at b i =>
      (collectReg2DOffsExs reg y x i).bind fun inner =>
        if b != reg then some inner
        else match i with
          | [e0, e1] =>
              match idxOffset y e0, idxOffset x e1 with
              | some cy, some cx => some ((cy, cx) :: inner)
              | _, _ => none
          | _ => none
  | .seen _ i => collectReg2DOffsExs reg y x i
private def collectReg2DOffsExs (reg y x : String) : List Ex → Option (List (Int × Int))
  | [] => some []
  | e :: l =>
      (collectReg2DOffsEx reg y x e).bind fun a =>
      (collectReg2DOffsExs reg y x l).map fun b => a ++ b
end

private def collectReg2DOffsSt (reg y x : String) : St → Option (List (Int × Int))
  | .skip => some []
  | .act _ _ i e =>
      (collectReg2DOffsExs reg y x i).bind fun a => (collectReg2DOffsEx reg y x e).map (a ++ ·)
  | .swap _ i _ j =>
      (collectReg2DOffsExs reg y x i).bind fun a => (collectReg2DOffsExs reg y x j).map (a ++ ·)
  | .trade _ i m _ j o =>
      (collectReg2DOffsExs reg y x i).bind fun a =>
      (collectReg2DOffsExs reg y x j).bind fun b =>
      (collectReg2DOffsEx reg y x m).bind fun c =>
      (collectReg2DOffsEx reg y x o).map fun d => a ++ b ++ c ++ d
  | .seq s t => (collectReg2DOffsSt reg y x s).bind fun a => (collectReg2DOffsSt reg y x t).map (a ++ ·)
  | .when c s => (collectReg2DOffsEx reg y x c).bind fun a => (collectReg2DOffsSt reg y x s).map (a ++ ·)
  | .let v e s =>
      if v == y || v == x then none
      else (collectReg2DOffsEx reg y x e).bind fun a => (collectReg2DOffsSt reg y x s).map (a ++ ·)
  | .each _ v e s =>
      if v == y || v == x then none
      else (collectReg2DOffsEx reg y x e).bind fun a => (collectReg2DOffsSt reg y x s).map (a ++ ·)
  | .once _ _ i c s =>
      (collectReg2DOffsExs reg y x i).bind fun a =>
      (collectReg2DOffsEx reg y x c).bind fun b =>
      (collectReg2DOffsSt reg y x s).map fun d => a ++ b ++ d
  | .given .. => none
  | .lend _ _ s => collectReg2DOffsSt reg y x s

/-- detect a single read-only 2D stencil source array eligible for `10×34` `__shared__` halo tiling
    on `dim3(32, 8)` single-shot 2D CUDA stages (`>= 3` distinct ±1 offsets, proved in-bounds, `0 B` spills). -/
private def detectTile2D (p : Place) (y x : String) (h w bx by_ : Int) (roRegs : List String) (body : St) :
    Option Tile2DInfo :=
  if p.soa || bx != 32 || by_ != 8 || h < 1 || w < 1 then none
  else
    roRegs.findSome? fun a =>
      let r := p.decl.reg a
      let okTy := r.type == "int32_t" || r.type == "uint32_t" || r.type == "int64_t" || r.type == "uint64_t"
      if !okTy || r.index.length != 2 then none
      else match regDims2D p a, collectReg2DOffsSt a y x body with
        | some (dimY, dimX), some offs =>
            let uniq := offs.eraseDups
            -- RTX 3070 roofline gate (R9): L1-resident 5-point stencils (< 512x512) run faster with
            -- barrier-free GLEAN_LDG; reserve 10x34 __shared__ halo tiling for high-reuse 9-pt (>= 7) or >= 512x512 grids.
            if uniq.length < 3 || (uniq.length < 7 && dimY * dimX < 262144) then none
            else
              let ys := uniq.map (·.1)
              let xs := uniq.map (·.2)
              let minY := ys.foldl min (ys.headD 0)
              let maxY := ys.foldl max (ys.headD 0)
              let minX := xs.foldl min (xs.headD 0)
              let maxX := xs.foldl max (xs.headD 0)
              if maxY - minY ≤ 2 && maxX - minX ≤ 2 &&
                 0 ≤ minY && h - 1 + maxY < dimY &&
                 0 ≤ minX && w - 1 + maxX < dimX then
                some { reg := a, yVar := y, xVar := x, baseY := minY, baseX := minX,
                       minY := minY, maxY := maxY, minX := minX, maxX := maxX,
                       dimY := dimY, dimX := dimX }
              else none
        | _, _ => none

/-- emit cooperative bank-conflict-free `10×34` `__shared__` halo tile load for `dim3(32, 8)` CTA. -/
private def emitTile2DLoad (p : Place) (ti : Tile2DInfo) (d : String) : String :=
  let r := p.decl.reg ti.reg
  let tileH : Int := 8 + (ti.maxY - ti.minY)
  let tileW : Int := 32 + (ti.maxX - ti.minX)
  let tileStride : Int := if tileW % 32 == 0 then tileW + 1 else tileW
  let tileElems : Int := tileH * tileW
  let readCell := fill (p.read r) r.index ["_gy", "_gx"]
  let secondLoad :=
    if tileElems ≤ 256 then ""
    else
      s!"{d}    if (_gt_t0 + 256 < {tileElems}) \{\n" ++
      s!"{d}        const int32_t _gt_t1 = _gt_t0 + 256;\n" ++
      s!"{d}        const int32_t _ly = _gt_t1 / {tileW}, _lx = _gt_t1 % {tileW};\n" ++
      s!"{d}        const int32_t _gy = _gt_y0 + _ly, _gx = _gt_x0 + _lx;\n" ++
      s!"{d}        if (_gy >= 0 && _gy < {ti.dimY} && _gx >= 0 && _gx < {ti.dimX}) _g_tile[_ly][_lx] = GLEAN_LDG({readCell});\n" ++
      s!"{d}    }\n"
  s!"{d}__shared__ {r.type} _g_tile[{tileH}][{tileStride}];\n" ++
  s!"{d}\{\n" ++
  s!"{d}    const int32_t _gt_y0 = (int32_t)(blockIdx.y * 8u) + ({ti.baseY});\n" ++
  s!"{d}    const int32_t _gt_x0 = (int32_t)(blockIdx.x * 32u) + ({ti.baseX});\n" ++
  s!"{d}    const int32_t _gt_t0 = (int32_t)(threadIdx.y * 32u + threadIdx.x);\n" ++
  s!"{d}    \{\n" ++
  s!"{d}        const int32_t _ly = _gt_t0 / {tileW}, _lx = _gt_t0 % {tileW};\n" ++
  s!"{d}        const int32_t _gy = _gt_y0 + _ly, _gx = _gt_x0 + _lx;\n" ++
  s!"{d}        if (_gy >= 0 && _gy < {ti.dimY} && _gx >= 0 && _gx < {ti.dimX}) _g_tile[_ly][_lx] = GLEAN_LDG({readCell});\n" ++
  s!"{d}    }\n" ++
  secondLoad ++
  s!"{d}}\n" ++
  s!"{d}GLEAN_STAGE_BARRIER();\n"

/-- emit a single CUDA stage body with 2-level hardware `when` vacuum skip (`BAR.RED.AND` `__syncthreads_and`
    whole-block skip on single-shot heavy stages + warp-convergent `__any_sync`), read-only `GLEAN_LDG` caching,
    and kernel-proved `__shfl_xor_sync` warp-butterfly lowering (`glean.warp_bfly_same_warp`). -/
private def emitCudaStageBody (p : Place) (bs : List (String × Ex)) (x : String) (tidExpr boundC : String)
    (boundEx : Ex) (body : St) (d : String) (optMode : Bool) (cudaOcc : Bool := false)
    (outerNames : Said := []) (outerEnv : AbsEnv := []) (outerTy : List (String × Nat) := [])
    (noLdgRegs : List String := []) (allowBlockSkip : Bool := false) : String :=
  let cx := cname x
  let letRo : CudaReadOpt := { roRegs := if optMode then p.sharedNames else [], tile2D := none }
  let (letDecls, letNames, letEnv, letTy) := emitCudaLets p bs (d ++ "    ") optMode outerEnv outerNames (.each true x boundEx body) outerTy letRo
  let loopEnv := (x, AbsVal.loopIdx (absValEx p.decl letEnv boundEx)) :: letEnv
  let loopTy := (x, 0) :: letTy
  let roRegs := if optMode then (cudaRoRegs p body).filter fun a => !noLdgRegs.contains a else []
  let cudaRo : CudaReadOpt := { roRegs := roRegs, tile2D := none }
  let isHeavyWhen : St → Bool
    | .when _ inner => inner.flat.length ≥ 3 || inner.aluCount ≥ 6 || inner.hasEach || inner.hasTrade
    | _ => false
  match body.flat with
  | [.when cond inner] =>
      let condC := bare (cond.cWith p letNames [] optMode loopEnv false [] loopTy cudaRo)
      let innerC := inner.c p letNames (d ++ "            ") 0 [] optMode loopEnv cudaOcc [] loopTy cudaRo
      let useBarRed := optMode && allowBlockSkip && (inner.flat.length ≥ 3 || inner.aluCount ≥ 6 || inner.hasEach || inner.hasTrade)
      let barRedLine := if useBarRed then s!"{d}    if (__syncthreads_and(!glean_c_)) return;\n" else ""
      s!"{d}\{\n{letDecls}{d}    const int32_t {cx} = {tidExpr};\n{d}    const int glean_c_ = ({cx} < (int32_t)({boundC})) && (({condC}) != 0);\n{barRedLine}{d}    if (__any_sync(0xffffffffu, glean_c_)) \{\n{d}        if (glean_c_) \{\n{innerC}{d}        }\n{d}    }\n{d}}\n"
  | flatSts =>
      let warpAligned : Bool :=
        match boundEx with
        | .num n => n > 0 && n % 32 == 0
        | _ => false
      let bfRegs := if optMode && warpAligned && !body.hasBranch then body.bflyRegs p.decl x else []
      if optMode && allowBlockSkip && bfRegs.isEmpty && flatSts.length ≥ 2 && flatSts.any isHeavyWhen then
        -- R26 Superopt: scoped deadlock-free `BAR.RED.AND` (`__syncthreads_and`) around heavy `when` blocks
        -- inside multi-statement single-shot kernels (every thread in the CTA reaches the barrier unconditionally).
        let emitPart (idx : Nat) (st : St) : String :=
          match st with
          | .when cond inner =>
              if isHeavyWhen st then
                let condC := bare (cond.cWith p letNames [] optMode loopEnv false [] loopTy cudaRo)
                let innerC := inner.c p letNames (d ++ "                ") (idx * 8) [] optMode loopEnv cudaOcc [] loopTy cudaRo
                s!"{d}    \{\n{d}        const int glean_c_ = ({cx} < (int32_t)({boundC})) && (({condC}) != 0);\n{d}        if (!__syncthreads_and(!glean_c_)) \{\n{d}            if (__any_sync(0xffffffffu, glean_c_)) \{\n{d}                if (glean_c_) \{\n{innerC}{d}                }\n{d}            }\n{d}        }\n{d}    }\n"
              else
                let stC := st.c p letNames (d ++ "        ") (idx * 8) [] optMode loopEnv cudaOcc [] loopTy cudaRo
                s!"{d}    if ({cx} < (int32_t)({boundC})) \{\n{stC}{d}    }\n"
          | _ =>
              let stC := st.c p letNames (d ++ "        ") (idx * 8) [] optMode loopEnv cudaOcc [] loopTy cudaRo
              s!"{d}    if ({cx} < (int32_t)({boundC})) \{\n{stC}{d}    }\n"
        let parts := String.join (((List.range flatSts.length).zip flatSts).map fun (idx, st) => emitPart idx st)
        s!"{d}\{\n{letDecls}{d}    const int32_t {cx} = {tidExpr};\n{parts}{d}}\n"
      else
        let bflyMap := ((List.range bfRegs.length).zip bfRegs).map fun (j, rname) => (rname, x, s!"_g_shfl_{j}")
        let bflyPreloads := String.join (bflyMap.map fun (rname, _, lvar) =>
          let r := p.decl.reg rname
          let readSelf := fill (p.read r) r.index [cx]
          let loadExpr := if roRegs.contains rname then s!"GLEAN_LDG({readSelf})" else readSelf
          s!"{d}        const {r.type} {lvar} = {loadExpr};\n")
        let bodyC := body.c p letNames (d ++ "        ") 0 [] optMode loopEnv cudaOcc bflyMap loopTy cudaRo
        s!"{d}\{\n{letDecls}{d}    const int32_t {cx} = {tidExpr};\n{d}    if ({cx} < (int32_t)({boundC})) \{\n{bflyPreloads}{bodyC}{d}    }\n{d}}\n"

/-- emit a 2D-collapsed `(y, x)` CUDA stage body (`ARCH-7` + R8 `__shared__` halo tiling & `GLEAN_LDG`
    + `ARCH-10` `soaSwap` coalescing mapping `threadIdx.x` to `y` for transposed `world closed soa` arrays):
    warp-coalesced inner threads, cooperative `10×34` shared halo tile for 9-pt/large stencils,
    `__any_sync` vacuum skip on top-level `when`, and per-thread register `borrow` support. -/
private def emitCudaStageBody2D (p : Place) (bs : List (String × Ex)) (y : String) (boundY : Ex)
    (x : String) (boundX : Ex) (body : St) (d : String) (optMode : Bool) (cudaOcc : Bool := false)
    (singleShot : Option (Int × Int) := none) (blockDim2D : Int × Int := (32, 8))
    (outerNames : Said := []) (outerEnv : AbsEnv := []) (outerTy : List (String × Nat) := [])
    (soaSwap : Bool := false) (allowTile : Bool := true) (noLdgRegs : List String := [])
    (allowBlockSkip : Bool := false) : String :=
  let cy := cname y
  let cx := cname x
  let letRo : CudaReadOpt := { roRegs := if optMode then p.sharedNames else [], tile2D := none }
  let (letDecls, letNames, letEnv, letTy) :=
    emitCudaLets p bs (d ++ "    ") optMode outerEnv outerNames (.each true y boundY (.each true x boundX body)) outerTy letRo
  let env2D := (x, AbsVal.loopIdx (absValEx p.decl letEnv boundX)) :: (y, AbsVal.loopIdx (absValEx p.decl letEnv boundY)) :: letEnv
  let ty2D := (x, 0) :: (y, 0) :: letTy
  let roRegs := if optMode then (cudaRoRegs p body).filter fun a => !noLdgRegs.contains a else []
  let coordDecls :=
    if soaSwap then
      s!"{d}    const int32_t {cy} = (int32_t)(blockIdx.x * blockDim.x + threadIdx.x);\n{d}    const int32_t {cx} = (int32_t)(blockIdx.y * blockDim.y + threadIdx.y);\n"
    else
      s!"{d}    const int32_t {cx} = (int32_t)(blockIdx.x * blockDim.x + threadIdx.x);\n{d}    const int32_t {cy} = (int32_t)(blockIdx.y * blockDim.y + threadIdx.y);\n"
  match singleShot with
  | some (h, w) =>
      let (bodyLets, bodyCore) := unwrapCudaLets body
      match bodyCore.flat with
      | [.when cond inner] =>
          let cudaRo : CudaReadOpt := { roRegs := roRegs, tile2D := none }
          let (bLetDecls, bLetNames, bLetEnv, bLetTy) :=
            emitCudaLets p bodyLets (d ++ "    ") optMode env2D letNames (.when cond inner) ty2D cudaRo
          let condC := bare (cond.cWith p bLetNames [] optMode bLetEnv false [] bLetTy cudaRo)
          let innerC := inner.c p bLetNames (d ++ "            ") 0 [] optMode bLetEnv cudaOcc [] bLetTy cudaRo
          let useBarRed := optMode && allowBlockSkip && bodyLets.all (fun (_, e) => e.reads.isEmpty) && (inner.flat.length ≥ 3 || inner.aluCount ≥ 6 || inner.hasEach || inner.hasTrade)
          let barRedLine := if useBarRed then s!"{d}    if (__syncthreads_and(!glean_c_)) return;\n" else ""
          s!"{d}\{\n{letDecls}{coordDecls}{bLetDecls}{d}    const int glean_c_ = ({cy} < {h}) && ({cx} < {w}) && (({condC}) != 0);\n{barRedLine}{d}    if (__any_sync(0xffffffffu, glean_c_)) \{\n{d}        if (glean_c_) \{\n{innerC}{d}        }\n{d}    }\n{d}}\n"
      | _ =>
          let tileOpt := if optMode && allowTile && !soaSwap then detectTile2D p y x h w blockDim2D.1 blockDim2D.2 roRegs body else none
          let tileCode := match tileOpt with | some ti => emitTile2DLoad p ti (d ++ "    ") | none => ""
          let cudaRo : CudaReadOpt := { roRegs := roRegs, tile2D := tileOpt }
          let bodyC := body.c p letNames (d ++ "        ") 0 [] optMode env2D cudaOcc [] ty2D cudaRo
          s!"{d}\{\n{letDecls}{tileCode}{coordDecls}{d}    if ({cy} < {h} && {cx} < {w}) \{\n{bodyC}{d}    }\n{d}}\n"
  | none =>
      let cudaRo : CudaReadOpt := { roRegs := roRegs, tile2D := none }
      let bYC := boundY.cWith p letNames [] optMode letEnv false [] letTy cudaRo
      let bXC := boundX.cWith p letNames [] optMode letEnv false [] letTy cudaRo
      let bodyC := body.c p letNames (d ++ "            ") 0 [] optMode env2D cudaOcc [] ty2D cudaRo
      if soaSwap then
        s!"{d}\{\n{letDecls}{d}    const int32_t glean_ny_ = (int32_t)({bYC});\n{d}    const int32_t glean_nx_ = (int32_t)({bXC});\n{d}    for (int32_t {cx} = (int32_t)(blockIdx.y * blockDim.y + threadIdx.y); {cx} < glean_nx_; {cx} += (int32_t)(gridDim.y * blockDim.y)) \{\n{d}        for (int32_t {cy} = (int32_t)(blockIdx.x * blockDim.x + threadIdx.x); {cy} < glean_ny_; {cy} += (int32_t)(gridDim.x * blockDim.x)) \{\n{bodyC}{d}        }\n{d}    }\n{d}}\n"
      else
        s!"{d}\{\n{letDecls}{d}    const int32_t glean_ny_ = (int32_t)({bYC});\n{d}    const int32_t glean_nx_ = (int32_t)({bXC});\n{d}    for (int32_t {cy} = (int32_t)(blockIdx.y * blockDim.y + threadIdx.y); {cy} < glean_ny_; {cy} += (int32_t)(gridDim.y * blockDim.y)) \{\n{d}        for (int32_t {cx} = (int32_t)(blockIdx.x * blockDim.x + threadIdx.x); {cx} < glean_nx_; {cx} += (int32_t)(gridDim.x * blockDim.x)) \{\n{bodyC}{d}        }\n{d}    }\n{d}}\n"

/-- whether a CUDA stage body calls multi-word Q32/IEEE helpers that benefit from a 64-reg budget (`GLEAN_CUDA_BOUNDS(256, 2)`). -/
private def heavyIntrinsicNames : List String :=
  ["mulq", "divq", "sqrtq", "log2q", "hypq", "rootq", "remf", "remd", "fmaf", "fmad", "sqrtd", "divd", "divf"]

mutual
private def exHasHeavy : Ex → Bool
  | .num _ | .var _ => false
  | .at _ i => exsHasHeavy i
  | .seen f i => heavyIntrinsicNames.contains f || exsHasHeavy i

private def exsHasHeavy : List Ex → Bool
  | [] => false
  | e :: es => exHasHeavy e || exsHasHeavy es
end

private def stHasHeavyIntrinsic : St → Bool
  | .skip => false
  | .act _ _ i e => exsHasHeavy i || exHasHeavy e
  | .swap _ i _ j => exsHasHeavy i || exsHasHeavy j
  | .trade _ i m _ j n => exsHasHeavy i || exsHasHeavy j || exHasHeavy m || exHasHeavy n
  | .seq a b => stHasHeavyIntrinsic a || stHasHeavyIntrinsic b
  | .when c b => exHasHeavy c || stHasHeavyIntrinsic b
  | .let _ e b => exHasHeavy e || stHasHeavyIntrinsic b
  | .each _ _ e b => exHasHeavy e || stHasHeavyIntrinsic b
  | .once _ _ i c b => exsHasHeavy i || exHasHeavy c || stHasHeavyIntrinsic b
  | .given _ a _ _ b => exsHasHeavy a || stHasHeavyIntrinsic b
  | .lend _ _ b => stHasHeavyIntrinsic b

/-- whether a 2D CUDA stage accesses a 2D `world closed soa` transposed register `w->a[x][y]`
    (so mapping `threadIdx.x -> y` yields 100% coalesced 128-byte warp memory transactions). -/
private def stUses2DSoaReg (p : Place) (body : St) : Bool :=
  p.soa && ((body.writes ++ body.reads p.decl).any fun a => (p.decl.reg a).index.length == 2)

private def stageReadsAll (p : Place) : CudaStage → List String
  | .oneD bs _ _ body | .twoD bs _ _ _ _ body =>
      (((bs.map (·.2.reads)).flatten ++ body.reads p.decl).filter fun a => !p.lent.contains a).eraseDups

private def stageWritesAll (p : Place) : CudaStage → List String
  | .oneD _ _ _ body | .twoD _ _ _ _ _ body =>
      (body.writes.filter fun a => !p.lent.contains a).eraseDups

private def stageBody : CudaStage → St
  | .oneD _ _ _ body | .twoD _ _ _ _ _ body => body

private def stageHeavy (p : Place) (st : CudaStage) : Bool :=
  let b := stageBody st
  b.hasTrade || b.sharedWrites.length ≥ 8 || stHasHeavyIntrinsic b || stHasKoopmanLoop p b

mutual
/-- verify that every read of any register in `targetRegs` inside `e` uses strictly `idxVars` (exact same-lane coordinates). -/
private def exPointwise (targetRegs : List String) (idxVars : List String) : Ex → Bool
  | .num _ | .var _ => true
  | .at a i =>
      exsPointwise targetRegs idxVars i &&
      (!targetRegs.contains a || i == idxVars.map Ex.var)
  | .seen _ i => exsPointwise targetRegs idxVars i

private def exsPointwise (targetRegs : List String) (idxVars : List String) : List Ex → Bool
  | [] => true
  | e :: l => exPointwise targetRegs idxVars e && exsPointwise targetRegs idxVars l
end

/-- verify that every read AND write of any register in `targetRegs` inside `s` uses strictly `idxVars`
    (zero cross-lane neighbor offsets `[i+-1]`/`[y+-1, x]` and zero shadowing of `idxVars`). -/
private def stPointwise (targetRegs : List String) (idxVars : List String) : St → Bool
  | .skip => true
  | .act _ a i e =>
      (!targetRegs.contains a || i == idxVars.map Ex.var) &&
      exsPointwise targetRegs idxVars i && exPointwise targetRegs idxVars e
  | .swap a i b j =>
      (!targetRegs.contains a || i == idxVars.map Ex.var) &&
      (!targetRegs.contains b || j == idxVars.map Ex.var) &&
      exsPointwise targetRegs idxVars i && exsPointwise targetRegs idxVars j
  | .trade a i m b j o =>
      (!targetRegs.contains a || i == idxVars.map Ex.var) &&
      (!targetRegs.contains b || j == idxVars.map Ex.var) &&
      exsPointwise targetRegs idxVars i && exsPointwise targetRegs idxVars j &&
      exPointwise targetRegs idxVars m && exPointwise targetRegs idxVars o
  | .seq s t => stPointwise targetRegs idxVars s && stPointwise targetRegs idxVars t
  | .when c s => exPointwise targetRegs idxVars c && stPointwise targetRegs idxVars s
  | .let v e s =>
      !idxVars.contains v && exPointwise targetRegs idxVars e && stPointwise targetRegs idxVars s
  | .each _ v e s =>
      !idxVars.contains v && exPointwise targetRegs idxVars e && stPointwise targetRegs idxVars s
  | .once .. | .given .. => false
  | .lend _ _ s => stPointwise targetRegs idxVars s

private def stageIdxVars : CudaStage → List String
  | .oneD _ x _ _ => [x]
  | .twoD _ y _ x _ _ => [y, x]

private def stageOuterLets : CudaStage → List (String × Ex)
  | .oneD bs _ _ _ | .twoD bs _ _ _ _ _ => bs

/-- sound pairwise fusion compatibility between two same-grid CUDA stages:
    either strictly disjoint footprints (any stencil allowed), OR every RAW/WAR/WAW shared register
    is accessed STRICTLY at the exact same thread coordinate (`[x]` in 1D, `[y, x]` in 2D) with zero
    cross-lane neighbor offsets and zero out-of-lane outer `let` reads. -/
private def stageFusiblePair (p : Place) (s1 s2 : CudaStage) : Bool :=
  let r1 := stageReadsAll p s1
  let w1 := stageWritesAll p s1
  let r2 := stageReadsAll p s2
  let w2 := stageWritesAll p s2
  let depRegs := ((w1.filter fun a => r2.contains a || w2.contains a) ++ (w2.filter fun a => r1.contains a)).eraseDups
  if depRegs.isEmpty then true
  else
    let letsClean (st : CudaStage) : Bool :=
      (stageOuterLets st).all fun (_, e) => e.reads.all fun a => !depRegs.contains a
    letsClean s1 && letsClean s2 &&
    stPointwise depRegs (stageIdxVars s1) (stageBody s1) &&
    stPointwise depRegs (stageIdxVars s2) (stageBody s2)

/-- grouped/fused CUDA kernel unit (`ARCH-10` + R14 point-wise dependent fusion):
    - `smallCta`: consecutive `1 <= n <= 256` 1D stages fused in one CTA with `GLEAN_STAGE_BARRIER()`
    - `fused1D`: consecutive disjoint or same-lane point-wise 1D stages (`n > 256`, 0 barriers!)
    - `fused2D`: consecutive disjoint or same-lane point-wise 2D stages (`(h, w, soaSwap)`, 0 barriers!)
    - `single`: standalone 1D or 2D stage -/
private inductive CudaGroup where
  | smallCta (n : Int) (grp : List CudaStage)
  | fused1D (n : Int) (grp : List CudaStage)
  | fused2D (h w : Int) (soaSwap : Bool) (grp : List CudaStage)
  | single (st : CudaStage)

-- ARCH-18: Trap-free check for 1-warp-per-row `__shfl_xor_sync` associative reductions (zero div/mod traps).
mutual
private def exWarpTrapFree : Ex → Bool
  | .num _ | .var _ => true
  | .at _ i => exsWarpTrapFree i
  | .seen "/" [a, .num m] | .seen "%" [a, .num m] => m > 0 && exWarpTrapFree a
  | .seen "/" _ | .seen "%" _ => false
  | .seen _ i => exsWarpTrapFree i
private def exsWarpTrapFree : List Ex → Bool
  | [] => true
  | e :: es => exWarpTrapFree e && exsWarpTrapFree es
end

/-- Recognized 1-warp-per-row `__shfl_xor_sync` associative reduction (`ARCH-18`, `SC-049`/`AG04`/`RevAct`):
    `each rowVar < mRows { midLets; each dVar < dLen { inLets; acc_k[rowVar] (+|-|^)= rhs_k } }`
    with `dLen ∈ {32, 64, 128, 256, 512, 1024}` and 1..2 distinct whole 32/64-bit 1D accumulators. -/
private structure WarpReduce1DInfo where
  rowVar : String
  mRows : Int
  midLets : List (String × Ex)
  dVar : String
  dLen : Int
  innerBody : St
  inLets : List (String × Ex)
  leaf : St
  accs : List (Act × String × Ex)

private def detectWarpReduce1D (p : Place) (bs : List (String × Ex)) (rowVar : String) (mRows : Int) (body : St) :
    Option WarpReduce1DInfo :=
  if mRows < 1 || mRows > 262140 || (!p.shared.isEmpty && rowVar == "sh") || bs.any (·.1 == rowVar) then none
  else
    let (midLets, core) := unwrapCudaLets body
    match core with
    | .each _ dVar (.num dLen) innerBody =>
        let dOk := dLen == 32 || dLen == 64 || dLen == 128 || dLen == 256 || dLen == 512 || dLen == 1024
        if !dOk || dVar == rowVar || (!p.shared.isEmpty && dVar == "sh") ||
            midLets.any (·.1 == dVar) || bs.any (·.1 == dVar) ||
            innerBody.hasBranch || innerBody.hasTrade || !innerBody.borrowedNames.isEmpty then none
        else
          let (inLets, leaf) := unwrapCudaLets innerBody
          let midOk := midLets.all fun (lv, le) => lv != rowVar && exWarpTrapFree le
          let inOk := inLets.all fun (lv, le) => lv != rowVar && lv != dVar && exWarpTrapFree le
          if !midOk || !inOk || leaf.hasEach then none
          else
            let flat := leaf.flat
            if flat.isEmpty || flat.length > 2 then none
            else
              let parseAct : St → Option (Act × String × Ex)
                | .act op accReg [.var rv] rhs =>
                    if rv != rowVar || (op != .add && op != .sub && op != .flip) then none
                    else
                      let rAcc := p.decl.reg accReg
                      if p.nests.contains accReg || p.lent.contains accReg || p.sharedNames.contains accReg ||
                          !whole rAcc || (rAcc.octets != 4 && rAcc.octets != 8) || rAcc.index.length != 1 ||
                          !exWarpTrapFree rhs then none
                      else some (op, accReg, rhs)
                | _ => none
              let parsed := flat.filterMap parseAct
              if parsed.length != flat.length then none
              else
                let accNames := parsed.map fun (_, a, _) => a
                if accNames.eraseDups.length != accNames.length then none
                else
                  let allReads :=
                    (bs.map (·.2.reads)).flatten ++ (midLets.map (·.2.reads)).flatten ++
                    (inLets.map (·.2.reads)).flatten ++ (parsed.map fun (_, _, e) => e.reads).flatten
                  if !apart accNames allReads then none
                  else some { rowVar := rowVar, mRows := mRows, midLets := midLets, dVar := dVar,
                              dLen := dLen, innerBody := innerBody, inLets := inLets, leaf := leaf, accs := parsed }
    | _ => none

/-- sound same-grid adjacent CUDA stage fusion (`ARCH-10` + R14 point-wise dependent fusion):
    merges compatible adjacent disjoint OR same-lane point-wise 1D/2D single-shot stages while
    guarding `<= 64` regs / `0 B` spills (max 4 stages, `<= 12` shared writes, at most 1 heavy-intrinsic
    stage, no conflicting `bfly`/`tile2D`/`warpReduce`/`trade`, and coherent `noLdgRegs` on mutated arrays). -/
private def fuseCudaStages (p : Place) (optMode : Bool) (stages : List CudaStage) : List CudaGroup :=
  let canJoinGroup (grp : List CudaStage) (st : CudaStage) : Bool :=
    let b := stageBody st
    if grp.length ≥ 4 || b.hasTrade then false
    else if grp.any (fun g => (stageBody g).hasTrade) then false
    else
      let totalWrites := (grp.map fun g => (stageBody g).sharedWrites.length).foldl (· + ·) 0 + b.sharedWrites.length
      let heavyCnt := (grp.filter fun g => stHasHeavyIntrinsic (stageBody g)).length + (if stHasHeavyIntrinsic b then 1 else 0)
      totalWrites ≤ 12 && heavyCnt ≤ 1 && grp.all (fun g => stageFusiblePair p st g)
  let stageHasBfly1D : CudaStage → Bool
    | .oneD _ x (.num n) body => n > 0 && n % 32 == 0 && !body.hasBranch && !(body.bflyRegs p.decl x).isEmpty
    | _ => false
  let stageHasWarpRed1D : CudaStage → Bool
    | .oneD bs x (.num n) body => optMode && (detectWarpReduce1D p bs x n body).isSome
    | _ => false
  let stageHasTile2D (soaSwap : Bool) : CudaStage → Bool
    | .twoD _ y (.num h) x (.num w) body =>
        if soaSwap then false
        else
          let (bx, by_) := cuda2DBlockDim (.num h) (.num w) false
          let roRegs := cudaRoRegs p body
          (detectTile2D p y x h w bx by_ roRegs body).isSome
    | _ => false
  let rec go : List CudaStage → List CudaGroup
    | [] => []
    | st :: rest =>
        let tail := go rest
        match st, tail with
        | .oneD _ _ (.num n) _, .smallCta m grp :: tl =>
            if !stageHasWarpRed1D st && 1 ≤ n && n ≤ 256 && n == m then .smallCta n (st :: grp) :: tl
            else if !stageHasWarpRed1D st && 1 ≤ n && n ≤ 256 then .smallCta n [st] :: .smallCta m grp :: tl
            else .single st :: .smallCta m grp :: tl
        | .oneD _ _ (.num n) _, .single (s2@(.oneD _ _ (.num m) _)) :: tl =>
            if !stageHasWarpRed1D st && !stageHasWarpRed1D s2 && 1 ≤ n && n ≤ 256 && n == m then .smallCta n [st, s2] :: tl
            else if optMode && 256 < n && n ≤ 16776960 && n == m &&
                !stageHasBfly1D st && !stageHasBfly1D s2 && !stageHasWarpRed1D st && !stageHasWarpRed1D s2 && canJoinGroup [s2] st then
              .fused1D n [st, s2] :: tl
            else if !stageHasWarpRed1D st && 1 ≤ n && n ≤ 256 then .smallCta n [st] :: .single s2 :: tl
            else .single st :: .single s2 :: tl
        | .oneD _ _ (.num n) _, .fused1D m grp :: tl =>
            if optMode && 256 < n && n ≤ 16776960 && n == m &&
                !stageHasBfly1D st && !stageHasWarpRed1D st && canJoinGroup grp st then
              .fused1D n (st :: grp) :: tl
            else if !stageHasWarpRed1D st && 1 ≤ n && n ≤ 256 then .smallCta n [st] :: .fused1D m grp :: tl
            else .single st :: .fused1D m grp :: tl
        | .twoD _ _ (.num h1) _ (.num w1) b1, .single (s2@(.twoD _ _ (.num h2) _ (.num w2) b2)) :: tl =>
            let soa1 := stUses2DSoaReg p b1
            let soa2 := stUses2DSoaReg p b2
            let (bx, by_) := cuda2DBlockDim (.num h1) (.num w1) soa1
            let limOk := if soa1 then (1 ≤ h1 && h1 ≤ 65535 * bx && 1 ≤ w1 && w1 ≤ 65535 * by_)
                         else (1 ≤ h1 && h1 ≤ 65535 * by_ && 1 ≤ w1 && w1 ≤ 65535 * bx)
            if optMode && h1 == h2 && w1 == w2 && soa1 == soa2 && limOk &&
                !stageHasTile2D soa1 st && !stageHasTile2D soa2 s2 && canJoinGroup [s2] st then
              .fused2D h1 w1 soa1 [st, s2] :: tl
            else .single st :: .single s2 :: tl
        | .twoD _ _ (.num h1) _ (.num w1) b1, .fused2D h2 w2 soa2 grp :: tl =>
            let soa1 := stUses2DSoaReg p b1
            if optMode && h1 == h2 && w1 == w2 && soa1 == soa2 &&
                !stageHasTile2D soa1 st && canJoinGroup grp st then
              .fused2D h1 w1 soa1 (st :: grp) :: tl
            else .single st :: .fused2D h2 w2 soa2 grp :: tl
        | .oneD _ _ (.num n) _, other =>
            if !stageHasWarpRed1D st && 1 ≤ n && n ≤ 256 then .smallCta n [st] :: other else .single st :: other
        | _, other => .single st :: other
  -- normalize 1-element `smallCta` back to `.single` so standalone small stages use the standard emitter
  (go stages).map fun
    | .smallCta _ [st] => .single st
    | g => g

/-- flatten `.seq` and interleaved pure `.let` bindings into individual CUDA stages (`ARCH-10`),
    threading only the subset of outer `let`s actually referenced by each stage (fixing multi-`let`
    CUDA emission and eliminating unused-variable warnings across multi-kernel laws). -/
private def flattenCudaStages (p : Place) (optMode : Bool) : List (String × Ex) → St → Option (List CudaStage)
  | _, .skip => some []
  | bs, .let x e s =>
      if !bs.any (·.1 == x) && e.reads.all (fun a => !s.sharedWrites.contains a) then
        flattenCudaStages p optMode (bs ++ [(x, e)]) s
      else none
  | bs, .seq a b =>
      (flattenCudaStages p optMode bs a).bind fun sa =>
      (flattenCudaStages p optMode bs b).map fun sb => sa ++ sb
  | bs, st =>
      let rec filterLets : List (String × Ex) → St → List (String × Ex)
        | [], _ => []
        | (x, e) :: rest, target =>
            let keptRest := filterLets rest target
            if stUsesVar x target || keptRest.any (fun (_, re) => re.names.contains x) then
              (x, e) :: keptRest
            else keptRest
      let expanded := if optMode then expandLinearRungsForCuda p st else [st]
      let rec mapStages : List St → Option (List CudaStage)
        | [] => some []
        | u :: us =>
            let bsUsed := filterLets bs u
            let wrapped := bsUsed.foldr (fun (x, e) acc => St.let x e acc) u
            (cudaStageOf p wrapped).bind fun cs =>
            (mapStages us).map fun rest => cs :: rest
      mapStages expanded

-- Detect periodic `shared` N4 key-reuse 1D CUDA tiling (`each x < mult * P { let ki = x & (P - 1); ... sh[ki] ... }`):
-- launches `P` threads × `mult` (`2` or `4`) coalesced stride-`P` lanes/thread, hoisting every `GLEAN_LDG(sh->s[ki])`
-- ONCE before `#pragma unroll` (`mult×` fewer shared slab loads & `mult×` fewer CTAs, 0 B spills, 100% coalesced).
mutual
private def exAllSharedAtKi (shRegs : List String) (ki : String) : Ex → Bool
  | .num _ | .var _ => true
  | .at a idx =>
      exAllSharedAtKis shRegs ki idx && (!shRegs.contains a || match idx with | [.var v] => v == ki | _ => false)
  | .seen _ i => exAllSharedAtKis shRegs ki i
private def exAllSharedAtKis (shRegs : List String) (ki : String) : List Ex → Bool
  | [] => true
  | e :: l => exAllSharedAtKi shRegs ki e && exAllSharedAtKis shRegs ki l
end

private def stAllSharedAtKi (shRegs : List String) (ki x : String) : St → Bool
  | .skip => true
  | .act _ a i e =>
      (!shRegs.contains a || match i with | [.var v] => v == ki | _ => false) &&
      exAllSharedAtKis shRegs ki i && exAllSharedAtKi shRegs ki e
  | .swap a i b j =>
      (!shRegs.contains a || match i with | [.var v] => v == ki | _ => false) &&
      (!shRegs.contains b || match j with | [.var v] => v == ki | _ => false) &&
      exAllSharedAtKis shRegs ki i && exAllSharedAtKis shRegs ki j
  | .trade a i m b j n =>
      (!shRegs.contains a || match i with | [.var v] => v == ki | _ => false) &&
      (!shRegs.contains b || match j with | [.var v] => v == ki | _ => false) &&
      exAllSharedAtKis shRegs ki i && exAllSharedAtKis shRegs ki j &&
      exAllSharedAtKi shRegs ki m && exAllSharedAtKi shRegs ki n
  | .seq s t => stAllSharedAtKi shRegs ki x s && stAllSharedAtKi shRegs ki x t
  | .let v e s => v != ki && v != x && exAllSharedAtKi shRegs ki e && stAllSharedAtKi shRegs ki x s
  | .lend _ _ s => stAllSharedAtKi shRegs ki x s
  | _ => false

private def periodicSharedTile1D (p : Place) (bs : List (String × Ex)) (x : String) (n : Int) (body : St) :
    Option (String × Int × Int × Int × List String × St) :=
  if !bs.isEmpty || p.shared.isEmpty || body.hasBranch || body.hasTrade || body.hasEach ||
      !(body.bflyRegs p.decl x).isEmpty then none
  else
    match body with
    | .let ki (.seen "&" [.var x', .num mask]) inner
    | .let ki (.seen "&" [.num mask, .var x']) inner =>
        if x' != x || ki == x || ki == "sh" || x == "sh" ||
            x == "_g_tid" || ki == "_g_tid" || x == "_gs_" || ki == "_gs_" ||
            inner.allNames.contains "_g_tid" || inner.allNames.contains "_gs_" || mask < 4095 then none
        else
          let period : Int := mask + 1
          let pNat := period.toNat
          if period < 4096 || period > 65536 || (pNat &&& (pNat - 1)) != 0 || n ≤ period || n % period != 0 then none
          else
            let mult : Int := n / period
            let (lanes, nThreads) : Int × Int :=
              if mult == 2 then (2, period)
              else if mult == 4 then (4, period)
              else if mult > 4 && mult % 4 == 0 && (n / 4) ≤ 8388480 then (4, n / 4)
              else (0, 0)
            if lanes == 0 then none
            else
              let shUsed := ((inner.reads p.decl).filter p.sharedNames.contains).eraseDups
              let shSizeOk (s : String) : Bool :=
                match p.shared.find? (fun (r, _) => r.name == s) with
                | some (_, [szStr]) =>
                    let clean := String.ofList (szStr.toList.filter fun c => c != ' ' && c != '\t' && c != '\n' && c != '\r')
                    match clean.toInt? with | some sz => sz ≥ period | none => false
                | _ => false
              if shUsed.length < 2 || shUsed.length > 6 || !shUsed.all shSizeOk then none
              else if !stAllSharedAtKi shUsed ki x inner then none
              else some (ki, period, nThreads, lanes, shUsed, inner)
    | _ => none

/-- emit portable sm_75/sm_86 CUDA kernels & launchers for `St.indep`- / 2D- / strided-certified laws (`ARCH-7` + `ARCH-10`),
    flattening 2D `(y, x)` independent loops into native `dim3` warp-coalesced grids (with `soaSwap` for `world closed soa`),
    tiling periodic `shared` N4 1D loops into coalesced `mult`-lane/thread stride-`P` kernels (`R23`),
    fusing adjacent disjoint same-grid 1D/2D single-shot stages into ONE kernel with `0` barriers (`fuseCudaStages`),
    fusing `>= 2` consecutive small-bound (`1 <= N <= 256`) stages into ONE CTA kernel with `GLEAN_STAGE_BARRIER()`,
    and applying adaptive `__launch_bounds__(blockDim, minBlocks)` for `0 B` spills and high SM occupancy. -/

def St.cudaKernels (p : Place) (name args : String) (s : St) (back : Bool) (optMode : Bool := false) (cudaOcc : Bool := false) : Option String :=
  if p.nested then none else
  match flattenCudaStages p optMode [] s with
  | none => none
  | some stages =>
    if stages.isEmpty then none
    else
    let groups := fuseCudaStages p optMode stages
    let suf := if back then "_back" else ""
    let shUnused := if !p.shared.isEmpty && ((args.splitOn "*sh").length > 1 || (args.splitOn " sh").length > 1) then "    (void)sh;\n" else ""
    let outerDecls := ""
    let outerNames : Said := []
    let outerEnv : AbsEnv := []
    let outerTy : List (String × Nat) := []
    let indexed := (List.range groups.length).zip groups
    let kernels := String.join (indexed.map fun (gidx, grp) =>
      match grp with
      | .smallCta n sts =>
          -- Multi-stage fused single-CTA kernel (`1 <= N <= 256`): 1 launch, stages separated by `__syncthreads()`.
          let bs : Int := if n ≤ 32 then 32 else if n ≤ 64 then 64 else if n ≤ 128 then 128 else 256
          let heavy := sts.any (stageHeavy p)
          let lb := cudaLaunchBoundsAttr bs cudaOcc heavy
          let kernelWrites := (sts.map (stageWritesAll p)).flatten.eraseDups
          let stageBlocks := sts.filterMap fun st =>
            match st with
            | .oneD bs x bound body =>
                some (emitCudaStageBody p bs x "(int32_t)threadIdx.x" (toString n) bound body "    " optMode cudaOcc outerNames outerEnv outerTy kernelWrites)
            | _ => none
          let joined := "    GLEAN_STAGE_BARRIER();\n".intercalate stageBlocks
          let wU := if (joined.splitOn "w->").length ≤ 1 && (outerDecls.splitOn "w->").length ≤ 1 then "    (void)w;\n" else ""
          s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{wU}{outerDecls}{joined}}\n"
      | .fused1D n sts =>
          -- Same-grid adjacent disjoint/point-wise 1D stage fusion (`ARCH-10` + R14): 1 launch, 0 barriers, coherent `noLdgRegs`!
          let heavy := sts.any (stageHeavy p)
          let bsz : Int := cuda1DBlockSize n heavy
          let lb := cudaLaunchBoundsAttr bsz cudaOcc heavy
          let kernelWrites := (sts.map (stageWritesAll p)).flatten.eraseDups
          let stageBlocks := sts.filterMap fun st =>
            match st with
            | .oneD bs x bound body =>
                some (emitCudaStageBody p bs x "(int32_t)(blockIdx.x * blockDim.x + threadIdx.x)" (toString n) bound body "    " optMode cudaOcc outerNames outerEnv outerTy kernelWrites)
            | _ => none
          let joined := String.join stageBlocks
          let wU := if (joined.splitOn "w->").length ≤ 1 && (outerDecls.splitOn "w->").length ≤ 1 then "    (void)w;\n" else ""
          s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{wU}{outerDecls}{joined}}\n"
      | .fused2D h w soaSwap sts =>
          -- Same-grid adjacent disjoint/point-wise 2D stage fusion (`ARCH-10` + R14): 1 launch, 0 barriers, `soaSwap` coalesced, coherent `noLdgRegs`!
          let (bx, by_) := cuda2DBlockDim (.num h) (.num w) soaSwap
          let bsz : Int := bx * by_
          let heavy := sts.any (stageHeavy p)
          let lb := cudaLaunchBoundsAttr bsz cudaOcc heavy
          let kernelWrites := (sts.map (stageWritesAll p)).flatten.eraseDups
          let stageBlocks := sts.filterMap fun st =>
            match st with
            | .twoD bs y boundY x boundX body =>
                some (emitCudaStageBody2D p bs y boundY x boundX body "    " optMode cudaOcc (some (h, w)) (bx, by_) outerNames outerEnv outerTy soaSwap false kernelWrites)
            | _ => none
          let joined := String.join stageBlocks
          let wU := if (joined.splitOn "w->").length ≤ 1 && (outerDecls.splitOn "w->").length ≤ 1 then "    (void)w;\n" else ""
          s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{wU}{outerDecls}{joined}}\n"
      | .single (.oneD bs x bound body) =>
          let singleShotN : Option Int :=
            if !optMode then none
            else match bound with
              | .num n => if 1 ≤ n && n ≤ 16776960 then some n else none
              | _ => none
          let heavy := body.hasTrade || body.sharedWrites.eraseDups.length ≥ 8 || stHasHeavyIntrinsic body || stHasKoopmanLoop p body
          match singleShotN with
          | some n =>
              match periodicSharedTile1D p bs x n body with
              | some (ki, period, nThreads, lanes, shUsed, inner) =>
                  let lb := " GLEAN_CUDA_LAUNCH_BOUNDS_128"
                  let cki := cname ki
                  let cx := cname x
                  let shBinds := shUsed.map fun s => (s, p.decl.reg s, s!"_g_sh_{s}")
                  let shDecls := String.join (shBinds.map fun (s, rs, vnm) =>
                    s!"        const {rs.type} {vnm} = GLEAN_LDG(sh->{s}[{cki}]);\n")
                  let innerSub := shBinds.foldl (fun st (s, _, vnm) => st.substEx (.at s [.var ki]) vnm) inner
                  let wRegs := (innerSub.writes.eraseDups).filter fun a =>
                    !p.lent.contains a && !p.nests.contains a && (p.decl.reg a).index.length == 1 &&
                    stAllSharedAtKi [a] x ki innerSub
                  let promoRegs := if wRegs.length ≤ 6 then wRegs else []
                  let pPromo : Place :=
                    if promoRegs.isEmpty then p
                    else { p with regs := p.regs.map fun (r, sz) =>
                      if promoRegs.contains r.name then ({ r with place := s!"_g_l_{r.name}" }, sz) else (r, sz) }
                  let promoLoads := String.join (promoRegs.map fun a =>
                    let ra := p.decl.reg a
                    s!"            {ra.type} _g_l_{a} = w->{a}[{cx}];\n")
                  let promoStores := String.join (promoRegs.map fun a =>
                    s!"            w->{a}[{cx}] = _g_l_{a};\n")
                  let roRegs := cudaRoRegs p innerSub
                  let envSh := shBinds.foldl (fun e (_, rs, vnm) => (vnm, strengthenAbs (AbsVal.ofRing rs.ring)) :: e) outerEnv
                  let tySh := shBinds.foldl (fun t (_, rs, vnm) =>
                    let rk : Nat := match rs.type with | "uint32_t" => 1 | "int64_t" => 2 | "uint64_t" => 3 | _ => 0
                    (vnm, rk) :: t) outerTy
                  let envLoop := (x, AbsVal.loopIdx (absValEx p.decl outerEnv bound)) :: (ki, AbsVal.loopIdx (.const period)) :: envSh
                  let tyLoop := (x, 0) :: (ki, 0) :: tySh
                  let bodyC := innerSub.c pPromo outerNames "            " 0 [] true envLoop cudaOcc [] tyLoop { roRegs := roRegs }
                  let wU := if promoRegs.isEmpty && (bodyC.splitOn "w->").length ≤ 1 && (outerDecls.splitOn "w->").length ≤ 1 then "    (void)w;\n" else ""
                  let tidDecl :=
                    if nThreads == period then
                      s!"    const int32_t {cki} = (int32_t)(blockIdx.x * blockDim.x + threadIdx.x);\n    if ({cki} < {period}) \{\n"
                    else
                      s!"    const int32_t _g_tid = (int32_t)(blockIdx.x * blockDim.x + threadIdx.x);\n    if (_g_tid < {nThreads}) \{\n        const int32_t {cki} = _g_tid & {period - 1};\n"
                  let baseVar := if nThreads == period then cki else "_g_tid"
                  s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{wU}{outerDecls}" ++
                  s!"    \{\n{tidDecl}{shDecls}" ++
                  s!"        #pragma unroll 1\n" ++
                  s!"        for (int32_t _gs_ = 0; _gs_ < {lanes}; _gs_++) \{\n" ++
                  s!"            const int32_t {cx} = {baseVar} + _gs_ * {nThreads};\n" ++
                  s!"{promoLoads}{bodyC}{promoStores}        }\n    }\n    }\n}\n"
              | none =>
                  match detectWarpReduce1D p bs x n body with
                  | some winfo =>
                      -- ARCH-18: 1-warp-per-row `__shfl_xor_sync` associative reduction (`4` warps/CTA, `0` SMEM, `0` atomics, `0` barriers!)
                      let lb := cudaLaunchBoundsAttr 128 cudaOcc heavy
                      let cRow := cname winfo.rowVar
                      let cD := cname winfo.dVar
                      let letRo : CudaReadOpt := { roRegs := p.sharedNames, tile2D := none }
                      let (letDecls, letNames, letEnv, letTy) :=
                        emitCudaLets p bs "        " true outerEnv outerNames (.each true winfo.rowVar (.num winfo.mRows) body) outerTy letRo
                      let rowEnv := (winfo.rowVar, AbsVal.loopIdx (.const winfo.mRows)) :: letEnv
                      let rowTy := (winfo.rowVar, 0) :: letTy
                      let roRegs := cudaRoRegs p body
                      let cudaRo : CudaReadOpt := { roRegs := roRegs, tile2D := none }
                      let (midDecls, midNames, midEnv, midTy) :=
                        emitCudaLets p winfo.midLets "            " true rowEnv letNames (.each true winfo.dVar (.num winfo.dLen) winfo.innerBody) rowTy cudaRo
                      let dEnv := (winfo.dVar, AbsVal.loopIdx (.const winfo.dLen)) :: midEnv
                      let dTy := (winfo.dVar, 0) :: midTy
                      let (inDecls, inNames, inEnv, inTy) :=
                        emitCudaLets p winfo.inLets "                " true dEnv midNames winfo.leaf dTy cudaRo
                      let idxAccs := (List.range winfo.accs.length).zip winfo.accs
                      let accDecls := String.join (idxAccs.map fun (ai, (_, accReg, _)) =>
                        let uTy := if (p.decl.reg accReg).octets == 8 then "uint64_t" else "uint32_t"
                        s!"        {uTy} _g_wacc_{ai} = 0u;\n")
                      let accSteps := String.join (idxAccs.map fun (ai, (op, accReg, rhs)) =>
                        let uTy := if (p.decl.reg accReg).octets == 8 then "uint64_t" else "uint32_t"
                        let redOp := if op == .flip then "^" else "+"
                        let rhsC := rhs.cWith p inNames [] true inEnv false [] inTy cudaRo
                        s!"                _g_wacc_{ai} {redOp}= ({uTy})({rhsC});\n")
                      let accShfls := String.join (idxAccs.map fun (ai, (op, accReg, _)) =>
                        let is64 := (p.decl.reg accReg).octets == 8
                        let uTy := if is64 then "uint64_t" else "uint32_t"
                        let shflTy := if is64 then "unsigned long long" else "unsigned int"
                        let redOp := if op == .flip then "^" else "+"
                        String.join ([16, 8, 4, 2, 1].map fun delta =>
                          s!"        _g_wacc_{ai} {redOp}= ({uTy})__shfl_xor_sync(0xffffffffu, ({shflTy})_g_wacc_{ai}, {delta}, 32);\n"))
                      let accCommits := String.join (idxAccs.map fun (ai, (op, accReg, _)) =>
                        let rAcc := p.decl.reg accReg
                        let uTy := if rAcc.octets == 8 then "uint64_t" else "uint32_t"
                        let commitOp := match op with | .add => "+" | .sub => "-" | .flip => "^" | .turn => "+"
                        let at_ := fill rAcc.place rAcc.index [cRow]
                        s!"            {at_} = ({rAcc.type})(({uTy}){at_} {commitOp} _g_wacc_{ai});\n")
                      s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{outerDecls}" ++
                      s!"    \{\n{letDecls}" ++
                      s!"        const int32_t glean_tid_ = (int32_t)(blockIdx.x * blockDim.x + threadIdx.x);\n" ++
                      s!"        const int32_t {cRow} = glean_tid_ >> 5;\n" ++
                      s!"        const int32_t glean_lane_ = glean_tid_ & 31;\n" ++
                      s!"{accDecls}" ++
                      s!"        if ({cRow} < {winfo.mRows}) \{\n{midDecls}" ++
                      s!"            for (int32_t {cD} = glean_lane_; {cD} < {winfo.dLen}; {cD} += 32) \{\n" ++
                      s!"{inDecls}{accSteps}            }\n" ++
                      s!"        }\n" ++
                      s!"{accShfls}" ++
                      s!"        if ({cRow} < {winfo.mRows} && glean_lane_ == 0) \{\n" ++
                      s!"{accCommits}        }\n    }\n}\n"
                  | none =>
                      let bsz : Int := cuda1DBlockSize n heavy
                      let lb := cudaLaunchBoundsAttr bsz cudaOcc heavy
                      let stageCode := emitCudaStageBody p bs x "(int32_t)(blockIdx.x * blockDim.x + threadIdx.x)" (toString n) bound body "    " optMode cudaOcc outerNames outerEnv outerTy [] true
                      let wU := if (stageCode.splitOn "w->").length ≤ 1 && (outerDecls.splitOn "w->").length ≤ 1 then "    (void)w;\n" else ""
                      s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{wU}{outerDecls}{stageCode}}\n"
          | none =>
              let lb := cudaLaunchBoundsAttr 256 cudaOcc heavy
              let bC := bound.cWith p outerNames [] optMode outerEnv false [] outerTy
              let stageCode := emitCudaStageBody p bs x "(glean_base_ + (int32_t)threadIdx.x)" "glean_n_" bound body "        " optMode cudaOcc outerNames outerEnv outerTy [] false
              let wU := if (stageCode.splitOn "w->").length ≤ 1 && (outerDecls.splitOn "w->").length ≤ 1 then "    (void)w;\n" else ""
              s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{wU}{outerDecls}    const int32_t glean_n_ = (int32_t)({bC});\n    for (int32_t glean_base_ = (int32_t)(blockIdx.x * blockDim.x); glean_base_ < glean_n_; glean_base_ += (int32_t)(gridDim.x * blockDim.x)) \{\n{stageCode}    }\n}\n"
      | .single (.twoD bs y boundY x boundX body) =>
          let soaSwap := stUses2DSoaReg p body
          let (bx, by_) := cuda2DBlockDim boundY boundX soaSwap
          let bsz : Int := bx * by_
          let heavy := body.hasTrade || body.sharedWrites.length ≥ 8 || stHasHeavyIntrinsic body || stHasKoopmanLoop p body
          let lb := cudaLaunchBoundsAttr bsz cudaOcc heavy
          let singleShot2D : Option (Int × Int) :=
            if !optMode then none
            else match boundY, boundX with
              | .num h, .num w =>
                  if soaSwap then
                    if 1 ≤ h && h ≤ 65535 * bx && 1 ≤ w && w ≤ 65535 * by_ then some (h, w) else none
                  else
                    if 1 ≤ h && h ≤ 65535 * by_ && 1 ≤ w && w ≤ 65535 * bx then some (h, w) else none
              | _, _ => none
          let stageCode := emitCudaStageBody2D p bs y boundY x boundX body "    " optMode cudaOcc singleShot2D (bx, by_) outerNames outerEnv outerTy soaSwap true [] singleShot2D.isSome
          let wU := if (stageCode.splitOn "w->").length ≤ 1 && (outerDecls.splitOn "w->").length ≤ 1 then "    (void)w;\n" else ""
          s!"__global__{lb} void glean_k_{name}{suf}_{gidx}({args}) \{\n{shUnused}{wU}{outerDecls}{stageCode}}\n")
    let argNames :=
      let parts := args.splitOn ","
      ", ".intercalate (parts.filterMap fun part =>
        let toks := (part.replace "*" " ").splitOn " " |>.filter (!·.isEmpty)
        toks.getLast?)
    let launches := String.join (indexed.map fun (gidx, grp) =>
      match grp with
      | .smallCta n _ =>
          let bs : Nat := if n ≤ 32 then 32 else if n ≤ 64 then 64 else if n ≤ 128 then 128 else 256
          s!"    glean_k_{name}{suf}_{gidx}<<<1, {bs}, 0, glean_stream_>>>({argNames});\n"
      | .fused1D n sts =>
          let heavy := sts.any (stageHeavy p)
          let bs : Int := cuda1DBlockSize n heavy
          let g : Int := (n + bs - 1) / bs
          s!"    glean_k_{name}{suf}_{gidx}<<<{g}, {bs}, 0, glean_stream_>>>({argNames});\n"
      | .fused2D h w soaSwap _ =>
          let (bx, by_) := cuda2DBlockDim (.num h) (.num w) soaSwap
          let gx : Int := if soaSwap then (h + bx - 1) / bx else (w + bx - 1) / bx
          let gy : Int := if soaSwap then (w + by_ - 1) / by_ else (h + by_ - 1) / by_
          s!"    glean_k_{name}{suf}_{gidx}<<<dim3({gx}u, {gy}u), dim3({bx}u, {by_}u), 0, glean_stream_>>>({argNames});\n"
      | .single (.oneD bs x bound body) =>
          match optMode, bound with
          | true, .num n =>
              if 1 ≤ n && n ≤ 16776960 then
                match periodicSharedTile1D p bs x n body with
                | some (_, _, nThreads, _, _, _) =>
                    let g : Int := (nThreads + 127) / 128
                    s!"    glean_k_{name}{suf}_{gidx}<<<{g}, 128, 0, glean_stream_>>>({argNames});\n"
                | none =>
                    match detectWarpReduce1D p bs x n body with
                    | some winfo =>
                        let g : Int := (winfo.mRows + 3) / 4
                        s!"    glean_k_{name}{suf}_{gidx}<<<{g}, 128, 0, glean_stream_>>>({argNames});\n"
                    | none =>
                        let heavy := body.hasTrade || body.sharedWrites.eraseDups.length ≥ 8 || stHasHeavyIntrinsic body || stHasKoopmanLoop p body
                        let bs : Int := cuda1DBlockSize n heavy
                        let g : Int := (n + bs - 1) / bs
                        s!"    glean_k_{name}{suf}_{gidx}<<<{g}, {bs}, 0, glean_stream_>>>({argNames});\n"
              else
                let bC := bound.cWith p [] [] optMode [] false []
                s!"    \{\n        const int32_t n_ = (int32_t)({bC});\n        if (n_ > 0) \{ const int32_t g_ = (n_ + 255) / 256; glean_k_{name}{suf}_{gidx}<<<g_ < 65535 ? g_ : 65535, 256, 0, glean_stream_>>>({argNames}); }\n    }\n"
          | _, _ =>
              let bC := bound.cWith p [] [] optMode [] false []
              s!"    \{\n        const int32_t n_ = (int32_t)({bC});\n        if (n_ > 0) \{ const int32_t g_ = (n_ + 255) / 256; glean_k_{name}{suf}_{gidx}<<<g_ < 65535 ? g_ : 65535, 256, 0, glean_stream_>>>({argNames}); }\n    }\n"
      | .single (.twoD _ _ boundY _ boundX body) =>
          let soaSwap := stUses2DSoaReg p body
          let (bx, by_) := cuda2DBlockDim boundY boundX soaSwap
          match optMode, boundY, boundX with
          | true, .num h, .num w =>
              let limOk := if soaSwap then (1 ≤ h && h ≤ 65535 * bx && 1 ≤ w && w ≤ 65535 * by_)
                           else (1 ≤ h && h ≤ 65535 * by_ && 1 ≤ w && w ≤ 65535 * bx)
              if limOk then
                let gx : Int := if soaSwap then (h + bx - 1) / bx else (w + bx - 1) / bx
                let gy : Int := if soaSwap then (w + by_ - 1) / by_ else (h + by_ - 1) / by_
                s!"    glean_k_{name}{suf}_{gidx}<<<dim3({gx}u, {gy}u), dim3({bx}u, {by_}u), 0, glean_stream_>>>({argNames});\n"
              else
                let bYC := boundY.cWith p [] [] optMode [] false []
                let bXC := boundX.cWith p [] [] optMode [] false []
                if soaSwap then
                  s!"    \{\n        const int32_t ny_ = (int32_t)({bYC}), nx_ = (int32_t)({bXC});\n        if (ny_ > 0 && nx_ > 0) \{ const unsigned gx_ = (unsigned)((ny_ + {bx - 1}) / {bx}), gy_ = (unsigned)((nx_ + {by_ - 1}) / {by_}); glean_k_{name}{suf}_{gidx}<<<dim3(gx_ < 65535u ? gx_ : 65535u, gy_ < 65535u ? gy_ : 65535u), dim3({bx}u, {by_}u), 0, glean_stream_>>>({argNames}); }\n    }\n"
                else
                  s!"    \{\n        const int32_t ny_ = (int32_t)({bYC}), nx_ = (int32_t)({bXC});\n        if (ny_ > 0 && nx_ > 0) \{ const unsigned gx_ = (unsigned)((nx_ + {bx - 1}) / {bx}), gy_ = (unsigned)((ny_ + {by_ - 1}) / {by_}); glean_k_{name}{suf}_{gidx}<<<dim3(gx_ < 65535u ? gx_ : 65535u, gy_ < 65535u ? gy_ : 65535u), dim3({bx}u, {by_}u), 0, glean_stream_>>>({argNames}); }\n    }\n"
          | _, _, _ =>
              let bYC := boundY.cWith p [] [] optMode [] false []
              let bXC := boundX.cWith p [] [] optMode [] false []
              if soaSwap then
                s!"    \{\n        const int32_t ny_ = (int32_t)({bYC}), nx_ = (int32_t)({bXC});\n        if (ny_ > 0 && nx_ > 0) \{ const unsigned gx_ = (unsigned)((ny_ + {bx - 1}) / {bx}), gy_ = (unsigned)((nx_ + {by_ - 1}) / {by_}); glean_k_{name}{suf}_{gidx}<<<dim3(gx_ < 65535u ? gx_ : 65535u, gy_ < 65535u ? gy_ : 65535u), dim3({bx}u, {by_}u), 0, glean_stream_>>>({argNames}); }\n    }\n"
              else
                s!"    \{\n        const int32_t ny_ = (int32_t)({bYC}), nx_ = (int32_t)({bXC});\n        if (ny_ > 0 && nx_ > 0) \{ const unsigned gx_ = (unsigned)((nx_ + {bx - 1}) / {bx}), gy_ = (unsigned)((ny_ + {by_ - 1}) / {by_}); glean_k_{name}{suf}_{gidx}<<<dim3(gx_ < 65535u ? gx_ : 65535u, gy_ < 65535u ? gy_ : 65535u), dim3({bx}u, {by_}u), 0, glean_stream_>>>({argNames}); }\n    }\n")
    let graphRunner : String :=
      let parts := (args.splitOn ",").filter fun s => !(s.toList.all fun c => c == ' ' || c == '\t' || c == '\n' || c == '\r')
      let parsed := parts.filterMap fun part =>
        let toks := (part.replace "*" " ").splitOn " " |>.filter (!·.isEmpty)
        toks.getLast?.map fun nm => (part, nm, part.contains '*')
      match parsed with
      | (_, wNm, true) :: rest =>
          let (shExpr, scalars) :=
            match rest with
            | (p1, shNm, true) :: tail =>
                if (p1.splitOn "_shared").length > 1 then (shNm, tail) else ("NULL", rest)
            | _ => ("NULL", rest)
          if scalars.length ≤ 8 && scalars.all (fun (_, _, isPtr) => !isPtr) then
            let idxScalars := (List.range scalars.length).zip scalars
            let cmpScalars := String.join (idxScalars.map fun (j, (_, snm, _)) =>
              s!" && (gh->args[{j}] == (int64_t)({snm}))")
            let setScalars := String.join (idxScalars.map fun (j, (_, snm, _)) =>
              s!"        gh->args[{j}] = (int64_t)({snm});\n")
            s!"static inline GLEAN_UNUSED cudaError_t {name}{suf}_cuda_graph_run(glean_cuda_graph_t *gh, cudaStream_t glean_stream_, {args}) \{\n" ++
            s!"    if (!gh) return cudaErrorInvalidValue;\n" ++
            s!"    static const char glean_g_tag_ = 0;\n" ++
            s!"    const void * const fn_ = (const void *)&glean_g_tag_;\n" ++
            s!"    const int match_ = gh->ready && (gh->fn == fn_) && (gh->w == (void *){wNm}) && (gh->sh == (const void *){shExpr}){cmpScalars};\n" ++
            s!"    if (!match_) \{\n" ++
            s!"        glean_cuda_graph_destroy(gh);\n" ++
            s!"        cudaError_t err_ = cudaStreamBeginCapture(glean_stream_, cudaStreamCaptureModeThreadLocal);\n" ++
            s!"        if (err_ != cudaSuccess) return err_;\n" ++
            s!"        {name}{suf}_cuda_stream({argNames}, glean_stream_);\n" ++
            s!"        err_ = cudaStreamEndCapture(glean_stream_, &gh->graph);\n" ++
            s!"        if (err_ != cudaSuccess) return err_;\n" ++
            s!"        err_ = cudaGraphInstantiate(&gh->exec, gh->graph, NULL, NULL, 0);\n" ++
            s!"        if (err_ != cudaSuccess) \{ (void)cudaGraphDestroy(gh->graph); return err_; }\n" ++
            s!"        gh->fn = fn_;\n" ++
            s!"        gh->w = (void *){wNm};\n" ++
            s!"        gh->sh = (const void *){shExpr};\n" ++
            s!"{setScalars}        gh->ready = 1;\n" ++
            s!"    }\n" ++
            s!"    return cudaGraphLaunch(gh->exec, glean_stream_);\n" ++
            s!"}\n"
          else ""
      | _ => ""
    some s!"#ifdef __CUDACC__\n{kernels}static inline GLEAN_UNUSED void {name}{suf}_cuda_stream({args}, cudaStream_t glean_stream_) \{\n{launches}}\nstatic inline GLEAN_UNUSED void {name}{suf}_cuda({args}) \{\n    {name}{suf}_cuda_stream({argNames}, (cudaStream_t)0);\n}\n{graphRunner}#endif\n"

/-- emit O(1) auto-rotor jump functions for pure additive rotor laws (`St.isRotorStep`). -/
def St.rotorJumpC (p : Place) (stepsVar : String) (optMode : Bool := false)
    (env : AbsEnv := []) (tyEnv : List (String × Nat) := []) : St → Option String
  | .skip => some ""
  | .act o a i e =>
      match o with
      | .add | .sub =>
          let r := p.decl.reg a
          let at_ := placeAt p [] [] optMode a i env tyEnv
          let eS := e.cWith p [] [] optMode env false [] tyEnv
          let u := if r.type == "int64_t" || r.type == "uint64_t" then "uint64_t" else "uint32_t"
          let opS := if o == .add then "+" else "-"
          if whole r then some s!"        {at_} = ({r.type})(({u}){at_} {opS} ({u})({eS}) * ({u}){stepsVar});\n"
          else none
      | _ => none
  | .each _ x bound body =>
      let cx := cname x
      let envLoop := (x, AbsVal.loopIdx (absValEx p.decl env bound)) :: env
      let tyLoop := (x, 0) :: tyEnv
      match body.rotorJumpC p stepsVar optMode envLoop tyLoop with
      | some inner =>
          let bC := bound.cWith p [] [] optMode env false [] tyEnv
          some s!"    \{\n        const int32_t end0 = (int32_t)({bC});\n        for (int32_t {cx} = 0; {cx} < end0; {cx}++) \{\n{inner}        }\n    }\n"
      | none => none
  | .seq s t =>
      match s.rotorJumpC p stepsVar optMode env tyEnv, t.rotorJumpC p stepsVar optMode env tyEnv with
      | some a, some b => some (a ++ b)
      | _, _ => none
  | _ => none

private def emitAff2PowCalcC (d u lit : String) (aff : Aff2) (ringM : Int) (stepsVar : String) : String :=
  let a0 := aff.mod ringM
  let hasOff := aff.da != 0 || aff.db != 0
  let suf := if u == "uint64_t" then "u64" else "u32"
  let md0 := if hasOff then s!"{lit}({a0.da})" else "0u"
  let md1 := if hasOff then s!"{lit}({a0.db})" else "0u"
  let offBind := if hasOff then s!"{d}const {u} rd0 = _kp_.rd0, rd1 = _kp_.rd1;\n" else ""
  s!"{d}const glean_sl2_mat_{suf} _kp_ = glean_sl2_pow_{suf}({lit}({a0.m.a}), {lit}({a0.m.b}), {lit}({a0.m.c}), {lit}({a0.m.d}), {md0}, {md1}, (int64_t)({stepsVar}));\n" ++
  s!"{d}const {u} r00 = _kp_.r00, r01 = _kp_.r01, r10 = _kp_.r10, r11 = _kp_.r11;\n" ++
  offBind

/-- emit O(log T + N) hoisted `SL(2, Z)` / `ASL(2)` / paired `SL(2)×SL(2)` / coupled `4×4` jump body
    (backed by `sl2_powMod_eq`, `sl2_pair_powMod_eq`, `aff2_powMod_eq`, `mat4_powMod_eq`). -/
def St.sl2JumpC (p : Place) (stepsVar : String) (optMode : Bool := false) (s : St) : Option String :=
  let stepsEx : Ex := .var stepsVar
  match s.flat with
  | [.each _ x bound body] =>
      let envLoop : AbsEnv := [(x, AbsVal.loopIdx (absValEx p.decl [] bound))]
      let tyLoop : List (String × Nat) := [(x, 0)]
      match body.sl2BlockStep p.decl with
      | some (.single a i b j aff) =>
          let ra := p.decl.reg a
          let u := if ra.type == "int64_t" || ra.type == "uint64_t" then "uint64_t" else "uint32_t"
          let lit := if u == "uint64_t" then "UINT64_C" else "UINT32_C"
          let cx := cname x
          let aAt := placeAt p [] [] optMode a i envLoop tyLoop
          let bAt := placeAt p [] [] optMode b j envLoop tyLoop
          let bC := bound.cWith p [] [] optMode [] false []
          let hasOff := aff.da != 0 || aff.db != 0
          let add0 := if hasOff then " + rd0" else ""
          let add1 := if hasOff then " + rd1" else ""
          some (
            emitAff2PowCalcC "    " u lit aff ra.ring.m stepsVar ++
            s!"    const int32_t end0 = (int32_t)({bC});\n" ++
            s!"    #ifdef _OPENMP\n    #ifndef __CUDA_ARCH__\n    #pragma omp simd\n    #endif\n    #endif\n" ++
            s!"    for (int32_t {cx} = 0; {cx} < end0; {cx}++) \{\n" ++
            s!"        const {u} va_ = ({u}){aAt}, vb_ = ({u}){bAt};\n" ++
            s!"        {aAt} = ({ra.type})(r00 * va_ + r01 * vb_{add0});\n" ++
            s!"        {bAt} = ({ra.type})(r10 * va_ + r11 * vb_{add1});\n" ++
            s!"    }\n")
      | some (.pair a1 i1 b1 j1 aff1 a2 i2 b2 j2 aff2) =>
          let r1 := p.decl.reg a1; let r2 := p.decl.reg a2
          let u1 := if r1.type == "int64_t" || r1.type == "uint64_t" then "uint64_t" else "uint32_t"
          let u2 := if r2.type == "int64_t" || r2.type == "uint64_t" then "uint64_t" else "uint32_t"
          let lit1 := if u1 == "uint64_t" then "UINT64_C" else "UINT32_C"
          let lit2 := if u2 == "uint64_t" then "UINT64_C" else "UINT32_C"
          let cx := cname x
          let a1At := placeAt p [] [] optMode a1 i1 envLoop tyLoop; let b1At := placeAt p [] [] optMode b1 j1 envLoop tyLoop
          let a2At := placeAt p [] [] optMode a2 i2 envLoop tyLoop; let b2At := placeAt p [] [] optMode b2 j2 envLoop tyLoop
          let bC := bound.cWith p [] [] optMode [] false []
          let add10 := if aff1.da != 0 || aff1.db != 0 then " + rd0" else ""
          let add11 := if aff1.da != 0 || aff1.db != 0 then " + rd1" else ""
          let add20 := if aff2.da != 0 || aff2.db != 0 then " + rd0" else ""
          let add21 := if aff2.da != 0 || aff2.db != 0 then " + rd1" else ""
          some (
            s!"    \{\n" ++
            emitAff2PowCalcC "        " u1 lit1 aff1 r1.ring.m stepsVar ++
            s!"        const int32_t end0 = (int32_t)({bC});\n" ++
            s!"        #ifdef _OPENMP\n        #ifndef __CUDA_ARCH__\n        #pragma omp simd\n        #endif\n        #endif\n" ++
            s!"        for (int32_t {cx} = 0; {cx} < end0; {cx}++) \{\n" ++
            s!"            const {u1} va_ = ({u1}){a1At}, vb_ = ({u1}){b1At};\n" ++
            s!"            {a1At} = ({r1.type})(r00 * va_ + r01 * vb_{add10});\n" ++
            s!"            {b1At} = ({r1.type})(r10 * va_ + r11 * vb_{add11});\n" ++
            s!"        }\n" ++
            s!"    }\n" ++
            s!"    \{\n" ++
            emitAff2PowCalcC "        " u2 lit2 aff2 r2.ring.m stepsVar ++
            s!"        const int32_t end0 = (int32_t)({bC});\n" ++
            s!"        #ifdef _OPENMP\n        #ifndef __CUDA_ARCH__\n        #pragma omp simd\n        #endif\n        #endif\n" ++
            s!"        for (int32_t {cx} = 0; {cx} < end0; {cx}++) \{\n" ++
            s!"            const {u2} va_ = ({u2}){a2At}, vb_ = ({u2}){b2At};\n" ++
            s!"            {a2At} = ({r2.type})(r00 * va_ + r01 * vb_{add20});\n" ++
            s!"            {b2At} = ({r2.type})(r10 * va_ + r11 * vb_{add21});\n" ++
            s!"        }\n" ++
            s!"    }\n")
      | some (.coupled s0 s1 s2 s3 aff) =>
          let r0 := p.decl.reg s0.1
          let u := if r0.type == "int64_t" || r0.type == "uint64_t" then "uint64_t" else "uint32_t"
          let lit := if u == "uint64_t" then "UINT64_C" else "UINT32_C"
          let cx := cname x
          let p0 := placeAt p [] [] optMode s0.1 s0.2 envLoop tyLoop
          let p1 := placeAt p [] [] optMode s1.1 s1.2 envLoop tyLoop
          let p2 := placeAt p [] [] optMode s2.1 s2.2 envLoop tyLoop
          let p3 := placeAt p [] [] optMode s3.1 s3.2 envLoop tyLoop
          let bC := bound.cWith p [] [] optMode [] false []
          let hasOff := aff.d0 != 0 || aff.d1 != 0 || aff.d2 != 0 || aff.d3 != 0
          let addRd (r : Nat) := if hasOff then s!" + rd_[{r}]" else ""
          some (
            emitAff4PowCalcC "    " u lit aff r0.ring.m stepsVar ++
            s!"    const int32_t end0 = (int32_t)({bC});\n" ++
            s!"    #ifdef _OPENMP\n    #ifndef __CUDA_ARCH__\n    #pragma omp simd\n    #endif\n    #endif\n" ++
            s!"    for (int32_t {cx} = 0; {cx} < end0; {cx}++) \{\n" ++
            s!"        const {u} v0_ = ({u}){p0}, v1_ = ({u}){p1}, v2_ = ({u}){p2}, v3_ = ({u}){p3};\n" ++
            s!"        {p0} = ({r0.type})(rm_[0]*v0_ + rm_[1]*v1_ + rm_[2]*v2_ + rm_[3]*v3_{addRd 0});\n" ++
            s!"        {p1} = ({r0.type})(rm_[4]*v0_ + rm_[5]*v1_ + rm_[6]*v2_ + rm_[7]*v3_{addRd 1});\n" ++
            s!"        {p2} = ({r0.type})(rm_[8]*v0_ + rm_[9]*v1_ + rm_[10]*v2_ + rm_[11]*v3_{addRd 2});\n" ++
            s!"        {p3} = ({r0.type})(rm_[12]*v0_ + rm_[13]*v1_ + rm_[14]*v2_ + rm_[15]*v3_{addRd 3});\n" ++
            s!"    }\n")
      | none =>
          (dynSl2StepInfo p body).bind fun info =>
            let coeffInv := info.ops.all fun op => !op.alpha.names.contains x && !op.gamma.names.contains x
            if !coeffInv || !stIndepAll p.decl x bound body then none
            else
              let r0 := p.decl.reg info.reg0; let r1 := p.decl.reg info.reg1
              let u := if info.is64 then "uint64_t" else "uint32_t"
              let suf := if info.is64 then "u64" else "u32"
              let cx := cname x
              let aAt := placeAt p [] [] optMode info.reg0 info.idx0 envLoop tyLoop
              let bAt := placeAt p [] [] optMode info.reg1 info.idx1 envLoop tyLoop
              let bC := bound.cWith p [] [] optMode [] false []
              some (
                s!"    if ((int64_t)({stepsVar}) > 0) \{\n" ++
                emitDynSl2MatBuildC p [] "        " [] [] [] [] {} info ++
                s!"        const glean_sl2_mat_{suf} _kp_ = glean_sl2_pow_{suf}(_km00, _km01, _km10, _km11, _kmd0, _kmd1, (int64_t)({stepsVar}));\n" ++
                s!"        const int32_t end0 = (int32_t)({bC});\n" ++
                s!"        #ifdef _OPENMP\n        #ifndef __CUDA_ARCH__\n        #pragma omp simd\n        #endif\n        #endif\n" ++
                s!"        for (int32_t {cx} = 0; {cx} < end0; {cx}++) \{\n" ++
                s!"            const {u} va_ = ({u}){aAt}, vb_ = ({u}){bAt};\n" ++
                s!"            {aAt} = ({r0.type})(_kp_.r00 * va_ + _kp_.r01 * vb_ + _kp_.rd0);\n" ++
                s!"            {bAt} = ({r1.type})(_kp_.r10 * va_ + _kp_.r11 * vb_ + _kp_.rd1);\n" ++
                s!"        }\n" ++
                s!"    }\n")
  | _ =>
      match s.sl2BlockStep p.decl with
      | some blk => some (emitSl2BlockLoopC p [(stepsVar, stepsVar)] "    " [] [] [] blk stepsEx)
      | none =>
          (dynSl2StepInfo p s).map fun info =>
            emitDynSl2LoopC p [(stepsVar, stepsVar)] "    " [] [] [] [] {} info stepsVar

private def argParamNames (args : String) : List String :=
  (args.splitOn ",").filterMap fun part =>
    let toks := (part.replace "*" " ").splitOn " " |>.filter (!·.isEmpty)
    match toks.getLast? with
    | some t => if t == "void" then none else some t
    | none => none

private def voidUnusedParams (args body : String) (shUnused : String) : String :=
  if body.toList.all (fun c => c == ' ' || c == '\n' || c == '\t' || c == '\r') then
    String.join ((argParamNames args).map fun nm => s!"    (void){nm};\n")
  else
    let wUnused :=
      if (argParamNames args).contains "w" &&
         (body.splitOn "w->").length ≤ 1 &&
         (body.splitOn "(w").length ≤ 1 &&
         (body.splitOn ", w").length ≤ 1
      then "    (void)w;\n" else ""
    shUnused ++ wUnused

/-- whether a law's top-level step is a proved involution (`s.back == s` identically on every world),
    extending GW-2's `St.isInvolution` through cross-iteration independent `each` loops (`indep` / `indepHarvest`),
    enabling 1-line `_back` & `_back_cuda*` aliasing for ~40–50% smaller PTX / 0-import WASM binaries. -/
private def stIsLawInvolution (D : Decl) : St → Bool
  | .each _ x n body => stIndepAll D x n body && stIsLawInvolution D body
  | .let _ _ body | .when _ body | .lend _ _ body => stIsLawInvolution D body
  | s => s.isInvolution D

/-- a step, out and back (plus optional portable CUDA & auto-rotor / O(log T) SL(2,Z) jump helpers) -/
def St.print (s : St) (p : Place) (name args : String) (emitCuda : Bool := false) (optMode : Bool := false) (cudaOcc : Bool := false) : String :=
  let s' := if optMode then s.optimizeWith p.decl cudaOcc else s
  let needGcc12Safe := s'.hasEach && (!s'.borrowedNames.isEmpty || p.regs.any (fun (r, _) => r.index.length ≥ 2))
  let qual :=
    if emitCuda then "static inline GLEAN_UNUSED GLEAN_HD void"
    else if needGcc12Safe then "static GLEAN_UNUSED GLEAN_GCC12_SAFE void"
    else "static GLEAN_UNUSED void"
  let shUnused := if !p.shared.isEmpty && ((args.splitOn "*sh").length > 1 || (args.splitOn " sh").length > 1) then "    (void)sh;\n" else ""
  let isInv := optMode && !p.nested && stIsLawInvolution p.decl s'
  let argNames :=
    let parts := args.splitOn ","
    ", ".intercalate (parts.filterMap fun part =>
      let toks := (part.replace "*" " ").splitOn " " |>.filter (!·.isEmpty)
      toks.getLast?)
  let fwdBody := s'.c p [] "    " 0 [] optMode [] cudaOcc []
  let fwdVoid := voidUnusedParams args fwdBody shUnused
  let base :=
    if isInv then
      s!"{qual} {name}({args}) \{\n{fwdVoid}{fwdBody}}\n{qual} {name}_back({args}) \{ {name}({argNames}); }\n"
    else
      let bwdBody := s'.back.c p [] "    " 0 [] optMode [] cudaOcc []
      let bwdVoid := voidUnusedParams args bwdBody shUnused
      s!"{qual} {name}({args}) \{\n{fwdVoid}{fwdBody}}\n{qual} {name}_back({args}) \{\n{bwdVoid}{bwdBody}}\n"
  let cuda := if !emitCuda then "" else
    match s'.cudaKernels p name args false optMode cudaOcc with
    | some fwdCuda =>
        if isInv then
          let hasGraph := (fwdCuda.splitOn s!"{name}_cuda_graph_run").length > 1
          let graphAlias :=
            if hasGraph then
              s!"static inline GLEAN_UNUSED cudaError_t {name}_back_cuda_graph_run(glean_cuda_graph_t *gh, cudaStream_t glean_stream_, {args}) \{ return {name}_cuda_graph_run(gh, glean_stream_, {argNames}); }\n"
            else ""
          fwdCuda ++ s!"#ifdef __CUDACC__\nstatic inline GLEAN_UNUSED void {name}_back_cuda_stream({args}, cudaStream_t glean_stream_) \{ {name}_cuda_stream({argNames}, glean_stream_); }\nstatic inline GLEAN_UNUSED void {name}_back_cuda({args}) \{ {name}_cuda({argNames}); }\n{graphAlias}#endif\n"
        else
          fwdCuda ++ (s'.back.cudaKernels p name args true optMode cudaOcc).getD ""
    | none =>
        (s'.back.cudaKernels p name args true optMode cudaOcc).getD ""
  let rotor :=
    if !p.nested && s'.isRotorStep p.decl then
      match s'.rotorJumpC p "glean_steps_" optMode, s'.back.rotorJumpC p "glean_steps_" optMode with
      | some fwd, some bwd =>
          if fwd == "" then "" else
            let fv := voidUnusedParams args fwd shUnused
            let bv := voidUnusedParams args bwd shUnused
            s!"static inline GLEAN_UNUSED void {name}_jump({args}, int64_t glean_steps_) \{\n{fv}{fwd}}\nstatic inline GLEAN_UNUSED void {name}_jump_back({args}, int64_t glean_steps_) \{\n{bv}{bwd}}\n"
      | _, _ => ""
    else if !p.nested then
      match s'.sl2JumpC p "glean_steps_" optMode, s'.back.sl2JumpC p "glean_steps_" optMode with
      | some fwd, some bwd =>
          let fv := voidUnusedParams args fwd shUnused
          let bv := voidUnusedParams args bwd shUnused
          s!"static inline GLEAN_UNUSED void {name}_jump({args}, int64_t glean_steps_) \{\n{fv}{fwd}}\nstatic inline GLEAN_UNUSED void {name}_jump_back({args}, int64_t glean_steps_) \{\n{bv}{bwd}}\n"
      | _, _ => ""
    else ""
  base ++ cuda ++ rotor

def Fn.c (p : Place) (f : Fn) (optMode : Bool := false) (cudaOcc : Bool := false) : String :=
  let body := if optMode then f.body.opt else f.body
  let sig := s!"static inline GLEAN_UNUSED GLEAN_HD int64_t {f.name}({if f.args.isEmpty then "void" else ", ".intercalate (f.args.map fun a => s!"int64_t {cname a}")})"
  let defLine :=
    if !optMode then
      s!"{sig} \{ return {bare (body.cWith p [] [] false [] false [])}; }\n"
    else
      let (binds, finalEx) := cseHoist body f.args (if cudaOcc then 4 else 12)
      if binds.isEmpty then
        s!"{sig} \{ return {bare (finalEx.cWith p [] [] true [] false [])}; }\n"
      else
        let (lets, env', ty') := cseEmitBinds p [] [] [] binds [finalEx] "" " " [] []
        s!"{sig} \{ {lets}return {bare (finalEx.cWith p [] [] true env' false [] ty')}; }\n"
  s!"#ifndef GLEAN_FN_{f.name}\n#define GLEAN_FN_{f.name}\n{defLine}#endif\n"

/-- deduplicate a world's `fns` by name (keeping the latest definition if overridden) while skipping `skipFns`. -/
private def dedupFns (skipFns : List String) (fns : List Fn) : List Fn :=
  let rec go : List Fn → List String → List Fn
    | [], _ => []
    | f :: rest, seen =>
        if seen.contains f.name then go rest seen
        else f :: go rest (f.name :: seen)
  (go fns.reverse skipFns).reverse

/-- the bytes of a world, as c counts them -/
def Place.bytes (p : Place) : String := " + ".intercalate ((p.regs.filter (·.2 ≠ [])).map fun (r, n) => " * ".intercalate (s!"sizeof({r.type})" :: n.map (s!"({·})")))
/-- the memory of a world that glean lays out itself: every byte of it belongs to a register -/
def Place.print (p : Place) (optMode : Bool := false) (emitCuda : Bool := false) (cudaOcc : Bool := false) (skipFns : List String := []) : String :=
  let own := p.regs.filter (·.2 ≠ [])
  let shOwn := p.shared.filter (·.2 ≠ [])
  let layoutDims (n : List String) : List String := if p.soa && n.length == 2 then n.reverse else n
  let shVecHelpers :=
    if !(optMode || emitCuda) then ""
    else String.join ((alignedSharedU32 p).map fun (r, _, _) =>
      s!"#ifndef GLEAN_SH_LOAD4_{p.name}_{r.name}\n#define GLEAN_SH_LOAD4_{p.name}_{r.name}\nstatic inline GLEAN_UNUSED GLEAN_HD glean_u32x4 glean_sh_load4_{p.name}_{r.name}(const {p.name}_shared *GLEAN_RESTRICT sh, int32_t q) \{ return glean_ldg128_u32x4((const uint32_t *)&sh->{r.name}[(size_t)q * 4u]); }\n#endif\n")
  let shDecl := if shOwn.isEmpty then "" else
    s!"typedef struct {p.name}_shared \{\n" ++ String.join (shOwn.map fun (r, n) => s!"    {r.type} {r.name}{String.join ((layoutDims n).map fun k => s!"[{k}]")};\n") ++ s!"} {p.name}_shared;\nGLEAN_STATIC_ASSERT(sizeof({p.name}_shared) == {" + ".intercalate (shOwn.map fun (r, n) => " * ".intercalate (s!"sizeof({r.type})" :: n.map (s!"({·})")))}, \"every byte is a shared register's\");\n{shVecHelpers}"
  let ownDecl := if own.isEmpty then "" else
    s!"typedef struct {p.name} \{\n" ++ String.join (own.map fun (r, n) => s!"    {r.type} {r.name}{String.join ((layoutDims n).map fun k => s!"[{k}]")};\n") ++ s!"} {p.name};\nGLEAN_STATIC_ASSERT(sizeof({p.name}) == {" + ".intercalate (own.map fun (r, n) => " * ".intercalate (s!"sizeof({r.type})" :: n.map (s!"({·})")))}, \"every byte is a register's\");\n"
  let emitFns := dedupFns skipFns p.fns
  String.join (emitFns.map (Fn.c p · optMode cudaOcc)) ++ shDecl ++ ownDecl

def headBase : String := "#ifndef GLEAN_SAID_BASE
#define GLEAN_SAID_BASE
#ifndef GLEAN_SAID
#define GLEAN_SAID
#endif
#include <stddef.h>
#include <stdint.h>
#if defined(_MSC_VER) && !defined(__clang__)
#define GLEAN_UNUSED
#else
#define GLEAN_UNUSED __attribute__((unused))
#endif
#if defined(__GNUC__) || defined(__clang__) || defined(__CUDACC__)
#define GLEAN_RESTRICT __restrict__
#elif defined(_MSC_VER)
#define GLEAN_RESTRICT __restrict
#else
#define GLEAN_RESTRICT
#endif
#if defined(__GNUC__) && !defined(__clang__) && !defined(__CUDACC__) && (__GNUC__ == 12)
#define GLEAN_GCC12_SAFE __attribute__((noipa))
#else
#define GLEAN_GCC12_SAFE
#endif
#ifdef __CUDACC__
#define GLEAN_HD __host__ __device__
#define GLEAN_CUDA_BOUNDS(BS, MB) __launch_bounds__((BS), (MB))
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 350)
static GLEAN_UNUSED __device__ __forceinline__ int8_t   glean_ldg_ptr(const int8_t   *p) { return __ldg((const signed char *)p); }
static GLEAN_UNUSED __device__ __forceinline__ uint8_t  glean_ldg_ptr(const uint8_t  *p) { return __ldg((const unsigned char *)p); }
static GLEAN_UNUSED __device__ __forceinline__ int16_t  glean_ldg_ptr(const int16_t  *p) { return __ldg((const short *)p); }
static GLEAN_UNUSED __device__ __forceinline__ uint16_t glean_ldg_ptr(const uint16_t *p) { return __ldg((const unsigned short *)p); }
static GLEAN_UNUSED __device__ __forceinline__ int32_t  glean_ldg_ptr(const int32_t  *p) { return __ldg((const int *)p); }
static GLEAN_UNUSED __device__ __forceinline__ uint32_t glean_ldg_ptr(const uint32_t *p) { return __ldg((const unsigned int *)p); }
static GLEAN_UNUSED __device__ __forceinline__ int64_t  glean_ldg_ptr(const int64_t  *p) { return (int64_t)__ldg((const long long *)p); }
static GLEAN_UNUSED __device__ __forceinline__ uint64_t glean_ldg_ptr(const uint64_t *p) { return (uint64_t)__ldg((const unsigned long long *)p); }
#define GLEAN_LDG(x) glean_ldg_ptr(&(x))
#else
#define GLEAN_LDG(x) (x)
#endif
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 800)
#define GLEAN_CUDA_LAUNCH_BOUNDS __launch_bounds__(256, 6)
#define GLEAN_CUDA_LAUNCH_BOUNDS_128 __launch_bounds__(128, 12)
#else
#define GLEAN_CUDA_LAUNCH_BOUNDS __launch_bounds__(256, 4)
#define GLEAN_CUDA_LAUNCH_BOUNDS_128 __launch_bounds__(128, 8)
#endif
#define GLEAN_STAGE_BARRIER() __syncthreads()
#else
#define GLEAN_HD
#define GLEAN_LDG(x) (x)
#define GLEAN_CUDA_BOUNDS(BS, MB)
#define GLEAN_CUDA_LAUNCH_BOUNDS
#define GLEAN_CUDA_LAUNCH_BOUNDS_128
#define GLEAN_STAGE_BARRIER() ((void)0)
#endif
#ifdef __cplusplus
#define GLEAN_STATIC_ASSERT(cond, msg) static_assert((cond), msg)
#else
#define GLEAN_STATIC_ASSERT(cond, msg) _Static_assert((cond), msg)
#endif
#if defined(__CUDA_ARCH__)
#define GLEAN_CLZ32(x) __clz((int)(x))
#define GLEAN_CLZ64(x) __clzll((long long)(x))
#define GLEAN_CTZ32(x) __clz((int)__brev((unsigned int)(x)))
#define GLEAN_CTZ64(x) __clzll((long long)__brevll((unsigned long long)(x)))
#define GLEAN_POPC32(x) __popc((unsigned int)(x))
#define GLEAN_POPC64(x) __popcll((unsigned long long)(x))
#elif defined(_MSC_VER) && !defined(__clang__)
static inline int glean_swar_popc32_(uint32_t x) {
    x -= (x >> 1) & 0x55555555u;
    x = (x & 0x33333333u) + ((x >> 2) & 0x33333333u);
    return (int)((((x + (x >> 4)) & 0x0F0F0F0Fu) * 0x01010101u) >> 24);
}
static inline int glean_swar_popc64_(uint64_t x) {
    x -= (x >> 1) & UINT64_C(0x5555555555555555);
    x = (x & UINT64_C(0x3333333333333333)) + ((x >> 2) & UINT64_C(0x3333333333333333));
    return (int)((((x + (x >> 4)) & UINT64_C(0x0F0F0F0F0F0F0F0F)) * UINT64_C(0x0101010101010101)) >> 56);
}
static inline int glean_swar_clz32_(uint32_t x) {
    x |= x >> 1; x |= x >> 2; x |= x >> 4; x |= x >> 8; x |= x >> 16;
    return 32 - glean_swar_popc32_(x);
}
static inline int glean_swar_clz64_(uint64_t x) {
    x |= x >> 1; x |= x >> 2; x |= x >> 4; x |= x >> 8; x |= x >> 16; x |= x >> 32;
    return 64 - glean_swar_popc64_(x);
}
static inline int glean_swar_ctz32_(uint32_t x) {
    const uint32_t nz = (x | (0u - x)) >> 31;
    const uint32_t m = 0u - nz;
    const uint32_t c = (uint32_t)glean_swar_popc32_(((x | (1u ^ nz)) & (0u - (x | (1u ^ nz)))) - 1u);
    return (int)((32u & ~m) | (c & m));
}
static inline int glean_swar_ctz64_(uint64_t x) {
    const uint64_t nz = (x | (UINT64_C(0) - x)) >> 63;
    const uint64_t m = UINT64_C(0) - nz;
    const uint64_t xv = x | (UINT64_C(1) ^ nz);
    const uint64_t c = (uint64_t)glean_swar_popc64_((xv & (UINT64_C(0) - xv)) - UINT64_C(1));
    return (int)((UINT64_C(64) & ~m) | (c & m));
}
#define GLEAN_CLZ32(x) glean_swar_clz32_((uint32_t)(x))
#define GLEAN_CLZ64(x) glean_swar_clz64_((uint64_t)(x))
#define GLEAN_CTZ32(x) glean_swar_ctz32_((uint32_t)(x))
#define GLEAN_CTZ64(x) glean_swar_ctz64_((uint64_t)(x))
#define GLEAN_POPC32(x) glean_swar_popc32_((uint32_t)(x))
#define GLEAN_POPC64(x) glean_swar_popc64_((uint64_t)(x))
#else
#define GLEAN_CLZ32(x) __builtin_clz((unsigned int)(x))
#define GLEAN_CLZ64(x) __builtin_clzll((unsigned long long)(x))
#define GLEAN_CTZ32(x) __builtin_ctz((unsigned int)(x))
#define GLEAN_CTZ64(x) __builtin_ctzll((unsigned long long)(x))
#define GLEAN_POPC32(x) __builtin_popcount((unsigned int)(x))
#define GLEAN_POPC64(x) __builtin_popcountll((unsigned long long)(x))
#endif
static inline GLEAN_UNUSED GLEAN_HD int32_t glean_shl_i32_wrap(uint32_t a, uint32_t s) {
    uint32_t u = a << (s & 31u);
#if defined(__CUDA_ARCH__)
    asm(\"\" : \"+r\"(u));
#endif
    return (int32_t)u;
}
/* with GLEAN_TRUE every number the theorem asks for is looked at, and at the end it says how many were not so */
#ifdef GLEAN_TRUE
#include <stdio.h>
#include <string.h>
#ifdef __CUDACC__
static unsigned long long glean_asked, glean_wrong;
__device__ static unsigned long long glean_asked_d_, glean_wrong_d_;
#ifdef __CUDA_ARCH__
#define glean_true(c) ((void)(atomicAdd(&glean_asked_d_, 1ULL), atomicAdd(&glean_wrong_d_, (unsigned long long)(!(c)))))
#else
#define glean_true(c) ((void)(glean_asked++, glean_wrong += !(c)))
#endif
#else
static int64_t glean_asked, glean_wrong;
#define glean_true(c) ((void)(glean_asked++, glean_wrong += !(c)))
#endif
#if defined(_MSC_VER) && !defined(__clang__)
static void glean_says(void) { fprintf(stderr, \"%lld numbers were asked for and %lld of them were wrong\\n\", (long long)glean_asked, (long long)glean_wrong); }
#pragma section(\".CRT$XPU\", read)
__declspec(allocate(\".CRT$XPU\")) static void (*const glean_says_reg_)(void) = glean_says;
#elif defined(__CUDACC__)
static __attribute__((destructor)) void glean_says(void) {
    unsigned long long da = 0ULL, dw = 0ULL;
    if (cudaMemcpyFromSymbol(&da, glean_asked_d_, sizeof da) != cudaSuccess) { da = 0ULL; (void)cudaGetLastError(); }
    if (cudaMemcpyFromSymbol(&dw, glean_wrong_d_, sizeof dw) != cudaSuccess) { dw = 0ULL; (void)cudaGetLastError(); }
    fprintf(stderr, \"%lld numbers were asked for and %lld of them were wrong\\n\", (long long)(glean_asked + da), (long long)(glean_wrong + dw));
}
#else
static __attribute__((destructor)) void glean_says(void) { fprintf(stderr, \"%lld numbers were asked for and %lld of them were wrong\\n\", (long long)glean_asked, (long long)glean_wrong); }
#endif
static inline GLEAN_UNUSED uint64_t glean_sum(const void *p, size_t n) {
    const unsigned char *b = (const unsigned char *)p;
    uint64_t h0 = UINT64_C(1469598103934665603), h1 = UINT64_C(1469598103934665603) ^ UINT64_C(0x9e3779b97f4a7c15);
    uint64_t h2 = UINT64_C(1469598103934665603) ^ UINT64_C(0xbf58476d1ce4e5b9), h3 = UINT64_C(1469598103934665603) ^ UINT64_C(0x94d049bb133111eb);
    size_t i = 0;
    for (; i + 32 <= n; i += 32) {
        uint64_t w0, w1, w2, w3;
        memcpy(&w0, b + i, 8); memcpy(&w1, b + i + 8, 8); memcpy(&w2, b + i + 16, 8); memcpy(&w3, b + i + 24, 8);
        h0 = (h0 ^ w0) * UINT64_C(1099511628211); h1 = (h1 ^ w1) * UINT64_C(1099511628211);
        h2 = (h2 ^ w2) * UINT64_C(1099511628211); h3 = (h3 ^ w3) * UINT64_C(1099511628211);
    }
    uint64_t h = (h0 ^ (h1 * UINT64_C(0x9e3779b97f4a7c15))) ^ (h2 * UINT64_C(0xbf58476d1ce4e5b9)) ^ (h3 * UINT64_C(0x94d049bb133111eb));
    for (; i < n; i++) h = (h ^ b[i]) * UINT64_C(1099511628211);
    return h;
}
#else
#define glean_true(c) ((void)0)
#endif
static inline GLEAN_UNUSED GLEAN_HD uint32_t glean_mulu32(uint32_t a, uint32_t b) { return a * b; }
#define GLEAN_SWAP(T, a, b) do { const T s_ = (a); (a) = (b); (b) = s_; } while (0)
#endif
"

def headRingMod : String := "#ifndef GLEAN_SAID_RINGMOD
#define GLEAN_SAID_RINGMOD
/* v + e in the m numbers from lo on, for a v that is one of them (emitted only when a world declares non-whole rings) */
static inline GLEAN_UNUSED GLEAN_HD int32_t glean_round(int32_t v, int64_t e, int32_t lo, int32_t m) {
    int64_t s = (int64_t)v + (e % (int64_t)m);
    s -= (int64_t)m & -(int64_t)(s >= (int64_t)lo + (int64_t)m);
    s += (int64_t)m & -(int64_t)(s < (int64_t)lo);
    return (int32_t)s;
}
static inline GLEAN_UNUSED GLEAN_HD int32_t glean_round_small(int32_t v, int64_t e, int32_t lo, int32_t m) {
    int64_t s = (int64_t)v + e;
    s -= (int64_t)m & -(int64_t)(s >= (int64_t)lo + (int64_t)m);
    s += (int64_t)m & -(int64_t)(s < (int64_t)lo);
    return (int32_t)s;
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_rest(int64_t a, int64_t m) { const int64_t r = a % m; return r < 0 ? r + m : r; }
#endif
"

def headCt : String := "#ifndef GLEAN_SAID_CT
#define GLEAN_SAID_CT
/* branchless constant-time mask & select (ARCH-14: 0 branches, 0 ternary ?:, 0 signed UB, __host__ __device__) */
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_ct_mask64(uint64_t cond) {
    const uint64_t nz = (cond | (UINT64_C(0) - cond)) >> 63;
    return UINT64_C(0) - nz;
}
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_ct_select64(uint64_t cond, uint64_t a, uint64_t b) {
    const uint64_t m = glean_ct_mask64(cond);
    return b ^ (m & (a ^ b));
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ct_select_i64(uint64_t cond, int64_t a, int64_t b) {
    return (int64_t)glean_ct_select64(cond, (uint64_t)a, (uint64_t)b);
}
static inline GLEAN_UNUSED GLEAN_HD uint32_t glean_ct_select_u32(uint64_t cond, uint32_t a, uint32_t b) {
    const uint32_t m = (uint32_t)glean_ct_mask64(cond);
    return b ^ (m & (a ^ b));
}
#endif
"

def headQ32Mul : String := "#ifndef GLEAN_SAID_Q32MUL
#define GLEAN_SAID_Q32MUL
/* pure branchless constant-time Q32.32 multiply (BUG-25: 0 libm, 0 /, 0 ternary ?:, 0 FMA, 10000 bp --strict-ct across CPU/wasm32/CUDA) */
typedef struct { uint64_t hi, lo; } glean_u128;
static inline GLEAN_UNUSED GLEAN_HD glean_u128 glean_umul128(uint64_t a, uint64_t b) {
#if defined(__CUDA_ARCH__)
    glean_u128 r; r.lo = a * b; r.hi = __umul64hi(a, b); return r;
#elif defined(__SIZEOF_INT128__) && !defined(__wasm32__) && !(defined(_MSC_VER) && !defined(__clang__))
    __extension__ const unsigned __int128 p = (__extension__ (unsigned __int128)a) * (__extension__ (unsigned __int128)b);
    glean_u128 r; r.lo = (uint64_t)p; r.hi = (uint64_t)(p >> 64); return r;
#else
    const uint64_t a0 = (uint32_t)a, a1 = a >> 32, b0 = (uint32_t)b, b1 = b >> 32;
    const uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    glean_u128 r; r.lo = (mid << 32) | (uint32_t)p00; r.hi = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32); return r;
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_mulq(int64_t a, int64_t b) {
#if !defined(__CUDA_ARCH__) && !defined(__CUDACC__) && !defined(__wasm32__) && defined(__SIZEOF_INT128__) && !(defined(_MSC_VER) && !defined(__clang__))
    return (int64_t)((__extension__ ((__int128)a * (__int128)b)) >> 32);
#else
    const uint64_t sa = (uint64_t)(a < 0), sb = (uint64_t)(b < 0);
    const uint64_t ma = UINT64_C(0) - sa, mb = UINT64_C(0) - sb;
    const uint64_t ua = ((uint64_t)a ^ ma) + sa, ub = ((uint64_t)b ^ mb) + sb;
    const glean_u128 p = glean_umul128(ua, ub);
    const uint64_t neg = sa ^ sb;
    const uint64_t mneg = UINT64_C(0) - neg;
    const uint64_t lo = (p.lo ^ mneg) + neg;
    const uint64_t carry = neg & (uint64_t)(lo == UINT64_C(0));
    const uint64_t hi = (p.hi ^ mneg) + carry;
    return (int64_t)((hi << 32) | (lo >> 32));
#endif
}
#endif
"

def headQ32Div : String := "#ifndef GLEAN_SAID_FIXEDQ
#define GLEAN_SAID_FIXEDQ
/* Q32.32 division/root/log2 helpers (emitted ONLY when divq/sqrtq/log2q/hypq/rootq is called; 0-libm, freestanding across CPU/wasm32/CUDA) */
#if defined(__CUDA_ARCH__) || defined(__CUDACC__) || defined(__wasm32__) || !defined(__SIZEOF_INT128__) || (defined(_MSC_VER) && !defined(__clang__))
static inline GLEAN_UNUSED GLEAN_HD glean_u128 glean_uadd128(glean_u128 a, glean_u128 b) {
    glean_u128 r; r.lo = a.lo + b.lo; r.hi = a.hi + b.hi + (r.lo < a.lo); return r;
}
static inline GLEAN_UNUSED GLEAN_HD glean_u128 glean_usub128(glean_u128 a, glean_u128 b) {
    glean_u128 r; r.lo = a.lo - b.lo; r.hi = a.hi - b.hi - (a.lo < b.lo); return r;
}
static inline GLEAN_UNUSED GLEAN_HD int glean_ugt128(glean_u128 a, glean_u128 b) { return a.hi != b.hi ? a.hi > b.hi : a.lo > b.lo; }
static inline GLEAN_UNUSED GLEAN_HD int glean_ule128(glean_u128 a, glean_u128 b) { return !glean_ugt128(a, b); }
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_div128(uint64_t hi, uint64_t lo, uint64_t d) {
    if (d == 0u) return 0u;
#if defined(__CUDA_ARCH__)
    const double den = __ull2double_rn(d);
    const double num = __ull2double_rn(hi) * 18446744073709551616.0 + __ull2double_rn(lo);
    const double qd = __ddiv_rn(num, den);
    uint64_t q = (qd >= 18446744073709551616.0) ? UINT64_MAX : __double2ull_rz(qd);
    const glean_u128 n = { hi, lo };
    const glean_u128 p = glean_umul128(q, d);
    if (glean_ugt128(p, n)) {
        const glean_u128 r = glean_usub128(p, n);
        const uint64_t dq = __double2ull_rz(__ddiv_rn(__ull2double_rn(r.hi) * 18446744073709551616.0 + __ull2double_rn(r.lo), den));
        q = (dq >= q) ? 0u : (q - dq);
    } else {
        const glean_u128 r = glean_usub128(n, p);
        if (r.hi != 0u || r.lo >= d) {
            const uint64_t dq = __double2ull_rz(__ddiv_rn(__ull2double_rn(r.hi) * 18446744073709551616.0 + __ull2double_rn(r.lo), den));
            q = (UINT64_MAX - q < dq) ? UINT64_MAX : (q + dq);
        }
    }
    while (glean_ugt128(glean_umul128(q, d), n)) q--;
    while (q < UINT64_MAX) {
        const glean_u128 p1 = glean_umul128(q + 1u, d);
        if (glean_ugt128(p1, n)) break;
        q++;
    }
    return q;
#else
    if (hi == 0u) return lo / d;
    const int s = GLEAN_CLZ64(d);
    const uint64_t vn = d << s;
    const uint64_t vn1 = vn >> 32, vn0 = (uint32_t)vn;
    const uint64_t un32 = s ? ((hi << s) | (lo >> (64 - s))) : hi;
    const uint64_t un10 = lo << s;
    const uint64_t un1 = un10 >> 32, un0 = (uint32_t)un10;
    uint64_t q1 = un32 / vn1;
    uint64_t rhat = un32 - q1 * vn1;
    while (q1 >= (UINT64_C(1) << 32) || q1 * vn0 > (rhat << 32) + un1) {
        q1--; rhat += vn1;
        if (rhat >= (UINT64_C(1) << 32)) break;
    }
    const uint64_t un21 = (un32 << 32) + un1 - q1 * vn;
    uint64_t q0 = un21 / vn1;
    rhat = un21 - q0 * vn1;
    while (q0 >= (UINT64_C(1) << 32) || q0 * vn0 > (rhat << 32) + un0) {
        q0--; rhat += vn1;
        if (rhat >= (UINT64_C(1) << 32)) break;
    }
    return (q1 << 32) | q0;
#endif
}
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_root128_parts(uint64_t hi, uint64_t lo) {
    if (hi == 0 && lo == 0) return 0;
    const glean_u128 n = { hi, lo };
#if defined(__CUDA_ARCH__)
    const double nd = __ull2double_rn(hi) * 18446744073709551616.0 + __ull2double_rn(lo);
    const double sd = __dsqrt_rn(nd);
    uint64_t r = (sd >= 18446744073709551616.0) ? UINT64_MAX : __double2ull_rz(sd);
    if (r == 0u) r = 1u;
    if (hi >= (UINT64_C(1) << 38)) {
        const uint64_t q = (hi >= r) ? UINT64_MAX : glean_div128(hi, lo, r);
        r = (r >> 1) + (q >> 1) + (r & q & 1u);
    }
    while (glean_ugt128(glean_umul128(r, r), n)) r--;
    while (r < UINT64_MAX && glean_ule128(glean_umul128(r + 1u, r + 1u), n)) r++;
    return r;
#else
    const int bits = hi ? (128 - GLEAN_CLZ64(hi)) : (64 - GLEAN_CLZ64(lo));
    const int half = (bits + 1) >> 1;
    uint64_t r = (half >= 64) ? UINT64_MAX : (UINT64_C(1) << half);
    for (int it = 0; it < 7; it++) {
        const uint64_t q = (hi >= r) ? UINT64_MAX : glean_div128(hi, lo, r);
        const uint64_t next = (r >> 1) + (q >> 1) + (r & q & 1u);
        if (next >= r) break;
        r = next;
    }
    while (glean_ugt128(glean_umul128(r, r), n)) r--;
    while (r < UINT64_MAX && glean_ule128(glean_umul128(r + 1u, r + 1u), n)) r++;
    return r;
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_sqrtq(int64_t a) {
    if (a <= 0) return 0;
#if defined(__CUDA_ARCH__)
    const glean_u128 n = { (uint64_t)a >> 32, (uint64_t)a << 32 };
    uint64_t r = __double2ull_rz(__dsqrt_rn(__ull2double_rn((uint64_t)a) * 4294967296.0));
    while (glean_ugt128(glean_umul128(r, r), n)) r--;
    while (glean_ule128(glean_umul128(r + 1u, r + 1u), n)) r++;
    return (int64_t)r;
#else
    return (int64_t)glean_root128_parts((uint64_t)a >> 32, (uint64_t)a << 32);
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_hypq(int64_t a, int64_t b) {
    const uint64_t x = a < 0 ? 0 - (uint64_t)a : (uint64_t)a, y = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
    if ((x | y) >> 62) { const glean_u128 s = glean_uadd128(glean_umul128(x >> 1, x >> 1), glean_umul128(y >> 1, y >> 1)); return (int64_t)(glean_root128_parts(s.hi, s.lo) << 1); }
    const glean_u128 s = glean_uadd128(glean_umul128(x, x), glean_umul128(y, y));
    return (int64_t)glean_root128_parts(s.hi, s.lo);
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_rootq(int64_t a, int64_t b) {
    if (a == 0 || b == 0 || (a < 0) != (b < 0)) return 0;
    const glean_u128 p = glean_umul128(a < 0 ? 0 - (uint64_t)a : (uint64_t)a, b < 0 ? 0 - (uint64_t)b : (uint64_t)b);
    return (int64_t)glean_root128_parts(p.hi, p.lo);
}
#else
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_div128(uint64_t hi, uint64_t lo, uint64_t d) {
#if defined(__x86_64__) && !defined(__CUDA_ARCH__)
    uint64_t q, r; __asm__(\"divq %4\" : \"=a\"(q), \"=d\"(r) : \"a\"(lo), \"d\"(hi), \"r\"(d) : \"cc\"); (void)r; return q;
#else
    return (uint64_t)((((unsigned __int128)hi << 64) | lo) / d);
#endif
}
/* exact floor(sqrt(n)) for all n < 2^126 using pure-integer clz + Heron iteration (0 libm, 0 FP) */
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_root128(unsigned __int128 n) {
    if (n == 0) return 0;
    const uint64_t hi = (uint64_t)(n >> 64);
    const int bits = hi ? (128 - GLEAN_CLZ64(hi)) : (64 - GLEAN_CLZ64((uint64_t)n));
    const int half = (bits + 1) >> 1;
    uint64_t r = (half >= 64) ? UINT64_MAX : (UINT64_C(1) << half);
    for (int it = 0; it < 7; it++) {
        const uint64_t q = (hi >= r) ? UINT64_MAX : glean_div128(hi, (uint64_t)n, r);
        const uint64_t next = (uint64_t)(((unsigned __int128)r + q) >> 1);
        if (next >= r) break;
        r = next;
    }
    while ((unsigned __int128)r * r > n) r--;
    while (r < UINT64_MAX && (unsigned __int128)(r + 1) * (r + 1) <= n) r++;
    return r;
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_sqrtq(int64_t a) { return a <= 0 ? 0 : (int64_t)glean_root128((unsigned __int128)(uint64_t)a << 32); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_hypq(int64_t a, int64_t b) {
    const uint64_t x = a < 0 ? 0 - (uint64_t)a : (uint64_t)a, y = b < 0 ? 0 - (uint64_t)b : (uint64_t)b;
    if ((x | y) >> 62) return (int64_t)(glean_root128((unsigned __int128)(x >> 1) * (x >> 1) + (unsigned __int128)(y >> 1) * (y >> 1)) << 1);
    return (int64_t)glean_root128((unsigned __int128)x * x + (unsigned __int128)y * y);
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_rootq(int64_t a, int64_t b) {
    if (a == 0 || b == 0 || (a < 0) != (b < 0)) return 0;
    return (int64_t)glean_root128((unsigned __int128)(a < 0 ? 0 - (uint64_t)a : (uint64_t)a) * (b < 0 ? 0 - (uint64_t)b : (uint64_t)b));
}
#endif
/* fast branchless zero-LUT Q32.32 log2 via t=(x-1)/(x+1) in pure 64-bit integer arithmetic (0 LUT, 0 FP, 0 FMA, 0 libm, bit-exact across CPU/wasm32/CUDA) */
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_log2q(int64_t a) {
    if (a <= 0) return -(INT64_C(64) << 32);
    const int e = 63 - GLEAN_CLZ64((uint64_t)a);
    const int64_t r = (int64_t)(e - 32) * (INT64_C(1) << 32);
    const uint64_t m = e >= 32 ? (uint64_t)a >> (e - 32) : (uint64_t)a << (32 - e);
#if defined(__CUDA_ARCH__)
    const uint64_t lnum = (m - (UINT64_C(1) << 32)) << 32, lden = m + (UINT64_C(1) << 32);
    uint64_t t = __double2ull_rz(__ddiv_rn(__ull2double_rn(lnum), __ull2double_rn(lden)));
    const glean_u128 td = glean_umul128(t, lden);
    if (td.hi != 0u || td.lo > lnum) t--;
    else if (lnum - td.lo >= lden) t++;
#else
    const uint64_t t = ((m - (UINT64_C(1) << 32)) << 32) / (m + (UINT64_C(1) << 32));
#endif
    const uint64_t t2 = (t * t) >> 32;
    uint64_t p = UINT64_C(238320308);
    p = UINT64_C(281651274) + ((p * t2) >> 32);
    p = UINT64_C(344240445) + ((p * t2) >> 32);
    p = UINT64_C(442594858) + ((p * t2) >> 32);
    p = UINT64_C(619632802) + ((p * t2) >> 32);
    p = UINT64_C(1032721336) + ((p * t2) >> 32);
    p = UINT64_C(3098164009) + ((p * t2) >> 32);
    uint64_t frac = (p * t) >> 30;
    if (frac >= (UINT64_C(1) << 32)) frac = (UINT64_C(1) << 32) - 1u;
    return (int64_t)((uint64_t)r | frac);
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_divq(int64_t a, int64_t b) {
    const uint64_t ua = a < 0 ? 0 - (uint64_t)a : (uint64_t)a, ub = b < 0 ? 0 - (uint64_t)b : (uint64_t)b, most = UINT64_MAX >> 1;
    if (b == 0) return 0;
    uint64_t q = (ua >> 32) >= ub ? most : glean_div128(ua >> 32, ua << 32, ub);
    if (q > most) q = most;
    return (a < 0) != (b < 0) ? -(int64_t)q : (int64_t)q;
}
#endif
"

def headFixedQ : String := headQ32Mul ++ headQ32Div

def headIeeeFloat : String := "#ifndef GLEAN_SAID_IEEE
#define GLEAN_SAID_IEEE
/* numbers the way a machine holds them. each word is the one answer the standard names */
#if defined(__clang__) && !defined(__CUDACC__)
#pragma STDC FP_CONTRACT OFF
#elif defined(__GNUC__) && !defined(__CUDACC__)
#pragma GCC optimize(\"fp-contract=off\")
#elif defined(_MSC_VER) && !defined(__CUDACC__)
#include <math.h>
#include <string.h>
#endif
#if defined(__CUDA_ARCH__)
#define GLEAN_FMODF fmodf
#define GLEAN_FMOD fmod
#define GLEAN_FMAF __fmaf_rn
#define GLEAN_FMAD __fma_rn
#define GLEAN_SQRTD __dsqrt_rn
#define GLEAN_FADD(x, y) __fadd_rn((x), (y))
#define GLEAN_FSUB(x, y) __fsub_rn((x), (y))
#define GLEAN_FMUL(x, y) __fmul_rn((x), (y))
#define GLEAN_FDIV(x, y) __fdiv_rn((x), (y))
#define GLEAN_DADD(x, y) __dadd_rn((x), (y))
#define GLEAN_DSUB(x, y) __dsub_rn((x), (y))
#define GLEAN_DMUL(x, y) __dmul_rn((x), (y))
#define GLEAN_DDIV(x, y) __ddiv_rn((x), (y))
#define GLEAN_DTOF(x) __double2float_rn((x))
#define GLEAN_ITOF(x) __int2float_rn((int32_t)(x))
#define GLEAN_LTOF(x) __ll2float_rn((long long)(x))
#define GLEAN_LTOD(x) __ll2double_rn((long long)(x))
#elif defined(_MSC_VER) && !defined(__clang__)
#define GLEAN_MEMCPY memcpy
#define GLEAN_FMODF fmodf
#define GLEAN_FMOD fmod
#define GLEAN_FMAF fmaf
#define GLEAN_FMAD fma
#define GLEAN_SQRTD sqrt
#define GLEAN_FADD(x, y) ((x) + (y))
#define GLEAN_FSUB(x, y) ((x) - (y))
#define GLEAN_FMUL(x, y) ((x) * (y))
#define GLEAN_FDIV(x, y) ((x) / (y))
#define GLEAN_DADD(x, y) ((x) + (y))
#define GLEAN_DSUB(x, y) ((x) - (y))
#define GLEAN_DMUL(x, y) ((x) * (y))
#define GLEAN_DDIV(x, y) ((x) / (y))
#define GLEAN_DTOF(x) ((float)(x))
#define GLEAN_ITOF(x) ((float)(int32_t)(x))
#define GLEAN_LTOF(x) ((float)(x))
#define GLEAN_LTOD(x) ((double)(x))
#else
#define GLEAN_MEMCPY __builtin_memcpy
#define GLEAN_FMODF __builtin_fmodf
#define GLEAN_FMOD __builtin_fmod
#define GLEAN_FMAF __builtin_fmaf
#define GLEAN_FMAD __builtin_fma
#define GLEAN_SQRTD __builtin_sqrt
#define GLEAN_FADD(x, y) ((x) + (y))
#define GLEAN_FSUB(x, y) ((x) - (y))
#define GLEAN_FMUL(x, y) ((x) * (y))
#define GLEAN_FDIV(x, y) ((x) / (y))
#define GLEAN_DADD(x, y) ((x) + (y))
#define GLEAN_DSUB(x, y) ((x) - (y))
#define GLEAN_DMUL(x, y) ((x) * (y))
#define GLEAN_DDIV(x, y) ((x) / (y))
#define GLEAN_DTOF(x) ((float)(x))
#define GLEAN_ITOF(x) ((float)(int32_t)(x))
#define GLEAN_LTOF(x) ((float)(x))
#define GLEAN_LTOD(x) ((double)(x))
#endif
static inline GLEAN_UNUSED GLEAN_HD float glean_f(int64_t a) {
#if defined(__CUDA_ARCH__)
    return __uint_as_float((uint32_t)a);
#else
    const uint32_t u = (uint32_t)a; float f; GLEAN_MEMCPY(&f, &u, 4); return f;
#endif
}
static inline GLEAN_UNUSED GLEAN_HD double glean_d(int64_t a) {
#if defined(__CUDA_ARCH__)
    return __longlong_as_double((long long)a);
#else
    const uint64_t u = (uint64_t)a; double f; GLEAN_MEMCPY(&f, &u, 8); return f;
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_fb(float f) {
#if defined(__CUDA_ARCH__)
    return f != f ? INT64_C(0x7fc00000) : (int64_t)(int32_t)__float_as_uint(f);
#else
    uint32_t u; GLEAN_MEMCPY(&u, &f, 4); return f != f ? INT64_C(0x7fc00000) : (int64_t)(int32_t)u;
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_db(double f) {
#if defined(__CUDA_ARCH__)
    return f != f ? INT64_C(0x7ff8000000000000) : (int64_t)(uint64_t)__double_as_longlong(f);
#else
    uint64_t u; GLEAN_MEMCPY(&u, &f, 8); return f != f ? INT64_C(0x7ff8000000000000) : (int64_t)u;
#endif
}
#define GLEAN_FLOAT(n, T, get, e) static inline GLEAN_UNUSED GLEAN_HD int64_t glean_##n(int64_t a, int64_t b) { const T x = get(a), y = get(b); return e; }
GLEAN_FLOAT(addf, float, glean_f, glean_fb(GLEAN_FADD(x, y))) GLEAN_FLOAT(subf, float, glean_f, glean_fb(GLEAN_FSUB(x, y))) GLEAN_FLOAT(mulf, float, glean_f, glean_fb(GLEAN_FMUL(x, y))) GLEAN_FLOAT(divf, float, glean_f, glean_fb(GLEAN_FDIV(x, y)))
GLEAN_FLOAT(remf, float, glean_f, glean_fb(GLEAN_FMODF(x, y))) GLEAN_FLOAT(cmpf, float, glean_f, x < y ? -1 : x > y ? 1 : x == y ? 0 : 2)
GLEAN_FLOAT(addd, double, glean_d, glean_db(GLEAN_DADD(x, y))) GLEAN_FLOAT(subd, double, glean_d, glean_db(GLEAN_DSUB(x, y))) GLEAN_FLOAT(muld, double, glean_d, glean_db(GLEAN_DMUL(x, y))) GLEAN_FLOAT(divd, double, glean_d, glean_db(GLEAN_DDIV(x, y)))
GLEAN_FLOAT(remd, double, glean_d, glean_db(GLEAN_FMOD(x, y))) GLEAN_FLOAT(cmpd, double, glean_d, x < y ? -1 : x > y ? 1 : x == y ? 0 : 2)
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_fmaf(int64_t a, int64_t b, int64_t c) { return glean_fb(GLEAN_FMAF(glean_f(a), glean_f(b), glean_f(c))); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_fmad(int64_t a, int64_t b, int64_t c) { return glean_db(GLEAN_FMAD(glean_d(a), glean_d(b), glean_d(c))); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_sqrtd(int64_t a) { return glean_db(GLEAN_SQRTD(glean_d(a))); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ftod(int64_t a) { return glean_db((double)glean_f(a)); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_dtof(int64_t a) { return glean_fb(GLEAN_DTOF(glean_d(a))); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_itof(int64_t a) { return glean_fb(GLEAN_ITOF(a)); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ltof(int64_t a) { return glean_fb(GLEAN_LTOF(a)); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_itod(int64_t a) { return glean_db((double)(int32_t)a); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ltod(int64_t a) { return glean_db(GLEAN_LTOD(a)); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ftoi(int64_t a) { const float x = glean_f(a); return x != x ? 0 : x >= 2147483648.0f ? INT32_MAX : x <= -2147483648.0f ? INT32_MIN : (int32_t)x; }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ftol(int64_t a) { const float x = glean_f(a); return x != x ? 0 : x >= 9223372036854775808.0f ? INT64_MAX : x <= -9223372036854775808.0f ? INT64_MIN : (int64_t)x; }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_dtoi(int64_t a) { const double x = glean_d(a); return x != x ? 0 : x >= 2147483648.0 ? INT32_MAX : x <= -2147483648.0 ? INT32_MIN : (int32_t)x; }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_dtol(int64_t a) { const double x = glean_d(a); return x != x ? 0 : x >= 9223372036854775808.0 ? INT64_MAX : x <= -9223372036854775808.0 ? INT64_MIN : (int64_t)x; }
#endif
"

def headWhole64 : String := "#ifndef GLEAN_SAID_WHOLE64
#define GLEAN_SAID_WHOLE64
/* pure-integer 64-bit exact intrinsics (0-float, 0-FMA, 0-libm, hardware __umul64hi on CUDA, __uint128_t on 64-bit CPU, exact 32-bit split on wasm32) */
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_addl(int64_t a, int64_t b) { return (int64_t)((uint64_t)a + (uint64_t)b); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_subl(int64_t a, int64_t b) { return (int64_t)((uint64_t)a - (uint64_t)b); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_mull(int64_t a, int64_t b) { return (int64_t)((uint64_t)a * (uint64_t)b); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_shll(int64_t a, int64_t s) { return (int64_t)((uint64_t)a << (s & 63)); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_shrl(int64_t a, int64_t s) { return (int64_t)((uint64_t)a >> (s & 63)); }
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_mulhi64(int64_t a, int64_t b) {
    const uint64_t ua = (uint64_t)a, ub = (uint64_t)b;
#if defined(__CUDA_ARCH__)
    return (int64_t)__umul64hi(ua, ub);
#elif defined(__SIZEOF_INT128__) && !defined(__wasm32__) && !(defined(_MSC_VER) && !defined(__clang__))
    return (int64_t)(((unsigned __int128)ua * (unsigned __int128)ub) >> 64);
#else
    const uint64_t a0 = (uint32_t)ua, a1 = ua >> 32, b0 = (uint32_t)ub, b1 = ub >> 32;
    const uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    return (int64_t)(p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32));
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_mod_add(int64_t a, int64_t b, int64_t m) {
    const uint64_t ua = (uint64_t)a, ub = (uint64_t)b, um = (uint64_t)m;
    const uint64_t wrap = (uint64_t)(ua >= (um - ub));
    return (int64_t)(ua + ub - (um & (UINT64_C(0) - wrap)));
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_mod_sub(int64_t a, int64_t b, int64_t m) {
    const uint64_t ua = (uint64_t)a, ub = (uint64_t)b, um = (uint64_t)m;
    const uint64_t borrow = (uint64_t)(ua < ub);
    return (int64_t)(ua - ub + (um & (UINT64_C(0) - borrow)));
}
#endif
"

def headTrade : String := "#ifndef GLEAN_SAID_TRADE
#define GLEAN_SAID_TRADE
/* safe branchless euclidean division/remainder (INT64_MIN UB-free), division-free barrett ediv & exact power-of-two shift/mask trade */
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ediv(int64_t a, int64_t m, int64_t *rem) {
    int64_t q = a / m, r = a % m;
    const int64_t neg = -(int64_t)(r < 0);
    r += m & neg;
    q += neg;
    *rem = r;
    return q;
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ediv_barrett(int64_t a, uint64_t m, uint64_t mu, int64_t *rem) {
    const uint64_t neg = (uint64_t)(a < 0);
    const uint64_t nmask = UINT64_C(0) - neg;
    const uint64_t ax = ((uint64_t)a ^ nmask) + neg;
#if defined(__CUDA_ARCH__)
    uint64_t q = __umul64hi(ax, mu);
#elif defined(__SIZEOF_INT128__) && !defined(__wasm32__) && !(defined(_MSC_VER) && !defined(__clang__))
    uint64_t q = (uint64_t)((__extension__ (unsigned __int128)ax * __extension__ (unsigned __int128)mu) >> 64);
#else
    const uint64_t a0 = (uint32_t)ax, a1 = ax >> 32, b0 = (uint32_t)mu, b1 = mu >> 32;
    const uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    uint64_t q = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
#endif
    uint64_t r = ax - q * m;
    const uint64_t step = (uint64_t)(r >= m);
    q += step;
    r -= m & (UINT64_C(0) - step);
    const uint64_t adj = neg & (uint64_t)(r != 0u);
    const uint64_t r_e = r + ((m - (r << 1)) & (UINT64_C(0) - adj));
    const uint64_t q_neg = (UINT64_C(0) - q) - adj;
    const uint64_t q_e = (q & ~nmask) | (q_neg & nmask);
    *rem = (int64_t)r_e;
    return (int64_t)q_e;
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ashr64(int64_t a, unsigned k) {
    return a < 0 ? (int64_t)(~((~(uint64_t)a) >> k)) : (int64_t)((uint64_t)a >> k);
}
#define GLEAN_TRADE_OPT(A, a, m, B, b, n, DIVA, DIVB, BODY) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t qa_, r_, qb_, s_; \\
    DIVA; DIVB; \\
    BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#if defined(__CUDACC__) || defined(__CUDA_ARCH__) || (defined(_MSC_VER) && !defined(__clang__))
static inline GLEAN_UNUSED GLEAN_HD int glean_add_ovf64_(int64_t a, int64_t b, int64_t *out) {
    const uint64_t r = (uint64_t)a + (uint64_t)b;
    *out = (int64_t)r;
    return (b >= 0) ? ((int64_t)r < a) : ((int64_t)r > a);
}
static inline GLEAN_UNUSED GLEAN_HD int glean_mul_ovf64_(int64_t a, int64_t b, int64_t *out) {
    *out = (int64_t)((uint64_t)a * (uint64_t)b);
    if (a == 0 || b == 0) return 0;
    if (a == -1 && b == INT64_MIN) return 1;
    if (b == -1 && a == INT64_MIN) return 1;
    return (*out / a) != b;
}
#define GLEAN_MUL_OVF(a, b, p) glean_mul_ovf64_((a), (b), (p))
#define GLEAN_ADD_OVF(a, b, p) glean_add_ovf64_((a), (b), (p))
#else
#define GLEAN_MUL_OVF(a, b, p) __builtin_mul_overflow((a), (b), (p))
#define GLEAN_ADD_OVF(a, b, p) __builtin_add_overflow((a), (b), (p))
#endif
#define GLEAN_TRADE_BODY(A, a, qa, r, m, B, b, qb, s, n) do { \\
    int64_t p_, q_; \\
    glean_true(!GLEAN_MUL_OVF((qa), (n), &p_) && !GLEAN_ADD_OVF(p_, (s), &p_) && p_ == (A)p_); \\
    glean_true(!GLEAN_MUL_OVF((qb), (m), &q_) && !GLEAN_ADD_OVF(q_, (r), &q_) && q_ == (B)q_); \\
    p_ = (int64_t)((uint64_t)(qa) * (uint64_t)(n) + (uint64_t)(s)); \\
    q_ = (int64_t)((uint64_t)(qb) * (uint64_t)(m) + (uint64_t)(r)); \\
    (a) = (A)p_; (b) = (B)q_; } while (0)
#define GLEAN_TRADE(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    glean_true(m_ > 0 && n_ > 0); \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_POS(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2L(A, a, km, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t s_; \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2R(A, a, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2B(A, a, km, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_BODY_FA(A, a, qa, r, m, B, b, qb, s, n) do { \\
    int64_t p_, q_; \\
    glean_true(!GLEAN_MUL_OVF((qb), (m), &q_) && !GLEAN_ADD_OVF(q_, (r), &q_) && q_ == (B)q_); \\
    p_ = (int64_t)((uint64_t)(qa) * (uint64_t)(n) + (uint64_t)(s)); \\
    q_ = (int64_t)((uint64_t)(qb) * (uint64_t)(m) + (uint64_t)(r)); \\
    (a) = (A)p_; (b) = (B)q_; } while (0)
#define GLEAN_TRADE_BODY_FB(A, a, qa, r, m, B, b, qb, s, n) do { \\
    int64_t p_, q_; \\
    glean_true(!GLEAN_MUL_OVF((qa), (n), &p_) && !GLEAN_ADD_OVF(p_, (s), &p_) && p_ == (A)p_); \\
    p_ = (int64_t)((uint64_t)(qa) * (uint64_t)(n) + (uint64_t)(s)); \\
    q_ = (int64_t)((uint64_t)(qb) * (uint64_t)(m) + (uint64_t)(r)); \\
    (a) = (A)p_; (b) = (B)q_; } while (0)
#define GLEAN_TRADE_BODY_FAB(A, a, qa, r, m, B, b, qb, s, n) do { \\
    const int64_t p_ = (int64_t)((uint64_t)(qa) * (uint64_t)(n) + (uint64_t)(s)); \\
    const int64_t q_ = (int64_t)((uint64_t)(qb) * (uint64_t)(m) + (uint64_t)(r)); \\
    (a) = (A)p_; (b) = (B)q_; } while (0)
#define GLEAN_TRADE_POS_FA(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FA(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_POS_FB(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_POS_FAB(A, a, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_, s_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_), qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FAB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2L_FA(A, a, km, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t s_; \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FA(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2L_FB(A, a, km, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t s_; \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2L_FAB(A, a, km, m, B, b, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t s_; \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t qb_ = glean_ediv(b_, n_, &s_); \\
    GLEAN_TRADE_BODY_FAB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2R_FA(A, a, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FA(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2R_FB(A, a, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2R_FAB(A, a, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); int64_t r_; \\
    const int64_t qa_ = glean_ediv(a_, m_, &r_); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FAB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2B_FA(A, a, km, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FA(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2B_FB(A, a, km, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#define GLEAN_TRADE_P2B_FAB(A, a, km, m, B, b, kn, n) do { \\
    const int64_t m_ = (m), n_ = (n), a_ = (a), b_ = (b); \\
    const int64_t r_ = (int64_t)((uint64_t)a_ & ((uint64_t)m_ - 1u)), qa_ = glean_ashr64(a_, (km)); \\
    const int64_t s_ = (int64_t)((uint64_t)b_ & ((uint64_t)n_ - 1u)), qb_ = glean_ashr64(b_, (kn)); \\
    GLEAN_TRADE_BODY_FAB(A, a, qa_, r_, m_, B, b, qb_, s_, n_); } while (0)
#endif
"

def headBarrett : String := "#ifndef GLEAN_SAID_BARRETT
#define GLEAN_SAID_BARRETT
/* division-free 64-bit signed & unsigned barrett modulo (proved exact by glean.barrett_mod_exact; clears OV7_BN_HOT_NONPOW2_MOD) */
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_bmod64_u(uint64_t x, uint64_t m, uint64_t mu) {
#if defined(__CUDA_ARCH__)
    const uint64_t q = __umul64hi(x, mu);
#elif defined(__SIZEOF_INT128__) && !defined(__wasm32__) && !(defined(_MSC_VER) && !defined(__clang__))
    const uint64_t q = (uint64_t)((__extension__ (unsigned __int128)x * __extension__ (unsigned __int128)mu) >> 64);
#else
    const uint64_t a0 = (uint32_t)x, a1 = x >> 32, b0 = (uint32_t)mu, b1 = mu >> 32;
    const uint64_t p00 = a0 * b0, p01 = a0 * b1, p10 = a1 * b0, p11 = a1 * b1;
    const uint64_t mid = (p00 >> 32) + (uint32_t)p01 + (uint32_t)p10;
    const uint64_t q = p11 + (p01 >> 32) + (p10 >> 32) + (mid >> 32);
#endif
    uint64_t r = x - q * m;
    r -= m & (UINT64_C(0) - (uint64_t)(r >= m));
    return r;
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_bmod64(int64_t x, uint64_t m, uint64_t mu) {
    const uint64_t neg = (uint64_t)(x < 0);
    const uint64_t nmask = UINT64_C(0) - neg;
    const uint64_t ax = ((uint64_t)x ^ nmask) + neg;
    const uint64_t r = glean_bmod64_u(ax, m, mu);
    return (int64_t)((r ^ nmask) + neg);
}
/* division-free, multiply-free branchless Mersenne-31 (2^31 - 1) & Fermat-65537 (2^16 + 1) modulo folding (ARCH-16, 100% --strict-ct) */
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_m31_mod_u64(uint64_t x) {
    uint64_t s = (x & UINT64_C(0x7FFFFFFF)) + ((x >> 31) & UINT64_C(0x7FFFFFFF)) + (x >> 62);
    s = (s & UINT64_C(0x7FFFFFFF)) + (s >> 31);
    s = (s & UINT64_C(0x7FFFFFFF)) + (s >> 31);
    s -= UINT64_C(0x7FFFFFFF) & (UINT64_C(0) - (uint64_t)(s >= UINT64_C(0x7FFFFFFF)));
    return s;
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_m31_mod_i64(int64_t x) {
    const uint64_t neg = (uint64_t)(x < 0);
    const uint64_t nmask = UINT64_C(0) - neg;
    const uint64_t ax = ((uint64_t)x ^ nmask) + neg;
    const uint64_t r = glean_m31_mod_u64(ax);
    return (int64_t)((r ^ nmask) + neg);
}
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_f65537_mod_u64(uint64_t x) {
    int64_t s = (int64_t)(x & UINT64_C(0xFFFF)) - (int64_t)((x >> 16) & UINT64_C(0xFFFF))
              + (int64_t)((x >> 32) & UINT64_C(0xFFFF)) - (int64_t)(x >> 48);
    s += INT64_C(65537) & -(int64_t)(s < 0);
    s += INT64_C(65537) & -(int64_t)(s < 0);
    s -= INT64_C(65537) & -(int64_t)(s >= INT64_C(65537));
    return (uint64_t)s;
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_f65537_mod_i64(int64_t x) {
    const uint64_t neg = (uint64_t)(x < 0);
    const uint64_t nmask = UINT64_C(0) - neg;
    const uint64_t ax = ((uint64_t)x ^ nmask) + neg;
    const uint64_t r = glean_f65537_mod_u64(ax);
    return (int64_t)((r ^ nmask) + neg);
}
#ifdef __cplusplus
static inline GLEAN_UNUSED GLEAN_HD int glean_bmod_auto_(int x, uint64_t m, uint64_t mu) { return (int)glean_bmod64((int64_t)x, m, mu); }
static inline GLEAN_UNUSED GLEAN_HD unsigned int glean_bmod_auto_(unsigned int x, uint64_t m, uint64_t mu) { return (unsigned int)glean_bmod64_u((uint64_t)x, m, mu); }
static inline GLEAN_UNUSED GLEAN_HD long glean_bmod_auto_(long x, uint64_t m, uint64_t mu) { return (long)glean_bmod64((int64_t)x, m, mu); }
static inline GLEAN_UNUSED GLEAN_HD unsigned long glean_bmod_auto_(unsigned long x, uint64_t m, uint64_t mu) { return (unsigned long)glean_bmod64_u((uint64_t)x, m, mu); }
static inline GLEAN_UNUSED GLEAN_HD long long glean_bmod_auto_(long long x, uint64_t m, uint64_t mu) { return (long long)glean_bmod64((int64_t)x, m, mu); }
static inline GLEAN_UNUSED GLEAN_HD unsigned long long glean_bmod_auto_(unsigned long long x, uint64_t m, uint64_t mu) { return (unsigned long long)glean_bmod64_u((uint64_t)x, m, mu); }
#define GLEAN_BMOD(x, m, mu) glean_bmod_auto_((x) + 0, (m), (mu))
static inline GLEAN_UNUSED GLEAN_HD int glean_m31_auto_(int x) { return (int)glean_m31_mod_i64((int64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD unsigned int glean_m31_auto_(unsigned int x) { return (unsigned int)glean_m31_mod_u64((uint64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD long glean_m31_auto_(long x) { return (long)glean_m31_mod_i64((int64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD unsigned long glean_m31_auto_(unsigned long x) { return (unsigned long)glean_m31_mod_u64((uint64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD long long glean_m31_auto_(long long x) { return (long long)glean_m31_mod_i64((int64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD unsigned long long glean_m31_auto_(unsigned long long x) { return (unsigned long long)glean_m31_mod_u64((uint64_t)x); }
#define GLEAN_M31_MOD(x) glean_m31_auto_((x) + 0)
static inline GLEAN_UNUSED GLEAN_HD int glean_f65537_auto_(int x) { return (int)glean_f65537_mod_i64((int64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD unsigned int glean_f65537_auto_(unsigned int x) { return (unsigned int)glean_f65537_mod_u64((uint64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD long glean_f65537_auto_(long x) { return (long)glean_f65537_mod_i64((int64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD unsigned long glean_f65537_auto_(unsigned long x) { return (unsigned long)glean_f65537_mod_u64((uint64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD long long glean_f65537_auto_(long long x) { return (long long)glean_f65537_mod_i64((int64_t)x); }
static inline GLEAN_UNUSED GLEAN_HD unsigned long long glean_f65537_auto_(unsigned long long x) { return (unsigned long long)glean_f65537_mod_u64((uint64_t)x); }
#define GLEAN_F65537_MOD(x) glean_f65537_auto_((x) + 0)
#else
#define GLEAN_BMOD(x, m, mu) _Generic((x) + 0, \\
    unsigned long long: (unsigned long long)glean_bmod64_u((uint64_t)(x), (m), (mu)), \\
    unsigned long: (unsigned long)glean_bmod64_u((uint64_t)(x), (m), (mu)), \\
    unsigned int: (unsigned int)glean_bmod64_u((uint64_t)(x), (m), (mu)), \\
    long long: (long long)glean_bmod64((int64_t)(x), (m), (mu)), \\
    long: (long)glean_bmod64((int64_t)(x), (m), (mu)), \\
    default: (int)glean_bmod64((int64_t)(x), (m), (mu)))
#define GLEAN_M31_MOD(x) _Generic((x) + 0, \\
    unsigned long long: (unsigned long long)glean_m31_mod_u64((uint64_t)(x)), \\
    unsigned long: (unsigned long)glean_m31_mod_u64((uint64_t)(x)), \\
    unsigned int: (unsigned int)glean_m31_mod_u64((uint64_t)(x)), \\
    long long: (long long)glean_m31_mod_i64((int64_t)(x)), \\
    long: (long)glean_m31_mod_i64((int64_t)(x)), \\
    default: (int)glean_m31_mod_i64((int64_t)(x)))
#define GLEAN_F65537_MOD(x) _Generic((x) + 0, \\
    unsigned long long: (unsigned long long)glean_f65537_mod_u64((uint64_t)(x)), \\
    unsigned long: (unsigned long)glean_f65537_mod_u64((uint64_t)(x)), \\
    unsigned int: (unsigned int)glean_f65537_mod_u64((uint64_t)(x)), \\
    long long: (long long)glean_f65537_mod_i64((int64_t)(x)), \\
    long: (long)glean_f65537_mod_i64((int64_t)(x)), \\
    default: (int)glean_f65537_mod_i64((int64_t)(x)))
#endif
/* division-free non-power-of-two ring wrap (eliminates hardware `%` in Reg.change under --opt) */
static inline GLEAN_UNUSED GLEAN_HD int32_t glean_round_barrett(int32_t v, int64_t e, int32_t lo, int32_t m, uint64_t mu) {
    int64_t s = (int64_t)v + glean_bmod64(e, (uint64_t)(uint32_t)m, mu);
    s -= (int64_t)m & -(int64_t)(s >= (int64_t)lo + (int64_t)m);
    s += (int64_t)m & -(int64_t)(s < (int64_t)lo);
    return (int32_t)s;
}
#endif
"

def headBitOps : String := "#ifndef GLEAN_SAID_BITOPS
#define GLEAN_SAID_BITOPS
/* freestanding constant-time integer bit-ops (0-libm, 0-import wasm32, 0 ternary ?:, single-insn x86 rol/ror & PTX SHF/CLZ) */
static inline GLEAN_UNUSED GLEAN_HD uint32_t glean_rotl32_u32(uint32_t x, uint32_t r) {
    const uint32_t s = r & 31u;
#ifdef __CUDA_ARCH__
    return __funnelshift_l(x, x, s);
#else
    return (x << s) | (x >> ((0u - s) & 31u));
#endif
}
static inline GLEAN_UNUSED GLEAN_HD uint32_t glean_rotr32_u32(uint32_t x, uint32_t r) {
    const uint32_t s = r & 31u;
#ifdef __CUDA_ARCH__
    return __funnelshift_r(x, x, s);
#else
    return (x >> s) | (x << ((0u - s) & 31u));
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_rotl32(int64_t a, int64_t r) {
    return (int64_t)(uint64_t)glean_rotl32_u32((uint32_t)a, (uint32_t)r);
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_rotr32(int64_t a, int64_t r) {
    return (int64_t)(uint64_t)glean_rotr32_u32((uint32_t)a, (uint32_t)r);
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_rotl64(int64_t a, int64_t r) {
    const uint64_t x = (uint64_t)a; const uint32_t s = (uint32_t)r & 63u;
#ifdef __CUDA_ARCH__
    const uint32_t lo = (uint32_t)x, hi = (uint32_t)(x >> 32);
    const uint32_t sw = 0u - ((s >> 5) & 1u);
    const uint32_t a0 = lo ^ (sw & (hi ^ lo)), b0 = hi ^ (sw & (hi ^ lo));
    const uint32_t out_hi = __funnelshift_l(a0, b0, s);
    const uint32_t out_lo = __funnelshift_l(b0, a0, s);
    return (int64_t)(((uint64_t)out_hi << 32) | (uint64_t)out_lo);
#else
    return (int64_t)((x << s) | (x >> ((0u - s) & 63u)));
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_rotr64(int64_t a, int64_t r) {
    const uint64_t x = (uint64_t)a; const uint32_t s = (uint32_t)r & 63u;
#ifdef __CUDA_ARCH__
    const uint32_t lo = (uint32_t)x, hi = (uint32_t)(x >> 32);
    const uint32_t sw = 0u - ((s >> 5) & 1u);
    const uint32_t a0 = lo ^ (sw & (hi ^ lo)), b0 = hi ^ (sw & (hi ^ lo));
    const uint32_t out_lo = __funnelshift_r(a0, b0, s);
    const uint32_t out_hi = __funnelshift_r(b0, a0, s);
    return (int64_t)(((uint64_t)out_hi << 32) | (uint64_t)out_lo);
#else
    return (int64_t)((x >> s) | (x << ((0u - s) & 63u)));
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_clz32(int64_t a) {
    const uint32_t x = (uint32_t)a;
    const uint32_t nz = (x | (0u - x)) >> 31;
    const uint32_t m = 0u - nz;
    const uint32_t c = (uint32_t)GLEAN_CLZ32(x | (1u ^ nz));
    return (int64_t)((32u & ~m) | (c & m));
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_clz64(int64_t a) {
    const uint64_t x = (uint64_t)a;
    const uint64_t nz = (x | (UINT64_C(0) - x)) >> 63;
    const uint64_t m = UINT64_C(0) - nz;
    const uint64_t c = (uint64_t)GLEAN_CLZ64(x | (UINT64_C(1) ^ nz));
    return (int64_t)((UINT64_C(64) & ~m) | (c & m));
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ctz32(int64_t a) {
    const uint32_t x = (uint32_t)a;
    const uint32_t nz = (x | (0u - x)) >> 31;
    const uint32_t m = 0u - nz;
    const uint32_t c = (uint32_t)GLEAN_CTZ32(x | (1u ^ nz));
    return (int64_t)((32u & ~m) | (c & m));
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_ctz64(int64_t a) {
    const uint64_t x = (uint64_t)a;
    const uint64_t nz = (x | (UINT64_C(0) - x)) >> 63;
    const uint64_t m = UINT64_C(0) - nz;
    const uint64_t c = (uint64_t)GLEAN_CTZ64(x | (UINT64_C(1) ^ nz));
    return (int64_t)((UINT64_C(64) & ~m) | (c & m));
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_popc32(int64_t a) {
    const uint32_t x = (uint32_t)a;
    return (int64_t)GLEAN_POPC32(x);
}
static inline GLEAN_UNUSED GLEAN_HD int64_t glean_popc64(int64_t a) {
    const uint64_t x = (uint64_t)a;
    return (int64_t)GLEAN_POPC64(x);
}
#endif
"

def headLop3 : String := "#ifndef GLEAN_SAID_LOP3
#define GLEAN_SAID_LOP3
/* proof-carrying PTX lop3.b32 3-input boolean fusion (kernel-proved in glean.opt: lop3_mux_exact, lop3_and_xor_exact, lop3_xor_and_exact, lop3_maj3_exact, lop3_chi_exact, lop3_xor3_exact) */
static inline GLEAN_UNUSED GLEAN_HD uint32_t glean_lop3_u32(uint32_t a, uint32_t b, uint32_t c, uint32_t imm) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
    uint32_t r = 0u;
    switch (imm & 0xFFu) {
        case 0xD8u: asm(\"lop3.b32 %0, %1, %2, %3, 0xD8;\" : \"=r\"(r) : \"r\"(a), \"r\"(b), \"r\"(c)); return r;
        case 0xE4u: asm(\"lop3.b32 %0, %1, %2, %3, 0xE4;\" : \"=r\"(r) : \"r\"(a), \"r\"(b), \"r\"(c)); return r;
        case 0x78u: asm(\"lop3.b32 %0, %1, %2, %3, 0x78;\" : \"=r\"(r) : \"r\"(a), \"r\"(b), \"r\"(c)); return r;
        case 0x6Au: asm(\"lop3.b32 %0, %1, %2, %3, 0x6A;\" : \"=r\"(r) : \"r\"(a), \"r\"(b), \"r\"(c)); return r;
        case 0x60u: asm(\"lop3.b32 %0, %1, %2, %3, 0x60;\" : \"=r\"(r) : \"r\"(a), \"r\"(b), \"r\"(c)); return r;
        case 0x28u: asm(\"lop3.b32 %0, %1, %2, %3, 0x28;\" : \"=r\"(r) : \"r\"(a), \"r\"(b), \"r\"(c)); return r;
        case 0xE8u: asm(\"lop3.b32 %0, %1, %2, %3, 0xE8;\" : \"=r\"(r) : \"r\"(a), \"r\"(b), \"r\"(c)); return r;
        case 0xD2u: asm(\"lop3.b32 %0, %1, %2, %3, 0xD2;\" : \"=r\"(r) : \"r\"(a), \"r\"(b), \"r\"(c)); return r;
        case 0x96u: asm(\"lop3.b32 %0, %1, %2, %3, 0x96;\" : \"=r\"(r) : \"r\"(a), \"r\"(b), \"r\"(c)); return r;
        default: break;
    }
#endif
    switch (imm & 0xFFu) {
        case 0xD8u: return ((a ^ b) & c) ^ a;
        case 0xE4u: return ((a ^ b) & c) ^ b;
        case 0x78u: return a ^ (b & c);
        case 0x6Au: return (a & b) ^ c;
        case 0x60u: return a & (b ^ c);
        case 0x28u: return (a ^ b) & c;
        case 0xE8u: return (a & b) | (c & (a | b));
        case 0xD2u: return a ^ ((~b) & c);
        case 0x96u: return a ^ b ^ c;
        default: {
            uint32_t r = 0u;
            if (imm & 0x01u) r |= (~a) & (~b) & (~c);
            if (imm & 0x02u) r |= (~a) & (~b) & ( c);
            if (imm & 0x04u) r |= (~a) & ( b) & (~c);
            if (imm & 0x08u) r |= (~a) & ( b) & ( c);
            if (imm & 0x10u) r |= ( a) & (~b) & (~c);
            if (imm & 0x20u) r |= ( a) & (~b) & ( c);
            if (imm & 0x40u) r |= ( a) & ( b) & (~c);
            if (imm & 0x80u) r |= ( a) & ( b) & ( c);
            return r;
        }
    }
}
#endif
"

def headCudaVec : String := "#ifndef GLEAN_SAID_CUDA_VEC
#define GLEAN_SAID_CUDA_VEC
/* coalesced 128-bit shared N4 load (LDG.E.128 on sm_75+/sm_86, 0 LDGSTS) & warp-shuffle butterfly (__shfl_xor_sync) */
typedef struct { uint32_t x, y, z, w; } glean_u32x4;
static inline GLEAN_UNUSED GLEAN_HD glean_u32x4 glean_ldg128_u32x4(const uint32_t *GLEAN_RESTRICT p) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 750)
    const uint4 v = __ldg((const uint4 *)p);
    glean_u32x4 r; r.x = v.x; r.y = v.y; r.z = v.z; r.w = v.w; return r;
#elif defined(__CUDA_ARCH__)
    const uint4 v = *(const uint4 *)p;
    glean_u32x4 r; r.x = v.x; r.y = v.y; r.z = v.z; r.w = v.w; return r;
#else
    glean_u32x4 r;
    r.x = p[0]; r.y = p[1]; r.z = p[2]; r.w = p[3];
    return r;
#endif
}
static inline GLEAN_UNUSED GLEAN_HD int32_t glean_shfl_xor_i32(int32_t v, int32_t lane_mask) {
#if defined(__CUDA_ARCH__) && (__CUDA_ARCH__ >= 700)
    return __shfl_xor_sync(0xffffffffu, v, lane_mask, 32);
#else
    (void)lane_mask;
    return v;
#endif
}
#endif
"

def headCudaGraph : String := "#ifndef GLEAN_SAID_CUDA_GRAPH
#define GLEAN_SAID_CUDA_GRAPH
#ifdef __CUDACC__
/* Zero-heap POD CUDA-Graph capture & replay handle (ARCH-16: 0 cudaMemset, 0 STL, auto-recapture on arg/ptr change) */
typedef struct {
    cudaGraph_t     graph;
    cudaGraphExec_t exec;
    const void     *fn;
    void           *w;
    const void     *sh;
    int64_t         args[8];
    int             ready;
} glean_cuda_graph_t;
static inline GLEAN_UNUSED void glean_cuda_graph_destroy(glean_cuda_graph_t *gh) {
    if (!gh) return;
    if (gh->ready) {
        (void)cudaGraphExecDestroy(gh->exec);
        (void)cudaGraphDestroy(gh->graph);
        gh->ready = 0;
    }
}
#endif
#endif
"

def headKoopman : String := "#ifndef GLEAN_SAID_KOOPMAN
#define GLEAN_SAID_KOOPMAN
/* O(1) Parabolic/Torsion + O(log T) modular ASL(2)/SL(2) affine matrix exponentiation (0 LUT, 0 heap, 0 UB, 0 %, __host__ __device__) */
typedef struct { uint64_t r00, r01, r10, r11, rd0, rd1; } glean_sl2_mat_u64;
typedef struct { uint32_t r00, r01, r10, r11, rd0, rd1; } glean_sl2_mat_u32;
static inline GLEAN_UNUSED GLEAN_HD uint64_t glean_mod3_u64_(uint64_t x) {
    uint64_t q = (x >> 32) + (x & UINT64_C(0xFFFFFFFF));
    q = (q >> 16) + (q & UINT64_C(0xFFFF));
    q = (q >> 8) + (q & UINT64_C(0xFF));
    q = (q >> 4) + (q & UINT64_C(0xF));
    q = (q >> 2) + (q & UINT64_C(3));
    q = (q >> 2) + (q & UINT64_C(3));
    q = (q >> 2) + (q & UINT64_C(3));
    q -= UINT64_C(3) & (UINT64_C(0) - (uint64_t)(q >= UINT64_C(3)));
    return q;
}
static inline GLEAN_UNUSED GLEAN_HD glean_sl2_mat_u64 glean_sl2_pow_u64(
    uint64_t m00, uint64_t m01, uint64_t m10, uint64_t m11,
    uint64_t md0, uint64_t md1, int64_t steps) {
    glean_sl2_mat_u64 r = { UINT64_C(1), UINT64_C(0), UINT64_C(0), UINT64_C(1), UINT64_C(0), UINT64_C(0) };
    if (steps <= 0) return r;
    uint64_t n = (uint64_t)steps;
    const uint64_t det = m00 * m11 - m01 * m10;
    if (det == UINT64_C(1)) {
        const uint64_t tr = m00 + m11;
        if (tr == UINT64_C(2)) {
            /* Parabolic Cayley-Hamilton O(1) collapse: (M - I)^2 == 0 => M^n = I + n*N, sum M^k d = n*d + (n*(n-1)/2)*N*d */
            const uint64_t n00 = m00 - UINT64_C(1), n11 = m11 - UINT64_C(1);
            const uint64_t nm1 = n - UINT64_C(1);
            const uint64_t odd_m = UINT64_C(0) - (n & UINT64_C(1));
            const uint64_t tri = (odd_m & (n * (nm1 >> 1))) | ((~odd_m) & ((n >> 1) * nm1));
            r.r00 = UINT64_C(1) + n * n00;
            r.r01 = n * m01;
            r.r10 = n * m10;
            r.r11 = UINT64_C(1) + n * n11;
            r.rd0 = n * md0 + tri * (n00 * md0 + m01 * md1);
            r.rd1 = n * md1 + tri * (m10 * md0 + n11 * md1);
            return r;
        }
        if ((md0 | md1) == UINT64_C(0)) {
            if (tr == UINT64_C(0)) n &= UINT64_C(3);
            else if (tr == UINT64_C(0) - UINT64_C(1)) n = glean_mod3_u64_(n);
            else if (tr == UINT64_C(1)) {
                const uint64_t q3 = glean_mod3_u64_(n);
                n = q3 + (UINT64_C(3) & (UINT64_C(0) - ((q3 ^ n) & UINT64_C(1))));
            }
        }
    }
    while (n > UINT64_C(0)) {
        if (n & UINT64_C(1)) {
            const uint64_t t00 = r.r00 * m00 + r.r01 * m10, t01 = r.r00 * m01 + r.r01 * m11;
            const uint64_t t10 = r.r10 * m00 + r.r11 * m10, t11 = r.r10 * m01 + r.r11 * m11;
            const uint64_t td0 = r.r00 * md0 + r.r01 * md1 + r.rd0, td1 = r.r10 * md0 + r.r11 * md1 + r.rd1;
            r.r00 = t00; r.r01 = t01; r.r10 = t10; r.r11 = t11; r.rd0 = td0; r.rd1 = td1;
        }
        n >>= 1;
        if (n == UINT64_C(0)) break;
        const uint64_t n00 = m00 * m00 + m01 * m10, n01 = m00 * m01 + m01 * m11;
        const uint64_t n10 = m10 * m00 + m11 * m10, n11 = m10 * m01 + m11 * m11;
        const uint64_t nd0 = m00 * md0 + m01 * md1 + md0, nd1 = m10 * md0 + m11 * md1 + md1;
        m00 = n00; m01 = n01; m10 = n10; m11 = n11; md0 = nd0; md1 = nd1;
    }
    return r;
}
static inline GLEAN_UNUSED GLEAN_HD void glean_sl2_jump_u64(
    uint64_t *GLEAN_RESTRICT px, uint64_t *GLEAN_RESTRICT py,
    uint64_t m00, uint64_t m01, uint64_t m10, uint64_t m11,
    uint64_t md0, uint64_t md1, int64_t steps) {
    if (steps <= 0) return;
    const glean_sl2_mat_u64 r = glean_sl2_pow_u64(m00, m01, m10, m11, md0, md1, steps);
    const uint64_t vx = *px, vy = *py;
    *px = r.r00 * vx + r.r01 * vy + r.rd0;
    *py = r.r10 * vx + r.r11 * vy + r.rd1;
}
static inline GLEAN_UNUSED GLEAN_HD glean_sl2_mat_u32 glean_sl2_pow_u32(
    uint32_t m00, uint32_t m01, uint32_t m10, uint32_t m11,
    uint32_t md0, uint32_t md1, int64_t steps) {
    glean_sl2_mat_u32 r = { UINT32_C(1), UINT32_C(0), UINT32_C(0), UINT32_C(1), UINT32_C(0), UINT32_C(0) };
    if (steps <= 0) return r;
    uint64_t n = (uint64_t)steps;
    const uint32_t det = m00 * m11 - m01 * m10;
    if (det == UINT32_C(1)) {
        const uint32_t tr = m00 + m11;
        if (tr == UINT32_C(2)) {
            const uint32_t n00 = m00 - UINT32_C(1), n11 = m11 - UINT32_C(1);
            const uint64_t nm1 = n - UINT64_C(1);
            const uint64_t odd_m = UINT64_C(0) - (n & UINT64_C(1));
            const uint32_t nu = (uint32_t)n;
            const uint32_t tri = (uint32_t)((odd_m & (n * (nm1 >> 1))) | ((~odd_m) & ((n >> 1) * nm1)));
            r.r00 = UINT32_C(1) + nu * n00;
            r.r01 = nu * m01;
            r.r10 = nu * m10;
            r.r11 = UINT32_C(1) + nu * n11;
            r.rd0 = nu * md0 + tri * (n00 * md0 + m01 * md1);
            r.rd1 = nu * md1 + tri * (m10 * md0 + n11 * md1);
            return r;
        }
        if ((md0 | md1) == UINT32_C(0)) {
            if (tr == UINT32_C(0)) n &= UINT64_C(3);
            else if (tr == UINT32_C(0) - UINT32_C(1)) n = glean_mod3_u64_(n);
            else if (tr == UINT32_C(1)) {
                const uint64_t q3 = glean_mod3_u64_(n);
                n = q3 + (UINT64_C(3) & (UINT64_C(0) - ((q3 ^ n) & UINT64_C(1))));
            }
        }
    }
    while (n > UINT64_C(0)) {
        if (n & UINT64_C(1)) {
            const uint32_t t00 = r.r00 * m00 + r.r01 * m10, t01 = r.r00 * m01 + r.r01 * m11;
            const uint32_t t10 = r.r10 * m00 + r.r11 * m10, t11 = r.r10 * m01 + r.r11 * m11;
            const uint32_t td0 = r.r00 * md0 + r.r01 * md1 + r.rd0, td1 = r.r10 * md0 + r.r11 * md1 + r.rd1;
            r.r00 = t00; r.r01 = t01; r.r10 = t10; r.r11 = t11; r.rd0 = td0; r.rd1 = td1;
        }
        n >>= 1;
        if (n == UINT64_C(0)) break;
        const uint32_t n00 = m00 * m00 + m01 * m10, n01 = m00 * m01 + m01 * m11;
        const uint32_t n10 = m10 * m00 + m11 * m10, n11 = m10 * m01 + m11 * m11;
        const uint32_t nd0 = m00 * md0 + m01 * md1 + md0, nd1 = m10 * md0 + m11 * md1 + md1;
        m00 = n00; m01 = n01; m10 = n10; m11 = n11; md0 = nd0; md1 = nd1;
    }
    return r;
}
static inline GLEAN_UNUSED GLEAN_HD void glean_sl2_jump_u32(
    uint32_t *GLEAN_RESTRICT px, uint32_t *GLEAN_RESTRICT py,
    uint32_t m00, uint32_t m01, uint32_t m10, uint32_t m11,
    uint32_t md0, uint32_t md1, int64_t steps) {
    if (steps <= 0) return;
    const glean_sl2_mat_u32 r = glean_sl2_pow_u32(m00, m01, m10, m11, md0, md1, steps);
    const uint32_t vx = *px, vy = *py;
    *px = r.r00 * vx + r.r01 * vy + r.rd0;
    *py = r.r10 * vx + r.r11 * vy + r.rd1;
}
#endif
"

def headEnd : String := ""
def head : String := headBase ++ headRingMod ++ headCt ++ headFixedQ ++ headIeeeFloat ++ headWhole64 ++ headTrade ++ headBarrett ++ headBitOps ++ headLop3 ++ headCudaVec ++ headCudaGraph ++ headKoopman ++ headEnd

/-! ### why a step is refused -/

def meets (l m : List String) : Option String := l.find? m.contains
/-- what a part of a step does to what the look above it was handed -/
def St.stirs (D : Decl) (f : String) (R : List String) : St → Option String
  | .skip => none
  | .act _ a _ _ => one a | .swap a _ b _ | .trade a _ _ b _ _ => (one a).orElse fun _ => one b
  | .seq s t => (s.stirs D f R).orElse fun _ => t.stirs D f R | .when _ s | .lend _ _ s => s.stirs D f R
  | .let x _ s | .each _ x _ s => (s.stirs D f R).orElse fun _ => (R.find? fun b => (D.names b).contains x).map fun b => s!"{x} is named again under {f}, and the clock of {b} goes by the first {x}"
  | .once _ a _ _ s => (s.stirs D f R).orElse fun _ => clock a
  | .given _ _ _ ts s => (s.stirs D f R).orElse fun _ => (R.find? fun b => !apart (D.sees b) ts).map fun b => s!"the clock of {b} goes by a table that is made again under {f}"
where
  clock (a : String) : Option String := (R.find? fun b => (D.reads b).contains a).map fun b => s!"{f} is handed {b}, whose clock goes by {a}, and its part of the step changes {a}"
  one (a : String) : Option String := if R.contains a then some s!"{f} is handed {a}, and its part of the step changes {a}: on the way back it would see another world" else clock a
def St.loses (p : Place) : St → Option String
  | .skip => none
  | .act o a i e =>
      let r := p.decl.reg a; let line := r.change o (fill r.place r.index (cs p [] [] false i)) (e.c p [] [] false)
      if !(o.may r.ring) then some s!"{line}  {a} is not held in whole bits, so its bits can not be flipped"
      else if (readss i).contains a || !e.clear a i then some s!"{line}  {a} is changed by what {a} itself says, and nothing could bring it back"
      else none
  | .swap a i b j =>
      if (p.decl.reg a).ring ≠ (p.decl.reg b).ring then some s!"{a} and {b} do not hold the same numbers, so they can not change places"
      else if let some x := meets [a, b] (readss i ++ readss j) then some s!"where {a} and {b} stand is found by reading {x}, and the way back could not find them" else none
  | .trade a i m b j n =>
      if a == b then some s!"{a} can not trade with itself"
      else if let some x := meets [a, b] (readss i ++ readss j ++ m.reads ++ n.reads) then some s!"{a} and {b} trade by what {x} says, and {x} is one of them" else none
  | .seq s t => (s.loses p).orElse fun _ => t.loses p | .lend _ _ s => s.loses p
  | .when c s => (s.loses p).orElse fun _ => (meets s.writes c.reads).map fun x => s!"when {c.c p []}: {x} is changed inside, so the way back could not tell whether it was so"
  | .let x e s => (s.loses p).orElse fun _ => (meets s.writes e.reads).map fun y => s!"let {x} = {e.c p []}: {y} is changed inside, so the way back would find another {x}"
  | .each _ x n s => (s.loses p).orElse fun _ => (meets s.writes n.reads).map fun y => s!"each {x} < {n.c p []}: {y} is changed inside, so the way back would not know how many"
  | .once _ a i _ s => (s.loses p).orElse fun _ =>
      if !p.decl.clocked a then some s!"{a} has no clock, so it can not be struck"
      else if s.writes.contains a then some s!"{a} is struck and then changed"
      else if (readss i ++ p.decl.reads a).contains a then some s!"the clock of {a} reads {a}"
      else (meets s.writes (readss i ++ p.decl.reads a)).map fun y => s!"{y} is changed after {a} is struck by it, so the way back would not find the moment"
  | .given f l R ts s => (s.loses p).orElse fun _ =>
      if let some y := meets s.writes (readss l) then some s!"{f} is asked with {y}, which is changed before it is asked again"
      else if let some y := s.stirs p.decl f R then some y
      else if !(R.all fun b => apart (p.decl.sees b) ts) then some s!"a clock of what {f} is handed reads a table {f} makes" else none

def St.losesIn (p : Place) (s : St) : Option String :=
  (s.loses p).orElse fun _ =>
    (meets s.writes p.sharedNames).map fun a => s!"{a} is shared: an immutable N4 slab may be read but never written"

/-! ### a closed world -/

mutual
def Ex.calls : Ex → List String | .num _ | .var _ => [] | .at _ i => callss i | .seen f i => f :: callss i
def callss : List Ex → List String | [] => [] | e :: l => e.calls ++ callss l
end
def St.exs : St → List Ex
  | .skip => [] | .act _ _ i e => e :: i | .swap _ i _ j => i ++ j | .trade _ i m _ j n => m :: n :: i ++ j
  | .seq s t => s.exs ++ t.exs | .when c s => c :: s.exs | .let _ e s => e :: s.exs | .each _ _ n s => n :: s.exs
  | .once _ _ i c s => c :: i ++ s.exs | .given _ l _ _ s => l ++ s.exs | .lend _ _ s => s.exs
def St.asked : St → List String
  | .given f _ _ _ s => f :: s.asked | .seq s t => s.asked ++ t.asked
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .lend _ _ s => s.asked | _ => []
def written (p : Place) (f : String) : Bool := ops.contains f || ["-", "!", "~", "?"].contains f || p.fns.any (·.name == f) || p.tables.any (·.name == f) || exact.any (·.1 == f)
/-- how many times a step crosses a date on its rungs: one rung for every one the date is written with -/
def St.rungs : St → Nat
  | .each _ j (.num 63) (.when (.seen "&" [.seen ">>" [_, .var k], .num 1]) s) => (if j == k then 1 else 0) + s.rungs
  | .seq s t => s.rungs + t.rungs
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.rungs
  | _ => 0
/-- the borrowings in a step: what is borrowed, and the step that has the use of it -/
def St.lends : St → List (String × St)
  | .lend a _ s => (a, s) :: s.lends | .seq s t => s.lends ++ t.lends
  | .when _ s | .let _ _ s | .each _ _ _ s | .once _ _ _ _ s | .given _ _ _ _ s => s.lends | _ => []
/-- what a step calls that glean did not print -/
def Place.asks (p : Place) (s : St) : List String :=
  ((callss s.exs ++ callss (p.regs.filterMap fun (r, _) => r.clock.map (·.2)) ++ callss (p.fns.map (·.body))).filter (!written p ·)).eraseDups
/-- a byte of a closed world that would be no register's: a register that does not begin where its places can stand, or an end
that the widest place does not reach. registers are laid in the order they are written, and nothing is put between them -/
def Place.gap (p : Place) : Option String :=
  let rec go : List ((Reg × List String) × List Int) → Nat → Nat → Option String
    | [], here, most => if most != 0 && here % most != 0 then some s!"at the end of {p.name}" else none
    | ((r, n), c) :: l, here, most =>
      if n == [] then go l here most
      else if here % r.octets != 0 then some s!"before {r.name}"
      else go l (here + r.octets * (c.foldl (· * ·) 1).toNat) (max most r.octets)
  go (p.regs.zip p.counts) 0 0
private def parseExtentStr (s : String) : Int :=
  let clean := String.ofList (s.toList.filter fun c => c != ' ' && c != '\t' && c != '\n' && c != '\r')
  (clean.toInt?).getD 0

/-- check alignment and tail padding of immutable `shared` N4 slab structs (`every byte is a shared register's`). -/
def Place.sharedGap (p : Place) : Option String :=
  let rec go : Layout → Nat → Nat → Option String
    | [], here, most => if most != 0 && here % most != 0 then some s!"at the end of {p.name}_shared" else none
    | (r, n) :: l, here, most =>
      if n == [] then go l here most
      else if here % r.octets != 0 then some s!"before shared {r.name}"
      else
        let cells := (n.foldl (fun acc s => acc * parseExtentStr s) 1).toNat
        go l (here + r.octets * cells) (max most r.octets)
  go p.shared 0 0

/-- why a world is not what it says it is -/
def Place.wrong (p : Place) : Option String :=
  if p.nested && (!p.closed || !cursorFits p.regs) then
    some s!"{p.name} needs a closed cursor of 1 to 4096 bytes with one or two places per register, and one address for a register of the nest"
  else if p.nested && !p.shared.isEmpty then
    some s!"{p.name} is nested: nested worlds cannot declare or inherit shared slabs"
  else match p.fns.find? (·.body.reads ≠ []) with
  | some f => some s!"{f.name} reads a register. a fn is worked out from numbers alone"
  | none =>
    match p.shared.find? (fun (r, n) => n = [] || r.clock.isSome) with
    | some (r, _) => some s!"{r.name} is shared: it must give its sizes and have no clock"
    | none =>
      match meets (p.regs.map (·.1.name)) p.sharedNames with
      | some a => some s!"{a} is named in both registers and shared"
      | none =>
        if !p.closed then none
        else if !p.tables.isEmpty || !p.looks.isEmpty then some s!"{p.name} is closed: it has no tables and no looks. what a look found is a law, done and undone"
        else match p.regs.find? (fun (r, n) => n = [] && !p.lent.contains r.name && !p.nests.contains r.name) with
          | some (r, _) => some s!"{p.name} is closed: {r.name} is laid here, with how many of it there are, or it is lent"
          | none => ((((callss (p.fns.map (·.body))).filter (!written p ·)).head?).map fun f => s!"{p.name} is closed, and {f} is not written in glean. say it under fns").orElse fun _ =>
              (p.gap.map fun where_ => s!"there is a gap {where_}. every byte of a world is a register's").orElse fun _ =>
              p.sharedGap.map fun where_ => s!"there is a gap {where_}. every byte of a shared slab is a shared register's"
mutual
/-- a wire asked for past the places that were borrowed -/
def Ex.past (B : List (String × Nat)) : Ex → Option String
  | .num _ | .var _ => none
  | .at a i => (match B.lookup a, i with | some n, [.num k] => if k < 0 || k ≥ n then some s!"{a}[{k}] is past the {n} that were borrowed" else none | _, _ => none).orElse fun _ => pasts B i
  | .seen _ i => pasts B i
def pasts (B : List (String × Nat)) : List Ex → Option String | [] => none | e :: l => (e.past B).orElse fun _ => pasts B l
end
/-- the wires a step touches while they are not borrowed, and the wires it asks for past what was borrowed -/
def St.loose (L : List String) (B : List (String × Nat)) : St → Option String
  | .skip => none
  | .act _ a i e => (bare (a :: readss i ++ e.reads)).orElse fun _ => pasts B (.at a i :: [e])
  | .swap a i b j => (bare (a :: b :: readss i ++ readss j)).orElse fun _ => pasts B [.at a i, .at b j]
  | .trade a i m b j n => (bare (a :: b :: readss i ++ readss j ++ m.reads ++ n.reads)).orElse fun _ => pasts B [.at a i, .at b j, m, n]
  | .seq s t => (s.loose L B).orElse fun _ => t.loose L B
  | .when c s => (bare c.reads).orElse fun _ => (c.past B).orElse fun _ => s.loose L B
  | .let _ e s => (bare e.reads).orElse fun _ => (e.past B).orElse fun _ => s.loose L B
  | .each _ _ n s => (bare n.reads).orElse fun _ => (n.past B).orElse fun _ => s.loose L B
  | .once _ a i c s => (bare (a :: readss i ++ c.reads)).orElse fun _ => (pasts B (.at a i :: [c])).orElse fun _ => s.loose L B
  | .given _ l _ _ s => (bare (readss l)).orElse fun _ => (pasts B l).orElse fun _ => s.loose L B
  | .lend a n s => s.loose (L.filter (· != a)) ((a, n) :: B)
where
  bare (l : List String) : Option String := (l.find? L.contains).map fun a => s!"{a} is lent: it is nothing before and nothing after, and here it is used without being borrowed"
/-- why a law is not of a closed world -/
def Place.shut (p : Place) (s : St) (named : Bool) : Option String :=
  if !p.closed then none
  else if p.nested && !s.lends.isEmpty then some s!"{p.name} is nested. use a scalar or child pair in its cursor for temporary work"
  else if !named then some s!"{p.name} is closed: a law of it names what it is given, as  law name(a, b) of {p.name}"
  else match s.asked.head? with
    | some f => some s!"{p.name} is closed, and {f} is a look. write what it finds as a law, do it and undo it"
    | none => ((p.asks s).head?.map fun f => s!"{p.name} is closed, and {f} is not written in glean. say it under fns").orElse fun _ => s.loose p.lent []

/-! ### how it is written -/

declare_syntax_cat gex
declare_syntax_cat gst (behavior := both)
declare_syntax_cat gty
syntax num : gex
syntax ident : gex
syntax ident noWs "[" gex,* "]" : gex
syntax ident noWs "(" gex,* ")" : gex
syntax "(" gex ")" : gex
syntax:75 "-" gex:75 : gex
syntax:75 "!" gex:75 : gex
syntax:75 "~" gex:75 : gex
syntax:70 gex:70 " * " gex:71 : gex
syntax:70 gex:70 " / " gex:71 : gex
syntax:70 gex:70 " % " gex:71 : gex
syntax:65 gex:65 " + " gex:66 : gex
syntax:65 gex:65 " - " gex:66 : gex
syntax:60 gex:60 " << " gex:61 : gex
syntax:60 gex:60 " >> " gex:61 : gex
syntax:50 gex:51 " < " gex:51 : gex
syntax:50 gex:51 " <= " gex:51 : gex
syntax:50 gex:51 " > " gex:51 : gex
syntax:50 gex:51 " >= " gex:51 : gex
syntax:50 gex:51 " == " gex:51 : gex
syntax:50 gex:51 " != " gex:51 : gex
syntax:46 gex:46 " & " gex:47 : gex
syntax:44 gex:44 " ^ " gex:45 : gex
syntax:42 gex:42 " | " gex:43 : gex
syntax:35 gex:36 " && " gex:35 : gex
syntax:30 gex:31 " || " gex:30 : gex
syntax:20 gex:21 " ? " gex:20 " : " gex:20 : gex

syntax "{" gst* "}" : gst
syntax ident noWs "[" gex,* "]" " += " gex : gst
syntax ident noWs "[" gex,* "]" " -= " gex : gst
syntax ident noWs "[" gex,* "]" " ^= " gex : gst
syntax &"turn " ident noWs "[" gex,* "]" : gst
syntax ident noWs "[" gex,* "]" " <-> " ident noWs "[" gex,* "]" : gst
syntax &"trade " ident noWs "[" gex,* "]" &" by " gex ", " ident noWs "[" gex,* "]" &" by " gex : gst
syntax &"when " gex gst : gst
syntax "let " ident " = " gex : gst
syntax &"each " ident " < " gex:51 gst : gst
syntax &"once " ident noWs "[" gex,* "]" &" when " gex gst : gst
syntax "with " ident noWs "(" gex,* ")" gst : gst
syntax "do " ident (" where " (ident " = " ident),+)? : gst
syntax &"rungs " ident &" of " gex gst : gst
syntax &"undo " ident (" where " (ident " = " ident),+)? : gst
syntax &"borrow " ident noWs "[" num "]" gst : gst
syntax "ex!" gex : term
syntax "st!" ident gst : term
open Lean in
macro_rules
  | `(ex! $n:num) => `(Ex.num $n)
  | `(ex! $x:ident) => `(Ex.var $(quote (toString x.getId)))
  | `(ex! $a:ident[$i,*]) => `(Ex.at $(quote (toString a.getId)) [$[ex! $i],*])
  | `(ex! $a:ident($i,*)) => `(Ex.seen $(quote (toString a.getId)) [$[ex! $i],*])
  | `(ex! ($a)) => `(ex! $a)
  | `(ex! -$a) => `(Ex.seen "-" [ex! $a]) | `(ex! !$a) => `(Ex.seen "!" [ex! $a]) | `(ex! ~$a) => `(Ex.seen "~" [ex! $a])
  | `(ex! $a * $b) => `(Ex.seen "*" [ex! $a, ex! $b]) | `(ex! $a / $b) => `(Ex.seen "/" [ex! $a, ex! $b]) | `(ex! $a % $b) => `(Ex.seen "%" [ex! $a, ex! $b])
  | `(ex! $a + $b) => `(Ex.seen "+" [ex! $a, ex! $b]) | `(ex! $a - $b) => `(Ex.seen "-" [ex! $a, ex! $b])
  | `(ex! $a << $b) => `(Ex.seen "<<" [ex! $a, ex! $b]) | `(ex! $a >> $b) => `(Ex.seen ">>" [ex! $a, ex! $b])
  | `(ex! $a < $b) => `(Ex.seen "<" [ex! $a, ex! $b]) | `(ex! $a <= $b) => `(Ex.seen "<=" [ex! $a, ex! $b])
  | `(ex! $a > $b) => `(Ex.seen ">" [ex! $a, ex! $b]) | `(ex! $a >= $b) => `(Ex.seen ">=" [ex! $a, ex! $b])
  | `(ex! $a == $b) => `(Ex.seen "==" [ex! $a, ex! $b]) | `(ex! $a != $b) => `(Ex.seen "!=" [ex! $a, ex! $b])
  | `(ex! $a & $b) => `(Ex.seen "&" [ex! $a, ex! $b]) | `(ex! $a ^ $b) => `(Ex.seen "^" [ex! $a, ex! $b]) | `(ex! $a | $b) => `(Ex.seen "|" [ex! $a, ex! $b])
  | `(ex! $a && $b) => `(Ex.seen "&&" [ex! $a, ex! $b]) | `(ex! $a || $b) => `(Ex.seen "||" [ex! $a, ex! $b])
  | `(ex! $c ? $a : $b) => `(Ex.seen "?" [ex! $c, ex! $a, ex! $b])
open Lean in
macro_rules
  | `(st! $p { $s* }) => do
      let mut o ← `(St.skip)
      for q in s.reverse do
        match q with
        | `(gst| let $x = $e) => o ← `(St.let $(quote (toString x.getId)) (ex! $e) $o)
        | _ => o ← `(St.seq (st! $p $q) $o)
      pure o
  | `(st! $_p $a:ident[$i,*] += $e) => `(St.act .add $(quote (toString a.getId)) [$[ex! $i],*] (ex! $e))
  | `(st! $_p $a:ident[$i,*] -= $e) => `(St.act .sub $(quote (toString a.getId)) [$[ex! $i],*] (ex! $e))
  | `(st! $_p $a:ident[$i,*] ^= $e) => `(St.act .flip $(quote (toString a.getId)) [$[ex! $i],*] (ex! $e))
  | `(st! $_p turn $a:ident[$i,*]) => `(St.act .turn $(quote (toString a.getId)) [$[ex! $i],*] (.num 0))
  | `(st! $_p $a:ident[$i,*] <-> $b:ident[$j,*]) => `(St.swap $(quote (toString a.getId)) [$[ex! $i],*] $(quote (toString b.getId)) [$[ex! $j],*])
  | `(st! $_p trade $a:ident[$i,*] by $m, $b:ident[$j,*] by $n) => `(St.trade $(quote (toString a.getId)) [$[ex! $i],*] (ex! $m) $(quote (toString b.getId)) [$[ex! $j],*] (ex! $n))
  | `(st! $p when $c $s) => `(St.when (ex! $c) (st! $p $s))
  | `(st! $p each $x < $n $s) => `(St.each true $(quote (toString x.getId)) (ex! $n) (st! $p $s))
  | `(st! $p once $a:ident[$i,*] when $c $s) => `(St.once true $(quote (toString a.getId)) [$[ex! $i],*] (ex! $c) (st! $p $s))
  | `(st! $p with $f($i,*) $s) => `(St.with $p $(quote (toString f.getId)) [$[ex! $i],*] (st! $p $s))
  | `(st! $p rungs $j:ident of $n $s) => `(St.each true $(quote (toString j.getId)) (Ex.num 63) (St.when (Ex.seen "&" [Ex.seen ">>" [(ex! $n), Ex.var $(quote (toString j.getId))], Ex.num 1]) (st! $p $s)))
  | `(st! $_p do $q) => `($q)
  | `(st! $_p do $q where $[$a = $b],*) => do
      let l : Array (TSyntax `term) ← (a.zip b).mapM fun (x, y) => `(($(quote (toString x.getId)), $(quote (toString y.getId))))
      `(St.named (fun x => (List.lookup x [$l,*]).getD x) $q)
  | `(st! $p undo $q $[where $[$a = $b],*]?) => match a, b with
    | some a, some b => `(St.back (st! $p do $q where $[$a = $b],*))
    | _, _ => `(St.back $q)
  | `(st! $p borrow $a[$n] $s) => `(St.lend $(quote (toString a.getId)) $n (st! $p $s))

syntax gsize := ident (" < " gex:51)?
syntax gclock := &" struck" &" at " gex &" from " "-"? num
syntax greg := atomic(ident noWs "[") gsize,* "]" " : " gty (&" is " str)? (&" lent")? (gclock)?
syntax gtable := atomic(ident noWs "(") ident,* ")" &" is " str (&" all " str)?
syntax glook := atomic(ident noWs "(") ident,* ")" &" is " str (&" of " ident,+)? &" makes " ident,+
syntax gfn := atomic(ident noWs "(") ident,* ")" " = " gex
syntax ident : gty
syntax "-"? num "..<" "-"? num (&" as " ident)? : gty
/-- re-normalize inherited 2D register access strings (`w->a[$y][$x]` <-> `w->a[$x][$y]`)
    when a child world changes `soa` mode relative to its `extends` base world. -/
def adjustInheritedSoa (pfx : String) (childSoa : Bool) (regs : Layout) : Layout :=
  regs.map fun (r, szs) =>
    match r.index with
    | [d0, d1] =>
        let rowMaj := s!"{pfx}{r.name}[${d0}][${d1}]"
        let colMaj := s!"{pfx}{r.name}[${d1}][${d0}]"
        if childSoa && r.place == rowMaj then ({ r with place := colMaj }, szs)
        else if !childSoa && r.place == colMaj then ({ r with place := rowMaj }, szs)
        else (r, szs)
    | _ => (r, szs)

syntax (docComment)? "world " ident (&" closed")? (&" nested")? (&" soa")? (&" extends " ident)? " where" &" registers" (ppLine colGt greg)* (&" shared" (ppLine colGt greg)*)? (&" fns" (ppLine colGt gfn)*)? (&" tables" (ppLine colGt gtable)*)? (&" looks" (ppLine colGt glook)*)? : command
syntax (docComment)? "law " ident " of " ident str gst : command
syntax (docComment)? "law " ident noWs "(" ident,* ")" " of " ident gst : command

instance : Lean.Quote Int where
  quote | .ofNat n => Lean.Syntax.mkCApp ``Int.ofNat #[Lean.quote n] | .negSucc n => Lean.Syntax.mkCApp ``Int.negSucc #[Lean.quote n]
open Lean Elab Command Term Meta in
elab_rules : command
  | `($[$_:docComment]? world $w:ident $[closed%$cl]? $[nested%$nw]? $[soa%$so]? $[extends $base:ident]? where registers $[$rs:greg]* $[shared $[$shs:greg]*]? $[fns $[$fs:gfn]*]? $[tables $[$ts:gtable]*]? $[looks $[$ls:glook]*]?) => do
    let str (x : Ident) : TSyntax `term := quote (toString x.getId)
    if nw.isSome && cl.isSome then throwErrorAt w "nested already closes the world. write world name nested where"
    let mut regs : Array (TSyntax `term) := #[]
    let mut counts : Array (TSyntax `term) := #[]
    for r in rs do
      let `(greg| $a:ident[$is:gsize,*] : $ty:gty $[is $pl:str]? $[lent%$ln]? $[$ck:gclock]?) := r | throwErrorAt r "a register is written  name[places] : numbers"
      if nw.isSome then
        if pl.isSome || ln.isSome then
          throwErrorAt w s!"{a.getId} belongs to the nested cursor. declare it here as a scalar or child pair"
        unless is.getElems.size == 1 do
          throwErrorAt w s!"{a.getId} needs one index in a nested cursor"
        unless (← match ty with
          | `(gty| $_t:ident) => pure true
          | _ => pure false) do
          throwErrorAt w s!"{a.getId} needs a fixed machine type in a nested cursor"
      let mut names : Array (TSyntax `term) := #[]; let mut sizes : Array (TSyntax `term) := #[]; let mut many : Array (TSyntax `term) := #[]; let mut plain := ""; let mut ofNest := false; let mut one := ""
      let mut dimNames : List String := []
      for i in is.getElems do
        let `(gsize| $x:ident $[< $n:gex]?) := i | throwErrorAt i "a place is a name, or a name and how many there are"
        if nw.isSome then
          let why := s!"{a.getId} needs the literal extent 1 or 2 in a nested cursor"
          match n with
          | none => ofNest := true
          | some extent =>
            let `(gex| $size:num) := extent | throwErrorAt w why
            unless size.getNat == 1 || size.getNat == 2 do throwErrorAt w why
        names := names.push (str x); dimNames := dimNames ++ [toString x.getId]; one := s!"${x.getId}"
        if let some n := n then
          sizes := sizes.push (← `(Ex.c ⟨"", [], [], [], [], false, false, [], false, []⟩ [] [] false (ex! $n)))
          many := many.push (← `(Ex.count (ex! $n)))
      let useSoa := so.isSome && dimNames.length == 2 && pl.isNone && ln.isNone && nw.isNone
      let ordDims := if useSoa then dimNames.reverse else dimNames
      plain := String.join (ordDims.map fun nm => s!"[${nm}]")
      let (ring, type) ← match ty with
        | `(gty| $t:ident) => match machine (toString t.getId) with
          | some (g, c) => pure (← `(Ring.mk $(quote g.lo) $(quote g.m)), c)
          | none => throwErrorAt t "the numbers are i8 i16 i32 i64 u8 u16 u32 u64, or lo ..< hi"
        | `(gty| $[-%$neg]? $a:num ..< $[-%$negB]? $b:num $[as $t]?) =>
          let lo : Int := if neg.isSome then - a.getNat else a.getNat
          let hi : Int := if negB.isSome then - b.getNat else b.getNat
          let m : Int := hi - lo
          let c := (t.bind fun t => (machine (toString t.getId)).map (·.2)).getD (if m ≤ 2 ^ 30 then "int32_t" else "int64_t")
          pure (← `(Ring.mk $(quote lo) $(quote m)), c)
        | _ => throwErrorAt ty "the numbers are i8 i16 i32 i64 u8 u16 u32 u64, or lo ..< hi"
      let clock ← match ck with
        | some c => match c with
          | `(gclock| struck at $e:gex from $[-%$neg]? $z:num) => let z : Int := if neg.isSome then - z.getNat else z.getNat; `(some ($(quote z), ex! $e))
          | _ => throwErrorAt c "a stamp is written  struck at CLOCK from NUMBER"
        | none => `(none)
      if ln.isSome && (pl.isSome || sizes.size > 0 || names.size != 1) then throwErrorAt w s!"{a.getId} is lent: it is written  name[k] : numbers lent  and is laid where it is borrowed"
      let place : TSyntax `term := match pl with
        | some p => ⟨p.raw⟩
        | none => if ofNest then quote s!"(*glean_nest_put(w, UINT64_C({nestName (toString a.getId)}), (uint64_t)({one})))" else quote ((if ln.isSome then s!"{a.getId}" else s!"w->{a.getId}") ++ plain)
      let own : TSyntax `term ← if pl.isSome || ln.isSome then `([]) else `([$sizes,*])
      regs := regs.push (← `((Reg.mk $(str a) $ring [$names,*] $clock $(quote type) $place, $own)))
      counts := counts.push (← if pl.isSome || ln.isSome then `([]) else `([$many,*]))
    let mut shRegs : Array (TSyntax `term) := #[]
    for r in shs.getD #[] do
      if nw.isSome then throwErrorAt r "nested worlds cannot declare shared slabs"
      let `(greg| $a:ident[$is:gsize,*] : $ty:gty $[is $pl:str]? $[lent%$ln]? $[$ck:gclock]?) := r | throwErrorAt r "a shared slab is written  name[places] : numbers"
      if ln.isSome || ck.isSome then throwErrorAt r s!"{a.getId} is shared: an immutable N4 slab cannot be lent or clocked"
      let mut names : Array (TSyntax `term) := #[]; let mut sizes : Array (TSyntax `term) := #[]; let mut plain := ""
      let mut dimNames : List String := []
      for i in is.getElems do
        let `(gsize| $x:ident $[< $n:gex]?) := i | throwErrorAt i "a place is a name, or a name and how many there are"
        names := names.push (str x); dimNames := dimNames ++ [toString x.getId]
        if let some n := n then
          sizes := sizes.push (← `(let e := ex! $n; if e.names.isEmpty && e.reads.isEmpty && Ex.count e > 0 then toString (Ex.count e) else Ex.c ⟨"", [], [], [], [], false, false, [], false, []⟩ [] [] false e))
      let useSoa := so.isSome && dimNames.length == 2 && pl.isNone
      let ordDims := if useSoa then dimNames.reverse else dimNames
      plain := String.join (ordDims.map fun nm => s!"[${nm}]")
      let (ring, type) ← match ty with
        | `(gty| $t:ident) => match machine (toString t.getId) with
          | some (g, c) => pure (← `(Ring.mk $(quote g.lo) $(quote g.m)), c)
          | none => throwErrorAt t "the numbers are i8 i16 i32 i64 u8 u16 u32 u64, or lo ..< hi"
        | `(gty| $[-%$neg]? $a:num ..< $[-%$negB]? $b:num $[as $t]?) =>
          let lo : Int := if neg.isSome then - a.getNat else a.getNat
          let hi : Int := if negB.isSome then - b.getNat else b.getNat
          let m : Int := hi - lo
          let c := (t.bind fun t => (machine (toString t.getId)).map (·.2)).getD (if m ≤ 2 ^ 30 then "int32_t" else "int64_t")
          pure (← `(Ring.mk $(quote lo) $(quote m)), c)
        | _ => throwErrorAt ty "the numbers are i8 i16 i32 i64 u8 u16 u32 u64, or lo ..< hi"
      let place : TSyntax `term := match pl with | some p => ⟨p.raw⟩ | none => quote (s!"sh->{a.getId}" ++ plain)
      shRegs := shRegs.push (← `((Reg.mk $(str a) $ring [$names,*] none $(quote type) $place, [$sizes,*])))
    let mut tabs : Array (TSyntax `term) := #[]
    for t in ts.getD #[] do
      let `(gtable| $a:ident($is:ident,*) is $pl:str $[all $all:str]?) := t | throwErrorAt t "a table is written  name(places) is \"place in c\""
      tabs := tabs.push (← `(Table.mk $(str a) [$(is.getElems.map str),*] $pl $(match all with | some x => (⟨x.raw⟩ : TSyntax `term) | none => quote "")))
    let mut looks : Array (TSyntax `term) := #[]
    for l in ls.getD #[] do
      let `(glook| $a:ident($is:ident,*) is $call:str $[of $rd:ident,*]? makes $mk:ident,*) := l | throwErrorAt l "a look is written  name(arguments) is \"call in c\" of registers makes tables"
      looks := looks.push (← `(Look.mk $(str a) [$(is.getElems.map str),*] $call [$((rd.map (·.getElems)).getD #[] |>.map str),*] [$(mk.getElems.map str),*]))
    let mut fns : Array (TSyntax `term) := #[]
    for f in fs.getD #[] do
      let `(gfn| $a:ident($is:ident,*) = $e:gex) := f | throwErrorAt f "a fn is written  name(what it is given) = what it is worth"
      fns := fns.push (← `(Fn.mk $(str a) [$(is.getElems.map str),*] (ex! $e)))
    match base with
    | some b =>
        elabCommand (← `(def $w : Place := ⟨$(str w), adjustInheritedSoa "w->" $(quote so.isSome) ($b).regs ++ [$regs,*], ($b).tables ++ [$tabs,*], ($b).looks ++ [$looks,*], ($b).fns ++ [$fns,*], $(quote (cl.isSome || nw.isSome)), $(quote nw.isSome), ($b).counts ++ [$counts,*], $(quote so.isSome), adjustInheritedSoa "sh->" $(quote so.isSome) ($b).shared ++ [$shRegs,*]⟩))
    | none =>
        elabCommand (← `(def $w : Place := ⟨$(str w), [$regs,*], [$tabs,*], [$looks,*], [$fns,*], $(quote (cl.isSome || nw.isSome)), $(quote nw.isSome), [$counts,*], $(quote so.isSome), [$shRegs,*]⟩))
    let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
    let why ← liftTermElabM do
      let e ← Term.elabTerm (← `(Place.wrong $w)) (some ty)
      unsafe evalExpr (Option String) ty (← instantiateMVars e)
    if let some m := why then throwErrorAt w m
    if nw.isSome then
      elabCommand (← `(theorem $(mkIdentFrom w (w.getId ++ `cursor_fits)) :
        cursorFits (Place.regs $w) = true := by decide +kernel))

/-- what `law` writes under a name: the step, and its c -/
structure Law where
  name : String
  place : Place
  args : String
  step : St
  named : Bool                                         -- what it is given is named in glean
  params : List String := []                           -- and those names, in their order
def Law.print (l : Law) (emitCuda : Bool := false) (optMode : Bool := false) (cudaOcc : Bool := false) : String :=
  l.step.print l.place l.name l.args emitCuda optMode cudaOcc
def jstr (s : String) : String := "\"" ++ ((s.replace "\\" "\\\\").replace "\"" "\\\"").replace "\n" "\\n" ++ "\""
def jlist (l : List String) : String := "[" ++ ", ".intercalate l ++ "]"
def fixedQNames : List String := ["mulq", "divq", "sqrtq", "log2q", "hypq", "rootq"]
def fixedQDivNames : List String := ["divq", "sqrtq", "log2q", "hypq", "rootq"]
def ieeeNames : List String := ["addf", "subf", "mulf", "divf", "remf", "cmpf", "fmaf",
  "addd", "subd", "muld", "divd", "remd", "cmpd", "fmad", "sqrtd",
  "ftod", "dtof", "itof", "ltof", "itod", "ltod", "ftoi", "ftol", "dtoi", "dtol"]
def whole64Names : List String := ["addl", "subl", "mull", "shll", "shrl", "mulhi64", "mod_add", "mod_sub"]
def bitOpNames : List String := ["rotl32", "rotr32", "rotl64", "rotr64", "clz32", "clz64", "ctz32", "ctz64", "popc32", "popc64"]

mutual
def Ex.hasBarrettMod : Ex → Bool
  | .num _ | .var _ => false
  | .at _ i => hasBarrettMods i
  | .seen "%" [lhs, .num m] => (barrettMu m).isSome || lhs.hasBarrettMod
  | .seen _ i => hasBarrettMods i
def hasBarrettMods : List Ex → Bool
  | [] => false
  | e :: l => e.hasBarrettMod || hasBarrettMods l
end

mutual
def Ex.hasLop3 : Ex → Bool
  | .num _ | .var _ => false
  | .at _ i => hasLop3s i
  | .seen f i => (matchLop3 (.seen f i)).isSome || hasLop3s i
def hasLop3s : List Ex → Bool
  | [] => false
  | e :: l => e.hasLop3 || hasLop3s l
end

def St.hasLop3 (D : Decl) : St → Bool
  | .skip => false
  | .act o a i e =>
      let r := D.reg a
      let flipHit := o == .flip && whole r && (r.type == "uint32_t" || r.type == "int32_t") && (matchFlipLop3 e).isSome
      flipHit || e.hasLop3 || hasLop3s i
  | .swap _ i _ j => hasLop3s i || hasLop3s j
  | .trade _ i m _ j n => m.hasLop3 || n.hasLop3 || hasLop3s i || hasLop3s j
  | .seq s t => s.hasLop3 D || t.hasLop3 D
  | .when c s => c.hasLop3 || s.hasLop3 D
  | .let _ e s => e.hasLop3 || s.hasLop3 D
  | .each _ _ n s => n.hasLop3 || s.hasLop3 D
  | .once _ _ i c s => c.hasLop3 || hasLop3s i || s.hasLop3 D
  | .given _ l _ _ s => hasLop3s l || s.hasLop3 D
  | .lend _ _ s => s.hasLop3 D

def St.hasCudaBfly (D : Decl) : St → Bool
  | .each _ x _ s => !(s.bflyRegs D x).isEmpty || s.hasCudaBfly D
  | .seq s t => s.hasCudaBfly D || t.hasCudaBfly D
  | .when _ s | .let _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.hasCudaBfly D
  | _ => false

def St.hasRungs : St → Bool
  | .each _ x bound body => (St.rungsInfo x bound body).isSome || body.hasRungs
  | .seq s t => s.hasRungs || t.hasRungs
  | .when _ s | .let _ _ s | .once _ _ _ _ s | .given _ _ _ _ s | .lend _ _ s => s.hasRungs
  | _ => false

mutual
def Ex.hasCtSelect (safeFns : List String := []) : Ex → Bool
  | .num _ | .var _ => false
  | .at _ i => hasCtSelects safeFns i
  | .seen "?" [c, a, b] => (exCtSafeScalarFns safeFns a && exCtSafeScalarFns safeFns b) || c.hasCtSelect safeFns || a.hasCtSelect safeFns || b.hasCtSelect safeFns
  | .seen _ i => hasCtSelects safeFns i
def hasCtSelects (safeFns : List String := []) : List Ex → Bool
  | [] => false
  | e :: l => e.hasCtSelect safeFns || hasCtSelects safeFns l
end

/-- demand-driven minimal runtime header: emits only helper slices actually referenced by the world and its laws,
    guaranteeing 0-libm, 0-FMA, 0-import wasm32, and `--strict-ct` cleanliness for pure ARX/CT/integer worlds. -/
def headFor (p : Place) (laws : List Law) (optMode : Bool := false) (emitCuda : Bool := false) (cudaOcc : Bool := false) : String :=
  if p.name == "glean_machine" then head
  else
  let optSteps := laws.map fun l => if optMode then l.step.optimizeWith p.decl cudaOcc else l.step
  let allExs :=
    (optSteps.map St.exs).flatten ++
    (p.regs.filterMap fun (r, _) => r.clock.map (·.2)) ++
    (p.fns.map fun f => if optMode then f.body.opt else f.body)
  let allCalls := callss allExs
  let needRingMod := p.regs.any fun (r, _) => !whole r && !(bits r && (r.ring.lo == 0 || (optMode && r.ring.m > 0)))
  let needCt := optMode && hasCtSelects (placeSafeCtFns p) allExs
  let needFixedDiv := allCalls.any fixedQDivNames.contains
  let needFixedMul := needFixedDiv || allCalls.any (· == "mulq")
  let needIeee := allCalls.any ieeeNames.contains
  let needWhole64 := allCalls.any whole64Names.contains || (optMode && emitCuda && optSteps.any St.hasRungs)
  let needBitOps := allCalls.any bitOpNames.contains || (optMode && optSteps.any St.hasRungs)
  let needTrade := optSteps.any St.hasTrade
  let needRingBarrett := p.regs.any fun (r, _) => !whole r && !(bits r && r.ring.lo == 0) && (barrettMu r.ring.m).isSome
  let needBarrett := optMode && (hasBarrettMods allExs || needRingBarrett)
  let needLop3 := optMode && (hasLop3s allExs || optSteps.any (·.hasLop3 p.decl))
  let needCudaVec := (optMode || emitCuda) && (!(alignedSharedU32 p).isEmpty || (emitCuda && optSteps.any (·.hasCudaBfly p.decl)))
  let needKoopman := optSteps.any (stNeedsKoopman p)
  headBase ++ (if needRingMod then headRingMod else "") ++ (if needCt then headCt else "") ++
    (if needFixedMul then headQ32Mul else "") ++ (if needFixedDiv then headQ32Div else "") ++ (if needIeee then headIeeeFloat else "") ++
    (if needWhole64 then headWhole64 else "") ++ (if needBitOps then headBitOps else "") ++
    (if needTrade then headTrade else "") ++ (if needBarrett then headBarrett else "") ++
    (if needLop3 then headLop3 else "") ++ (if needCudaVec then headCudaVec else "") ++
    (if emitCuda then headCudaGraph else "") ++
    (if needKoopman then headKoopman else "") ++ headEnd

/-! ### wave f1: fail-closed pure-lean `SISL` L1 incremental vault verifier & IR exporter -/

private def u32le (b : ByteArray) (off : Nat) : UInt32 :=
  (b.get! off).toUInt32 |||
  ((b.get! (off + 1)).toUInt32 <<< 8) |||
  ((b.get! (off + 2)).toUInt32 <<< 16) |||
  ((b.get! (off + 3)).toUInt32 <<< 24)

private def u64le (b : ByteArray) (off : Nat) : UInt64 :=
  (u32le b off).toUInt64 ||| ((u32le b (off + 4)).toUInt64 <<< 32)

private def rotl32u (x r : UInt32) : UInt32 :=
  (x <<< r) ||| (x >>> (32 - r))

private def mix64u (x k : UInt64) : UInt64 :=
  let x1 := (x ^^^ k) * 0xbf58476d1ce4e5b9
  let x2 := (x1 ^^^ (x1 >>> 30)) * 0x94d049bb133111eb
  x2 ^^^ (x2 >>> 31)

private def carrierMac32 (w0 w1 w2 idx dom : UInt32) (k0 k1 : UInt64) : UInt32 := Id.run do
  let mut a : UInt32 := w0 ^^^ (k0 &&& 0xffffffff).toUInt32 ^^^ idx
  let mut b : UInt32 := w1 ^^^ (k0 >>> 32).toUInt32 ^^^ dom
  let mut c : UInt32 := w2 ^^^ (k1 &&& 0xffffffff).toUInt32 ^^^ 0x9e3779b9
  let mut d : UInt32 := (k1 >>> 32).toUInt32 ^^^ (idx * 0x85ebca6b)
  for _ in [:4] do
    a := a + b; d := rotl32u (d ^^^ a) 16
    c := c + d; b := rotl32u (b ^^^ c) 12
    a := a + b; d := rotl32u (d ^^^ a) 8
    c := c + d; b := rotl32u (b ^^^ c) 7
  return a ^^^ b ^^^ c ^^^ d

private def headerMac32 (magic dom ep cnt flags : UInt32) (k0 k1 dlo dhi : UInt64) : UInt32 :=
  let m0 := mix64u ((magic.toUInt64 <<< 32) ||| dom.toUInt64) k0
  let m1 := m0 ^^^ mix64u ((ep.toUInt64 <<< 32) ||| cnt.toUInt64) k1
  let m2 := m1 ^^^ mix64u dlo (k0 ^^^ 0x9e3779b97f4a7c15)
  let m3 := m2 ^^^ mix64u dhi (k1 ^^^ 0xbf58476d1ce4e5b9)
  let m4 := m3 ^^^ mix64u flags.toUInt64 (k0 ^^^ k1)
  (m4 ^^^ (m4 >>> 32)).toUInt32

/-- verify a binary `SISL` `L1` incremental sealed rule vault (`SsIncSealHeader64` + `SsIncCarrier16[N]`)
    fail-closed in pure Lean: returns `some (epoch, activeRules)` iff header MAC, every carrier MAC32,
    and the 128-bit additive slab digest all match bit-for-bit! -/
def verifyOptVault (b : ByteArray) : Option (Nat × Nat) := Id.run do
  if b.size < 64 then return none
  let magic := u32le b 0
  if magic != 0x4c534953 then return none
  let dom   := u32le b 4
  let ep    := u32le b 8
  let cnt   := u32le b 12
  let k0    := u64le b 16
  let k1    := u64le b 24
  let dlo   := u64le b 32
  let dhi   := u64le b 40
  let hmac  := u32le b 48
  let flags := u32le b 52
  let rsv   := u64le b 56
  if rsv != 0 || cnt == 0 || cnt > 1048576 || b.size != 64 + cnt.toNat * 16 then return none
  if headerMac32 magic dom ep cnt flags k0 k1 dlo dhi != hmac then return none
  let mut sumLo : UInt64 := 0
  let mut sumHi : UInt64 := 0
  let mut active : Nat := 0
  for i in [:cnt.toNat] do
    let off := 64 + i * 16
    let w0 := u32le b off
    let w1 := u32le b (off + 4)
    let w2 := u32le b (off + 8)
    let w3 := u32le b (off + 12)
    let iu := i.toUInt32
    if carrierMac32 w0 w1 w2 iu dom k0 k1 != w3 then return none
    if w0 != 0 || w1 != 0 then active := active + 1
    let p0 := (w1.toUInt64 <<< 32) ||| w0.toUInt64
    let p1 := (w3.toUInt64 <<< 32) ||| w2.toUInt64
    let tag := (dom.toUInt64 <<< 32) ||| iu.toUInt64
    let clo := mix64u (p0 ^^^ tag) (k0 ^^^ 0x243f6a8885a308d3) ^^^ mix64u p1 (k1 ^^^ 0x13198a2e03707344)
    let chi := mix64u (p1 ^^^ (tag * 0x9e3779b97f4a7c15)) (k1 ^^^ 0xa4093822299f31d0) ^^^ mix64u p0 (k0 ^^^ 0x082efa98ec4e6c89)
    sumLo := sumLo + clo
    sumHi := sumHi + chi
  if sumLo != dlo || sumHi != dhi then return none
  return some (ep.toNat, active)

/-- export compact machine-readable JSON basic-block IR for `glean-opt` GPU search. -/
def exportLawIR (p : Place) (laws : List Law) (optMode : Bool) : String :=
  let entries := laws.map fun l =>
    let st := if optMode then l.step.optimize p.decl else l.step
    s!"\{\"name\": {jstr l.name}, \"alu\": {st.aluCount}, \"mem\": {st.memCount}, \"roofline\": {jstr st.rooflineRegime}, \"indep\": {st.indepCount p.decl}, \"flat_steps\": {st.flat.length}, \"rungs\": {st.rungs}}"
  s!"\{\"world\": {jstr p.name}, \"closed\": {p.closed}, \"laws\": {jlist entries}}\n"

/-- what a world is, for whoever has to know that all of it was written here: its registers and how they are laid, its laws, and
everything it takes from c that glean did not print. in a closed world that last list is empty, and it could not be otherwise -/
def Place.seal (p : Place) (above : String) (laws : List Law) (optMode : Bool := false) (cudaOcc : Bool := false)
    (vaultInfo : Option (Nat × Nat) := none) : String :=
  let regs := p.regs.map fun (r, n) => s!"\{\"name\": {jstr r.name}, \"type\": {jstr r.type}, \"from\": {r.ring.lo}, \"numbers\": {r.ring.m}, \"laid\": {jlist (n.map jstr)}}"
  let foreign := (if above == "" then [] else [above]) ++ (p.regs.filter fun (r, n) => n = [] && !p.lent.contains r.name && !p.nests.contains r.name).map (·.1.place) ++ p.tables.map (·.place) ++ p.looks.map (·.call)
    ++ laws.filterMap (fun l => if l.named then none else some l.args) ++ ((laws.map fun l => p.asks l.step).flatten).eraseDups
  let said := laws.map fun l =>
    let st := if optMode then l.step.optimizeWith p.decl cudaOcc else l.step
    let roof := if optMode then s!", \"roofline\": {jstr st.rooflineRegime}" else ""
    s!"\{\"name\": {jstr l.name}, \"given\": {jstr l.args}, \"rungs\": {st.rungs}, \"indep\": {st.indepCount p.decl}, \"borrows\": {st.lends.length}, \"strung\": {(st.lends.filter fun (a, s) => s.strung p.decl a && s.back.strung p.decl a).length}, \"asks\": {jlist ((p.asks st).map jstr)}{roof}}"
  let layout := if p.nested then s!" \"nested\": true, \"cursor_bytes\": {cursorBytes p.regs}, \"nest\": {jlist (p.nests.map jstr)}," else ""
  let shRegs := p.shared.map fun (r, n) => s!"\{\"name\": {jstr r.name}, \"type\": {jstr r.type}, \"from\": {r.ring.lo}, \"numbers\": {r.ring.m}, \"laid\": {jlist (n.map jstr)}}"
  let shField := if shRegs.isEmpty then "" else s!",\n \"shared\": {jlist shRegs}"
  let occField := if cudaOcc then " \"cuda_occ\": true," else ""
  let vaultField := match vaultInfo with
    | some (ep, k) => s!" \"vault_verified\": true, \"vault_epoch\": {ep}, \"vault_rules\": {k},"
    | none => ""
  s!"\{\"glean\": \"0.10.1\", \"world\": {jstr p.name}, \"closed\": {p.closed},{layout}{occField}{vaultField} \"bytes\": {jstr p.bytes},\n \"registers\": {jlist regs}{shField},\n \"lent\": {jlist (p.lent.map jstr)},\n \"fns\": {jlist (p.fns.map (jstr ·.name))},\n \"laws\": {jlist said},\n \"foreign\": {jlist (foreign.map jstr)}}"
/-- a whole file of c: what stands above it, the memory, and the laws. asked for its seal, it says what it is instead.
    if `GLEAN_SEAL_OUT` is set, writes the seal there alongside printing c (or writing c to `GLEAN_OUT`).
    if `GLEAN_CUDA` is set, also emits portable sm_75/sm_86 CUDA kernels for `St.indep`-certified laws.
    if `GLEAN_CUDA_OCC` is set (or both `GLEAN_CUDA` and `GLEAN_OPT`), adds `GLEAN_CUDA_LAUNCH_BOUNDS` (`<= 40` regs `sm_86`, `<= 64` regs `sm_75`).
    if `GLEAN_OPT` is set, applies wave o1+o2 proof-carrying optimization (`St.optimize`, Barrett `%`, static trade elision).
    if `GLEAN_OPT_VAULT` is set, verifies the `SISL` `L1` incremental sealed rule vault fail-closed before emission.
    if `GLEAN_EXPORT_IR` is set, writes basic-block IR JSON for `glean-opt` RTX 3070 search. -/
def speak (above : String) (p : Place) (laws : List Law) : IO Unit := do
  if p.nested then
    if let some m := p.wrong then throw (IO.userError m)
    unless above.isEmpty do throw (IO.userError s!"{p.name} is nested. keep the C preamble empty")
    for l in laws do
      unless l.place.nested && l.place.name == p.name do
        throw (IO.userError s!"{l.name} must belong to the nested world {p.name}")
      if let some m := p.shut l.step l.named then throw (IO.userError m)
  let optMode := (← IO.getEnv "GLEAN_OPT").isSome
  let emitCuda := (← IO.getEnv "GLEAN_CUDA").isSome
  let cudaOcc := (← IO.getEnv "GLEAN_CUDA_OCC").isSome || (emitCuda && optMode)
  let mut vaultInfo : Option (Nat × Nat) := none
  if let some vp := (← IO.getEnv "GLEAN_OPT_VAULT") then
    let bytes ← IO.FS.readBinFile vp
    match verifyOptVault bytes with
    | some info => vaultInfo := some info
    | none => throw <| IO.userError s!"glean-opt vault failed SISL L1 verification (fail-closed): {vp}"
  if let some irPath := (← IO.getEnv "GLEAN_EXPORT_IR") then
    IO.FS.writeFile irPath (exportLawIR p laws optMode)
  if (← IO.getEnv "GLEAN_SEAL").isSome then
    IO.println (p.seal above laws optMode cudaOcc vaultInfo)
  else
    let bound := if p.nested then s!"GLEAN_STATIC_ASSERT(sizeof({p.name}) <= 4096, \"nested cursor exceeds 4096 bytes\");\n" else ""
    let nest := if p.nests.isEmpty then "" else "/* a register of the nest has a place at every address. it is known by its name, the cursor reaches it through these two, and whoever holds the nest says them */\n#include <stdint.h>\nuint64_t glean_nest_get(const void *cursor, uint64_t name, uint64_t at);\nuint64_t *glean_nest_put(void *cursor, uint64_t name, uint64_t at);\nvoid glean_nest_act_block8(void *cursor, uint64_t name, uint64_t block, const uint64_t src[8], int act);\n"
    let code := nest ++ headFor p laws optMode emitCuda cudaOcc ++ above ++ p.print optMode emitCuda cudaOcc ++ bound ++ String.join (laws.map (Law.print · emitCuda optMode cudaOcc))
    if let some outPath := (← IO.getEnv "GLEAN_OUT") then
      IO.FS.writeFile outPath code
    else
      IO.print code
    if let some sealPath := (← IO.getEnv "GLEAN_SEAL_OUT") then
      IO.FS.writeFile sealPath (p.seal above laws optMode cudaOcc vaultInfo ++ "\n")

/-- Multi-world `--seal` emitter (`BUG-11`): keeps single-world output 100% identical (`{...}`),
    and emits a valid RFC-8259 JSON array `[\n{...},\n{...}\n]` when `> 1` worlds are sealed. -/
def speakSeal (worlds : List Place) (laws : List Law) : IO Unit := do
  let optMode := (← IO.getEnv "GLEAN_OPT").isSome
  let emitCuda := (← IO.getEnv "GLEAN_CUDA").isSome
  let cudaOcc := (← IO.getEnv "GLEAN_CUDA_OCC").isSome || (emitCuda && optMode)
  let mut vaultInfo : Option (Nat × Nat) := none
  if let some vp := (← IO.getEnv "GLEAN_OPT_VAULT") then
    let bytes ← IO.FS.readBinFile vp
    match verifyOptVault bytes with
    | some info => vaultInfo := some info
    | none => throw <| IO.userError s!"glean-opt vault failed SISL L1 verification (fail-closed): {vp}"
  let active := worlds.filter fun p => laws.any (·.place.name == p.name)
  let mut seals : List String := []
  for p in active do
    let pLaws := laws.filter (·.place.name == p.name)
    if p.nested then
      if let some m := p.wrong then throw (IO.userError m)
      for l in pLaws do
        if let some m := p.shut l.step l.named then throw (IO.userError m)
    seals := seals ++ [p.seal "" pLaws optMode cudaOcc vaultInfo]
  let outText :=
    match seals with
    | [one] => one ++ "\n"
    | many => "[\n" ++ ",\n".intercalate many ++ "\n]\n"
  if let some sealPath := (← IO.getEnv "GLEAN_SEAL_OUT") then
    IO.FS.writeFile sealPath outText
  else
    IO.print outText

open Lean Elab Command Term Meta in
/-- a law under its name: the step, why it is refused if it is, and otherwise its theorems and its c -/
def lawCmd (n w : Ident) (args : TSyntax `term) (named : Bool) (params : Array String) (s : TSyntax `gst) : CommandElabM Unit := do
  let said := mkIdentFrom n (n.getId ++ `c)
  let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
  elabCommand (← `(def $n : St := st! $w $s))
  let why ← liftTermElabM do
    let e ← Term.elabTerm (← `(St.losesIn $w $n)) (some ty)
    unsafe evalExpr (Option String) ty (← instantiateMVars e)
  if let some m := why then throwErrorAt s "this law would lose something\n  {m}"
  let out ← liftTermElabM do
    let e ← Term.elabTerm (← `(Place.shut $w $n $(quote named))) (some ty)
    unsafe evalExpr (Option String) ty (← instantiateMVars e)
  if let some m := out then throwErrorAt s "this law is not of its world\n  {m}"
  let hasShared ← liftTermElabM do
    let bty := Lean.mkConst ``Bool
    let e ← Term.elabTerm (← `(!(Place.shared $w).isEmpty)) (some bty)
    unsafe evalExpr Bool bty (← instantiateMVars e)
  elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `loses_nothing)) : St.ok (Place.decl $w) $n = true := by decide +kernel))
  if hasShared then
    elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `keeps_shared)) : apart (St.writes $n) (Place.sharedNames $w) = true := by decide +kernel))
  elabCommand (← `(theorem $(mkIdentFrom n (n.getId ++ `returns)) (L : Looks) (r : Names) (t : Tables) (v : World) (f : (Place.decl $w).fits v) (h : St.sound (Place.decl $w) L r t $n v) :
    St.run (Place.decl $w) L r t (St.back $n) (St.run (Place.decl $w) L r t $n v) = v := returns _ L $n $(mkIdentFrom n (n.getId ++ `loses_nothing)) r t v f h))
  elabCommand (← `(def $said : Law := ⟨$(quote (toString n.getId)), $w, $args, $n, $(quote named), $(quote params.toList)⟩))
/-- a part: a step under a name, done and undone inside laws. it is checked in every law that does it -/
syntax (docComment)? "part " ident " of " ident gst : command
open Lean Elab Command in
elab_rules : command
  | `($[$_:docComment]? part $n:ident of $w:ident $s:gst) => do elabCommand (← `(def $n : St := st! $w $s))
open Lean Elab Command Term Meta in
elab_rules : command
  | `($[$_:docComment]? law $n:ident of $w:ident $args:str $s:gst) => lawCmd n w ⟨args.raw⟩ false #[] s
  | `($[$_:docComment]? law $n:ident($ps:ident,*) of $w:ident $s:gst) => do
    let hasShared ← liftTermElabM do
      let bty := Lean.mkConst ``Bool
      let e ← Term.elabTerm (← `(!(Place.shared $w).isEmpty)) (some bty)
      unsafe evalExpr Bool bty (← instantiateMVars e)
    let shArg := if hasShared then s!", const {w.getId}_shared *GLEAN_RESTRICT sh" else ""
    let wArg := s!"{w.getId} *GLEAN_RESTRICT w"
    lawCmd n w (quote (s!"{wArg}{shArg}" ++ String.join (ps.getElems.toList.map fun p => s!", int64_t {cname (toString p.getId)}"))) true (ps.getElems.map fun p => toString p.getId) s

/-! ### a journey

laws done one after another, out and then back. a journey is written forward, like a law, and no way back is written for it: the
machine that goes on it reads it from its end, and every law it did is undone, last first. a journey is given numbers and nothing
else, so whatever it moves is moved by a law. -/

/-- what a journey does: a law, out or back, with the numbers it is given; the same things a number of times, counted; or a round,
which has to leave everything where it found it -/
inductive Jo where
  | go (name : String) (back : Bool) (nums : List Ex)
  | each (x : String) (n : Ex) (body : List Jo)
  | round (body : List Jo)
deriving Repr, Inhabited
structure Journey where
  name : String
  steps : List Jo
deriving Repr, Inhabited

mutual
/-- a number of a journey is worked out from numbers and counters alone -/
def Ex.counted (xs : List String) : Ex → Option String
  | .num _ => none
  | .var x => if xs.contains x then none else some s!"{x} is not a counter of this journey"
  | .at a _ => some s!"a journey is given numbers, and {a} is a register. what a register says is read by a law"
  | .seen f i => if ops.contains f || ["-", "!", "~", "?"].contains f then counteds xs i else some s!"a journey is given numbers, and {f} is worked out by a law"
def counteds (xs : List String) : List Ex → Option String | [] => none | e :: l => (e.counted xs).orElse fun _ => counteds xs l
end
mutual
/-- why a journey can not be gone on -/
def Jo.wrong (laws : List Law) (xs : List String) : Jo → Option String
  | .go n _ nums => match laws.find? (·.name == n) with
    | none => some s!"{n} is not a law that is written here"
    | some l =>
      if !l.named then some s!"{n} is given in c. a journey does a law that names what it is given, as  law {n}(a, b) of {l.place.name}"
      else if !l.place.closed then some s!"{n} is a law of {l.place.name}, which is open. a journey is of closed worlds: write  world {l.place.name} closed where"
      else if nums.length != l.params.length then some s!"{n} is given {nums.length} numbers and takes {l.params.length}"
      else if nums.length > 7 then some s!"{n} takes {nums.length} numbers, and an instruction carries seven"
      else counteds xs nums
  | .each x n body => (n.counted xs).orElse fun _ => if x != "" && xs.contains x then some s!"{x} is counted twice" else wrongs laws (if x == "" then xs else x :: xs) body
  | .round body => wrongs laws xs body
def wrongs (laws : List Law) (xs : List String) : List Jo → Option String | [] => none | j :: l => (j.wrong laws xs).orElse fun _ => wrongs laws xs l
end

declare_syntax_cat gjo (behavior := both)
syntax ident noWs "(" gex,* ")" : gjo
syntax &"back " ident noWs "(" gex,* ")" : gjo
syntax &"each " ident " < " gex:51 "{" gjo* "}" : gjo
syntax gex:51 &" times " "{" gjo* "}" : gjo
syntax &"round " "{" gjo* "}" : gjo
syntax "jo!" gjo : term
open Lean in
macro_rules
  | `(jo! $n:ident($a,*)) => `(Jo.go $(quote (toString n.getId)) false [$[ex! $a],*])
  | `(jo! back $n:ident($a,*)) => `(Jo.go $(quote (toString n.getId)) true [$[ex! $a],*])
  | `(jo! each $x:ident < $n { $s* }) => `(Jo.each $(quote (toString x.getId)) (ex! $n) [$[jo! $s],*])
  | `(jo! $n:gex times { $s* }) => `(Jo.each "" (ex! $n) [$[jo! $s],*])
  | `(jo! round { $s* }) => `(Jo.round [$[jo! $s],*])
open Lean in
/-- the laws a journey names, where they stand in it -/
partial def joLaws : TSyntax `gjo → Array Ident
  | `(gjo| $n:ident($_,*)) => #[n]
  | `(gjo| back $n:ident($_,*)) => #[n]
  | `(gjo| each $_:ident < $_ { $s* }) => s.foldl (fun l q => l ++ joLaws q) #[]
  | `(gjo| $_:gex times { $s* }) => s.foldl (fun l q => l ++ joLaws q) #[]
  | `(gjo| round { $s* }) => s.foldl (fun l q => l ++ joLaws q) #[]
  | _ => #[]
/-- a journey under its name. every law it does has to be written here, closed, and given as many numbers as it takes -/
syntax (docComment)? "journey " ident "{" gjo* "}" : command
open Lean Elab Command Term Meta in
elab_rules : command
  | `($[$_:docComment]? journey $n:ident { $s:gjo* }) => do
    let mut laws : Array Ident := #[]
    for q in s do
      for x in joLaws q do
        unless (← getEnv).contains (x.getId ++ `c) do throwErrorAt x "{x.getId} is not a law that is written here"
        unless laws.any (·.getId == x.getId) do laws := laws.push x
    let cs : Array (TSyntax `term) := laws.map fun x => ⟨(mkIdentFrom x (x.getId ++ `c)).raw⟩
    elabCommand (← `(def $n : Journey := ⟨$(quote (toString n.getId)), [$[jo! $s],*]⟩))
    let ty := mkApp (mkConst ``Option [.zero]) (mkConst ``String)
    let why ← liftTermElabM do
      let e ← Term.elabTerm (← `(wrongs [$cs,*] [] (Journey.steps $n))) (some ty)
      unsafe evalExpr (Option String) ty (← instantiateMVars e)
    if let some m := why then throwErrorAt n m

/-! ### what the machine is handed

a program as it was checked: its worlds with every register and how it is laid, its laws with the way back the kernel made of each,
and its journeys. the machine reads this and nothing else, so it does a law's way back without making one. -/

def version : String := "0.10.1"
mutual
def Ex.j : Ex → String
  | .num n => s!"[\"n\", \"{n}\"]" | .var x => s!"[\"v\", {jstr x}]"
  | .at a i => s!"[\"a\", {jstr a}, {jlist (js i)}]" | .seen f i => s!"[\"s\", {jstr f}, {jlist (js i)}]"
def js : List Ex → List String | [] => [] | e :: l => e.j :: js l
end
/-- the steps of a step, one after another -/
def St.parts : St → List St | .seq s t => s.parts ++ t.parts | .skip => [] | s => [s]
partial def St.j (D : Decl) : St → String
  | .skip => "[\"skip\"]"
  | .act o a i e => s!"[\"act\", \"{match o with | .add => "add" | .sub => "sub" | .flip => "flip" | .turn => "turn"}\", {jstr a}, {jlist (js i)}, {e.j}]"
  | .swap a i b j => s!"[\"swap\", {jstr a}, {jlist (js i)}, {jstr b}, {jlist (js j)}]"
  | .trade a i m b j n => s!"[\"trade\", {jstr a}, {jlist (js i)}, {m.j}, {jstr b}, {jlist (js j)}, {n.j}]"
  | .seq s t => s!"[\"seq\", {", ".intercalate ((St.seq s t).parts.map (St.j D))}]"
  | .when c s => s!"[\"when\", {c.j}, {s.j D}]"
  | .let x e s => s!"[\"let\", {jstr x}, {e.j}, {s.j D}]"
  | .each u x n s => s!"[\"each\", {u}, {jstr x}, {n.j}, {s.j D}]"
  | .once o a i c s => s!"[\"once\", {o}, {jstr a}, {jlist (js i)}, {c.j}, {s.j D}]"
  | .given f l _ _ s => s!"[\"given\", {jstr f}, {jlist (js l)}, {s.j D}]"
  | .lend a n s => s!"[\"lend\", {jstr a}, {n}, {s.strung D a}, {s.j D}]"
mutual
def Jo.j : Jo → String
  | .go n b g => s!"[\"go\", {jstr n}, {b}, {jlist (js g)}]"
  | .each x n body => s!"[\"each\", {jstr x}, {n.j}, {jlist (jos body)}]"
  | .round body => s!"[\"round\", {jlist (jos body)}]"
def jos : List Jo → List String | [] => [] | j :: l => j.j :: jos l
end
def regsJ (p : Place) : Layout → List (List Int) → List String
  | [], _ => []
  | (r, n) :: l, cs =>
    s!"\{\"name\": {jstr r.name}, \"key\": \"{nestName r.name}\", \"type\": {jstr r.type}, \"from\": \"{r.ring.lo}\", \"numbers\": \"{r.ring.m}\", \"index\": {jlist (r.index.map jstr)}, \"laid\": {jlist ((cs.headD []).map toString)}, \"own\": {decide (n ≠ [])}, \"lent\": {p.lent.contains r.name}, \"nest\": {p.nests.contains r.name}, \"clock\": {match r.clock with | some (z, e) => s!"[\"{z}\", {e.j}]" | none => "null"}}" :: regsJ p l cs.tail
def Place.j (p : Place) : String :=
  let fns := p.fns.map fun f => s!"\{\"name\": {jstr f.name}, \"args\": {jlist (f.args.map jstr)}, \"body\": {f.body.j}}"
  let sharedJ := p.shared.map fun (r, n) =>
    s!"\{\"name\": {jstr r.name}, \"key\": \"{nestName r.name}\", \"type\": {jstr r.type}, \"from\": \"{r.ring.lo}\", \"numbers\": \"{r.ring.m}\", \"index\": {jlist (r.index.map jstr)}, \"laid\": {jlist (n.map fun s => toString (parseExtentStr s))}, \"own\": true, \"lent\": false, \"nest\": false, \"clock\": null}"
  s!"\{\"name\": {jstr p.name}, \"key\": \"{nestName p.name}\", \"closed\": {p.closed}, \"nested\": {p.nested}, \"open\": {jlist ((p.tables.map (·.name) ++ p.looks.map (·.name)).map jstr)},\n  \"registers\": {jlist (regsJ p p.regs p.counts)},\n  \"shared\": {jlist sharedJ},\n  \"fns\": {jlist fns}}"
def Law.j (l : Law) : String :=
  s!"\{\"name\": {jstr l.name}, \"world\": {jstr l.place.name}, \"named\": {l.named}, \"given\": {jlist (l.params.map jstr)},\n  \"step\": {l.step.j l.place.decl},\n  \"back\": {l.step.back.j l.place.decl}}"
def Journey.j (j : Journey) : String := s!"\{\"name\": {jstr j.name}, \"steps\": {jlist (jos j.steps)}}"
/-- a program, said to the machine: to the file GLEAN_SAID names, or out -/
def said (worlds : List Place) (laws : List Law) (journeys : List Journey) : IO Unit := do
  for p in worlds do
    if let some m := p.wrong then throw (IO.userError m)
  for l in laws do
    if let some m := l.place.shut l.step l.named then throw (IO.userError m)
  let text := s!"\{\"glean\": {jstr version},\n \"worlds\": {jlist (worlds.map Place.j)},\n \"laws\": {jlist (laws.map Law.j)},\n \"journeys\": {jlist (journeys.map Journey.j)}}\n"
  match ← IO.getEnv "GLEAN_SAID" with
  | some path => IO.FS.writeFile path text
  | none => IO.print text

/-! ### all of a program, said in c

the worlds, the laws and the journeys of a file as one program in c that needs nothing but a compiler. it goes on every journey
the plain way, with no page and no bank: each law it prints is called, the cursor steps by the same printed law, and what
everything stands at is worked out from the whole of every world each time. it says the line the machine says, so the two can be
held against each other. -/

def nowhere : Place := ⟨"", [], [], [], [], false, false, [], false, []⟩
/-- the laid registers of a world: where each begins, in bytes, and how many places it has -/
def laidAt : Layout → List (List Int) → Nat → List (Reg × Nat × Nat)
  | [], _, _ => []
  | (r, n) :: rest, cs, off =>
    if n == [] then laidAt rest cs.tail off
    else let cells := ((cs.headD []).foldl (· * ·) 1).toNat; (r, off, cells) :: laidAt rest cs.tail (off + cells * r.octets)

private def laidAtWithDims : Layout → List (List Int) → Nat → List (Reg × Nat × Nat × List Int)
  | [], _, _ => []
  | (r, n) :: rest, cs, off =>
    if n == [] then laidAtWithDims rest cs.tail off
    else let ds := cs.headD []; let cells := (ds.foldl (· * ·) 1).toNat; (r, off, cells, ds) :: laidAtWithDims rest cs.tail (off + cells * r.octets)
mutual
partial def Jo.c (laws : List Law) (d : String) (back : Bool) (k : Nat) : Jo → String
  | .go n b g => match laws.find? (·.name == n) with
    | some l =>
        let shArg := if l.place.shared.isEmpty then "" else s!", &glean_sh_n4_{l.place.name}"
        s!"{d}{n}{if b != back then "_back" else ""}(&glean_w_{l.place.name}{shArg}{String.join (g.map fun e => s!", (int64_t)({bare (e.c nowhere [])})")}); glean_stepped({if back then 1 else 0});\n"
    | none => ""
  | .each x n body =>
    let x := if x == "" then s!"times{k}" else x
    let bS := bare (n.c nowhere [])
    if back then s!"{d}\{\n{d}    const int64_t end{k} = (int64_t)({bS});\n{d}    for (int64_t {cname x} = end{k}; {cname x}-- > 0;) \{\n{jocs laws (d ++ "        ") back (k + 1) body.reverse}{d}    }\n{d}}\n"
    else s!"{d}\{\n{d}    const int64_t end{k} = (int64_t)({bS});\n{d}    for (int64_t {cname x} = 0; {cname x} < end{k}; {cname x}++) \{\n{jocs laws (d ++ "        ") back (k + 1) body}{d}    }\n{d}}\n"
  | .round body => s!"{d}\{\n{d}    const uint64_t was{k} = glean_m.root[0];\n{jocs laws (d ++ "    ") back (k + 1) (if back then body.reverse else body)}{d}    glean_lost += glean_m.root[0] != was{k};\n{d}}\n"
partial def jocs (laws : List Law) (d : String) (back : Bool) (k : Nat) : List Jo → String
  | [] => "" | j :: l => j.c laws d back k ++ jocs laws d back k l
end

private def worldHasNonZeroOrigin (p : Place) : Bool :=
  (laidAt p.regs p.counts 0).any fun (r, _, _) => regOrigin r != 0

private def initWorldOrigin (p : Place) (pad : String) : String :=
  if !worldHasNonZeroOrigin p then ""
  else
    String.join ((laidAt p.regs p.counts 0).filterMap fun (r, off, cells) =>
      let orig := regOrigin r
      if orig == 0 then none
      else some (
        s!"{pad}\{ const {r.type} o_ = ({r.type})({numLitC orig}); unsigned char *dst_ = (unsigned char *)&glean_w_{p.name} + {off}; for (size_t i = 0; i < {cells}; i++) memcpy(dst_ + i * {r.octets}, &o_, {r.octets}); }\n"))

private def checkWorldOrigin (p : Place) (flagVar : String) : String :=
  if !worldHasNonZeroOrigin p then
    s!"    \{ const unsigned char *q = (const unsigned char *)&glean_w_{p.name}; for (size_t i = 0; i < sizeof glean_w_{p.name}; i++) {flagVar} &= !q[i]; }\n"
  else
    String.join ((laidAt p.regs p.counts 0).map fun (r, off, cells) =>
      let orig := regOrigin r
      let ut := s!"uint{r.octets * 8}_t"
      s!"    \{ const {ut} o_ = ({ut})({r.type})({numLitC orig}); const unsigned char *q = (const unsigned char *)&glean_w_{p.name} + {off}; for (size_t i = 0; i < {cells}; i++) \{ {ut} v; memcpy(&v, q + i * {r.octets}, {r.octets}); {flagVar} &= (v == o_); } }\n")

def speakSealAll (worlds : List Place) (laws : List Law) (_journeys : List Journey) : IO Unit :=
  speakSeal worlds laws

private def printWorldsDedup (worlds : List Place) (laws : List Law) (optMode : Bool) : String :=
  let rec go : List Place → List String → String
    | [], _ => ""
    | p :: rest, seenFns =>
        let chunk := p.print optMode false false seenFns ++
          (if p.nested then s!"GLEAN_STATIC_ASSERT(sizeof({p.name}) <= 4096, \"nested cursor exceeds 4096 bytes\");\n" else "") ++
          String.join ((laws.filter (·.place.name == p.name)).map (Law.print · false optMode false))
        chunk ++ go rest (seenFns ++ p.fns.map (·.name))
  go worlds []

def speakAll (worlds : List Place) (laws : List Law) (journeys : List Journey) : IO Unit := do
  for p in worlds do
    if let some m := p.wrong then throw (IO.userError m)
  for l in laws do
    if let some m := l.place.shut l.step l.named then throw (IO.userError m)
  let optMode := (← IO.getEnv "GLEAN_OPT").isSome
  let reaches := worlds.filter fun p => !p.nests.isEmpty
  let laid := worlds.filter fun p => p.regs.any (·.2 ≠ [])
  let anyNonZeroOrigin := laid.any worldHasNonZeroOrigin
  let top := "#pragma GCC diagnostic ignored \"-Wunused-function\"\n" ++ (if reaches.isEmpty then "" else "#define GLEAN_NEST_HERE\n#include \"nest.h\"\n")
  let said := printWorldsDedup worlds laws optMode
  let sharedDecls := String.join ((worlds.filter fun p => !p.shared.isEmpty).map fun p =>
    s!"static GLEAN_UNUSED const {p.name}_shared glean_sh_n4_{p.name};\n")
  let stands := sharedDecls ++ String.join (laid.map fun p =>
    s!"static {p.name} glean_w_{p.name};\nstatic uint64_t glean_stand_{p.name}(void) \{\n    const unsigned char *p = (const unsigned char *)&glean_w_{p.name}; uint64_t h = 0;\n"
    ++ String.join ((laidAtWithDims p.regs p.counts 0).map fun (r, off, cells, ds) =>
      let orig := regOrigin r
      let ut := s!"uint{r.octets * 8}_t"
      match (if p.soa then ds else []) with
      | [dY, dX] =>
        let hN := dY.toNat; let wN := dX.toNat
        if orig == 0 then
          s!"    for (size_t x = 0; x < {wN}; x++) for (size_t y = 0; y < {hN}; y++) \{ {ut} v; memcpy(&v, p + {off} + (x * {hN} + y) * {r.octets}, {r.octets}); if (v) h ^= glean_fold64(glean_fold64(UINT64_C({nestName p.name}), {off} + (y * {wN} + x) * {r.octets}), v); }\n"
        else
          s!"    \{ const {ut} orig_ = ({ut})({r.type})({numLitC orig}); for (size_t x = 0; x < {wN}; x++) for (size_t y = 0; y < {hN}; y++) \{ {ut} v; memcpy(&v, p + {off} + (x * {hN} + y) * {r.octets}, {r.octets}); if (v != orig_) h ^= glean_fold64(glean_fold64(UINT64_C({nestName p.name}), {off} + (y * {wN} + x) * {r.octets}), v); } }\n"
      | _ =>
        if orig == 0 then
          s!"    for (size_t i = 0; i < {cells}; i++) \{ {ut} v; memcpy(&v, p + {off} + i * {r.octets}, {r.octets}); if (v) h ^= glean_fold64(glean_fold64(UINT64_C({nestName p.name}), {off} + i * {r.octets}), v); }\n"
        else
          s!"    \{ const {ut} orig_ = ({ut})({r.type})({numLitC orig}); for (size_t i = 0; i < {cells}; i++) \{ {ut} v; memcpy(&v, p + {off} + i * {r.octets}, {r.octets}); if (v != orig_) h ^= glean_fold64(glean_fold64(UINT64_C({nestName p.name}), {off} + i * {r.octets}), v); } }\n")
    ++ "    return h;\n}\n")
  let standing := s!"static uint64_t glean_standing(void) \{ return {if reaches.isEmpty then "0" else "glean_nest_settle(glean_n)"}{String.join (laid.map fun p => s!" ^ glean_stand_{p.name}()")}; }\n"
  let initOrigins := if !anyNonZeroOrigin then "" else String.join (laid.map fun p => s!"    memset(&glean_w_{p.name}, 0, sizeof glean_w_{p.name});\n" ++ initWorldOrigin p "    ")
  let originChecks := if !anyNonZeroOrigin then "" else "    int all_orig = 1;\n" ++ String.join (laid.map fun p => checkWorldOrigin p "all_orig")
  let origOk := if !anyNonZeroOrigin then "" else " && all_orig"
  let goes := String.join (journeys.map fun j =>
    s!"static int glean_journey_{j.name}(void) \{\n{initOrigins}    glean_count = 0; glean_lost = 0;\n{jocs laws "    " false 0 j.steps}    const uint64_t seen = glean_m.seen[0], count = glean_count;\n{jocs laws "    " true 0 j.steps.reverse}"
    ++ originChecks
    ++ s!"    const int ok = !glean_lost && !glean_m.root[0] && !glean_m.clock[0] && !glean_m.seen[0] && !glean_standing(){origOk}{if reaches.isEmpty then "" else " && !glean_nest_kept(glean_n)"};\n"
    ++ s!"    printf(\"{j.name}: %llu instructions, seen %016llx, %s\\n\", (unsigned long long)count, (unsigned long long)seen, ok ? \"returned\" : \"LOST\");\n    return !ok;\n}\n")
  let main := "int main(void) {\n    int bad = 0;\n" ++ (if reaches.isEmpty then "" else "    glean_n = glean_nest_new();\n" ++ String.join (reaches.map fun p => s!"    glean_nest_bind(&glean_w_{p.name}, glean_n);\n"))
    ++ String.join (journeys.map fun j => s!"    bad |= glean_journey_{j.name}();\n") ++ "    return bad;\n}\n"
  IO.print (top ++ head ++ said ++ "#include \"glean_machine.inc\"\n#include <stdio.h>\n#include <string.h>\n"
    ++ "static uint64_t glean_fold64(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }\n"
    ++ stands ++ "static glean_machine glean_m; static uint64_t glean_count; static int glean_lost;\n" ++ (if reaches.isEmpty then "" else "static glean_nest *glean_n;\n")
    ++ standing
    ++ "static void glean_stepped(int back) {\n    const uint64_t delta = glean_standing() ^ glean_m.root[0];\n    if (back) glean_step_back(&glean_m, (int64_t)delta); else { glean_step(&glean_m, (int64_t)delta); glean_count++; }\n}\n"
    ++ goes ++ main)

/-- Demand-driven minimal runtime header across multiple worlds & laws (`--journey-aot`). -/
private def headForAll (worlds : List Place) (laws : List Law) (optMode : Bool := false) : String :=
  if worlds.any (·.name == "glean_machine") then head
  else
  let optPairs := laws.map fun l => (l.place, if optMode then l.step.optimizeWith l.place.decl false else l.step)
  let optSteps := optPairs.map (·.2)
  let allExs :=
    (optSteps.map St.exs).flatten ++
    (worlds.map fun p => (p.regs.filterMap fun (r, _) => r.clock.map (·.2)) ++ (p.fns.map fun f => if optMode then f.body.opt else f.body)).flatten
  let allCalls := callss allExs
  let needRingMod := worlds.any fun p => p.regs.any fun (r, _) => !whole r && !(bits r && (r.ring.lo == 0 || (optMode && r.ring.m > 0)))
  let safeFnsAll := (worlds.map placeSafeCtFns).flatten.eraseDups
  let needCt := optMode && hasCtSelects safeFnsAll allExs
  let needFixedDiv := allCalls.any fixedQDivNames.contains
  let needFixedMul := needFixedDiv || allCalls.any (· == "mulq")
  let needIeee := allCalls.any ieeeNames.contains
  let needWhole64 := allCalls.any whole64Names.contains
  let needBitOps := allCalls.any bitOpNames.contains || (optMode && optSteps.any St.hasRungs)
  let needTrade := optSteps.any St.hasTrade
  let needRingBarrett := worlds.any fun p => p.regs.any fun (r, _) => !whole r && !(bits r && r.ring.lo == 0) && (barrettMu r.ring.m).isSome
  let needBarrett := optMode && (hasBarrettMods allExs || needRingBarrett)
  let needLop3 := optMode && (hasLop3s allExs || optPairs.any fun (p, st) => st.hasLop3 p.decl)
  let needCudaVec := optMode && worlds.any fun p => !(alignedSharedU32 p).isEmpty
  let needKoopman := optPairs.any fun (p, st) => stNeedsKoopman p st
  headBase ++ (if needRingMod then headRingMod else "") ++ (if needCt then headCt else "") ++
    (if needFixedMul then headQ32Mul else "") ++ (if needFixedDiv then headQ32Div else "") ++ (if needIeee then headIeeeFloat else "") ++
    (if needWhole64 then headWhole64 else "") ++ (if needBitOps then headBitOps else "") ++
    (if needTrade then headTrade else "") ++ (if needBarrett then headBarrett else "") ++
    (if needLop3 then headLop3 else "") ++ (if needCudaVec then headCudaVec else "") ++
    (if needKoopman then headKoopman else "") ++ headEnd

/-- Emit per-register incremental shadow-diff helper for `--journey-aot` (`ARCH-6`). -/
private def aotDiffRegBody (key : Nat) (r : Reg) (off cells : Nat) (soa2D : Option (Nat × Nat) := none) : String :=
  let orig := regOrigin r
  let hasOrig := orig != 0
  match soa2D with
  | some (hN, wN) =>
    if (r.octets == 4 || r.octets == 8) && hN >= 4 then
      let ut := if r.octets == 4 then "uint32_t" else "uint64_t"
      let sc := r.octets
      let origDecl := if hasOrig then s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" else ""
      let ne0 (v : String) := if hasOrig then s!"({v} != orig_)" else v
      let nz0 (v : String) := if hasOrig then s!"({v} != orig_)" else s!"({v} != 0)"
      let tail :=
        if hN % 4 == 0 then ""
        else
          s!"        for (; y < {hN}; y++) \{\n" ++
          s!"            const size_t pi = row + y; const {ut} nv = cur[pi], ov = old[pi];\n" ++
          s!"            if (nv != ov) \{ old[pi] = nv; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (y * {wN} + x) * {sc}); h0 ^= ({ne0 "ov"} ? glean_fold64(a, ov) : 0) ^ ({ne0 "nv"} ? glean_fold64(a, nv) : 0); }\n" ++
          s!"        }\n"
      origDecl ++
      s!"    const {ut} *GLEAN_RESTRICT cur = (const {ut} *)(p + {off});\n" ++
      s!"    {ut} *GLEAN_RESTRICT old = ({ut} *)(s + {off});\n" ++
      s!"    uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;\n" ++
      s!"    for (size_t x = 0; x < {wN}; x++) \{\n" ++
      s!"        const size_t row = x * {hN}; size_t y = 0;\n" ++
      s!"        for (; y + 4 <= {hN}; y += 4) \{\n" ++
      s!"            const size_t pi = row + y;\n" ++
      s!"            const {ut} n0 = cur[pi], o0 = old[pi], n1 = cur[pi+1], o1 = old[pi+1], n2 = cur[pi+2], o2 = old[pi+2], n3 = cur[pi+3], o3 = old[pi+3];\n" ++
      s!"            const {ut} d0 = n0 ^ o0, d1 = n1 ^ o1, d2 = n2 ^ o2, d3 = n3 ^ o3;\n" ++
      s!"            if (!(d0 | d1 | d2 | d3)) continue;\n" ++
      s!"            if (d0 && d1 && d2 && d3) \{\n" ++
      s!"                old[pi] = n0; old[pi+1] = n1; old[pi+2] = n2; old[pi+3] = n3;\n" ++
      s!"                const uint64_t a0 = glean_fold64(UINT64_C({key}), {off} + (y * {wN} + x) * {sc}), a1 = glean_fold64(UINT64_C({key}), {off} + ((y + 1) * {wN} + x) * {sc});\n" ++
      s!"                const uint64_t a2 = glean_fold64(UINT64_C({key}), {off} + ((y + 2) * {wN} + x) * {sc}), a3 = glean_fold64(UINT64_C({key}), {off} + ((y + 3) * {wN} + x) * {sc});\n" ++
      s!"                h0 ^= (glean_fold64(a0, o0) & (UINT64_C(0) - (uint64_t){nz0 "o0"})) ^ (glean_fold64(a0, n0) & (UINT64_C(0) - (uint64_t){nz0 "n0"}));\n" ++
      s!"                h1 ^= (glean_fold64(a1, o1) & (UINT64_C(0) - (uint64_t){nz0 "o1"})) ^ (glean_fold64(a1, n1) & (UINT64_C(0) - (uint64_t){nz0 "n1"}));\n" ++
      s!"                h2 ^= (glean_fold64(a2, o2) & (UINT64_C(0) - (uint64_t){nz0 "o2"})) ^ (glean_fold64(a2, n2) & (UINT64_C(0) - (uint64_t){nz0 "n2"}));\n" ++
      s!"                h3 ^= (glean_fold64(a3, o3) & (UINT64_C(0) - (uint64_t){nz0 "o3"})) ^ (glean_fold64(a3, n3) & (UINT64_C(0) - (uint64_t){nz0 "n3"}));\n" ++
      s!"            } else \{\n" ++
      s!"                if (d0) \{ old[pi] = n0; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (y * {wN} + x) * {sc}); h0 ^= ({ne0 "o0"} ? glean_fold64(a, o0) : 0) ^ ({ne0 "n0"} ? glean_fold64(a, n0) : 0); }\n" ++
      s!"                if (d1) \{ old[pi+1] = n1; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + ((y + 1) * {wN} + x) * {sc}); h1 ^= ({ne0 "o1"} ? glean_fold64(a, o1) : 0) ^ ({ne0 "n1"} ? glean_fold64(a, n1) : 0); }\n" ++
      s!"                if (d2) \{ old[pi+2] = n2; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + ((y + 2) * {wN} + x) * {sc}); h2 ^= ({ne0 "o2"} ? glean_fold64(a, o2) : 0) ^ ({ne0 "n2"} ? glean_fold64(a, n2) : 0); }\n" ++
      s!"                if (d3) \{ old[pi+3] = n3; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + ((y + 3) * {wN} + x) * {sc}); h3 ^= ({ne0 "o3"} ? glean_fold64(a, o3) : 0) ^ ({ne0 "n3"} ? glean_fold64(a, n3) : 0); }\n" ++
      s!"            }\n" ++
      s!"        }\n" ++ tail ++
      s!"    }\n" ++
      s!"    h ^= h0 ^ h1 ^ h2 ^ h3;\n"
    else
      let ut := s!"uint{r.octets * 8}_t"
      if !hasOrig then
        s!"    for (size_t x = 0; x < {wN}; x++) for (size_t y = 0; y < {hN}; y++) \{ const size_t pi = x * {hN} + y; {ut} nv, ov; memcpy(&nv, p + {off} + pi * {r.octets}, {r.octets}); memcpy(&ov, s + {off} + pi * {r.octets}, {r.octets}); if (nv != ov) \{ memcpy(s + {off} + pi * {r.octets}, &nv, {r.octets}); const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (y * {wN} + x) * {r.octets}); h ^= (ov ? glean_fold64(a, ov) : 0) ^ (nv ? glean_fold64(a, nv) : 0); } }\n"
      else
        s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" ++
        s!"    for (size_t x = 0; x < {wN}; x++) for (size_t y = 0; y < {hN}; y++) \{ const size_t pi = x * {hN} + y; {ut} nv, ov; memcpy(&nv, p + {off} + pi * {r.octets}, {r.octets}); memcpy(&ov, s + {off} + pi * {r.octets}, {r.octets}); if (nv != ov) \{ memcpy(s + {off} + pi * {r.octets}, &nv, {r.octets}); const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (y * {wN} + x) * {r.octets}); h ^= ((ov != orig_) ? glean_fold64(a, ov) : 0) ^ ((nv != orig_) ? glean_fold64(a, nv) : 0); } }\n"
  | none =>
  if (r.octets == 4 || r.octets == 8) && cells >= 4 then
    let ut := if r.octets == 4 then "uint32_t" else "uint64_t"
    let sc := r.octets
    let origDecl := if hasOrig then s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" else ""
    let ne0 (v : String) := if hasOrig then s!"({v} != orig_)" else v
    let nz0 (v : String) := if hasOrig then s!"({v} != orig_)" else s!"({v} != 0)"
    let tail :=
      if cells % 4 == 0 then ""
      else
        s!"    for (; i < {cells}; i++) \{\n" ++
        s!"        const {ut} nv = cur[i], ov = old[i];\n" ++
        s!"        if (nv != ov) \{ old[i] = nv; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + i * {sc}); h ^= ({ne0 "ov"} ? glean_fold64(a, ov) : 0) ^ ({ne0 "nv"} ? glean_fold64(a, nv) : 0); }\n" ++
        s!"    }\n"
    origDecl ++
    s!"    const {ut} *GLEAN_RESTRICT cur = (const {ut} *)(p + {off});\n" ++
    s!"    {ut} *GLEAN_RESTRICT old = ({ut} *)(s + {off});\n" ++
    s!"    size_t i = 0; uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;\n" ++
    s!"    for (; i + 4 <= {cells}; i += 4) \{\n" ++
    s!"        const {ut} n0 = cur[i], o0 = old[i], n1 = cur[i+1], o1 = old[i+1], n2 = cur[i+2], o2 = old[i+2], n3 = cur[i+3], o3 = old[i+3];\n" ++
    s!"        const {ut} d0 = n0 ^ o0, d1 = n1 ^ o1, d2 = n2 ^ o2, d3 = n3 ^ o3;\n" ++
    s!"        if (!(d0 | d1 | d2 | d3)) continue;\n" ++
    s!"        if (d0 && d1 && d2 && d3) \{\n" ++
    s!"            old[i] = n0; old[i+1] = n1; old[i+2] = n2; old[i+3] = n3;\n" ++
    s!"            const uint64_t a0 = glean_fold64(UINT64_C({key}), {off} + i * {sc}), a1 = glean_fold64(UINT64_C({key}), {off} + (i + 1) * {sc});\n" ++
    s!"            const uint64_t a2 = glean_fold64(UINT64_C({key}), {off} + (i + 2) * {sc}), a3 = glean_fold64(UINT64_C({key}), {off} + (i + 3) * {sc});\n" ++
    s!"            h0 ^= (glean_fold64(a0, o0) & (UINT64_C(0) - (uint64_t){nz0 "o0"})) ^ (glean_fold64(a0, n0) & (UINT64_C(0) - (uint64_t){nz0 "n0"}));\n" ++
    s!"            h1 ^= (glean_fold64(a1, o1) & (UINT64_C(0) - (uint64_t){nz0 "o1"})) ^ (glean_fold64(a1, n1) & (UINT64_C(0) - (uint64_t){nz0 "n1"}));\n" ++
    s!"            h2 ^= (glean_fold64(a2, o2) & (UINT64_C(0) - (uint64_t){nz0 "o2"})) ^ (glean_fold64(a2, n2) & (UINT64_C(0) - (uint64_t){nz0 "n2"}));\n" ++
    s!"            h3 ^= (glean_fold64(a3, o3) & (UINT64_C(0) - (uint64_t){nz0 "o3"})) ^ (glean_fold64(a3, n3) & (UINT64_C(0) - (uint64_t){nz0 "n3"}));\n" ++
    s!"        } else \{\n" ++
    s!"            if (d0) \{ old[i] = n0; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + i * {sc}); h0 ^= ({ne0 "o0"} ? glean_fold64(a, o0) : 0) ^ ({ne0 "n0"} ? glean_fold64(a, n0) : 0); }\n" ++
    s!"            if (d1) \{ old[i+1] = n1; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (i + 1) * {sc}); h1 ^= ({ne0 "o1"} ? glean_fold64(a, o1) : 0) ^ ({ne0 "n1"} ? glean_fold64(a, n1) : 0); }\n" ++
    s!"            if (d2) \{ old[i+2] = n2; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (i + 2) * {sc}); h2 ^= ({ne0 "o2"} ? glean_fold64(a, o2) : 0) ^ ({ne0 "n2"} ? glean_fold64(a, n2) : 0); }\n" ++
    s!"            if (d3) \{ old[i+3] = n3; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + (i + 3) * {sc}); h3 ^= ({ne0 "o3"} ? glean_fold64(a, o3) : 0) ^ ({ne0 "n3"} ? glean_fold64(a, n3) : 0); }\n" ++
    s!"        }\n" ++
    s!"    }\n" ++
    s!"    h ^= h0 ^ h1 ^ h2 ^ h3;\n" ++ tail
  else
    let ut := s!"uint{r.octets * 8}_t"
    if !hasOrig then
      s!"    for (size_t i = 0; i < {cells}; i++) \{ {ut} nv, ov; memcpy(&nv, p + {off} + i * {r.octets}, {r.octets}); memcpy(&ov, s + {off} + i * {r.octets}, {r.octets}); if (nv != ov) \{ memcpy(s + {off} + i * {r.octets}, &nv, {r.octets}); const uint64_t a = glean_fold64(UINT64_C({key}), {off} + i * {r.octets}); h ^= (ov ? glean_fold64(a, ov) : 0) ^ (nv ? glean_fold64(a, nv) : 0); } }\n"
    else
      s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" ++
      s!"    for (size_t i = 0; i < {cells}; i++) \{ {ut} nv, ov; memcpy(&nv, p + {off} + i * {r.octets}, {r.octets}); memcpy(&ov, s + {off} + i * {r.octets}, {r.octets}); if (nv != ov) \{ memcpy(s + {off} + i * {r.octets}, &nv, {r.octets}); const uint64_t a = glean_fold64(UINT64_C({key}), {off} + i * {r.octets}); h ^= ((ov != orig_) ? glean_fold64(a, ov) : 0) ^ ((nv != orig_) ? glean_fold64(a, nv) : 0); } }\n"

/-- Collect exact 1D write index expressions for register `rname` in a flat (non-loop) law step
    when all indices depend solely on `params` & trap-free constants (`<= 4` distinct slots) for O(1) AOT `glean_diff_one_*`,
    strictly banning speculative arithmetic/div/shift evaluation inside `when` guards (`BUG-R21-1`). -/
private def lawRegWriteIdxs (rname : String) (params : List String) (s : St) : Option (List Ex) :=
  let okIdx (inWhen : Bool) (e : Ex) : Bool :=
    if inWhen then
      match e with
      | .num _ => true
      | .var x => params.contains x
      | _ => false
    else
      e.reads.isEmpty && e.names.all params.contains &&
      e.calls.all (fun f => ["+", "-", "*", "&", "|", "^"].contains f)
  let rec go (inWhen : Bool) : St → Option (List Ex)
    | .skip => some []
    | .act _ a i _ =>
        if a != rname then some []
        else match i with | [e] => if okIdx inWhen e then some [e] else none | _ => none
    | .swap a i b j =>
        let rA := if a != rname then some [] else match i with | [e] => if okIdx inWhen e then some [e] else none | _ => none
        let rB := if b != rname then some [] else match j with | [e] => if okIdx inWhen e then some [e] else none | _ => none
        rA.bind fun la => rB.map (la ++ ·)
    | .trade a i _ b j _ =>
        let rA := if a != rname then some [] else match i with | [e] => if okIdx inWhen e then some [e] else none | _ => none
        let rB := if b != rname then some [] else match j with | [e] => if okIdx inWhen e then some [e] else none | _ => none
        rA.bind fun la => rB.map (la ++ ·)
    | .seq a b => (go inWhen a).bind fun la => (go inWhen b).map (la ++ ·)
    | .when _ b => go true b
    | .lend _ _ b => go inWhen b
    | .let _ _ b | .each _ _ _ b => if b.writes.contains rname then none else some []
    | .once _ a _ _ b => if a == rname || b.writes.contains rname then none else some []
    | .given _ _ _ _ b => if b.writes.contains rname then none else some []
  (go false s).bind fun idxs =>
    let u := cseDedup idxs
    if u.isEmpty || u.length > 4 then none else some u

/-- Emit O(1) single-cell shadow-diff helper `glean_diff_one_<world>_<reg>(size_t i)` for 1D arrays (`ARCH-12`). -/
private def aotDiffOneFn (worldName : String) (key : Nat) (r : Reg) (off cells : Nat) : String :=
  let orig := regOrigin r
  let hasOrig := orig != 0
  let ut := s!"uint{r.octets * 8}_t"
  let ne0 (v : String) := if hasOrig then s!"({v} != orig_)" else v
  let origDecl := if hasOrig then s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" else ""
  let loadAndDiff :=
    if r.octets == 4 || r.octets == 8 then
      s!"    const {ut} *GLEAN_RESTRICT cur = (const {ut} *)((const unsigned char *)&glean_w_{worldName} + {off});\n" ++
      s!"    {ut} *GLEAN_RESTRICT old = ({ut} *)((unsigned char *)&glean_sh_{worldName} + {off});\n" ++
      s!"    const {ut} nv = cur[i], ov = old[i];\n" ++
      s!"    if (nv != ov) \{ old[i] = nv; const uint64_t a = glean_fold64(UINT64_C({key}), {off} + i * {r.octets}); glean_h_{worldName} ^= ({ne0 "ov"} ? glean_fold64(a, ov) : 0) ^ ({ne0 "nv"} ? glean_fold64(a, nv) : 0); }\n"
    else
      s!"    const unsigned char *GLEAN_RESTRICT p = (const unsigned char *)&glean_w_{worldName} + {off} + i * {r.octets};\n" ++
      s!"    unsigned char *GLEAN_RESTRICT s = (unsigned char *)&glean_sh_{worldName} + {off} + i * {r.octets};\n" ++
      s!"    {ut} nv, ov; memcpy(&nv, p, {r.octets}); memcpy(&ov, s, {r.octets});\n" ++
      s!"    if (nv != ov) \{ memcpy(s, &nv, {r.octets}); const uint64_t a = glean_fold64(UINT64_C({key}), {off} + i * {r.octets}); glean_h_{worldName} ^= ({ne0 "ov"} ? glean_fold64(a, ov) : 0) ^ ({ne0 "nv"} ? glean_fold64(a, nv) : 0); }\n"
  s!"static inline GLEAN_UNUSED void glean_diff_one_{worldName}_{r.name}(size_t i) \{\n" ++
  s!"    if (i >= {cells}) return;\n" ++ origDecl ++ loadAndDiff ++ "}\n"

/-- Emit zero-shadow, 1-hash-per-cell 4-wide ILP rehash body for `--journey-aot` registers
    that never need O(1) single-slot shadow diffing (eliminates shadow reads/writes & halves `glean_fold64` work!). -/
private def aotRehashRegBody (worldName : String) (key : Nat) (r : Reg) (off cells : Nat)
    (soa2D : Option (Nat × Nat) := none) : String :=
  let orig := regOrigin r
  let hasOrig := orig != 0
  match soa2D with
  | some (hN, wN) =>
    if (r.octets == 4 || r.octets == 8) && hN >= 4 then
      let ut := if r.octets == 4 then "uint32_t" else "uint64_t"
      let sc := r.octets
      let origDecl := if hasOrig then s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" else ""
      let nz0 (v : String) := if hasOrig then s!"({v} != orig_)" else s!"({v} != 0)"
      let tail :=
        if hN % 4 == 0 then ""
        else
          s!"        for (; y < {hN}; y++) \{\n" ++
          s!"            const {ut} nv = cur[row + y];\n" ++
          s!"            if {nz0 "nv"} h0 ^= (glean_fold64(glean_k_, {off} + (y * {wN} + x) * {sc}) ^ nv) * glean_m_;\n" ++
          s!"        }\n"
      let loopBody :=
        if hasOrig then
          s!"            const uint64_t a0 = glean_fold64(glean_k_, {off} + (y * {wN} + x) * {sc}), a1 = glean_fold64(glean_k_, {off} + ((y + 1) * {wN} + x) * {sc});\n" ++
          s!"            const uint64_t a2 = glean_fold64(glean_k_, {off} + ((y + 2) * {wN} + x) * {sc}), a3 = glean_fold64(glean_k_, {off} + ((y + 3) * {wN} + x) * {sc});\n" ++
          s!"            h0 ^= ((a0 ^ n0) * glean_m_) & (UINT64_C(0) - (uint64_t){nz0 "n0"});\n" ++
          s!"            h1 ^= ((a1 ^ n1) * glean_m_) & (UINT64_C(0) - (uint64_t){nz0 "n1"});\n" ++
          s!"            h2 ^= ((a2 ^ n2) * glean_m_) & (UINT64_C(0) - (uint64_t){nz0 "n2"});\n" ++
          s!"            h3 ^= ((a3 ^ n3) * glean_m_) & (UINT64_C(0) - (uint64_t){nz0 "n3"});\n"
        else
          s!"            if (n0 && n1 && n2 && n3) \{\n" ++
          s!"                const uint64_t p0 = (glean_k_ ^ ({off} + (y * {wN} + x) * {sc})) * glean_m_, p1 = (glean_k_ ^ ({off} + ((y + 1) * {wN} + x) * {sc})) * glean_m_;\n" ++
          s!"                const uint64_t p2 = (glean_k_ ^ ({off} + ((y + 2) * {wN} + x) * {sc})) * glean_m_, p3 = (glean_k_ ^ ({off} + ((y + 3) * {wN} + x) * {sc})) * glean_m_;\n" ++
          s!"                h0 ^= ((p0 ^ (p0 >> 29)) ^ n0) * glean_m_;\n" ++
          s!"                h1 ^= ((p1 ^ (p1 >> 29)) ^ n1) * glean_m_;\n" ++
          s!"                h2 ^= ((p2 ^ (p2 >> 29)) ^ n2) * glean_m_;\n" ++
          s!"                h3 ^= ((p3 ^ (p3 >> 29)) ^ n3) * glean_m_;\n" ++
          s!"            } else if (n0 | n1 | n2 | n3) \{\n" ++
          s!"                if (n0) h0 ^= (glean_fold64(glean_k_, {off} + (y * {wN} + x) * {sc}) ^ n0) * glean_m_;\n" ++
          s!"                if (n1) h1 ^= (glean_fold64(glean_k_, {off} + ((y + 1) * {wN} + x) * {sc}) ^ n1) * glean_m_;\n" ++
          s!"                if (n2) h2 ^= (glean_fold64(glean_k_, {off} + ((y + 2) * {wN} + x) * {sc}) ^ n2) * glean_m_;\n" ++
          s!"                if (n3) h3 ^= (glean_fold64(glean_k_, {off} + ((y + 3) * {wN} + x) * {sc}) ^ n3) * glean_m_;\n" ++
          s!"            }\n"
      origDecl ++
      s!"    const {ut} *GLEAN_RESTRICT cur = (const {ut} *)((const unsigned char *)&glean_w_{worldName} + {off});\n" ++
      s!"    const uint64_t glean_k_ = UINT64_C({key}), glean_m_ = UINT64_C(0x9E3779B97F4A7C15);\n" ++
      s!"    uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;\n" ++
      s!"    for (size_t x = 0; x < {wN}; x++) \{\n" ++
      s!"        const size_t row = x * {hN}; size_t y = 0;\n" ++
      s!"        for (; y + 4 <= {hN}; y += 4) \{\n" ++
      s!"            const size_t pi = row + y;\n" ++
      s!"            const {ut} n0 = cur[pi], n1 = cur[pi+1], n2 = cur[pi+2], n3 = cur[pi+3];\n" ++
      loopBody ++
      s!"        }\n" ++ tail ++
      s!"    }\n" ++
      s!"    const uint64_t hx = (h0 ^ h1) ^ (h2 ^ h3);\n" ++
      s!"    const uint64_t nh = hx ^ (hx >> 29);\n" ++
      s!"    glean_h_{worldName} ^= glean_hr_{worldName}_{r.name} ^ nh; glean_hr_{worldName}_{r.name} = nh;\n"
    else
      let ut := s!"uint{r.octets * 8}_t"
      let origDecl := if hasOrig then s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" else ""
      let nz0 (v : String) := if hasOrig then s!"({v} != orig_)" else s!"({v} != 0)"
      origDecl ++
      s!"    const unsigned char *GLEAN_RESTRICT p = (const unsigned char *)&glean_w_{worldName};\n" ++
      s!"    uint64_t nh = 0;\n" ++
      s!"    for (size_t x = 0; x < {wN}; x++) for (size_t y = 0; y < {hN}; y++) \{ {ut} nv; memcpy(&nv, p + {off} + (x * {hN} + y) * {r.octets}, {r.octets}); if {nz0 "nv"} nh ^= glean_fold64(glean_fold64(UINT64_C({key}), {off} + (y * {wN} + x) * {r.octets}), nv); }\n" ++
      s!"    glean_h_{worldName} ^= glean_hr_{worldName}_{r.name} ^ nh; glean_hr_{worldName}_{r.name} = nh;\n"
  | none =>
    if cells == 1 && (r.octets == 4 || r.octets == 8) then
      let ut := if r.octets == 4 then "uint32_t" else "uint64_t"
      let origDecl := if hasOrig then s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" else ""
      let nz0 (v : String) := if hasOrig then s!"({v} != orig_)" else s!"({v} != 0)"
      origDecl ++
      s!"    const {ut} nv = *(const {ut} *)((const unsigned char *)&glean_w_{worldName} + {off});\n" ++
      s!"    const uint64_t nh = {nz0 "nv"} ? glean_fold64(glean_fold64(UINT64_C({key}), {off}), nv) : 0u;\n" ++
      s!"    glean_h_{worldName} ^= glean_hr_{worldName}_{r.name} ^ nh; glean_hr_{worldName}_{r.name} = nh;\n"
    else if (r.octets == 4 || r.octets == 8) && cells >= 4 then
      let ut := if r.octets == 4 then "uint32_t" else "uint64_t"
      let sc := r.octets
      let origDecl := if hasOrig then s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" else ""
      let nz0 (v : String) := if hasOrig then s!"({v} != orig_)" else s!"({v} != 0)"
      let tail :=
        if cells % 4 == 0 then ""
        else
          s!"    for (; i < {cells}; i++) \{\n" ++
          s!"        const {ut} nv = cur[i];\n" ++
          s!"        if {nz0 "nv"} h0 ^= (glean_fold64(glean_k_, {off} + i * {sc}) ^ nv) * glean_m_;\n" ++
          s!"    }\n"
      let loopBody :=
        if hasOrig then
          s!"        const uint64_t a0 = glean_fold64(glean_k_, {off} + i * {sc}), a1 = glean_fold64(glean_k_, {off} + (i + 1) * {sc});\n" ++
          s!"        const uint64_t a2 = glean_fold64(glean_k_, {off} + (i + 2) * {sc}), a3 = glean_fold64(glean_k_, {off} + (i + 3) * {sc});\n" ++
          s!"        h0 ^= ((a0 ^ n0) * glean_m_) & (UINT64_C(0) - (uint64_t){nz0 "n0"});\n" ++
          s!"        h1 ^= ((a1 ^ n1) * glean_m_) & (UINT64_C(0) - (uint64_t){nz0 "n1"});\n" ++
          s!"        h2 ^= ((a2 ^ n2) * glean_m_) & (UINT64_C(0) - (uint64_t){nz0 "n2"});\n" ++
          s!"        h3 ^= ((a3 ^ n3) * glean_m_) & (UINT64_C(0) - (uint64_t){nz0 "n3"});\n"
        else
          s!"        if (n0 && n1 && n2 && n3) \{\n" ++
          s!"            const uint64_t p0 = (glean_k_ ^ ({off} + i * {sc})) * glean_m_, p1 = (glean_k_ ^ ({off} + (i + 1) * {sc})) * glean_m_;\n" ++
          s!"            const uint64_t p2 = (glean_k_ ^ ({off} + (i + 2) * {sc})) * glean_m_, p3 = (glean_k_ ^ ({off} + (i + 3) * {sc})) * glean_m_;\n" ++
          s!"            h0 ^= ((p0 ^ (p0 >> 29)) ^ n0) * glean_m_;\n" ++
          s!"            h1 ^= ((p1 ^ (p1 >> 29)) ^ n1) * glean_m_;\n" ++
          s!"            h2 ^= ((p2 ^ (p2 >> 29)) ^ n2) * glean_m_;\n" ++
          s!"            h3 ^= ((p3 ^ (p3 >> 29)) ^ n3) * glean_m_;\n" ++
          s!"        } else if (n0 | n1 | n2 | n3) \{\n" ++
          s!"            if (n0) h0 ^= (glean_fold64(glean_k_, {off} + i * {sc}) ^ n0) * glean_m_;\n" ++
          s!"            if (n1) h1 ^= (glean_fold64(glean_k_, {off} + (i + 1) * {sc}) ^ n1) * glean_m_;\n" ++
          s!"            if (n2) h2 ^= (glean_fold64(glean_k_, {off} + (i + 2) * {sc}) ^ n2) * glean_m_;\n" ++
          s!"            if (n3) h3 ^= (glean_fold64(glean_k_, {off} + (i + 3) * {sc}) ^ n3) * glean_m_;\n" ++
          s!"        }\n"
      origDecl ++
      s!"    const {ut} *GLEAN_RESTRICT cur = (const {ut} *)((const unsigned char *)&glean_w_{worldName} + {off});\n" ++
      s!"    const uint64_t glean_k_ = UINT64_C({key}), glean_m_ = UINT64_C(0x9E3779B97F4A7C15);\n" ++
      s!"    size_t i = 0; uint64_t h0 = 0, h1 = 0, h2 = 0, h3 = 0;\n" ++
      s!"    for (; i + 4 <= {cells}; i += 4) \{\n" ++
      s!"        const {ut} n0 = cur[i], n1 = cur[i+1], n2 = cur[i+2], n3 = cur[i+3];\n" ++
      loopBody ++
      s!"    }\n" ++ tail ++
      s!"    const uint64_t hx = (h0 ^ h1) ^ (h2 ^ h3);\n" ++
      s!"    const uint64_t nh = hx ^ (hx >> 29);\n" ++
      s!"    glean_h_{worldName} ^= glean_hr_{worldName}_{r.name} ^ nh; glean_hr_{worldName}_{r.name} = nh;\n"
    else
      let ut := s!"uint{r.octets * 8}_t"
      let origDecl := if hasOrig then s!"    const {ut} orig_ = ({ut})({r.type})({numLitC orig});\n" else ""
      let nz0 (v : String) := if hasOrig then s!"({v} != orig_)" else s!"({v} != 0)"
      origDecl ++
      s!"    const unsigned char *GLEAN_RESTRICT p = (const unsigned char *)&glean_w_{worldName};\n" ++
      s!"    uint64_t nh = 0;\n" ++
      s!"    for (size_t i = 0; i < {cells}; i++) \{ {ut} nv; memcpy(&nv, p + {off} + i * {r.octets}, {r.octets}); if {nz0 "nv"} nh ^= glean_fold64(glean_fold64(UINT64_C({key}), {off} + i * {r.octets}), nv); }\n" ++
      s!"    glean_h_{worldName} ^= glean_hr_{worldName}_{r.name} ^ nh; glean_hr_{worldName}_{r.name} = nh;\n"

-- Collect `(worldName, regName)` pairs that actually invoke O(1) `glean_diff_one_*` in journeys.
mutual
private partial def collectOneDiffJo (laws : List Law) : Jo → List (String × String)
  | .go n _ _ =>
      match laws.find? (·.name == n) with
      | some l =>
          let ws := l.step.writes
          let touched := (laidAtWithDims l.place.regs l.place.counts 0).filter fun (r, _, _, _) => ws.contains r.name
          touched.filterMap fun (r, _, cells, ds) =>
            if ds.length == 1 && cells > 4 && (lawRegWriteIdxs r.name l.params l.step).isSome then
              some (l.place.name, r.name)
            else none
      | none => []
  | .each _ _ body | .round body => collectOneDiffJos laws body
private partial def collectOneDiffJos (laws : List Law) : List Jo → List (String × String)
  | [] => [] | j :: l => collectOneDiffJo laws j ++ collectOneDiffJos laws l
end

/-- Emit per-register dirty-diff helpers for `--journey-aot`:
    - Registers using O(1) single-slot `glean_diff_one_*` keep a shadow buffer `glean_sh_<W>` for O(1) delta updates.
    - All other registers use zero-shadow per-register `glean_hr_<W>_<r>` 4-wide rehash (halving `glean_fold64` work
      and eliminating shadow memory bandwidth while staying 100% bit-exact with `machine.c`!). -/
private def aotStandWorld (oneDiffRegs : List (String × String)) (p : Place) : String :=
  let key := nestName p.name
  let regs := laidAtWithDims p.regs p.counts 0
  let needShadow := regs.any fun (r, _, _, _) => oneDiffRegs.contains (p.name, r.name)
  let shDecl := if needShadow then s!"static {p.name} glean_sh_{p.name};\n" else ""
  let hrDecls := String.join (regs.filterMap fun (r, _, _, _) =>
    if oneDiffRegs.contains (p.name, r.name) then none
    else some s!"static uint64_t glean_hr_{p.name}_{r.name};\n")
  let regFns := String.join (regs.map fun (r, off, cells, ds) =>
    let soa2D := match (if p.soa then ds else []) with | [dY, dX] => some (dY.toNat, dX.toNat) | _ => none
    let fnQual := if cells ≤ 4 then "static inline GLEAN_UNUSED" else "static GLEAN_UNUSED"
    if oneDiffRegs.contains (p.name, r.name) then
      let oneFn := if ds.length == 1 && cells > 4 then aotDiffOneFn p.name key r off cells else ""
      s!"{fnQual} void glean_diff_{p.name}_{r.name}(void) \{\n" ++
      s!"    const unsigned char *GLEAN_RESTRICT p = (const unsigned char *)&glean_w_{p.name};\n" ++
      s!"    unsigned char *GLEAN_RESTRICT s = (unsigned char *)&glean_sh_{p.name};\n" ++
      s!"    uint64_t h = glean_h_{p.name};\n" ++
      aotDiffRegBody key r off cells soa2D ++
      s!"    glean_h_{p.name} = h;\n}\n" ++ oneFn
    else
      s!"{fnQual} void glean_diff_{p.name}_{r.name}(void) \{\n" ++
      aotRehashRegBody p.name key r off cells soa2D ++
      "}\n")
  let callAll := String.join (regs.map fun (r, _, _, _) => s!"    glean_diff_{p.name}_{r.name}();\n")
  s!"static {p.name} glean_w_{p.name};\n{shDecl}static uint64_t glean_h_{p.name};\n{hrDecls}" ++
  regFns ++
  s!"static GLEAN_UNUSED uint64_t glean_stand_{p.name}(void) \{\n{callAll}    return glean_h_{p.name};\n}\n"

mutual
private partial def Jo.cAot (laws : List Law) (d : String) (back : Bool) (k : Nat) (hasNested : Bool := false) : Jo → String
  | .go n b g => match laws.find? (·.name == n) with
    | some l =>
        let ws := l.step.writes
        let touched := (laidAtWithDims l.place.regs l.place.counts 0).filter fun (r, _, _, _) => ws.contains r.name
        let argMap := l.params.zip g
        let diffs := String.join (touched.map fun (r, _, cells, ds) =>
          if ds.length == 1 && cells > 4 then
            match lawRegWriteIdxs r.name l.params l.step with
            | some idxs =>
                String.join (idxs.map fun idxEx =>
                  let sub := substExMap argMap idxEx
                  s!" glean_diff_one_{l.place.name}_{r.name}((size_t)(int64_t)({bare (sub.c nowhere [])}));")
            | none => s!" glean_diff_{l.place.name}_{r.name}();"
          else s!" glean_diff_{l.place.name}_{r.name}();")
        let nestSync := if hasNested && l.place.nested then " glean_nest_h = glean_nest_settle(glean_n);" else ""
        let shArg := if l.place.shared.isEmpty then "" else s!", &glean_sh_n4_{l.place.name}"
        s!"{d}{n}{if b != back then "_back" else ""}(&glean_w_{l.place.name}{shArg}{String.join (g.map fun e => s!", (int64_t)({bare (e.c nowhere [])})")});{diffs}{nestSync} glean_stepped_fast({if back then 1 else 0});\n"
    | none => ""
  | .each x n body =>
    let x := if x == "" then s!"times{k}" else x
    let bS := bare (n.c nowhere [])
    if back then s!"{d}\{\n{d}    const int64_t end{k} = (int64_t)({bS});\n{d}    for (int64_t {cname x} = end{k}; {cname x}-- > 0;) \{\n{jocsAot laws (d ++ "        ") back (k + 1) hasNested body.reverse}{d}    }\n{d}}\n"
    else s!"{d}\{\n{d}    const int64_t end{k} = (int64_t)({bS});\n{d}    for (int64_t {cname x} = 0; {cname x} < end{k}; {cname x}++) \{\n{jocsAot laws (d ++ "        ") back (k + 1) hasNested body}{d}    }\n{d}}\n"
  | .round body => s!"{d}\{\n{d}    const uint64_t was{k} = glean_m.root[0];\n{jocsAot laws (d ++ "    ") back (k + 1) hasNested (if back then body.reverse else body)}{d}    glean_lost += glean_m.root[0] != was{k};\n{d}}\n"
private partial def jocsAot (laws : List Law) (d : String) (back : Bool) (k : Nat) (hasNested : Bool := false) : List Jo → String
  | [] => "" | j :: l => j.cAot laws d back k hasNested ++ jocsAot laws d back k hasNested l
end

/-- Self-contained AOT C journey driver (`--journey-aot` / `--law --opt --journey-aot`):
    executes compiled C laws forward & backward directly with demand-driven headers,
    O(1) single-slot & scalar-inlined dirty-register `standing()`/`seen` verification, and cached `glean_nest_h`. -/
def speakJourneyAot (worlds : List Place) (laws : List Law) (journeys : List Journey) : IO Unit := do
  for p in worlds do
    if let some m := p.wrong then throw (IO.userError m)
  for l in laws do
    if let some m := l.place.shut l.step l.named then throw (IO.userError m)
  if journeys.isEmpty then
    throw (IO.userError "there is no journey in it. a journey is written  journey name { law(numbers) ... }")
  let optMode := (← IO.getEnv "GLEAN_OPT").isSome
  let reaches := worlds.filter fun p => !p.nests.isEmpty
  let hasNested := !reaches.isEmpty
  let laid := worlds.filter fun p => p.regs.any (·.2 ≠ [])
  let top := "#pragma GCC diagnostic ignored \"-Wunused-function\"\n" ++ (if reaches.isEmpty then "" else "#define GLEAN_NEST_HERE\n#include \"nest.h\"\n")
  let said := printWorldsDedup worlds laws optMode
  let sharedDecls := String.join ((worlds.filter fun p => !p.shared.isEmpty).map fun p =>
    s!"static GLEAN_UNUSED const {p.name}_shared glean_sh_n4_{p.name};\n")
  let oneDiffRegs := (journeys.map fun j => collectOneDiffJos laws j.steps).flatten.eraseDups
  let stands := sharedDecls ++ String.join (laid.map (aotStandWorld oneDiffRegs))
  let resetWorlds := String.join (laid.map fun p =>
    let regs := laidAtWithDims p.regs p.counts 0
    let needShadow := regs.any fun (r, _, _, _) => oneDiffRegs.contains (p.name, r.name)
    let resetHr := String.join (regs.filterMap fun (r, _, _, _) =>
      if oneDiffRegs.contains (p.name, r.name) then none
      else some s!" glean_hr_{p.name}_{r.name} = 0;")
    if !worldHasNonZeroOrigin p then
      let shReset := if needShadow then s!" memset(&glean_sh_{p.name}, 0, sizeof glean_sh_{p.name});" else ""
      s!"    memset(&glean_w_{p.name}, 0, sizeof glean_w_{p.name});{shReset} glean_h_{p.name} = 0;{resetHr}\n"
    else
      let shReset := if needShadow then s!"    memcpy(&glean_sh_{p.name}, &glean_w_{p.name}, sizeof glean_w_{p.name});" else "   "
      s!"    memset(&glean_w_{p.name}, 0, sizeof glean_w_{p.name});\n" ++ initWorldOrigin p "    " ++
      s!"{shReset} glean_h_{p.name} = 0;{resetHr}\n")
  let zeroCheck := String.join (laid.map fun p => checkWorldOrigin p "all_zero")
  let standing := s!"static GLEAN_UNUSED uint64_t glean_standing(void) \{ return {if reaches.isEmpty then "0" else "glean_nest_settle(glean_n)"}{String.join (laid.map fun p => s!" ^ glean_stand_{p.name}()")}; }\n"
  let standingCur := s!"static inline GLEAN_UNUSED uint64_t glean_standing_cur(void) \{ return {if reaches.isEmpty then "0" else "glean_nest_h"}{String.join (laid.map fun p => s!" ^ glean_h_{p.name}")}; }\n"
  let cursorCode :=
    "#include <stdio.h>\n#include <string.h>\n" ++
    "static inline uint64_t glean_fold64(uint64_t h, uint64_t v) { h = (h ^ v) * UINT64_C(0x9E3779B97F4A7C15); return h ^ (h >> 29); }\n" ++
    "typedef struct { uint64_t root[1], clock[1], seen[1]; } glean_aot_cursor;\n" ++
    "static inline void glean_aot_step(glean_aot_cursor *w, int64_t delta) {\n" ++
    "    w->root[0] ^= (uint64_t)delta; w->clock[0] += 1u;\n" ++
    "    w->seen[0] += glean_fold64(glean_fold64(1u, w->root[0]), w->clock[0]);\n" ++
    "}\n" ++
    "static inline void glean_aot_step_back(glean_aot_cursor *w, int64_t delta) {\n" ++
    "    w->seen[0] -= glean_fold64(glean_fold64(1u, w->root[0]), w->clock[0]);\n" ++
    "    w->clock[0] -= 1u; w->root[0] ^= (uint64_t)delta;\n" ++
    "}\n"
  let goes := String.join (journeys.map fun j =>
    s!"static int glean_journey_{j.name}(void) \{\n" ++ resetWorlds ++
    (if reaches.isEmpty then "" else "    glean_n = glean_nest_new(); glean_nest_h = 0;\n" ++ String.join (reaches.map fun p => s!"    glean_nest_bind(&glean_w_{p.name}, glean_n);\n")) ++
    s!"    memset(&glean_m, 0, sizeof glean_m); glean_count = 0; glean_lost = 0;\n{jocsAot laws "    " false 0 hasNested j.steps}" ++
    s!"    const uint64_t seen = glean_m.seen[0], count = glean_count;\n{jocsAot laws "    " true 0 hasNested j.steps.reverse}" ++
    "    int all_zero = 1;\n" ++ zeroCheck ++
    s!"    const int ok = !glean_lost && !glean_m.root[0] && !glean_m.clock[0] && !glean_m.seen[0] && !glean_standing() && all_zero{if reaches.isEmpty then "" else " && !glean_nest_kept(glean_n)"};\n" ++
    (if reaches.isEmpty then "" else "    glean_nest_end(glean_n); glean_n = NULL; glean_nest_h = 0;\n") ++
    s!"    printf(\"{j.name}: %llu instructions, seen %016llx, %s\\n\", (unsigned long long)count, (unsigned long long)seen, ok ? \"returned\" : \"LOST\");\n    return !ok;\n}\n")
  let dispatch := String.join (journeys.map fun j =>
    s!"    \{ int ask = argc <= 1; for (int i = 1; i < argc; i++) ask |= !strcmp(argv[i], \"{j.name}\"); if (ask) bad |= glean_journey_{j.name}(); }\n")
  let main := "int main(int argc, char **argv) {\n    int bad = 0;\n" ++ dispatch ++ "    return bad;\n}\n"
  let code := top ++ headForAll worlds laws optMode ++ said ++ cursorCode ++ stands ++
    "static glean_aot_cursor glean_m; static uint64_t glean_count; static int glean_lost;\n" ++
    (if reaches.isEmpty then "" else "static glean_nest *glean_n; static uint64_t glean_nest_h;\n") ++ standing ++ standingCur ++
    "static inline GLEAN_UNUSED void glean_stepped_fast(int back) {\n    const uint64_t delta = glean_standing_cur() ^ glean_m.root[0];\n    if (back) glean_aot_step_back(&glean_m, (int64_t)delta); else { glean_aot_step(&glean_m, (int64_t)delta); glean_count++; }\n}\n" ++
    goes ++ main
  if let some outPath := (← IO.getEnv "GLEAN_OUT") then
    IO.FS.writeFile outPath code
  else
    IO.print code

end glean
