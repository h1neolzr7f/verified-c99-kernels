/-!
# VeriCKernels.VeriC — Verified Flat-C99 Kernel IR & Certified Emitter

Defines a pure, zero-allocation, branchless fixed-width C99 expression IR (`Expr64`, `Expr32`)
with exact Lean 4 operational semantics (`eval`) and deterministic structure-preserving C99
code generation (`emitFn64`, `emitFn32`, `emitUInt32Table`).

Every arithmetic and shift operation matches C99 unsigned wrapping semantics (`uint64_t` / `uint32_t`)
with explicit shift masks (`s &&& 63` / `s &&& 31`) to guarantee zero undefined behavior (UB).
-/

namespace VeriCKernels.VeriC

/-- Flat SSA-friendly 64-bit unsigned expression IR (De Bruijn indexed environment). -/
inductive Expr64 where
  | var   : Nat → Expr64
  | const : UInt64 → Expr64
  | add   : Expr64 → Expr64 → Expr64
  | sub   : Expr64 → Expr64 → Expr64
  | mul   : Expr64 → Expr64 → Expr64
  | band  : Expr64 → Expr64 → Expr64
  | bor   : Expr64 → Expr64 → Expr64
  | bxor  : Expr64 → Expr64 → Expr64
  | shl   : Expr64 → UInt64 → Expr64   -- constant shift in [0, 63]
  | shr   : Expr64 → UInt64 → Expr64   -- constant shift in [0, 63]
  | letB  : Expr64 → Expr64 → Expr64   -- pushes bound value at index 0
  deriving Repr, BEq

/-- Exact operational semantics of `Expr64` under wrapping 64-bit unsigned arithmetic. -/
def Expr64.eval (env : List UInt64) : Expr64 → UInt64
  | .var i       => env.getD i 0
  | .const c     => c
  | .add a b     => a.eval env + b.eval env
  | .sub a b     => a.eval env - b.eval env
  | .mul a b     => a.eval env * b.eval env
  | .band a b    => a.eval env &&& b.eval env
  | .bor a b     => a.eval env ||| b.eval env
  | .bxor a b    => a.eval env ^^^ b.eval env
  | .shl a s     => a.eval env <<< (s &&& 63)
  | .shr a s     => a.eval env >>> (s &&& 63)
  | .letB v body => body.eval (v.eval env :: env)

/-- Flat SSA-friendly 32-bit unsigned expression IR (with widening 64-bit mulhi support). -/
inductive Expr32 where
  | var    : Nat → Expr32
  | const  : UInt32 → Expr32
  | add    : Expr32 → Expr32 → Expr32
  | sub    : Expr32 → Expr32 → Expr32
  | mul    : Expr32 → Expr32 → Expr32
  | band   : Expr32 → Expr32 → Expr32
  | bor    : Expr32 → Expr32 → Expr32
  | bxor   : Expr32 → Expr32 → Expr32
  | shl    : Expr32 → UInt32 → Expr32
  | shr    : Expr32 → UInt32 → Expr32
  | mulShr : Expr32 → UInt64 → UInt64 → Expr32  -- ((uint64_t)a * magic) >> shift, truncated to uint32_t
  | mulAddShr : Expr32 → UInt64 → UInt32 → Expr32 -- 33-bit Granlund-Montgomery: t=mulhi(a,m); (t + ((a-t)>>1)) >> sh
  | letB   : Expr32 → Expr32 → Expr32
  deriving Repr, BEq

/-- Exact operational semantics of `Expr32`. -/
def Expr32.eval (env : List UInt32) : Expr32 → UInt32
  | .var i             => env.getD i 0
  | .const c           => c
  | .add a b           => a.eval env + b.eval env
  | .sub a b           => a.eval env - b.eval env
  | .mul a b           => a.eval env * b.eval env
  | .band a b          => a.eval env &&& b.eval env
  | .bor a b           => a.eval env ||| b.eval env
  | .bxor a b          => a.eval env ^^^ b.eval env
  | .shl a s           => a.eval env <<< (s &&& 31)
  | .shr a s           => a.eval env >>> (s &&& 31)
  | .mulShr a m s      => (((a.eval env).toUInt64 * m) >>> (s &&& 63)).toUInt32
  | .mulAddShr a m sh  =>
      let v := a.eval env
      let t := ((v.toUInt64 * m) >>> 32).toUInt32
      (t + ((v - t) >>> 1)) >>> (sh &&& 31)
  | .letB v body       => body.eval (v.eval env :: env)

private def hexDigit (n : Nat) : Char :=
  match n % 16 with
  | 0 => '0' | 1 => '1' | 2 => '2' | 3 => '3'
  | 4 => '4' | 5 => '5' | 6 => '6' | 7 => '7'
  | 8 => '8' | 9 => '9' | 10 => 'a' | 11 => 'b'
  | 12 => 'c' | 13 => 'd' | 14 => 'e' | _ => 'f'

def toHex64 (v : UInt64) : String :=
  let rec go (k : Nat) (x : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (x / 16) (hexDigit x :: acc)
  "0x" ++ String.ofList (go 16 v.toNat []) ++ "ULL"

def toHex32 (v : UInt32) : String :=
  let rec go (k : Nat) (x : Nat) (acc : List Char) : List Char :=
    match k with
    | 0 => acc
    | k' + 1 => go k' (x / 16) (hexDigit x :: acc)
  "0x" ++ String.ofList (go 8 v.toNat []) ++ "U"

/-- Emit pure expression string for `Expr64` given De Bruijn variable names. -/
private def emitExpr64 (names : List String) : Expr64 → (List String × String)
  | .var i       => ([], names.getD i "0ULL")
  | .const c     => ([], toHex64 c)
  | .add a b     =>
      let (sa, ea) := emitExpr64 names a
      let (sb, eb) := emitExpr64 names b
      (sa ++ sb, s!"({ea} + {eb})")
  | .sub a b     =>
      let (sa, ea) := emitExpr64 names a
      let (sb, eb) := emitExpr64 names b
      (sa ++ sb, s!"({ea} - {eb})")
  | .mul a b     =>
      let (sa, ea) := emitExpr64 names a
      let (sb, eb) := emitExpr64 names b
      (sa ++ sb, s!"({ea} * {eb})")
  | .band a b    =>
      let (sa, ea) := emitExpr64 names a
      let (sb, eb) := emitExpr64 names b
      (sa ++ sb, s!"({ea} & {eb})")
  | .bor a b     =>
      let (sa, ea) := emitExpr64 names a
      let (sb, eb) := emitExpr64 names b
      (sa ++ sb, s!"({ea} | {eb})")
  | .bxor a b    =>
      let (sa, ea) := emitExpr64 names a
      let (sb, eb) := emitExpr64 names b
      (sa ++ sb, s!"({ea} ^ {eb})")
  | .shl a s     =>
      let (sa, ea) := emitExpr64 names a
      (sa, s!"({ea} << {(s &&& 63).toNat}U)")
  | .shr a s     =>
      let (sa, ea) := emitExpr64 names a
      (sa, s!"({ea} >> {(s &&& 63).toNat}U)")
  | .letB v body =>
      let tmp := s!"t{names.length}"
      let (sv, ev) := emitExpr64 names v
      let (sb, eb) := emitExpr64 (tmp :: names) body
      (sv ++ [s!"    uint64_t {tmp} = {ev};"] ++ sb, eb)

/-- Emit a self-contained static inline C99 function `uint64_t <fnName>(uint64_t x)`. -/
def emitFn64 (fnName : String) (e : Expr64) : String :=
  let (stmts, ret) := emitExpr64 ["x"] e
  let body := String.intercalate "\n" (stmts ++ [s!"    return {ret};"])
  s!"static inline uint64_t {fnName}(uint64_t x) \{\n{body}\n}\n"

private def emitExpr32 (names : List String) : Expr32 → (List String × String)
  | .var i        => ([], names.getD i "0U")
  | .const c      => ([], toHex32 c)
  | .add a b      =>
      let (sa, ea) := emitExpr32 names a
      let (sb, eb) := emitExpr32 names b
      (sa ++ sb, s!"({ea} + {eb})")
  | .sub a b      =>
      let (sa, ea) := emitExpr32 names a
      let (sb, eb) := emitExpr32 names b
      (sa ++ sb, s!"({ea} - {eb})")
  | .mul a b      =>
      let (sa, ea) := emitExpr32 names a
      let (sb, eb) := emitExpr32 names b
      (sa ++ sb, s!"({ea} * {eb})")
  | .band a b     =>
      let (sa, ea) := emitExpr32 names a
      let (sb, eb) := emitExpr32 names b
      (sa ++ sb, s!"({ea} & {eb})")
  | .bor a b      =>
      let (sa, ea) := emitExpr32 names a
      let (sb, eb) := emitExpr32 names b
      (sa ++ sb, s!"({ea} | {eb})")
  | .bxor a b     =>
      let (sa, ea) := emitExpr32 names a
      let (sb, eb) := emitExpr32 names b
      (sa ++ sb, s!"({ea} ^ {eb})")
  | .shl a s      =>
      let (sa, ea) := emitExpr32 names a
      (sa, s!"({ea} << {(s &&& 31).toNat}U)")
  | .shr a s      =>
      let (sa, ea) := emitExpr32 names a
      (sa, s!"({ea} >> {(s &&& 31).toNat}U)")
  | .mulShr a m s =>
      let (sa, ea) := emitExpr32 names a
      (sa, s!"(uint32_t)(((uint64_t){ea} * {toHex64 m}) >> {(s &&& 63).toNat}U)")
  | .mulAddShr a m sh =>
      let (sa, ea) := emitExpr32 names a
      let tv := s!"mv{names.length}"
      let tt := s!"mt{names.length}"
      let s1 := s!"    uint32_t {tv} = {ea};"
      let s2 := s!"    uint32_t {tt} = (uint32_t)(((uint64_t){tv} * {toHex64 m}) >> 32U);"
      (sa ++ [s1, s2], s!"(({tt} + (({tv} - {tt}) >> 1U)) >> {(sh &&& 31).toNat}U)")
  | .letB v body  =>
      let tmp := s!"t{names.length}"
      let (sv, ev) := emitExpr32 names v
      let (sb, eb) := emitExpr32 (tmp :: names) body
      (sv ++ [s!"    uint32_t {tmp} = {ev};"] ++ sb, eb)

/-- Emit a self-contained static inline C99 function `uint32_t <fnName>(uint32_t x)`. -/
def emitFn32 (fnName : String) (e : Expr32) : String :=
  let (stmts, ret) := emitExpr32 ["x"] e
  let body := String.intercalate "\n" (stmts ++ [s!"    return {ret};"])
  s!"static inline uint32_t {fnName}(uint32_t x) \{\n{body}\n}\n"

/-- Emit a `static const uint32_t <name>[N]` lookup table directly from a verified Lean function. -/
def emitUInt32Table (name : String) (n : Nat) (f : Nat → UInt32) : String :=
  let entries := (List.range n).map (fun i => toHex32 (f i))
  let rec chunk8 : List String → List String
    | [] => []
    | x :: rest =>
        let xs := x :: rest
        let row := "    " ++ String.intercalate ", " (xs.take 8)
        row :: chunk8 (xs.drop 8)
  termination_by l => l.length
  decreasing_by
    simp only [List.length_drop, List.length_cons]
    omega
  let body := String.intercalate ",\n" (chunk8 entries)
  s!"static const uint32_t {name}[{n}] = \{\n{body}\n};\n"

end VeriCKernels.VeriC
