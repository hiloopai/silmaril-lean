module

public import Silmaril.Semantics.SparcTso.Execution.Defs

/-!
# SPARC TSO: litmus pomsets of §3.4

Concrete pomsets for the IRIW, Dekker and Peterson discussions of Kavanagh–Brookes
(arXiv:1711.00931v4) §3.4, over the locations `L4` and values `ℕ` of
`ExecutionExamples`. Threads are padded with `δ` to the five events of
`ExecutionExamples.twoThreads`; `⟦δ⟧` is the unit of `◁`.
-/

@[expose] public section

namespace Silmaril.Semantics.SparcTso.ExecutionExamples

open L4

/-- A Peterson-shaped TSO pomset whose reads agree with a sequentially consistent
run: `x̄:=1 → x:=1 → x=2 → δ → δ` in parallel with `x̄:=2 → x:=2 → x=2 → δ → δ`.
It is executable from the intended initial state (`petersonOk_exec`), so that state
does not make the Peterson claim vacuous. -/
abbrev petersonOk : Pomset.{0} (Act L4 ℕ) :=
  twoThreads fun t i => match t, i with
    | false, 0 => .bufWrite x 1 | false, 1 => .write x 1 | false, 2 => .read x 2
    | true, 0 => .bufWrite x 2 | true, 1 => .write x 2 | true, 2 => .read x 2
    | _, _ => .skip

/-- `[x̄:=1, x:=1, x̄:=2, x:=2, x=2, x=2, δ, δ, δ, δ]`. -/
def petersonOkΛ : List (Slot petersonOk) :=
  [(false, 0), (false, 1), (true, 0), (true, 1), (false, 2), (true, 2), (false, 3), (false, 4),
    (true, 3), (true, 4)].map .inl

/-- The intended Peterson initial state restricted to `x`: `[x:v, x̄:v₀]`. -/
def xAt (v : ℕ) : BState L4 ℕ
  | .glob .x => some v
  | .buf .x => some .zero
  | _ => none

/-- `k` threads of `n` actions each: events `(t, i)`, ordered by `i` within each
thread `t` and unordered across threads. -/
abbrev threads (k n : ℕ) (lbl : Fin k → Fin n → Act L4 ℕ) : Pomset.{0} (Act L4 ℕ) where
  E := Fin k × Fin n
  lt a b := a.1 = b.1 ∧ a.2 < b.2
  lt_irrefl _ h := lt_irrefl _ h.2
  lt_trans h h' := ⟨h.1.trans h'.1, h.2.trans h'.2⟩
  label e := lbl e.1 e.2

/-- The value thread `t` writes in the Peterson example: `1` for thread `0`, `2` for
thread `1`. -/
def petA : Fin 2 → ℕ
  | 0 => 1
  | 1 => 2

/-- The Peterson pomset of §3.4 that the paper shows is not executable:
`x̄:=1 → x:=1 → x=2` in parallel with `x̄:=2 → x:=2 → x=1`. Thread `t` writes
`petA t` and reads the other thread's value `petA (t + 1)`. -/
abbrev peterson₂ : Pomset.{0} (Act L4 ℕ) :=
  threads 2 3 fun t i => match i with
    | 0 => .bufWrite x (petA t)
    | 1 => .write x (petA t)
    | 2 => .read x (petA (t + 1))

/-- The IRIW pomset of §3.4 that the paper shows is not executable: the writers
`x̄:=1 → x:=1` and `ȳ:=1 → y:=1`, and the readers `x=1 → y=0` and `y=1 → x=0`. -/
abbrev iriw : Pomset.{0} (Act L4 ℕ) :=
  threads 4 2 fun t i =>
    (![![.bufWrite x 1, .write x 1], ![.bufWrite y 1, .write y 1], ![.read x 1, .read y 0],
      ![.read y 1, .read x 0]] : Fin 4 → Fin 2 → Act L4 ℕ) t i

/-- Equality of values as a Boolean relation, for the test `e₁ = e₂`. -/
def natEq (u v : ℕ) : Bool := decide (u = v)

/-- A Dekker thread: `a := 1; if b = 0 then c := 1 else skip`. -/
def dekkerThread (a b c : L4) : Cmd L4 ℕ :=
  .seq (.assign a (.val 1)) (.ite (.rel natEq (.var b) (.val 0)) (.assign c (.val 1)) .skip)

/-- The Dekker program of §1 and §3.4:
`(x := 1; if y = 0 then z := 1 else skip) ∥ (y := 1; if x = 0 then w := 1 else skip)`. -/
def dekker : Cmd L4 ℕ := .par (dekkerThread .x .y .z) (dekkerThread .y .x .w)

end Silmaril.Semantics.SparcTso.ExecutionExamples
