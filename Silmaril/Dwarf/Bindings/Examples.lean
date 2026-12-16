module
import Silmaril.Dwarf.Bindings.Thms

/-! A local `x` inside an inline expansion. The physical function also has an `x`. -/
open Silmaril.Dwarf.Bindings

namespace Silmaril.Dwarf.Bindings.Examples

private def idAt (offset : Nat) : DieId := ⟨0, offset⟩
private def mainFn : Entity := ⟨idAt 1, idAt 1⟩
private def plusOne : Entity := ⟨idAt 3, idAt 30⟩
private def innerX : Entity := ⟨idAt 4, idAt 31⟩
private def mainScope : Scope := .subprogram mainFn [⟨40, 90⟩]
private def inlineScope : Scope := .inlined mainScope plusOne [⟨70, 80⟩, ⟨50, 56⟩]
private def block : Scope := .lexical inlineScope (idAt 5) [⟨70, 76⟩, ⟨50, 54⟩]

private def outer : Binding :=
  ⟨⟨idAt 2, idAt 2⟩, .parameter, some "x", mainScope, .whole⟩
private def inner : Binding := ⟨innerX, .variable, some "x", block, .skip 2⟩
private def rows : Result (List Binding) := .ok [outer, inner]
private def key : Key := .source (idAt 31)

/-- The IR assignment computes x from the function argument. -/
private def reference (arg : Nat) : Result (Observation Nat) :=
  .ok ⟨[plusOne, mainFn], innerX, .variable, arg + 1⟩

/-- The machine description says to read register 7 for this concrete DIE. -/
private def recover (regs : Nat → Result Nat) (b : Binding) : Result Nat :=
  if b.entity.die = idAt 4 then regs 7 else .error .unsupported

private def machine (r7 : Nat) (reg : Nat) : Result Nat :=
  if reg = 7 then .ok r7 else .error .unavailable

deriving instance DecidableEq for Except

private theorem selected : lookup rows 72 key = .ok inner := by decide +kernel

/-- For all IR inputs and register states, this binding is truthful exactly on this invariant. -/
private theorem bindingCorrect (arg reg : Nat) :
    Correct rows 72 key (recover (machine reg)) (reference arg) ↔ arg + 1 = reg := by
  have read : recover (machine reg) inner = .ok reg := by rfl
  rw [correct_iff_of_lookup selected read]
  simp [reference, Binding.observe, inner, block, inlineScope, mainScope, Scope.frames]

example : validate rows 72 key (recover (machine 8)) (reference 8) = .error .mismatch :=
  by decide +kernel
example : validate rows 72 key (recover (machine 9))
    (.ok ⟨[mainFn], innerX, .variable, 9⟩) = .error .mismatch := by decide +kernel
example : validate rows 72 key (fun _ => .error .incomplete) (reference 8) =
    .error .incomplete := by decide +kernel
example : validate rows 72 key (recover (machine 9)) (.error .unavailable) =
    .error .unavailable := by decide +kernel

example : lookup (.ok [{ outer with name := some "" }]) 72 (.name "") = .error .absent :=
  by decide +kernel
example : lookup rows 72 (.name "x") = .error .ambiguous := by decide +kernel
example : lookup rows 50 key = .ok inner := by decide +kernel
example : lookup rows 71 key = .error .absent := by decide +kernel
example : lookup rows 76 key = .error .absent := by decide +kernel
example : lookup (.error .unsupported) 72 key = .error .unsupported := by decide +kernel
example : lookup (.ok [inner, inner]) 72 key = .error .invalid := by decide +kernel
example : lookup (.ok [{ inner with start := .skip 7 }]) 72 key = .error .invalid :=
  by decide +kernel
example : lookup (.ok [{ inner with start := .ranges [⟨69, 73⟩] }]) 72 key =
    .error .invalid := by decide +kernel
example : lookup (.ok [{ outer with owner := .subprogram mainFn [⟨40, 91⟩] }, inner])
    72 key = .error .invalid := by decide +kernel
example : Ranges.Valid [⟨40, 50⟩, ⟨42, 42⟩] := by decide +kernel
example : ¬ Ranges.Valid [⟨40, 50⟩, ⟨49, 55⟩] := by decide +kernel

private def site : CallSite :=
  ⟨idAt 6, block, .direct (idAt 20), some 74, some 76, false⟩
private def tail : CallSite :=
  ⟨idAt 7, mainScope, .direct (idAt 1), some 88, none, true⟩

/-- A return PC may already lie outside the enclosing lexical block. -/
private theorem callCorrect : CorrectCall (.ok [site, tail]) (.returnAddress 76)
    (.ok ⟨idAt 6, [plusOne, mainFn], idAt 20, false⟩) :=
  (validateCall_iff ..).mp (by decide +kernel)

example : lookupCall (.ok [site, tail]) (.instruction 76) = .error .absent := by decide +kernel
example : lookupCall (.ok [site, tail]) (.instruction 88) = .ok tail := by decide +kernel
example : lookupCall (.ok [site, tail]) (.returnAddress 88) = .error .absent := by decide +kernel
example : lookupCall (.ok [site, { tail with returnPc := some 76 }]) (.returnAddress 76) =
    .error .ambiguous := by decide +kernel
example : validateCall (.ok [{ tail with origin := .indirect (idAt 2) }]) (.instruction 88)
    (.ok ⟨idAt 7, [mainFn], idAt 2, true⟩) = .error .unsupported := by decide +kernel
example : validateCall (.ok [tail]) (.instruction 88)
    (.ok ⟨idAt 7, [mainFn], idAt 1, false⟩) = .error .mismatch := by decide +kernel

private def callMark : Coordinates := ⟨.call plusOne.die, some 0, 12, 0⟩
private def files (i : Nat) : Result String := if i = 0 then .ok "main.c" else .error .invalid

example : callMark.resolve .section214 files false = .error .incomplete := by decide +kernel
example : callMark.resolve .dwarf5Primary files true = .error .incomplete := by decide +kernel
example : callMark.resolve .dwarf5Primary files false =
    .ok ⟨.call plusOne.die, "main.c", 12, none⟩ := by decide +kernel
example : compareWith (callMark.resolve .dwarf5Primary files false)
    (.ok ⟨.declaration plusOne.die, "main.c", 12, none⟩) = .error .mismatch := by decide +kernel

end Silmaril.Dwarf.Bindings.Examples
