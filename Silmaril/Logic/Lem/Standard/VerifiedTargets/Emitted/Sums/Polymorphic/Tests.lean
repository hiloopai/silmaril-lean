module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic.Thms
import Silmaril.Logic.Lem.Shallow.Notation
import all Init.Data.Repr
meta import Lean.Util.CollectAxioms

/-! # Independent type variables and binding in the kernel propositions -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic
open Core
open scoped Core Shallow
set_option maxRecDepth 65536
set_option maxHeartbeats 8000000

namespace Controls
open Comparison (comp)

def swapped : Law :=
  let σ := Fin.cases (.param 2) (Fin.cases (.param 3) (args 0 1))
  .all F (.all G (.all (.param 2) (.all (.param 3) (.eq
    (lem_app% (call .cmp σ) [.var 2, .var 3, .app (call .left (args 2 0)) (.var 1),
      .app (call .left (args 3 1)) (.var 0)]) (lem_app% (.var 2) [.var 1, .var 0])))))

def collapsed : Quantified.Closed fragment 2 :=
  let A := Ty.param (0 : Fin 2)
  let B := Ty.param (1 : Fin 2)
  let σ := Fin.cases A (Fin.cases B (args₂ A B))
  .all (comp A B) (.all (comp A B) (.all A (.all B (.eq
    (lem_app% (call .cmp σ) [.var 3, .var 2, .app (call .left (args₂ A A)) (.var 1),
      .app (call .left (args₂ B B)) (.var 0)]) (lem_app% (.var 3) [.var 1, .var 0])))))

def scope : Law :=
  .all F (.all G (.all (.param 1) (.all (.param 0) (.eq
    (lem_app% (call .cmp .param) [.var 3, .var 2, .app (call .left (args 0 2)) (.var 0),
      .app (call .left (args 1 3)) (.var 1)]) (lem_app% (.var 3) [.var 0, .var 1])))))

/-- Two variables of the same type. The occurrence lists cannot
distinguish these propositions, but the de Bruijn indices do. -/
def capture (inner : Bool) : Law :=
  .all F (.all G (.all (.param 0) (.all (.param 0) (.all (.param 1) (
    let x := if inner then Term.var 1 else Term.var 2
    .eq (lem_app% (call .cmp .param) [.var 4, .var 3, .app (call .left (args 0 2)) x,
      .app (call .left (args 1 3)) (.var 0)]) (lem_app% (.var 4) [x, .var 0]))))))

def oneSided : Quantified.Closed fragment 0 :=
  let B := comp .bool .bool
  let l := call .left (args₂ .bool .bool)
  .all B (.all B (.all .bool (.all .bool (.all .bool (.eq
    (lem_app% (call .cmp (args₄ .bool .bool .bool .bool))
      [.var 4, .var 3, .app l (.var 2), .app l (.var 0)]) (lem_app% (.var 4) [.var 1, .var 0]))))))

theorem refuted {w} (L : Inputs w) (z : Saved L) (ok : w.rules.isSome) :
    ¬ (oneSided.term operators).close.holds (interpretation L z) := by
  let _ := w.types
  intro h
  let M := model L (w.runtime _ z.sym)
  have all := (oneSided.eval_iff operators M Fin.elim0 (logical L _ _ _) (fun i => i.elim0)).mp
    (h Fin.elim0 (fun i => i.elim0))
  let f : Bool → Bool → Comparison.O w := fun x _ => L.order.view.symm (.up (if x then .lt else .gt))
  have heq := all f f true false true
  change sumAt L z .bool .bool .bool .bool f f (packAt L .bool .bool (.inl true))
    (packAt L .bool .bool (.inl true)) = f false true at heq
  erw [ground L z ok] at heq
  exact Ordering.noConfusion (congrArg ULift.down (L.order.view.symm.injective heq))

def streams (isa : Bool) :=
  [fields isa swapped, fields isa collapsed, fields isa scope, fields isa (capture false), fields isa (capture true),
    "not" :: fields isa oneSided]

theorem changes (isa) :
    ((streams isa).take 3).all (fun xs => (readLaw isa Row.ll.law xs).isNone) := by
  cases isa <;> lem_rfl

theorem captured (isa) :
    readLaw isa (capture false) (fields isa (capture true)) = some ((capture true).term operators) ∧
      fields isa (capture true) ≠ fields isa (capture false) := by
  constructor
  · apply (Quantified.read_iff ..).mpr
    cases isa <;> exact ⟨by lem_rfl, rfl⟩
  · cases isa <;> decide +kernel

theorem rejects_capture (isa) :
    readLaw isa (capture false) (fields isa (capture true)) ≠ some ((capture false).term operators) :=
  fun eq => (captured isa).2 (Quantified.read_exact eq).1.symm

/-- These malformed streams are Lean-side mutations.
The final variable of LL must have index 0 in a context of length 4. -/
private theorem malformed (isa) :
    let xs := fields isa Row.ll.law
    [xs.set (xs.idxOf "param" + 1) "4", xs.set (xs.length - 1) "4",
     xs.set (xs.length - 1) "1", xs.set (xs.idxOf "const" + 1) "Other", xs ++ ["bound", "0"]].all
      (fun ys => (readLaw isa Row.ll.law ys).isNone) := by
  cases isa <;> lem_rfl

theorem read_refutation (isa) :
    readLaw isa oneSided (fields isa oneSided) = some (oneSided.term operators) := by
  apply (Quantified.read_iff ..).mpr
  cases isa <;> exact ⟨by lem_rfl, rfl⟩

run_elab do
  for thm in [``Quantified.read_exact, ``Quantified.read_reduct, ``Quantified.Law.transfer,
      ``typed_key_injective, ``assignment_iff, ``principal_iff, ``simultaneous, ``specializes, ``hol4_iff,
      ``isabelle_iff, ``decode_map, ``refuted, ``changes, ``captured, ``rejects_capture, ``malformed, ``read_refutation] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Controls
end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Sums.Polymorphic
