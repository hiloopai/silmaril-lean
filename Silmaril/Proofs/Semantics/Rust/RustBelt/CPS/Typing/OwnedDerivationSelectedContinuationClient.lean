module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.SelectedContinuationClient.Defs

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SelectedContinuationClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation
open CPS.Typing.OwnedDerivation.SelectedContinuationClient

private theorem jump_arguments {scope : List String} {T : OwnedDerivation.Context} {p : Expr}
    (first : JumpArgument scope T p) (b : Bool) :
    ∀ i : Fin 2, JumpArgument scope T (paths p b)[i.val] := by
  intro i
  by_cases zero : i.val = 0
  · have eq : i = (0 : Fin 2) := Fin.ext zero
    subst i
    exact first
  · have eq : i = (1 : Fin 2) := Fin.ext (by have inside := i.isLt; omega)
    subst i
    exact .value (Typing.boolLiteral b)

theorem derived : MainDerivation "ret" code := by
  intro root
  let L : LocalCtx := [(root, [])]
  unfold code
  apply Body.new (n := 2) (by decide)
  apply Body.letContRecSelect (entryL := L) #v["data", "flag"] 1 input arms
    (by decide) (by decide) (by simp)
  · intro p mem
    have eq : p = .var "frame" := by
      simpa [TargetContract.captures, ContextTemplate.captures, input, frame, TemplatePath.captured,
        or_self, eq_comm] using mem
    rw [eq]
    exact .var (by decide)
  · intro b
    cases b
    · unfold arms allocate
      change Body "ret" L ["loop", "data", "flag", "frame", "ret"] [frame] _
        [LocalTarget.selectBool "loop" L (1 : Fin 2) input] L
      apply Body.new (n := 1) (by decide)
      refine Body.jumpSelect (paths (.var "fresh") true) true rfl
        (jump_arguments (.var (by decide)) true) (by decide) List.mem_cons_self (.refl _) ?_
      change ContextIncl L [] [data "fresh", frame] [frame, data "fresh"]
      exact .perm (.swap _ _ _)
    · unfold arms dispose
      simp [input, ContextTemplate.plug, TemplatePath.instantiate]
      change Body "ret" L ["loop", "data", "flag", "frame", "ret"] [frame, data "data"] _
        [LocalTarget.selectBool "loop" L (1 : Fin 2) input] L
      apply Body.delete (ty := .uninit 1) (by decide) (.perm (.swap _ _ _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · refine Body.jumpSelect (paths (.lit .poison) false) false rfl
      (jump_arguments (.value (.lit .poison)) false) (by decide) List.mem_cons_self (.refl _) ?_
    exact .perm (.refl _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.SelectedContinuationClient
