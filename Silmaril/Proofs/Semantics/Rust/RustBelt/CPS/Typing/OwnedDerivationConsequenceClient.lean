module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.ConsequenceClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms

public section

namespace Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ConsequenceClient

open Silmaril.Semantics.Rust.RustBelt
open CPS Typing OwnedDerivation
open Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ConsequenceClient

theorem offered_lookup_requires_conversion (L : LocalCtx) :
    ¬ LocalTargets.Lookup [LocalTarget.framed "dispose" L (expectedSlots)] "dispose" L offeredSlots := by
  intro lookup
  have equal := List.mem_singleton.mp lookup
  have contracts := congrArg (fun target : LocalTarget => Sigma.mk target.arity target.contract) equal
  have same : (TargetContract.fixed (.framed offeredSlots [])) = .fixed (.framed expectedSlots []) :=
    eq_of_heq (Sigma.mk.inj contracts).2
  have slots := congrArg (fun input : LocalContract 2 =>
    match input with | .framed slots _ => slots.toList | .template _ => []) (TargetContract.fixed.inj same)
  cases slots

theorem consequence_client_derived : MainDerivation "return" body := by
  intro root
  let L : LocalCtx := [(root, [])]
  unfold body
  apply Body.letCont (entryL := L) #v["product", "spare"] expectedSlots
    (by decide) (by decide) (by simp)
  · simp [argumentContext, expectedSlots]
    unfold disposeBody exitBody
    apply Body.delete (ty := .uninit 2) (by decide) (.perm (.swap _ _ _))
    apply Body.delete (ty := .initialized packedLayout) (by decide) (.perm (.refl _))
    apply Body.new (n := 0) (by decide)
    exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)
  · apply Body.new (n := 2) (by decide)
    apply Body.new (n := 1) (by decide)
    apply Body.sumUnit (variants := [.unit, .unit]) (tag := 1) (by decide) rfl (.refl _)
    apply Body.boolLiteral true (by decide)
    apply Body.ifBool (.var (by decide)) List.mem_cons_self
    · apply Body.releaseValue (p := .var "flag") (ty := .boolean) (.perm (.refl _))
      apply Body.contConsequence (offered := [LocalTarget.framed "dispose" L (offeredSlots)])
      · intro target member
        rcases List.mem_singleton.mp member with rfl
        exact ⟨expectedSlots, List.mem_cons_self, .cons (.packUnit tagLayout) (.cons (.refl _) .nil)⟩
      · apply Body.jumpLocal #v["tag", "frame"] (by simp) (by decide) List.mem_cons_self (.refl _)
        simp [argumentContext, offeredSlots, tagLayout]
        exact .cons (.perm (.refl _)) (.cons (.perm (.refl _)) .nil)
    · apply Body.releaseValue (p := .var "flag") (ty := .boolean) (.perm (.refl _))
      unfold directCleanup exitBody
      apply Body.delete (ty := .initialized tagLayout) (by decide) (.perm (.refl _))
      apply Body.delete (ty := .uninit 2) (by decide) (.perm (.refl _))
      apply Body.new (n := 0) (by decide)
      exact Body.jump (ty := .uninit 0) (by decide) (by decide) (.inr rfl) (.refl _)

end Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.ConsequenceClient
