module

public import Consumers
meta import Lean.Util.CollectAxioms

/-! # All paired HOL4 consumers, conditional on the equations read from HOL4 -/

public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
open NativeFields HOL4.FromLem
attribute [local irreducible] Shallow.MaybeClaims.Whole.linked

variable {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
  (K : HOL4.KernelModel O) (std : @HOL4.FromLem.Standard _ world.types B K.families) {xs : Fields}

include std in
theorem bool_sat (hit : xs ∈ booleans) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (S := S) (Δ := []) (Boolean.globals B) (boolClaim hit).2.checked.term (fun i => i.elim0)).lower :=
  (Boolean.hol4_iff B (boolClaim hit).2.checked K std).mpr (holds _)

theorem order_sat (hit : xs ∈ ordering) (names : Order.declared B S)
    (tags : ∀ r ∈ Order.ctors, (Instances.closedHOL4 (Order.declaredGlobals B S) (K.restrict S) std).agrees
      (Order.model orderInputs.view) r)
    (laws : ∀ b ∈ Order.nativeRows, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (Order.declaredGlobals B S)).lower) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) (Order.declaredGlobals B S) (orderClaim hit).2.checked.term (fun i => i.elim0)).lower :=
  (Order.declared_iff B S names (orderClaim hit).2 K std tags (Order.nativeRows_eq ▸ laws)).mpr (holds _)

theorem option_sat (hit : xs ∈ options) (names : Options.declared B S)
    (tags : ∀ r ∈ Options.constructors, (Instances.closedHOL4 (Options.declaredGlobals B S) (K.restrict S) std).agrees
      (Options.model optionInputs.view) r)
    (laws : ∀ b ∈ Options.nativeRows, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (Options.declaredGlobals B S)).lower) :
    (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) (Options.declaredGlobals B S) (optionClaim hit).2.checked.term (fun i => i.elim0)).lower :=
  (Options.declared_iff B S names (optionClaim hit).2 K std tags (Options.nativeRows_eq ▸ laws)).mpr (holds _)

run_elab do
  for thm in [``bool_sat, ``order_sat, ``option_sat] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
