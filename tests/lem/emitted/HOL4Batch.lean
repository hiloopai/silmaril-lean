module

public import Consumers
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Examples
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Joint.Transfer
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

/-- A single visible signature and standard kernel model for all 17
equations and all 54 original propositions, without model hypotheses. -/
theorem joint : ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O) (K : HOL4.KernelModel O),
    B.Separated ∧ Order.declared B S ∧ Options.declared B S ∧
    @HOL4.FromLem.Standard _ world.types B K.families ∧
    (∀ r ∈ (Order.table false).instances,
      Globals.AgreesAt (Order.declaredGlobals B S) (Order.model orderInputs.view) (K.restrict S) Fin.elim0 r) ∧
    (∀ r ∈ (Options.table false).instances,
      Globals.AgreesAt (Options.declaredGlobals B S) (Options.model optionInputs.view) (K.restrict S) Fin.elim0 r) ∧
    (∀ b ∈ Order.nativeRows, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (Order.declaredGlobals B S)).lower) ∧
    (∀ b ∈ Options.nativeRows, (HOL4.kernelRoom O).Sat (.mk K) (b.hol4 (Options.declaredGlobals B S)).lower) ∧
    (∀ xs (h : xs ∈ booleans), (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (S := S) (Δ := []) (Boolean.globals B) (boolClaim h).2.checked.term (fun i => i.elim0)).lower) ∧
    (∀ xs (h : xs ∈ ordering), (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) (Order.declaredGlobals B S) (orderClaim h).2.checked.term (fun i => i.elim0)).lower) ∧
    (∀ xs (h : xs ∈ options), (HOL4.kernelRoom O).Sat (.mk K)
      (translateWith (Δ := []) (Options.declaredGlobals B S) (optionClaim h).2.checked.term (fun i => i.elim0)).lower) := by
  obtain ⟨O, B, S, sep, ord, opt⟩ := Joint.available
  obtain ⟨K, std, l, m⟩ := Joint.hol4 B S orderInputs.view optionInputs.view sep ord opt
  have ol := (Order.nativeSpec orderInputs.view).hol4_of_agrees _ K std _ l
  have ml := (Options.nativeSpec optionInputs.view).hol4_of_agrees _ K std _ m
  refine ⟨O, B, S, K, sep, ord, opt, std, l, m, ol, ml, fun _ h => bool_sat B S K std h, ?_, ?_⟩
  · intro _ h
    exact order_sat B S K std h ord (fun r hr => (Instances.hol4_iff _ _ std _ r).mpr
      (l r (Equation.covers_subset (eq := Ground.symbolEq) rfl hr)) _ _) ol
  · intro _ h
    exact option_sat B S K std h opt (fun r hr => (Instances.hol4_iff _ _ std _ r).mpr
      (m r (Equation.covers_subset (eq := Ground.symbolEq) rfl hr)) _ _) ml

/-- Link the same checked rows from two proper visible signatures,
then compare each consumer with its mapped source assertion in any
admitted extension of the entire Standard development. -/
theorem jointRooms :
    ∃ (O : HOL4.TypeOps) (B : HOL4.FromLem.Library O) (U V S : HOL4.Signature O)
      (u : U ≤ S) (v : V ≤ S) (K : HOL4.KernelModel O),
    Order.declared B U ∧ Options.declared B V ∧ Options.declared B U = false ∧ Order.declared B V = false ∧
    @HOL4.FromLem.Standard _ world.types B K.families ∧
    (∀ b ∈ Order.nativeRows, (HOL4.room S).Sat (.mk (K.restrict S)) ((b.hol4 (Order.declaredGlobals B U)).map u)) ∧
    (∀ b ∈ Options.nativeRows, (HOL4.room S).Sat (.mk (K.restrict S)) ((b.hol4 (Options.declaredGlobals B V)).map v)) ∧
    ∀ (A : Development.Signature) (f : Development.Embedding (Development.adapted client.development) A) (L : A.Model),
      (∀ xs (h : xs ∈ booleans), (HOL4.room S).Sat (.mk (K.restrict S))
        ((translateWith (Δ := []) (Boolean.globals B) (boolClaim h).2.checked.term (fun i => i.elim0)).map u) ↔
          ((Development.assertion (boolClaim h).1.claim).map f.hom).holds L.val) ∧
      (∀ xs (h : xs ∈ ordering), (HOL4.room S).Sat (.mk (K.restrict S))
        ((translateWith (Δ := []) (Order.declaredGlobals B U) (orderClaim h).2.checked.term (fun i => i.elim0)).map u) ↔
          ((Development.assertion (orderClaim h).1.claim).map f.hom).holds L.val) ∧
      (∀ xs (h : xs ∈ options), (HOL4.room S).Sat (.mk (K.restrict S))
        ((translateWith (Δ := []) (Options.declaredGlobals B V) (optionClaim h).2.checked.term (fun i => i.elim0)).map v) ↔
          ((Development.assertion (optionClaim h).1.claim).map f.hom).holds L.val) := by
  obtain ⟨O, B, U, V, S, sep, _, _, u, v, ord, opt, no, no'⟩ := Joint.availableParts
  obtain ⟨K, std, l, m⟩ := Joint.hol4Parts B S orderInputs.view optionInputs.view u v sep ord opt
  refine ⟨O, B, U, V, S, u, v, K, ord, opt, no, no', std, ?_, ?_, fun _ f L => ⟨?_, ?_, ?_⟩⟩
  · exact fun b h => (Joint.hol4_map_iff u K _).mpr ((Order.nativeSpec orderInputs.view).hol4_of_agrees _ K std _ l b h)
  · exact fun b h => (Joint.hol4_map_iff v K _).mpr ((Options.nativeSpec optionInputs.view).hol4_of_agrees _ K std _ m b h)
  · exact fun _ h => ClaimTable.hol4_joint_iff u K _ (boolClaim h).2 _ std (fun r _ => Boolean.operation B _ r) f L
  · exact fun _ h => ClaimTable.hol4_joint_iff u K _ (orderClaim h).2 _ std l f L
  · exact fun _ h => ClaimTable.hol4_joint_iff v K _ (optionClaim h).2 _ std m f L

run_elab do
  for thm in [``bool_sat, ``order_sat, ``option_sat, ``joint, ``jointRooms] do
    for ax in ← Lean.collectAxioms thm do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains ax do
        throwError "unapproved axiom {ax} in {thm}"

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Paired
