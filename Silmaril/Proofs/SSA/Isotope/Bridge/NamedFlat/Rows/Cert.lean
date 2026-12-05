module

public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Observe
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OpenCert.Thms

/-! # Proofs: the compiled validity iff for certified multi-request RTL tables -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}

/-- Repaired validity depends only on the two regions. -/
theorem repairedRegionValidity_congr {Γ : List (Ty α)} {L : List (Ty α)} {r₁ r₂ r₁' r₂' : LambdaSSA.Region Φ}
    (e : r₁ = r₂) (e' : r₁' = r₂') (h₁ : LambdaSSA.Region.HasType Γ r₁ L) (h₁' : LambdaSSA.Region.HasType Γ r₁' L)
    (h₂ : LambdaSSA.Region.HasType Γ r₂ L) (h₂' : LambdaSSA.Region.HasType Γ r₂' L) :
    RepairedRegionValidity pe h₁ h₁' ↔ RepairedRegionValidity pe h₂ h₂' := by
  subst e e'
  rfl

variable {V K : Type 1} [DecidableEq V] [DecidableEq K] [DecidableEq α]

theorem compiledRegionValidity_iff_choiceObs_certified_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (graph graph' : CFG V K Φ) (exits : List K) {c : Nat} (captures : Fin c → V)
    (hinj : Function.Injective captures)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length c}
    {g' : LambdaSSA.FiniteCFG Φ graph'.blocks.length exits.length c}
    (accepted : elaborateCaptures graph exits captures = some g)
    (accepted' : elaborateCaptures graph' exits captures = some g')
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph)
    (hro' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph')
    {β : BoundCtx (Ty α) c} (hβ : ∀ i, IsEnum (β.get i)) {D : Fin exits.length → Ty α}
    (O O' : OCertGraph α Φ β D) (hO : O.g.erase = g.erase) (hO' : O'.g.erase = g'.erase)
    (hg : LambdaSSA.Region.HasType β.toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList g'.erase (List.ofFn D)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store (captures i)) →
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store' (captures i)) →
        choiceObs pe ch graph exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch graph' exits store' (packedExitType (List.ofFn D)) := by
  have hgO : LambdaSSA.Region.HasType β.toList O.g.erase (List.ofFn D) := hO ▸ hg
  have hgO' : LambdaSSA.Region.HasType β.toList O'.g.erase (List.ofFn D) := hO' ▸ hg'
  rw [repairedRegionValidity_congr hO.symm hO'.symm hg hg' hgO hgO',
    ocertified_regionValidity_iff_obs hvis hβ O O' hgO hgO', hO, hO']
  have e : ∀ ch (ρ : BoundEnv (CVal α Φ) β) store store',
      (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store (captures i)) →
      (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store' (captures i)) →
      (choiceObs pe ch graph exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch graph' exits store' (packedExitType (List.ofFn D)) ↔
        LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv ρ) g.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))) =
          LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
            ((region (choicePrimitive pe ch) (encEnv ρ) g'.erase >>= fun out =>
              pure (packedExitValue out.1 out.2) :
              Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ))))) := by
    intro ch ρ store store' hs hs'
    unfold choiceObs
    rw [choiceRun_eq_captures ch graph exits captures accepted hro store (encEnv ρ) hs,
      choiceRun_eq_captures ch graph' exits captures accepted' hro' store' (encEnv ρ) hs']
  constructor
  · intro h ch htot ρ store store' hs hs'
    exact (e ch ρ store store' hs hs').mpr (h ch htot ρ)
  · intro h ch htot ρ
    exact (e ch ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ)).mp
      (h ch htot ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ))

end Silmaril.Isotope.Bridge.NamedFlat
