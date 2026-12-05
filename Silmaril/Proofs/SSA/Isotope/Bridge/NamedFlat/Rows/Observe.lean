module

public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.Rows.Runs
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe

/-! # Proofs: the compiled validity iff for blocks that read captures -/

@[expose] public section

namespace Silmaril.Isotope.Bridge.NamedFlat

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Semantics.Interaction (Event region)
open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal choiceModel mrun)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom choicePrimitive encEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {V K : Type 1} [DecidableEq V] [DecidableEq K]

/-- With blocks reading captures: the lowered actual RTL run is the
capture-exposing elaboration's run at any environment the store holds. -/
theorem choiceRun_eq_captures {c : Nat} (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K)
    (captures : Fin c → V) {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length c}
    (accepted : elaborateCaptures graph exits captures = some g)
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (env : LambdaSSA.Semantics.Env (RAtom α Φ))
    (inputs : ∀ i : Fin c, (env i.val).map ULift.up = store (captures i)) :
    choiceRun pe ch graph exits store = region (choicePrimitive pe ch) env g.erase :=
  run_lower_captures (choicePrimitive pe ch) graph exits captures accepted hro store env inputs

variable [DecidableEq α]

theorem compiledRegionValidity_iff_choiceObs_blockRead_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (graph graph' : CFG V K Φ) (exits : List K) {c : Nat} (captures : Fin c → V)
    (hinj : Function.Injective captures)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length c}
    {g' : LambdaSSA.FiniteCFG Φ graph'.blocks.length exits.length c}
    (accepted : elaborateCaptures graph exits captures = some g)
    (accepted' : elaborateCaptures graph' exits captures = some g')
    (hro : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph)
    (hro' : CFG.Cyclic.Captures.ReadOnly (Finset.univ.image captures) graph')
    (hone : graph.oneRequestBlocks = true) (hone' : graph'.oneRequestBlocks = true)
    {β : BoundCtx (Ty α) c}
    {R : Fin graph.blocks.length → Ty α} {R' : Fin graph'.blocks.length → Ty α} {D : Fin exits.length → Ty α}
    (w : Witness g β R D) (w' : Witness g' β R' D)
    (hg : LambdaSSA.Region.HasType β.toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType β.toList g'.erase (List.ofFn D))
    (hβ : ∀ i, IsEnum (β.get i)) (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {i : Fin (graph.blocks.length + exits.length)} {a : LetCase.LocallyNameless.Tm Empty Φ c}
    (hentry : g.entry = .br i a) (hi : i.val < graph.blocks.length) (hfa : opFree a = true)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a (R ⟨i.val, hi⟩))
    {i' : Fin (graph'.blocks.length + exits.length)} {a' : LetCase.LocallyNameless.Tm Empty Φ c}
    (hentry' : g'.entry = .br i' a') (hi' : i'.val < graph'.blocks.length) (hfa' : opFree a' = true)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) β a' (R' ⟨i'.val, hi'⟩)) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) β,
      ∀ store store' : V → Value (ULift.{1} (RAtom α Φ)),
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store (captures i)) →
        (∀ i : Fin c, (encEnv ρ i.val).map ULift.up = store' (captures i)) →
        choiceObs pe ch graph exits store (packedExitType (List.ofFn D)) =
          choiceObs pe ch graph' exits store' (packedExitType (List.ofFn D)) := by
  have key := Witness.regionValidity_iff_obs_open hvis w w' hg hg' hβ hR hR' hentry hi hfa da hentry' hi' hfa' da'
    (elaborateWith_oneRequest (captureNames captures) graph exits captures accepted hone)
    (elaborateWith_oneRequest (captureNames captures) graph' exits captures accepted' hone')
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
  rw [key]
  constructor
  · intro h ch htot ρ store store' hs hs'
    exact (e ch ρ store store' hs hs').mpr (h ch htot ρ)
  · intro h ch htot ρ
    exact (e ch ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ)).mp
      (h ch htot ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ))

end Silmaril.Isotope.Bridge.NamedFlat
