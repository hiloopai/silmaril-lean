module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Lift

/-! # Proofs: a scoped RTL-level observational converse -/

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

/-- The lowered actual RTL run is the elaborated graph's region run. -/
theorem choiceRun_eq (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some g) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (env : LambdaSSA.Semantics.Env (RAtom α Φ)) :
    choiceRun pe ch graph exits store = region (choicePrimitive pe ch) env g.erase :=
  run_lower (choicePrimitive pe ch) graph exits accepted closed store env

variable [DecidableEq α]

theorem compiledRegionValidity_iff_choiceObs_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (graph graph' : CFG V K Φ) (exits : List K)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length 0}
    {g' : LambdaSSA.FiniteCFG Φ graph'.blocks.length exits.length 0}
    (accepted : elaborate graph exits Fin.elim0 = some g) (accepted' : elaborate graph' exits Fin.elim0 = some g')
    (closed : CFG.Cyclic.RoundTrip.PacketClosed graph) (closed' : CFG.Cyclic.RoundTrip.PacketClosed graph')
    (hone : graph.oneRequestBlocks = true) (hone' : graph'.oneRequestBlocks = true)
    {R : Fin graph.blocks.length → Ty α} {R' : Fin graph'.blocks.length → Ty α} {D : Fin exits.length → Ty α}
    (w : Witness g BoundCtx.nil R D) (w' : Witness g' BoundCtx.nil R' D)
    (hg : LambdaSSA.Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g.erase (List.ofFn D))
    (hg' : LambdaSSA.Region.HasType (BoundCtx.nil : BoundCtx (Ty α) 0).toList g'.erase (List.ofFn D))
    (hR : ∀ j, IsEnum (R j)) (hR' : ∀ j, IsEnum (R' j))
    {i : Fin (graph.blocks.length + exits.length)} {a : LetCase.LocallyNameless.Tm Empty Φ 0}
    (hentry : g.entry = .br i a) (hi : i.val < graph.blocks.length)
    (da : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil a (R ⟨i.val, hi⟩))
    {v : CVal α Φ (R ⟨i.val, hi⟩)} (ha : ∀ ch, mrun (choiceModel pe ch) da env₀ = pure v)
    {i' : Fin (graph'.blocks.length + exits.length)} {a' : LetCase.LocallyNameless.Tm Empty Φ 0}
    (hentry' : g'.entry = .br i' a') (hi' : i'.val < graph'.blocks.length)
    (da' : LetCase.LocallyNameless.Derivation Φ (Ctx.nil : Ctx Empty (Ty α)) BoundCtx.nil a' (R' ⟨i'.val, hi'⟩))
    {v' : CVal α Φ (R' ⟨i'.val, hi'⟩)} (ha' : ∀ ch, mrun (choiceModel pe ch) da' env₀ = pure v')
    (store store' : V → Value (ULift.{1} (RAtom α Φ))) :
    RepairedRegionValidity pe hg hg' ↔ ∀ ch, ChoiceTotal pe ch →
      choiceObs pe ch graph exits store (packedExitType (List.ofFn D)) =
        choiceObs pe ch graph' exits store' (packedExitType (List.ofFn D)) := by
  have e : ∀ ch, choiceObs pe ch graph exits store (packedExitType (List.ofFn D)) =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))) := fun ch => by
    unfold choiceObs
    rw [choiceRun_eq ch graph exits accepted closed store]
  have e' : ∀ ch, choiceObs pe ch graph' exits store' (packedExitType (List.ofFn D)) =
      LetCase.Structural.Finite.Stop.PureAtom.RawChoice.obs (packedExitType (List.ofFn D))
        ((region (choicePrimitive pe ch) (encEnv (env₀ : BoundEnv (CVal α Φ) BoundCtx.nil)) g'.erase >>= fun out =>
          pure (packedExitValue out.1 out.2) :
          Silmaril.Elgot.ITree.Tree (Event Φ (RAtom α Φ)) (Value (RAtom α Φ)))) := fun ch => by
    unfold choiceObs
    rw [choiceRun_eq ch graph' exits accepted' closed' store']
  simp only [e, e']
  exact Witness.regionValidity_iff_obs_syntactic hvis w w' hg hg' hR hR' hentry hi da ha hentry' hi' da' ha'
    (elaborate_oneRequest' graph exits Fin.elim0 accepted hone)
    (elaborate_oneRequest' graph' exits Fin.elim0 accepted' hone')

end Silmaril.Isotope.Bridge.NamedFlat
