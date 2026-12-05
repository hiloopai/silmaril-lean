module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Observe.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.OneRequest.Thms
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Observe.OneRequest.Syntactic.Thms
public import Silmaril.Proofs.SSA.Isotope.Bridge.NamedFlat.ITree.Lift
public import Silmaril.SSA.Isotope.Bridge.Acyclic.FlatLetCase.Iter.Specialize.Thms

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

omit [DecidableEq α] in
/-- With captures: the lowered actual RTL run is the elaborated graph's run
at any environment the store holds on the captured registers. -/
theorem choiceRun_eq_inputs {c : Nat} (ch : Choice α Φ) (graph : CFG V K Φ) (exits : List K) (captures : Fin c → V)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length c}
    (accepted : elaborate graph exits captures = some g) (closed : CFG.Cyclic.RoundTrip.PacketClosed graph)
    (store : V → Value (ULift.{1} (RAtom α Φ))) (env : LambdaSSA.Semantics.Env (RAtom α Φ))
    (inputs : ∀ i : Fin c, (env i.val).map ULift.up = store (captures i)) :
    choiceRun pe ch graph exits store = region (choicePrimitive pe ch) env g.erase :=
  run_lower_inputs (choicePrimitive pe ch) graph exits captures accepted closed store env inputs

/-- A register store holding a valuation's encoded values at the captured
registers, for injective capture names. -/
noncomputable def storeOf {c : Nat} {β : BoundCtx (Ty α) c} (captures : Fin c → V)
    (ρ : BoundEnv (CVal α Φ) β) : V → Value (ULift.{1} (RAtom α Φ)) :=
  open Classical in fun r => if h : ∃ i, captures i = r then
    ((encEnv ρ (Classical.choose h).val).map ULift.up) else .unit

omit [HasTy Φ (Ty α)] [DecidableEq α] in
theorem storeOf_inputs {c : Nat} {β : BoundCtx (Ty α) c} {captures : Fin c → V} (hinj : Function.Injective captures)
    (ρ : BoundEnv (CVal α Φ) β) (i : Fin c) :
    ((encEnv ρ i.val).map ULift.up) = storeOf captures ρ (captures i) := by
  have h : ∃ j, captures j = captures i := ⟨i, rfl⟩
  simp only [storeOf, h, ↓reduceDIte]
  rw [hinj (Classical.choose_spec h)]

theorem compiledRegionValidity_iff_choiceObs_open_proof (hvis : ∀ f : Φ, ¬ IsPure pe f)
    (graph graph' : CFG V K Φ) (exits : List K) {c : Nat} (captures : Fin c → V)
    (hinj : Function.Injective captures)
    {g : LambdaSSA.FiniteCFG Φ graph.blocks.length exits.length c}
    {g' : LambdaSSA.FiniteCFG Φ graph'.blocks.length exits.length c}
    (accepted : elaborate graph exits captures = some g) (accepted' : elaborate graph' exits captures = some g')
    (closed : CFG.Cyclic.RoundTrip.PacketClosed graph) (closed' : CFG.Cyclic.RoundTrip.PacketClosed graph')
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
    (elaborate_oneRequest' graph exits captures accepted hone)
    (elaborate_oneRequest' graph' exits captures accepted' hone')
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
    rw [choiceRun_eq_inputs ch graph exits captures accepted closed store (encEnv ρ) hs,
      choiceRun_eq_inputs ch graph' exits captures accepted' closed' store' (encEnv ρ) hs']
  rw [key]
  constructor
  · intro h ch htot ρ store store' hs hs'
    exact (e ch ρ store store' hs hs').mpr (h ch htot ρ)
  · intro h ch htot ρ
    exact (e ch ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ)).mp
      (h ch htot ρ _ _ (storeOf_inputs hinj ρ) (storeOf_inputs hinj ρ))

end Silmaril.Isotope.Bridge.NamedFlat
