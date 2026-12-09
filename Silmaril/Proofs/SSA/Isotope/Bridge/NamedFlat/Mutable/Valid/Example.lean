module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Valid.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: the Boolean-register regression -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.RegisterExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open LambdaSSA.Acyclic.FlatLetCase.ForwardExample (QOp exitD)
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

theorem loopR_accepted : compile loopR exits names = some loopG := by
  have h : ∃ g, compile loopR exits names = some g ∧ g.entry = loopG.entry ∧ ∀ j, g.block j = loopG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j; rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = loopG := by
    cases g
    simp only at he hb
    simp only [loopG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

theorem staleR_accepted : compile staleR exits names = some staleG := by
  have h : ∃ g, compile staleR exits names = some g ∧ g.entry = staleG.entry ∧ ∀ j, g.block j = staleG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j; rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = staleG := by
    cases g
    simp only at he hb
    simp only [staleG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

/-- **`loopR`, source-checked.** -/
def loopT : RegTable Reg Reg Unit QOp loopR exits (N 7) UU exitD where
  g := loopG
  accepted := loopR_accepted
  hcheck j := by fin_cases j; rfl
  hpre j := by fin_cases j; rfl
  entryRow := ⟨0, by decide⟩
  entryArg := .pair .unit (.pair (.bv 0) .unit)
  hentry := rfl
  da := .pair .unit (.pair .bv .unit)
  hfa := rfl

/-- **`staleR`, source-checked.** -/
def staleT : RegTable Reg Reg Unit QOp staleR exits (N 7) UU exitD where
  g := staleG
  accepted := staleR_accepted
  hcheck j := by fin_cases j; rfl
  hpre j := by fin_cases j; rfl
  entryRow := ⟨0, by decide⟩
  entryArg := .pair .unit (.pair (.bv 0) .unit)
  hentry := rfl
  da := .pair .unit (.pair .bv .unit)
  hfa := rfl

open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem q_visible : ∀ f : QOp, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff, instantiated** on the written loop and its stale
variant. -/
theorem loop_stale_iff
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList loopG.erase
      (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList staleG.erase
      (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch →
      ∀ ρ : BoundEnv (CVal Unit QOp) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QOp)),
        (encEnv ρ 0).map ULift.up = store (N 7) → (encEnv ρ 0).map ULift.up = store' (N 7) →
        choiceObs false ch loopR exits store PE = choiceObs false ch staleR exits store' PE :=
  RegTable.compiledRegionValidity_iff_choiceObs q_visible (.coprod .unit .unit) loopT staleT


open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request region)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive)

abbrev V1 := Value (ULift.{1} (RAtom Unit QOp))

theorem call_eq (ch : Choice Unit QOp) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) .query x =
      vis (Event.call .query (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, q_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

noncomputable abbrev M (ch : Choice Unit QOp) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

abbrev caseTerm : CFG.Term Reg Reg QOp := .case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 0) .unit)

abbrev unitV : Value (RAtom Unit QOp) := .unit

theorem step_loop (ch : Choice Unit QOp) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) loopR.blocks (N 0, v, σ) =
        vis (Event.call .query ((σ (N 7)).map ULift.down)) k ∧
      k (.inr unitV) = pure (.inr (N 0, .unit,
        upd (upd (upd (upd σ (N 10) v) (N 1) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store))) caseTerm
    (upd (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)) (N 7) (r.map ULift.up)), ?_, ?_⟩
  · simp [CFG.Cyclic.step, loopR, loopBlock, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

theorem step_stale (ch : Choice Unit QOp) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) staleR.blocks (N 0, v, σ) =
        vis (Event.call .query ((σ (N 7)).map ULift.down)) k ∧
      k (.inr unitV) = pure (.inr (N 0, .unit,
        upd (upd (upd σ (N 10) v) (N 1) (.inr .unit)) (N 21) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store))) caseTerm
    (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)), ?_, ?_⟩
  · simp [CFG.Cyclic.step, staleR, staleBlock, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]


/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QOp) (graph : CFG Reg Reg QOp) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (obs t))

theorem resume_step (ch : Choice Unit QOp) (graph : CFG Reg Reg QOp) (t : CFG.Cyclic.Transfer Reg Reg V1)
    {e : Event QOp (RAtom Unit QOp) (Value (RAtom Unit QOp))} {k} (hk : CFG.Cyclic.step (M ch) graph.blocks t = vis e k)
    {t' : CFG.Cyclic.Transfer Reg Reg V1} (hk' : k (.inr unitV) = pure (.inr t')) :
    ∃ K, resume ch graph t = vis e K ∧ K (.inr unitV) = resume ch graph t' := by
  refine ⟨fun y => k y >>= fun s => Sum.elim pure (iter (CFG.Cyclic.step (M ch) graph.blocks)) s >>=
    fun t => pure (treeExitNumber exits (obs t)), ?_, ?_⟩
  · unfold resume
    rw [congrFun (iterate_fixpoint _) t, hk]
    simp only [vis_bind, bind_assoc]
  · simp only [hk', pure_bind, Sum.elim_inr]
    rfl

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QOp (RAtom Unit QOp) R)
    (k : R → Tree (Event QOp (RAtom Unit QOp)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

theorem choiceRun_resume (ch : Choice Unit QOp) (graph : CFG Reg Reg QOp)
    (hentry : graph.entry = .term (.br (N 0) .unit)) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store = mapTree (mapTransfer ULift.down) (resume ch graph (N 0, .unit, store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store = iter (CFG.Cyclic.step (M ch) graph.blocks) (N 0, .unit, store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

/-- **The write changes the next request operand.** From `r = inl ()`, after
the reply `inr ()`, the written loop asks `query(inr ())` while the stale
variant asks `query(inl ())` again. -/
theorem loop_ne_stale (ch : Choice Unit QOp) (store : Reg → V1) (hs : store (N 7) = .inl .unit) :
    choiceRun (false : Bool) ch loopR exits store ≠ choiceRun (false : Bool) ch staleR exits store := by
  intro h
  rw [choiceRun_resume ch loopR rfl, choiceRun_resume ch staleR rfl] at h
  obtain ⟨k, hk, hk'⟩ := step_loop ch store .unit
  obtain ⟨K, hK, hK'⟩ := resume_step ch loopR _ hk hk'
  obtain ⟨j, hj, hj'⟩ := step_stale ch store .unit
  obtain ⟨J, hJ, hJ'⟩ := resume_step ch staleR _ hj hj'
  rw [hK, hJ, mapTree_vis', mapTree_vis'] at h
  have h2 := congrArg (fun t => t.observe 2) h
  simp only [vis, Part.some_inj, Silmaril.Elgot.ITree.Visible.vis.injEq, heq_eq_eq, true_and] at h2
  have h3 := congrFun h2 (.inr unitV)
  simp only [hK', hJ'] at h3
  obtain ⟨k₂, hk₂, hk₂'⟩ := step_loop ch
    (upd (upd (upd (upd store (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit) .unit
  obtain ⟨K₂, hK₂, -⟩ := resume_step ch loopR _ hk₂ hk₂'
  obtain ⟨j₂, hj₂, hj₂'⟩ := step_stale ch
    (upd (upd (upd store (N 10) .unit) (N 1) (.inr .unit)) (N 21) .unit) .unit
  obtain ⟨J₂, hJ₂, -⟩ := resume_step ch staleR _ hj₂ hj₂'
  rw [hK₂, hJ₂, mapTree_vis', mapTree_vis'] at h3
  simp only [vis, Part.some_inj, Silmaril.Elgot.ITree.Visible.vis.injEq] at h3
  have he := h3.2.1
  simp [upd, hs, Value.map] at he

/-- **The two versioned compilations have different runs** at the
environment holding `r = inl ()`. -/
theorem loopG_ne_staleG (ch : Choice Unit QOp) :
    region (choicePrimitive (false : Bool) ch) (fun _ => .inl .unit) loopG.erase ≠
      region (choicePrimitive (false : Bool) ch) (fun _ => .inl .unit) staleG.erase := by
  intro h
  refine loop_ne_stale ch (fun _ => .inl .unit) rfl ?_
  rw [choiceRun_eq_versioned' ch loopR exits names loopR_accepted (fun _ => .inl .unit)
      (fun _ => .inl .unit : LambdaSSA.Semantics.Env (RAtom Unit QOp)) (fun _ => rfl),
    choiceRun_eq_versioned' ch staleR exits names staleR_accepted (fun _ => .inl .unit)
      (fun _ => .inl .unit : LambdaSSA.Semantics.Env (RAtom Unit QOp)) (fun _ => rfl), h]

open LambdaSSA.Region (packedExitValue)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (obs obs_ne_of_next_pending)

/-- The store holding `r = inl ()`. -/
abbrev storeL : Reg → V1 := fun _ => .inl .unit

/-- **The typed weak observations differ.** From `r = inl ()`, both runs ask
`query(inl ())`; after the typed reply `inr ()`, the written loop is pending
at `query(inr ())` and the stale variant at `query(inl ())`. -/
theorem choiceObs_loop_ne_stale (ch : Choice Unit QOp) :
    choiceObs (false : Bool) ch loopR exits storeL PE ≠ choiceObs (false : Bool) ch staleR exits storeL PE := by
  unfold choiceObs
  rw [choiceRun_resume ch loopR rfl, choiceRun_resume ch staleR rfl]
  obtain ⟨k, hk, hk'⟩ := step_loop ch storeL .unit
  obtain ⟨K, hK, hK'⟩ := resume_step ch loopR _ hk hk'
  obtain ⟨j, hj, hj'⟩ := step_stale ch storeL .unit
  obtain ⟨J, hJ, hJ'⟩ := resume_step ch staleR _ hj hj'
  obtain ⟨k₂, hk₂, hk₂'⟩ := step_loop ch
    (upd (upd (upd (upd storeL (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit) .unit
  obtain ⟨K₂, hK₂, -⟩ := resume_step ch loopR _ hk₂ hk₂'
  obtain ⟨j₂, hj₂, hj₂'⟩ := step_stale ch
    (upd (upd (upd storeL (N 10) .unit) (N 1) (.inr .unit)) (N 21) .unit) .unit
  obtain ⟨J₂, hJ₂, -⟩ := resume_step ch staleR _ hj₂ hj₂'
  rw [hK, hJ, mapTree_vis', mapTree_vis', vis_bind, vis_bind]
  refine obs_ne_of_next_pending (α := Unit) (Φ := QOp) (A := PE) (f := QOp.query) (g := QOp.query) (g' := QOp.query)
    (Sum.inl PUnit.unit : CVal Unit QOp UU) _ _ (Sum.inr PUnit.unit : CVal Unit QOp UU)
    (Sum.inr PUnit.unit : CVal Unit QOp UU) (Sum.inl PUnit.unit : CVal Unit QOp UU)
    (fun r => (mapTree (mapTransfer ULift.down) (K₂ r) >>=
      fun (out : LambdaSSA.Semantics.Interaction.Transfer (RAtom Unit QOp)) => pure (packedExitValue out.1 out.2) :
        Tree (Event QOp (RAtom Unit QOp)) (Value (RAtom Unit QOp))))
    (fun r => (mapTree (mapTransfer ULift.down) (J₂ r) >>=
      fun (out : LambdaSSA.Semantics.Interaction.Transfer (RAtom Unit QOp)) => pure (packedExitValue out.1 out.2) :
        Tree (Event QOp (RAtom Unit QOp)) (Value (RAtom Unit QOp)))) ?_ ?_ ?_
  · show mapTree (mapTransfer ULift.down) (K (.inr unitV)) >>= _ = _
    rw [hK', hK₂, mapTree_vis', vis_bind]
    rfl
  · show mapTree (mapTransfer ULift.down) (J (.inr unitV)) >>= _ = _
    rw [hJ', hJ₂, mapTree_vis', vis_bind]
    rfl
  · intro h
    simp at h

/-- **The written loop and its stale variant are not compiled-valid.** The
observation difference refutes the right side of the compiled iff. -/
theorem loop_stale_invalid
    (hg : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList loopG.erase
      (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU).toList staleG.erase
      (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ch₀ : Choice Unit QOp := fun _ _ => none
  let ρ : BoundEnv (CVal Unit QOp) ((BoundCtx.nil : BoundCtx (Ty Unit) 0).snoc UU) :=
    BoundEnv.snoc (fun i => i.elim0) (Sum.inl PUnit.unit)
  exact choiceObs_loop_ne_stale ch₀
    ((loop_stale_iff hg hg').mp hv ch₀ (fun f hf => (q_visible f hf).elim) ρ storeL storeL rfl rfl)

end Silmaril.Isotope.Bridge.NamedFlat.RegisterExample
