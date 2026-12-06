module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.SilentEntry.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: starting silently -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.SilentEntryExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

def entryS : SilentEntrySource Reg Reg QE entryR regs (N 10) rank entryRows where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 6
  entryBlock := blockS0
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

def staleS : SilentEntrySource Reg Reg QE staleR regs (N 10) rank entryRows where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  hE := by decide
  entryLabel := N 6
  entryBlock := staleBlockS0
  hentry := rfl
  hlookup := rfl
  hentryE := by decide

/-- Both tables are typed: `S0` unpacks a Boolean pair, writes `a` and
branches on a Boolean. -/
theorem entry_typed : argsTypedD entryR exits regs ptys exitD (fun _ => none) = true := by decide
theorem stale_typed : argsTypedD staleR exits regs ptys exitD (fun _ => none) = true := by decide

theorem entryR_accepted :
    (compile entryR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide
theorem staleR_accepted :
    (compile staleR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide

open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem qe_visible : ∀ f : QE, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff with a silent entry.** -/
theorem entry_stale_iff
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile entryR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile entryR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QE) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QE)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch entryR exits store PE = choiceObs false ch staleR exits store' PE :=
  SilentEntrySource.compiledRegionValidity_iff_choiceObs qe_visible entryS staleS (by decide) (by decide)
    (by decide) UU rfl rfl _ _ entry_typed stale_typed accepted accepted' hg hg'

/-- **The derivable contraction of the silent entry**, for every valuation of
the entry argument and `a`: the compiled graph is entered by one jump to a
visible block. -/
theorem entry_contract
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile entryR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile entryR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal Unit QE) (regsβ ins)) :
    ∃ (i : Fin (CFG.Cyclic.Versioning.compile entryR).blocks.length) (v : LetCase.LocallyNameless.Tm Empty QE 0),
      (entryR.blocks[i.val]'(by have := i.isLt; simpa [CFG.Cyclic.Versioning.compile] using this)).2.body.oneRequest =
        true ∧ isVal v = true ∧
      LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
        (graphTm (g.bsubst (valσ (regsβ ins) ρ)) (argsR entryR regs ptys))
        (graphTm ⟨.br (Fin.castAdd exits.length i) v, ((g.bsubst (valσ (regsβ ins) ρ)).inlineRowsAll
          (silentOrder (g.bsubst (valσ (regsβ ins) ρ))
            fun j => rank ((CFG.Cyclic.Versioning.compile entryR).blocks[j]).1)).block⟩ (argsR entryR regs ptys))
        PE :=
  entryS.contract_entry (by decide) (by decide) rfl entry_typed accepted ρ

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request region)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs obs_ne_of_first)

abbrev V1 := Value (ULift.{1} (RAtom Unit QE))

theorem call_eq (ch : Choice Unit QE) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) .q x =
      vis (Event.call .q (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, qe_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

noncomputable abbrev M (ch : Choice Unit QE) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

/-- **The silent entry block on `p = inr ()`**: no event. It unpacks
`(p, p)`, writes `a := p` and branches to `B`. -/
theorem step_S0 (ch : Choice Unit QE) (σ : Reg → V1) :
    CFG.Cyclic.step (M ch) entryR.blocks (N 6, .inr .unit, σ) =
      pure (.inr (N 2, .inr .unit, upd (upd (upd (upd (upd (upd σ (N 10) (.inr .unit)) (N 12)
        (.pair (.inr .unit) (.inr .unit))) (N 13) (.inr .unit)) (N 14) (.inr .unit)) (N 7) (.inr .unit)) (N 21)
        .unit)) := by
  have h : entryR.blocks.lookup (N 6) = some blockS0 := rfl
  simp [CFG.Cyclic.step, h, blockS0, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]

/-- The stale `S0` on `p = inr ()`: no write. -/
theorem step_staleS0 (ch : Choice Unit QE) (σ : Reg → V1) :
    CFG.Cyclic.step (M ch) staleR.blocks (N 6, .inr .unit, σ) =
      pure (.inr (N 2, .inr .unit, upd (upd (upd (upd (upd σ (N 10) (.inr .unit)) (N 12)
        (.pair (.inr .unit) (.inr .unit))) (N 13) (.inr .unit)) (N 14) (.inr .unit)) (N 21) .unit)) := by
  have h : staleR.blocks.lookup (N 6) = some staleBlockS0 := rfl
  simp [CFG.Cyclic.step, h, staleBlockS0, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]

/-- `B` requests `q((p, a))`. -/
theorem step_B (ch : Choice Unit QE) (blocks : List (Reg × CFG.Block Reg Reg QE))
    (h : blocks.lookup (N 2) = some blockB) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) blocks (N 2, v, σ) = vis (Event.call .q ((Value.pair v (σ (N 7))).map ULift.down)) k := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.br (N 11) .unit) (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)), ?_⟩
  simp [CFG.Cyclic.step, h, blockB, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QE) (graph : CFG Reg Reg QE) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t))

theorem resume_step (ch : Choice Unit QE) (graph : CFG Reg Reg QE) (t : CFG.Cyclic.Transfer Reg Reg V1)
    {e : Event QE (RAtom Unit QE) (Value (RAtom Unit QE))} {k} (hk : CFG.Cyclic.step (M ch) graph.blocks t = vis e k) :
    ∃ K, resume ch graph t = vis e K := by
  refine ⟨fun y => k y >>= fun s => Sum.elim pure (iter (CFG.Cyclic.step (M ch) graph.blocks)) s >>=
    fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t)), ?_⟩
  unfold resume
  rw [congrFun (iterate_fixpoint _) t, hk]
  simp only [vis_bind, bind_assoc]

/-- **A silent step is invisible.** -/
theorem resume_silent (ch : Choice Unit QE) (graph : CFG Reg Reg QE) (t t' : CFG.Cyclic.Transfer Reg Reg V1)
    (h : CFG.Cyclic.step (M ch) graph.blocks t = pure (.inr t')) : resume ch graph t = resume ch graph t' := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) t, h, pure_bind]
  rfl

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QE (RAtom Unit QE) R)
    (k : R → Tree (Event QE (RAtom Unit QE)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

theorem choiceRun_resume (ch : Choice Unit QE) (graph : CFG Reg Reg QE)
    (hentry : graph.entry = .term (.br (N 6) (.var (N 10)))) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store =
      mapTree (mapTransfer ULift.down) (resume ch graph (N 6, store (N 10), store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store =
      iter (CFG.Cyclic.step (M ch) graph.blocks) (N 6, store (N 10), store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

/-- The entry argument `p = inr ()` and the initial register `a = inl ()`. -/
abbrev storeE : Reg → V1 := upd (fun _ => .inl .unit) (N 10) (.inr .unit)

theorem storeE_p : storeE (N 10) = .inr .unit := by simp [storeE, upd]

/-- **The external argument and the silently written register reach the
first request.** From `p = inr ()` and `a = inl ()`, the silent prefix
writes `a := inr ()` and branches to `B`, whose first request is
`q((inr (), inr ()))`. Without the write, the first request is
`q((inr (), inl ()))`. -/
theorem choiceObs_entry_ne_stale (ch : Choice Unit QE) :
    choiceObs (false : Bool) ch entryR exits storeE PE ≠ choiceObs (false : Bool) ch staleR exits storeE PE := by
  unfold choiceObs
  rw [choiceRun_resume ch entryR rfl, choiceRun_resume ch staleR rfl, storeE_p,
    resume_silent ch entryR _ _ (step_S0 ch storeE), resume_silent ch staleR _ _ (step_staleS0 ch storeE)]
  obtain ⟨k, hk⟩ := step_B ch entryR.blocks rfl
    (upd (upd (upd (upd (upd (upd storeE (N 10) (.inr .unit)) (N 12) (.pair (.inr .unit) (.inr .unit))) (N 13)
      (.inr .unit)) (N 14) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit) (.inr .unit)
  obtain ⟨K, hK⟩ := resume_step ch entryR _ hk
  obtain ⟨j, hj⟩ := step_B ch staleR.blocks rfl
    (upd (upd (upd (upd (upd storeE (N 10) (.inr .unit)) (N 12) (.pair (.inr .unit) (.inr .unit))) (N 13)
      (.inr .unit)) (N 14) (.inr .unit)) (N 21) .unit) (.inr .unit)
  obtain ⟨J, hJ⟩ := resume_step ch staleR _ hj
  have e₁ : (Value.pair (.inr .unit : V1)
      (upd (upd (upd (upd (upd (upd storeE (N 10) (.inr .unit)) (N 12) (.pair (.inr .unit) (.inr .unit))) (N 13)
        (.inr .unit)) (N 14) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit (N 7))).map ULift.down =
      (.pair (.inr .unit) (.inr .unit) : Value (RAtom Unit QE)) := by
    simp [upd, Value.map]
  have e₂ : (Value.pair (.inr .unit : V1)
      (upd (upd (upd (upd (upd storeE (N 10) (.inr .unit)) (N 12) (.pair (.inr .unit) (.inr .unit))) (N 13)
        (.inr .unit)) (N 14) (.inr .unit)) (N 21) .unit (N 7))).map ULift.down =
      (.pair (.inr .unit) (.inl .unit) : Value (RAtom Unit QE)) := by
    simp [upd, storeE, Value.map]
  rw [e₁] at hK
  rw [e₂] at hJ
  rw [hK, hJ, mapTree_vis', mapTree_vis', vis_bind, vis_bind]
  refine obs_ne_of_first (α := Unit) (Φ := QE) (A := PE) (f := QE.q) (g := QE.q)
    ((Sum.inr PUnit.unit, Sum.inr PUnit.unit) : CVal Unit QE (.product UU UU))
    ((Sum.inr PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QE (.product UU UU)) _ _ ?_
  intro e
  cases e

/-- **Dropping the silent write is not compiled-valid.** -/
theorem entry_stale_invalid
    {g : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile entryR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QE (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile entryR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ch₀ : Choice Unit QE := fun _ _ => none
  let ρ : BoundEnv (CVal Unit QE) (regsβ ins) :=
    BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inl PUnit.unit)) (Sum.inr PUnit.unit)
  have hs : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = storeE (ins.map Prod.fst)[i] := by
    intro i
    fin_cases i
    · simp [encEnv, ρ, storeE, upd]; rfl
    · simp [encEnv, ρ, storeE, upd]; rfl
  exact choiceObs_entry_ne_stale ch₀
    ((entry_stale_iff accepted accepted' hg hg').mp hv ch₀ (fun f hf => (qe_visible f hf).elim) ρ storeE storeE hs hs)

end Silmaril.Isotope.Bridge.NamedFlat.SilentEntryExample
