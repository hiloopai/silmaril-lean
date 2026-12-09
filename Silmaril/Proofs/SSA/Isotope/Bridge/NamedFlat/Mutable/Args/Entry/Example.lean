module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Entry.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: a Boolean entry argument -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.EntryExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

theorem entryR_accepted : compile entryR exits (fun i => (ins.map Prod.fst)[i]) = some entryG := by
  have h : ∃ g, compile entryR exits (fun i => (ins.map Prod.fst)[i]) = some g ∧ g.entry = entryG.entry ∧
      ∀ j, g.block j = entryG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = entryG := by
    cases g
    simp only at he hb
    simp only [entryG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

theorem resetR_accepted : compile resetR exits (fun i => (ins.map Prod.fst)[i]) = some resetG := by
  have h : ∃ g, compile resetR exits (fun i => (ins.map Prod.fst)[i]) = some g ∧ g.entry = resetG.entry ∧
      ∀ j, g.block j = resetG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = resetG := by
    cases g
    simp only at he hb
    simp only [resetG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

def entryS : EntrySource Reg Reg QE entryR regs (N 10) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := blockA
  hentry := rfl
  hlookup := rfl

def resetS : EntrySource Reg Reg QE resetR regs (N 10) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := resetBlockA
  hentry := rfl
  hlookup := rfl

/-- Both tables are typed at `p : unit + unit` for every label. -/
theorem entry_typed : argsTypedD entryR exits regs ptys exitD (fun _ => none) = true := by decide
theorem reset_typed : argsTypedD resetR exits regs ptys exitD resetAnn = true := by decide

/-- Without a declared type, the reset write `p := inl ()` is rejected. -/
theorem reset_needs_annotation : argsTypedD resetR exits regs ptys exitD (fun _ => none) = false := by decide

open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem qe_visible : ∀ f : QE, ¬ IsPure false f := fun f hf => by
  cases f <;> exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff with a Boolean entry argument.** -/
theorem entry_reset_iff
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList entryG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList resetG.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QE) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QE)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch entryR exits store PE = choiceObs false ch resetR exits store' PE :=
  EntrySource.compiledRegionValidity_iff_choiceObs qe_visible entryS resetS (by decide) (by decide) (by decide)
    UU rfl rfl _ _ entry_typed reset_typed entryR_accepted resetR_accepted hg hg'

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request region)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs obs_ne_of_next_pending)
open LambdaSSA.Region (packedExitValue)

abbrev V1 := Value (ULift.{1} (RAtom Unit QE))

theorem call_eq (ch : Choice Unit QE) (f : QE) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) f x =
      vis (Event.call f (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, qe_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

noncomputable abbrev M (ch : Choice Unit QE) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

abbrev unitV : Value (RAtom Unit QE) := .unit

/-- Block `A` requests `qa(a)`. On `inr ()` it forwards its argument. -/
theorem step_A (ch : Choice Unit QE) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) entryR.blocks (N 0, v, σ) = vis (Event.call .qa ((σ (N 7)).map ULift.down)) k ∧
      k (.inr unitV) = pure (.inr (N 2, v, upd (upd (upd σ (N 10) v) (N 1) (.inr .unit)) (N 21) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 2) (.var (N 10))))
    (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)), ?_, ?_⟩
  · have hA : entryR.blocks.lookup (N 0) = some blockA := rfl
    simp [CFG.Cyclic.step, hA, blockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

/-- The reset `A` forwards `inl ()` instead. -/
theorem step_resetA (ch : Choice Unit QE) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) resetR.blocks (N 0, v, σ) = vis (Event.call .qa ((σ (N 7)).map ULift.down)) k ∧
      k (.inr unitV) = pure (.inr (N 2, .inl .unit,
        upd (upd (upd (upd σ (N 10) v) (N 1) (.inr .unit)) (N 10) (.inl .unit)) (N 21) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 2) (.var (N 10))))
    (upd (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)) (N 10) (.inl .unit)), ?_, ?_⟩
  · have hA : resetR.blocks.lookup (N 0) = some resetBlockA := rfl
    simp [CFG.Cyclic.step, hA, resetBlockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

/-- Block `B` requests `qb((p, a))`. -/
theorem step_B (ch : Choice Unit QE) (blocks : List (Reg × CFG.Block Reg Reg QE))
    (hB : blocks.lookup (N 2) = some blockB) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) blocks (N 2, v, σ) =
      vis (Event.call .qb ((Value.pair v (σ (N 7))).map ULift.down)) k := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.br (N 9) .unit) (upd (upd σ (N 10) v) (N 3) (r.map ULift.up)), ?_⟩
  simp [CFG.Cyclic.step, hB, blockB, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QE) (graph : CFG Reg Reg QE) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (obs t))

theorem resume_step (ch : Choice Unit QE) (graph : CFG Reg Reg QE) (t : CFG.Cyclic.Transfer Reg Reg V1)
    {e : Event QE (RAtom Unit QE) (Value (RAtom Unit QE))} {k} (hk : CFG.Cyclic.step (M ch) graph.blocks t = vis e k) :
    ∃ K, resume ch graph t = vis e K ∧ ∀ y (t' : CFG.Cyclic.Transfer Reg Reg V1), k y = pure (.inr t') →
      K y = resume ch graph t' := by
  refine ⟨fun y => k y >>= fun s => Sum.elim pure (iter (CFG.Cyclic.step (M ch) graph.blocks)) s >>=
    fun t => pure (treeExitNumber exits (obs t)), ?_, fun y t' hk' => ?_⟩
  · unfold resume
    rw [congrFun (iterate_fixpoint _) t, hk]
    simp only [vis_bind, bind_assoc]
  · simp only [hk', pure_bind, Sum.elim_inr]
    rfl

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QE (RAtom Unit QE) R)
    (k : R → Tree (Event QE (RAtom Unit QE)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

/-- The entry `br A p` starts the run at `A` with the initial value of `p`. -/
theorem choiceRun_resume (ch : Choice Unit QE) (graph : CFG Reg Reg QE)
    (hentry : graph.entry = .term (.br (N 0) (.var (N 10)))) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store =
      mapTree (mapTransfer ULift.down) (resume ch graph (N 0, store (N 10), store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store =
      iter (CFG.Cyclic.step (M ch) graph.blocks) (N 0, store (N 10), store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

/-- The initial store: the entry argument `p = inr ()`, the register
`a = inl ()`. -/
abbrev storeE : Reg → V1 := upd (fun _ => .inl .unit) (N 10) (.inr .unit)

theorem storeE_p : storeE (N 10) = .inr .unit := by simp [storeE, upd]

/-- The packed-exit observation of a pending run. -/
noncomputable abbrev outT (K : Value (RAtom Unit QE) → Tree (Event QE (RAtom Unit QE)) (Nat × V1))
    (r : Value (RAtom Unit QE)) : Tree (Event QE (RAtom Unit QE)) (Value (RAtom Unit QE)) :=
  mapTree (mapTransfer ULift.down) (K r) >>=
    fun (out : LambdaSSA.Semantics.Interaction.Transfer (RAtom Unit QE)) => pure (packedExitValue out.1 out.2)

/-- **Resetting the entry argument is observable.** From `p = inr ()` and
`a = inl ()`, both runs ask `qa(inl ())`, reading only the register. After
the reply `inr ()`, `entryR` asks `qb((inr (), inl ()))` with the entry
argument, while `resetR` asks `qb((inl (), inl ()))`. -/
theorem choiceObs_entry_ne_reset (ch : Choice Unit QE) :
    choiceObs (false : Bool) ch entryR exits storeE PE ≠ choiceObs (false : Bool) ch resetR exits storeE PE := by
  unfold choiceObs
  rw [choiceRun_resume ch entryR rfl, choiceRun_resume ch resetR rfl, storeE_p]
  obtain ⟨k, hk, hk'⟩ := step_A ch storeE (.inr .unit)
  obtain ⟨K, hK, hK'⟩ := resume_step ch entryR _ hk
  obtain ⟨j, hj, hj'⟩ := step_resetA ch storeE (.inr .unit)
  obtain ⟨J, hJ, hJ'⟩ := resume_step ch resetR _ hj
  obtain ⟨k₂, hk₂⟩ := step_B ch entryR.blocks rfl
    (upd (upd (upd storeE (N 10) (.inr .unit)) (N 1) (.inr .unit)) (N 21) .unit) (.inr .unit)
  obtain ⟨K₂, hK₂, -⟩ := resume_step ch entryR _ hk₂
  obtain ⟨j₂, hj₂⟩ := step_B ch resetR.blocks rfl
    (upd (upd (upd (upd storeE (N 10) (.inr .unit)) (N 1) (.inr .unit)) (N 10) (.inl .unit)) (N 21) .unit)
    (.inl .unit)
  obtain ⟨J₂, hJ₂, -⟩ := resume_step ch resetR _ hj₂
  have h₀ : storeE (N 7) = .inl .unit := by simp [storeE, upd]
  have h₁ : upd (upd (upd storeE (N 10) (.inr .unit)) (N 1) (.inr .unit)) (N 21) .unit (N 7) = .inl .unit := by
    simp [storeE, upd]
  have h₂ : upd (upd (upd (upd storeE (N 10) (.inr .unit)) (N 1) (.inr .unit)) (N 10) (.inl .unit)) (N 21) .unit
      (N 7) = .inl .unit := by
    simp [storeE, upd]
  rw [h₀] at hK hJ
  rw [h₁] at hK₂
  rw [h₂] at hJ₂
  rw [hK, hJ, mapTree_vis', mapTree_vis', vis_bind, vis_bind]
  refine obs_ne_of_next_pending (α := Unit) (Φ := QE) (A := PE) (f := QE.qa) (g := QE.qb) (g' := QE.qb)
    (Sum.inl PUnit.unit : CVal Unit QE UU) _ _ (Sum.inr PUnit.unit : CVal Unit QE UU)
    ((Sum.inr PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QE (.product UU UU))
    ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QE (.product UU UU))
    (outT K₂) (outT J₂) ?_ ?_ ?_
  · show outT K (.inr unitV) = _
    rw [outT, hK' _ _ hk', hK₂, mapTree_vis', vis_bind]
    rfl
  · show outT J (.inr unitV) = _
    rw [outT, hJ' _ _ hj', hJ₂, mapTree_vis', vis_bind]
    rfl
  · intro e
    cases e

/-- **The reset is not compiled-valid.** -/
theorem entry_reset_invalid
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList entryG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList resetG.erase (List.ofFn exitD)) :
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
  exact choiceObs_entry_ne_reset ch₀
    ((entry_reset_iff hg hg').mp hv ch₀ (fun f hf => (qe_visible f hf).elim) ρ storeE storeE hs hs)

end Silmaril.Isotope.Bridge.NamedFlat.EntryExample
