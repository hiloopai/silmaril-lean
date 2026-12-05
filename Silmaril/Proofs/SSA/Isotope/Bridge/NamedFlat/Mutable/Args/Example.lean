module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: two blocks with different argument types -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.ArgExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

theorem argR_accepted : compile argR exits (fun i => (regs.map Prod.fst)[i]) = some argG := by
  have h : ∃ g, compile argR exits (fun i => (regs.map Prod.fst)[i]) = some g ∧ g.entry = argG.entry ∧
      ∀ j, g.block j = argG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = argG := by
    cases g
    simp only at he hb
    simp only [argG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

theorem staleArgR_accepted : compile staleArgR exits (fun i => (regs.map Prod.fst)[i]) = some staleArgG := by
  have h : ∃ g, compile staleArgR exits (fun i => (regs.map Prod.fst)[i]) = some g ∧ g.entry = staleArgG.entry ∧
      ∀ j, g.block j = staleArgG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j <;> rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = staleArgG := by
    cases g
    simp only at he hb
    simp only [staleArgG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

def argS : ArgsSource Reg Reg QA argR regs (N 10) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := blockA
  hentry := rfl
  hlookup := rfl

def staleArgS : ArgsSource Reg Reg QA staleArgR regs (N 10) where
  hone := by decide
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  entryLabel := N 0
  entryBlock := blockA
  hentry := rfl
  hlookup := rfl

/-- Both tables are typed: `A` at `p : unit`, `B` at `p : unit + unit`, and
every jump to `B` carries a Boolean and the register. -/
theorem arg_typed : argsTypedD argR exits regs ptys exitD (fun _ => none) = true := by decide
theorem staleArg_typed : argsTypedD staleArgR exits regs ptys exitD (fun _ => none) = true := by decide

/-- A unit argument for `B` is rejected. -/
theorem unitArg_rejected : argsTypedD argR exits regs (fun _ => .unit) exitD (fun _ => none) = false := by decide

open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem qa_visible : ∀ f : QA, ¬ IsPure false f := fun f hf => by
  cases f <;> exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff for the two-block table.** -/
theorem arg_stale_iff
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList argG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList staleArgG.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QA) (regsβ regs),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QA)),
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (regs.map Prod.fst)[i]) →
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (regs.map Prod.fst)[i]) →
        choiceObs false ch argR exits store PE = choiceObs false ch staleArgR exits store' PE :=
  ArgsSource.compiledRegionValidity_iff_choiceObs qa_visible argS staleArgS (by decide) (by decide) (by decide)
    rfl rfl _ _ arg_typed staleArg_typed argR_accepted staleArgR_accepted hg hg'

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request region)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs obs_ne_of_next_pending obs_vis_cancel)
open LambdaSSA.Region (packedExitValue)

abbrev V1 := Value (ULift.{1} (RAtom Unit QA))

theorem call_eq (ch : Choice Unit QA) (f : QA) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) f x =
      vis (Event.call f (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, qa_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

noncomputable abbrev M (ch : Choice Unit QA) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

abbrev unitV : Value (RAtom Unit QA) := .unit

/-- Block `A` requests `qa(a)`. On `inr ()` it writes `a := inl ()` and
jumps to `B` with the reply. -/
theorem step_A (ch : Choice Unit QA) (blocks : List (Reg × CFG.Block Reg Reg QA))
    (hA : blocks.lookup (N 0) = some blockA) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) blocks (N 0, v, σ) = vis (Event.call .qa ((σ (N 7)).map ULift.down)) k ∧
      k (.inr unitV) = pure (.inr (N 2, .inr .unit,
        upd (upd (upd (upd σ (N 10) v) (N 1) (.inr .unit)) (N 7) (.inl .unit)) (N 21) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 2) (.var (N 1))))
    (upd (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)) (N 7) (.inl .unit)), ?_, ?_⟩
  · simp [CFG.Cyclic.step, hA, blockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

/-- Block `B` requests `qb((p, a))`. On `inl ()` it loops with the new
argument `z`. -/
theorem step_B (ch : Choice Unit QA) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) argR.blocks (N 2, v, σ) =
        vis (Event.call .qb ((Value.pair v (σ (N 7))).map ULift.down)) k ∧
      k (.inl unitV) = pure (.inr (N 2, .inl .unit, upd (upd (upd σ (N 10) v) (N 3) (.inl .unit)) (N 20) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.case (.val (.var (N 3))) (N 20) (.br (N 2) (.var (N 3))) (N 21) (.br (N 9) .unit))
    (upd (upd σ (N 10) v) (N 3) (r.map ULift.up)), ?_, ?_⟩
  · have hB : argR.blocks.lookup (N 2) = some blockB := rfl
    simp [CFG.Cyclic.step, hB, blockB, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

/-- The stale `B` loops with its old argument `p`. -/
theorem step_staleB (ch : Choice Unit QA) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) staleArgR.blocks (N 2, v, σ) =
        vis (Event.call .qb ((Value.pair v (σ (N 7))).map ULift.down)) k ∧
      k (.inl unitV) = pure (.inr (N 2, v, upd (upd (upd σ (N 10) v) (N 3) (.inl .unit)) (N 20) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.case (.val (.var (N 3))) (N 20) (.br (N 2) (.var (N 10))) (N 21) (.br (N 9) .unit))
    (upd (upd σ (N 10) v) (N 3) (r.map ULift.up)), ?_, ?_⟩
  · have hB : staleArgR.blocks.lookup (N 2) = some staleBlockB := rfl
    simp [CFG.Cyclic.step, hB, staleBlockB, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QA) (graph : CFG Reg Reg QA) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (obs t))

theorem resume_step (ch : Choice Unit QA) (graph : CFG Reg Reg QA) (t : CFG.Cyclic.Transfer Reg Reg V1)
    {e : Event QA (RAtom Unit QA) (Value (RAtom Unit QA))} {k} (hk : CFG.Cyclic.step (M ch) graph.blocks t = vis e k) :
    ∃ K, resume ch graph t = vis e K ∧ ∀ y (t' : CFG.Cyclic.Transfer Reg Reg V1), k y = pure (.inr t') →
      K y = resume ch graph t' := by
  refine ⟨fun y => k y >>= fun s => Sum.elim pure (iter (CFG.Cyclic.step (M ch) graph.blocks)) s >>=
    fun t => pure (treeExitNumber exits (obs t)), ?_, fun y t' hk' => ?_⟩
  · unfold resume
    rw [congrFun (iterate_fixpoint _) t, hk]
    simp only [vis_bind, bind_assoc]
  · simp only [hk', pure_bind, Sum.elim_inr]
    rfl

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QA (RAtom Unit QA) R)
    (k : R → Tree (Event QA (RAtom Unit QA)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

theorem choiceRun_resume (ch : Choice Unit QA) (graph : CFG Reg Reg QA)
    (hentry : graph.entry = .term (.br (N 0) .unit)) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store =
      mapTree (mapTransfer ULift.down) (resume ch graph (N 0, .unit, store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store = iter (CFG.Cyclic.step (M ch) graph.blocks) (N 0, .unit, store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

/-- The initial store: `a = inl ()`. -/
abbrev storeS : Reg → V1 := fun _ => .inl .unit

/-- The packed-exit observation of a pending run. -/
noncomputable abbrev outT (K : Value (RAtom Unit QA) → Tree (Event QA (RAtom Unit QA)) (Nat × V1))
    (r : Value (RAtom Unit QA)) : Tree (Event QA (RAtom Unit QA)) (Value (RAtom Unit QA)) :=
  mapTree (mapTransfer ULift.down) (K r) >>=
    fun (out : LambdaSSA.Semantics.Interaction.Transfer (RAtom Unit QA)) => pure (packedExitValue out.1 out.2)

/-- **The argument and the register are observed, each preserved
independently.** From `a = inl ()`, both runs ask `qa(inl ())`. After the
reply `inr ()`, `A` writes `a := inl ()` and passes the reply to `B`, so
both ask `qb((inr (), inl ()))`. After the reply `inl ()`, `argR` loops with
the new argument and asks `qb((inl (), inl ()))`, while `staleArgR` keeps
the stale argument and asks `qb((inr (), inl ()))`. -/
theorem choiceObs_arg_ne_stale (ch : Choice Unit QA) :
    choiceObs (false : Bool) ch argR exits storeS PE ≠ choiceObs (false : Bool) ch staleArgR exits storeS PE := by
  unfold choiceObs
  rw [choiceRun_resume ch argR rfl, choiceRun_resume ch staleArgR rfl]
  obtain ⟨k, hk, hk'⟩ := step_A ch argR.blocks rfl storeS .unit
  obtain ⟨K, hK, hK'⟩ := resume_step ch argR _ hk
  obtain ⟨j, hj, hj'⟩ := step_A ch staleArgR.blocks rfl storeS .unit
  obtain ⟨J, hJ, hJ'⟩ := resume_step ch staleArgR _ hj
  have hσA : upd (upd (upd (upd storeS (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inl .unit)) (N 21) .unit (N 7) =
      .inl .unit := by simp [upd]
  obtain ⟨k₂, hk₂, hk₂'⟩ := step_B ch
    (upd (upd (upd (upd storeS (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inl .unit)) (N 21) .unit) (.inr .unit)
  obtain ⟨K₂, hK₂, hK₂'⟩ := resume_step ch argR _ hk₂
  obtain ⟨j₂, hj₂, hj₂'⟩ := step_staleB ch
    (upd (upd (upd (upd storeS (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inl .unit)) (N 21) .unit) (.inr .unit)
  obtain ⟨J₂, hJ₂, hJ₂'⟩ := resume_step ch staleArgR _ hj₂
  obtain ⟨k₃, hk₃, -⟩ := step_B ch (upd (upd (upd
    (upd (upd (upd (upd storeS (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inl .unit)) (N 21) .unit)
    (N 10) (.inr .unit)) (N 3) (.inl .unit)) (N 20) .unit) (.inl .unit)
  obtain ⟨K₃, hK₃, -⟩ := resume_step ch argR _ hk₃
  obtain ⟨j₃, hj₃, -⟩ := step_staleB ch (upd (upd (upd
    (upd (upd (upd (upd storeS (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inl .unit)) (N 21) .unit)
    (N 10) (.inr .unit)) (N 3) (.inl .unit)) (N 20) .unit) (.inr .unit)
  obtain ⟨J₃, hJ₃, -⟩ := resume_step ch staleArgR _ hj₃
  have hσB : upd (upd (upd
      (upd (upd (upd (upd storeS (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inl .unit)) (N 21) .unit)
      (N 10) (.inr .unit)) (N 3) (.inl .unit)) (N 20) .unit (N 7) = .inl .unit := by simp [upd]
  rw [hσA] at hK₂ hJ₂
  rw [hσB] at hK₃ hJ₃
  rw [hK, hJ, mapTree_vis', mapTree_vis', vis_bind, vis_bind]
  intro h
  have h2 := obs_vis_cancel (A := PE) (f := QA.qa) (Sum.inl PUnit.unit : CVal Unit QA UU) _ _
    (Sum.inr PUnit.unit : CVal Unit QA UU) h
  change obs PE (outT K (.inr unitV)) = obs PE (outT J (.inr unitV)) at h2
  rw [outT, outT, hK' _ _ hk', hJ' _ _ hj', hK₂, hJ₂, mapTree_vis', mapTree_vis', vis_bind, vis_bind] at h2
  refine obs_ne_of_next_pending (α := Unit) (Φ := QA) (A := PE) (f := QA.qb) (g := QA.qb) (g' := QA.qb)
    ((Sum.inr PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QA (.product UU UU)) _ _
    (Sum.inl PUnit.unit : CVal Unit QA UU)
    ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QA (.product UU UU))
    ((Sum.inr PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QA (.product UU UU))
    (outT K₃) (outT J₃) ?_ ?_ ?_ h2
  · show outT K₂ (.inl unitV) = _
    rw [outT, hK₂' _ _ hk₂', hK₃, mapTree_vis', vis_bind]
    rfl
  · show outT J₂ (.inl unitV) = _
    rw [outT, hJ₂' _ _ hj₂', hJ₃, mapTree_vis', vis_bind]
    rfl
  · intro e
    cases e

/-- **The stale argument is not compiled-valid.** -/
theorem arg_stale_invalid
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList argG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList staleArgG.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ch₀ : Choice Unit QA := fun _ _ => none
  let ρ : BoundEnv (CVal Unit QA) (regsβ regs) :=
    BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inl PUnit.unit)
  have hs : ∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = storeS (regs.map Prod.fst)[i] := by
    intro i
    fin_cases i
    simp [encEnv, ρ, storeS]
    rfl
  exact choiceObs_arg_ne_stale ch₀
    ((arg_stale_iff hg hg').mp hv ch₀ (fun f hf => (qa_visible f hf).elim) ρ storeS storeS hs hs)

end Silmaril.Isotope.Bridge.NamedFlat.ArgExample
