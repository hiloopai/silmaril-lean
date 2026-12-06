module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Args.Silent.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: a register carried through two silent hops -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.SilentExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

def silentS : SilentSource Reg Reg QS silentR regs (N 10) rank where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  entryLabel := N 0
  entryBlock := blockA
  hentry := rfl
  hlookup := rfl
  hvisEntry := by decide

def staleS : SilentSource Reg Reg QS staleR regs (N 10) rank where
  hparam := by decide
  hregs := by decide
  hnodup := by decide
  hrow := by decide
  hrank := by decide
  entryLabel := N 0
  entryBlock := staleBlockA
  hentry := rfl
  hlookup := rfl
  hvisEntry := by decide

/-- Both tables are typed: every jump carries a Boolean argument and `a`. -/
theorem silent_typed : argsTypedD silentR exits regs ptys exitD (fun _ => none) = true := by decide
theorem stale_typed : argsTypedD staleR exits regs ptys exitD (fun _ => none) = true := by decide

theorem silentR_accepted :
    (compile silentR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide
theorem staleR_accepted :
    (compile staleR exits (fun i : Fin (ins.map Prod.fst).length => (ins.map Prod.fst)[i])).isSome = true := by
  decide

open LambdaSSA.Region (packedExitType packedExitValue)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem qs_visible : ∀ f : QS, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff with two silent hops.** -/
theorem silent_stale_iff
    {g : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile silentR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile silentR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit QS) (regsβ ins),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit QS)),
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (ins.map Prod.fst)[i]) →
        (∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (ins.map Prod.fst)[i]) →
        choiceObs false ch silentR exits store PE = choiceObs false ch staleR exits store' PE :=
  SilentSource.compiledRegionValidity_iff_choiceObs qs_visible silentS staleS (by decide) (by decide) (by decide)
    UU rfl rfl _ _ silent_typed stale_typed accepted accepted' hg hg'

/-- **The derivable contraction of `silentR`'s compiled graph**, for every
valuation of the entry argument and `a`. -/
theorem silent_contract
    {g : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile silentR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile silentR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (ρ : BoundEnv (CVal Unit QS) (regsβ ins)) :
    LetIter.LocallyNameless.Equiv (false : Bool) (Ctx.nil : Ctx Empty (Ty Unit)) BoundCtx.nil
      (graphTm (g.bsubst (valσ (regsβ ins) ρ)) (argsR silentR regs ptys))
      (graphTm ((g.bsubst (valσ (regsβ ins) ρ)).inlineRowsAll
        (silentOrder (g.bsubst (valσ (regsβ ins) ρ))
          fun j => rank ((CFG.Cyclic.Versioning.compile silentR).blocks[j]).1)) (argsR silentR regs ptys))
      PE :=
  silentS.contract_equiv (by decide) (by decide) rfl silent_typed accepted ρ

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request region)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs obs_ne_of_next_pending)

abbrev V1 := Value (ULift.{1} (RAtom Unit QS))

theorem call_eq (ch : Choice Unit QS) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) .q x =
      vis (Event.call .q (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, qs_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

noncomputable abbrev M (ch : Choice Unit QS) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

abbrev unitV : Value (RAtom Unit QS) := .unit

/-- `A` requests `q((p, a))`; on `inr ()` it writes `a` and jumps to `S1`. -/
theorem step_A (ch : Choice Unit QS) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) silentR.blocks (N 0, v, σ) =
        vis (Event.call .q ((Value.pair v (σ (N 7))).map ULift.down)) k ∧
      k (.inr unitV) = pure (.inr (N 3, v,
        upd (upd (upd (upd σ (N 10) v) (N 1) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 3) (.var (N 10))))
    (upd (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)) (N 7) (r.map ULift.up)), ?_, ?_⟩
  · have hA : silentR.blocks.lookup (N 0) = some blockA := rfl
    simp [CFG.Cyclic.step, hA, blockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

/-- The stale `A` jumps to `S1` without the write. -/
theorem step_staleA (ch : Choice Unit QS) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) staleR.blocks (N 0, v, σ) =
        vis (Event.call .q ((Value.pair v (σ (N 7))).map ULift.down)) k ∧
      k (.inr unitV) = pure (.inr (N 3, v, upd (upd (upd σ (N 10) v) (N 1) (.inr .unit)) (N 21) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 3) (.var (N 10))))
    (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)), ?_, ?_⟩
  · have hA : staleR.blocks.lookup (N 0) = some staleBlockA := rfl
    simp [CFG.Cyclic.step, hA, staleBlockA, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

/-- **Silent hop `S1`**: no event; the argument is packed, unpacked and
forwarded. -/
theorem step_S1 (ch : Choice Unit QS) (blocks : List (Reg × CFG.Block Reg Reg QS))
    (h : blocks.lookup (N 3) = some blockS1) (σ : Reg → V1) (v : V1) :
    CFG.Cyclic.step (M ch) blocks (N 3, v, σ) =
      pure (.inr (N 4, v, upd (upd (upd (upd σ (N 10) v) (N 12) (.pair v v)) (N 13) v) (N 14) v)) := by
  simp [CFG.Cyclic.step, h, blockS1, CFG.Body.exec, CFG.Term.exec, Op.eval, Val.eval, treeModel, upd]

/-- **Silent hop `S2`**: no event; the argument is forwarded. -/
theorem step_S2 (ch : Choice Unit QS) (blocks : List (Reg × CFG.Block Reg Reg QS))
    (h : blocks.lookup (N 4) = some blockS2) (σ : Reg → V1) (v : V1) :
    CFG.Cyclic.step (M ch) blocks (N 4, v, σ) = pure (.inr (N 2, v, upd σ (N 10) v)) := by
  simp [CFG.Cyclic.step, h, blockS2, CFG.Body.exec, CFG.Term.exec, Val.eval, upd]

/-- `B` requests `q((p, a))`. -/
theorem step_B (ch : Choice Unit QS) (blocks : List (Reg × CFG.Block Reg Reg QS))
    (h : blocks.lookup (N 2) = some blockB) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) blocks (N 2, v, σ) = vis (Event.call .q ((Value.pair v (σ (N 7))).map ULift.down)) k := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store)))
    (.br (N 11) .unit) (upd (upd σ (N 10) v) (N 5) (r.map ULift.up)), ?_⟩
  simp [CFG.Cyclic.step, h, blockB, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit QS) (graph : CFG Reg Reg QS) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t))

theorem resume_step (ch : Choice Unit QS) (graph : CFG Reg Reg QS) (t : CFG.Cyclic.Transfer Reg Reg V1)
    {e : Event QS (RAtom Unit QS) (Value (RAtom Unit QS))} {k} (hk : CFG.Cyclic.step (M ch) graph.blocks t = vis e k) :
    ∃ K, resume ch graph t = vis e K ∧ ∀ y (t' : CFG.Cyclic.Transfer Reg Reg V1), k y = pure (.inr t') →
      K y = resume ch graph t' := by
  refine ⟨fun y => k y >>= fun s => Sum.elim pure (iter (CFG.Cyclic.step (M ch) graph.blocks)) s >>=
    fun t => pure (treeExitNumber exits (Silmaril.SSA.LambdaRTL.obs t)), ?_, fun y t' hk' => ?_⟩
  · unfold resume
    rw [congrFun (iterate_fixpoint _) t, hk]
    simp only [vis_bind, bind_assoc]
  · simp only [hk', pure_bind, Sum.elim_inr]
    rfl

/-- **A silent step is invisible**: the run continues at the next transfer. -/
theorem resume_silent (ch : Choice Unit QS) (graph : CFG Reg Reg QS) (t t' : CFG.Cyclic.Transfer Reg Reg V1)
    (h : CFG.Cyclic.step (M ch) graph.blocks t = pure (.inr t')) : resume ch graph t = resume ch graph t' := by
  unfold resume
  rw [congrFun (iterate_fixpoint _) t, h, pure_bind]
  rfl

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event QS (RAtom Unit QS) R)
    (k : R → Tree (Event QS (RAtom Unit QS)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

theorem choiceRun_resume (ch : Choice Unit QS) (graph : CFG Reg Reg QS)
    (hentry : graph.entry = .term (.br (N 0) (.var (N 10)))) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store =
      mapTree (mapTransfer ULift.down) (resume ch graph (N 0, store (N 10), store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store =
      iter (CFG.Cyclic.step (M ch) graph.blocks) (N 0, store (N 10), store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

/-- All inputs `inl ()`: the entry argument and `a`. -/
abbrev storeS : Reg → V1 := fun _ => .inl .unit

/-- The packed-exit observation of a pending run. -/
noncomputable abbrev outT (K : Value (RAtom Unit QS) → Tree (Event QS (RAtom Unit QS)) (Nat × V1))
    (r : Value (RAtom Unit QS)) : Tree (Event QS (RAtom Unit QS)) (Value (RAtom Unit QS)) :=
  mapTree (mapTransfer ULift.down) (K r) >>=
    fun (out : LambdaSSA.Semantics.Interaction.Transfer (RAtom Unit QS)) => pure (packedExitValue out.1 out.2)

/-- **The register written at `A` reaches `B` through two silent hops.** From
`p = a = inl ()`, both runs ask `q((inl (), inl ()))`. After the reply
`inr ()`, both pass `S1` and `S2` silently. Then `silentR` asks
`q((inl (), inr ()))` with the written `a`, while `staleR` asks
`q((inl (), inl ()))` with the stale packet. -/
theorem choiceObs_silent_ne_stale (ch : Choice Unit QS) :
    choiceObs (false : Bool) ch silentR exits storeS PE ≠ choiceObs (false : Bool) ch staleR exits storeS PE := by
  unfold choiceObs
  rw [choiceRun_resume ch silentR rfl, choiceRun_resume ch staleR rfl]
  obtain ⟨k, hk, hk'⟩ := step_A ch storeS (storeS (N 10))
  obtain ⟨K, hK, hK'⟩ := resume_step ch silentR _ hk
  obtain ⟨j, hj, hj'⟩ := step_staleA ch storeS (storeS (N 10))
  obtain ⟨J, hJ, hJ'⟩ := resume_step ch staleR _ hj
  -- the silent hops
  have h1 := resume_silent ch silentR _ _ (step_S1 ch silentR.blocks rfl
    (upd (upd (upd (upd storeS (N 10) (storeS (N 10))) (N 1) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit)
    (storeS (N 10)))
  have h2 := resume_silent ch silentR _ _ (step_S2 ch silentR.blocks rfl
    (upd (upd (upd (upd (upd (upd (upd (upd storeS (N 10) (storeS (N 10))) (N 1) (.inr .unit)) (N 7) (.inr .unit))
      (N 21) .unit) (N 10) (storeS (N 10))) (N 12) (.pair (storeS (N 10)) (storeS (N 10)))) (N 13) (storeS (N 10)))
      (N 14) (storeS (N 10)))
    (storeS (N 10)))
  have h1' := resume_silent ch staleR _ _ (step_S1 ch staleR.blocks rfl
    (upd (upd (upd storeS (N 10) (storeS (N 10))) (N 1) (.inr .unit)) (N 21) .unit) (storeS (N 10)))
  have h2' := resume_silent ch staleR _ _ (step_S2 ch staleR.blocks rfl
    (upd (upd (upd (upd (upd (upd (upd storeS (N 10) (storeS (N 10))) (N 1) (.inr .unit)) (N 21) .unit) (N 10)
      (storeS (N 10))) (N 12) (.pair (storeS (N 10)) (storeS (N 10)))) (N 13) (storeS (N 10))) (N 14) (storeS (N 10)))
    (storeS (N 10)))
  obtain ⟨k₂, hk₂⟩ := step_B ch silentR.blocks rfl
    (upd (upd (upd (upd (upd (upd (upd (upd (upd storeS (N 10) (storeS (N 10))) (N 1) (.inr .unit)) (N 7)
      (.inr .unit)) (N 21) .unit) (N 10) (storeS (N 10))) (N 12) (.pair (storeS (N 10)) (storeS (N 10)))) (N 13)
      (storeS (N 10))) (N 14) (storeS (N 10))) (N 10) (storeS (N 10)))
    (storeS (N 10))
  obtain ⟨K₂, hK₂, -⟩ := resume_step ch silentR _ hk₂
  obtain ⟨j₂, hj₂⟩ := step_B ch staleR.blocks rfl
    (upd (upd (upd (upd (upd (upd (upd (upd storeS (N 10) (storeS (N 10))) (N 1) (.inr .unit)) (N 21) .unit)
      (N 10) (storeS (N 10))) (N 12) (.pair (storeS (N 10)) (storeS (N 10)))) (N 13) (storeS (N 10))) (N 14)
      (storeS (N 10))) (N 10) (storeS (N 10)))
    (storeS (N 10))
  obtain ⟨J₂, hJ₂, -⟩ := resume_step ch staleR _ hj₂
  have e₀ : (Value.pair (storeS (N 10)) (storeS (N 7))).map ULift.down =
      (.pair (.inl .unit) (.inl .unit) : Value (RAtom Unit QS)) := rfl
  have e₁ : (Value.pair (storeS (N 10))
      (upd (upd (upd (upd (upd (upd (upd (upd (upd storeS (N 10) (storeS (N 10))) (N 1) (.inr .unit)) (N 7)
        (.inr .unit)) (N 21) .unit) (N 10) (storeS (N 10))) (N 12) (.pair (storeS (N 10)) (storeS (N 10)))) (N 13)
        (storeS (N 10))) (N 14) (storeS (N 10))) (N 10) (storeS (N 10)) (N 7))).map ULift.down =
      (.pair (.inl .unit) (.inr .unit) : Value (RAtom Unit QS)) := by
    simp [upd, Value.map]
  have e₂ : (Value.pair (storeS (N 10))
      (upd (upd (upd (upd (upd (upd (upd (upd storeS (N 10) (storeS (N 10))) (N 1) (.inr .unit)) (N 21) .unit)
        (N 10) (storeS (N 10))) (N 12) (.pair (storeS (N 10)) (storeS (N 10)))) (N 13) (storeS (N 10))) (N 14)
        (storeS (N 10))) (N 10) (storeS (N 10)) (N 7))).map ULift.down =
      (.pair (.inl .unit) (.inl .unit) : Value (RAtom Unit QS)) := by
    simp [upd, storeS, Value.map]
  rw [e₀] at hK hJ
  rw [e₁] at hK₂
  rw [e₂] at hJ₂
  rw [hK, hJ, mapTree_vis', mapTree_vis', vis_bind, vis_bind]
  refine obs_ne_of_next_pending (α := Unit) (Φ := QS) (A := PE) (f := QS.q) (g := QS.q) (g' := QS.q)
    ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QS (.product UU UU)) _ _
    (Sum.inr PUnit.unit : CVal Unit QS UU)
    ((Sum.inl PUnit.unit, Sum.inr PUnit.unit) : CVal Unit QS (.product UU UU))
    ((Sum.inl PUnit.unit, Sum.inl PUnit.unit) : CVal Unit QS (.product UU UU))
    (outT K₂) (outT J₂) ?_ ?_ ?_
  · show outT K (.inr unitV) = _
    rw [outT, hK' _ _ hk', h1, h2, hK₂, mapTree_vis', vis_bind]
    rfl
  · show outT J (.inr unitV) = _
    rw [outT, hJ' _ _ hj', h1', h2', hJ₂, mapTree_vis', vis_bind]
    rfl
  · intro e
    cases e

/-- **The stale forwarded packet is not compiled-valid.** -/
theorem silent_stale_invalid
    {g : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile silentR).blocks.length exits.length
      (ins.map Prod.fst).length}
    {g' : LambdaSSA.FiniteCFG QS (CFG.Cyclic.Versioning.compile staleR).blocks.length exits.length
      (ins.map Prod.fst).length}
    (accepted : compile silentR exits (fun i => (ins.map Prod.fst)[i]) = some g)
    (accepted' : compile staleR exits (fun i => (ins.map Prod.fst)[i]) = some g')
    (hg : LambdaSSA.Region.HasType (regsβ ins).toList g.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ ins).toList g'.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ch₀ : Choice Unit QS := fun _ _ => none
  let ρ : BoundEnv (CVal Unit QS) (regsβ ins) :=
    BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inl PUnit.unit)) (Sum.inl PUnit.unit)
  have hs : ∀ i : Fin (ins.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = storeS (ins.map Prod.fst)[i] := by
    intro i
    fin_cases i <;> rfl
  exact choiceObs_silent_ne_stale ch₀
    ((silent_stale_iff accepted accepted' hg hg').mp hv ch₀ (fun f hf => (qs_visible f hf).elim) ρ storeS storeS hs hs)

end Silmaril.Isotope.Bridge.NamedFlat.SilentExample
