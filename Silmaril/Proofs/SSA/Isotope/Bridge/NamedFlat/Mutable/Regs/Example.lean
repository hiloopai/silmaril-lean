module

public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Example.Defs
public import Silmaril.SSA.Isotope.Bridge.NamedFlat.Mutable.Regs.Thms
public import Silmaril.Semantics.ITree.Signature.Thms
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.RawChoice.Observe.Next.Thms

/-! # Proofs: two Boolean registers -/

@[expose] public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.Bridge.NamedFlat.TwoRegExample

open Silmaril.SSA.LambdaRTL
open LambdaSSA.Acyclic.FlatLetCase
open ObserveExample (N)

local notation "UU" => (Ty.coprod Ty.unit Ty.unit : Ty Unit)

abbrev names : Fin (regs.map Prod.fst).length → Reg := fun i => (regs.map Prod.fst)[i]

theorem twoR_accepted : compile twoR exits names = some twoG := by
  have h : ∃ g, compile twoR exits names = some g ∧ g.entry = twoG.entry ∧ ∀ j, g.block j = twoG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j; rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = twoG := by
    cases g
    simp only at he hb
    simp only [twoG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

theorem staleTwoR_accepted : compile staleTwoR exits names = some staleTwoG := by
  have h : ∃ g, compile staleTwoR exits names = some g ∧ g.entry = staleTwoG.entry ∧
      ∀ j, g.block j = staleTwoG.block j :=
    ⟨_, rfl, rfl, fun j => by fin_cases j; rfl⟩
  obtain ⟨g, hg, he, hb⟩ := h
  have e : g = staleTwoG := by
    cases g
    simp only at he hb
    simp only [staleTwoG, he]
    congr 1
    funext j
    exact hb j
  rw [hg, e]

def twoS : RegsSource Reg Reg Q2 twoR regs where
  hone := rfl
  hregs := rfl
  hnodup := by decide
  hparam := by decide
  entryLabel := N 0
  entryBlock := twoBlock
  hentry := rfl
  hlookup := rfl

def staleTwoS : RegsSource Reg Reg Q2 staleTwoR regs where
  hone := rfl
  hregs := rfl
  hnodup := by decide
  hparam := by decide
  entryLabel := N 0
  entryBlock := staleTwoBlock
  hentry := rfl
  hlookup := rfl

/-- Both tables are typed: every backedge carries both registers. -/
theorem two_typed : regsTypedD twoR exits regs exitD (fun _ => none) = true := by decide
theorem staleTwo_typed : regsTypedD staleTwoR exits regs exitD (fun _ => none) = true := by decide

open LambdaSSA.Region (packedExitType)
open Silmaril.Isotope.Semantics (BoundEnv)
open LetCase.Structural.Finite.Stop.PureAtom (CVal Choice ChoiceTotal)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (RAtom encEnv)

local notation "PE" => packedExitType (List.ofFn exitD)

theorem q2_visible : ∀ f : Q2, ¬ IsPure false f := fun f hf => by
  cases f
  exact absurd hf (by simp [IsPure, instrEff, HasEff.eff])

/-- **The compiled iff for two registers.** -/
theorem two_stale_iff
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList twoG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList staleTwoG.erase (List.ofFn exitD)) :
    RepairedRegionValidity (false : Bool) hg hg' ↔ ∀ ch, ChoiceTotal false ch → ∀ ρ : BoundEnv (CVal Unit Q2) (regsβ regs),
      ∀ store store' : Reg → Value (ULift.{1} (RAtom Unit Q2)),
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store (regs.map Prod.fst)[i]) →
        (∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = store' (regs.map Prod.fst)[i]) →
        choiceObs false ch twoR exits store PE = choiceObs false ch staleTwoR exits store' PE :=
  RegsSource.compiledRegionValidity_iff_choiceObs q2_visible twoS staleTwoS (by decide) _ _ two_typed staleTwo_typed
    twoR_accepted staleTwoR_accepted hg hg'

open Silmaril.Elgot (iter)
open Silmaril.Elgot.ITree (Tree vis vis_bind iterate_fixpoint)
open LambdaSSA.Semantics.Interaction (Event liftPrim mapTree mapTransfer request region)
open LetCase.Structural.Finite.Stop.PureAtom.RawChoice (choicePrimitive obs obs_ne_of_next_pending)
open LambdaSSA.Region (packedExitValue)

abbrev V1 := Value (ULift.{1} (RAtom Unit Q2))

theorem call_eq (ch : Choice Unit Q2) (x : V1) :
    liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch) .query x =
      vis (Event.call .query (x.map ULift.down)) (fun y => pure (y.map ULift.up)) := by
  simp only [liftPrim, choicePrimitive, q2_visible, ↓reduceIte, request, mapTree,
    Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  congr 1
  funext r
  exact Silmaril.Elgot.ITree.Signature.Hom.tree_ret _ _ _

noncomputable abbrev M (ch : Choice Unit Q2) :=
  treeModel (liftPrim ULift.up ULift.down (choicePrimitive (false : Bool) ch))

abbrev caseTerm : CFG.Term Reg Reg Q2 := .case (.val (.var (N 1))) (N 20) (.br (N 9) .unit) (N 21) (.br (N 0) .unit)

abbrev unitV : Value (RAtom Unit Q2) := .unit

theorem step_two (ch : Choice Unit Q2) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) twoR.blocks (N 0, v, σ) =
        vis (Event.call .query ((Value.pair (σ (N 7)) (σ (N 8))).map ULift.down)) k ∧
      k (.inr unitV) = pure (.inr (N 0, .unit,
        upd (upd (upd (upd σ (N 10) v) (N 1) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store))) caseTerm
    (upd (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)) (N 7) (r.map ULift.up)), ?_, ?_⟩
  · simp [CFG.Cyclic.step, twoR, twoBlock, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind, upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

theorem step_staleTwo (ch : Choice Unit Q2) (σ : Reg → V1) (v : V1) :
    ∃ k, CFG.Cyclic.step (M ch) staleTwoR.blocks (N 0, v, σ) =
        vis (Event.call .query ((Value.pair (σ (N 7)) (σ (N 8))).map ULift.down)) k ∧
      k (.inr unitV) = pure (.inr (N 0, .unit, upd (upd (upd σ (N 10) v) (N 1) (.inr .unit)) (N 21) .unit)) := by
  refine ⟨fun r => CFG.Term.exec (M ch) (fun label value store => pure (.inr (label, value, store))) caseTerm
    (upd (upd σ (N 10) v) (N 1) (r.map ULift.up)), ?_, ?_⟩
  · simp [CFG.Cyclic.step, staleTwoR, staleTwoBlock, CFG.Body.exec, Op.eval, Val.eval, treeModel, call_eq, vis_bind,
      upd]
  · simp [CFG.Term.exec, Op.eval, Val.eval, treeModel, upd, Value.map]

/-- The actual mutable run from a pending transfer, with numbered exits. -/
noncomputable def resume (ch : Choice Unit Q2) (graph : CFG Reg Reg Q2) (t : CFG.Cyclic.Transfer Reg Reg V1) :=
  iter (CFG.Cyclic.step (M ch) graph.blocks) t >>= fun t => pure (treeExitNumber exits (obs t))

theorem resume_step (ch : Choice Unit Q2) (graph : CFG Reg Reg Q2) (t : CFG.Cyclic.Transfer Reg Reg V1)
    {e : Event Q2 (RAtom Unit Q2) (Value (RAtom Unit Q2))} {k} (hk : CFG.Cyclic.step (M ch) graph.blocks t = vis e k)
    {t' : CFG.Cyclic.Transfer Reg Reg V1} (hk' : k (.inr unitV) = pure (.inr t')) :
    ∃ K, resume ch graph t = vis e K ∧ K (.inr unitV) = resume ch graph t' := by
  refine ⟨fun y => k y >>= fun s => Sum.elim pure (iter (CFG.Cyclic.step (M ch) graph.blocks)) s >>=
    fun t => pure (treeExitNumber exits (obs t)), ?_, ?_⟩
  · unfold resume
    rw [congrFun (iterate_fixpoint _) t, hk]
    simp only [vis_bind, bind_assoc]
  · simp only [hk', pure_bind, Sum.elim_inr]
    rfl

theorem mapTree_vis'.{u, v} {A : Type u} {B : Type v} (a : A → B) {R : Type} (e : Event Q2 (RAtom Unit Q2) R)
    (k : R → Tree (Event Q2 (RAtom Unit Q2)) A) :
    mapTree a (vis e k) = vis e fun r => mapTree a (k r) := by
  simp only [mapTree, Silmaril.Elgot.ITree.Signature.Hom.tree_vis]
  rfl

theorem choiceRun_resume (ch : Choice Unit Q2) (graph : CFG Reg Reg Q2)
    (hentry : graph.entry = .term (.br (N 0) .unit)) (store : Reg → V1) :
    choiceRun (false : Bool) ch graph exits store =
      mapTree (mapTransfer ULift.down) (resume ch graph (N 0, .unit, store)) := by
  unfold choiceRun resume
  rw [show CFG.Cyclic.run (M ch) graph store = iter (CFG.Cyclic.step (M ch) graph.blocks) (N 0, .unit, store) by
    simp [CFG.Cyclic.run, hentry, CFG.Body.exec, CFG.Term.exec, Val.eval, treeModel]]

/-- The store `a = inl ()`, `b = inr ()`. -/
abbrev storeAB : Reg → V1 := upd (fun _ => .inr .unit) (N 7) (.inl .unit)

theorem storeAB_a : storeAB (N 7) = .inl .unit := by simp [storeAB, upd]
theorem storeAB_b : storeAB (N 8) = .inr .unit := by simp [storeAB, upd]

/-- **Both registers are observed, one updated and one preserved.** From
`a = inl ()`, `b = inr ()`, both runs first ask `query((inl (), inr ()))`.
After the reply `inr ()`, the written loop is pending at
`query((inr (), inr ()))` (`a` updated, `b` preserved), and the stale variant
at `query((inl (), inr ()))`. -/
theorem choiceObs_two_ne_stale (ch : Choice Unit Q2) :
    choiceObs (false : Bool) ch twoR exits storeAB PE ≠ choiceObs (false : Bool) ch staleTwoR exits storeAB PE := by
  unfold choiceObs
  rw [choiceRun_resume ch twoR rfl, choiceRun_resume ch staleTwoR rfl]
  obtain ⟨k, hk, hk'⟩ := step_two ch storeAB .unit
  obtain ⟨K, hK, hK'⟩ := resume_step ch twoR _ hk hk'
  obtain ⟨j, hj, hj'⟩ := step_staleTwo ch storeAB .unit
  obtain ⟨J, hJ, hJ'⟩ := resume_step ch staleTwoR _ hj hj'
  obtain ⟨k₂, hk₂, hk₂'⟩ := step_two ch
    (upd (upd (upd (upd storeAB (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit) .unit
  obtain ⟨K₂, hK₂, -⟩ := resume_step ch twoR _ hk₂ hk₂'
  obtain ⟨j₂, hj₂, hj₂'⟩ := step_staleTwo ch
    (upd (upd (upd storeAB (N 10) .unit) (N 1) (.inr .unit)) (N 21) .unit) .unit
  obtain ⟨J₂, hJ₂, -⟩ := resume_step ch staleTwoR _ hj₂ hj₂'
  have e₁ : (Value.pair (storeAB (N 7)) (storeAB (N 8))).map ULift.down =
      (.pair (.inl .unit) (.inr .unit) : Value (RAtom Unit Q2)) := by
    rw [storeAB_a, storeAB_b]; rfl
  have e₂ : (Value.pair
      (upd (upd (upd (upd storeAB (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit (N 7))
      (upd (upd (upd (upd storeAB (N 10) .unit) (N 1) (.inr .unit)) (N 7) (.inr .unit)) (N 21) .unit (N 8))).map
        ULift.down = (.pair (.inr .unit) (.inr .unit) : Value (RAtom Unit Q2)) := by
    simp [upd, storeAB, Value.map]
  have e₃ : (Value.pair (upd (upd (upd storeAB (N 10) .unit) (N 1) (.inr .unit)) (N 21) .unit (N 7))
      (upd (upd (upd storeAB (N 10) .unit) (N 1) (.inr .unit)) (N 21) .unit (N 8))).map ULift.down =
        (.pair (.inl .unit) (.inr .unit) : Value (RAtom Unit Q2)) := by
    simp [upd, storeAB, Value.map]
  rw [e₁] at hK hJ
  rw [e₂] at hK₂
  rw [e₃] at hJ₂
  rw [hK, hJ, mapTree_vis', mapTree_vis', vis_bind, vis_bind]
  refine obs_ne_of_next_pending (α := Unit) (Φ := Q2) (A := PE) (f := Q2.query) (g := Q2.query) (g' := Q2.query)
    ((Sum.inl PUnit.unit, Sum.inr PUnit.unit) : CVal Unit Q2 (.product UU UU)) _ _ (Sum.inr PUnit.unit : CVal Unit Q2 UU)
    ((Sum.inr PUnit.unit, Sum.inr PUnit.unit) : CVal Unit Q2 (.product UU UU))
    ((Sum.inl PUnit.unit, Sum.inr PUnit.unit) : CVal Unit Q2 (.product UU UU))
    (fun r => (mapTree (mapTransfer ULift.down) (K₂ r) >>=
      fun (out : LambdaSSA.Semantics.Interaction.Transfer (RAtom Unit Q2)) => pure (packedExitValue out.1 out.2) :
        Tree (Event Q2 (RAtom Unit Q2)) (Value (RAtom Unit Q2))))
    (fun r => (mapTree (mapTransfer ULift.down) (J₂ r) >>=
      fun (out : LambdaSSA.Semantics.Interaction.Transfer (RAtom Unit Q2)) => pure (packedExitValue out.1 out.2) :
        Tree (Event Q2 (RAtom Unit Q2)) (Value (RAtom Unit Q2)))) ?_ ?_ ?_
  · show mapTree (mapTransfer ULift.down) (K (.inr unitV)) >>= _ = _
    rw [hK', hK₂, mapTree_vis', vis_bind]
    rfl
  · show mapTree (mapTransfer ULift.down) (J (.inr unitV)) >>= _ = _
    rw [hJ', hJ₂, mapTree_vis', vis_bind]
    rfl
  · intro h
    cases h

/-- **The update is not the stale packet**: the two versioned compilations are
not compiled-valid. -/
theorem two_stale_invalid
    (hg : LambdaSSA.Region.HasType (regsβ regs).toList twoG.erase (List.ofFn exitD))
    (hg' : LambdaSSA.Region.HasType (regsβ regs).toList staleTwoG.erase (List.ofFn exitD)) :
    ¬ RepairedRegionValidity (false : Bool) hg hg' := by
  intro hv
  let ch₀ : Choice Unit Q2 := fun _ _ => none
  let ρ : BoundEnv (CVal Unit Q2) (regsβ regs) :=
    BoundEnv.snoc (A := UU) (BoundEnv.snoc (A := UU) (fun i => i.elim0) (Sum.inr PUnit.unit)) (Sum.inl PUnit.unit)
  have hs : ∀ i : Fin (regs.map Prod.fst).length, (encEnv ρ i.val).map ULift.up = storeAB (regs.map Prod.fst)[i] := by
    intro i
    fin_cases i
    · simp [encEnv, ρ, storeAB, upd]; rfl
    · simp [encEnv, ρ, storeAB, upd]; rfl
  exact choiceObs_two_ne_stale ch₀
    ((two_stale_iff hg hg').mp hv ch₀ (fun f hf => (q2_visible f hf).elim) ρ storeAB storeAB hs hs)

end Silmaril.Isotope.Bridge.NamedFlat.TwoRegExample
