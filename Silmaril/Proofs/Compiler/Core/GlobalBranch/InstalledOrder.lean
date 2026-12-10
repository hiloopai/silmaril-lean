module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Reflection.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.InstalledOrder.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.CoherenceSupport.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.InstalledProofs

open Core Core.Dynamics Preexec PreexecCat WitnessSmt RankedReplay InstalledOrder
open Silmaril.Compile.Core.Verified.ConvInt
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {z : Choices (ids (preexec a l tid)).length} {d : Layers (ids (preexec a l tid)).length}
  (g : Checked a l tid)

private theorem row (v : Vertex (preexec a l tid)) :
    let x := g.metadata.fixed (valuation a)
    (x.event v).thread = (if v.val = 0 then .initial else .ordinary tid) ∧
    ((x.event v).form = .store .na ∨ (x.event v).form = .load .na) ∧
    (v.val < 2 → x.active v = true ∧ (x.kind v).isWrite = true) := by
  let x := g.metadata.fixed (valuation a)
  suffices ∀ j : Fin (a.rows.length+2), let i := g.inventory.vertex j
    (x.event i).thread = (if j.val = 0 then .initial else .ordinary tid) ∧
    ((x.event i).form = .store .na ∨ (x.event i).form = .load .na) ∧
    (j.val < 2 → x.active i = true ∧ (x.kind i).isWrite = true) from this (v.cast g.inventory.width)
  intro j
  cases j using Fin.cases with
  | zero =>
    refine ⟨rfl,.inl rfl,fun _ => ⟨?_,rfl⟩⟩
    change activeB _ _ (actionId _ (g.inventory.vertex 0)) = true
    rw [g.inventory.vertexId]
    exact g.inventory.createActivity
  | succ r =>
    refine ⟨rfl,?_,?_⟩
    · change formOf (a.carrier.op r) = _ ∨ formOf (a.carrier.op r) = _
      cases a.carrier.op r <;> simp [formOf]
    · intro lt
      change r.val + 1 < 2 at lt
      have eq : r = 0 := Fin.ext (show r.val = 0 by omega)
      subst r
      refine ⟨?_,rfl⟩
      change activeB _ _ (actionId _ (g.inventory.vertex (Fin.succ 0))) = true
      rw [g.inventory.vertexId]
      exact g.inventory.initializerActivity

private theorem same (i j : Vertex (preexec a l tid)) : g.loc i j = true := by
  have positive := l.evaluated.checked.2.1
  have span : l.evaluated.span.contains l.evaluated.span.base := by
    change l.evaluated.observed.base.index ≤ l.evaluated.observed.base.index ∧
      l.evaluated.observed.base.index ≤ l.evaluated.observed.base.index + (l.evaluated.observed.bytes : Int) - 1
    omega
  have kind (v) : (g.inventory.locKind v).isRead = true ∨ (g.inventory.locKind v).isWrite = true := by
    change (g.inventory.event v).form.kind.isRead = true ∨ (g.inventory.event v).form.kind.isWrite = true
    have forms : (g.inventory.event v).form = .store .na ∨ (g.inventory.event v).form = .load .na :=
      (row g v).2.1
    rcases forms with e|e <;> rw [e]
    · exact .inr rfl
    · exact .inl rfl
  have h := g.sameLocation i j
  rcases kind i with r|w <;> rcases kind j with s|t
  · exact (h.1 ⟨r,s⟩).mpr rfl
  · exact (h.2.2.2.1 ⟨r,t⟩).mpr span
  · exact (h.2.2.1 ⟨s,w⟩).mpr span
  · exact (h.2.1 ⟨w,t⟩).mpr (.inl span)

theorem profile : Profile (g.metadata.fixed (valuation a)) tid := by
  refine ⟨by rw [g.inventory.width]; omega,row g,?_⟩
  intro i j ai aj
  have pass := a.canonicalPasses tid
  let e := g.liftEnv (canonical a.carrier (a.fixed tid)) false
  have f := g.liftForward pass false
  refine ⟨same g i j,f.noAsw ai aj,?_⟩
  change e.rel .po i j = _
  apply Bool.eq_iff_iff.mpr
  rw [Bool.and_eq_true_iff,decide_eq_true_eq,decide_eq_true_eq]
  constructor
  · intro po
    have idx : actionId (preexec a l tid) i = i.val := g.inventory.vertexId (i.cast g.inventory.width)
    have h := g.inventory.poEndpoints (x := actionId _ i) (y := actionId _ j) po
    rw [idx] at h
    have first : 1 ≤ i.val := h.1
    exact ⟨by omega,f.po ai aj po⟩
  · rintro ⟨ne,lt⟩
    have sb : Cat.RC11.matrix e "sb" i j = true := g.sbCoverage ai aj lt
    have ini : e.set .i i = false := by
      change (((g.metadata.fixed (valuation a)).event i).thread == .initial) = false
      rw [(row g i).1,ite_eq_right ne]
      rfl
    rw [Cat.RC11.sb_cell,ini] at sb
    simpa using (Bool.and_eq_true_iff.mp sb).2

variable (h : Equations (g.metadata.fixed (valuation a)) z d)

include h in
theorem selectors (r : Rank a.rows.length) (ar : (a.fixed tid).active r = true)
    (rd : ((a.fixed tid).kind r).isRead = true) :
    z.rf (g.rankVertex r) = g.rankVertex ((canonical a.carrier (a.fixed tid)).rf r) := by
  have active : (g.metadata.fixed (valuation a)).active (g.rankVertex r) = true :=
    (g.inventory.rankActivity r).trans ar
  have selected := latest (profile g) h active rd
  have ref := g.localLatest (z := z) (display := false) (a.canonicalPasses tid) r ar rd
  exact selected.unique ⟨ref.active,ref.write,ref.prior,ref.noIntervening⟩

include h in
theorem sources :
    z.rf (g.rankVertex a.guardRank) = g.rankVertex a.guardSource ∧
    z.rf (g.rankVertex a.resultRank) = g.rankVertex a.armRank := by
  have localSources := a.readSources (a.canonicalPasses tid)
  have gr := guardRankRole a tid
  have rr : ((a.fixed tid).kind a.resultRank).isRead = true := by
    change (formOf (a.carrier.op a.resultRank)).kind.isRead = true
    rw [a.resultOp]
    rfl
  exact ⟨(selectors g h _ gr.1 gr.2).trans (congrArg g.rankVertex localSources.1),
    (selectors g h _ (a.activitySplit tid).2.2.2.2 rr).trans (congrArg g.rankVertex localSources.2)⟩

include h in
theorem holds (bounds : ReadBounds a l) : g.script.Holds (encode z) := by
  let x := g.metadata.fixed (valuation a)
  let w := canonical a.carrier (a.fixed tid)
  have valid := (BaseWitness.check_iff _ _ _).mp (g.liftPasses bounds (a.canonicalPasses tid)).1
  apply ((encode_represents z).script_holds_iff x).mpr
  apply passes (profile g) h
  suffices ∀ i : Fin (a.rows.length+2), let v := g.inventory.vertex i
      x.active v = true → (x.kind v).isRead = true → x.value.Allows v (z.rf v) from
    fun v => this (v.cast g.inventory.width)
  intro i
  cases i using Fin.cases with
  | zero => intro _ _ rd; contradiction
  | succ r =>
    intro _ av rd
    have ar := (g.inventory.rankActivity r).symm.trans av
    have value : x.value.Allows (g.rankVertex r) ((g.lift w).rf (g.rankVertex r)) :=
      (valid.1 _ ⟨rd,av⟩).2.2.1
    change x.value.Allows (g.rankVertex r) (z.rf (g.rankVertex r))
    rw [selectors g h r ar rd,← g.liftRf r ar rd]
    exact value

include h in
theorem replay (bounds : ReadBounds a l) (labels : Labels)
    (integerRuntime : isConvInt file q.body.spine.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.body.spine.reader.integerConverter = true) :
    ∃ w final, g.ActiveReadAgreement (encode z) z w ∧ a.Agreement tid labels w final := by
  obtain ⟨hr,w,_,_,reads,_,_,final,run⟩ :=
    g.replays_of_pinned_script (holds g h bounds) labels integerRuntime loadedRuntime
  rw [decode_encode] at reads
  exact ⟨w,final,reads,run⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.InstalledProofs
