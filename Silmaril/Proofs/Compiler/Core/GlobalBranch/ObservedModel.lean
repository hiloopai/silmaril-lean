module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Bounded.Observed.Projection.Model.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Smt.Reflection.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms
public import Silmaril.Cerberus.Bmc.WitnessSmt.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
import Silmaril.Cerberus.Bmc.SameLoc.Thms

public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection.Model.Proofs

open Preexec PreexecCat WitnessSmt RankedReplay

theorem selected {n d : Nat} (rs : Fin n → Source) (i : Fin n)
    (hr : (rs i).reading = true) (h : resolves rs d i = true) :
    SelectedEvent rs d i ((choices rs).rf i) := by
  rw [resolves,ite_eq_left hr] at h
  split at h
  next j hj =>
    simp only [choices,hj,List.headD_cons]
    obtain ⟨⟨ha,hw⟩,hs⟩ := Bool.and_eq_true_iff.mp h |>.imp_left Bool.and_eq_true_iff.mp
    refine ⟨ha,by simpa using hw,?_⟩
    cases he : (rs i).selection with
    | none => simp [he] at hs
    | some s =>
      simp [he] at hs
      refine ⟨s,rfl,hs.1,hs.2,?_⟩
      intro v
      have hmem : v ∈ targets rs i ↔ v = j := by simp [hj]
      simp [targets,he] at hmem
      exact eq_comm.trans hmem
  next => contradiction

private theorem checked {n : Nat} (x : Fixed n) (z : Choices n) (h : passes x z = true) :
    Passes x z := by
  rw [passes,Cat.Cached.evalChecks_eq,Bool.and_eq_true] at h
  refine ⟨h.1,?_⟩
  have k := h.2
  split at k
  next bs e => exact ⟨bs,e,k⟩
  next => contradiction

open Generic Core.Dynamics Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}
  {g : Generic.Checked a l tid} {u : Skeleton.Upstream} {es : List Skeleton.Emission}
  {k : Receipt.Static g u es} {x : Cut} {session : String} {m : Sample} (h : Decoded k x session m)

theorem footprint (i : Vertex (preexec a l tid)) (c : Cell) (hc : (h.rows i).cell = some c) :
    c.prov = m.allocation.id ∧ c.offset = 0 ∧ c.index = m.allocation.base ∧
    c.base = m.allocation.base ∧ c.last = m.allocation.base + 3 ∧
    c.last < m.allocation.base + m.allocation.bytes := by
  have hh := h.aligned i
  simp only [agrees,Bool.and_eq_true,hc,Option.all_some] at hh
  have hv := hh.1.1.1.1.2
  simp only [Cell.valid,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at hv
  omega

private theorem span (i : Vertex (preexec a l tid)) (c : Cell) (hc : (h.rows i).cell = some c) :
    c.span = l.evaluated.span := by
  have hh := h.aligned i
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at hh
  have he := hh.1.1.1.1.1.2
  have ha := hh.1.1.1.1.1.1.2.symm
  simp [Receipt.expectedSpan,ha,Source.active,hc] at he
  unfold Cell.span
  rw [he.1,he.2]

private theorem active (i : Vertex (preexec a l tid)) (c : Cell) (hc : (h.rows i).cell = some c) :
    (g.metadata.fixed (valuation a)).active i = true := by
  have hh := h.aligned i
  simp only [agrees,Bool.and_eq_true,beq_iff_eq] at hh
  have ha := hh.1.1.1.1.1.1.2.symm
  exact ha.trans (by simp [Source.active,hc])

theorem equations (i j : Vertex (preexec a l tid)) (c d : Cell)
    (hc : (h.rows i).cell = some c) (hd : (h.rows j).cell = some d) :
    SameLoc.Equations (g.inventory.locKind i) (g.inventory.locKind j) c.span d.span (g.loc i j) ∧
    (⟨((h.rows i).aid,(h.rows j).aid),g.loc i j,
      (g.inventory.locKind j).isRead && ((choices h.rows).rf j == i)⟩ : Pair) ∈ m.pairs := by
  refine ⟨?_,h.matrix.mem_iff.mp ?_⟩
  · rw [span h i c hc,span h j d hd]
    exact (SameLoc.build_eq_some_iff _ _ _).mp g.location_eq i j
  · apply List.mem_map.mpr
    refine ⟨(i,j),List.mem_flatMap.mpr ⟨i,?_,List.mem_map.mpr ⟨j,?_,rfl⟩⟩,rfl⟩
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,active h i c hc⟩
    · exact List.mem_filter.mpr ⟨List.mem_finRange _,active h j d hd⟩

theorem witness :
    g.script.Holds (encode (choices h.rows)) ∧
    WitnessSmt.decode _ (encode_inRange (choices h.rows)) = choices h.rows ∧
    (choices h.rows).rf (g.rankVertex a.guardRank) = g.rankVertex a.guardSource ∧
    (choices h.rows).rf (g.rankVertex a.resultRank) = g.rankVertex a.armRank := by
  have pass := checked _ _ h.accepted
  have repr := encode_represents (choices h.rows)
  have localPass := a.canonicalPasses tid
  have r := g.activeReadAgreement pass repr localPass
  have gr := guardRankRole a tid
  have rr : ((a.fixed tid).kind a.resultRank).isRead = true := by
    change (formOf (a.carrier.op a.resultRank)).kind.isRead = true
    rw [a.resultOp]
    rfl
  exact ⟨(repr.script_holds_iff _).mpr pass,decode_encode _,
    (r.selector _ gr.1 gr.2).trans (congrArg g.rankVertex (a.readSources localPass).1),
    (r.selector _ (a.activitySplit tid).2.2.2.2 rr).trans (congrArg g.rankVertex (a.readSources localPass).2)⟩

theorem endpoints :
    SelectedEvent h.rows m.inverse (g.rankVertex a.guardRank) (g.rankVertex a.guardSource) ∧
    SelectedEvent h.rows m.inverse (g.rankVertex a.resultRank) (g.rankVertex a.armRank) := by
  obtain ⟨_,_,guardEq,resultEq⟩ := witness h
  rw [← guardEq,← resultEq]
  exact ⟨selected _ _ h.guardRead (h.resolved _),selected _ _ h.resultRead (h.resolved _)⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Bounded.Observed.Projection.Model.Proofs
