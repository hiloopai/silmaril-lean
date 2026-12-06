module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.RC11.Defs
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.Forward.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.Thms
import Silmaril.Cerberus.Bmc.Cat.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Thms
import Silmaril.Cerberus.Bmc.Cat.Program.Cached.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Cerberus.Bmc.PreexecSmt.Thms
import Silmaril.Cerberus.Bmc.GenericExtraction.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Core.MemoryTrace.IntSlot Preexec PreexecCat WitnessSmt RankedReplay Cat
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Core.Dynamics.Program} {seed : Mem.Concrete.State} {base : Core.Dynamics.Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat} {w : Choices (a.rows.length+1)} {display : Bool}

private theorem cartesianMem (xs ys : List ActionId) (x y : ActionId) : (x,y) ∈ cartesian xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [cartesian]

private def closedOrder {σ : Type} (f : Fragment σ) : Prop :=
  ∀ {x y}, (x,y) ∈ f.order → x ∈ f.actions.map Action.id ∧ y ∈ f.actions.map Action.id

private theorem closedSeq {σ : Type} {f g : Fragment σ} (hf : closedOrder f) (hg : closedOrder g) : closedOrder (f.seq g) := by
  intro x y h
  simp only [Fragment.seq,List.mem_append,cartesianMem,List.map_append] at h ⊢
  rcases h with (cross | left) | right
  · exact ⟨Or.inl cross.1,Or.inr cross.2⟩
  · exact ⟨Or.inl (hf left).1,Or.inl (hf left).2⟩
  · exact ⟨Or.inr (hg right).1,Or.inr (hg right).2⟩

private theorem walkClosed (a : Ranked.Projection q slot) : closedOrder (walk a) := by
  have empty (as : List (Action Branch.ReadValues)) : closedOrder ⟨as,[]⟩ := by simp [closedOrder]
  have endWalk : closedOrder (body a).walk := closedSeq (closedSeq (empty _) (empty _)) (empty _)
  unfold walk
  generalize a.prefixRanks = rs
  induction rs with
  | nil => exact endWalk
  | cons r rs ih => exact closedSeq (empty _) ih

private theorem walkNames (a : Ranked.Projection q slot) : (walk a).actions.map Action.id =
    ((List.finRange a.rows.length).map Fin.succ).map rankId := by
  rw [a.staticRanks]
  unfold walk
  generalize a.prefixRanks = rs
  induction rs with
  | nil => rfl
  | cons r rs ih => exact congrArg (rankId r :: ·) ih

private theorem walkBodyId (a : Ranked.Projection q slot) (id : ActionId) :
    id ∈ (walk a).actions.map Action.id ↔ ∃ r : Rank a.rows.length, r ≠ 0 ∧ id = rankId r := by
  rw [walkNames]
  constructor
  · intro h
    obtain ⟨r,hr,eq⟩ := List.mem_map.mp h
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp hr
    exact ⟨s.succ,Fin.succ_ne_zero _,eq.symm⟩
  · rintro ⟨r,hr,rfl⟩
    cases r using Fin.cases with
    | zero => contradiction
    | succ s => exact List.mem_map.mpr ⟨s.succ,List.mem_map.mpr ⟨s,List.mem_finRange _,rfl⟩,rfl⟩

private theorem bodyIdMin (a : Ranked.Projection q slot) {id : ActionId} (h : id ∈ (walk a).actions.map Action.id) : 2 ≤ id := by
  obtain ⟨r,nz,rfl⟩ := (walkBodyId a id).mp h
  have hv : r.val ≠ 0 := fun h => nz (Fin.ext h)
  exact Nat.add_le_add_right (Nat.one_le_iff_ne_zero.mpr hv) 1

theorem poEndsProof (i : Inventory a l tid) {x y : ActionId} (h : rawB (preexec a l tid).po x y = true) : 1 ≤ x ∧ 2 ≤ y := by
  change (preexec a l tid).po.contains (x,y) = true at h
  have h' := List.contains_iff_mem.mp h
  rw [i.po_eq,expectedPo,List.mem_append,cartesianMem] at h'
  rcases h' with first | body
  · have eq : x = 1 := by simpa using first.1
    exact ⟨by rw [eq],bodyIdMin a first.2⟩
  · exact ⟨Nat.le_trans (by decide : 1 ≤ 2) (bodyIdMin a (walkClosed a body).1),
      bodyIdMin a (walkClosed a body).2⟩

theorem initializerPoProof (g : Checked a l tid) {z : Choices (ids (preexec a l tid)).length}
    (r : Rank a.rows.length) (nr : r ≠ 0) :
    (g.candidateEnv z display).rel .po (g.rankVertex 0) (g.rankVertex r) = true := by
  change rawB (preexec a l tid).po (actionId _ (g.inventory.vertex 1)) (actionId _ (g.inventory.vertex r.succ)) = true
  rw [g.inventory.vertexId 1,g.inventory.rankId r]
  change (preexec a l tid).po.contains (1,rankId r) = true
  apply List.contains_iff_mem.mpr
  rw [g.inventory.po_eq,expectedPo,List.mem_append,cartesianMem]
  exact Or.inl ⟨by simp,(walkBodyId a _).mpr ⟨r,nr,rfl⟩⟩

theorem guardedCtrlProof (i : Inventory a l tid) (x y : ActionId) :
    guardedB (preexec a l tid) (preexec a l tid).ctrl (valuation a) x y = true ↔
      activeB (preexec a l tid) (valuation a) x = true ∧ activeB (preexec a l tid) (valuation a) y = true ∧
        x = rankId a.guardRank ∧ (y = rankId a.yesRank ∨ y = rankId a.noRank) := by
  simp [guardedB,rawB,i.ctrl_eq,Branch.Body.ctrl,cartesianMem,body,and_assoc]

private theorem rankActive (g : Checked a l tid) (r : Rank a.rows.length) :
    (g.liftEnv w display).active (g.rankVertex r) = (a.fixed tid).active r := g.inventory.rankActivity r

private theorem poForward (g : Checked a l tid) {x y : Vertex (preexec a l tid)}
    (hx : (g.liftEnv w display).active x = true) (hy : (g.liftEnv w display).active y = true)
    (edge : (g.liftEnv w display).rel .po x y = true) : x < y := by
  suffices h : ∀ u v : Fin (a.rows.length+2), (g.liftEnv w display).active (g.inventory.vertex u) = true →
      (g.liftEnv w display).active (g.inventory.vertex v) = true →
      (g.liftEnv w display).rel .po (g.inventory.vertex u) (g.inventory.vertex v) = true →
      g.inventory.vertex u < g.inventory.vertex v by
    exact h (x.cast g.inventory.width) (y.cast g.inventory.width) hx hy edge
  intro u v hu hv hpo
  change rawB (preexec a l tid).po (actionId _ (g.inventory.vertex u)) (actionId _ (g.inventory.vertex v)) = true at hpo
  rw [g.inventory.vertexId u,g.inventory.vertexId v] at hpo
  have ends := poEndsProof g.inventory hpo
  cases u using Fin.cases with
  | zero => exact ((by decide : ¬ 1 ≤ 0) ends.1).elim
  | succ r =>
    cases v using Fin.cases with
    | zero => exact ((by decide : ¬ 2 ≤ 0) ends.2).elim
    | succ s =>
      have ns : s ≠ 0 := fun h => by
        subst s
        exact (by decide : ¬ 2 ≤ 1) ends.2
      by_cases nr : r = 0
      · subst r
        exact Nat.add_lt_add_right (Nat.pos_of_ne_zero (fun h => ns (Fin.ext h))) 1
      · have hr := (rankActive (w := w) (display := display) g r).symm.trans hu
        have hs := (rankActive (w := w) (display := display) g s).symm.trans hv
        change rawB (preexec a l tid).po (rankId r) (rankId s) = true at hpo
        rw [g.inventory.ordinaryPo r s nr ns hr hs] at hpo
        change decide (r ≠ 0 ∧ s ≠ 0 ∧ r < s) = true at hpo
        exact Nat.add_lt_add_right (of_decide_eq_true hpo).2.2 1

private theorem latestRead (a : Ranked.Projection q slot) {tid : Nat} {w : Choices (a.rows.length+1)}
    (pass : Passes (a.fixed tid) w) {r : Rank a.rows.length} (act : (a.fixed tid).active r = true)
    (rd : ((a.fixed tid).kind r).isRead = true) : RC11.LatestWrite ((a.fixed tid).env w) r (w.rf r) := by
  have nz : r ≠ 0 := fun h => by subst r; contradiction
  have op : a.carrier.op r = .read := by
    change (formOf (a.carrier.op r)).kind.isRead = true at rd
    cases e : a.carrier.op r with
    | read => rfl
    | write => simp [e,formOf,ConcreteRC11.Form.kind,BaseWitness.Kind.isRead] at rd
  obtain ⟨pre,post,split⟩ := List.append_of_mem ((Carrier.activeProjection.2 r).mpr ⟨nz,act⟩)
  let L := (a.serial tid).toLinked
  rw [(L.readAt pass pre post r split op).1,← Carrier.prefix_eq_of_split split]
  exact L.prefixSource r nz

private theorem rfName (g : Checked a l tid) {x y : Vertex (preexec a l tid)}
    (hy : (g.liftEnv w display).active y = true) (edge : (g.liftEnv w display).rel .rf x y = true) :
    ∃ r : Rank a.rows.length, y = g.rankVertex r ∧ x = g.rankVertex (w.rf r) ∧
      (a.fixed tid).active r = true ∧ ((a.fixed tid).kind r).isRead = true := by
  have caseV (v : Fin (a.rows.length+2))
      (av : (g.liftEnv w display).active (g.inventory.vertex v) = true)
      (rf : (g.liftEnv w display).rel .rf x (g.inventory.vertex v) = true) :
      ∃ r : Rank a.rows.length, g.inventory.vertex v = g.rankVertex r ∧ x = g.rankVertex (w.rf r) ∧
        (a.fixed tid).active r = true ∧ ((a.fixed tid).kind r).isRead = true := by
    have read := (BaseWitness.rf_iff (g.candidate (g.lift w)).witness x (g.inventory.vertex v)).mp rf
    cases v using Fin.cases with
    | zero => exact False.elim (by have := read.1; contradiction)
    | succ r =>
      have ar := (rankActive (w := w) (display := display) g r).symm.trans av
      have rd : ((a.fixed tid).kind r).isRead = true := read.1
      have eq := read.2
      change (g.lift w).rf (g.rankVertex r) = x at eq
      rw [g.liftRf r ar rd] at eq
      exact ⟨r,rfl,eq.symm,ar,rd⟩
  exact caseV (y.cast g.inventory.width) hy edge

private theorem coForward (g : Checked a l tid) {x y : Vertex (preexec a l tid)}
    (edge : (g.liftEnv w display).rel .co x y = true) : x < y := by
  have h := ((BaseWitness.co_iff (g.candidate (g.lift w)).witness x y).mp edge).1
  change (x.val : Int) < (y.val : Int) at h
  exact Int.ofNat_lt.mp h

private theorem frForward (g : Checked a l tid) (pass : Passes (a.fixed tid) w) {x y s : Vertex (preexec a l tid)}
    (ax : (g.liftEnv w display).active x = true) (ay : (g.liftEnv w display).active y = true)
    (rf : (g.liftEnv w display).rel .rf s x = true) (co : (g.liftEnv w display).rel .co s y = true)
    (ne : x ≠ y) : x < y := by
  obtain ⟨r,rfl,rfl,act,rd⟩ := rfName g ax rf
  have latest := latestRead a pass act rd
  have forward := coForward g co
  by_contra hn
  have back : y < g.rankVertex r := lt_of_le_of_ne (le_of_not_gt hn) (Ne.symm ne)
  have caseV (v : Fin (a.rows.length+2)) (h : g.inventory.vertex v = y) : False := by
    cases v using Fin.cases with
    | zero =>
      rw [← h] at forward
      exact Nat.not_lt_zero _ forward
    | succ j =>
      have hj : g.rankVertex j = y := h
      have aj := (rankActive (w := w) (display := display) g j).symm.trans (hj.symm ▸ ay)
      have wr := ((BaseWitness.co_iff (g.candidate (g.lift w)).witness (g.rankVertex (w.rf r)) y).mp co).2.2.1
      rw [← hj] at wr forward back
      have lw : (((a.fixed tid).env w).set .w j) = true := wr
      exact latest.noIntervening aj lw (Nat.lt_of_succ_lt_succ forward) (Nat.lt_of_succ_lt_succ back)
  exact caseV (y.cast g.inventory.width) rfl

private theorem initialIff (g : Checked a l tid) {z : Choices (ids (preexec a l tid)).length} (v : Vertex (preexec a l tid)) :
    (g.candidateEnv z display).set .i v = (v.val == 0) := by
  have h (i : Fin (a.rows.length+2)) : (g.candidateEnv z display).set .i (g.inventory.vertex i) = (i.val == 0) := by
    cases i using Fin.cases with
    | zero => rfl
    | succ r => simp [Checked.candidateEnv,ConcreteRC11.Candidate.envForRC11,Checked.candidate,Checked.metadata,
        PreexecSmt.Metadata.candidate,Checked.baseMetadata,Inventory.event,Inventory.vertex,describe,ConcreteRC11.Event.inSet]
  exact h (v.cast g.inventory.width)

theorem formProof (g : Checked a l tid) {z : Choices (ids (preexec a l tid)).length}
    (v : Vertex (preexec a l tid)) :
    ((g.candidate z).event v).form = .load .na ∨ ((g.candidate z).event v).form = .store .na := by
  have h (i : Fin (a.rows.length+2)) : ((g.candidate z).event (g.inventory.vertex i)).form = .load .na ∨
      ((g.candidate z).event (g.inventory.vertex i)).form = .store .na := by
    cases i using Fin.cases with
    | zero => exact Or.inr rfl
    | succ r =>
      change formOf (a.carrier.op r) = .load .na ∨ formOf (a.carrier.op r) = .store .na
      cases a.carrier.op r
      · exact Or.inl rfl
      · exact Or.inr rfl
  exact h (v.cast g.inventory.width)

private theorem nonAtomic (g : Checked a l tid) (v : Vertex (preexec a l tid)) :
    ((g.candidate (g.lift w)).event v).form.order = .na := by
  rcases formProof (z := g.lift w) g v with h | h <;> simp [h,ConcreteRC11.Form.order]

theorem forwardProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w) (display : Bool) :
    RC11.ForwardInputs (g.liftEnv w display) := by
  refine ⟨fun ha hb h => poForward g ha hb h,?_,?_,fun _ _ h => coForward g h,
    fun ax ay _ rf co ne => frForward g pass ax ay rf co ne,?_,?_,?_⟩
  · intro x y _ _ init ord
    change (g.candidateEnv (g.lift w) display).set .i x = true at init
    change (g.candidateEnv (g.lift w) display).set .i y = false at ord
    rw [initialIff g x] at init
    rw [initialIff g y] at ord
    have hx := beq_iff_eq.mp init
    have hy := Bool.eq_false_iff.mp ord
    change x.val < y.val
    by_contra hn
    exact hy (beq_iff_eq.mpr (by omega))
  · intro x y _ hy rf
    obtain ⟨r,rfl,rfl,act,rd⟩ := rfName g hy rf
    exact Nat.add_lt_add_right (latestRead a pass act rd).prior 1
  · intro x y _ _
    change rawB (preexec a l tid).asw (actionId _ x) (actionId _ y) = false
    rw [g.inventory.asw_eq]
    rfl
  · intro v _
    change (((g.candidate (g.lift w)).event v).form.order == .release) = false ∧
      (((g.candidate (g.lift w)).event v).form.order == .acqRel) = false
    rw [nonAtomic g v]
    exact ⟨rfl,rfl⟩
  · intro v _
    change (((g.candidate (g.lift w)).event v).form.order == .seqCst) = false
    rw [nonAtomic g v]
    rfl

private theorem threadAt (g : Checked a l tid) {z : Choices (ids (preexec a l tid)).length} (v : Vertex (preexec a l tid)) :
    ((g.candidate z).event v).thread = if v.val = 0 then .initial else .ordinary tid := by
  have h (i : Fin (a.rows.length+2)) : ((g.candidate z).event (g.inventory.vertex i)).thread =
      if i.val = 0 then .initial else .ordinary tid := by
    cases i using Fin.cases with
    | zero => rfl
    | succ r =>
      change ConcreteRC11.Thread.ordinary tid = (if r.val+1 = 0 then .initial else .ordinary tid)
      simp
  exact h (v.cast g.inventory.width)

private theorem memoryEvent (g : Checked a l tid) {z : Choices (ids (preexec a l tid)).length} (v : Vertex (preexec a l tid)) :
    (g.candidateEnv z display).set .r v = true ∨ (g.candidateEnv z display).set .w v = true := by
  have h (i : Fin (a.rows.length+2)) : (g.candidateEnv z display).set .r (g.inventory.vertex i) = true ∨
      (g.candidateEnv z display).set .w (g.inventory.vertex i) = true := by
    cases i using Fin.cases with
    | zero => exact Or.inr rfl
    | succ r =>
      change (formOf (a.carrier.op r)).kind.isRead = true ∨ (formOf (a.carrier.op r)).kind.isWrite = true
      cases a.carrier.op r
      · exact Or.inl rfl
      · exact Or.inr rfl
  exact h (v.cast g.inventory.width)

private theorem externalOrdered (g : Checked a l tid) {z : Choices (ids (preexec a l tid)).length} {x y : Vertex (preexec a l tid)}
    (ax : (g.candidateEnv z display).active x = true) (ay : (g.candidateEnv z display).active y = true)
    (ext : (g.candidateEnv z display).rel .ext x y = true) :
    (RC11.matrix (g.candidateEnv z display) "hb").Holds x y ∨ (RC11.matrix (g.candidateEnv z display) "hb").Holds y x := by
  change (!(((g.candidate z).event x).thread == ((g.candidate z).event y).thread)) = true at ext
  rw [threadAt (z := z) g x,threadAt (z := z) g y] at ext
  by_cases hx : x.val = 0 <;> by_cases hy : y.val = 0
  · simp [hx,hy] at ext
  · have ix : (g.candidateEnv z display).set .i x = true := by simp [initialIff g x,hx]
    have iy : (g.candidateEnv z display).set .i y = false := by
      rw [initialIff g y]
      exact Bool.eq_false_iff.mpr (fun h => hy (beq_iff_eq.mp h))
    exact Or.inl (RC11.hbOfSb ax ay (RC11.sbOfInitial _ ax ay ix iy (memoryEvent g y)))
  · have ix : (g.candidateEnv z display).set .i x = false := by
      rw [initialIff g x]
      exact Bool.eq_false_iff.mpr (fun h => hx (beq_iff_eq.mp h))
    have iy : (g.candidateEnv z display).set .i y = true := by simp [initialIff g y,hy]
    exact Or.inr (RC11.hbOfSb ay ax (RC11.sbOfInitial _ ay ax iy ix (memoryEvent g x)))
  · simp [hx,hy] at ext

theorem pinnedChecksProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w) (display : Bool) :
    Cat.Cached.evalChecks (g.liftEnv w display) Cat.RC11.program = .ok [true,true,true,true,true] := by
  rw [Cat.Cached.evalChecks_eq]
  exact RC11.acceptsForward (forwardProof g pass display)

theorem pinnedReportProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w) (display : Bool) :
    ∃ r, Cat.Cached.run (g.liftEnv w display) Cat.RC11.program = .ok r ∧
      r.consistent = true ∧ r.ub = [("race",[])] := by
  rw [Cat.Cached.run_eq]
  exact RC11.acceptsRaceFree (forwardProof g pass display) (externalOrdered g)

private theorem rankReportedRf (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length) (display : Bool)
    (s r : Rank a.rows.length) (source : (a.fixed tid).active s = true)
    (active : (a.fixed tid).active r = true) (read : ((a.fixed tid).kind r).isRead = true)
    (selector : z.rf (g.rankVertex r) = g.rankVertex s) :
    (rankId s,rankId r) ∈ GenericExtraction.reportRelation (preexec a l tid) (valuation a)
      (g.candidate z) display .rf := by
  let e := preexec a l tid
  let c := g.candidate z
  let x := g.rankVertex s
  let y := g.rankVertex r
  have ix : actionId e x = rankId s := g.inventory.rankId _
  have iy : actionId e y = rankId r := g.inventory.rankId _
  have ordinary (r : Rank a.rows.length) : (c.event (g.rankVertex r)).thread ≠ .initial := by
    change ConcreteRC11.Thread.ordinary tid ≠ .initial
    intro h
    cases h
  rw [← ix,← iy]
  refine (GenericExtraction.mem_reportRelation_iff e g.inventory.uniqueIds (valuation a) c g.partition display .rf x y).mpr
    ⟨(GenericExtraction.mem_blockingRelation_iff e g.inventory.uniqueIds (valuation a) c display .rf x y).mpr ?_,
      ordinary _,ordinary _⟩
  have shown (v) : (c.event v).form.showInReport display = true := by
    change ((g.candidate z).event v).form.showInReport display = true
    rcases formProof (z := z) g v with h | h <;> simp [h,ConcreteRC11.Form.showInReport]
  exact ⟨⟨(g.inventory.rankActivity s).trans source,shown x⟩,
    ⟨(g.inventory.rankActivity r).trans active,shown y⟩,(BaseWitness.rf_iff c.witness x y).mpr ⟨read,selector⟩⟩

section Candidate

variable {z : Choices (ids (preexec a l tid)).length}

private theorem candidateActive (g : Checked a l tid) (r : Rank a.rows.length) :
    (g.candidateEnv z display).active (g.rankVertex r) = (a.fixed tid).active r := g.inventory.rankActivity r

private theorem candidateValid (g : Checked a l tid) (pass : Passes (g.metadata.fixed (valuation a)) z) :
    ((g.candidate z).witness).Valid (g.candidateEnv z display).active (g.metadata.fixed (valuation a)).initial :=
  (BaseWitness.check_iff ..).mp pass.1

theorem sbCoverageProof (g : Checked a l tid) {x y : Vertex (preexec a l tid)}
    (ax : (g.candidateEnv z display).active x = true) (ay : (g.candidateEnv z display).active y = true)
    (lt : x < y) : (RC11.matrix (g.candidateEnv z display) "sb").Holds x y := by
  suffices coverage : ∀ x y : Fin (a.rows.length+2),
      (g.candidateEnv z display).active (g.inventory.vertex x) = true →
      (g.candidateEnv z display).active (g.inventory.vertex y) = true → x < y →
      (RC11.matrix (g.candidateEnv z display) "sb").Holds (g.inventory.vertex x) (g.inventory.vertex y) by
    exact coverage (x.cast g.inventory.width) (y.cast g.inventory.width) ax ay lt
  intro u v hu hv huv
  cases v using Fin.cases with
  | zero => exact (Nat.not_lt_zero _ huv).elim
  | succ s =>
    cases u using Fin.cases with
    | zero =>
      have nonInit : (g.candidateEnv z display).set .i (g.inventory.vertex s.succ) = false := by
        rw [initialIff g]
        change (s.val+1 == 0) = false
        simp
      exact RC11.sbOfInitial _ hu hv rfl nonInit (memoryEvent g _)
    | succ r =>
      have h : r < s := Nat.lt_of_succ_lt_succ huv
      have ns : s ≠ 0 := fun eq => by subst s; exact Nat.not_lt_zero _ h
      apply RC11.sbOfPo _ hu hv
      by_cases nr : r = 0
      · subst r
        exact initializerPoProof g s ns
      change rawB (preexec a l tid).po (actionId _ (g.inventory.vertex r.succ)) (actionId _ (g.inventory.vertex s.succ)) = true
      rw [g.inventory.rankId r,g.inventory.rankId s,g.inventory.ordinaryPo r s nr ns
        ((candidateActive (z := z) (display := display) g r).symm.trans hu)
        ((candidateActive (z := z) (display := display) g s).symm.trans hv)]
      exact decide_eq_true ⟨nr,ns,h⟩

theorem orderedCandidateProof (g : Checked a l tid) (pass : Passes (g.metadata.fixed (valuation a)) z) (display : Bool) :
    RC11.OrderedSlot (g.candidateEnv z display) := by
  refine ⟨fun ax ay lt => sbCoverageProof g ax ay lt,?_,?_⟩
  · intro x _ read
    change ((g.candidate z).event x).form.kind.isRead = true at read
    change ((g.candidate z).event x).form.kind.isWrite = false
    rcases formProof (z := z) g x with hx | hx
    · rw [hx]; rfl
    · rw [hx] at read; contradiction
  · intro x y ax ay wx wy ne
    have positive := l.evaluated.checked.2.1
    have span : l.evaluated.span.contains l.evaluated.span.base := by
      change l.evaluated.observed.base.index ≤ l.evaluated.observed.base.index ∧
        l.evaluated.observed.base.index ≤ l.evaluated.observed.base.index + (l.evaluated.observed.bytes : Int) - 1
      omega
    have xy := ((g.sameLocation x y).2.1 ⟨wx,wy⟩).mpr (Or.inl span)
    have yx := ((g.sameLocation y x).2.1 ⟨wy,wx⟩).mpr (Or.inl span)
    have clock := (candidateValid (display := display) g pass).2.1 x y ⟨wx,wy,ax,ay,ne,xy⟩
    rcases lt_or_gt_of_ne clock with lt | gt
    · exact Or.inl ((BaseWitness.co_iff (g.candidate z).witness x y).mpr ⟨lt,wx,wy,xy⟩)
    · exact Or.inr ((BaseWitness.co_iff (g.candidate z).witness y x).mpr ⟨gt,wy,wx,yx⟩)

theorem candidateCoProof (g : Checked a l tid) (pass : Passes (g.metadata.fixed (valuation a)) z)
    {x y : Vertex (preexec a l tid)} (ax : (g.candidateEnv z display).active x = true)
    (ay : (g.candidateEnv z display).active y = true) (wx : (g.candidateEnv z display).set .w x = true)
    (wy : (g.candidateEnv z display).set .w y = true) :
    (g.candidateEnv z display).rel .co x y = true ↔ x < y := by
  obtain ⟨bs,run,ok⟩ := pass.2
  rw [PreexecSmt.evalChecks_eq g.metadata (valuation a) z display] at run
  have checks := RC11.readChecks (g.candidateEnv z display) run ok
  have excludesReverse (lt : x < y) (back : (g.candidateEnv z display).rel .co y x = true) : False :=
    checks.noBackwardCoSb ax ay wx wy (sbCoverageProof g ax ay lt) back
  constructor
  · intro co
    rcases lt_trichotomy x y with lt | eq | gt
    · exact lt
    · subst y
      exact (Int.lt_irrefl _ ((BaseWitness.co_iff (g.candidate z).witness x x).mp co).1).elim
    · exact (checks.noBackwardCoSb ay ax wy wx (sbCoverageProof g ay ax gt) co).elim
  · intro lt
    exact ((orderedCandidateProof g pass display).coTotal ax ay wx wy (ne_of_lt lt)).resolve_right (excludesReverse lt)

theorem candidateReadsProof (g : Checked a l tid) (pass : Passes (g.metadata.fixed (valuation a)) z)
    (r : Rank a.rows.length) (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    RC11.ReadSources (g.candidateEnv z display) (g.rankVertex r) := by
  have active := (candidateActive (z := z) (display := display) g r).trans act
  let c := g.candidate z
  let j := g.rankVertex r
  refine ⟨active,rd,⟨z.rf j,(BaseWitness.rf_iff c.witness _ _).mpr ⟨rd,rfl⟩⟩,?_⟩
  intro x edge
  have e := ((BaseWitness.rf_iff c.witness x j).mp edge).2
  have fact := (candidateValid (display := display) g pass).1 j ⟨rd,active⟩
  change z.rf j = x at e
  have facts : (g.candidateEnv z display).active (z.rf j) = true ∧ (g.candidateEnv z display).set .w (z.rf j) = true :=
    ⟨fact.2.2.2,fact.1⟩
  exact e ▸ facts

theorem liftLatestProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w)
    (r : Rank a.rows.length) (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    RC11.LatestWrite (g.candidateEnv z display) (g.rankVertex r) (g.rankVertex (w.rf r)) := by
  let latest := latestRead a pass act rd
  refine ⟨(candidateActive (z := z) (display := display) g _).trans latest.active,latest.write,
    Nat.add_lt_add_right latest.prior 1,?_⟩
  suffices none : ∀ j : Fin (a.rows.length+2), (g.candidateEnv z display).active (g.inventory.vertex j) = true →
      (g.candidateEnv z display).set .w (g.inventory.vertex j) = true →
      g.rankVertex (w.rf r) < g.inventory.vertex j → g.inventory.vertex j < g.rankVertex r → False by
    intro j aj wj lt gt
    exact none (j.cast g.inventory.width) aj wj lt gt
  intro j aj wj lt gt
  cases j using Fin.cases with
  | zero => exact Nat.not_lt_zero _ lt
  | succ j =>
    exact latest.noIntervening ((candidateActive (z := z) (display := display) g j).symm.trans aj) wj
      (Nat.lt_of_succ_lt_succ lt) (Nat.lt_of_succ_lt_succ gt)

theorem candidateLatestProof (g : Checked a l tid) (pass : Passes (g.metadata.fixed (valuation a)) z)
    (r : Rank a.rows.length) (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    RC11.LatestWrite (g.candidateEnv z display) (g.rankVertex r) (z.rf (g.rankVertex r)) := by
  obtain ⟨bs,checks,accepted⟩ := pass.2
  rw [PreexecSmt.evalChecks_eq g.metadata (valuation a) z display] at checks
  exact (RC11.rf_iff_latest (orderedCandidateProof g pass display) (candidateReadsProof g pass r act rd) checks accepted).mp
    ((BaseWitness.rf_iff (g.candidate z).witness _ _).mpr ⟨rd,rfl⟩)

theorem candidateNotCreateProof (g : Checked a l tid) (pass : Passes (g.metadata.fixed (valuation a)) z)
    (r : Rank a.rows.length) (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    z.rf (g.rankVertex r) ≠ g.inventory.vertex 0 := by
  have nr : r ≠ 0 := fun e => by subst r; contradiction
  have before : (0 : Rank a.rows.length) < r := Nat.pos_of_ne_zero (fun e => nr (Fin.ext e))
  have latest := candidateLatestProof (display := false) g pass r act rd
  intro create
  rw [create] at latest
  exact latest.noIntervening ((candidateActive (z := z) (display := false) g 0).trans rfl)
    (show (g.candidateEnv z false).set .w (g.rankVertex 0) = true from rfl)
    (by change 0 < (1 : Nat); decide) (Nat.add_lt_add_right before 1)

theorem candidateRaceProof (g : Checked a l tid) : RC11.matrix (g.candidateEnv z display) "race" = fun _ _ => false :=
  RC11.raceEmpty (externalOrdered g)

theorem candidateExtractionProof (g : Checked a l tid) (pinned : Passes (g.metadata.fixed (valuation a)) z)
    (localPass : Passes (a.fixed tid) w) (display : Bool) :
    ∃ view, g.extractCached z display = .ok (.execution view) ∧ view.raceFree = true ∧
      (rankId a.guardSource,rankId a.guardRank) ∈ view.witness.rf ∧
      (rankId a.armRank,rankId a.resultRank) ∈ view.witness.rf := by
  let η := g.candidateEnv z display
  obtain ⟨r,run⟩ := PreexecSmt.pinned_run_total η
  obtain ⟨bs,bits,ok⟩ := pinned.2
  rw [PreexecSmt.evalChecks_eq g.metadata (valuation a) z display] at bits
  change RC11.program.evalChecks η = .ok bs at bits
  rw [Cat.Program.run_checks _ _ r run] at bits
  have consistent : r.consistent = true := by
    cases bits
    simpa [Report.consistent,List.all_map,Function.comp_def] using ok
  have ub := congrArg (Except.map (fun v : Report (ids (preexec a l tid)).length => v.ub)) run
  change Except.ok [("race",η.observe (RC11.matrix η "race"))] = Except.ok r.ub at ub
  have rf : r.raceFree = true := by
    rw [Report.raceFree,← Except.ok.inj ub,candidateRaceProof g]
    simp [Cat.Env.observe]
  have accepted : BaseWitness.checkPreexec (preexec a l tid) (valuation a) (g.candidate z).witness = true :=
    (PreexecSmt.baseCheck_eq g.metadata (valuation a) g.partition z).symm.trans pinned.1
  have eval : ConcreteRC11.runWith (preexec a l tid) (valuation a) (g.candidate z) display
      (Cat.Cached.run · Cat.RC11.program) = .ok (.checked r) := by
    unfold ConcreteRC11.runWith
    have partition : (g.candidate z).checkPartition (preexec a l tid) = true := g.partition
    simp only [partition,accepted,Bool.not_true]
    change (do let r ← Cat.Cached.run η Cat.RC11.program; pure (ConcreteRC11.Result.checked r)) = _
    rw [Cat.Cached.run_eq,run]
    rfl
  unfold Checked.extractCached GenericExtraction.Cached.extract
  rw [eval]
  simp only [GenericExtraction.extractWith,Bind.bind,Except.bind,consistent,Bool.not_true]
  refine ⟨_,rfl,rf,?_,?_⟩
  · rw [← (a.readSources localPass).1]
    have mem : a.guardRank ∈ Carrier.rows (a.fixed tid) := by rw [a.activeRows]; simp
    have act := ((Carrier.activeProjection.2 a.guardRank).mp mem).2
    have rd : ((a.fixed tid).kind a.guardRank).isRead = true := by
      change (formOf (a.carrier.op a.guardRank)).kind.isRead = true
      rw [a.guardOp]; rfl
    exact rankReportedRf g z display _ _ (latestRead a localPass act rd).active act rd
      ((candidateLatestProof (display := display) g pinned _ act rd).unique (liftLatestProof g localPass _ act rd))
  · rw [← (a.readSources localPass).2]
    have mem : a.resultRank ∈ Carrier.rows (a.fixed tid) := by rw [a.activeRows]; simp
    have act := ((Carrier.activeProjection.2 a.resultRank).mp mem).2
    have rd : ((a.fixed tid).kind a.resultRank).isRead = true := by
      change (formOf (a.carrier.op a.resultRank)).kind.isRead = true
      rw [a.resultOp]; rfl
    exact rankReportedRf g z display _ _ (latestRead a localPass act rd).active act rd
      ((candidateLatestProof (display := display) g pinned _ act rd).unique (liftLatestProof g localPass _ act rd))

end Candidate

theorem cachedExecutionProof (g : Checked a l tid) (bounds : ReadBounds a l)
    (pass : Passes (a.fixed tid) w) (display : Bool) :
    ∃ view, g.extractCached (g.lift w) display = .ok (.execution view) ∧ view.raceFree = true ∧
      (rankId a.guardSource,rankId a.guardRank) ∈ view.witness.rf ∧
      (rankId a.armRank,rankId a.resultRank) ∈ view.witness.rf := by
  apply candidateExtractionProof g _ pass display
  refine ⟨(PreexecSmt.baseCheck_eq _ _ g.partition _).trans (g.liftBase bounds pass), [true,true,true,true,true], ?_, rfl⟩
  rw [PreexecSmt.evalChecks_eq g.metadata (valuation a) (g.lift w) display]
  exact (Cat.Cached.evalChecks_eq (g.liftEnv w display) Cat.RC11.program).symm.trans (pinnedChecksProof g pass display)

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
