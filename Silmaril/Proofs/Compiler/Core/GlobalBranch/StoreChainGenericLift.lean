module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Lift.Defs
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.Thms
import Silmaril.Cerberus.Bmc.BaseWitness.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic

open Core Core.Dynamics Core.MemoryTrace.IntSlot Preexec PreexecCat WitnessSmt RankedReplay
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat} {w : Choices (a.rows.length+1)}

private theorem kindEq (r : Rank a.rows.length) : (a.fixed tid).kind r = (formOf (a.carrier.op r)).kind := rfl

private theorem roles (a : Ranked.Projection q slot) (tid : Nat) (r : Rank a.rows.length)
    (activity : (a.fixed tid).active r = true) (read : ((a.fixed tid).kind r).isRead = true) :
    r = a.guardRank ∨ r = a.resultRank := by
  have nz : r ≠ 0 := by
    intro eq
    subst r
    contradiction
  have belongs := (Carrier.activeProjection.2 r).mpr ⟨nz,activity⟩
  rw [a.activeRows,List.mem_append] at belongs
  have notWrite (h : (kindOf (a.carrier.op r)).isWrite = true) : False := by
    rw [kindEq] at read
    cases eq : a.carrier.op r with
    | read => simp [eq,kindOf,BaseWitness.Kind.isWrite] at h
    | write => simp [eq,formOf,ConcreteRC11.Form.kind,BaseWitness.Kind.isRead] at read
  rcases belongs with pref | suffix
  · exact (notWrite (a.prefixWrite r pref)).elim
  · simp only [List.mem_cons,List.mem_nil_iff,or_false] at suffix
    rcases suffix with h | h | h
    · exact Or.inl h
    · have hw : (kindOf (a.carrier.op r)).isWrite = true := by rw [h,a.armOp]; rfl
      exact (notWrite hw).elim
    · exact Or.inr h

private theorem localSelected (a : Ranked.Projection q slot) {tid : Nat} {w : Choices (a.rows.length+1)}
    (pass : Passes (a.fixed tid) w) (r : Rank a.rows.length)
    (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    ((a.fixed tid).kind (w.rf r)).isWrite = true ∧ (a.fixed tid).active (w.rf r) = true ∧
      prefixValue a.carrier (a.fixed tid) r = a.carrier.payload (w.rf r) := by
  have valid := (BaseWitness.check_iff _ _ _).mp pass.1
  obtain ⟨wr,_,allows,active⟩ := valid.1 r ⟨rd,act⟩
  refine ⟨wr,active,?_⟩
  change (if false = true ∨ false = true then true = true ∧ (none : Option Bool) ≠ some false else
    decide (prefixValue a.carrier (a.fixed tid) r = a.carrier.payload (w.rf r)) = true) at allows
  simpa using allows

theorem liftRfProof (g : Checked a l tid) (r : Rank a.rows.length)
    (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    (g.lift w).rf (g.rankVertex r) = g.rankVertex (w.rf r) := by
  change (if (a.fixed tid).active r && ((a.fixed tid).kind r).isRead then g.rankVertex (w.rf r) else g.rankVertex r) = _
  simp [act,rd]

private theorem readVal (g : Checked a l tid) (r : Rank a.rows.length)
    (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    g.values.readResult (g.rankVertex r) = some (prefixValue a.carrier (a.fixed tid) r) := by
  have different : a.resultRank ≠ a.guardRank := by
    intro eq
    have := congrArg Fin.val eq
    simp [Ranked.Projection.resultRank,Ranked.Projection.guardRank,Ranked.Projection.readerRank] at this
  change (if r = a.guardRank then some (valuation a).guard else if r = a.resultRank then some (valuation a).result else none) = _
  rcases roles a tid r act rd with rfl | rfl
  · simp [(a.readValues tid).1,valuation]
  · simp [different,(a.readValues tid).2,valuation]

private theorem writeVal (g : Checked a l tid) (s : Rank a.rows.length) (wr : ((a.fixed tid).kind s).isWrite = true) :
    g.values.storePayload (g.rankVertex s) = some (a.carrier.payload s) := by
  rw [kindEq] at wr
  change (match a.carrier.op s with | .read => none | .write z _ => some z) = _
  cases eq : a.carrier.op s with
  | read => simp [eq,formOf,ConcreteRC11.Form.kind,BaseWitness.Kind.isWrite] at wr
  | write => simp [Carrier.payload,eq,Op.next]

theorem liftValuesProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w) (r : Rank a.rows.length)
    (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    let z := prefixValue a.carrier (a.fixed tid) r
    g.values.readResult (g.rankVertex r) = some z ∧
    g.values.storePayload ((g.lift w).rf (g.rankVertex r)) = some z := by
  have h := localSelected a pass r act rd
  refine ⟨readVal g r act rd,?_⟩
  rw [liftRfProof g r act rd,writeVal g _ h.1,← h.2.2]

private theorem inBounds (bounds : ReadBounds a l) (r : Rank a.rows.length)
    (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    Branch.signed l.evaluated (prefixValue a.carrier (a.fixed tid) r) := by
  rcases roles a tid r act rd with rfl | rfl
  · rw [(a.readValues tid).1]
    exact bounds.guard
  · rw [(a.readValues tid).2]
    exact bounds.result

private theorem modelSpan (l : LocationInput p) : l.evaluated.span.contains l.evaluated.span.base := by
  have bytes := l.evaluated.checked.2.1
  change l.evaluated.observed.base.index ≤ l.evaluated.observed.base.index ∧
    l.evaluated.observed.base.index ≤ l.evaluated.observed.base.index + (l.evaluated.observed.bytes : Int) - 1
  omega

private theorem liftLoc (g : Checked a l tid) (r s : Rank a.rows.length)
    (rd : ((a.fixed tid).kind r).isRead = true) (wr : ((a.fixed tid).kind s).isWrite = true) :
    g.loc (g.rankVertex r) (g.rankVertex s) = true := by
  have h := g.sameLocation (g.rankVertex r) (g.rankVertex s)
  exact (h.2.2.2.1 ⟨rd,wr⟩).mpr (modelSpan l)

private theorem candidateAllows (g : Checked a l tid) (bounds : ReadBounds a l) (pass : Passes (a.fixed tid) w)
    (r : Rank a.rows.length) (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    (g.candidate (g.lift w)).value.Allows (g.rankVertex r) (g.rankVertex (w.rf r)) := by
  let s := w.rf r
  let z := prefixValue a.carrier (a.fixed tid) r
  have localFacts := localSelected a pass r act rd
  have written : g.values.storePayload (g.rankVertex s) = some z := by
    rw [writeVal g s localFacts.1,← localFacts.2.2]
  have read : g.values.readResult (g.rankVertex r) = some z := readVal g r act rd
  have withinBounds := inBounds bounds r act rd
  have site (i : Rank a.rows.length) : g.sites (g.rankVertex i) =
      some ⟨.int,l.evaluated.pointer.2.index,l.evaluated.observed.lo,l.evaluated.observed.hi⟩ := by
    simp [Checked.sites,Checked.rankVertex,Inventory.vertex]
  let fixed := g.baseMetadata.fixed (valuation a)
  have range : ScalarRfSmt.within g.sites (g.rankVertex r) z = true := by
    simp [ScalarRfSmt.within,site,show l.evaluated.observed.lo ≤ z ∧ z ≤ l.evaluated.observed.hi from withinBounds]
  have pair : ScalarRfSmt.pairValue g.sites g.values (g.rankVertex r) (g.rankVertex s) = true := by
    simp [ScalarRfSmt.pairValue,read,written,range]
  have rdOp : a.carrier.op r = .read := by
    rw [kindEq] at rd
    cases eq : a.carrier.op r with
    | read => rfl
    | write => simp [eq,formOf,ConcreteRC11.Form.kind,BaseWitness.Kind.isRead] at rd
  have wrKind : (fixed.kind (g.rankVertex s)) = .store := by
    have wr := localFacts.1
    change ((formOf (a.carrier.op s)).kind).isWrite = true at wr
    change (formOf (a.carrier.op s)).kind = .store
    cases eq : a.carrier.op s with
    | read => simp [eq,formOf,ConcreteRC11.Form.kind,BaseWitness.Kind.isWrite] at wr
    | write => rfl
  have eligible : ScalarRfSmt.eligible g.sites fixed (g.rankVertex r) (g.rankVertex s) = true := by
    have rdKind : fixed.kind (g.rankVertex r) = .load := by
      change (formOf (a.carrier.op r)).kind = .load
      rw [rdOp]
      rfl
    have location : fixed.sameLoc (g.rankVertex r) (g.rankVertex s) = true := liftLoc g r s rd localFacts.1
    have boundsOrder : l.evaluated.observed.lo ≤ l.evaluated.observed.hi := le_trans withinBounds.1 withinBounds.2
    have specified : fixed.value.unspecified (g.rankVertex r) (g.rankVertex s) = false := by
      change (false || ((s.val+1) == 0)) = false
      simp
    simp [ScalarRfSmt.eligible,rdKind,wrKind,location,specified,site,boundsOrder]
  change (if false = true ∨ (s.val+1 == 0) = true then _ else
    (ScalarRfSmt.eligible g.sites fixed (g.rankVertex r) (g.rankVertex s) &&
      ScalarRfSmt.pairValue g.sites g.values (g.rankVertex r) (g.rankVertex s)) = true)
  simp [eligible,pair]

private theorem idValue (g : Checked a l tid) (v : Vertex (preexec a l tid)) : actionId (preexec a l tid) v = v.val := by
  have h : g.inventory.vertex (v.cast g.inventory.width) = v := rfl
  exact h ▸ g.inventory.vertexId (v.cast g.inventory.width)

private theorem initial (g : Checked a l tid) (v : Vertex (preexec a l tid)) :
    ((preexec a l tid).initialActions.any fun i => i.id == actionId (preexec a l tid) v) = (0 == v.val) := by
  rw [idValue g]
  change ((preexec a l tid).initialActions.any ((· == v.val) ∘ Action.id)) = _
  rw [← List.any_map,g.inventory.initial_eq]
  simp

theorem basePassProof (g : Checked a l tid) (bounds : ReadBounds a l) (pass : Passes (a.fixed tid) w) :
    BaseWitness.checkPreexec (preexec a l tid) (valuation a) (g.candidate (g.lift w)).witness = true := by
  apply (BaseWitness.checkPreexec_iff _ _ _).mpr
  refine ⟨?_,?_,?_⟩
  · let c := g.candidate (g.lift w)
    have reads (v : Fin (a.rows.length+2)) : (c.witness.kind (g.inventory.vertex v)).isRead = true →
        activeB (preexec a l tid) (valuation a) (actionId (preexec a l tid) (g.inventory.vertex v)) = true →
        let s := (g.lift w).rf (g.inventory.vertex v)
        (c.witness.kind s).isWrite = true ∧ c.sameLoc (g.inventory.vertex v) s = true ∧
          c.value.Allows (g.inventory.vertex v) s ∧
          activeB (preexec a l tid) (valuation a) (actionId (preexec a l tid) s) = true := by
      refine Fin.cases ?_ (fun r => ?_) v
      · intro rd
        contradiction
      · intro rd act
        change ((a.fixed tid).kind r).isRead = true at rd
        rw [g.inventory.rankActivity] at act
        have h := localSelected a pass r act rd
        change let s := (g.lift w).rf (g.rankVertex r)
          (c.witness.kind s).isWrite = true ∧ c.sameLoc (g.rankVertex r) s = true ∧
            c.value.Allows (g.rankVertex r) s ∧
            activeB (preexec a l tid) (valuation a) (actionId (preexec a l tid) s) = true
        dsimp only
        rw [liftRfProof g r act rd]
        exact ⟨h.1,liftLoc g r _ rd h.1,candidateAllows g bounds pass r act rd,
          (g.inventory.rankActivity _).trans h.2.1⟩
    intro v h
    exact reads (v.cast g.inventory.width) h.1 h.2
  · intro v u h eq
    exact h.2.2.2.2.1 (Fin.ext (Int.ofNat_inj.mp eq))
  · intro v
    change if ((preexec a l tid).initialActions.any fun i => i.id == actionId (preexec a l tid) v) then
      (v.val : Int) = 0 else 0 < (v.val : Int)
    rw [initial g v]
    split <;> rename_i h
    · simp_all
    · simp at h
      omega

theorem rfEdgeProof (g : Checked a l tid) (w : Choices (a.rows.length+1)) (r : Rank a.rows.length)
    (act : (a.fixed tid).active r = true) (rd : ((a.fixed tid).kind r).isRead = true) :
    (g.candidate (g.lift w)).witness.rf (g.rankVertex (w.rf r)) (g.rankVertex r) = true :=
  (BaseWitness.rf_iff _ _ _).mpr ⟨rd,liftRfProof g r act rd⟩

theorem guardRoleProof (a : Ranked.Projection q slot) (tid : Nat) :
    (a.fixed tid).active a.guardRank = true ∧ ((a.fixed tid).kind a.guardRank).isRead = true := by
  have h : a.guardRank ∈ Carrier.rows (a.fixed tid) := by rw [a.activeRows]; simp
  refine ⟨(Carrier.activeProjection.2 _ |>.mp h).2,?_⟩
  rw [kindEq,a.guardOp]
  rfl

theorem resultRoleProof (a : Ranked.Projection q slot) (tid : Nat) :
    (a.fixed tid).active a.resultRank = true ∧ ((a.fixed tid).kind a.resultRank).isRead = true := by
  have h : a.resultRank ∈ Carrier.rows (a.fixed tid) := by rw [a.activeRows]; simp
  refine ⟨(Carrier.activeProjection.2 _ |>.mp h).2,?_⟩
  rw [kindEq,a.resultOp]
  rfl

theorem liftOperandsProof (g : Checked a l tid) (pass : Passes (a.fixed tid) w) :
    g.values.readResult (g.rankVertex a.guardRank) = some (valuation a).guard ∧
    g.values.storePayload (g.rankVertex a.guardSource) = some (valuation a).guard ∧
    g.values.readResult (g.rankVertex a.resultRank) = some (valuation a).result ∧
    g.values.storePayload (g.rankVertex a.armRank) = some (valuation a).result := by
  have gr := guardRoleProof a tid
  have rr := resultRoleProof a tid
  have gv := liftValuesProof g pass _ gr.1 gr.2
  have rv := liftValuesProof g pass _ rr.1 rr.2
  dsimp only at gv rv
  rw [liftRfProof g _ gr.1 gr.2,(a.readSources pass).1,(a.readValues tid).1] at gv
  rw [liftRfProof g _ rr.1 rr.2,(a.readSources pass).2,(a.readValues tid).2] at rv
  exact ⟨gv.1,gv.2,rv.1,rv.2⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic
