module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Ranked.Defs
public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Thms
import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Thms
import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Thms

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked

open Core Core.Dynamics Core.MemoryTrace.IntSlot Bmc.WitnessSmt Bmc.WitnessSmt.RankedReplay
open Silmaril.Compile.Core.Verified.StrongSequence (embed)
open Silmaril.Compile.Core.Verified.StrongSequence.Ranked (Row activity)
open Silmaril.Compiler.Core.Verified.GlobalReader

variable {p : TypedProfile.FileProjection} {loc : Loc} {marker : Option Nat} {ci : Sym}
  {src : Body} {raw : EE} {budget : Nat} {inventory : List SourceRow}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {fuel : Nat} {q : Selected p fuel}
  {slot : Initializer.SlotRun p.global file seed base}

theorem prefixSites (c : Spine p loc marker ci src raw budget inventory) :
    (prefixRows c).map Row.site = c.stores.map (fun (path,_) => (path,.pos,.store .na)) := by
  induction c with
  | ending _ => rfl
  | store _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [prefixRows,Spine.stores,List.map_cons,List.map_map]
    exact congrArg (_ :: ·) (by
      simpa [Row.under,embed,Function.comp_def,List.map_map] using congrArg (List.map (embed 1)) ih)

theorem scanProof (a : Projection q slot) : a.rows.map Row.site = q.body.rows := by
  rw [q.body.spine.inventory]
  simp [Projection.rows,prefixSites,suffixRows,ReaderRows]

theorem prefixOperandsProof (c : Spine p loc marker ci src raw budget inventory) (old : Int) :
    (prefixRows c).map (fun r => (r.site.1,r.op.next old)) = c.stores := by
  induction c with
  | ending _ => rfl
  | store _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [prefixRows,Spine.stores,List.map_cons,List.map_map]
    exact congrArg (_ :: ·) (by
      simpa [Row.under,embed,Function.comp_def,List.map_map] using
        congrArg (List.map (fun (path,v) => (1 :: path,v))) ih)

private theorem prefixActive (c : Spine p loc marker ci src raw budget inventory) (r : Row) (h : r ∈ prefixRows c) :
    r.active = true := by
  induction c generalizing r with
  | ending _ => simp [prefixRows] at h
  | store _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [prefixRows,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨s,hs,rfl⟩
    · rfl
    · exact ih s hs

private theorem prefixWrite (c : Spine p loc marker ci src raw budget inventory) (r : Row) (h : r ∈ prefixRows c) :
    (kindOf r.op).isWrite = true := by
  induction c generalizing r with
  | ending _ => simp [prefixRows] at h
  | store _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simp only [prefixRows,List.mem_cons,List.mem_map] at h
    rcases h with rfl | ⟨s,hs,rfl⟩
    · rfl
    · exact ih s hs

theorem prefixLengthProof (c : Spine p loc marker ci src raw budget inventory) :
    (prefixRows c).length = c.stores.length := by
  simpa only [List.length_map] using congrArg List.length (prefixSites c)

private theorem prefixFinal (c : Spine p loc marker ci src raw budget inventory) (old : Int) :
    finalValue old ((prefixRows c).map Row.op) = c.last old := by
  induction c generalizing old with
  | ending _ => rfl
  | store _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simpa [prefixRows,Spine.last,List.map_map,Row.under,Function.comp_def,finalValue,Op.next] using ih _

@[simp] theorem prefixOpProof (a : Projection q slot) (i : Fin (prefixRows q.body.spine).length) :
    a.carrier.op (a.preRank i) = ((prefixRows q.body.spine).get i).op := by
  change ((prefixRows q.body.spine ++ suffixRows q.body.spine a.initValue)[i.val]).op = _
  rw [List.getElem_append_left i.isLt]
  rfl

private theorem readerGet (a : Projection q slot) (i : Fin (suffixRows q.body.spine a.initValue).length) :
    a.rows.get ⟨(prefixRows q.body.spine).length + i.val,by simp [Projection.rows]⟩ =
      (suffixRows q.body.spine a.initValue).get i := by
  change (prefixRows q.body.spine ++ suffixRows q.body.spine a.initValue)[(prefixRows q.body.spine).length + i.val] = _
  rw [List.getElem_append_right (by omega)]
  simp

theorem readerPathProof (a : Projection q slot) (i : Fin (suffixRows q.body.spine a.initValue).length) :
    a.path (a.readerRank i) = (.reader,((suffixRows q.body.spine a.initValue).get i).site.1) :=
  congrArg (fun r : Row => (Branch.PathRoot.reader,r.site.1)) (readerGet a i)

@[simp] theorem readerOpProof (a : Projection q slot) (i : Fin (suffixRows q.body.spine a.initValue).length) :
    a.carrier.op (a.readerRank i) = ((suffixRows q.body.spine a.initValue).get i).op :=
  congrArg Row.op (readerGet a i)

private theorem preActive (a : Projection q slot) (i : Fin (prefixRows q.body.spine).length) :
    activity a.rows (a.preRank i) = true := by
  change ((prefixRows q.body.spine ++ suffixRows q.body.spine a.initValue)[i.val]).active = true
  rw [List.getElem_append_left i.isLt]
  exact prefixActive _ _ (List.get_mem _ _)

private theorem readerActive (a : Projection q slot) (i : Fin (suffixRows q.body.spine a.initValue).length) :
    activity a.rows (a.readerRank i) = ((suffixRows q.body.spine a.initValue).get i).active :=
  congrArg Row.active (readerGet a i)

theorem activitySplitProof (a : Projection q slot) (tid : Nat) :
    (∀ r ∈ a.prefixRanks, (a.fixed tid).active r = true) ∧
    (a.fixed tid).active a.guardRank = true ∧ (a.fixed tid).active a.yesRank = taken q.body.spine a.initValue ∧
    (a.fixed tid).active a.noRank = !taken q.body.spine a.initValue ∧ (a.fixed tid).active a.resultRank = true := by
  refine ⟨?_,readerActive a _,readerActive a _,readerActive a _,readerActive a _⟩
  simp only [Projection.prefixRanks,List.mem_map]
  rintro r ⟨i,_,rfl⟩
  exact preActive a i

theorem prefixReaderProof (a : Projection q slot) (r : Rank a.rows.length) (hr : r ∈ a.prefixRanks) :
    (a.path r).1 = .reader := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp hr
  rfl

theorem staticRanksProof (a : Projection q slot) :
    (List.finRange a.rows.length).map Fin.succ = a.prefixRanks ++
      [a.guardRank,a.yesRank,a.noRank,a.resultRank] := by
  unfold List.finRange
  rw [List.map_ofFn]
  let k := (prefixRows q.body.spine).length
  have eq : k + 4 = a.rows.length := by simp [k,Projection.rows,suffixRows]
  have castList (n m : Nat) (h : m = n) (f : Fin n → Rank a.rows.length) :
      List.ofFn f = List.ofFn (fun i : Fin m => f (i.cast h)) := by
    subst m
    rfl
  rw [castList _ _ eq,List.ofFn_add]
  congr 1
  · unfold Projection.prefixRanks List.finRange
    rw [List.map_ofFn]
    rfl

theorem activeProof (a : Projection q slot) (tid : Nat) :
    Carrier.rows (a.fixed tid) = a.prefixRanks ++ [a.guardRank,a.armRank,a.resultRank] := by
  have same : (List.finRange (a.rows.length+1)) = 0 :: (a.prefixRanks ++
      [a.guardRank,a.yesRank,a.noRank,a.resultRank]) := List.finRange_succ.trans (congrArg (0 :: ·) (staticRanksProof a))
  unfold Carrier.rows
  rw [same]
  change (0 :: (a.prefixRanks ++ [a.guardRank,a.yesRank,a.noRank,a.resultRank])).filter
    (fun i => i != 0 && activity a.rows i) = _
  simp only [List.filter_cons,List.filter_append]
  have hp : a.prefixRanks.filter (fun i => i != 0 && activity a.rows i) = a.prefixRanks := by
    apply List.filter_eq_self.mpr
    simp only [Projection.prefixRanks,List.mem_map]
    rintro _ ⟨i,_,rfl⟩
    simp [preActive, bne_iff_ne, show a.preRank i ≠ 0 from fun h => by
      have := congrArg Fin.val h; simp [Projection.preRank] at this]
  rw [hp]
  have h (i : Fin (suffixRows q.body.spine a.initValue).length) : a.readerRank i ≠ 0 := by
    intro eq
    have := congrArg Fin.val eq
    simp [Projection.readerRank] at this
  have hg : activity a.rows a.guardRank = true := readerActive a _
  have hy : activity a.rows a.yesRank = taken q.body.spine a.initValue := readerActive a _
  have hn : activity a.rows a.noRank = !(taken q.body.spine a.initValue) := readerActive a _
  have hr : activity a.rows a.resultRank = true := readerActive a _
  have nz : a.guardRank ≠ 0 ∧ a.yesRank ≠ 0 ∧ a.noRank ≠ 0 ∧ a.resultRank ≠ 0 := ⟨h _,h _,h _,h _⟩
  cases ht : taken q.body.spine a.initValue <;>
    simp [Projection.armRank,ht,hg,hy,hn,hr,nz.1,nz.2.1,nz.2.2.1,nz.2.2.2]

noncomputable def serialProof (a : Projection q slot) (tid : Nat) : Serial a.carrier (a.fixed tid) :=
  synthesized a.carrier (activity a.rows) tid rfl

@[simp] theorem guardOpProof (a : Projection q slot) : a.carrier.op a.guardRank = .read := readerOpProof a _
@[simp] theorem resultOpProof (a : Projection q slot) : a.carrier.op a.resultRank = .read := readerOpProof a _

theorem armFitsProof (a : Projection q slot) : Mem.Concrete.IntRange (q.body.spine.result a.initValue) := by
  let s := q.body.spine.readerChecked
  change Mem.Concrete.IntRange (if taken q.body.spine a.initValue then q.body.spine.reader.yes else q.body.spine.reader.no).literal
  cases h : taken q.body.spine a.initValue
  · simpa only [h,Bool.false_eq_true,ite_false] using (show Mem.Concrete.IntRange q.body.spine.reader.no.literal from s.no.literal ▸ s.noFits)
  · simpa only [h,ite_true] using (show Mem.Concrete.IntRange q.body.spine.reader.yes.literal from s.yes.literal ▸ s.yesFits)

theorem armOpProof (a : Projection q slot) : a.carrier.op a.armRank = .write (q.body.spine.result a.initValue) (armFitsProof a) := by
  let s := q.body.spine.readerChecked
  have transport (x y : Int) (hx : Mem.Concrete.IntRange x) (hy : Mem.Concrete.IntRange y) (eq : x = y) :
      Op.write x hx = Op.write y hy := by cases eq; rfl
  cases h : taken q.body.spine a.initValue
  · simp only [Projection.armRank,h,Bool.false_eq_true,ite_false,Projection.noRank,readerOpProof]
    apply transport
    change s.no.arm.literal = (if taken q.body.spine a.initValue then q.body.spine.reader.yes else q.body.spine.reader.no).literal
    simpa only [h,Bool.false_eq_true,ite_false] using s.no.literal
  · simp only [Projection.armRank,h,ite_true,Projection.yesRank,readerOpProof]
    apply transport
    change s.yes.arm.literal = (if taken q.body.spine a.initValue then q.body.spine.reader.yes else q.body.spine.reader.no).literal
    simpa only [h,ite_true] using s.yes.literal

theorem prefixPathsProof (a : Projection q slot) :
    a.prefixRanks.map (fun r => (a.path r).2) = (prefixRows q.body.spine).map (fun r => r.site.1) := by
  have atPath (i : Fin (prefixRows q.body.spine).length) : (a.path (a.preRank i)).2 =
      ((prefixRows q.body.spine).get i).site.1 := by
    change ((prefixRows q.body.spine ++ suffixRows q.body.spine a.initValue)[i.val]).site.1 = _
    rw [List.getElem_append_left i.isLt]
    rfl
  let getPath := fun (r : Row) => r.site.1
  have h : List.ofFn (fun i : Fin (prefixRows q.body.spine).length => (prefixRows q.body.spine)[i.val]) =
      prefixRows q.body.spine := List.ofFn_getElem
  calc
    _ = List.ofFn (getPath ∘ fun i : Fin (prefixRows q.body.spine).length => (prefixRows q.body.spine)[i.val]) := by
      simp [Projection.prefixRanks,List.finRange,List.map_ofFn,Function.comp_def,atPath,getPath]
    _ = _ := by rw [← List.map_ofFn,h]

theorem prefixOpsProof (a : Projection q slot) :
    a.prefixRanks.map a.carrier.op = (prefixRows q.body.spine).map Row.op := by
  have h : List.ofFn (fun i : Fin (prefixRows q.body.spine).length => (prefixRows q.body.spine)[i.val]) =
      prefixRows q.body.spine := List.ofFn_getElem
  calc
    _ = List.ofFn (fun i : Fin (prefixRows q.body.spine).length => ((prefixRows q.body.spine)[i.val]).op) := by
      simp [Projection.prefixRanks,List.finRange,List.map_ofFn,Function.comp_def,prefixOpProof]
    _ = _ := by
      change List.ofFn (Row.op ∘ fun i : Fin (prefixRows q.body.spine).length => (prefixRows q.body.spine)[i.val]) = _
      rw [← List.map_ofFn,h]

private theorem guardPrefix (a : Projection q slot) (tid : Nat) : Carrier.prefix (a.fixed tid) a.guardRank = a.prefixRanks :=
  Carrier.prefix_eq_of_split (pre := a.prefixRanks) (post := [a.armRank,a.resultRank]) (activeProof a tid)

private theorem resultPrefix (a : Projection q slot) (tid : Nat) :
    Carrier.prefix (a.fixed tid) a.resultRank = a.prefixRanks ++ [a.guardRank,a.armRank] :=
  Carrier.prefix_eq_of_split (pre := a.prefixRanks ++ [a.guardRank,a.armRank]) (post := []) (by
    simpa [List.append_assoc] using activeProof a tid)

theorem valuesProof (a : Projection q slot) (tid : Nat) :
    prefixValue a.carrier (a.fixed tid) a.guardRank = q.body.spine.last a.initValue ∧
      prefixValue a.carrier (a.fixed tid) a.resultRank = q.body.spine.result a.initValue := by
  constructor
  · rw [prefixValue,guardPrefix,prefixOpsProof]
    exact prefixFinal _ _
  · simp [prefixValue,resultPrefix,List.map_append,armOpProof,finalValue,Op.next]

theorem finalValueProof (a : Projection q slot) (tid : Nat) :
    finalValue a.carrier.initial (a.carrier.ops (a.fixed tid)) = q.body.spine.result a.initValue := by
  simp [Carrier.ops,activeProof,List.map_append,armOpProof,finalValue,Op.next]

private theorem allWriteSource {n : Nat} (c : Carrier n) (rs : List (Rank n))
    (h : ∀ r ∈ rs, (kindOf (c.op r)).isWrite = true) (start : Rank n) :
    rs.foldl (fun s i => if (kindOf (c.op i)).isWrite then i else s) start = rs.getLast?.getD start := by
  induction rs generalizing start with
  | nil => rfl
  | cons r rs ih =>
    simp only [List.foldl_cons,h r (by simp),ite_true]
    rw [ih (fun i hi => h i (by simp [hi]))]
    cases rs <;> rfl

theorem guardLastProof (a : Projection q slot) : a.prefixRanks.getLast?.getD 0 = a.guardSource := by
  apply Fin.ext
  have hlast (k : Nat) (f : Fin k → Rank a.rows.length) (hf : ∀ i, (f i).val = i.val + 1) :
      (((List.finRange k).map f).getLast?.getD 0).val = k := by
    cases k
    · rfl
    · rw [List.finRange_succ_last]
      simp [List.getLast?_append,hf]
  exact hlast _ a.preRank (fun _ => rfl)

theorem prefixWritesProof (a : Projection q slot) (r : Rank a.rows.length) (h : r ∈ a.prefixRanks) :
    (kindOf (a.carrier.op r)).isWrite = true := by
  obtain ⟨i,_,rfl⟩ := List.mem_map.mp h
  exact (prefixOpProof a i).symm ▸ prefixWrite _ _ (List.get_mem _ _)

private theorem guardLatest (a : Projection q slot) : a.carrier.source a.prefixRanks = a.guardSource := by
  rw [Carrier.source,allWriteSource _ _ (prefixWritesProof a),guardLastProof]

theorem rfProof (a : Projection q slot) {tid : Nat} {w : Choices (a.rows.length+1)} (pass : Passes (a.fixed tid) w) :
    w.rf a.guardRank = a.guardSource ∧ w.rf a.resultRank = a.armRank := by
  have g := (serialProof a tid).toLinked.readAt pass a.prefixRanks [a.armRank,a.resultRank] a.guardRank
    (activeProof a tid) (guardOpProof a)
  have r := (serialProof a tid).toLinked.readAt pass (a.prefixRanks ++ [a.guardRank,a.armRank]) [] a.resultRank
    (by simpa [List.append_assoc] using activeProof a tid) (resultOpProof a)
  refine ⟨g.1.trans (guardLatest a),r.1.trans ?_⟩
  simp [Carrier.source,armOpProof,kindOf,BaseWitness.Kind.isWrite]

private theorem prefixLabels (c : Spine p loc marker ci src raw budget inventory) :
    ((prefixRows c).map Row.op).map Op.label = List.replicate c.stores.length "Store" := by
  induction c with
  | ending _ => rfl
  | store _ _ _ _ _ _ _ _ _ _ _ _ ih =>
    simpa [prefixRows,Spine.stores,Row.under,List.map_map,Function.comp_def,List.replicate_succ,Op.label] using ih

theorem labelsProof (a : Projection q slot) (tid : Nat) : (a.carrier.ops (a.fixed tid)).map Op.label =
    List.replicate q.body.spine.stores.length "Store" ++ ["Load","Store","Load"] := by
  rw [Carrier.ops,activeProof,List.map_append,prefixOpsProof,List.map_append,prefixLabels]
  simp [armOpProof,Op.label]

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Ranked
