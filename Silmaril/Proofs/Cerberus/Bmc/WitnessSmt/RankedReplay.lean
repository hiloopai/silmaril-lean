module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Defs
public import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Defs
import Silmaril.Cerberus.Bmc.WitnessSmt.OrderedSlot.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.OrderedSlot.Thms
import Silmaril.Cerberus.Bmc.Cat.RC11.Thms
import Silmaril.Cerberus.Core.MemoryTrace.IntSlot.Thms
import Init.Data.List.Nat.Pairwise

public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

open Cat Core Core.Dynamics Core.MemoryTrace.IntSlot Mem.Concrete

variable {n : Nat} {c : Carrier n} {x : Fixed (n+1)} {w : Choices (n+1)}

private theorem mem_rows {i : Rank n} : i ∈ Carrier.rows x ↔ i ≠ 0 ∧ x.active i = true := by
  simp [Carrier.rows]

theorem activeProjectionProof : (Carrier.rows x).Pairwise (· < ·) ∧
    ∀ i, i ∈ Carrier.rows x ↔ i ≠ 0 ∧ x.active i = true :=
  ⟨(List.pairwise_lt_finRange _).filter _, fun _ => mem_rows⟩

theorem prefixIdentityProof {r : Rank n} {pre post : List (Rank n)}
    (split : Carrier.rows x = pre ++ r :: post) : Carrier.prefix x r = pre := by
  have pw := (activeProjectionProof (x := x)).1
  rw [split, List.pairwise_append, List.pairwise_cons] at pw
  have left : pre.filter (fun i => decide (i < r)) = pre :=
    List.filter_eq_self.mpr fun i hi => decide_eq_true (pw.2.2 i hi r (List.mem_cons_self ..))
  have right : post.filter (fun i => decide (i < r)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro i hi lt
    exact Fin.lt_asymm (pw.2.1.1 i hi) (of_decide_eq_true lt)
  simp [Carrier.prefix, split, left, right]

private def isWrite (c : Carrier n) (i : Rank n) := (kindOf (c.op i)).isWrite
private def advance (c : Carrier n) (s i : Rank n) := if isWrite c i then i else s

private theorem foldSpec (s : Rank n) (xs : List (Rank n)) (ws : isWrite c s = true)
    (sort : xs.Pairwise (· < ·)) (lower : ∀ i ∈ xs, s < i) :
    let j := xs.foldl (advance c) s
    (j = s ∨ j ∈ xs) ∧ isWrite c j = true ∧ s ≤ j ∧ ∀ i ∈ xs, isWrite c i = true → i ≤ j := by
  induction xs generalizing s with
  | nil => exact ⟨Or.inl rfl, ws, Fin.le_refl s, by simp⟩
  | cons i xs ih =>
    have sort' := List.pairwise_cons.mp sort
    have si := lower i (List.mem_cons_self ..)
    by_cases wi : isWrite c i = true
    · obtain ⟨mem, write, ge, upper⟩ := ih i wi sort'.2 sort'.1
      simp only [List.foldl_cons, advance, wi, ite_true]
      refine ⟨.inr ?_, write, Fin.le_trans (Fin.le_of_lt si) ge, ?_⟩
      · rcases mem with eq | mem
        · exact List.mem_cons.mpr (.inl eq)
        · exact List.mem_cons_of_mem _ mem
      · intro j hj wj
        rcases List.mem_cons.mp hj with eq | hj
        · rw [eq]
          exact ge
        · exact upper j hj wj
    · obtain ⟨mem, write, ge, upper⟩ := ih s ws sort'.2 (fun j hj => lower j (List.mem_cons_of_mem _ hj))
      simp only [List.foldl_cons, advance, wi]
      refine ⟨mem.imp_right (List.mem_cons_of_mem _), write, ge, ?_⟩
      intro j hj wj
      rcases List.mem_cons.mp hj with eq | hj
      · exact (wi (eq ▸ wj)).elim
      · exact upper j hj wj

private theorem sourceSpec (xs : List (Rank n)) (sort : xs.Pairwise (· < ·)) (nonzero : ∀ i ∈ xs, i ≠ 0) :
    (c.source xs = 0 ∨ c.source xs ∈ xs) ∧ isWrite c (c.source xs) = true ∧
      ∀ i ∈ xs, isWrite c i = true → i ≤ c.source xs := by
  obtain ⟨mem,wr,_,bound⟩ := foldSpec (c := c) 0 xs rfl sort (fun i hi => Fin.pos_iff_ne_zero.mpr (nonzero i hi))
  exact ⟨mem,wr,bound⟩

private theorem payloadFold (s : Rank n) (xs : List (Rank n)) :
    c.payload (xs.foldl (advance c) s) = finalValue (c.payload s) (xs.map c.op) := by
  induction xs generalizing s with
  | nil => rfl
  | cons i xs ih =>
    change c.payload (xs.foldl (advance c) (advance c s i)) = finalValue ((c.op i).next (c.payload s)) (xs.map c.op)
    rw [ih]
    congr 1
    cases h : c.op i <;> simp [advance, isWrite, h, Carrier.payload, kindOf, BaseWitness.Kind.isWrite, Op.next]

theorem final_payload (xs : List (Rank n)) :
    finalValue c.initial (xs.map c.op) = c.payload (c.source xs) := (payloadFold 0 xs).symm

private theorem order (l : Linked c x) {i j : Rank n} (ai : x.active i = true) (aj : x.active j = true)
    (lt : i < j) : (RC11.matrix (x.env w) "sb").Holds i j := by
  by_cases iz : i = 0
  · have jnz : j ≠ 0 := Fin.pos_iff_ne_zero.mp (iz ▸ lt)
    apply RC11.sbOfInitial (x.env w) ai aj
    · change x.initial i = true
      simp [l.initialRank, iz]
    · change x.initial j = false
      simp [l.initialRank, jnz]
    · change (x.kind j).isRead = true ∨ (x.kind j).isWrite = true
      rw [l.role]
      cases c.op j <;> simp [kindOf, BaseWitness.Kind.isRead, BaseWitness.Kind.isWrite]
  · exact RC11.sbOfPo (x.env w) ai aj (l.ordinaryOrder iz ai aj lt)

private theorem prefixLatest (l : Linked c x) (pre post : List (Rank n)) (r : Rank n)
    (split : Carrier.rows x = pre ++ r :: post) : RC11.LatestWrite (x.env w) r (c.source pre) := by
  have inRows : ∀ i ∈ pre, i ∈ Carrier.rows x := by
    intro i hi
    rw [split]
    exact List.mem_append_left _ hi
  have hr : r ∈ Carrier.rows x := by simp [split]
  have pw := (activeProjectionProof (x := x)).1
  rw [split, List.pairwise_append, List.pairwise_cons] at pw
  obtain ⟨mem,wr,maximal⟩ := sourceSpec (c := c) pre pw.1 (fun i hi => (mem_rows.mp (inRows i hi)).1)
  have active : x.active (c.source pre) = true := by
    rcases mem with eq | hm
    · exact eq.symm ▸ l.initialActive
    · exact (mem_rows.mp (inRows _ hm)).2
  have prior : c.source pre < r := by
    rcases mem with eq | hm
    · rw [eq]
      exact Fin.pos_iff_ne_zero.mpr (mem_rows.mp hr).1
    · exact pw.2.2 _ hm _ (List.mem_cons_self ..)
  have write : (x.kind (c.source pre)).isWrite = true := by rw [l.role]; exact wr
  refine ⟨active, write, prior, ?_⟩
  intro i ai wi greater earlier
  have inz := Fin.pos_iff_ne_zero.mp (Fin.lt_of_le_of_lt (Fin.zero_le _) greater)
  have hi := mem_rows.mpr ⟨inz, ai⟩
  rw [split] at hi
  rcases List.mem_append.mp hi with hp | hs
  · change (x.kind i).isWrite = true at wi
    rw [l.role] at wi
    exact (Fin.not_le.mpr greater) (maximal i hp wi)
  · rcases List.mem_cons.mp hs with eq | hp
    · rw [eq] at earlier
      exact Fin.lt_irrefl r earlier
    · exact (Fin.lt_asymm earlier) (pw.2.1.1 _ hp)

theorem filteredLatestProof (l : Linked c x) (r : Rank n) (nonzero : r ≠ 0) :
    RC11.LatestWrite (x.env w) r (c.source (Carrier.prefix x r)) := by
  have memIff (i : Rank n) : i ∈ Carrier.prefix x r ↔ (i ≠ 0 ∧ x.active i = true) ∧ i < r := by
    simp only [Carrier.prefix, List.mem_filter, mem_rows, decide_eq_true_eq]
  obtain ⟨mem,wr,upper⟩ := sourceSpec (c := c) (Carrier.prefix x r) ((activeProjectionProof (x := x)).1.filter _)
    (fun i h => ((memIff i).mp h).1.1)
  have write : (x.kind (c.source (Carrier.prefix x r))).isWrite = true := by rw [l.role]; exact wr
  refine ⟨?_, write, ?_, ?_⟩
  · rcases mem with eq | h
    · exact eq.symm ▸ l.initialActive
    · exact ((memIff _).mp h).1.2
  · rcases mem with eq | h
    · rw [eq]
      exact Fin.pos_iff_ne_zero.mpr nonzero
    · exact ((memIff _).mp h).2
  · intro i ai wi later earlier
    have inz := Fin.pos_iff_ne_zero.mp (Fin.lt_of_le_of_lt (Fin.zero_le _) later)
    change (x.kind i).isWrite = true at wi
    rw [l.role] at wi
    exact (Fin.not_le.mpr later) (upper i ((memIff i).mpr ⟨⟨inz,ai⟩,earlier⟩) wi)

theorem readAtProof (l : Linked c x) (pass : Passes x w) (pre post : List (Rank n)) (r : Rank n)
    (split : Carrier.rows x = pre ++ r :: post) (read : c.op r = .read) :
    w.rf r = c.source pre ∧ x.value.readSpecified r = true ∧
    l.readValue r = finalValue c.initial (pre.map c.op) := by
  have hr : r ∈ Carrier.rows x := by simp [split]
  have act := (mem_rows.mp hr).2
  have rr : (x.kind r).isRead = true := by rw [l.role, read]; rfl
  obtain ⟨base, bits, run, accept⟩ := pass
  have notRmw : ∀ i, x.active i = true → x.kind i ≠ .rmw := by
    intro i _
    rw [l.role]
    cases c.op i <;> simp [kindOf]
  obtain ⟨selected, allowed⟩ := Fixed.latestSource base (order l) notRmw l.oneSlot run accept act rr
  have eq := selected.unique (prefixLatest l pre post r split)
  have wr := l.writeOperand selected.active selected.write
  simp [BaseWitness.ValueFacts.Allows, l.scalarIndex act selected.active rr selected.write, wr.1] at allowed
  rw [l.valueOperand act selected.active rr selected.write, decide_eq_true_eq, wr.2, eq, ← final_payload] at allowed
  exact ⟨eq,l.specifiedRead act rr,allowed⟩

private theorem traceValues (old : Int) (rows : List (Rank n)) (out : Rank n → Int)
    (point : ∀ pre r post, rows = pre ++ r :: post → c.op r = .read →
      out r = finalValue old (pre.map c.op)) :
    readValues old (rows.map c.op) = (rows.filter (fun i => (kindOf (c.op i)).isRead)).map out := by
  induction rows generalizing old with
  | nil => rfl
  | cons i is ih =>
    have tail := ih ((c.op i).next old) (fun pre r post sp rd =>
      point (i :: pre) r post (congrArg (List.cons i) sp) rd)
    cases op : c.op i with
    | read =>
      have hd := point [] i is rfl op
      simp [readValues, op, kindOf, BaseWitness.Kind.isRead, Op.observe, Op.next] at tail ⊢
      exact ⟨hd.symm,tail⟩
    | write z fits =>
      simpa [readValues, op, kindOf, BaseWitness.Kind.isRead, Op.observe, Op.next] using tail

theorem terminalSourceProof (l : Linked c x) :
    let j := c.source (Carrier.rows x)
    x.active j = true ∧ (x.kind j).isWrite = true ∧
      ∀ i, x.active i = true → (x.kind i).isWrite = true → i ≤ j := by
  obtain ⟨mem,wr,upper⟩ := sourceSpec (c := c) (Carrier.rows x) (activeProjectionProof (x := x)).1
    (fun _ h => (mem_rows.mp h).1)
  refine ⟨?_, by rw [l.role]; exact wr, ?_⟩
  · rcases mem with eq | hm
    · exact eq.symm ▸ l.initialActive
    · exact (mem_rows.mp hm).2
  · intro i act write
    by_cases iz : i = 0
    · rw [iz]
      exact Fin.zero_le _
    · rw [l.role] at write
      exact upper i (mem_rows.mpr ⟨iz,act⟩) write

private theorem erasePlan {file : Dynamics.Program} {labels : Labels} {id addr : Int} {a b : Cursor} {xs : List (Rank n)}
    (p : SegmentPlan c file labels id addr a xs b) : Plan file labels id addr a (xs.map c.op) b := by
  induction p with
  | nil => exact .nil _
  | cons segment _ ih => exact .cons segment ih

theorem observationsProof (l : Linked c x) (pass : Passes x w) :
    readValues c.initial (c.ops x) = l.reads.map Prod.snd := by
  have values := traceValues (c := c) c.initial (Carrier.rows x) l.readValue
    (fun pre r post sp rd => (readAtProof l pass pre post r sp rd).2.2)
  simpa [Carrier.ops, Linked.reads, List.map_map, Function.comp_def] using values

theorem agreementProof (l : Linked c x) (pass : Passes x w) {file : Dynamics.Program} {labels : Labels}
    {id addr : Int} {a b : Cursor} (p : SegmentPlan c file labels id addr a (Carrier.rows x) b)
    {m : Mem.Concrete.State} (h : InitializedInt.Holds m id addr c.initial) :
    ∃ m', Replay file labels id addr (a.at m) c.initial (c.ops x) (l.reads.map Prod.snd)
        (b.at m') (l.writeValue (c.source (Carrier.rows x))) ∧
      Core.MemoryTrace.Run file labels (a.at m) ((c.ops x).map Op.label) (b.at m') ∧
      InitializedInt.Holds m' id addr (l.writeValue (c.source (Carrier.rows x))) := by
  have observations : readValues c.initial ((Carrier.rows x).map c.op) = l.reads.map Prod.snd :=
    observationsProof l pass
  obtain ⟨m', rr, trace, hf⟩ := replay (erasePlan p) h
  have last := terminalSourceProof l
  have value := (l.writeOperand last.1 last.2.1).2
  rw [observations, final_payload, ← value] at rr
  rw [final_payload, ← value] at hf
  exact ⟨m',rr,trace,hf⟩

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay
