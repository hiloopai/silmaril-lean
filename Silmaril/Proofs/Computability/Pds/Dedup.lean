module

public import Silmaril.Computability.Pds.Clause.Defs
public import Silmaril.Proofs.Computability.Pds.Canon

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Dedup

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Canon
open Silmaril.Proofs.Computability.Pds.Table (loc_noCtr)
open Silmaril.Proofs.Computability.Pds.Grammar (numCtr_run)
open Turing

/-! ## Telling two canonical edges apart

`pairDiff` compares the **membership** of the declared states, not the obligation lists
themselves. On canonical lists that is the same comparison: a canonical list is
`states.filter (· ∈ T)`, so it is determined by which declared states occur in it. -/

/-- **Membership decides a canonical list**: two canonical obligation lists containing the same
declared states are equal — order and multiplicity included, because `canon` fixes both. -/
theorem canon_eq_of_mem {S T T' : List (Nat ⊕ Nat)}
    (hc : T = Saturation.canon S T) (hc' : T' = Saturation.canon S T')
    (hmem : ∀ x ∈ S, (x ∈ T ↔ x ∈ T')) : T = T' := by
  rw [hc, hc', Saturation.canon, Saturation.canon]
  refine List.filter_congr ?_
  intro x hx
  simp only [decide_eq_decide]
  exact hmem x hx

/-- **The pass's test is inequality**, for canonical edges. -/
theorem pairDiff_ne (S : List (Nat ⊕ Nat)) (e e' : Saturation.Edge (Nat ⊕ Nat) Nat)
    (hc : e.targets = Saturation.canon S e.targets)
    (hc' : e'.targets = Saturation.canon S e'.targets) :
    pairDiff S e e' = true ↔ e ≠ e' := by
  constructor
  · intro hd heq
    subst heq
    rw [pairDiff] at hd
    simp at hd
  · intro hne
    by_contra hd
    rw [Bool.not_eq_true, pairDiff, Bool.or_eq_false_iff, Bool.or_eq_false_iff] at hd
    obtain ⟨⟨hsrc, hlet⟩, hany⟩ := hd
    have hsrc' : e.source = e'.source := by simpa using hsrc
    have hlet' : e.letter = e'.letter := by simpa using hlet
    have hmem : ∀ x ∈ S, (x ∈ e.targets ↔ x ∈ e'.targets) := by
      intro x hx
      by_contra hc2
      refine absurd hany ?_
      simp only [Bool.not_eq_false, List.any_eq_true]
      refine ⟨x, hx, ?_⟩
      rw [bne_iff_ne, ne_eq, decide_eq_decide]
      exact hc2
    have htgt : e.targets = e'.targets := canon_eq_of_mem hc hc' hmem
    refine hne ?_
    cases e
    cases e'
    simp only [Saturation.Edge.mk.injEq] at hsrc' hlet' htgt ⊢
    exact ⟨hsrc', hlet', htgt⟩

/-- **The deduplication clause is `Nodup`**, on canonical obligation lists — which is what the
seventh pass guarantees, so the composite machine's language is `q.edges.Nodup` exactly. -/
theorem nodupClause_canon {q : Query} (h : canonClause q = true) :
    nodupClause q = decide q.edges.Nodup := by
  have hcan : ∀ e ∈ q.edges, e.targets = Saturation.canon q.states e.targets := by
    intro e he
    rw [canonClause] at h
    have h1 := (List.all_eq_true.1 h) e he
    simpa using h1
  rw [nodupClause, decide_eq_decide,
    show q.edges.Nodup ↔ q.edges.Pairwise (· ≠ ·) from Iff.rfl,
    List.pairwise_iff_getElem, List.pairwise_iff_getElem]
  constructor
  · intro hp i j hi hj hij
    exact (pairDiff_ne q.states _ _ (hcan _ (List.getElem_mem hi))
      (hcan _ (List.getElem_mem hj))).1 (hp i j hi hj hij)
  · intro hp i j hi hj hij
    exact (pairDiff_ne q.states _ _ (hcan _ (List.getElem_mem hi))
      (hcan _ (List.getElem_mem hj))).2 (hp i j hi hj hij)

/-- The clause on the tuple is the clause on the query it denotes. -/
theorem tupleNodup_nodupClause (t : QueryTuple) : tupleNodup t = nodupClause (toQuery t) := by
  rw [tupleNodup, nodupClause, decide_eq_decide]
  show _ ↔ (t.2.2.2.1.map toEdge).Pairwise _
  rw [List.pairwise_map]
  rfl

/-- **Every valid query satisfies it**: it is `Checker.valid`'s first conjunct, read through the
pass's test. -/
theorem nodupClause_of_valid {q : Query} (h : Checker.valid q = true) : nodupClause q = true := by
  have hcan : canonClause q = true := canonClause_of_valid h
  rw [nodupClause_canon hcan]
  rw [Checker.valid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  exact h.1.1.1.1.1

/-! ## The pass's steps

Each step walks to one of the two edges the round is comparing and does one thing there: tally
a field as the key, or scan what stands there against the key. The walk is the canonicality
pass's own, generic in the site copy; the index it follows is whichever counter that copy's
`cdup` duplicates — `idx` for the first edge, `ix2` for the second. -/

/-- The deduplication scans' tables are table scans. -/
theorem tblPair_ok (s : Sweep) (hs : s = .s10 ∨ s = .s11 ∨ s = .s12) :
    TblGenOk clProgram (tblPair s) encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf where
  hpark := by rcases hs with h | h | h <;> rw [h] <;> rfl
  hrst2 := by rcases hs with h | h | h <;> rw [h] <;> rfl
  htl1 := by rcases hs with h | h | h <;> rw [h] <;> rfl
  htl2 := by rcases hs with h | h | h <;> rw [h] <;> rfl
  hcmp := cmpState_ok s (by rcases hs with h | h | h <;> rw [h] <;> decide)
    (by rcases hs with h | h | h <;> rw [h] <;> decide)
    (by rcases hs with h | h | h <;> rw [h] <;> decide)
  hitem := by
    rcases hs with h | h | h <;> rw [h] <;>
      exact Work.itemOk_stateAt (M := clProgram) rfl rfl rfl rfl
  hfin := by rcases hs with h | h | h <;> rw [h] <;> rfl

/-- **The second edge's index onto the skip countdown**, and back: the mirror of
`Canon.b_dup`, for the site copies that follow the second index. -/
theorem d_dupX (s : Sweep)
    (hdup : clProgram (QLbl.sw s .cdup)
      = dupStmt .ix2 .skip .bk3 (QLbl.sw s .cdup) (QLbl.sw s .ccp))
    (hcp : clProgram (QLbl.sw s .ccp)
      = copyStmt .bk3 .ix2 (QLbl.sw s .ccp) (QLbl.lst (.ls' s .states) LPos.l1))
    (i k j key tag fl : Nat) (x o : List Bool) :
    RunsTo clProgram (2 * k + 2)
      (cfg .start (QLbl.sw s .cdup) x o (cst i k j 0 0 0 key tag fl 0))
      (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) x o
        (cst i k j k 0 0 key tag fl 0)) := by
  have h1 := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := clProgram) hdup (by decide)
    (by decide) (by decide) k .start x o (cst i k j 0 0 0 key tag fl 0) rfl
  have e1 : cst i k j 0 0 0 key tag fl 0 Ctr.skip = ([] : List Unit) := rfl
  have e2 : cst i k j 0 0 0 key tag fl 0 Ctr.bk3 = ([] : List Unit) := rfl
  rw [e1, e2, cst_ix2_nil, List.append_nil, cst_skip, cst_bk3] at h1
  have h2 := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := clProgram) hcp (by decide) k
    .start x o (cst i 0 j k k 0 key tag fl 0) rfl
  have e3 : cst i 0 j k k 0 key tag fl 0 Ctr.ix2 = ([] : List Unit) := rfl
  rw [e3, List.append_nil, cst_bk3_nil, cst_ix2] at h2
  have h3 := RunsTo.trans h1 h2
  rw [show 2 * k + 2 = (k + 1) + (k + 1) from by omega]
  exact h3

/-- **The first edge's source, tallied as the key.** -/
theorem d_srcTally {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j : Nat) (hile : i ≤ bs.length) (e : EdgeTuple) (he : t.2.2.2.1[i]? = some e) :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (18 * bs.length + 20) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s13 .cdup) bs [] (cst i k j 0 0 0 0 0 0 0))
        (cfg .start (QLbl.sw .s14 .cdup) bs []
          (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)) := by
  have hdup := b_dup .s13 rfl rfl i k j 0 0 0 bs []
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hesle, hx1L, hc1, hrun1⟩ :=
    b_prefix .s13 (by decide) (by decide) (by decide) rfl rfl h i k j i 0 0 0 []
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  obtain ⟨j2, c2, inp, rest, n, hj2, hsp2, hinpL, hspec2, hn, hrun2⟩ :=
    b_locateEdge bs.length .s13 (by decide) (QLbl.sw .s13 .kt1) rfl rfl i k j 0 0 0 t.2.2.2.1
      x1 y1 (c1.reverse ++ []) i e hx1L hc1 he
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ inp = bs := split_step hinv1 hsp2
  obtain ⟨m1, m2, hs1, hb1, hs2, hb2, hs3⟩ := edge_parts .s13 hspec2
  set o2 := c2.reverse ++ (c1.reverse ++ []) with ho2
  -- the source's bits are tallied into the key
  have htal : RunsTo clProgram (2 * idxOf e.1 + 4)
      (cfg .start (QLbl.sw .s13 .kt1) inp o2 (cst i k j 0 0 0 0 0 0 n))
      (cfg .start (QLbl.sw .s13 .clr0) m1 ((encStateB e.1).reverse ++ o2)
        (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 n)) := by
    rw [hb1]
    have h' := Silmaril.Proofs.Computability.Pds.Work.stateTally_run (M := clProgram)
      (T1 := QLbl.sw .s13 .kt1) (T2 := QLbl.sw .s13 .kt2) (N1 := QLbl.sw .s13 .kn1)
      (N2 := QLbl.sw .s13 .kn2) (cont := QLbl.sw .s13 .clr0) (dTag := Ctr.keyTag)
      (dNum := Ctr.key) rfl rfl rfl rfl (by decide) e.1 m1 o2 (cst i k j 0 0 0 0 0 0 n)
    have e1 : cst i k j 0 0 0 0 0 0 n Ctr.keyTag = ([] : List Unit) := rfl
    have e2 : cst i k j 0 0 0 0 0 0 n Ctr.key = ([] : List Unit) := rfl
    rw [e1, e2, List.append_nil, List.append_nil, cst_keyTag, cst_key] at h'
    exact h'
  have hclr : RunsTo clProgram (n + 1)
      (cfg .start (QLbl.sw .s13 .clr0) m1 ((encStateB e.1).reverse ++ o2)
        (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 n))
      (cfg .start (QLbl.sw .s13 .park) m1 ((encStateB e.1).reverse ++ o2)
        (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s13 .clr0) (cont := QLbl.sw .s13 .park) (d := Ctr.c0) rfl n .start m1
      ((encStateB e.1).reverse ++ o2) (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 n) rfl
    rw [cst_c0_nil] at h'
    exact h'
  have hinv3 : ((encStateB e.1).reverse ++ o2).reverse ++ m1 = bs := split_step hinv2 hb1
  have hpark : RunsTo clProgram (m1.length + 1)
      (cfg .start (QLbl.sw .s13 .park) m1 ((encStateB e.1).reverse ++ o2)
        (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 0))
      (cfg .start (QLbl.sw .s13 .rst2) [] bs.reverse
        (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s13 .park) (cont := QLbl.sw .s13 .rst2) rfl m1 .start
      ((encStateB e.1).reverse ++ o2) (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)
    have hout : m1.reverse ++ ((encStateB e.1).reverse ++ o2) = bs.reverse := by
      rw [← hinv3, List.reverse_append, List.reverse_reverse]
    rw [hout] at h'
    exact h'
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s13 .rst2) [] bs.reverse
        (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 0))
      (cfg .start (QLbl.sw .s14 .cdup) bs []
        (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s13 .rst2) (cont := QLbl.sw .s14 .cdup) rfl bs.reverse .start []
      (cst i k j 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  -- the bounds
  have hedge := edge_bits h e (List.mem_of_getElem? he)
  have hsrcle : 2 * idxOf e.1 + 4 ≤ bs.length := by
    have h2 := esrc_bits e
    omega
  have hm1le : m1.length ≤ bs.length := by
    rw [← hinv3, List.length_append]
    omega
  have hmul : t.2.2.2.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hesle
  refine ⟨2 * i + 2 + j1 + j2 + (2 * idxOf e.1 + 4) + (n + 1) + (m1.length + 1)
    + (bs.length + 1), by omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    hdup hrun1) hrun2) htal) hclr) hpark) hrst

/-- **The second edge's source, compared against the key** as a one-item table: the flag comes
back saying whether the two sources are the same state, tag included. -/
theorem d_srcCmp {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j : Nat) (kk : Nat ⊕ Nat) (hkk : idxOf kk ≤ bs.length) (hkle : k ≤ bs.length)
    (e' : EdgeTuple) (he' : t.2.2.2.1[k]? = some e') :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (28 * bs.length + 50) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s14 .cdup) bs [] (cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 0))
        (cfg .start (QLbl.sw .s14 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf kk) (tagOf kk) (countMatches kk [e'.1]) 0)) := by
  have hdup := d_dupX .s14 rfl rfl i k j (idxOf kk) (tagOf kk) 0 bs []
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hesle, hx1L, hc1, hrun1⟩ :=
    b_prefix .s14 (by decide) (by decide) (by decide) rfl rfl h i k j k (idxOf kk) (tagOf kk)
      0 []
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  obtain ⟨j2, c2, inp, rest, n, hj2, hsp2, hinpL, hspec2, hn, hrun2⟩ :=
    b_locateEdge bs.length .s14 (by decide) (QLbl.sw .s14 .qc0) rfl rfl i k j (idxOf kk)
      (tagOf kk) 0 t.2.2.2.1 x1 y1 (c1.reverse ++ []) k e' hx1L hc1 he'
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ inp = bs := split_step hinv1 hsp2
  obtain ⟨m1, m2, hs1, hb1, hs2, hb2, hs3⟩ := edge_parts .s14 hspec2
  set o2 := c2.reverse ++ (c1.reverse ++ []) with ho2
  -- the one-item table: the second edge's source
  have hclr : RunsTo clProgram (n + 1)
      (cfg .start (QLbl.sw .s14 .qc0) inp o2 (cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 n))
      (cfg .start (QLbl.sw .s14 .qcz) inp o2
        (cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s14 .qc0) (cont := QLbl.sw .s14 .qcz) (d := Ctr.c0) rfl n .start inp o2
      (cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 n) rfl
    rw [cst_c0_nil] at h'
    exact h'
  have hcz : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s14 .qcz) inp o2 (cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 0))
      (cfg .start (QLbl.sw .s14 .tloop) inp o2
        (cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 1)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s14 .qcz) (QLbl.sw .s14 .tloop)
      (d := Ctr.c0) rfl .start inp o2 (cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 0)
    have e1 : cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 0 Ctr.c0 = ([] : List Unit) := rfl
    rw [e1, show (() :: ([] : List Unit)) = List.replicate 1 () from rfl, cst_c0] at h'
    exact RunsTo.one h'
  obtain ⟨p5, hp5, hrun5⟩ := Work.scan_run_gen (base := cnb i k j 0 0 0) (cmpState .s14)
    (cmpState_ok .s14 (by decide) (by decide) (by decide))
    (Work.itemOk_stateAt (M := clProgram) rfl rfl rfl rfl) kk [e'.1] m1 o2 0
  have hflat : ([e'.1].flatMap encStateB) = encStateB e'.1 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hscan : RunsTo clProgram p5
      (cfg .start (QLbl.sw .s14 .tloop) inp o2 (cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 1))
      (cfg .start (QLbl.sw .s14 .tfin) m1 ((encStateB e'.1).reverse ++ o2)
        (cst i k j 0 0 0 (idxOf kk) (tagOf kk) (countMatches kk [e'.1]) 0)) := by
    rw [hflat, show ([e'.1] : List (Nat ⊕ Nat)).length = 1 from rfl] at hrun5
    rw [show wkey (cnb i k j 0 0 0) kk 0 1
        = cst i k j 0 0 0 (idxOf kk) (tagOf kk) 0 1 from rfl,
      show (0 + countHits (idxOf kk) (tagOf kk) idxOf tagOf [e'.1])
        = countMatches kk [e'.1] from by rw [Nat.zero_add, Work.countHits_state],
      show wkey (cnb i k j 0 0 0) kk (countMatches kk [e'.1]) 0
        = cst i k j 0 0 0 (idxOf kk) (tagOf kk) (countMatches kk [e'.1]) 0 from rfl] at hrun5
    rw [hb1]
    exact hrun5
  have hinv3 : ((encStateB e'.1).reverse ++ o2).reverse ++ m1 = bs := split_step hinv2 hb1
  have hfin : RunsTo clProgram (m1.length + 1)
      (cfg .start (QLbl.sw .s14 .tfin) m1 ((encStateB e'.1).reverse ++ o2)
        (cst i k j 0 0 0 (idxOf kk) (tagOf kk) (countMatches kk [e'.1]) 0))
      (cfg .start (QLbl.sw .s14 .rvd) [] bs.reverse
        (cst i k j 0 0 0 (idxOf kk) (tagOf kk) (countMatches kk [e'.1]) 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s14 .tfin) (cont := QLbl.sw .s14 .rvd) rfl m1 .start
      ((encStateB e'.1).reverse ++ o2)
      (cst i k j 0 0 0 (idxOf kk) (tagOf kk) (countMatches kk [e'.1]) 0)
    have hout : m1.reverse ++ ((encStateB e'.1).reverse ++ o2) = bs.reverse := by
      rw [← hinv3, List.reverse_append, List.reverse_reverse]
    rw [hout] at h'
    exact h'
  -- the bounds
  have hedge := edge_bits h e' (List.mem_of_getElem? he')
  have hsrcle : 2 * idxOf e'.1 + 4 ≤ bs.length := by
    have h2 := esrc_bits e'
    omega
  have hm1le : m1.length ≤ bs.length := by
    rw [← hinv3, List.length_append]
    omega
  have hscanb : scanBoundG (idxOf kk) ([e'.1].map idxOf) ≤ 10 * bs.length + 33 := by
    rw [show ([e'.1].map idxOf) = [idxOf e'.1] from rfl,
      show scanBoundG (idxOf kk) [idxOf e'.1] = itemBoundG (idxOf kk) (idxOf e'.1) + 1 from rfl,
      itemBoundG]
    omega
  have hmul : t.2.2.2.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hesle
  refine ⟨2 * k + 2 + j1 + j2 + (n + 1) + 1 + p5 + (m1.length + 1), by omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    hdup hrun1) hrun2) hclr) hcz) hscan) hfin

/-- **The first edge's letter, tallied as the key**: its source is read plainly on the way. -/
theorem d_letTally {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j : Nat) (hile : i ≤ bs.length) (e : EdgeTuple) (he : t.2.2.2.1[i]? = some e) :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (22 * bs.length + 24) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s15 .cdup) bs [] (cst i k j 0 0 0 0 0 0 0))
        (cfg .start (QLbl.sw .s16 .cdup) bs [] (cst i k j 0 0 0 e.2.1 0 0 0)) := by
  have hdup := b_dup .s15 rfl rfl i k j 0 0 0 bs []
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hesle, hx1L, hc1, hrun1⟩ :=
    b_prefix .s15 (by decide) (by decide) (by decide) rfl rfl h i k j i 0 0 0 []
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  obtain ⟨j2, c2, inp, rest, n, hj2, hsp2, hinpL, hspec2, hn, hrun2⟩ :=
    b_locateEdge bs.length .s15 (by decide) (QLbl.tag (.st' .s15 .qes) NPos.p1) rfl rfl i k j
      0 0 0 t.2.2.2.1 x1 y1 (c1.reverse ++ []) i e hx1L hc1 he
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ inp = bs := split_step hinv1 hsp2
  obtain ⟨m1, m2, hs1, hb1, hs2, hb2, hs3⟩ := edge_parts .s15 hspec2
  set o2 := c2.reverse ++ (c1.reverse ++ []) with ho2
  -- the source, read plainly
  have hsrc : RunsTo clProgram ((fQSource .s15).cost e.1)
      (cfg .start (QLbl.tag (.st' .s15 .qes) NPos.p1) inp o2 (cst i k j 0 0 0 0 0 0 n))
      (cfg .start (QLbl.sw .s15 .pn1) m1 ((encStateB e.1).reverse ++ o2)
        (cst i k j 0 0 0 0 0 0 n)) := by
    have h' := (fQSource_valid .s15).run e.1 inp m1 o2 (cst i k j 0 0 0 0 0 0 n) hs1
      (fun d hd => cst_uses_qsource .s15 i k j 0 0 0 0 0 0 n d hd)
    rw [show (fQSource .s15).exit = QLbl.sw .s15 .pn1 from rfl] at h'
    exact h'
  -- the letter, tallied
  have hlet : RunsTo clProgram (2 * e.2.1 + 2)
      (cfg .start (QLbl.sw .s15 .pn1) m1 ((encStateB e.1).reverse ++ o2)
        (cst i k j 0 0 0 0 0 0 n))
      (cfg .start (QLbl.sw .s15 .clr0) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o2))
        (cst i k j 0 0 0 e.2.1 0 0 n)) := by
    rw [hb2]
    have h' := numCtr_run (M := clProgram) (L1 := QLbl.sw .s15 .pn1)
      (L2 := QLbl.sw .s15 .pn2) (cont := QLbl.sw .s15 .clr0) (d := Ctr.key) rfl rfl e.2.1 m2
      ((encStateB e.1).reverse ++ o2) (cst i k j 0 0 0 0 0 0 n)
    have e1 : cst i k j 0 0 0 0 0 0 n Ctr.key = ([] : List Unit) := rfl
    rw [e1, List.append_nil, cst_key] at h'
    exact h'
  have hclr : RunsTo clProgram (n + 1)
      (cfg .start (QLbl.sw .s15 .clr0) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o2))
        (cst i k j 0 0 0 e.2.1 0 0 n))
      (cfg .start (QLbl.sw .s15 .park) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o2))
        (cst i k j 0 0 0 e.2.1 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s15 .clr0) (cont := QLbl.sw .s15 .park) (d := Ctr.c0) rfl n .start m2
      ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o2))
      (cst i k j 0 0 0 e.2.1 0 0 n) rfl
    rw [cst_c0_nil] at h'
    exact h'
  have hinv3 : ((encStateB e.1).reverse ++ o2).reverse ++ m1 = bs := split_step hinv2 hb1
  have hinv4 : ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o2)).reverse ++ m2
      = bs := split_step hinv3 hb2
  have hpark : RunsTo clProgram (m2.length + 1)
      (cfg .start (QLbl.sw .s15 .park) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o2))
        (cst i k j 0 0 0 e.2.1 0 0 0))
      (cfg .start (QLbl.sw .s15 .rst2) [] bs.reverse (cst i k j 0 0 0 e.2.1 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s15 .park) (cont := QLbl.sw .s15 .rst2) rfl m2 .start
      ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o2))
      (cst i k j 0 0 0 e.2.1 0 0 0)
    have hout : m2.reverse ++ ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o2))
        = bs.reverse := by
      rw [← hinv4, List.reverse_append, List.reverse_reverse]
    rw [hout] at h'
    exact h'
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s15 .rst2) [] bs.reverse (cst i k j 0 0 0 e.2.1 0 0 0))
      (cfg .start (QLbl.sw .s16 .cdup) bs [] (cst i k j 0 0 0 e.2.1 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s15 .rst2) (cont := QLbl.sw .s16 .cdup) rfl bs.reverse .start []
      (cst i k j 0 0 0 e.2.1 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  -- the bounds
  have hedge := edge_bits h e (List.mem_of_getElem? he)
  have hletle : 2 * e.2.1 + 2 ≤ bs.length := by
    have h2 := elet_bits e
    omega
  have hcost : (fQSource .s15).cost e.1 ≤ 2 * idxOf e.1 + 4 := by
    cases e.1 <;>
      simp [Clause.fQSource, fStateAt, fNumAt, tagF, unaryF, costTag, costNum, idxOf] <;> omega
  have hsrcle : 2 * idxOf e.1 + 4 ≤ bs.length := by
    have h2 := esrc_bits e
    omega
  have hm2le : m2.length ≤ bs.length := by
    rw [← hinv4, List.length_append]
    omega
  have hmul : t.2.2.2.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hesle
  refine ⟨2 * i + 2 + j1 + j2 + (fQSource .s15).cost e.1 + (2 * e.2.1 + 2) + (n + 1)
    + (m2.length + 1) + (bs.length + 1), by omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans hdup hrun1) hrun2) hsrc) hlet) hclr) hpark) hrst

/-- **The second edge's letter, compared against the key** as a one-item table of numbers. -/
theorem d_letCmp {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j lt : Nat) (hlt : lt ≤ bs.length) (hkle : k ≤ bs.length) (e' : EdgeTuple)
    (he' : t.2.2.2.1[k]? = some e') :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (32 * bs.length + 54) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s16 .cdup) bs [] (cst i k j 0 0 0 lt 0 0 0))
        (cfg .start (QLbl.sw .s16 .rvd) [] bs.reverse
          (cst i k j 0 0 0 lt 0 (if e'.2.1 = lt then 1 else 0) 0)) := by
  have hdup := d_dupX .s16 rfl rfl i k j lt 0 0 bs []
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hesle, hx1L, hc1, hrun1⟩ :=
    b_prefix .s16 (by decide) (by decide) (by decide) rfl rfl h i k j k lt 0 0 []
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  obtain ⟨j2, c2, inp, rest, n, hj2, hsp2, hinpL, hspec2, hn, hrun2⟩ :=
    b_locateEdge bs.length .s16 (by decide) (QLbl.tag (.st' .s16 .qes) NPos.p1) rfl rfl i k j
      lt 0 0 t.2.2.2.1 x1 y1 (c1.reverse ++ []) k e' hx1L hc1 he'
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ inp = bs := split_step hinv1 hsp2
  obtain ⟨m1, m2, hs1, hb1, hs2, hb2, hs3⟩ := edge_parts .s16 hspec2
  set o2 := c2.reverse ++ (c1.reverse ++ []) with ho2
  have hsrc : RunsTo clProgram ((fQSource .s16).cost e'.1)
      (cfg .start (QLbl.tag (.st' .s16 .qes) NPos.p1) inp o2 (cst i k j 0 0 0 lt 0 0 n))
      (cfg .start (QLbl.sw .s16 .qc0) m1 ((encStateB e'.1).reverse ++ o2)
        (cst i k j 0 0 0 lt 0 0 n)) := by
    have h' := (fQSource_valid .s16).run e'.1 inp m1 o2 (cst i k j 0 0 0 lt 0 0 n) hs1
      (fun d hd => cst_uses_qsource .s16 i k j 0 0 0 lt 0 0 n d hd)
    rw [show (fQSource .s16).exit = QLbl.sw .s16 .qc0 from rfl] at h'
    exact h'
  have hclr : RunsTo clProgram (n + 1)
      (cfg .start (QLbl.sw .s16 .qc0) m1 ((encStateB e'.1).reverse ++ o2)
        (cst i k j 0 0 0 lt 0 0 n))
      (cfg .start (QLbl.sw .s16 .qcz) m1 ((encStateB e'.1).reverse ++ o2)
        (cst i k j 0 0 0 lt 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .qc0) (cont := QLbl.sw .s16 .qcz) (d := Ctr.c0) rfl n .start m1
      ((encStateB e'.1).reverse ++ o2) (cst i k j 0 0 0 lt 0 0 n) rfl
    rw [cst_c0_nil] at h'
    exact h'
  have hcz : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s16 .qcz) m1 ((encStateB e'.1).reverse ++ o2)
        (cst i k j 0 0 0 lt 0 0 0))
      (cfg .start (QLbl.sw .s16 .tloop) m1 ((encStateB e'.1).reverse ++ o2)
        (cst i k j 0 0 0 lt 0 0 1)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s16 .qcz) (QLbl.sw .s16 .tloop)
      (d := Ctr.c0) rfl .start m1 ((encStateB e'.1).reverse ++ o2) (cst i k j 0 0 0 lt 0 0 0)
    have e1 : cst i k j 0 0 0 lt 0 0 0 Ctr.c0 = ([] : List Unit) := rfl
    rw [e1, show (() :: ([] : List Unit)) = List.replicate 1 () from rfl, cst_c0] at h'
    exact RunsTo.one h'
  obtain ⟨p5, hp5, hrun5⟩ := Work.scan_run_gen (base := cnb i k j 0 0 0) (cmpNum .s16)
    (cmpNum_ok .s16 (Or.inr (Or.inr rfl)))
    (Work.itemOk_num (M := clProgram) rfl rfl) (Sum.inl lt) [e'.2.1] m2
    ((encStateB e'.1).reverse ++ o2) 0
  have hflat : ([e'.2.1].flatMap encNum) = encNum e'.2.1 := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hcount : countHits (idxOf (Sum.inl lt : Nat ⊕ Nat)) (tagOf (Sum.inl lt : Nat ⊕ Nat)) id
      (fun _ => 0) [e'.2.1] = (if e'.2.1 = lt then 1 else 0) := by
    simp only [countHits, idxOf, tagOf, id_eq, and_true, Nat.add_zero]
  have hscan : RunsTo clProgram p5
      (cfg .start (QLbl.sw .s16 .tloop) m1 ((encStateB e'.1).reverse ++ o2)
        (cst i k j 0 0 0 lt 0 0 1))
      (cfg .start (QLbl.sw .s16 .tfin) m2
        ((encNum e'.2.1).reverse ++ ((encStateB e'.1).reverse ++ o2))
        (cst i k j 0 0 0 lt 0 (if e'.2.1 = lt then 1 else 0) 0)) := by
    rw [hflat, show ([e'.2.1] : List Nat).length = 1 from rfl] at hrun5
    rw [show wkey (cnb i k j 0 0 0) (Sum.inl lt : Nat ⊕ Nat) 0 1
        = cst i k j 0 0 0 lt 0 0 1 from rfl, Nat.zero_add, hcount,
      show wkey (cnb i k j 0 0 0) (Sum.inl lt : Nat ⊕ Nat)
          (if e'.2.1 = lt then 1 else 0) 0
        = cst i k j 0 0 0 lt 0 (if e'.2.1 = lt then 1 else 0) 0 from rfl] at hrun5
    rw [hb2]
    exact hrun5
  have hinv3 : ((encStateB e'.1).reverse ++ o2).reverse ++ m1 = bs := split_step hinv2 hb1
  have hinv4 : ((encNum e'.2.1).reverse ++ ((encStateB e'.1).reverse ++ o2)).reverse ++ m2
      = bs := split_step hinv3 hb2
  have hfin : RunsTo clProgram (m2.length + 1)
      (cfg .start (QLbl.sw .s16 .tfin) m2
        ((encNum e'.2.1).reverse ++ ((encStateB e'.1).reverse ++ o2))
        (cst i k j 0 0 0 lt 0 (if e'.2.1 = lt then 1 else 0) 0))
      (cfg .start (QLbl.sw .s16 .rvd) [] bs.reverse
        (cst i k j 0 0 0 lt 0 (if e'.2.1 = lt then 1 else 0) 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s16 .tfin) (cont := QLbl.sw .s16 .rvd) rfl m2 .start
      ((encNum e'.2.1).reverse ++ ((encStateB e'.1).reverse ++ o2))
      (cst i k j 0 0 0 lt 0 (if e'.2.1 = lt then 1 else 0) 0)
    have hout : m2.reverse ++ ((encNum e'.2.1).reverse ++ ((encStateB e'.1).reverse ++ o2))
        = bs.reverse := by
      rw [← hinv4, List.reverse_append, List.reverse_reverse]
    rw [hout] at h'
    exact h'
  -- the bounds
  have hedge := edge_bits h e' (List.mem_of_getElem? he')
  have hsrcle : 2 * idxOf e'.1 + 4 ≤ bs.length := by
    have h2 := esrc_bits e'
    omega
  have hletle : 2 * e'.2.1 + 2 ≤ bs.length := by
    have h2 := elet_bits e'
    omega
  have hcost : (fQSource .s16).cost e'.1 ≤ 2 * idxOf e'.1 + 4 := by
    cases e'.1 <;>
      simp [Clause.fQSource, fStateAt, fNumAt, tagF, unaryF, costTag, costNum, idxOf] <;> omega
  have hm2le : m2.length ≤ bs.length := by
    rw [← hinv4, List.length_append]
    omega
  have hscanb : scanBoundG (idxOf (Sum.inl lt : Nat ⊕ Nat)) ([e'.2.1].map id)
      ≤ 10 * bs.length + 33 := by
    rw [show ([e'.2.1].map id) = [e'.2.1] from rfl,
      show scanBoundG (idxOf (Sum.inl lt : Nat ⊕ Nat)) [e'.2.1]
        = itemBoundG (idxOf (Sum.inl lt : Nat ⊕ Nat)) e'.2.1 + 1 from rfl, itemBoundG,
      show idxOf (Sum.inl lt : Nat ⊕ Nat) = lt from rfl]
    omega
  have hmul : t.2.2.2.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hesle
  refine ⟨2 * k + 2 + j1 + j2 + (fQSource .s16).cost e'.1 + (n + 1) + 1 + p5
    + (m2.length + 1), by omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans hdup hrun1) hrun2) hsrc) hclr) hcz) hscan) hfin

/-- **The first edge index ran past the edges**: the walk reaches the handover. -/
theorem d_tallyOver {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j : Nat) (hover : t.2.2.2.1.length ≤ i) (hile : i ≤ bs.length) :
    ∃ (p : Nat) (inp o : List Bool), p ≤ bs.length * (2 * bs.length + 3) + (9 * bs.length + 6) ∧
      o.reverse ++ inp = bs ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s13 .cdup) bs [] (cst i k j 0 0 0 0 0 0 0))
        (cfg .start (QLbl.sw .s13 .exh) inp o
          (cst i k j (i - t.2.2.2.1.length) 0 0 0 0 0 0)) := by
  have hdup := b_dup .s13 rfl rfl i k j 0 0 0 bs []
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hesle, hx1L, hc1, hrun1⟩ :=
    b_prefix .s13 (by decide) (by decide) (by decide) rfl rfl h i k j i 0 0 0 []
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  have hsk : i = (i - t.2.2.2.1.length) + t.2.2.2.1.length := by omega
  obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ :=
    b_exhEdges bs.length .s13 (by decide) (QLbl.sw .s13 .kt1) rfl rfl i k j 0 0 0 t.2.2.2.1 x1
      y1 (c1.reverse ++ []) (i - t.2.2.2.1.length) hx1L hc1
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ y1 = bs := split_step hinv1 hsp2
  have hmul : t.2.2.2.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hesle
  rw [← hsk] at hrun2
  exact ⟨2 * i + 2 + j1 + j2, y1, c2.reverse ++ (c1.reverse ++ []), by omega, hinv2,
    RunsTo.trans (RunsTo.trans hdup hrun1) hrun2⟩

/-- **The second edge index ran past the edges**: the walk reaches the label that advances the
first index. -/
theorem d_cmpOver {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j key tag : Nat) (hover : t.2.2.2.1.length ≤ k) (hkle : k ≤ bs.length) :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (10 * bs.length + 8) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s14 .cdup) bs [] (cst i k j 0 0 0 key tag 0 0))
        (cfg .start (QLbl.sw .s16 .nxi) [] bs.reverse
          (cst i k j (k - t.2.2.2.1.length) 0 0 key tag 0 0)) := by
  have hdup := d_dupX .s14 rfl rfl i k j key tag 0 bs []
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hesle, hx1L, hc1, hrun1⟩ :=
    b_prefix .s14 (by decide) (by decide) (by decide) rfl rfl h i k j k key tag 0 []
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  have hsk : k = (k - t.2.2.2.1.length) + t.2.2.2.1.length := by omega
  obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ :=
    b_exhEdges bs.length .s14 (by decide) (QLbl.sw .s14 .qc0) rfl rfl i k j key tag 0
      t.2.2.2.1 x1 y1 (c1.reverse ++ []) (k - t.2.2.2.1.length) hx1L hc1
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ y1 = bs := split_step hinv1 hsp2
  rw [← hsk] at hrun2
  have hpark : RunsTo clProgram (y1.length + 1)
      (cfg .start (QLbl.sw .s14 .exh) y1 (c2.reverse ++ (c1.reverse ++ []))
        (cst i k j (k - t.2.2.2.1.length) 0 0 key tag 0 0))
      (cfg .start (QLbl.sw .s16 .nxi) [] bs.reverse
        (cst i k j (k - t.2.2.2.1.length) 0 0 key tag 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s14 .exh) (cont := QLbl.sw .s16 .nxi) rfl y1 .start
      (c2.reverse ++ (c1.reverse ++ [])) (cst i k j (k - t.2.2.2.1.length) 0 0 key tag 0 0)
    have hout : y1.reverse ++ (c2.reverse ++ (c1.reverse ++ [])) = bs.reverse := by
      rw [← hinv2, List.reverse_append, List.reverse_reverse]
    rw [hout] at h'
    exact h'
  have hy1 : y1.length ≤ bs.length := by
    rw [← hinv2, List.length_append]
    omega
  have hmul : t.2.2.2.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hesle
  exact ⟨2 * k + 2 + j1 + j2 + (y1.length + 1), by omega,
    RunsTo.trans (RunsTo.trans (RunsTo.trans hdup hrun1) hrun2) hpark⟩

/-! ## The pass's control: the verdicts, the advances and the handover -/

/-- **The next declared state**: the state index advances and the round's countdown is
reloaded. -/
theorem d_advJ (bs : List Bool) (i k j : Nat) :
    RunsTo clProgram (1 + (bs.length + 1) + (j + 2) + (j + 2))
      (cfg .start (QLbl.sw .s9 .jup) [] bs.reverse (cst i k j 0 0 0 0 0 0 0))
      (cfg .start (QLbl.lst (.ls' .s9 .dstates) LPos.l1) bs []
        (cst i k (j + 1) (j + 1) 0 0 0 0 0 0)) := by
  have hjup : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s9 .jup) [] bs.reverse (cst i k j 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s9 .rstA) [] bs.reverse (cst i k (j + 1) 0 0 0 0 0 0 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s9 .jup) (QLbl.sw .s9 .rstA)
      (d := Ctr.cur) rfl .start [] bs.reverse (cst i k j 0 0 0 0 0 0 0)
    rw [cst_cur_val, show (() :: List.replicate j ()) = List.replicate (j + 1) () from
      (List.replicate_succ ..).symm, cst_cur] at h'
    exact RunsTo.one h'
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s9 .rstA) [] bs.reverse (cst i k (j + 1) 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s9 .dupI) bs [] (cst i k (j + 1) 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s9 .rstA) (cont := QLbl.sw .s9 .dupI) rfl bs.reverse .start []
      (cst i k (j + 1) 0 0 0 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  have hdup : RunsTo clProgram (j + 2)
      (cfg .start (QLbl.sw .s9 .dupI) bs [] (cst i k (j + 1) 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s9 .cpI) bs [] (cst i k 0 (j + 1) (j + 1) 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := clProgram)
      (L := QLbl.sw .s9 .dupI) (cont := QLbl.sw .s9 .cpI) (src := Ctr.cur) (d₁ := Ctr.skip)
      (d₂ := Ctr.bk3) rfl (by decide) (by decide) (by decide) (j + 1) .start bs []
      (cst i k (j + 1) 0 0 0 0 0 0 0) rfl
    have e1 : cst i k (j + 1) 0 0 0 0 0 0 0 Ctr.skip = ([] : List Unit) := rfl
    have e2 : cst i k (j + 1) 0 0 0 0 0 0 0 Ctr.bk3 = ([] : List Unit) := rfl
    rw [e1, e2, cst_cur_nil, List.append_nil, cst_skip, cst_bk3] at h'
    rw [show j + 2 = (j + 1) + 1 from by omega]
    exact h'
  have hcp : RunsTo clProgram (j + 2)
      (cfg .start (QLbl.sw .s9 .cpI) bs [] (cst i k 0 (j + 1) (j + 1) 0 0 0 0 0))
      (cfg .start (QLbl.lst (.ls' .s9 .dstates) LPos.l1) bs []
        (cst i k (j + 1) (j + 1) 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := clProgram)
      (L := QLbl.sw .s9 .cpI) (cont := QLbl.lst (.ls' .s9 .dstates) LPos.l1) (src := Ctr.bk3)
      (dst := Ctr.cur) rfl (by decide) (j + 1) .start bs []
      (cst i k 0 (j + 1) (j + 1) 0 0 0 0 0) rfl
    have e3 : cst i k 0 (j + 1) (j + 1) 0 0 0 0 0 Ctr.cur = ([] : List Unit) := rfl
    rw [e3, List.append_nil, cst_bk3_nil, cst_cur] at h'
    rw [show j + 2 = (j + 1) + 1 from by omega]
    exact h'
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans hjup hrst) hdup) hcp

/-- **The pair is done**: the second edge index advances and the next pair starts. -/
theorem d_advPair (bs : List Bool) (i k j key tag : Nat) :
    RunsTo clProgram (key + 1 + (tag + 1) + (j + 1) + 1 + (bs.length + 1))
      (cfg .start (QLbl.sw .s16 .padv) [] bs.reverse (cst i k j 0 0 0 key tag 0 0))
      (cfg .start (QLbl.sw .s13 .cdup) bs [] (cst i (k + 1) 0 0 0 0 0 0 0 0)) := by
  have h1 : RunsTo clProgram (key + 1)
      (cfg .start (QLbl.sw .s16 .padv) [] bs.reverse (cst i k j 0 0 0 key tag 0 0))
      (cfg .start (QLbl.sw .s16 .pclrT) [] bs.reverse (cst i k j 0 0 0 0 tag 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .padv) (cont := QLbl.sw .s16 .pclrT) (d := Ctr.key) rfl key .start []
      bs.reverse (cst i k j 0 0 0 key tag 0 0) rfl
    rw [cst_key_nil] at h'
    exact h'
  have h2 : RunsTo clProgram (tag + 1)
      (cfg .start (QLbl.sw .s16 .pclrT) [] bs.reverse (cst i k j 0 0 0 0 tag 0 0))
      (cfg .start (QLbl.sw .s16 .pclrJ) [] bs.reverse (cst i k j 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .pclrT) (cont := QLbl.sw .s16 .pclrJ) (d := Ctr.keyTag) rfl tag .start
      [] bs.reverse (cst i k j 0 0 0 0 tag 0 0) rfl
    rw [cst_keyTag_nil] at h'
    exact h'
  have h3 : RunsTo clProgram (j + 1)
      (cfg .start (QLbl.sw .s16 .pclrJ) [] bs.reverse (cst i k j 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s16 .pup) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .pclrJ) (cont := QLbl.sw .s16 .pup) (d := Ctr.cur) rfl j .start []
      bs.reverse (cst i k j 0 0 0 0 0 0 0) rfl
    rw [cst_cur_nil] at h'
    exact h'
  have h4 : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s16 .pup) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s16 .prst) [] bs.reverse (cst i (k + 1) 0 0 0 0 0 0 0 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s16 .pup) (QLbl.sw .s16 .prst)
      (d := Ctr.ix2) rfl .start [] bs.reverse (cst i k 0 0 0 0 0 0 0 0)
    rw [cst_ix2_val, show (() :: List.replicate k ()) = List.replicate (k + 1) () from
      (List.replicate_succ ..).symm, cst_ix2] at h'
    exact RunsTo.one h'
  have h5 : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s16 .prst) [] bs.reverse (cst i (k + 1) 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s13 .cdup) bs [] (cst i (k + 1) 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s16 .prst) (cont := QLbl.sw .s13 .cdup) rfl bs.reverse .start []
      (cst i (k + 1) 0 0 0 0 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans h1 h2) h3) h4) h5

/-- **The second edge index ran past the edges**: the first index advances and the second
starts one past it. -/
theorem d_nextI (bs : List Bool) (i k j sk key tag fl : Nat) :
    RunsTo clProgram
      (key + 1 + (tag + 1) + (j + 1) + (fl + 1) + (sk + 1) + (k + 1) + 1 + (i + 2) + (i + 2)
        + 1 + (bs.length + 1))
      (cfg .start (QLbl.sw .s16 .nxi) [] bs.reverse (cst i k j sk 0 0 key tag fl 0))
      (cfg .start (QLbl.sw .s13 .cdup) bs [] (cst (i + 1) (i + 2) 0 0 0 0 0 0 0 0)) := by
  have h1 : RunsTo clProgram (key + 1)
      (cfg .start (QLbl.sw .s16 .nxi) [] bs.reverse (cst i k j sk 0 0 key tag fl 0))
      (cfg .start (QLbl.sw .s16 .nclrT) [] bs.reverse (cst i k j sk 0 0 0 tag fl 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .nxi) (cont := QLbl.sw .s16 .nclrT) (d := Ctr.key) rfl key .start []
      bs.reverse (cst i k j sk 0 0 key tag fl 0) rfl
    rw [cst_key_nil] at h'
    exact h'
  have h2 : RunsTo clProgram (tag + 1)
      (cfg .start (QLbl.sw .s16 .nclrT) [] bs.reverse (cst i k j sk 0 0 0 tag fl 0))
      (cfg .start (QLbl.sw .s16 .nclrJ) [] bs.reverse (cst i k j sk 0 0 0 0 fl 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .nclrT) (cont := QLbl.sw .s16 .nclrJ) (d := Ctr.keyTag) rfl tag .start
      [] bs.reverse (cst i k j sk 0 0 0 tag fl 0) rfl
    rw [cst_keyTag_nil] at h'
    exact h'
  have h3 : RunsTo clProgram (j + 1)
      (cfg .start (QLbl.sw .s16 .nclrJ) [] bs.reverse (cst i k j sk 0 0 0 0 fl 0))
      (cfg .start (QLbl.sw .s16 .nclrF) [] bs.reverse (cst i k 0 sk 0 0 0 0 fl 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .nclrJ) (cont := QLbl.sw .s16 .nclrF) (d := Ctr.cur) rfl j .start []
      bs.reverse (cst i k j sk 0 0 0 0 fl 0) rfl
    rw [cst_cur_nil] at h'
    exact h'
  have h4 : RunsTo clProgram (fl + 1)
      (cfg .start (QLbl.sw .s16 .nclrF) [] bs.reverse (cst i k 0 sk 0 0 0 0 fl 0))
      (cfg .start (QLbl.sw .s16 .nclrS) [] bs.reverse (cst i k 0 sk 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .nclrF) (cont := QLbl.sw .s16 .nclrS) (d := Ctr.flag) rfl fl .start []
      bs.reverse (cst i k 0 sk 0 0 0 0 fl 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  have h5 : RunsTo clProgram (sk + 1)
      (cfg .start (QLbl.sw .s16 .nclrS) [] bs.reverse (cst i k 0 sk 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s16 .nclrX) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .nclrS) (cont := QLbl.sw .s16 .nclrX) (d := Ctr.skip) rfl sk .start []
      bs.reverse (cst i k 0 sk 0 0 0 0 0 0) rfl
    rw [cst_skip_nil] at h'
    exact h'
  have h6 : RunsTo clProgram (k + 1)
      (cfg .start (QLbl.sw .s16 .nclrX) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s16 .niup) [] bs.reverse (cst i 0 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .nclrX) (cont := QLbl.sw .s16 .niup) (d := Ctr.ix2) rfl k .start []
      bs.reverse (cst i k 0 0 0 0 0 0 0 0) rfl
    rw [cst_ix2_nil] at h'
    exact h'
  have h7 : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s16 .niup) [] bs.reverse (cst i 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s16 .ndup) [] bs.reverse (cst (i + 1) 0 0 0 0 0 0 0 0 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s16 .niup) (QLbl.sw .s16 .ndup)
      (d := Ctr.idx) rfl .start [] bs.reverse (cst i 0 0 0 0 0 0 0 0 0)
    rw [cst_idx_val, show (() :: List.replicate i ()) = List.replicate (i + 1) () from
      (List.replicate_succ ..).symm, cst_idx] at h'
    exact RunsTo.one h'
  have h8 : RunsTo clProgram (i + 2)
      (cfg .start (QLbl.sw .s16 .ndup) [] bs.reverse (cst (i + 1) 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s16 .ncp) [] bs.reverse
        (cst 0 (i + 1) 0 0 (i + 1) 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := clProgram)
      (L := QLbl.sw .s16 .ndup) (cont := QLbl.sw .s16 .ncp) (src := Ctr.idx) (d₁ := Ctr.ix2)
      (d₂ := Ctr.bk3) rfl (by decide) (by decide) (by decide) (i + 1) .start [] bs.reverse
      (cst (i + 1) 0 0 0 0 0 0 0 0 0) rfl
    have e1 : cst (i + 1) 0 0 0 0 0 0 0 0 0 Ctr.ix2 = ([] : List Unit) := rfl
    have e2 : cst (i + 1) 0 0 0 0 0 0 0 0 0 Ctr.bk3 = ([] : List Unit) := rfl
    rw [e1, e2, cst_idx_nil, List.append_nil, cst_ix2, cst_bk3] at h'
    rw [show i + 2 = (i + 1) + 1 from by omega]
    exact h'
  have h9 : RunsTo clProgram (i + 2)
      (cfg .start (QLbl.sw .s16 .ncp) [] bs.reverse (cst 0 (i + 1) 0 0 (i + 1) 0 0 0 0 0))
      (cfg .start (QLbl.sw .s16 .nkup) [] bs.reverse
        (cst (i + 1) (i + 1) 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := clProgram)
      (L := QLbl.sw .s16 .ncp) (cont := QLbl.sw .s16 .nkup) (src := Ctr.bk3) (dst := Ctr.idx)
      rfl (by decide) (i + 1) .start [] bs.reverse (cst 0 (i + 1) 0 0 (i + 1) 0 0 0 0 0) rfl
    have e3 : cst 0 (i + 1) 0 0 (i + 1) 0 0 0 0 0 Ctr.idx = ([] : List Unit) := rfl
    rw [e3, List.append_nil, cst_bk3_nil, cst_idx] at h'
    rw [show i + 2 = (i + 1) + 1 from by omega]
    exact h'
  have h10 : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s16 .nkup) [] bs.reverse (cst (i + 1) (i + 1) 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s16 .nrst) [] bs.reverse
        (cst (i + 1) (i + 2) 0 0 0 0 0 0 0 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s16 .nkup) (QLbl.sw .s16 .nrst)
      (d := Ctr.ix2) rfl .start [] bs.reverse (cst (i + 1) (i + 1) 0 0 0 0 0 0 0 0)
    rw [cst_ix2_val, show (() :: List.replicate (i + 1) ()) = List.replicate (i + 2) () from
      (List.replicate_succ ..).symm, cst_ix2] at h'
    exact RunsTo.one h'
  have h11 : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s16 .nrst) [] bs.reverse (cst (i + 1) (i + 2) 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s13 .cdup) bs [] (cst (i + 1) (i + 2) 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s16 .nrst) (cont := QLbl.sw .s13 .cdup) rfl bs.reverse .start []
      (cst (i + 1) (i + 2) 0 0 0 0 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  have c1 := RunsTo.trans h1 h2
  have c2 := RunsTo.trans c1 h3
  have c3 := RunsTo.trans c2 h4
  have c4 := RunsTo.trans c3 h5
  have c5 := RunsTo.trans c4 h6
  have c6 := RunsTo.trans c5 h7
  have c7 := RunsTo.trans c6 h8
  have c8 := RunsTo.trans c7 h9
  have c9 := RunsTo.trans c8 h10
  exact RunsTo.trans c9 h11

/-- **Every pair has been checked**: the pass hands over, with the encoding whole and every
counter it kept dropped. -/
theorem d_over {bs : List Bool} (i k j sk : Nat) (inp o : List Bool)
    (hsplit : o.reverse ++ inp = bs) (hi : i ≤ bs.length) (hk : k ≤ bs.length)
    (hj : j ≤ bs.length) (hsk : sk ≤ bs.length) :
    ∃ (p : Nat), p ≤ 6 * bs.length + 10 ∧
      RunsTo clProgram p (cfg .start (QLbl.sw .s13 .exh) inp o (cst i k j sk 0 0 0 0 0 0))
        (cfg .start (QLbl.lst (.ls' .s17 .states) LPos.l1) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) := by
  have hpark : RunsTo clProgram (inp.length + 1)
      (cfg .start (QLbl.sw .s13 .exh) inp o (cst i k j sk 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s13 .hpark) [] bs.reverse (cst i k j sk 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s13 .exh) (cont := QLbl.sw .s13 .hpark) rfl inp .start o
      (cst i k j sk 0 0 0 0 0 0)
    have hout : inp.reverse ++ o = bs.reverse := by
      rw [← hsplit, List.reverse_append, List.reverse_reverse]
    rw [hout] at h'
    exact h'
  have h1 : RunsTo clProgram (sk + 1)
      (cfg .start (QLbl.sw .s13 .hpark) [] bs.reverse (cst i k j sk 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s13 .hclrJ) [] bs.reverse (cst i k j 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s13 .hpark) (cont := QLbl.sw .s13 .hclrJ) (d := Ctr.skip) rfl sk .start []
      bs.reverse (cst i k j sk 0 0 0 0 0 0) rfl
    rw [cst_skip_nil] at h'
    exact h'
  have h2 : RunsTo clProgram (j + 1)
      (cfg .start (QLbl.sw .s13 .hclrJ) [] bs.reverse (cst i k j 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s13 .hclrX) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s13 .hclrJ) (cont := QLbl.sw .s13 .hclrX) (d := Ctr.cur) rfl j .start []
      bs.reverse (cst i k j 0 0 0 0 0 0 0) rfl
    rw [cst_cur_nil] at h'
    exact h'
  have h3 : RunsTo clProgram (k + 1)
      (cfg .start (QLbl.sw .s13 .hclrX) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s13 .hclrI) [] bs.reverse (cst i 0 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s13 .hclrX) (cont := QLbl.sw .s13 .hclrI) (d := Ctr.ix2) rfl k .start []
      bs.reverse (cst i k 0 0 0 0 0 0 0 0) rfl
    rw [cst_ix2_nil] at h'
    exact h'
  have h4 : RunsTo clProgram (i + 1)
      (cfg .start (QLbl.sw .s13 .hclrI) [] bs.reverse (cst i 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s13 .hrst) [] bs.reverse (cst 0 0 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s13 .hclrI) (cont := QLbl.sw .s13 .hrst) (d := Ctr.idx) rfl i .start []
      bs.reverse (cst i 0 0 0 0 0 0 0 0 0) rfl
    rw [cst_idx_nil] at h'
    exact h'
  have h5 : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s13 .hrst) [] bs.reverse (cst 0 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.lst (.ls' .s17 .states) LPos.l1) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s13 .hrst) (cont := QLbl.lst (.ls' .s17 .states) LPos.l1) rfl bs.reverse .start []
      (cst 0 0 0 0 0 0 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  have hinp : inp.length ≤ bs.length := by
    rw [← hsplit, List.length_append]
    omega
  exact ⟨inp.length + 1 + (sk + 1) + (j + 1) + (k + 1) + (i + 1) + (bs.length + 1), by omega,
    RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hpark h1) h2) h3) h4)
      h5⟩

/-! ## The rounds

A pair of edges is told apart in three tests: the sources, the letters, and then a round per
declared state comparing its membership in the two obligation lists. Each test either moves on
to the next test, or finds the pair distinct and starts the next pair. -/

/-- The configuration a pair starts in. -/
def pcfg (bs : List Bool) (i k : Nat) : TM2.Cfg alph QLbl St :=
  cfg .start (QLbl.sw .s13 .cdup) bs [] (cst i k 0 0 0 0 0 0 0 0)

/-- The configuration a declared-state round starts in. -/
def jcfg (bs : List Bool) (i k j : Nat) : TM2.Cfg alph QLbl St :=
  cfg .start (QLbl.lst (.ls' .s9 .dstates) LPos.l1) bs [] (cst i k j j 0 0 0 0 0 0)

/-- One item is matched exactly when it is the key. -/
theorem countMatches_single (k x : Nat ⊕ Nat) :
    countMatches k [x] = if x = k then 1 else 0 := by
  rw [Work.countMatches, List.filter_cons]
  by_cases hx : x = k
  · simp [hx]
  · simp [hx]

/-- **The round's key and the first edge's scan**: the declared state the index picks out
becomes the key, and the flag comes back counting its occurrences among the **first** edge's
obligations. -/
theorem r_key {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j : Nat) (hile : i ≤ bs.length) (q : Nat ⊕ Nat) (hq : t.1[j]? = some q)
    (e : EdgeTuple) (he : t.2.2.2.1[i]? = some e) :
    ∃ (p : Nat), p ≤ 2 * (bs.length * (2 * bs.length + 3))
        + (bs.length + 1) * (10 * bs.length + 44) + (24 * bs.length + 30) ∧
      RunsTo clProgram p (jcfg bs i k j)
        (cfg .start (QLbl.sw .s10 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e.2.2) 0)) := by
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hqmem : q ∈ t.1 := List.mem_of_getElem? hq
  have hkle : idxOf q ≤ bs.length := hitems (idxOf q) (List.mem_map_of_mem hqmem)
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hasle', hx1L, hc1, hrun1⟩ := a_prefix .s9 i k j j h
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  obtain ⟨j2, c2, inp, hj2, hsp2, hrun2⟩ :=
    a_walk .s9 (QLbl.sw .s10 .park) rfl rfl rfl rfl rfl rfl bs.length i k j t.1 x1 y1
      (c1.reverse ++ []) j q hx1L hc1 hq
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ inp = bs := split_step hinv1 hsp2
  obtain ⟨p3, hp3, hrun3⟩ :=
    b_scan .s10 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
      (tblPair_ok .s10 (Or.inl rfl)) h i k j q hkle i hile
      (b_dup .s10 rfl rfl i k j (idxOf q) (tagOf q) 0 bs []) e he inp
      (c2.reverse ++ (c1.reverse ++ [])) hinv2
  have hmul : t.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hasle
  refine ⟨j1 + j2 + p3, by omega, ?_⟩
  rw [jcfg]
  exact RunsTo.trans (RunsTo.trans hrun1 hrun2) hrun3

/-- **The second edge's scan**, at either of the two site copies the pass uses — which one says
whether the first edge had the state. -/
theorem r_scanK (s : Sweep) (hs : s = .s11 ∨ s = .s12) {bs : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, [])) (i k j : Nat) (hkle : k ≤ bs.length) (q : Nat ⊕ Nat)
    (hkey : idxOf q ≤ bs.length) (e' : EdgeTuple) (he' : t.2.2.2.1[k]? = some e') :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (14 * bs.length + 10)
        + (bs.length + 1) * (10 * bs.length + 44) + (5 * bs.length + 5) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw s .park) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw s .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e'.2.2) 0)) := by
  have hsplit : (bs.reverse).reverse ++ ([] : List Bool) = bs := by simp
  rcases hs with hh | hh <;> rw [hh] <;>
    exact b_scan _ (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
      (tblPair_ok _ (by simp)) h i k j q hkey k hkle
      (d_dupX _ rfl rfl i k j (idxOf q) (tagOf q) 0 bs []) e' he' [] bs.reverse hsplit

/-- An edge's obligation list is no longer than the encoding. -/
theorem eob_len_le {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (e : EdgeTuple) (he : e ∈ t.2.2.2.1) : e.2.2.length ≤ bs.length := by
  have hedge := edge_bits h e he
  have hobslen : 2 * e.2.2.length + 2 ≤ (fQEdge.enc e).length := by
    have h2 : (fQEdge.enc e).length
        = (encStateB e.1).length + ((encNum e.2.1).length
          + ((encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length)) := by
      simp only [show fQEdge.enc = encProd encStateB (encProd encNum (encListB encStateB))
        from rfl, encProd, encListB, List.length_append]
    have h3 : (encNum e.2.2.length).length = 2 * e.2.2.length + 2 :=
      Grammar.length_encNum e.2.2.length
    omega
  omega

/-- **A declared state both edges agree on**: the state index advances. -/
theorem r_obs_agree {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j : Nat) (hile : i ≤ bs.length) (hkle : k ≤ bs.length) (q : Nat ⊕ Nat)
    (hq : t.1[j]? = some q) (e e' : EdgeTuple) (he : t.2.2.2.1[i]? = some e)
    (he' : t.2.2.2.1[k]? = some e') (hmem : (q ∈ e.2.2) ↔ (q ∈ e'.2.2)) :
    ∃ (p : Nat), p ≤ ddRound bs.length ∧
      RunsTo clProgram p (jcfg bs i k j) (jcfg bs i k (j + 1)) := by
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hqmem : q ∈ t.1 := List.mem_of_getElem? hq
  have hkey : idxOf q ≤ bs.length := hitems (idxOf q) (List.mem_map_of_mem hqmem)
  have htag : tagOf q ≤ 1 := by cases q <;> simp [tagOf]
  have hjle : j ≤ bs.length := by
    have hlt : j < t.1.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hq
      simp at hq
    omega
  obtain ⟨p1, hp1, hrun1⟩ := r_key h i k j hile q hq e he
  rw [ddRound]
  by_cases hpos : 0 < countMatches q e.2.2
  · -- the first edge has it, so the second must too
    have hpos' : 0 < countMatches q e'.2.2 :=
      (countMatches_pos_iff q e'.2.2).2 (hmem.1 ((countMatches_pos_iff q e.2.2).1 hpos))
    obtain ⟨c, hc⟩ : ∃ c, countMatches q e.2.2 = c + 1 := ⟨countMatches q e.2.2 - 1, by omega⟩
    have hrvd : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s10 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e.2.2) 0))
        (cfg .start (QLbl.sw .s10 .agr) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) c 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
        (QLbl.sw .s10 .rvd) (QLbl.sw .s10 .agr) (QLbl.sw .s10 .dif) Ctr.flag rfl .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e.2.2) 0)
        (List.replicate c ()) (by rw [cst_flag_val, hc]; exact List.replicate_succ ..)
      rw [cst_flag] at h'
      exact RunsTo.one h'
    have hagr : RunsTo clProgram (c + 1)
        (cfg .start (QLbl.sw .s10 .agr) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) c 0))
        (cfg .start (QLbl.sw .s11 .park) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s10 .agr) (cont := QLbl.sw .s11 .park) (d := Ctr.flag) rfl c .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) c 0) rfl
      rw [cst_flag_nil] at h'
      exact h'
    obtain ⟨p2, hp2, hrun2⟩ := r_scanK .s11 (Or.inl rfl) h i k j hkle q hkey e' he'
    obtain ⟨c', hc'⟩ : ∃ c', countMatches q e'.2.2 = c' + 1 := ⟨countMatches q e'.2.2 - 1, by omega⟩
    have hrvd2 : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s11 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e'.2.2) 0))
        (cfg .start (QLbl.sw .s11 .agr) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) c' 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
        (QLbl.sw .s11 .rvd) (QLbl.sw .s11 .agr) (QLbl.sw .s11 .dif) Ctr.flag rfl .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e'.2.2) 0)
        (List.replicate c' ()) (by rw [cst_flag_val, hc']; exact List.replicate_succ ..)
      rw [cst_flag] at h'
      exact RunsTo.one h'
    have hagr2 : RunsTo clProgram (c' + 1)
        (cfg .start (QLbl.sw .s11 .agr) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) c' 0))
        (cfg .start (QLbl.sw .s11 .clrK) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s11 .agr) (cont := QLbl.sw .s11 .clrK) (d := Ctr.flag) rfl c' .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) c' 0) rfl
      rw [cst_flag_nil] at h'
      exact h'
    have hclrK : RunsTo clProgram (idxOf q + 1)
        (cfg .start (QLbl.sw .s11 .clrK) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s11 .clrKT) [] bs.reverse
          (cst i k j 0 0 0 0 (tagOf q) 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s11 .clrK) (cont := QLbl.sw .s11 .clrKT) (d := Ctr.key) rfl (idxOf q)
        .start [] bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
      rw [cst_key_nil] at h'
      exact h'
    have hclrT : RunsTo clProgram (tagOf q + 1)
        (cfg .start (QLbl.sw .s11 .clrKT) [] bs.reverse (cst i k j 0 0 0 0 (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s9 .jup) [] bs.reverse (cst i k j 0 0 0 0 0 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s11 .clrKT) (cont := QLbl.sw .s9 .jup) (d := Ctr.keyTag) rfl (tagOf q)
        .start [] bs.reverse (cst i k j 0 0 0 0 (tagOf q) 0 0) rfl
      rw [cst_keyTag_nil] at h'
      exact h'
    have hcle : countMatches q e.2.2 ≤ bs.length := by
      have h1 : countMatches q e.2.2 ≤ e.2.2.length := by
        rw [Work.countMatches]
        exact List.length_filter_le ..
      have h2 := eob_len_le h e (List.mem_of_getElem? he)
      omega
    have hcle' : countMatches q e'.2.2 ≤ bs.length := by
      have h1 : countMatches q e'.2.2 ≤ e'.2.2.length := by
        rw [Work.countMatches]
        exact List.length_filter_le ..
      have h2 := eob_len_le h e' (List.mem_of_getElem? he')
      omega
    refine ⟨p1 + 1 + (c + 1) + p2 + 1 + (c' + 1) + (idxOf q + 1) + (tagOf q + 1)
      + (1 + (bs.length + 1) + (j + 2) + (j + 2)), by omega, ?_⟩
    have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      (RunsTo.trans (RunsTo.trans (RunsTo.trans hrun1 hrvd) hagr) hrun2) hrvd2) hagr2) hclrK)
        hclrT) (d_advJ bs i k j)
    rw [jcfg]
    exact hchain
  · -- neither edge has it
    have hzero : countMatches q e.2.2 = 0 := by omega
    have hzero' : countMatches q e'.2.2 = 0 := by
      by_contra hc
      exact hpos ((countMatches_pos_iff q e.2.2).2 (hmem.2 ((countMatches_pos_iff q e'.2.2).1
        (by omega))))
    have hrvd : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s10 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s10 .dif) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) :=
      RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
        (QLbl.sw .s10 .rvd) (QLbl.sw .s10 .agr) (QLbl.sw .s10 .dif) Ctr.flag rfl .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0) rfl)
    have hdif : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s10 .dif) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s12 .park) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s10 .dif) (cont := QLbl.sw .s12 .park) (d := Ctr.flag) rfl 0 .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
      rw [cst_flag_nil] at h'
      exact h'
    obtain ⟨p2, hp2, hrun2⟩ := r_scanK .s12 (Or.inr rfl) h i k j hkle q hkey e' he'
    rw [hzero'] at hrun2
    have hrvd2 : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s12 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s12 .agr) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) :=
      RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
        (QLbl.sw .s12 .rvd) (QLbl.sw .s12 .dif) (QLbl.sw .s12 .agr) Ctr.flag rfl .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0) rfl)
    have hclrK : RunsTo clProgram (idxOf q + 1)
        (cfg .start (QLbl.sw .s12 .agr) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s12 .clrKT) [] bs.reverse
          (cst i k j 0 0 0 0 (tagOf q) 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s12 .agr) (cont := QLbl.sw .s12 .clrKT) (d := Ctr.key) rfl (idxOf q)
        .start [] bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
      rw [cst_key_nil] at h'
      exact h'
    have hclrT : RunsTo clProgram (tagOf q + 1)
        (cfg .start (QLbl.sw .s12 .clrKT) [] bs.reverse (cst i k j 0 0 0 0 (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s9 .jup) [] bs.reverse (cst i k j 0 0 0 0 0 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s12 .clrKT) (cont := QLbl.sw .s9 .jup) (d := Ctr.keyTag) rfl (tagOf q)
        .start [] bs.reverse (cst i k j 0 0 0 0 (tagOf q) 0 0) rfl
      rw [cst_keyTag_nil] at h'
      exact h'
    rw [hzero] at hrun1
    refine ⟨p1 + 1 + 1 + p2 + 1 + (idxOf q + 1) + (tagOf q + 1)
      + (1 + (bs.length + 1) + (j + 2) + (j + 2)), by omega, ?_⟩
    have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      (RunsTo.trans (RunsTo.trans hrun1 hrvd) hdif) hrun2) hrvd2) hclrK) hclrT)
        (d_advJ bs i k j)
    rw [jcfg]
    exact hchain

/-- **A declared state that is an obligation of one edge and not the other**: the pair is told
apart, and the next pair starts. -/
theorem r_obs_diff {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j : Nat) (hile : i ≤ bs.length) (hkle : k ≤ bs.length) (q : Nat ⊕ Nat)
    (hq : t.1[j]? = some q) (e e' : EdgeTuple) (he : t.2.2.2.1[i]? = some e)
    (he' : t.2.2.2.1[k]? = some e') (hmem : ¬ ((q ∈ e.2.2) ↔ (q ∈ e'.2.2))) :
    ∃ (p : Nat), p ≤ ddRound bs.length ∧
      RunsTo clProgram p (jcfg bs i k j) (pcfg bs i (k + 1)) := by
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hqmem : q ∈ t.1 := List.mem_of_getElem? hq
  have hkey : idxOf q ≤ bs.length := hitems (idxOf q) (List.mem_map_of_mem hqmem)
  have htag : tagOf q ≤ 1 := by cases q <;> simp [tagOf]
  have hjle : j ≤ bs.length := by
    have hlt : j < t.1.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hq
      simp at hq
    omega
  have hcle : countMatches q e.2.2 ≤ bs.length := by
    have h1 : countMatches q e.2.2 ≤ e.2.2.length := by
      rw [Work.countMatches]
      exact List.length_filter_le ..
    have h2 := eob_len_le h e (List.mem_of_getElem? he)
    omega
  have hcle' : countMatches q e'.2.2 ≤ bs.length := by
    have h1 : countMatches q e'.2.2 ≤ e'.2.2.length := by
      rw [Work.countMatches]
      exact List.length_filter_le ..
    have h2 := eob_len_le h e' (List.mem_of_getElem? he')
    omega
  obtain ⟨p1, hp1, hrun1⟩ := r_key h i k j hile q hq e he
  rw [ddRound]
  by_cases hpos : 0 < countMatches q e.2.2
  · -- the first edge has it, the second does not
    have hzero' : countMatches q e'.2.2 = 0 := by
      by_contra hc
      exact hmem ⟨fun _ => (countMatches_pos_iff q e'.2.2).1 (by omega),
        fun _ => (countMatches_pos_iff q e.2.2).1 hpos⟩
    obtain ⟨c, hc⟩ : ∃ c, countMatches q e.2.2 = c + 1 := ⟨countMatches q e.2.2 - 1, by omega⟩
    have hrvd : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s10 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e.2.2) 0))
        (cfg .start (QLbl.sw .s10 .agr) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) c 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
        (QLbl.sw .s10 .rvd) (QLbl.sw .s10 .agr) (QLbl.sw .s10 .dif) Ctr.flag rfl .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e.2.2) 0)
        (List.replicate c ()) (by rw [cst_flag_val, hc]; exact List.replicate_succ ..)
      rw [cst_flag] at h'
      exact RunsTo.one h'
    have hagr : RunsTo clProgram (c + 1)
        (cfg .start (QLbl.sw .s10 .agr) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) c 0))
        (cfg .start (QLbl.sw .s11 .park) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s10 .agr) (cont := QLbl.sw .s11 .park) (d := Ctr.flag) rfl c .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) c 0) rfl
      rw [cst_flag_nil] at h'
      exact h'
    obtain ⟨p2, hp2, hrun2⟩ := r_scanK .s11 (Or.inl rfl) h i k j hkle q hkey e' he'
    rw [hzero'] at hrun2
    have hrvd2 : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s11 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s11 .dif) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) :=
      RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
        (QLbl.sw .s11 .rvd) (QLbl.sw .s11 .agr) (QLbl.sw .s11 .dif) Ctr.flag rfl .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0) rfl)
    have hdif : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s11 .dif) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s16 .padv) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s11 .dif) (cont := QLbl.sw .s16 .padv) (d := Ctr.flag) rfl 0 .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
      rw [cst_flag_nil] at h'
      exact h'
    refine ⟨p1 + 1 + (c + 1) + p2 + 1 + 1
      + (idxOf q + 1 + (tagOf q + 1) + (j + 1) + 1 + (bs.length + 1)), by omega, ?_⟩
    have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      (RunsTo.trans hrun1 hrvd) hagr) hrun2) hrvd2) hdif)
        (d_advPair bs i k j (idxOf q) (tagOf q))
    rw [jcfg, pcfg]
    exact hchain
  · -- the second edge has it, the first does not
    have hzero : countMatches q e.2.2 = 0 := by omega
    have hpos' : 0 < countMatches q e'.2.2 := by
      by_contra hc
      exact hmem ⟨fun hx => absurd ((countMatches_pos_iff q e.2.2).2 hx) (by omega),
        fun hx => absurd ((countMatches_pos_iff q e'.2.2).2 hx) (by omega)⟩
    rw [hzero] at hrun1
    have hrvd : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s10 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s10 .dif) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) :=
      RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
        (QLbl.sw .s10 .rvd) (QLbl.sw .s10 .agr) (QLbl.sw .s10 .dif) Ctr.flag rfl .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0) rfl)
    have hdif0 : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s10 .dif) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0))
        (cfg .start (QLbl.sw .s12 .park) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s10 .dif) (cont := QLbl.sw .s12 .park) (d := Ctr.flag) rfl 0 .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
      rw [cst_flag_nil] at h'
      exact h'
    obtain ⟨p2, hp2, hrun2⟩ := r_scanK .s12 (Or.inr rfl) h i k j hkle q hkey e' he'
    obtain ⟨c', hc'⟩ : ∃ c', countMatches q e'.2.2 = c' + 1 :=
      ⟨countMatches q e'.2.2 - 1, by omega⟩
    have hrvd2 : RunsTo clProgram 1
        (cfg .start (QLbl.sw .s12 .rvd) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e'.2.2) 0))
        (cfg .start (QLbl.sw .s12 .dif) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) c' 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
        (QLbl.sw .s12 .rvd) (QLbl.sw .s12 .dif) (QLbl.sw .s12 .agr) Ctr.flag rfl .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) (countMatches q e'.2.2) 0)
        (List.replicate c' ()) (by rw [cst_flag_val, hc']; exact List.replicate_succ ..)
      rw [cst_flag] at h'
      exact RunsTo.one h'
    have hdif : RunsTo clProgram (c' + 1)
        (cfg .start (QLbl.sw .s12 .dif) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) c' 0))
        (cfg .start (QLbl.sw .s16 .padv) [] bs.reverse
          (cst i k j 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
      have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
        (L := QLbl.sw .s12 .dif) (cont := QLbl.sw .s16 .padv) (d := Ctr.flag) rfl c' .start []
        bs.reverse (cst i k j 0 0 0 (idxOf q) (tagOf q) c' 0) rfl
      rw [cst_flag_nil] at h'
      exact h'
    refine ⟨p1 + 1 + 1 + p2 + 1 + (c' + 1)
      + (idxOf q + 1 + (tagOf q + 1) + (j + 1) + 1 + (bs.length + 1)), by omega, ?_⟩
    have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      (RunsTo.trans hrun1 hrvd) hdif0) hrun2) hrvd2) hdif)
        (d_advPair bs i k j (idxOf q) (tagOf q))
    rw [jcfg, pcfg]
    exact hchain

/-- The declared-state rounds begin: the encoding comes back and the countdown is clear. -/
theorem d_jEnter (bs : List Bool) (i k : Nat) :
    RunsTo clProgram (bs.length + 1 + 1 + 1)
      (cfg .start (QLbl.sw .s9 .rstA) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0))
      (jcfg bs i k 0) := by
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s9 .rstA) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s9 .dupI) bs [] (cst i k 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s9 .rstA) (cont := QLbl.sw .s9 .dupI) rfl bs.reverse .start []
      (cst i k 0 0 0 0 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  have hdup : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s9 .dupI) bs [] (cst i k 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s9 .cpI) bs [] (cst i k 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := clProgram)
      (L := QLbl.sw .s9 .dupI) (cont := QLbl.sw .s9 .cpI) (src := Ctr.cur) (d₁ := Ctr.skip)
      (d₂ := Ctr.bk3) rfl (by decide) (by decide) (by decide) 0 .start bs []
      (cst i k 0 0 0 0 0 0 0 0) rfl
    have e1 : cst i k 0 0 0 0 0 0 0 0 Ctr.skip = ([] : List Unit) := rfl
    have e2 : cst i k 0 0 0 0 0 0 0 0 Ctr.bk3 = ([] : List Unit) := rfl
    rw [e1, e2, cst_cur_nil, List.append_nil, cst_skip, cst_bk3] at h'
    simpa using h'
  have hcp : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s9 .cpI) bs [] (cst i k 0 0 0 0 0 0 0 0)) (jcfg bs i k 0) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := clProgram)
      (L := QLbl.sw .s9 .cpI) (cont := QLbl.lst (.ls' .s9 .dstates) LPos.l1) (src := Ctr.bk3)
      (dst := Ctr.cur) rfl (by decide) 0 .start bs [] (cst i k 0 0 0 0 0 0 0 0) rfl
    have e3 : cst i k 0 0 0 0 0 0 0 0 Ctr.cur = ([] : List Unit) := rfl
    rw [e3, List.append_nil, cst_bk3_nil, cst_cur] at h'
    rw [jcfg]
    simpa using h'
  exact RunsTo.trans (RunsTo.trans hrst hdup) hcp

/-- **The sources agree**: the letter test runs next. -/
theorem r_src_same {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k : Nat) (hile : i ≤ bs.length) (hkle : k ≤ bs.length) (e e' : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (he' : t.2.2.2.1[k]? = some e') (hsrc : e.1 = e'.1) :
    ∃ (p : Nat), p ≤ ddRound bs.length ∧
      RunsTo clProgram p (pcfg bs i k)
        (cfg .start (QLbl.sw .s15 .cdup) bs [] (cst i k 0 0 0 0 0 0 0 0)) := by
  have hedge := edge_bits h e (List.mem_of_getElem? he)
  have hsrcle : 2 * idxOf e.1 + 4 ≤ bs.length := by
    have h2 := esrc_bits e
    omega
  have htag : tagOf e.1 ≤ 1 := by cases e.1 <;> simp [tagOf]
  obtain ⟨p1, hp1, hrun1⟩ := d_srcTally h i k 0 hile e he
  obtain ⟨p2, hp2, hrun2⟩ := d_srcCmp h i k 0 e.1 (by omega) hkle e' he'
  have hone : countMatches e.1 [e'.1] = 1 := by
    rw [countMatches_single, ← hsrc]
    simp
  rw [hone] at hrun2
  have hrvd : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s14 .rvd) [] bs.reverse
        (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 1 0))
      (cfg .start (QLbl.sw .s14 .agr) [] bs.reverse
        (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s14 .rvd) (QLbl.sw .s14 .agr) (QLbl.sw .s14 .dif) Ctr.flag rfl .start []
      bs.reverse (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 1 0) [] rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, cst_flag] at h'
    exact RunsTo.one h'
  have hagr : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s14 .agr) [] bs.reverse
        (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0))
      (cfg .start (QLbl.sw .s14 .clrK) [] bs.reverse
        (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s14 .agr) (cont := QLbl.sw .s14 .clrK) (d := Ctr.flag) rfl 0 .start []
      bs.reverse (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  have hclrK : RunsTo clProgram (idxOf e.1 + 1)
      (cfg .start (QLbl.sw .s14 .clrK) [] bs.reverse
        (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0))
      (cfg .start (QLbl.sw .s14 .clrKT) [] bs.reverse
        (cst i k 0 0 0 0 0 (tagOf e.1) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s14 .clrK) (cont := QLbl.sw .s14 .clrKT) (d := Ctr.key) rfl (idxOf e.1)
      .start [] bs.reverse (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0) rfl
    rw [cst_key_nil] at h'
    exact h'
  have hclrT : RunsTo clProgram (tagOf e.1 + 1)
      (cfg .start (QLbl.sw .s14 .clrKT) [] bs.reverse (cst i k 0 0 0 0 0 (tagOf e.1) 0 0))
      (cfg .start (QLbl.sw .s14 .rstA) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s14 .clrKT) (cont := QLbl.sw .s14 .rstA) (d := Ctr.keyTag) rfl
      (tagOf e.1) .start [] bs.reverse (cst i k 0 0 0 0 0 (tagOf e.1) 0 0) rfl
    rw [cst_keyTag_nil] at h'
    exact h'
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s14 .rstA) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s15 .cdup) bs [] (cst i k 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s14 .rstA) (cont := QLbl.sw .s15 .cdup) rfl bs.reverse .start []
      (cst i k 0 0 0 0 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  rw [ddRound]
  refine ⟨p1 + p2 + 1 + 1 + (idxOf e.1 + 1) + (tagOf e.1 + 1) + (bs.length + 1), by omega, ?_⟩
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans hrun1 hrun2) hrvd) hagr) hclrK) hclrT) hrst
  rw [pcfg]
  exact hchain

/-- **The sources differ**: the pair is told apart at once. -/
theorem r_src_diff {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k : Nat) (hile : i ≤ bs.length) (hkle : k ≤ bs.length) (e e' : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (he' : t.2.2.2.1[k]? = some e') (hsrc : e.1 ≠ e'.1) :
    ∃ (p : Nat), p ≤ ddRound bs.length ∧
      RunsTo clProgram p (pcfg bs i k) (pcfg bs i (k + 1)) := by
  have hedge := edge_bits h e (List.mem_of_getElem? he)
  have hsrcle : 2 * idxOf e.1 + 4 ≤ bs.length := by
    have h2 := esrc_bits e
    omega
  have htag : tagOf e.1 ≤ 1 := by cases e.1 <;> simp [tagOf]
  obtain ⟨p1, hp1, hrun1⟩ := d_srcTally h i k 0 hile e he
  obtain ⟨p2, hp2, hrun2⟩ := d_srcCmp h i k 0 e.1 (by omega) hkle e' he'
  have hzero : countMatches e.1 [e'.1] = 0 := by
    rw [countMatches_single]
    simp [Ne.symm hsrc]
  rw [hzero] at hrun2
  have hrvd : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s14 .rvd) [] bs.reverse
        (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0))
      (cfg .start (QLbl.sw .s14 .dif) [] bs.reverse
        (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s14 .rvd) (QLbl.sw .s14 .agr) (QLbl.sw .s14 .dif) Ctr.flag rfl .start []
      bs.reverse (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0) rfl)
  have hdif : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s14 .dif) [] bs.reverse
        (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0))
      (cfg .start (QLbl.sw .s16 .padv) [] bs.reverse
        (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s14 .dif) (cont := QLbl.sw .s16 .padv) (d := Ctr.flag) rfl 0 .start []
      bs.reverse (cst i k 0 0 0 0 (idxOf e.1) (tagOf e.1) 0 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  rw [ddRound]
  refine ⟨p1 + p2 + 1 + 1
    + (idxOf e.1 + 1 + (tagOf e.1 + 1) + (0 + 1) + 1 + (bs.length + 1)), by omega, ?_⟩
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hrun1 hrun2) hrvd)
    hdif) (d_advPair bs i k 0 (idxOf e.1) (tagOf e.1))
  rw [pcfg, pcfg]
  exact hchain

/-- **The letters agree**: the declared-state rounds run next. -/
theorem r_let_same {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k : Nat) (hile : i ≤ bs.length) (hkle : k ≤ bs.length) (e e' : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (he' : t.2.2.2.1[k]? = some e') (hlet : e.2.1 = e'.2.1) :
    ∃ (p : Nat), p ≤ ddRound bs.length ∧
      RunsTo clProgram p (cfg .start (QLbl.sw .s15 .cdup) bs [] (cst i k 0 0 0 0 0 0 0 0))
        (jcfg bs i k 0) := by
  have hedge := edge_bits h e (List.mem_of_getElem? he)
  have hletle : 2 * e.2.1 + 2 ≤ bs.length := by
    have h2 := elet_bits e
    omega
  obtain ⟨p1, hp1, hrun1⟩ := d_letTally h i k 0 hile e he
  obtain ⟨p2, hp2, hrun2⟩ := d_letCmp h i k 0 e.2.1 (by omega) hkle e' he'
  have hone : (if e'.2.1 = e.2.1 then 1 else 0) = 1 := by rw [← hlet]; simp
  rw [hone] at hrun2
  have hrvd : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s16 .rvd) [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 1 0))
      (cfg .start (QLbl.sw .s16 .agr) [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s16 .rvd) (QLbl.sw .s16 .agr) (QLbl.sw .s16 .dif) Ctr.flag rfl .start []
      bs.reverse (cst i k 0 0 0 0 e.2.1 0 1 0) [] rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, cst_flag] at h'
    exact RunsTo.one h'
  have hagr : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s16 .agr) [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0))
      (cfg .start (QLbl.sw .s16 .clrK) [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .agr) (cont := QLbl.sw .s16 .clrK) (d := Ctr.flag) rfl 0 .start []
      bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  have hclrK : RunsTo clProgram (e.2.1 + 1)
      (cfg .start (QLbl.sw .s16 .clrK) [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0))
      (cfg .start (QLbl.sw .s16 .clrKT) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .clrK) (cont := QLbl.sw .s16 .clrKT) (d := Ctr.key) rfl e.2.1 .start
      [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0) rfl
    rw [cst_key_nil] at h'
    exact h'
  have hclrT : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s16 .clrKT) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s9 .rstA) [] bs.reverse (cst i k 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .clrKT) (cont := QLbl.sw .s9 .rstA) (d := Ctr.keyTag) rfl 0 .start []
      bs.reverse (cst i k 0 0 0 0 0 0 0 0) rfl
    rw [cst_keyTag_nil] at h'
    exact h'
  rw [ddRound]
  refine ⟨p1 + p2 + 1 + 1 + (e.2.1 + 1) + 1 + (bs.length + 1 + 1 + 1), by omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    hrun1 hrun2) hrvd) hagr) hclrK) hclrT) (d_jEnter bs i k)

/-- **The letters differ**: the pair is told apart. -/
theorem r_let_diff {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k : Nat) (hile : i ≤ bs.length) (hkle : k ≤ bs.length) (e e' : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (he' : t.2.2.2.1[k]? = some e') (hlet : e.2.1 ≠ e'.2.1) :
    ∃ (p : Nat), p ≤ ddRound bs.length ∧
      RunsTo clProgram p (cfg .start (QLbl.sw .s15 .cdup) bs [] (cst i k 0 0 0 0 0 0 0 0))
        (pcfg bs i (k + 1)) := by
  have hedge := edge_bits h e (List.mem_of_getElem? he)
  have hletle : 2 * e.2.1 + 2 ≤ bs.length := by
    have h2 := elet_bits e
    omega
  obtain ⟨p1, hp1, hrun1⟩ := d_letTally h i k 0 hile e he
  obtain ⟨p2, hp2, hrun2⟩ := d_letCmp h i k 0 e.2.1 (by omega) hkle e' he'
  have hzero : (if e'.2.1 = e.2.1 then 1 else 0) = 0 := by simp [Ne.symm hlet]
  rw [hzero] at hrun2
  have hrvd : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s16 .rvd) [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0))
      (cfg .start (QLbl.sw .s16 .dif) [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s16 .rvd) (QLbl.sw .s16 .agr) (QLbl.sw .s16 .dif) Ctr.flag rfl .start []
      bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0) rfl)
  have hdif : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s16 .dif) [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0))
      (cfg .start (QLbl.sw .s16 .padv) [] bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s16 .dif) (cont := QLbl.sw .s16 .padv) (d := Ctr.flag) rfl 0 .start []
      bs.reverse (cst i k 0 0 0 0 e.2.1 0 0 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  rw [ddRound]
  refine ⟨p1 + p2 + 1 + 1 + (e.2.1 + 1 + (0 + 1) + (0 + 1) + 1 + (bs.length + 1)),
    by omega, ?_⟩
  have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hrun1 hrun2) hrvd)
    hdif) (d_advPair bs i k 0 e.2.1 0)
  rw [pcfg]
  exact hchain

/-- Rejecting where the declared states run out with every test passed: the two edges are the
same edge. -/
theorem d_reject (inp o : List Bool) (cs : Ctr → List Unit) :
    ∃ (c : TM2.Cfg alph QLbl St), RunsTo clProgram 1
      (cfg .start (QLbl.sw .s9 .efin) inp o cs) c ∧ Halted clProgram c ∧
      accepts c = false := by
  refine ⟨hlt .start inp o cs, RunsTo.one (step_halt (QLbl.sw .s9 .efin) rfl .start inp o cs),
    Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_⟩
  rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]
  simp

/-- **Every declared state agreed**: the two edges are equal, and the pass rejects. -/
theorem r_dup {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k j : Nat) (hj : j = t.1.length) :
    ∃ (p : Nat) (c : TM2.Cfg alph QLbl St), p ≤ ddRound bs.length ∧
      RunsTo clProgram p (jcfg bs i k j) c ∧ Halted clProgram c ∧ accepts c = false := by
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hasle, hx1L, hc1, hrun1⟩ := a_prefix .s9 i k j j h
  obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ :=
    a_exh .s9 rfl bs.length i k j t.1 x1 y1 (c1.reverse ++ []) 0 hx1L hc1
  rw [show 0 + t.1.length = j from by omega] at hrun2
  obtain ⟨cfin, hcfin, hhalt, hacc⟩ :=
    d_reject y1 (c2.reverse ++ (c1.reverse ++ [])) (cst i k j 0 0 0 0 0 0 0)
  have hmul : t.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hasle
  rw [ddRound]
  refine ⟨j1 + j2 + 1, cfin, by omega, ?_, hhalt, hacc⟩
  rw [jcfg]
  exact RunsTo.trans (RunsTo.trans hrun1 hrun2) hcfin

/-- **The second edge index ran past the edges**: the first index advances, and the second
starts one past it. -/
theorem r_kover {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k : Nat) (hile : i ≤ bs.length) (hkle : k ≤ bs.length)
    (hover : t.2.2.2.1.length ≤ k) (e : EdgeTuple) (he : t.2.2.2.1[i]? = some e) :
    ∃ (p : Nat), p ≤ ddRound bs.length ∧
      RunsTo clProgram p (pcfg bs i k) (pcfg bs (i + 1) (i + 2)) := by
  have hedge := edge_bits h e (List.mem_of_getElem? he)
  have hsrcle : 2 * idxOf e.1 + 4 ≤ bs.length := by
    have h2 := esrc_bits e
    omega
  have htag : tagOf e.1 ≤ 1 := by cases e.1 <;> simp [tagOf]
  have hesle := edges_len_le h
  obtain ⟨p1, hp1, hrun1⟩ := d_srcTally h i k 0 hile e he
  obtain ⟨p2, hp2, hrun2⟩ := d_cmpOver h i k 0 (idxOf e.1) (tagOf e.1) hover hkle
  rw [ddRound]
  refine ⟨p1 + p2 + (idxOf e.1 + 1 + (tagOf e.1 + 1) + (0 + 1) + (0 + 1)
    + (k - t.2.2.2.1.length + 1) + (k + 1) + 1 + (i + 2) + (i + 2) + 1 + (bs.length + 1)),
    by omega, ?_⟩
  have hchain := RunsTo.trans (RunsTo.trans hrun1 hrun2)
    (d_nextI bs i k 0 (k - t.2.2.2.1.length) (idxOf e.1) (tagOf e.1) 0)
  rw [pcfg, pcfg]
  exact hchain

/-- **The first edge index ran past the edges**: every pair has been checked, and the pass
hands over. -/
theorem r_iover {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i k : Nat) (hile : i ≤ bs.length) (hkle : k ≤ bs.length)
    (hover : t.2.2.2.1.length ≤ i) :
    ∃ (p : Nat), p ≤ ddRound bs.length ∧
      RunsTo clProgram p (pcfg bs i k)
        (cfg .start (QLbl.lst (.ls' .s17 .states) LPos.l1) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) := by
  obtain ⟨p1, inp, o, hp1, hinv, hrun1⟩ := d_tallyOver h i k 0 hover hile
  obtain ⟨p2, hp2, hrun2⟩ :=
    d_over i k 0 (i - t.2.2.2.1.length) inp o hinv hile hkle (by omega) (by omega)
  rw [ddRound]
  refine ⟨p1 + p2, by omega, ?_⟩
  rw [pcfg]
  exact RunsTo.trans hrun1 hrun2

/-! ## What the pass has left to check

The round state is a pair of edge indices and, inside a pair, a declared-state index. `restP`
is what remains from the start of a pair; `restJ` is what remains once that pair's sources and
letters have agreed. -/

/-- **What remains from the start of the pair `(i, k)`**: this first edge against every second
edge from `k` on, and then every later pair. -/
def restP (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i k : Nat) : Bool :=
  (match es[i]? with
    | none => true
    | some e => (es.drop k).all fun e' => tuplePairDiff S e e') &&
  decide ((es.drop (i + 1)).Pairwise fun a b => tuplePairDiff S a b = true)

/-- **What remains once the pair's sources and letters have agreed**: some declared state from
`j` on must tell them apart, and then every later pair. -/
def restJ (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i k j : Nat) : Bool :=
  (match es[i]?, es[k]? with
    | some e, some e' => (S.drop j).any fun q => decide (q ∈ e.2.2) != decide (q ∈ e'.2.2)
    | _, _ => true) && restP S es i (k + 1)

/-- Dropping one more element peels the next one off an `all`. -/
theorem all_drop_succ' {α : Type} (as : List α) (f : α → Bool) (i : Nat) (a : α)
    (ha : as[i]? = some a) : (as.drop i).all f = (f a && (as.drop (i + 1)).all f) := by
  have hlt : i < as.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at ha
    simp at ha
  have hget : as[i] = a := by
    have h' := List.getElem?_eq_getElem hlt
    rw [h'] at ha
    simpa using ha
  rw [List.drop_eq_getElem_cons hlt, hget, List.all_cons]

/-- And off an `any`. -/
theorem any_drop_succ {α : Type} (as : List α) (f : α → Bool) (i : Nat) (a : α)
    (ha : as[i]? = some a) : (as.drop i).any f = (f a || (as.drop (i + 1)).any f) := by
  have hlt : i < as.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at ha
    simp at ha
  have hget : as[i] = a := by
    have h' := List.getElem?_eq_getElem hlt
    rw [h'] at ha
    simpa using ha
  rw [List.drop_eq_getElem_cons hlt, hget, List.any_cons]

/-- At the start, what remains is the clause. -/
theorem restP_start (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) :
    restP S es 0 1 = decide (es.Pairwise fun a b => tuplePairDiff S a b = true) := by
  cases es with
  | nil => simp [restP]
  | cons e rest =>
    simp only [restP, List.getElem?_cons_zero, List.drop_succ_cons, List.drop_zero,
      List.pairwise_cons]
    rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
      List.all_eq_true]

/-- A pair that is told apart: what remains is the next pair. -/
theorem restP_kstep {S : List (Nat ⊕ Nat)} {es : List EdgeTuple} {i k : Nat} {e e' : EdgeTuple}
    (he : es[i]? = some e) (hk : es[k]? = some e') (hd : tuplePairDiff S e e' = true) :
    restP S es i k = restP S es i (k + 1) := by
  simp only [restP, he, all_drop_succ' es _ k e' hk, hd, Bool.true_and]

/-- A pair that is not told apart: nothing remains to save it. -/
theorem restP_kfail {S : List (Nat ⊕ Nat)} {es : List EdgeTuple} {i k : Nat} {e e' : EdgeTuple}
    (he : es[i]? = some e) (hk : es[k]? = some e') (hd : tuplePairDiff S e e' = false) :
    restP S es i k = false := by
  simp only [restP, he, all_drop_succ' es _ k e' hk, hd]
  simp

/-- The second index ran past the edges: what remains is the next first edge. -/
theorem restP_kover {S : List (Nat ⊕ Nat)} {es : List EdgeTuple} {i k : Nat}
    (hover : es.length ≤ k) : restP S es i k = restP S es (i + 1) (i + 2) := by
  have hdrop : es.drop k = [] := List.drop_eq_nil_of_le hover
  cases hget : es[i + 1]? with
  | none =>
    have hlen : es.length ≤ i + 1 := by
      rw [List.getElem?_eq_none_iff] at hget
      exact hget
    have hdrop2 : es.drop (i + 1) = [] := List.drop_eq_nil_of_le hlen
    have hdrop3 : es.drop (i + 1 + 1) = [] := List.drop_eq_nil_of_le (by omega)
    cases hget2 : es[i]? <;> simp [restP, hdrop, hdrop2, hdrop3, hget, hget2]
  | some e2 =>
    have hlt : i + 1 < es.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hget
      simp at hget
    have hgg : es[i + 1] = e2 := by
      have h' := List.getElem?_eq_getElem hlt
      rw [h'] at hget
      simpa using hget
    have hd : es.drop (i + 1) = e2 :: es.drop (i + 1 + 1) := by
      rw [List.drop_eq_getElem_cons hlt, hgg]
    cases hget2 : es[i]? <;>
      simp only [restP, hdrop, hd, hget, hget2, List.pairwise_cons, List.all_nil,
        Bool.true_and, show i + 2 = i + 1 + 1 from rfl] <;>
      rw [Bool.eq_iff_iff, Bool.and_eq_true, decide_eq_true_eq, decide_eq_true_eq,
        List.all_eq_true]

/-- The first index ran past the edges: nothing remains. -/
theorem restP_iover {S : List (Nat ⊕ Nat)} {es : List EdgeTuple} {i k : Nat}
    (hover : es.length ≤ i) : restP S es i k = true := by
  have hget : es[i]? = none := List.getElem?_eq_none hover
  have hdrop : es.drop (i + 1) = [] := List.drop_eq_nil_of_le (by omega)
  simp [restP, hget, hdrop]

/-- The pair's sources and letters agree: what remains is its declared-state rounds. -/
theorem restP_toJ {S : List (Nat ⊕ Nat)} {es : List EdgeTuple} {i k : Nat} {e e' : EdgeTuple}
    (he : es[i]? = some e) (hk : es[k]? = some e') (hsrc : e.1 = e'.1) (hlet : e.2.1 = e'.2.1) :
    restP S es i k = restJ S es i k 0 := by
  have hpd : tuplePairDiff S e e'
      = (S.any fun q => decide (q ∈ e.2.2) != decide (q ∈ e'.2.2)) := by
    rw [tuplePairDiff, hsrc, hlet]
    simp
  simp only [restP, restJ, he, hk, all_drop_succ' es _ k e' hk, hpd, List.drop_zero,
    Bool.and_assoc]

/-- A declared state the two edges agree on: the state index advances. -/
theorem restJ_jstep {S : List (Nat ⊕ Nat)} {es : List EdgeTuple} {i k j : Nat} {q : Nat ⊕ Nat}
    {e e' : EdgeTuple} (he : es[i]? = some e) (hk : es[k]? = some e') (hq : S[j]? = some q)
    (hagree : decide (q ∈ e.2.2) = decide (q ∈ e'.2.2)) :
    restJ S es i k j = restJ S es i k (j + 1) := by
  have h1 : (decide (q ∈ e.2.2) != decide (q ∈ e'.2.2)) = false := by
    rw [bne_eq_false_iff_eq]
    exact hagree
  simp only [restJ, he, hk, any_drop_succ S _ j q hq, h1, Bool.false_or]

/-- A declared state they differ on: the pair is done. -/
theorem restJ_jdiff {S : List (Nat ⊕ Nat)} {es : List EdgeTuple} {i k j : Nat} {q : Nat ⊕ Nat}
    {e e' : EdgeTuple} (he : es[i]? = some e) (hk : es[k]? = some e') (hq : S[j]? = some q)
    (hdiff : decide (q ∈ e.2.2) ≠ decide (q ∈ e'.2.2)) :
    restJ S es i k j = restP S es i (k + 1) := by
  have h1 : (decide (q ∈ e.2.2) != decide (q ∈ e'.2.2)) = true := by
    rw [bne_iff_ne]
    exact hdiff
  simp only [restJ, he, hk, any_drop_succ S _ j q hq, h1, Bool.true_or, Bool.true_and]

/-- Every declared state agreed: the two edges are equal. -/
theorem restJ_dup {S : List (Nat ⊕ Nat)} {es : List EdgeTuple} {i k j : Nat} {e e' : EdgeTuple}
    (he : es[i]? = some e) (hk : es[k]? = some e') (hj : S.length ≤ j) :
    restJ S es i k j = false := by
  have hdrop : S.drop j = [] := List.drop_eq_nil_of_le hj
  simp [restJ, he, hk, hdrop]

/-- The edges list is short enough that one past its end still fits in the input: its own
length prefix already costs two bits per edge. -/
theorem edges_len_le2 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    2 * t.2.2.2.1.length + 2 ≤ bs.length := by
  obtain ⟨b1, b2, b3, b4, hs1, hs2, hs3, hs4⟩ := query_edges h
  have hsound1 : bs = (fStates .s4).enc t.1 ++ b1 := (fStates_valid .s4).sound t.1 bs b1 hs1
  have hsound2 : b1 = (fLetters .s4).enc t.2.1 ++ b2 :=
    (fLetters_valid .s4).sound t.2.1 b1 b2 hs2
  have hsound3 : b2 = (fRules .s4).enc t.2.2.1 ++ b3 :=
    (fRules_valid .s4 (by decide) (by decide) (by decide)).sound t.2.2.1 b2 b3 hs3
  rw [show fQEdges.spec = decListB fQEdge.spec from rfl, decListB] at hs4
  cases hn : Stage.decNatBits b3 with
  | none => simp [hn] at hs4
  | some v =>
    simp only [hn] at hs4
    have hlen : t.2.2.2.1.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length fQEdge.spec v.1 v.2 _ _ hs4
    have hb3 : b3 = encNum v.1 ++ v.2 := Grammar.specNum_sound b3 v.1 v.2 hn
    have h1 : bs.length = ((fStates .s4).enc t.1).length + b1.length := by
      rw [hsound1, List.length_append]
    have h2 : b1.length = ((fLetters .s4).enc t.2.1).length + b2.length := by
      rw [hsound2, List.length_append]
    have h3 : b2.length = ((fRules .s4).enc t.2.2.1).length + b3.length := by
      rw [hsound3, List.length_append]
    have h4 : b3.length = 2 * v.1 + 2 + v.2.length := by
      rw [hb3, List.length_append, Grammar.length_encNum]
    omega

/-! ## The measure the rounds descend

Two indices and a declared-state index, so the measure is lexicographic: a pair step costs one
state's worth, and a first-edge step costs a whole pair's worth. -/

/-- What one declared state's round is worth. -/
def mStep (S : List (Nat ⊕ Nat)) : Nat := S.length + 4

/-- The measure at the start of the pair `(i, k)`. -/
def mP (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i k : Nat) : Nat :=
  (es.length - i) * (mStep S * (es.length + 2)) + (es.length - k) * mStep S

/-- The measure inside the pair `(i, k)`, at declared state `j`. -/
def mJ (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i k j : Nat) : Nat :=
  mP S es i (k + 1) + (S.length - j) + 1

theorem mP_kstep (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i k : Nat)
    (hk : k < es.length) : mP S es i k = mP S es i (k + 1) + mStep S := by
  rw [mP, mP]
  have h1 : es.length - k = (es.length - (k + 1)) + 1 := by omega
  rw [h1, Nat.succ_mul]
  omega

theorem mP_lt_kover (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i k : Nat)
    (hi : i < es.length) (hk : es.length ≤ k) : mP S es (i + 1) (i + 2) < mP S es i k := by
  rw [mP, mP]
  have h0 : es.length - k = 0 := by omega
  have h1 : es.length - i = (es.length - (i + 1)) + 1 := by omega
  have h2 : (es.length - i) * (mStep S * (es.length + 2))
      = (es.length - (i + 1)) * (mStep S * (es.length + 2)) + mStep S * (es.length + 2) := by
    rw [h1, Nat.succ_mul]
  have h3 : (es.length - (i + 2)) * mStep S < mStep S * (es.length + 2) := by
    have h4 : (es.length - (i + 2)) * mStep S ≤ es.length * mStep S :=
      Nat.mul_le_mul_right _ (by omega)
    have h5 : es.length * mStep S < (es.length + 2) * mStep S :=
      Nat.mul_lt_mul_of_lt_of_le (by omega) (le_refl _) (by rw [mStep]; omega)
    rw [Nat.mul_comm (mStep S) (es.length + 2)]
    omega
  rw [h0, h2]
  omega

theorem mJ_le_mP (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i k : Nat)
    (hk : k < es.length) : mJ S es i k 0 + 2 ≤ mP S es i k := by
  rw [mJ, mP_kstep S es i k hk, mStep]
  omega

theorem mJ_lt_jstep (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i k j : Nat)
    (hj : j < S.length) : mJ S es i k (j + 1) < mJ S es i k j := by
  rw [mJ, mJ]
  omega

theorem mP_lt_mJ (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i k j : Nat) :
    mP S es i (k + 1) < mJ S es i k j := by
  rw [mJ]
  omega

/-! ## The rounds, as one induction -/

/-- **The pass's rounds**, as one strong induction on the measure: from the start of a pair, or
from inside one, the machine halts, and accepts exactly when every pair it has left to check is
told apart. -/
theorem rounds {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∀ (n : Nat),
      (∀ (i k : Nat), i ≤ bs.length → k ≤ bs.length → mP t.1 t.2.2.2.1 i k ≤ n →
        ∃ (p : Nat) (c : TM2.Cfg alph QLbl St), p ≤ (n + 1) * ddRound bs.length ∧
          runSteps clProgram p (pcfg bs i k) = some c ∧
          (restP t.1 t.2.2.2.1 i k = true →
            c = cfg .start (QLbl.lst (.ls' .s17 .states) LPos.l1) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) ∧
          (restP t.1 t.2.2.2.1 i k = false → Halted clProgram c ∧ accepts c = false)) ∧
      (∀ (i k j : Nat), i ≤ bs.length → k ≤ bs.length → j ≤ t.1.length →
        i < t.2.2.2.1.length → k < t.2.2.2.1.length → mJ t.1 t.2.2.2.1 i k j ≤ n →
        ∃ (p : Nat) (c : TM2.Cfg alph QLbl St), p ≤ (n + 1) * ddRound bs.length ∧
          runSteps clProgram p (jcfg bs i k j) = some c ∧
          (restJ t.1 t.2.2.2.1 i k j = true →
            c = cfg .start (QLbl.lst (.ls' .s17 .states) LPos.l1) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) ∧
          (restJ t.1 t.2.2.2.1 i k j = false → Halted clProgram c ∧ accepts c = false)) := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    have hdd : 0 < ddRound bs.length := by rw [ddRound]; omega
    constructor
    · -- from the start of a pair
      intro i k hile hkle hfuel
      by_cases hi : t.2.2.2.1.length ≤ i
      · -- every pair has been checked
        obtain ⟨p, hp, hrun⟩ := r_iover h i k hile hkle hi
        refine ⟨p, cfg .start (QLbl.lst (.ls' .s17 .states) LPos.l1) bs [] (cst 0 0 0 0 0 0 0 0 0 0), ?_, hrun,
          fun _ => rfl, fun hf => absurd (restP_iover (S := t.1) hi) (by rw [hf]; simp)⟩
        have h1 : ddRound bs.length ≤ (n + 1) * ddRound bs.length :=
          Nat.le_mul_of_pos_left _ (by omega)
        omega
      · obtain ⟨e, he⟩ : ∃ e, t.2.2.2.1[i]? = some e := by
          cases hget : t.2.2.2.1[i]? with
          | none => rw [List.getElem?_eq_none_iff] at hget; omega
          | some e => exact ⟨e, rfl⟩
        by_cases hk : t.2.2.2.1.length ≤ k
        · -- the second index ran past the edges
          obtain ⟨p1, hp1, hrun1⟩ := r_kover h i k hile hkle hk e he
          have hlt : mP t.1 t.2.2.2.1 (i + 1) (i + 2) < n := by
            have := mP_lt_kover t.1 t.2.2.2.1 i k (by omega) hk
            omega
          have hesle := edges_len_le2 h
          obtain ⟨p2, c2, hp2, hrun2, hgood, hbad⟩ :=
            (ih _ hlt).1 (i + 1) (i + 2) (by omega) (by omega) (le_refl _)
          refine ⟨p1 + p2, c2, ?_, (RunsTo.trans hrun1 hrun2), ?_, ?_⟩
          · have h2 : (mP t.1 t.2.2.2.1 (i + 1) (i + 2) + 1) * ddRound bs.length
                ≤ n * ddRound bs.length := Nat.mul_le_mul_right _ (by omega)
            have h3 : (n + 1) * ddRound bs.length = n * ddRound bs.length + ddRound bs.length :=
              Nat.succ_mul n (ddRound bs.length)
            omega
          · intro htrue
            exact hgood (by rw [← restP_kover (S := t.1) hk]; exact htrue)
          · intro hfalse
            exact hbad (by rw [← restP_kover (S := t.1) hk]; exact hfalse)
        · obtain ⟨e', he'⟩ : ∃ e', t.2.2.2.1[k]? = some e' := by
            cases hget : t.2.2.2.1[k]? with
            | none => rw [List.getElem?_eq_none_iff] at hget; omega
            | some e' => exact ⟨e', rfl⟩
          by_cases hsrc : e.1 = e'.1
          · by_cases hlet : e.2.1 = e'.2.1
            · -- the sources and letters agree: the declared-state rounds
              obtain ⟨p1, hp1, hrun1⟩ := r_src_same h i k hile hkle e e' he he' hsrc
              obtain ⟨p2, hp2, hrun2⟩ := r_let_same h i k hile hkle e e' he he' hlet
              have hlt2 : mJ t.1 t.2.2.2.1 i k 0 + 2 ≤ n := by
                have := mJ_le_mP t.1 t.2.2.2.1 i k (by omega)
                omega
              have hlt : mJ t.1 t.2.2.2.1 i k 0 < n := by omega
              obtain ⟨p3, c3, hp3, hrun3, hgood, hbad⟩ :=
                (ih _ hlt).2 i k 0 hile hkle (by omega) (by omega) (by omega) (le_refl _)
              refine ⟨p1 + p2 + p3, c3, ?_,
                RunsTo.trans (RunsTo.trans hrun1 hrun2) hrun3, ?_, ?_⟩
              · have h2 : (mJ t.1 t.2.2.2.1 i k 0 + 1) * ddRound bs.length
                    ≤ (n - 1) * ddRound bs.length := Nat.mul_le_mul_right _ (by omega)
                have h3 : (n + 1) * ddRound bs.length
                    = (n - 1) * ddRound bs.length + ddRound bs.length + ddRound bs.length := by
                  have h4 : n + 1 = (n - 1) + 1 + 1 := by omega
                  rw [h4, Nat.succ_mul, Nat.succ_mul]
                omega
              · intro htrue
                exact hgood (by rw [← restP_toJ he he' hsrc hlet]; exact htrue)
              · intro hfalse
                exact hbad (by rw [← restP_toJ he he' hsrc hlet]; exact hfalse)
            · -- the letters differ
              obtain ⟨p1, hp1, hrun1⟩ := r_src_same h i k hile hkle e e' he he' hsrc
              obtain ⟨p2, hp2, hrun2⟩ := r_let_diff h i k hile hkle e e' he he' hlet
              have hpd : tuplePairDiff t.1 e e' = true := by
                rw [tuplePairDiff]
                simp [hlet]
              have hlt2 : mP t.1 t.2.2.2.1 i (k + 1) + 2 ≤ n := by
                have h1 := mP_kstep t.1 t.2.2.2.1 i k (by omega)
                have h2 : 4 ≤ mStep t.1 := by rw [mStep]; omega
                omega
              have hlt : mP t.1 t.2.2.2.1 i (k + 1) < n := by omega
              have hesle := edges_len_le h
              obtain ⟨p3, c3, hp3, hrun3, hgood, hbad⟩ :=
                (ih _ hlt).1 i (k + 1) hile (by omega) (le_refl _)
              refine ⟨p1 + p2 + p3, c3, ?_,
                RunsTo.trans (RunsTo.trans hrun1 hrun2) hrun3, ?_, ?_⟩
              · have h2 : (mP t.1 t.2.2.2.1 i (k + 1) + 1) * ddRound bs.length
                    ≤ (n - 1) * ddRound bs.length := Nat.mul_le_mul_right _ (by omega)
                have h3 : (n + 1) * ddRound bs.length
                    = (n - 1) * ddRound bs.length + ddRound bs.length + ddRound bs.length := by
                  have h4 : n + 1 = (n - 1) + 1 + 1 := by omega
                  rw [h4, Nat.succ_mul, Nat.succ_mul]
                omega
              · intro htrue
                exact hgood (by rw [← restP_kstep he he' hpd]; exact htrue)
              · intro hfalse
                exact hbad (by rw [← restP_kstep he he' hpd]; exact hfalse)
          · -- the sources differ
            obtain ⟨p1, hp1, hrun1⟩ := r_src_diff h i k hile hkle e e' he he' hsrc
            have hpd : tuplePairDiff t.1 e e' = true := by
              rw [tuplePairDiff]
              simp [hsrc]
            have hlt : mP t.1 t.2.2.2.1 i (k + 1) < n := by
              have h1 := mP_kstep t.1 t.2.2.2.1 i k (by omega)
              have h2 : 0 < mStep t.1 := by rw [mStep]; omega
              omega
            have hesle := edges_len_le h
            obtain ⟨p2, c2, hp2, hrun2, hgood, hbad⟩ :=
              (ih _ hlt).1 i (k + 1) hile (by omega) (le_refl _)
            refine ⟨p1 + p2, c2, ?_, RunsTo.trans hrun1 hrun2, ?_, ?_⟩
            · have h2 : (mP t.1 t.2.2.2.1 i (k + 1) + 1) * ddRound bs.length
                  ≤ n * ddRound bs.length := Nat.mul_le_mul_right _ (by omega)
              have h3 : (n + 1) * ddRound bs.length
                  = n * ddRound bs.length + ddRound bs.length := Nat.succ_mul n _
              omega
            · intro htrue
              exact hgood (by rw [← restP_kstep he he' hpd]; exact htrue)
            · intro hfalse
              exact hbad (by rw [← restP_kstep he he' hpd]; exact hfalse)
    · -- inside a pair
      intro i k j hile hkle hjle hi hk hfuel
      · obtain ⟨e, he⟩ : ∃ e, t.2.2.2.1[i]? = some e := by
          cases hget : t.2.2.2.1[i]? with
          | none => rw [List.getElem?_eq_none_iff] at hget; omega
          | some e => exact ⟨e, rfl⟩
        · obtain ⟨e', he'⟩ : ∃ e', t.2.2.2.1[k]? = some e' := by
            cases hget : t.2.2.2.1[k]? with
            | none => rw [List.getElem?_eq_none_iff] at hget; omega
            | some e' => exact ⟨e', rfl⟩
          by_cases hj : t.1.length ≤ j
          · -- every declared state agreed: the edges are equal
            obtain ⟨p, c, hp, hrun, hhalt, hacc⟩ := r_dup h i k j (by omega)
            refine ⟨p, c, ?_, hrun, ?_, fun _ => ⟨hhalt, hacc⟩⟩
            · have h1 : ddRound bs.length ≤ (n + 1) * ddRound bs.length :=
                Nat.le_mul_of_pos_left _ (by omega)
              omega
            · intro htrue
              exact absurd (restJ_dup he he' hj) (by rw [htrue]; simp)
          · obtain ⟨q, hq⟩ : ∃ q, t.1[j]? = some q := by
              cases hget : t.1[j]? with
              | none => rw [List.getElem?_eq_none_iff] at hget; omega
              | some q => exact ⟨q, rfl⟩
            by_cases hmem : (q ∈ e.2.2) ↔ (q ∈ e'.2.2)
            · -- they agree on this state
              obtain ⟨p1, hp1, hrun1⟩ :=
                r_obs_agree h i k j hile hkle q hq e e' he he' hmem
              have hlt : mJ t.1 t.2.2.2.1 i k (j + 1) < n := by
                have := mJ_lt_jstep t.1 t.2.2.2.1 i k j (by omega)
                omega
              obtain ⟨p2, c2, hp2, hrun2, hgood, hbad⟩ :=
                (ih _ hlt).2 i k (j + 1) hile hkle (by omega) hi hk (le_refl _)
              have hstep : restJ t.1 t.2.2.2.1 i k j = restJ t.1 t.2.2.2.1 i k (j + 1) :=
                restJ_jstep he he' hq (by
                  rw [decide_eq_decide]
                  exact hmem)
              refine ⟨p1 + p2, c2, ?_, RunsTo.trans hrun1 hrun2, ?_, ?_⟩
              · have h2 : (mJ t.1 t.2.2.2.1 i k (j + 1) + 1) * ddRound bs.length
                    ≤ n * ddRound bs.length := Nat.mul_le_mul_right _ (by omega)
                have h3 : (n + 1) * ddRound bs.length
                    = n * ddRound bs.length + ddRound bs.length := Nat.succ_mul n _
                omega
              · intro htrue
                exact hgood (by rw [← hstep]; exact htrue)
              · intro hfalse
                exact hbad (by rw [← hstep]; exact hfalse)
            · -- they differ on this state: the pair is done
              obtain ⟨p1, hp1, hrun1⟩ := r_obs_diff h i k j hile hkle q hq e e' he he' hmem
              have hlt : mP t.1 t.2.2.2.1 i (k + 1) < n := by
                have := mP_lt_mJ t.1 t.2.2.2.1 i k j
                omega
              have hesle := edges_len_le h
              obtain ⟨p2, c2, hp2, hrun2, hgood, hbad⟩ :=
                (ih _ hlt).1 i (k + 1) hile (by omega) (le_refl _)
              have hstep : restJ t.1 t.2.2.2.1 i k j = restP t.1 t.2.2.2.1 i (k + 1) :=
                restJ_jdiff he he' hq (by
                  rw [ne_eq, decide_eq_decide]
                  exact hmem)
              refine ⟨p1 + p2, c2, ?_, RunsTo.trans hrun1 hrun2, ?_, ?_⟩
              · have h2 : (mP t.1 t.2.2.2.1 i (k + 1) + 1) * ddRound bs.length
                    ≤ n * ddRound bs.length := Nat.mul_le_mul_right _ (by omega)
                have h3 : (n + 1) * ddRound bs.length
                    = n * ddRound bs.length + ddRound bs.length := Nat.succ_mul n _
                omega
              · intro htrue
                exact hgood (by rw [← hstep]; exact htrue)
              · intro hfalse
                exact hbad (by rw [← hstep]; exact hfalse)

/-! ## The pass

The deduplication pass is the eighth; `Clause.pass1` … `Clause.pass7` decide the membership
clauses and canonicality before it, `Final.pass9` and `Final.pass10` the final states and the
queried root after it, and `Table.Pass.seq` composes all ten into one decision
(`Final.clPassAll`). -/

/-- **The deduplication pass.** From the pass's entry, with the encoding on the input stack and
every counter clear, the machine either hands the next pass exactly that configuration — when
every two edges are told apart — or halts rejecting, within `ddSweep |bits|` transitions. -/
theorem pass8 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.sw .s13 .kini) (QLbl.lst (.ls' .s17 .states) LPos.l1)
      (ddSweep bs.length) (tupleNodup t) := by
  have hcfg : (loc 0 0 0 0 0 : Ctr → List Unit) = cst 0 0 0 0 0 0 0 0 0 0 := by
    rw [loc_noCtr, cst_noCtr]
  have hexit : (cst 0 0 0 0 0 0 0 0 0 0 : Ctr → List Unit) = loc 0 0 0 0 0 := by
    rw [loc_noCtr, cst_noCtr]
  -- the entry: the second edge index starts one past the first
  have hkini : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) (pcfg bs 0 1) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s13 .kini) (QLbl.sw .s13 .cdup)
      (d := Ctr.ix2) rfl .start bs [] (cst 0 0 0 0 0 0 0 0 0 0)
    rw [show (cst 0 0 0 0 0 0 0 0 0 0 : Ctr → List Unit) Ctr.ix2 = ([] : List Unit) from rfl,
      show (() :: ([] : List Unit)) = List.replicate 1 () from rfl, cst_ix2] at h'
    rw [pcfg]
    exact RunsTo.one h'
  -- the rounds
  have hile : (0 : Nat) ≤ bs.length := by omega
  have hesle := edges_len_le2 h
  have hasle := (states_idx_le h).2
  obtain ⟨p, c, hp, hrun, hgood, hbad⟩ :=
    (rounds h (mP t.1 t.2.2.2.1 0 1)).1 0 1 hile (by omega) (le_refl _)
  have hstart : restP t.1 t.2.2.2.1 0 1 = tupleNodup t := by
    rw [restP_start, tupleNodup]
  -- the bound
  have hX : 16 ≤ (bs.length + 4) * (bs.length + 4) :=
    Nat.mul_le_mul (show 4 ≤ bs.length + 4 by omega) (show 4 ≤ bs.length + 4 by omega)
  have hY : (bs.length + 1) * ((bs.length + 4) * (bs.length + 4))
      ≤ (bs.length + 4) * ((bs.length + 4) * (bs.length + 4)) :=
    Nat.mul_le_mul_right _ (by omega)
  have hYe : (bs.length + 1) * ((bs.length + 4) * (bs.length + 4))
      = bs.length * ((bs.length + 4) * (bs.length + 4))
        + (bs.length + 4) * (bs.length + 4) :=
    Nat.succ_mul bs.length ((bs.length + 4) * (bs.length + 4))
  have h1 : t.2.2.2.1.length * (mStep t.1 * (t.2.2.2.1.length + 2))
      ≤ bs.length * ((bs.length + 4) * (bs.length + 4)) :=
    Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by rw [mStep]; omega) (by omega))
  have h2 : (t.2.2.2.1.length - 1) * mStep t.1 ≤ bs.length * (bs.length + 4) :=
    Nat.mul_le_mul (by omega) (by rw [mStep]; omega)
  have h3 : bs.length * (bs.length + 4) ≤ (bs.length + 4) * (bs.length + 4) :=
    Nat.mul_le_mul_right _ (by omega)
  have hmeas : mP t.1 t.2.2.2.1 0 1 + 1
      ≤ (bs.length + 4) * ((bs.length + 4) * (bs.length + 4))
        + (bs.length + 4) * (bs.length + 4) := by
    rw [mP, show t.2.2.2.1.length - 0 = t.2.2.2.1.length from rfl]
    omega
  refine ⟨1 + p, c, ?_, ?_, ?_, ?_⟩
  · rw [ddSweep]
    have h4 : ((bs.length + 4) * ((bs.length + 4) * (bs.length + 4))
        + (bs.length + 4) * (bs.length + 4) + 1) * ddRound bs.length
        = ((bs.length + 4) * ((bs.length + 4) * (bs.length + 4))
          + (bs.length + 4) * (bs.length + 4)) * ddRound bs.length + ddRound bs.length :=
      Nat.succ_mul _ _
    have h5 : (mP t.1 t.2.2.2.1 0 1 + 1) * ddRound bs.length
        ≤ ((bs.length + 4) * ((bs.length + 4) * (bs.length + 4))
          + (bs.length + 4) * (bs.length + 4)) * ddRound bs.length :=
      Nat.mul_le_mul_right _ hmeas
    have h6 : 1 ≤ ddRound bs.length := by rw [ddRound]; omega
    omega
  · rw [hcfg]
    exact RunsTo.trans hkini hrun
  · intro htrue
    rw [hgood (by rw [hstart]; exact htrue), hexit]
  · intro hfalse
    exact hbad (by rw [hstart]; exact hfalse)

/-! ## What the machine decides, in the checker's own terms -/

/-- **`Checker.valid`, split** into this pass's conjunct with the edges' and rules' clauses,
and the final states' and queried root's conditions the last two passes decide
(`Final.valid_iff_clauses` puts the six clauses together). -/
theorem valid_eq (q : Query) :
    Checker.valid q = (validEdgesRules q && q.final.all (fun x => decide (x ∈ q.states)) &&
      q.queryState.isLeft && decide (q.queryState ∈ q.states)) := by
  rw [Checker.valid, validEdgesRules]
  cases decide q.edges.Nodup <;> cases q.edges.all (Checker.edgeOk q.states q.letters) <;>
    cases q.rules.all (Checker.ruleOk q.states q.letters) <;>
    cases q.final.all (fun x => decide (x ∈ q.states)) <;> cases q.queryState.isLeft <;>
    cases decide (q.queryState ∈ q.states) <;> rfl

end Silmaril.Proofs.Computability.Pds.Dedup
