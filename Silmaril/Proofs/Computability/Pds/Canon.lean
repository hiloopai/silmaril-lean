module

public import Silmaril.Computability.Pds.Clause.Defs
public import Silmaril.Proofs.Computability.Pds.Clause

@[expose] public section

namespace Silmaril.Proofs.Computability.Pds.Canon

open Silmaril.Computability.Pds
open Silmaril.Computability.Pds.Encode
open Silmaril.Computability.Pds.Machine
open Silmaril.Computability.Pds.Stage
open Silmaril.Computability.Pds.Grammar
open Silmaril.Computability.Pds.Work
open Silmaril.Computability.Pds.Table
open Silmaril.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Clause
open Silmaril.Proofs.Computability.Pds.Table (loc_noCtr step_emptyContOn_nil step_emptyContOn_cons)
open Silmaril.Proofs.Computability.Pds.Grammar (numCtr_run)
open Turing

/-! ## The lockstep walk is the canonicality conjunct

`Clause.cwalk` is the walk the machine runs: the declared states one at a time, a membership
test in the obligation list at each, and a cursor that must find that state where it stands.
`Clause.canonWalk` is the same walk written with the obligation list consumed instead of
indexed, and `Clause.canonWalk_iff` identifies that with `Saturation.canon`'s fixed point. -/

/-- The cursor and the consumed suffix are the same walk. -/
theorem cwalk_drop (T : List (Nat ⊕ Nat)) :
    ∀ (states : List (Nat ⊕ Nat)) (m : Nat), m ≤ T.length →
      cwalk T states m = canonWalk T states (T.drop m) := by
  intro states
  induction states with
  | nil =>
    intro m hm
    rw [show cwalk T [] m = decide (m = T.length) from rfl,
      show canonWalk T [] (T.drop m) = (T.drop m).isEmpty from rfl]
    cases hd : T.drop m with
    | nil =>
      have : T.length ≤ m := by
        have h' : (T.drop m).length = T.length - m := List.length_drop ..
        rw [hd] at h'
        simp at h'
        omega
      simp [Nat.le_antisymm hm this]
    | cons a as =>
      have : m < T.length := by
        by_contra hc
        rw [List.drop_eq_nil_of_le (by omega)] at hd
        simp at hd
      simp only [List.isEmpty_cons]
      simp only [decide_eq_false_iff_not]
      omega
  | cons q qs ih =>
    intro m hm
    by_cases hq : q ∈ T
    · by_cases hlt : m < T.length
      · have hd : T.drop m = T[m] :: T.drop (m + 1) := by
          rw [List.drop_eq_getElem_cons hlt]
        have hget : T[m]? = some T[m] := List.getElem?_eq_getElem hlt
        rw [show cwalk T (q :: qs) m
            = (if q ∈ T then (if T[m]? = some q then cwalk T qs (m + 1) else false)
               else cwalk T qs m) from rfl, hd,
          show canonWalk T (q :: qs) (T[m] :: T.drop (m + 1))
            = (if q ∈ T then decide (T[m] = q) && canonWalk T qs (T.drop (m + 1))
               else canonWalk T qs (T[m] :: T.drop (m + 1))) from rfl]
        simp only [hq, ite_true, hget, Option.some.injEq]
        by_cases he : T[m] = q
        · rw [he]
          simp only [ite_true, decide_true, Bool.true_and]
          exact ih (m + 1) (by omega)
        · simp [he]
      · have hm' : m = T.length := by omega
        have hd : T.drop m = [] := List.drop_eq_nil_of_le (by omega)
        rw [show cwalk T (q :: qs) m
            = (if q ∈ T then (if T[m]? = some q then cwalk T qs (m + 1) else false)
               else cwalk T qs m) from rfl, hd,
          show canonWalk T (q :: qs) ([] : List (Nat ⊕ Nat))
            = (if q ∈ T then false else canonWalk T qs []) from rfl]
        have hget : T[m]? = none := List.getElem?_eq_none (by omega)
        simp [hq, hget]
    · rw [show cwalk T (q :: qs) m
          = (if q ∈ T then (if T[m]? = some q then cwalk T qs (m + 1) else false)
             else cwalk T qs m) from rfl,
        show canonWalk T (q :: qs) (T.drop m)
          = (if q ∈ T then (match T.drop m with
              | [] => false
              | r :: rs => decide (r = q) && canonWalk T qs rs)
             else canonWalk T qs (T.drop m)) from rfl]
      simp only [hq, ite_false]
      exact ih m hm

/-- **The walk the machine runs decides the conjunct**: starting with the cursor at zero, it is
`e.targets = Saturation.canon states e.targets` and nothing weaker. -/
theorem cwalk_canon (T states : List (Nat ⊕ Nat)) :
    cwalk T states 0 = decide (T = Saturation.canon states T) := by
  rw [cwalk_drop T states 0 (Nat.zero_le _), List.drop_zero]
  by_cases h : T = Saturation.canon states T
  · rw [(canonWalk_iff T states T).2 h, decide_eq_true h]
  · rw [decide_eq_false h]
    cases hw : canonWalk T states T with
    | false => rfl
    | true => exact absurd ((canonWalk_iff T states T).1 hw) h

/-- The canonicality clause on the tuple is the clause on the query it denotes. -/
theorem tupleCanon_canonClause (t : QueryTuple) : tupleCanon t = canonClause (toQuery t) := by
  rw [tupleCanon, canonClause]
  show _ = (t.2.2.2.1.map toEdge).all _
  rw [List.all_map]
  induction t.2.2.2.1 with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons, List.all_cons, ih]
    rfl

/-- **Every valid query satisfies it**: it is `Checker.edgeOk`'s third conjunct, for every
edge. -/
theorem canonClause_of_valid {q : Query} (h : Checker.valid q = true) :
    canonClause q = true := by
  rw [Checker.valid, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true,
    Bool.and_eq_true] at h
  have hedges := h.1.1.1.1.2
  rw [canonClause, List.all_eq_true]
  intro e he
  have hok := (List.all_eq_true.1 hedges) e he
  rw [Checker.edgeOk, Bool.and_eq_true, Bool.and_eq_true, Bool.and_eq_true] at hok
  exact hok.1.2

/-- The walk, as the clause: what the pass decides for one edge. -/
theorem cwalk_tupleCanon (t : QueryTuple) :
    tupleCanon t = t.2.2.2.1.all fun e => cwalk e.2.2 t.1 0 := by
  rw [tupleCanon]
  induction t.2.2.2.1 with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons, List.all_cons, ih, cwalk_canon]

/-! ## The round's counter state

Three indices are live at once, so the canonicality round has its own counter-state shape.
These are the updates the operations perform, and the counters each compiled field needs
clear. -/

theorem cst_noCtr : cst 0 0 0 0 0 0 0 0 0 0 = noCtr := by
  funext d; cases d <;> rfl

theorem cst_c0 (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .c0 (List.replicate x ())
      = cst i j m sk bk n1 key tag fl x := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_c1 (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .c1 (List.replicate x ())
      = cst i j m sk bk x key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_key (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .key (List.replicate x ())
      = cst i j m sk bk n1 x tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_keyTag (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .keyTag (List.replicate x ())
      = cst i j m sk bk n1 key x fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_flag (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .flag (List.replicate x ())
      = cst i j m sk bk n1 key tag x rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_skip (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .skip (List.replicate x ())
      = cst i j m x bk n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_bk3 (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .bk3 (List.replicate x ())
      = cst i j m sk x n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_idx (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .idx (List.replicate x ())
      = cst x j m sk bk n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_ix2 (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .ix2 (List.replicate x ())
      = cst i x m sk bk n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_cur (i j m sk bk n1 key tag fl rem x : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .cur (List.replicate x ())
      = cst i j x sk bk n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_c0_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .c0 [] = cst i j m sk bk n1 key tag fl 0 := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_c1_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .c1 [] = cst i j m sk bk 0 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_key_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .key [] = cst i j m sk bk n1 0 tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_keyTag_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .keyTag [] = cst i j m sk bk n1 key 0 fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_flag_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .flag [] = cst i j m sk bk n1 key tag 0 rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_skip_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .skip [] = cst i j m 0 bk n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_bk3_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .bk3 [] = cst i j m sk 0 n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_idx_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .idx [] = cst 0 j m sk bk n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_ix2_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .ix2 [] = cst i 0 m sk bk n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_cur_nil (i j m sk bk n1 key tag fl rem : Nat) :
    Function.update (cst i j m sk bk n1 key tag fl rem) .cur [] = cst i j 0 sk bk n1 key tag fl rem := by
  funext d; cases d <;> simp [cst, cnb, wst]

theorem cst_c0_val (i j m sk bk n1 key tag fl rem : Nat) :
    cst i j m sk bk n1 key tag fl rem .c0 = List.replicate rem () := rfl

theorem cst_c1_val (i j m sk bk n1 key tag fl rem : Nat) :
    cst i j m sk bk n1 key tag fl rem .c1 = List.replicate n1 () := rfl

theorem cst_skip_val (i j m sk bk n1 key tag fl rem : Nat) :
    cst i j m sk bk n1 key tag fl rem .skip = List.replicate sk () := rfl

theorem cst_idx_val (i j m sk bk n1 key tag fl rem : Nat) :
    cst i j m sk bk n1 key tag fl rem .idx = List.replicate i () := rfl

theorem cst_ix2_val (i j m sk bk n1 key tag fl rem : Nat) :
    cst i j m sk bk n1 key tag fl rem .ix2 = List.replicate j () := rfl

theorem cst_cur_val (i j m sk bk n1 key tag fl rem : Nat) :
    cst i j m sk bk n1 key tag fl rem .cur = List.replicate m () := rfl

theorem cst_flag_val (i j m sk bk n1 key tag fl rem : Nat) :
    cst i j m sk bk n1 key tag fl rem .flag = List.replicate fl () := rfl

theorem cst_bk3_val (i j m sk bk n1 key tag fl rem : Nat) :
    cst i j m sk bk n1 key tag fl rem .bk3 = List.replicate bk () := rfl

/-- **A round's counter state is a key over its own base** — which is what lets the table scan
be called from inside it: the scan preserves the base, so the three indices survive. -/
theorem cst_wkey (i j m sk bk n1 fl rem : Nat) (k : Nat ⊕ Nat) :
    cst i j m sk bk n1 (idxOf k) (tagOf k) fl rem = wkey (cnb i j m sk bk n1) k fl rem := rfl

/-! ## The counters the compiled fields need clear -/

theorem cst_uses_dstate (i j m sk bk n1 key tag fl rem : Nat) (d : Ctr)
    (hd : (fDState .s7).uses d = true) : cst i j m sk bk n1 key tag fl rem d = [] := by
  revert hd
  cases d <;>
    simp [cst, cnb, wst, Clause.fDState, fStateAt, fNumAt, tagF, unaryF, usesOr, usesNone]

theorem cst_uses_qob (s : Sweep) (i j m sk bk key tag fl : Nat) (d : Ctr)
    (hd : (fQOb s).uses d = true) : cst i j m sk bk 0 key tag fl 0 d = [] := by
  revert hd
  cases d <;>
    simp [cst, cnb, wst, Clause.fQOb, fStateAt, fNumAt, tagF, unaryF, usesOr, usesNone]

theorem cst_uses_states (s : Sweep) (i j m sk bk key tag fl : Nat) (d : Ctr)
    (hd : (fStates s).uses d = true) : cst i j m sk bk 0 key tag fl 0 d = [] := by
  revert hd
  cases d <;>
    simp [cst, cnb, wst, Clause.fStates, Clause.fState, fListAt, fStateAt, fNumAt, tagF, listF,
      unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem cst_uses_letters (s : Sweep) (i j m sk bk key tag fl : Nat) (d : Ctr)
    (hd : (fLetters s).uses d = true) : cst i j m sk bk 0 key tag fl 0 d = [] := by
  revert hd
  cases d <;>
    simp [cst, cnb, wst, Clause.fLetters, fListAt, fNumAt, listF, unaryF, usesAdd, usesNone,
      lstCtr]

theorem cst_uses_rule (s : Sweep) (i j m sk bk key tag fl rem : Nat) (d : Ctr)
    (hd : (fRule s).uses d = true) : cst i j m sk bk 0 key tag fl rem d = [] := by
  revert hd
  cases d <;>
    simp [cst, cnb, wst, Clause.fRule, Clause.fTargets, Clause.fTarget, fListAt, fNumAt, prodF,
      listF, unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem cst_uses_edge (s : Sweep) (i j m sk bk key tag fl rem : Nat) (d : Ctr)
    (hd : (fEdge s).uses d = true) : cst i j m sk bk 0 key tag fl rem d = [] := by
  revert hd
  cases d <;>
    simp [cst, cnb, wst, Clause.fEdge, Clause.fEObs, Clause.fEOb, Clause.fESource, fListAt,
      fStateAt, fNumAt, prodF, tagF, listF, unaryF, usesOr, usesAdd, usesNone, lstCtr]

theorem cst_uses_qsource (s : Sweep) (i j m sk bk n1 key tag fl rem : Nat) (d : Ctr)
    (hd : (fQSource s).uses d = true) : cst i j m sk bk n1 key tag fl rem d = [] := by
  revert hd
  cases d <;>
    simp [cst, cnb, wst, Clause.fQSource, fStateAt, fNumAt, tagF, unaryF, usesOr, usesNone]


/-! ## The fields the canonicality traversals read -/

theorem fDState_valid (s : Sweep) : Valid clProgram (fDState s) :=
  fStateAt_valid readsQuery_cl (.st' s .dst) (.sn' s .dsn) rfl

theorem fQOb_valid (s : Sweep) : Valid clProgram (fQOb s) :=
  fStateAt_valid readsQuery_cl (.st' s .qets) (.sn' s .qetn) rfl

theorem fQSource_valid (s : Sweep) : Valid clProgram (fQSource s) :=
  fStateAt_valid readsQuery_cl (.st' s .qes) (.sn' s .qen) rfl

/-- Every tagged-state field reads the same bits, so the decoder's own states field decodes the
dispatched one. -/
theorem fDState_spec (s : Sweep) : (fDState s).spec = fQState.spec := rfl

theorem fQOb_spec (s : Sweep) : (fQOb s).spec = fQState.spec := rfl

theorem fDState_enc (s : Sweep) : (fDState s).enc = encStateB := rfl

/-! ## The declared state a round checks

The round enters at the dispatched states list's length prefix, skips as many states as the
state index says, and reads the one it lands on as the **tagged** key. -/

/-- The round's entry: the declared states' count is loaded. -/
theorem a_prefix (s : Sweep) (i j m sk : Nat) {bs : List Bool} {t : QueryTuple}
    (h : specQuery bs = some (t, [])) :
    ∃ (jj : Nat) (c x y : List Bool), jj ≤ 2 * bs.length + 2 ∧ bs = c ++ x ∧
      t.1.length ≤ bs.length ∧ x.length ≤ bs.length ∧
      decCountB (fDState s).spec t.1.length x = some (t.1, y) ∧
      RunsTo clProgram jj
        (cfg .start (QLbl.lst (.ls' s .dstates) LPos.l1) bs [] (cst i j m sk 0 0 0 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .dstates) LPos.loop) x (c.reverse ++ [])
          (cst i j m sk 0 0 0 0 0 t.1.length)) := by
  obtain ⟨b1, b2, b3, b4, hs1, -, -, -⟩ := query_edges h
  rw [show fQStates.spec = decListB fQState.spec from rfl, decListB] at hs1
  cases hn : Stage.decNatBits bs with
  | none => simp [hn] at hs1
  | some v =>
    simp only [hn] at hs1
    have hlen : t.1.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length fQState.spec v.1 v.2 _ _ hs1
    have hbs : bs = encNum v.1 ++ v.2 := Grammar.specNum_sound bs v.1 v.2 hn
    have hpref : RunsTo clProgram (2 * v.1 + 2)
        (cfg .start (QLbl.lst (.ls' s .dstates) LPos.l1) bs [] (cst i j m sk 0 0 0 0 0 0))
        (cfg .start (QLbl.lst (.ls' s .dstates) LPos.loop) v.2 ((encNum v.1).reverse ++ [])
          (cst i j m sk 0 0 0 0 0 v.1)) := by
      rw [hbs]
      have h' := numCtr_run (M := clProgram) (L1 := QLbl.lst (.ls' s .dstates) LPos.l1)
        (L2 := QLbl.lst (.ls' s .dstates) LPos.l2)
        (cont := QLbl.lst (.ls' s .dstates) LPos.loop) (d := Ctr.c0) rfl rfl v.1 v.2 []
        (cst i j m sk 0 0 0 0 0 0)
      rw [cst_c0_val, show List.replicate 0 () = ([] : List Unit) from rfl,
        show List.replicate v.1 () ++ ([] : List Unit)
          = List.replicate v.1 () from List.append_nil _, cst_c0] at h'
      exact h'
    have hl : bs.length = 2 * v.1 + 2 + v.2.length := by
      rw [hbs, List.length_append, Grammar.length_encNum]
    refine ⟨2 * v.1 + 2, encNum v.1, v.2, b1, by omega, ?_, by omega, by omega, ?_, ?_⟩
    · rw [hbs]
    · rw [hlen]; exact hs1
    · rw [hlen]; exact hpref

/-- Skipping a declared state: the loop's tick, the dispatcher's tick, and the state read
plainly. -/
theorem a_skip (s : Sweep) (hsdsp : clProgram (QLbl.sw s .sdsp)
      = loopCtr .skip (QLbl.tag (.st' s .dst) NPos.p1) (QLbl.sw s .kt1))
    (L i j m rem sk : Nat) (a : Nat ⊕ Nat) (x x' o : List Bool)
    (hxL : x.length ≤ L) (hspec : (fDState s).spec x = some (a, x')) :
    ∃ (jj : Nat) (c : List Bool), jj ≤ 2 * L + 3 ∧ x = c ++ x' ∧
      RunsTo clProgram jj
        (cfg .start (QLbl.lst (.ls' s .dstates) LPos.loop) x o
          (cst i j m (sk + 1) 0 0 0 0 0 (rem + 1)))
        (cfg .start (QLbl.lst (.ls' s .dstates) LPos.loop) x' (c.reverse ++ o)
          (cst i j m sk 0 0 0 0 0 rem)) := by
  have hpop : RunsTo clProgram 1
      (cfg .start (QLbl.lst (.ls' s .dstates) LPos.loop) x o
        (cst i j m (sk + 1) 0 0 0 0 0 (rem + 1)))
      (cfg .start (QLbl.sw s .sdsp) x o (cst i j m (sk + 1) 0 0 0 0 0 rem)) := by
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.lst (.ls' s .dstates) LPos.loop) (QLbl.sw s .sdsp) (QLbl.sw s .efin) Ctr.c0
      rfl .start x o (cst i j m (sk + 1) 0 0 0 0 0 (rem + 1)) (List.replicate rem ())
      (by rw [cst_c0_val]; exact List.replicate_succ ..)
    rw [cst_c0] at h
    exact RunsTo.one h
  have hdsp : RunsTo clProgram 1
      (cfg .start (QLbl.sw s .sdsp) x o (cst i j m (sk + 1) 0 0 0 0 0 rem))
      (cfg .start (QLbl.tag (.st' s .dst) NPos.p1) x o (cst i j m sk 0 0 0 0 0 rem)) := by
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw s .sdsp) (QLbl.tag (.st' s .dst) NPos.p1) (QLbl.sw s .kt1) Ctr.skip hsdsp
      .start x o (cst i j m (sk + 1) 0 0 0 0 0 rem) (List.replicate sk ())
      (by rw [cst_skip_val]; exact List.replicate_succ ..)
    rw [cst_skip] at h
    exact RunsTo.one h
  have hread := (fDState_valid s).run a x x' o (cst i j m sk 0 0 0 0 0 rem) hspec
    (fun d hd => cst_uses_dstate i j m sk 0 0 0 0 0 rem d hd)
  have hsound : x = (fDState s).enc a ++ x' := (fDState_valid s).sound a x x' hspec
  have hcost : (fDState s).cost a ≤ 2 * ((fDState s).enc a).length :=
    (fDState_valid s).cost_le a
  have hencle : ((fDState s).enc a).length ≤ L := by
    rw [hsound, List.length_append] at hxL
    omega
  exact ⟨1 + 1 + (fDState s).cost a, (fDState s).enc a, by omega, hsound,
    RunsTo.trans (RunsTo.trans hpop hdsp) hread⟩

/-- **Locating the declared state a round checks**, read as a tagged key: the walk skips as
many as the state index says and tallies the next one, dropping the list's remaining count. -/
theorem a_walk (s : Sweep) (prk : QLbl)
    (hsdsp : clProgram (QLbl.sw s .sdsp)
      = loopCtr .skip (QLbl.tag (.st' s .dst) NPos.p1) (QLbl.sw s .kt1))
    (hkt1 : clProgram (QLbl.sw s .kt1) = pairFirst (QLbl.sw s .kt2))
    (hkt2 : clProgram (QLbl.sw s .kt2)
      = tagSecondTally .keyTag (QLbl.sw s .kn1) (QLbl.sw s .kn1))
    (hkn1 : clProgram (QLbl.sw s .kn1) = pairFirst (QLbl.sw s .kn2))
    (hkn2 : clProgram (QLbl.sw s .kn2)
      = numSecondCtr .key (QLbl.sw s .kn1) (QLbl.sw s .clr0))
    (hclr0 : clProgram (QLbl.sw s .clr0) = clearStmt .c0 (QLbl.sw s .clr0) prk)
    (L i j m : Nat) :
    ∀ (ss : List (Nat ⊕ Nat)) (x y o : List Bool) (sk : Nat) (q : Nat ⊕ Nat), x.length ≤ L →
      decCountB (fDState s).spec ss.length x = some (ss, y) → ss[sk]? = some q →
      ∃ (jj : Nat) (c inp : List Bool), jj ≤ ss.length * (2 * L + 3) + (2 * L + 7) ∧
        x = c ++ inp ∧
        RunsTo clProgram jj
          (cfg .start (QLbl.lst (.ls' s .dstates) LPos.loop) x o
            (cst i j m sk 0 0 0 0 0 ss.length))
          (cfg .start prk inp (c.reverse ++ o)
            (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
  intro ss
  induction ss with
  | nil => intro x y o sk q _ _ hk; simp at hk
  | cons a ss ih =>
    intro x y o sk q hxL hc hk
    have hlen : (a :: ss).length = ss.length + 1 := by simp
    rw [hlen, decCountB] at hc
    have hmul : (ss.length + 1) * (2 * L + 3) = ss.length * (2 * L + 3) + (2 * L + 3) :=
      Nat.succ_mul ss.length (2 * L + 3)
    cases h1 : (fDState s).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fDState s).spec ss.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fDState s).spec x = some (a, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fDState s).spec ss.length w.2 = some (ss, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        cases sk with
        | zero =>
          have hki : q = a := by
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            exact hk.symm
          subst hki
          have hpop : RunsTo clProgram 1
              (cfg .start (QLbl.lst (.ls' s .dstates) LPos.loop) x o
                (cst i j m 0 0 0 0 0 0 (ss.length + 1)))
              (cfg .start (QLbl.sw s .sdsp) x o (cst i j m 0 0 0 0 0 0 ss.length)) := by
            have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons
              (M := clProgram) (QLbl.lst (.ls' s .dstates) LPos.loop) (QLbl.sw s .sdsp)
              (QLbl.sw s .efin) Ctr.c0 rfl .start x o
              (cst i j m 0 0 0 0 0 0 (ss.length + 1)) (List.replicate ss.length ())
              (by rw [cst_c0_val]; exact List.replicate_succ ..)
            rw [cst_c0] at h
            exact RunsTo.one h
          have hdsp : RunsTo clProgram 1
              (cfg .start (QLbl.sw s .sdsp) x o (cst i j m 0 0 0 0 0 0 ss.length))
              (cfg .start (QLbl.sw s .kt1) x o (cst i j m 0 0 0 0 0 0 ss.length)) :=
            RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil
              (M := clProgram) (QLbl.sw s .sdsp) (QLbl.tag (.st' s .dst) NPos.p1)
              (QLbl.sw s .kt1) Ctr.skip hsdsp .start x o
              (cst i j m 0 0 0 0 0 0 ss.length) rfl)
          have hbits : x = encStateB q ++ w.2 := (fDState_valid s).sound q x w.2 h1'
          have hread : RunsTo clProgram (2 * idxOf q + 4)
              (cfg .start (QLbl.sw s .kt1) x o (cst i j m 0 0 0 0 0 0 ss.length))
              (cfg .start (QLbl.sw s .clr0) w.2 ((encStateB q).reverse ++ o)
                (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 ss.length)) := by
            rw [hbits]
            have h := Silmaril.Proofs.Computability.Pds.Work.stateTally_run (M := clProgram)
              (T1 := QLbl.sw s .kt1) (T2 := QLbl.sw s .kt2) (N1 := QLbl.sw s .kn1)
              (N2 := QLbl.sw s .kn2) (cont := QLbl.sw s .clr0) (dTag := Ctr.keyTag)
              (dNum := Ctr.key) hkt1 hkt2 hkn1 hkn2 (by decide) q w.2 o
              (cst i j m 0 0 0 0 0 0 ss.length)
            have e1 : cst i j m 0 0 0 0 0 0 ss.length Ctr.keyTag = ([] : List Unit) := rfl
            have e2 : cst i j m 0 0 0 0 0 0 ss.length Ctr.key = ([] : List Unit) := rfl
            rw [e1, e2, List.append_nil, List.append_nil, cst_keyTag, cst_key] at h
            exact h
          have hclr : RunsTo clProgram (ss.length + 1)
              (cfg .start (QLbl.sw s .clr0) w.2 ((encStateB q).reverse ++ o)
                (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 ss.length))
              (cfg .start prk w.2 ((encStateB q).reverse ++ o)
                (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
            have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
              (L := QLbl.sw s .clr0) (cont := prk) (d := Ctr.c0) hclr0 ss.length
              .start w.2 ((encStateB q).reverse ++ o)
              (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 ss.length) rfl
            rw [show ([] : List Unit) = List.replicate 0 () from rfl, cst_c0] at h
            exact h
          have hle : 2 * idxOf q + 4 ≤ L := by
            have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB q
            rw [hbits, List.length_append] at hxL
            omega
          have hpos : ss.length ≤ ss.length * (2 * L + 3) :=
            Nat.le_mul_of_pos_right _ (by omega)
          refine ⟨1 + 1 + (2 * idxOf q + 4) + (ss.length + 1), encStateB q, w.2, ?_, hbits, ?_⟩
          · simp only [List.length_cons]
            omega
          · exact RunsTo.trans (RunsTo.trans (RunsTo.trans hpop hdsp) hread) hclr
        | succ sk' =>
          have hk' : ss[sk']? = some q := by simpa using hk
          have hw2L : w.2.length ≤ L := by
            have hsound : x = (fDState s).enc a ++ w.2 := (fDState_valid s).sound a x w.2 h1'
            rw [hsound, List.length_append] at hxL
            omega
          obtain ⟨j1, c1, hj1, hsp1, hrun1⟩ :=
            a_skip s hsdsp L i j m ss.length sk' a x w.2 o hxL h1'
          obtain ⟨j2, c2, inp, hj2, hsp2, hrun2⟩ := ih w.2 y (c1.reverse ++ o) sk' q hw2L h2' hk'
          refine ⟨j1 + j2, c1 ++ c2, inp, ?_, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · rw [hsp1, hsp2, List.append_assoc]
          · have hchain := RunsTo.trans hrun1 hrun2
            rw [List.reverse_append, List.append_assoc]
            exact hchain

/-- **Every declared state has been checked**: the walk skips them all and the cursor's own
round begins. -/
theorem a_exh (s : Sweep) (hsdsp : clProgram (QLbl.sw s .sdsp)
      = loopCtr .skip (QLbl.tag (.st' s .dst) NPos.p1) (QLbl.sw s .kt1))
    (L i j m : Nat) :
    ∀ (ss : List (Nat ⊕ Nat)) (x y o : List Bool) (sk : Nat), x.length ≤ L →
      decCountB (fDState s).spec ss.length x = some (ss, y) →
      ∃ (jj : Nat) (c : List Bool), jj ≤ ss.length * (2 * L + 3) + 1 ∧ x = c ++ y ∧
        RunsTo clProgram jj
          (cfg .start (QLbl.lst (.ls' s .dstates) LPos.loop) x o
            (cst i j m (sk + ss.length) 0 0 0 0 0 ss.length))
          (cfg .start (QLbl.sw s .efin) y (c.reverse ++ o) (cst i j m sk 0 0 0 0 0 0)) := by
  intro ss
  induction ss with
  | nil =>
    intro x y o sk _ hc
    simp only [List.length_nil] at hc
    rw [decCountB] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    refine ⟨1, [], by simp, by simp, ?_⟩
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.lst (.ls' s .dstates) LPos.loop) (QLbl.sw s .sdsp) (QLbl.sw s .efin) Ctr.c0
      rfl .start x o (cst i j m (sk + 0) 0 0 0 0 0 0) rfl
    simpa using RunsTo.one h
  | cons a ss ih =>
    intro x y o sk hxL hc
    have hlen : (a :: ss).length = ss.length + 1 := by simp
    rw [hlen, decCountB] at hc
    have hmul : (ss.length + 1) * (2 * L + 3) = ss.length * (2 * L + 3) + (2 * L + 3) :=
      Nat.succ_mul ss.length (2 * L + 3)
    cases h1 : (fDState s).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fDState s).spec ss.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fDState s).spec x = some (a, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fDState s).spec ss.length w.2 = some (ss, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        have hw2L : w.2.length ≤ L := by
          have hsound : x = (fDState s).enc a ++ w.2 := (fDState_valid s).sound a x w.2 h1'
          rw [hsound, List.length_append] at hxL
          omega
        obtain ⟨j1, c1, hj1, hsp1, hrun1⟩ :=
          a_skip s hsdsp L i j m ss.length (sk + ss.length) a x w.2 o hxL h1'
        obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ := ih w.2 y (c1.reverse ++ o) sk hw2L h2'
        refine ⟨j1 + j2, c1 ++ c2, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · rw [hsp1, hsp2, List.append_assoc]
        · have hchain := RunsTo.trans hrun1 hrun2
          rw [hlen, show sk + (ss.length + 1) = sk + ss.length + 1 from by omega,
            List.reverse_append, List.append_assoc]
          exact hchain

/-! ## The membership scan: the checked edge's obligations as the table

The table is the obligation list of the **one** edge the round is checking, so the operation's
prelude depends on the round: it copies the edge index onto the skip countdown, walks the
fields, skips that many edges, and reads the checked edge's source and letter. Everything the
operation itself promises is unchanged — the key comes back, the encoding comes back whole, and
the flag counts the matches — because its counter base is arbitrary. -/

/-- The canonicality round's table scan is a table scan. -/
theorem tblCanon_ok :
    TblGenOk clProgram tblCanon encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf where
  hpark := rfl
  hrst2 := rfl
  htl1 := rfl
  htl2 := rfl
  hcmp := cmpState_ok .s7 (by decide) (by decide) (by decide)
  hitem := Work.itemOk_stateAt (M := clProgram) rfl rfl rfl rfl
  hfin := rfl

/-- The prelude's first step: the edge index onto the skip countdown, and back. -/
theorem b_dup (s : Sweep)
    (hdup : clProgram (QLbl.sw s .cdup) = dupStmt .idx .skip .bk3 (QLbl.sw s .cdup)
      (QLbl.sw s .ccp))
    (hcp : clProgram (QLbl.sw s .ccp) = copyStmt .bk3 .idx (QLbl.sw s .ccp)
      (QLbl.lst (.ls' s .states) LPos.l1))
    (i j m key tag fl : Nat) (x o : List Bool) :
    RunsTo clProgram (2 * i + 2)
      (cfg .start (QLbl.sw s .cdup) x o (cst i j m 0 0 0 key tag fl 0))
      (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) x o (cst i j m i 0 0 key tag fl 0)) := by
  have h1 := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := clProgram) hdup (by decide)
    (by decide) (by decide) i .start x o (cst i j m 0 0 0 key tag fl 0) rfl
  have e1 : cst i j m 0 0 0 key tag fl 0 Ctr.skip = ([] : List Unit) := rfl
  have e2 : cst i j m 0 0 0 key tag fl 0 Ctr.bk3 = ([] : List Unit) := rfl
  rw [e1, e2, cst_idx_nil, List.append_nil, cst_skip, cst_bk3] at h1
  have h2 := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := clProgram) hcp (by decide) i
    .start x o (cst 0 j m i i 0 key tag fl 0) rfl
  have e3 : cst 0 j m i i 0 key tag fl 0 Ctr.idx = ([] : List Unit) := rfl
  rw [e3, List.append_nil, cst_bk3_nil, cst_idx] at h2
  have := RunsTo.trans h1 h2
  rw [show 2 * i + 2 = (i + 1) + (i + 1) from by omega]
  exact this

/-- **The nested walk's prefix**: the states, the letters and all the rules are read by compiled
fields and the edges' count is loaded. Both of a round's traversals start this way. -/
theorem b_prefix (s : Sweep) (hs1 : s ≠ .s1) (hs2 : s ≠ .s2) (hs3 : s ≠ .s3)
    (hexit : (fRules s).exit = QLbl.lst (.ls' s .edges) LPos.l1)
    (hl2 : clProgram (QLbl.lst (.ls' s .edges) LPos.l2)
      = numSecondCtr .c0 (QLbl.lst (.ls' s .edges) LPos.l1)
        (QLbl.lst (.ls' s .edges) LPos.loop))
    {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) (i j m sk key tag fl : Nat)
    (o : List Bool) :
    ∃ (jj : Nat) (c x y : List Bool), jj ≤ 6 * bs.length + 2 ∧ bs = c ++ x ∧
      t.2.2.2.1.length ≤ bs.length ∧ x.length ≤ bs.length ∧
      decCountB (fEdge s).spec t.2.2.2.1.length x = some (t.2.2.2.1, y) ∧
      RunsTo clProgram jj
        (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs o (cst i j m sk 0 0 key tag fl 0))
        (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x (c.reverse ++ o)
          (cst i j m sk 0 0 key tag fl t.2.2.2.1.length)) := by
  obtain ⟨b1, b2, b3, b4, hs1', hs2', hs3', hs4'⟩ := query_edges h
  have hsound1 : bs = (fStates s).enc t.1 ++ b1 := (fStates_valid s).sound t.1 bs b1 hs1'
  have hsound2 : b1 = (fLetters s).enc t.2.1 ++ b2 := (fLetters_valid s).sound t.2.1 b1 b2 hs2'
  have hsound3 : b2 = (fRules s).enc t.2.2.1 ++ b3 :=
    (fRules_valid s hs1 hs2 hs3).sound t.2.2.1 b2 b3 hs3'
  have hr1 := (fStates_valid s).run t.1 bs b1 o (cst i j m sk 0 0 key tag fl 0) hs1'
    (fun d hd => cst_uses_states s i j m sk 0 key tag fl d hd)
  have hr2 := (fLetters_valid s).run t.2.1 b1 b2 (((fStates s).enc t.1).reverse ++ o)
    (cst i j m sk 0 0 key tag fl 0) hs2'
    (fun d hd => cst_uses_letters s i j m sk 0 key tag fl d hd)
  have hr3 := (fRules_valid s hs1 hs2 hs3).run t.2.2.1 b2 b3
    (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o))
    (cst i j m sk 0 0 key tag fl 0) hs3' (fun d hd => by
      revert hd
      cases d <;>
        simp [cst, cnb, wst, Clause.fRules, Clause.fRule, Clause.fTargets, Clause.fTarget,
          fListAt, fNumAt, prodF, listF, unaryF, usesOr, usesAdd, usesNone, lstCtr])
  rw [hexit] at hr3
  rw [show fQEdges.spec = decListB fQEdge.spec from rfl, decListB] at hs4'
  cases hn : Stage.decNatBits b3 with
  | none => simp [hn] at hs4'
  | some v =>
    simp only [hn] at hs4'
    have hlen : t.2.2.2.1.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length fQEdge.spec v.1 v.2 _ _ hs4'
    have hb3 : b3 = encNum v.1 ++ v.2 := Grammar.specNum_sound b3 v.1 v.2 hn
    have hpref : RunsTo clProgram (2 * v.1 + 2)
        (cfg .start (QLbl.lst (.ls' s .edges) LPos.l1) b3
          (((fRules s).enc t.2.2.1).reverse ++
            (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o)))
          (cst i j m sk 0 0 key tag fl 0))
        (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) v.2
          ((encNum v.1).reverse ++
            (((fRules s).enc t.2.2.1).reverse ++
              (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o))))
          (cst i j m sk 0 0 key tag fl v.1)) := by
      rw [hb3]
      have h' := numCtr_run (M := clProgram) (L1 := QLbl.lst (.ls' s .edges) LPos.l1)
        (L2 := QLbl.lst (.ls' s .edges) LPos.l2)
        (cont := QLbl.lst (.ls' s .edges) LPos.loop) (d := Ctr.c0) rfl hl2 v.1 v.2
        (((fRules s).enc t.2.2.1).reverse ++
          (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o)))
        (cst i j m sk 0 0 key tag fl 0)
      rw [cst_c0_val, show List.replicate 0 () = ([] : List Unit) from rfl,
        show List.replicate v.1 () ++ ([] : List Unit)
          = List.replicate v.1 () from List.append_nil _, cst_c0] at h'
      exact h'
    have hl1' : bs.length = ((fStates s).enc t.1).length + b1.length := by
      rw [hsound1, List.length_append]
    have hl2' : b1.length = ((fLetters s).enc t.2.1).length + b2.length := by
      rw [hsound2, List.length_append]
    have hl3' : b2.length = ((fRules s).enc t.2.2.1).length + b3.length := by
      rw [hsound3, List.length_append]
    have hl4' : b3.length = 2 * v.1 + 2 + v.2.length := by
      rw [hb3, List.length_append, Grammar.length_encNum]
    have hc1 : (fStates s).cost t.1 ≤ 2 * ((fStates s).enc t.1).length :=
      (fStates_valid s).cost_le t.1
    have hc2 : (fLetters s).cost t.2.1 ≤ 2 * ((fLetters s).enc t.2.1).length :=
      (fLetters_valid s).cost_le t.2.1
    have hc3 : (fRules s).cost t.2.2.1 ≤ 2 * ((fRules s).enc t.2.2.1).length :=
      (fRules_valid s hs1 hs2 hs3).cost_le t.2.2.1
    refine ⟨(fStates s).cost t.1 + (fLetters s).cost t.2.1 + (fRules s).cost t.2.2.1
        + (2 * v.1 + 2),
      (fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++ ((fRules s).enc t.2.2.1 ++ encNum v.1)),
      v.2, b4, by omega, ?_, by omega, by omega, ?_, ?_⟩
    · rw [hsound1, hsound2, hsound3, hb3]
      simp only [List.append_assoc]
    · rw [hlen]
      exact hs4'
    · rw [hlen]
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans hr1 hr2) hr3) hpref
      have hout : (encNum v.1).reverse ++
          (((fRules s).enc t.2.2.1).reverse ++
            (((fLetters s).enc t.2.1).reverse ++ (((fStates s).enc t.1).reverse ++ o)))
          = ((fStates s).enc t.1 ++ ((fLetters s).enc t.2.1 ++
              ((fRules s).enc t.2.2.1 ++ encNum v.1))).reverse ++ o := by
        simp only [List.reverse_append, List.append_assoc]
      rw [hout] at hchain
      exact hchain

/-- Skipping an edge on a canonicality traversal: the loop's tick, the dispatcher's tick, and
the whole edge read by the compiled field. -/
theorem b_skipEdge (L : Nat) (s : Sweep) (hs6 : s ≠ .s6) (tgt : QLbl)
    (hdsp : clProgram (QLbl.sw s .edsp) = loopCtr .skip (QLbl.tag (.st' s .es) NPos.p1) tgt)
    (hloop : clProgram (QLbl.lst (.ls' s .edges) LPos.loop)
      = loopCtr .c0 (QLbl.sw s .edsp) (QLbl.sw s .exh))
    (i j m key tag fl rem sk : Nat) (e : EdgeTuple) (x x' o : List Bool) (hxL : x.length ≤ L)
    (hspec : (fEdge s).spec x = some (e, x')) :
    ∃ (jj : Nat) (c : List Bool), jj ≤ 2 * L + 3 ∧ x = c ++ x' ∧
      RunsTo clProgram jj
        (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x o
          (cst i j m (sk + 1) 0 0 key tag fl (rem + 1)))
        (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x' (c.reverse ++ o)
          (cst i j m sk 0 0 key tag fl rem)) := by
  have hpop : RunsTo clProgram 1
      (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x o
        (cst i j m (sk + 1) 0 0 key tag fl (rem + 1)))
      (cfg .start (QLbl.sw s .edsp) x o (cst i j m (sk + 1) 0 0 key tag fl rem)) := by
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.lst (.ls' s .edges) LPos.loop) (QLbl.sw s .edsp) (QLbl.sw s .exh) Ctr.c0 hloop
      .start x o (cst i j m (sk + 1) 0 0 key tag fl (rem + 1)) (List.replicate rem ())
      (by rw [cst_c0_val]; exact List.replicate_succ ..)
    rw [cst_c0] at h
    exact RunsTo.one h
  have hdsp' : RunsTo clProgram 1
      (cfg .start (QLbl.sw s .edsp) x o (cst i j m (sk + 1) 0 0 key tag fl rem))
      (cfg .start (QLbl.tag (.st' s .es) NPos.p1) x o (cst i j m sk 0 0 key tag fl rem)) := by
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw s .edsp) (QLbl.tag (.st' s .es) NPos.p1) tgt
      Ctr.skip hdsp .start x o (cst i j m (sk + 1) 0 0 key tag fl rem) (List.replicate sk ())
      (by rw [cst_skip_val]; exact List.replicate_succ ..)
    rw [cst_skip] at h
    exact RunsTo.one h
  have hread := (fEdge_valid s hs6).run e x x' o (cst i j m sk 0 0 key tag fl rem) hspec
    (fun d hd => cst_uses_edge s i j m sk 0 key tag fl rem d hd)
  have hsound : x = (fEdge s).enc e ++ x' := (fEdge_valid s hs6).sound e x x' hspec
  have hcost : (fEdge s).cost e ≤ 2 * ((fEdge s).enc e).length := (fEdge_valid s hs6).cost_le e
  have hencle : ((fEdge s).enc e).length ≤ L := by
    rw [hsound, List.length_append] at hxL
    omega
  exact ⟨1 + 1 + (fEdge s).cost e, (fEdge s).enc e, by omega, hsound,
    RunsTo.trans (RunsTo.trans hpop hdsp') hread⟩

/-- **Locating the edge a round is checking**: the walk skips as many as the edge index says
and enters the next one at its own source label. -/
theorem b_locateEdge (L : Nat) (s : Sweep) (hs6 : s ≠ .s6) (tgt : QLbl)
    (hdsp : clProgram (QLbl.sw s .edsp) = loopCtr .skip (QLbl.tag (.st' s .es) NPos.p1) tgt)
    (hloop : clProgram (QLbl.lst (.ls' s .edges) LPos.loop)
      = loopCtr .c0 (QLbl.sw s .edsp) (QLbl.sw s .exh))
    (i j m key tag fl : Nat) :
    ∀ (es : List EdgeTuple) (x y o : List Bool) (sk : Nat) (e : EdgeTuple), x.length ≤ L →
      decCountB (fEdge s).spec es.length x = some (es, y) → es[sk]? = some e →
      ∃ (jj : Nat) (c inp rest : List Bool) (n : Nat), jj ≤ es.length * (2 * L + 3) + 2 ∧
        x = c ++ inp ∧ inp.length ≤ L ∧ (fEdge s).spec inp = some (e, rest) ∧ n = es.length - sk - 1 ∧
        RunsTo clProgram jj
          (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x o
            (cst i j m sk 0 0 key tag fl es.length))
          (cfg .start tgt inp (c.reverse ++ o) (cst i j m 0 0 0 key tag fl n)) := by
  intro es
  induction es with
  | nil => intro x y o sk e _ _ hk; simp at hk
  | cons a es ih =>
    intro x y o sk e hxL hc hk
    have hlen : (a :: es).length = es.length + 1 := by simp
    rw [hlen, decCountB] at hc
    have hmul : (es.length + 1) * (2 * L + 3) = es.length * (2 * L + 3) + (2 * L + 3) :=
      Nat.succ_mul es.length (2 * L + 3)
    cases h1 : (fEdge s).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fEdge s).spec es.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fEdge s).spec x = some (a, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fEdge s).spec es.length w.2 = some (es, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        cases sk with
        | zero =>
          have hki : e = a := by
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            exact hk.symm
          subst hki
          have hpop : RunsTo clProgram 1
              (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x o
                (cst i j m 0 0 0 key tag fl (es.length + 1)))
              (cfg .start (QLbl.sw s .edsp) x o (cst i j m 0 0 0 key tag fl es.length)) := by
            have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons
              (M := clProgram) (QLbl.lst (.ls' s .edges) LPos.loop) (QLbl.sw s .edsp)
              (QLbl.sw s .exh) Ctr.c0 hloop .start x o
              (cst i j m 0 0 0 key tag fl (es.length + 1)) (List.replicate es.length ())
              (by rw [cst_c0_val]; exact List.replicate_succ ..)
            rw [cst_c0] at h
            exact RunsTo.one h
          have hdsp' : RunsTo clProgram 1
              (cfg .start (QLbl.sw s .edsp) x o (cst i j m 0 0 0 key tag fl es.length))
              (cfg .start tgt x o (cst i j m 0 0 0 key tag fl es.length)) :=
            RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil
              (M := clProgram) (QLbl.sw s .edsp) (QLbl.tag (.st' s .es) NPos.p1) tgt Ctr.skip
              hdsp .start x o (cst i j m 0 0 0 key tag fl es.length) rfl)
          exact ⟨1 + 1, [], x, w.2, es.length, by omega, by simp, hxL, h1', by simp, by
            simpa using RunsTo.trans hpop hdsp'⟩
        | succ sk' =>
          have hk' : es[sk']? = some e := by simpa using hk
          have hw2L : w.2.length ≤ L := by
            have hsound : x = (fEdge s).enc a ++ w.2 := (fEdge_valid s hs6).sound a x w.2 h1'
            rw [hsound, List.length_append] at hxL
            omega
          obtain ⟨j1, c1, hj1, hsp1, hrun1⟩ :=
            b_skipEdge L s hs6 tgt hdsp hloop i j m key tag fl es.length sk' a x w.2 o hxL h1'
          obtain ⟨j2, c2, inp, rest, n, hj2, hsp2, hinpL, hspec2, hn, hrun2⟩ :=
            ih w.2 y (c1.reverse ++ o) sk' e hw2L h2' hk'
          refine ⟨j1 + j2, c1 ++ c2, inp, rest, n, ?_, ?_, hinpL, hspec2, ?_, ?_⟩
          · simp only [List.length_cons]
            omega
          · rw [hsp1, hsp2, List.append_assoc]
          · simp only [List.length_cons]
            omega
          · have hchain := RunsTo.trans hrun1 hrun2
            rw [hlen, List.reverse_append, List.append_assoc]
            exact hchain

/-- **The edges are exhausted**: an edge index past the last edge walks the whole list and
reaches the handover — which is how a query with no edges leaves the pass at once. -/
theorem b_exhEdges (L : Nat) (s : Sweep) (hs6 : s ≠ .s6) (tgt : QLbl)
    (hdsp : clProgram (QLbl.sw s .edsp) = loopCtr .skip (QLbl.tag (.st' s .es) NPos.p1) tgt)
    (hloop : clProgram (QLbl.lst (.ls' s .edges) LPos.loop)
      = loopCtr .c0 (QLbl.sw s .edsp) (QLbl.sw s .exh))
    (i j m key tag fl : Nat) :
    ∀ (es : List EdgeTuple) (x y o : List Bool) (sk : Nat), x.length ≤ L →
      decCountB (fEdge s).spec es.length x = some (es, y) →
      ∃ (jj : Nat) (c : List Bool), jj ≤ es.length * (2 * L + 3) + 1 ∧ x = c ++ y ∧
        RunsTo clProgram jj
          (cfg .start (QLbl.lst (.ls' s .edges) LPos.loop) x o
            (cst i j m (sk + es.length) 0 0 key tag fl es.length))
          (cfg .start (QLbl.sw s .exh) y (c.reverse ++ o) (cst i j m sk 0 0 key tag fl 0)) := by
  intro es
  induction es with
  | nil =>
    intro x y o sk _ hc
    simp only [List.length_nil] at hc
    rw [decCountB] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    refine ⟨1, [], by simp, by simp, ?_⟩
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.lst (.ls' s .edges) LPos.loop) (QLbl.sw s .edsp) (QLbl.sw s .exh) Ctr.c0 hloop
      .start x o (cst i j m (sk + 0) 0 0 key tag fl 0) rfl
    simpa using RunsTo.one h
  | cons a es ih =>
    intro x y o sk hxL hc
    have hlen : (a :: es).length = es.length + 1 := by simp
    rw [hlen, decCountB] at hc
    have hmul : (es.length + 1) * (2 * L + 3) = es.length * (2 * L + 3) + (2 * L + 3) :=
      Nat.succ_mul es.length (2 * L + 3)
    cases h1 : (fEdge s).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fEdge s).spec es.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fEdge s).spec x = some (a, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fEdge s).spec es.length w.2 = some (es, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        have hw2L : w.2.length ≤ L := by
          have hsound : x = (fEdge s).enc a ++ w.2 := (fEdge_valid s hs6).sound a x w.2 h1'
          rw [hsound, List.length_append] at hxL
          omega
        obtain ⟨j1, c1, hj1, hsp1, hrun1⟩ :=
          b_skipEdge L s hs6 tgt hdsp hloop i j m key tag fl es.length (sk + es.length) a x w.2 o
            hxL h1'
        obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ := ih w.2 y (c1.reverse ++ o) sk hw2L h2'
        refine ⟨j1 + j2, c1 ++ c2, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · rw [hsp1, hsp2, List.append_assoc]
        · have hchain := RunsTo.trans hrun1 hrun2
          rw [hlen, show sk + (es.length + 1) = sk + es.length + 1 from by omega,
            List.reverse_append, List.append_assoc]
          exact hchain

/-- **The checked edge's own prefix**: its source and letter are read plainly and the outer
list's remaining count is dropped, so the scan sees its obligation list as the table. -/
theorem b_target (s : Sweep) (hs6 : s ≠ .s6)
    (hqen : numCont (.sn' s .qen) = QLbl.num (.sn' s .qew) NPos.p1)
    (hqc0 : clProgram (QLbl.sw s .qc0) = clearStmt .c0 (QLbl.sw s .qc0) (QLbl.sw s .tl1))
    (L i j m key tag fl n : Nat) (e : EdgeTuple) (x rest o : List Bool)
    (hxL : x.length ≤ L) (hn : n ≤ L) (hspec : (fEdge s).spec x = some (e, rest)) :
    ∃ (c mid : List Bool) (p : Nat), p ≤ 5 * L + 1 ∧ x = c ++ mid ∧
      mid = encNum e.2.2.length ++ (e.2.2.flatMap encStateB ++ rest) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.tag (.st' s .qes) NPos.p1) x o (cst i j m 0 0 0 key tag fl n))
        (cfg .start (QLbl.sw s .tl1) mid (c.reverse ++ o) (cst i j m 0 0 0 key tag fl 0)) := by
  obtain ⟨m1, m2, hs1, hb1, hs2, hb2, hs3⟩ := edge_parts s hspec
  have hrun0 := (fQSource_valid s).run e.1 x m1 o (cst i j m 0 0 0 key tag fl n) hs1
    (fun d hd => cst_uses_qsource s i j m 0 0 0 key tag fl n d hd)
  have hsrc : RunsTo clProgram ((fQSource s).cost e.1)
      (cfg .start (QLbl.tag (.st' s .qes) NPos.p1) x o (cst i j m 0 0 0 key tag fl n))
      (cfg .start (QLbl.num (.sn' s .qew) NPos.p1) m1 ((encStateB e.1).reverse ++ o)
        (cst i j m 0 0 0 key tag fl n)) := by
    rw [show (fQSource s).exit = numCont (.sn' s .qen) from rfl, hqen] at hrun0
    exact hrun0
  have hletField : Valid clProgram (unaryF (QLbl.num (.sn' s .qew) NPos.p1)
      (QLbl.sw s .qc0)) :=
    Grammar.unaryF_valid (QLbl.num (.sn' s .qew) NPos.p1) (QLbl.num (.sn' s .qew) NPos.p2)
      (QLbl.sw s .qc0) rfl rfl
  have hlet : RunsTo clProgram (2 * e.2.1 + 2)
      (cfg .start (QLbl.num (.sn' s .qew) NPos.p1) m1 ((encStateB e.1).reverse ++ o)
        (cst i j m 0 0 0 key tag fl n))
      (cfg .start (QLbl.sw s .qc0) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
        (cst i j m 0 0 0 key tag fl n)) :=
    hletField.run e.2.1 m1 m2 ((encStateB e.1).reverse ++ o) (cst i j m 0 0 0 key tag fl n) hs2
      (fun d hd => by simp [unaryF, usesNone] at hd)
  have hclr : RunsTo clProgram (n + 1)
      (cfg .start (QLbl.sw s .qc0) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
        (cst i j m 0 0 0 key tag fl n))
      (cfg .start (QLbl.sw s .tl1) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
        (cst i j m 0 0 0 key tag fl 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw s .qc0) (cont := QLbl.sw s .tl1) (d := Ctr.c0) hqc0 n .start m2
      ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
      (cst i j m 0 0 0 key tag fl n) rfl
    rw [cst_c0_nil] at h
    exact h
  have hm2 : m2 = encNum e.2.2.length ++ (e.2.2.flatMap encStateB ++ rest) := by
    have h := (fEObs_valid s hs6).sound e.2.2 m2 rest hs3
    rw [show (fEObs s).enc = encListB encStateB from rfl, encListB, List.append_assoc] at h
    exact h
  have hsrcle : 2 * idxOf e.1 + 4 ≤ L := by
    have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB e.1
    rw [hb1, List.length_append] at hxL
    omega
  have hletle : 2 * e.2.1 + 2 ≤ L := by
    have h2 : (encNum e.2.1).length = 2 * e.2.1 + 2 := Grammar.length_encNum e.2.1
    rw [hb1, List.length_append] at hxL
    rw [hb2, List.length_append] at hxL
    omega
  have hcost : (fQSource s).cost e.1 ≤ 2 * idxOf e.1 + 4 := by
    cases e.1 <;>
      simp [Clause.fQSource, fStateAt, fNumAt, tagF, unaryF, costTag, costNum, idxOf] <;> omega
  refine ⟨encStateB e.1 ++ encNum e.2.1, m2,
    (fQSource s).cost e.1 + (2 * e.2.1 + 2) + (n + 1), by omega, ?_, hm2, ?_⟩
  · rw [hb1, hb2, List.append_assoc]
  · have hchain := RunsTo.trans (RunsTo.trans hsrc hlet) hclr
    rw [List.reverse_append, List.append_assoc]
    exact hchain

/-- **The round's prelude**, whole: the edge index onto the countdown, the fields, the edges it
skips and the checked edge's prefix — ending where the table's length prefix is read, with the
counters exactly as it found them. -/
theorem b_prelude (s : Sweep) (hs6 : s ≠ .s6) (hs1 : s ≠ .s1) (hs2 : s ≠ .s2) (hs3 : s ≠ .s3)
    (hexit : (fRules s).exit = QLbl.lst (.ls' s .edges) LPos.l1)
    (hl2 : clProgram (QLbl.lst (.ls' s .edges) LPos.l2)
      = numSecondCtr .c0 (QLbl.lst (.ls' s .edges) LPos.l1)
        (QLbl.lst (.ls' s .edges) LPos.loop))
    (hdsp : clProgram (QLbl.sw s .edsp) = loopCtr .skip (QLbl.tag (.st' s .es) NPos.p1)
      (QLbl.tag (.st' s .qes) NPos.p1))
    (hloop : clProgram (QLbl.lst (.ls' s .edges) LPos.loop)
      = loopCtr .c0 (QLbl.sw s .edsp) (QLbl.sw s .exh))
    (hqen : numCont (.sn' s .qen) = QLbl.num (.sn' s .qew) NPos.p1)
    (hqc0 : clProgram (QLbl.sw s .qc0) = clearStmt .c0 (QLbl.sw s .qc0) (QLbl.sw s .tl1))
    {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m key tag fl ix : Nat) (hixle : ix ≤ bs.length)
    (hdup : RunsTo clProgram (2 * ix + 2)
      (cfg .start (QLbl.sw s .cdup) bs [] (cst i j m 0 0 0 key tag fl 0))
      (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs []
        (cst i j m ix 0 0 key tag fl 0)))
    (e : EdgeTuple) (he : t.2.2.2.1[ix]? = some e) :
    ∃ (p : Nat) (pre mid r1 : List Bool),
      p ≤ bs.length * (2 * bs.length + 3) + (14 * bs.length + 10) ∧ bs = pre ++ mid ∧
      mid = encNum e.2.2.length ++ (e.2.2.flatMap encStateB ++ r1) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw s .cdup) bs [] (cst i j m 0 0 0 key tag fl 0))
        (cfg .start (QLbl.sw s .tl1) mid pre.reverse (cst i j m 0 0 0 key tag fl 0)) := by
  have hi : ix ≤ bs.length := hixle
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hesle, hx1L, hc1, hrun1⟩ :=
    b_prefix s hs1 hs2 hs3 hexit hl2 h i j m ix key tag fl []
  obtain ⟨j2, c2, inp, rest, n, hj2, hsp2, hinpL, hspec2, hn, hrun2⟩ :=
    b_locateEdge bs.length s hs6 (QLbl.tag (.st' s .qes) NPos.p1) hdsp hloop i j m key tag fl
      t.2.2.2.1 x1 y1 (c1.reverse ++ []) ix e hx1L hc1 he
  obtain ⟨c3, mid, p3, hp3, hsp3, hmid, hrun3⟩ :=
    b_target s hs6 hqen hqc0 bs.length i j m key tag fl n e inp rest
      (c2.reverse ++ (c1.reverse ++ [])) hinpL (by omega) hspec2
  have hmul : t.2.2.2.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hesle
  refine ⟨2 * ix + 2 + j1 + j2 + p3, c1 ++ (c2 ++ c3), mid, rest, by omega, ?_, hmid, ?_⟩
  · rw [hbs1, hsp2, hsp3]
    simp only [List.append_assoc]
  · have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans hdup hrun1) hrun2) hrun3
    have hout : c3.reverse ++ (c2.reverse ++ (c1.reverse ++ []))
        = (c1 ++ (c2 ++ c3)).reverse := by
      simp only [List.reverse_append, List.append_assoc, List.append_nil]
    rw [hout] at hchain
    exact hchain

/-- **The membership scan, as the round calls it**: from the parked configuration, with the
declared state tallied as the key, the flag comes back holding exactly how many of the checked
edge's obligations are that state — the encoding whole, the three indices untouched. -/
theorem b_scan (s : Sweep) (hs6 : s ≠ .s6) (hs1 : s ≠ .s1) (hs2 : s ≠ .s2) (hs3 : s ≠ .s3)
    (hexit : (fRules s).exit = QLbl.lst (.ls' s .edges) LPos.l1)
    (hl2 : clProgram (QLbl.lst (.ls' s .edges) LPos.l2)
      = numSecondCtr .c0 (QLbl.lst (.ls' s .edges) LPos.l1)
        (QLbl.lst (.ls' s .edges) LPos.loop))
    (hdsp : clProgram (QLbl.sw s .edsp) = loopCtr .skip (QLbl.tag (.st' s .es) NPos.p1)
      (QLbl.tag (.st' s .qes) NPos.p1))
    (hloop : clProgram (QLbl.lst (.ls' s .edges) LPos.loop)
      = loopCtr .c0 (QLbl.sw s .edsp) (QLbl.sw s .exh))
    (hqen : numCont (.sn' s .qen) = QLbl.num (.sn' s .qew) NPos.p1)
    (hqc0 : clProgram (QLbl.sw s .qc0) = clearStmt .c0 (QLbl.sw s .qc0) (QLbl.sw s .tl1))
    (htbl : TblGenOk clProgram (tblPair s) encStateB (fun x => 2 * idxOf x + 4) idxOf tagOf)
    {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (k : Nat ⊕ Nat) (hk : idxOf k ≤ bs.length) (ix : Nat)
    (hixle : ix ≤ bs.length)
    (hdup : RunsTo clProgram (2 * ix + 2)
      (cfg .start (QLbl.sw s .cdup) bs [] (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0))
      (cfg .start (QLbl.lst (.ls' s .states) LPos.l1) bs []
        (cst i j m ix 0 0 (idxOf k) (tagOf k) 0 0)))
    (e : EdgeTuple) (he : t.2.2.2.1[ix]? = some e) (inp o : List Bool)
    (hsplit : o.reverse ++ inp = bs) :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (14 * bs.length + 10)
        + (bs.length + 1) * (10 * bs.length + 44) + (5 * bs.length + 5) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw s .park) inp o (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0))
        (cfg .start (QLbl.sw s .rvd) [] bs.reverse
          (cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k e.2.2) 0)) := by
  have hmem : e ∈ t.2.2.2.1 := List.mem_of_getElem? he
  have hedge := edge_bits h e hmem
  obtain ⟨p, pre, mid, r1, hp, hbs, hmid, hpre⟩ :=
    b_prelude s hs6 hs1 hs2 hs3 hexit hl2 hdsp hloop hqen hqc0 h i j m (idxOf k) (tagOf k) 0 ix
      hixle hdup e he
  have hobsle : ∀ y ∈ e.2.2.map idxOf, y ≤ bs.length := by
    intro y hy
    obtain ⟨x, hx, hxy⟩ := List.mem_map.1 hy
    have h1 := eob_bits e x hx
    omega
  have hoble : e.2.2.length ≤ bs.length := by
    have h1 : (encListB encStateB e.2.2).length ≤ (fQEdge.enc e).length := by
      have h2 : (fQEdge.enc e).length
          = (encStateB e.1).length + ((encNum e.2.1).length
            + (encListB encStateB e.2.2).length) := by
        simp only [show fQEdge.enc = encProd encStateB (encProd encNum (encListB encStateB))
          from rfl, encProd, List.length_append]
      omega
    have h3 : (encListB encStateB e.2.2).length
        = (encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length := by
      rw [encListB, List.length_append]
    have h4 : (encNum e.2.2.length).length = 2 * e.2.2.length + 2 :=
      Grammar.length_encNum e.2.2.length
    omega
  obtain ⟨p2, hp2, hrun⟩ := Table.table_scan_gen (base := cnb i j m 0 0 0) (tblPair s)
    htbl k e.2.2 bs pre mid r1 inp o p 0 hbs hmid hsplit (by
      rw [show wkey (cnb i j m 0 0 0) k 0 0 = cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0 from rfl]
      exact hpre)
  have hscan : scanBoundG (idxOf k) (e.2.2.map idxOf)
      ≤ ((e.2.2.map idxOf).length + 1) * (10 * bs.length + 44) :=
    Work.scanBoundG_le (idxOf k) bs.length hk (e.2.2.map idxOf) hobsle
  have hlenmap : (e.2.2.map idxOf).length = e.2.2.length := List.length_map ..
  have hmul : (e.2.2.length + 1) * (10 * bs.length + 44)
      ≤ (bs.length + 1) * (10 * bs.length + 44) :=
    Nat.mul_le_mul_right _ (by omega)
  refine ⟨p2, by rw [hlenmap] at hscan; omega, ?_⟩
  rw [show wkey (cnb i j m 0 0 0) k 0 0 = cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0 from rfl,
    show (0 + countHits (idxOf k) (tagOf k) idxOf tagOf e.2.2)
      = countMatches k e.2.2 from by rw [Nat.zero_add, Work.countHits_state],
    show wkey (cnb i j m 0 0 0) k (countMatches k e.2.2) 0
      = cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k e.2.2) 0 from rfl] at hrun
  exact hrun

/-! ## The compare traversal: the obligation at the cursor

The same prefix as the scan's prelude, and then the checked edge's obligation list walked with
the **cursor** as its countdown. Where the cursor lands, the round either compares the
obligation against the key — a one-item table scan — or, in the round that ends an edge, finds
the list exhausted, which is what makes the cursor come out even. -/

/-- The compare traversal's entry: the encoding comes back and the edge index goes onto the
countdown. -/
theorem c_enter (i j m key tag fl : Nat) (bs : List Bool) :
    RunsTo clProgram (bs.length + 1 + (2 * i + 2))
      (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse (cst i j m 0 0 0 key tag fl 0))
      (cfg .start (QLbl.lst (.ls' .s8 .states) LPos.l1) bs [] (cst i j m i 0 0 key tag fl 0)) := by
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse (cst i j m 0 0 0 key tag fl 0))
      (cfg .start (QLbl.sw .s8 .cdup) bs [] (cst i j m 0 0 0 key tag fl 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s7 .crst) (cont := QLbl.sw .s8 .cdup) rfl bs.reverse .start []
      (cst i j m 0 0 0 key tag fl 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
    exact h
  exact RunsTo.trans hrst (b_dup .s8 rfl rfl i j m key tag fl bs [])

/-- **The checked edge's prefix, on the compare traversal**: its source and letter read plainly,
the cursor copied onto the countdown, and its obligation list's count loaded. -/
theorem c_target (L i j m key tag fl n : Nat) (e : EdgeTuple) (x rest o : List Bool)
    (hxL : x.length ≤ L) (hspec : (fEdge .s8).spec x = some (e, rest)) :
    ∃ (c m3 : List Bool) (p : Nat), p ≤ 4 * L + 2 * m + 6 ∧ x = c ++ m3 ∧
      m3.length ≤ L ∧ decCountB (fQOb .s8).spec e.2.2.length m3 = some (e.2.2, rest) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.tag (.st' .s8 .qes) NPos.p1) x o (cst i j m 0 0 0 key tag fl n))
        (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) m3 (c.reverse ++ o)
          (cst i j m m 0 e.2.2.length key tag fl n)) := by
  obtain ⟨m1, m2, hs1, hb1, hs2, hb2, hs3⟩ := edge_parts .s8 hspec
  have hsrc : RunsTo clProgram ((fQSource .s8).cost e.1)
      (cfg .start (QLbl.tag (.st' .s8 .qes) NPos.p1) x o (cst i j m 0 0 0 key tag fl n))
      (cfg .start (QLbl.num (.sn' .s8 .qew) NPos.p1) m1 ((encStateB e.1).reverse ++ o)
        (cst i j m 0 0 0 key tag fl n)) :=
    (fQSource_valid .s8).run e.1 x m1 o (cst i j m 0 0 0 key tag fl n) hs1
      (fun d hd => cst_uses_qsource .s8 i j m 0 0 0 key tag fl n d hd)
  have hletField : Valid clProgram (unaryF (QLbl.num (.sn' .s8 .qew) NPos.p1)
      (QLbl.sw .s8 .qc0)) :=
    Grammar.unaryF_valid (QLbl.num (.sn' .s8 .qew) NPos.p1) (QLbl.num (.sn' .s8 .qew) NPos.p2)
      (QLbl.sw .s8 .qc0) rfl rfl
  have hlet : RunsTo clProgram (2 * e.2.1 + 2)
      (cfg .start (QLbl.num (.sn' .s8 .qew) NPos.p1) m1 ((encStateB e.1).reverse ++ o)
        (cst i j m 0 0 0 key tag fl n))
      (cfg .start (QLbl.sw .s8 .qc0) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
        (cst i j m 0 0 0 key tag fl n)) :=
    hletField.run e.2.1 m1 m2 ((encStateB e.1).reverse ++ o) (cst i j m 0 0 0 key tag fl n) hs2
      (fun d hd => by simp [unaryF, usesNone] at hd)
  -- the cursor onto the countdown, and back
  have hdupM : RunsTo clProgram (m + 1)
      (cfg .start (QLbl.sw .s8 .qc0) m2 ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
        (cst i j m 0 0 0 key tag fl n))
      (cfg .start (QLbl.sw .s8 .cpM) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
        (cst i j 0 m m 0 key tag fl n)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := clProgram)
      (L := QLbl.sw .s8 .qc0) (cont := QLbl.sw .s8 .cpM) (src := Ctr.cur) (d₁ := Ctr.skip)
      (d₂ := Ctr.bk3) rfl (by decide) (by decide) (by decide) m .start m2
      ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
      (cst i j m 0 0 0 key tag fl n) rfl
    have e1 : cst i j m 0 0 0 key tag fl n Ctr.skip = ([] : List Unit) := rfl
    have e2 : cst i j m 0 0 0 key tag fl n Ctr.bk3 = ([] : List Unit) := rfl
    rw [e1, e2, cst_cur_nil, List.append_nil, cst_skip, cst_bk3] at h
    exact h
  have hcpM : RunsTo clProgram (m + 1)
      (cfg .start (QLbl.sw .s8 .cpM) m2 ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
        (cst i j 0 m m 0 key tag fl n))
      (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.l1) m2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
        (cst i j m m 0 0 key tag fl n)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := clProgram)
      (L := QLbl.sw .s8 .cpM) (cont := QLbl.lst (.ls' .s8 .qetargets) LPos.l1) (src := Ctr.bk3)
      (dst := Ctr.cur) rfl (by decide) m .start m2
      ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
      (cst i j 0 m m 0 key tag fl n) rfl
    have e3 : cst i j 0 m m 0 key tag fl n Ctr.cur = ([] : List Unit) := rfl
    rw [e3, List.append_nil, cst_bk3_nil, cst_cur] at h
    exact h
  -- the obligation list's count
  rw [show (fEObs .s8).spec = decListB (fQOb .s8).spec from rfl, decListB] at hs3
  cases hn : Stage.decNatBits m2 with
  | none => simp [hn] at hs3
  | some v =>
    simp only [hn] at hs3
    have hlen : e.2.2.length = v.1 :=
      Silmaril.Proofs.Computability.Pds.Grammar.decCountB_length (fQOb .s8).spec v.1 v.2 _ _ hs3
    have hm2 : m2 = encNum v.1 ++ v.2 := Grammar.specNum_sound m2 v.1 v.2 hn
    have hcount : RunsTo clProgram (2 * v.1 + 2)
        (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.l1) m2
          ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
          (cst i j m m 0 0 key tag fl n))
        (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) v.2
          ((encNum v.1).reverse ++
            ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o)))
          (cst i j m m 0 v.1 key tag fl n)) := by
      rw [hm2]
      have h' := numCtr_run (M := clProgram)
        (L1 := QLbl.lst (.ls' .s8 .qetargets) LPos.l1)
        (L2 := QLbl.lst (.ls' .s8 .qetargets) LPos.l2)
        (cont := QLbl.lst (.ls' .s8 .qetargets) LPos.loop) (d := Ctr.c1) rfl rfl v.1 v.2
        ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
        (cst i j m m 0 0 key tag fl n)
      rw [cst_c1_val, show List.replicate 0 () = ([] : List Unit) from rfl,
        show List.replicate v.1 () ++ ([] : List Unit)
          = List.replicate v.1 () from List.append_nil _, cst_c1] at h'
      exact h'
    have hsrcle : 2 * idxOf e.1 + 4 ≤ L := by
      have h2 := Silmaril.Proofs.Computability.Pds.Work.length_encStateB e.1
      rw [hb1, List.length_append] at hxL
      omega
    have hletle : 2 * e.2.1 + 2 ≤ L := by
      have h2 : (encNum e.2.1).length = 2 * e.2.1 + 2 := Grammar.length_encNum e.2.1
      rw [hb1, List.length_append] at hxL
      rw [hb2, List.length_append] at hxL
      omega
    have hvle : 2 * v.1 + 2 ≤ L := by
      have h2 : (encNum v.1).length = 2 * v.1 + 2 := Grammar.length_encNum v.1
      rw [hb1, List.length_append] at hxL
      rw [hb2, List.length_append] at hxL
      rw [hm2, List.length_append] at hxL
      omega
    have hv2L : v.2.length ≤ L := by
      have h2 : (encNum v.1).length = 2 * v.1 + 2 := Grammar.length_encNum v.1
      rw [hb1, List.length_append] at hxL
      rw [hb2, List.length_append] at hxL
      rw [hm2, List.length_append] at hxL
      omega
    have hcost : (fQSource .s8).cost e.1 ≤ 2 * idxOf e.1 + 4 := by
      cases e.1 <;>
        simp [Clause.fQSource, fStateAt, fNumAt, tagF, unaryF, costTag, costNum, idxOf] <;> omega
    refine ⟨encStateB e.1 ++ (encNum e.2.1 ++ encNum v.1), v.2,
      (fQSource .s8).cost e.1 + (2 * e.2.1 + 2) + (m + 1) + (m + 1) + (2 * v.1 + 2), by omega,
      ?_, hv2L, ?_, ?_⟩
    · rw [hb1, hb2, hm2]
      simp only [List.append_assoc]
    · rw [hlen]
      exact hs3
    · rw [hlen]
      have hchain := RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hsrc hlet) hdupM)
        hcpM) hcount
      have hout : (encNum v.1).reverse ++
          ((encNum e.2.1).reverse ++ ((encStateB e.1).reverse ++ o))
          = (encStateB e.1 ++ (encNum e.2.1 ++ encNum v.1)).reverse ++ o := by
        simp only [List.reverse_append, List.append_assoc]
      rw [hout] at hchain
      exact hchain

/-- Skipping an obligation before the cursor. -/
theorem c_skipOb (L i j m key tag fl n0 n1 sk : Nat) (a : Nat ⊕ Nat) (x x' o : List Bool)
    (hxL : x.length ≤ L) (hspec : (fQOb .s8).spec x = some (a, x')) :
    ∃ (p : Nat) (c : List Bool), p ≤ 2 * L + 3 ∧ x = c ++ x' ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) x o
          (cst i j m (sk + 1) 0 (n1 + 1) key tag fl n0))
        (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) x' (c.reverse ++ o)
          (cst i j m sk 0 n1 key tag fl n0)) := by
  have hpop : RunsTo clProgram 1
      (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) x o
        (cst i j m (sk + 1) 0 (n1 + 1) key tag fl n0))
      (cfg .start (QLbl.sw .s8 .tdsp) x o (cst i j m (sk + 1) 0 n1 key tag fl n0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) (QLbl.sw .s8 .tdsp) (QLbl.sw .s8 .qex) Ctr.c1
      rfl .start x o (cst i j m (sk + 1) 0 (n1 + 1) key tag fl n0) (List.replicate n1 ())
      (by rw [cst_c1_val]; exact List.replicate_succ ..)
    rw [cst_c1] at h
    exact RunsTo.one h
  have hdsp : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .tdsp) x o (cst i j m (sk + 1) 0 n1 key tag fl n0))
      (cfg .start (QLbl.tag (.st' .s8 .qets) NPos.p1) x o
        (cst i j m sk 0 n1 key tag fl n0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s8 .tdsp) (QLbl.tag (.st' .s8 .qets) NPos.p1) (QLbl.sw .s8 .qtee) Ctr.skip rfl
      .start x o (cst i j m (sk + 1) 0 n1 key tag fl n0) (List.replicate sk ())
      (by rw [cst_skip_val]; exact List.replicate_succ ..)
    rw [cst_skip] at h
    exact RunsTo.one h
  have hread := (fQOb_valid .s8).run a x x' o (cst i j m sk 0 n1 key tag fl n0) hspec
    (fun d hd => by
      revert hd
      cases d <;>
        simp [cst, cnb, wst, Clause.fQOb, fStateAt, fNumAt, tagF, unaryF, usesOr, usesNone])
  have hsound : x = (fQOb .s8).enc a ++ x' := (fQOb_valid .s8).sound a x x' hspec
  have hcost : (fQOb .s8).cost a ≤ 2 * ((fQOb .s8).enc a).length := (fQOb_valid .s8).cost_le a
  have hencle : ((fQOb .s8).enc a).length ≤ L := by
    rw [hsound, List.length_append] at hxL
    omega
  exact ⟨1 + 1 + (fQOb .s8).cost a, (fQOb .s8).enc a, by omega, hsound,
    RunsTo.trans (RunsTo.trans hpop hdsp) hread⟩

/-- **The obligation at the cursor**: the walk skips as many as the cursor says and stops with
that obligation's bits unread, which is the one-item table the compare scans. -/
theorem c_locateOb (L i j m key tag fl n0 : Nat) :
    ∀ (os : List (Nat ⊕ Nat)) (x y o : List Bool) (sk : Nat) (ob : Nat ⊕ Nat), x.length ≤ L →
      decCountB (fQOb .s8).spec os.length x = some (os, y) → os[sk]? = some ob →
      ∃ (p : Nat) (c inp rest : List Bool), p ≤ os.length * (2 * L + 3) + 2 ∧ x = c ++ inp ∧
        inp = encStateB ob ++ rest ∧
        RunsTo clProgram p
          (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) x o
            (cst i j m sk 0 os.length key tag fl n0))
          (cfg .start (QLbl.sw .s8 .qtee) inp (c.reverse ++ o)
            (cst i j m 0 0 (os.length - sk - 1) key tag fl n0)) := by
  intro os
  induction os with
  | nil => intro x y o sk ob _ _ hk; simp at hk
  | cons a os ih =>
    intro x y o sk ob hxL hc hk
    have hlen : (a :: os).length = os.length + 1 := by simp
    rw [hlen, decCountB] at hc
    have hmul : (os.length + 1) * (2 * L + 3) = os.length * (2 * L + 3) + (2 * L + 3) :=
      Nat.succ_mul os.length (2 * L + 3)
    cases h1 : (fQOb .s8).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fQOb .s8).spec os.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fQOb .s8).spec x = some (a, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fQOb .s8).spec os.length w.2 = some (os, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        cases sk with
        | zero =>
          have hki : ob = a := by
            simp only [List.getElem?_cons_zero, Option.some.injEq] at hk
            exact hk.symm
          subst hki
          have hpop : RunsTo clProgram 1
              (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) x o
                (cst i j m 0 0 (os.length + 1) key tag fl n0))
              (cfg .start (QLbl.sw .s8 .tdsp) x o
                (cst i j m 0 0 os.length key tag fl n0)) := by
            have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons
              (M := clProgram) (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) (QLbl.sw .s8 .tdsp)
              (QLbl.sw .s8 .qex) Ctr.c1 rfl .start x o
              (cst i j m 0 0 (os.length + 1) key tag fl n0) (List.replicate os.length ())
              (by rw [cst_c1_val]; exact List.replicate_succ ..)
            rw [cst_c1] at h
            exact RunsTo.one h
          have hdsp : RunsTo clProgram 1
              (cfg .start (QLbl.sw .s8 .tdsp) x o (cst i j m 0 0 os.length key tag fl n0))
              (cfg .start (QLbl.sw .s8 .qtee) x o
                (cst i j m 0 0 os.length key tag fl n0)) :=
            RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil
              (M := clProgram) (QLbl.sw .s8 .tdsp) (QLbl.tag (.st' .s8 .qets) NPos.p1)
              (QLbl.sw .s8 .qtee) Ctr.skip rfl .start x o
              (cst i j m 0 0 os.length key tag fl n0) rfl)
          have hbits : x = encStateB ob ++ w.2 := (fQOb_valid .s8).sound ob x w.2 h1'
          refine ⟨1 + 1, [], x, w.2, by omega, by simp, hbits, ?_⟩
          simp only [List.length_cons, List.reverse_nil, List.nil_append]
          exact RunsTo.trans hpop hdsp
        | succ sk' =>
          have hk' : os[sk']? = some ob := by simpa using hk
          have hw2L : w.2.length ≤ L := by
            have hsound : x = (fQOb .s8).enc a ++ w.2 := (fQOb_valid .s8).sound a x w.2 h1'
            rw [hsound, List.length_append] at hxL
            omega
          obtain ⟨j1, c1, hj1, hsp1, hrun1⟩ :=
            c_skipOb L i j m key tag fl n0 os.length sk' a x w.2 o hxL h1'
          obtain ⟨j2, c2, inp, rest, hj2, hsp2, hinp, hrun2⟩ :=
            ih w.2 y (c1.reverse ++ o) sk' ob hw2L h2' hk'
          refine ⟨j1 + j2, c1 ++ c2, inp, rest, ?_, ?_, hinp, ?_⟩
          · simp only [List.length_cons]
            omega
          · rw [hsp1, hsp2, List.append_assoc]
          · have hchain := RunsTo.trans hrun1 hrun2
            simp only [List.length_cons, Nat.succ_sub_succ_eq_sub] at hchain ⊢
            rw [List.reverse_append, List.append_assoc]
            exact hchain

/-- **The obligations are exhausted**: a cursor at or past the end walks the whole list, and
what is left of the countdown says by how much it overran. -/
theorem c_exhObs (L i j m key tag fl n0 : Nat) :
    ∀ (os : List (Nat ⊕ Nat)) (x y o : List Bool) (sk : Nat), x.length ≤ L →
      decCountB (fQOb .s8).spec os.length x = some (os, y) →
      ∃ (p : Nat) (c : List Bool), p ≤ os.length * (2 * L + 3) + 1 ∧ x = c ++ y ∧
        RunsTo clProgram p
          (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) x o
            (cst i j m (sk + os.length) 0 os.length key tag fl n0))
          (cfg .start (QLbl.sw .s8 .qex) y (c.reverse ++ o)
            (cst i j m sk 0 0 key tag fl n0)) := by
  intro os
  induction os with
  | nil =>
    intro x y o sk _ hc
    simp only [List.length_nil] at hc
    rw [decCountB] at hc
    simp only [Option.some.injEq, Prod.mk.injEq] at hc
    obtain ⟨-, rfl⟩ := hc
    refine ⟨1, [], by simp, by simp, ?_⟩
    have h := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) (QLbl.sw .s8 .tdsp) (QLbl.sw .s8 .qex) Ctr.c1
      rfl .start x o (cst i j m (sk + 0) 0 0 key tag fl n0) rfl
    simpa using RunsTo.one h
  | cons a os ih =>
    intro x y o sk hxL hc
    have hlen : (a :: os).length = os.length + 1 := by simp
    rw [hlen, decCountB] at hc
    have hmul : (os.length + 1) * (2 * L + 3) = os.length * (2 * L + 3) + (2 * L + 3) :=
      Nat.succ_mul os.length (2 * L + 3)
    cases h1 : (fQOb .s8).spec x with
    | none => simp [h1] at hc
    | some w =>
      simp only [h1] at hc
      cases h2 : decCountB (fQOb .s8).spec os.length w.2 with
      | none => simp [h2] at hc
      | some w2 =>
        simp only [h2, Option.some.injEq, Prod.mk.injEq, List.cons.injEq] at hc
        have h1' : (fQOb .s8).spec x = some (a, w.2) := by rw [h1, ← hc.1.1]
        have h2' : decCountB (fQOb .s8).spec os.length w.2 = some (os, y) := by
          rw [h2, ← hc.1.2, ← hc.2]
        have hw2L : w.2.length ≤ L := by
          have hsound : x = (fQOb .s8).enc a ++ w.2 := (fQOb_valid .s8).sound a x w.2 h1'
          rw [hsound, List.length_append] at hxL
          omega
        obtain ⟨j1, c1, hj1, hsp1, hrun1⟩ :=
          c_skipOb L i j m key tag fl n0 os.length (sk + os.length) a x w.2 o hxL h1'
        obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ := ih w.2 y (c1.reverse ++ o) sk hw2L h2'
        refine ⟨j1 + j2, c1 ++ c2, ?_, ?_, ?_⟩
        · simp only [List.length_cons]
          omega
        · rw [hsp1, hsp2, List.append_assoc]
        · have hchain := RunsTo.trans hrun1 hrun2
          rw [hlen, show sk + (os.length + 1) = sk + os.length + 1 from by omega,
            List.reverse_append, List.append_assoc]
          exact hchain

/-! ## The round's control: the verdict, the cursor and the handover -/

/-- **The handover**: whatever is left of the input is parked, every counter the pass keeps is
dropped, and the encoding comes back — the configuration the next pass would be given. -/
theorem h_over {bs : List Bool} (lbl : QLbl)
    (hlbl : clProgram lbl = shiftStmt lbl (QLbl.sw .s7 .xclrK)) (i j m key tag : Nat)
    (inp o : List Bool) (hsplit : o.reverse ++ inp = bs) (hi : i ≤ bs.length)
    (hj : j ≤ bs.length) (hm : m ≤ bs.length) (hkey : key ≤ bs.length) (htag : tag ≤ 1) :
    ∃ (p : Nat), p ≤ 7 * bs.length + 12 ∧
      RunsTo clProgram p (cfg .start lbl inp o (cst i j m 0 0 0 key tag 0 0))
        (cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) := by
  have hpark : RunsTo clProgram (inp.length + 1)
      (cfg .start lbl inp o (cst i j m 0 0 0 key tag 0 0))
      (cfg .start (QLbl.sw .s7 .xclrK) [] (inp.reverse ++ o)
        (cst i j m 0 0 0 key tag 0 0)) :=
    Silmaril.Proofs.Computability.Pds.Work.shift_run hlbl inp .start o
      (cst i j m 0 0 0 key tag 0 0)
  have hout : inp.reverse ++ o = bs.reverse := by
    rw [← hsplit, List.reverse_append, List.reverse_reverse]
  have hclrK : RunsTo clProgram (key + 1)
      (cfg .start (QLbl.sw .s7 .xclrK) [] bs.reverse (cst i j m 0 0 0 key tag 0 0))
      (cfg .start (QLbl.sw .s7 .xclrT) [] bs.reverse (cst i j m 0 0 0 0 tag 0 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .xclrK) (cont := QLbl.sw .s7 .xclrT) (d := Ctr.key) rfl key .start []
      bs.reverse (cst i j m 0 0 0 key tag 0 0) rfl
    rw [cst_key_nil] at h
    exact h
  have hclrT : RunsTo clProgram (tag + 1)
      (cfg .start (QLbl.sw .s7 .xclrT) [] bs.reverse (cst i j m 0 0 0 0 tag 0 0))
      (cfg .start (QLbl.sw .s7 .xclr) [] bs.reverse (cst i j m 0 0 0 0 0 0 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .xclrT) (cont := QLbl.sw .s7 .xclr) (d := Ctr.keyTag) rfl tag .start []
      bs.reverse (cst i j m 0 0 0 0 tag 0 0) rfl
    rw [cst_keyTag_nil] at h
    exact h
  have hclrI : RunsTo clProgram (i + 1)
      (cfg .start (QLbl.sw .s7 .xclr) [] bs.reverse (cst i j m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .xclr2) [] bs.reverse (cst 0 j m 0 0 0 0 0 0 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .xclr) (cont := QLbl.sw .s7 .xclr2) (d := Ctr.idx) rfl i .start []
      bs.reverse (cst i j m 0 0 0 0 0 0 0) rfl
    rw [cst_idx_nil] at h
    exact h
  have hclrJ : RunsTo clProgram (j + 1)
      (cfg .start (QLbl.sw .s7 .xclr2) [] bs.reverse (cst 0 j m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .xclr3) [] bs.reverse (cst 0 0 m 0 0 0 0 0 0 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .xclr2) (cont := QLbl.sw .s7 .xclr3) (d := Ctr.ix2) rfl j .start []
      bs.reverse (cst 0 j m 0 0 0 0 0 0 0) rfl
    rw [cst_ix2_nil] at h
    exact h
  have hclrM : RunsTo clProgram (m + 1)
      (cfg .start (QLbl.sw .s7 .xclr3) [] bs.reverse (cst 0 0 m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .xrst) [] bs.reverse (cst 0 0 0 0 0 0 0 0 0 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .xclr3) (cont := QLbl.sw .s7 .xrst) (d := Ctr.cur) rfl m .start []
      bs.reverse (cst 0 0 m 0 0 0 0 0 0 0) rfl
    rw [cst_cur_nil] at h
    exact h
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s7 .xrst) [] bs.reverse (cst 0 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) := by
    have h := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s7 .xrst) (cont := QLbl.sw .s13 .kini) rfl bs.reverse .start []
      (cst 0 0 0 0 0 0 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h
    exact h
  have hinp : inp.length ≤ bs.length := by
    rw [← hsplit, List.length_append]
    omega
  rw [hout] at hpark
  exact ⟨inp.length + 1 + (key + 1) + (tag + 1) + (i + 1) + (j + 1) + (m + 1) + (bs.length + 1),
    by omega,
    RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      hpark hclrK) hclrT) hclrI) hclrJ) hclrM) hrst⟩

/-- Walking one field keeps the cursor invariant: what is echoed plus what is left is the
encoding. -/
theorem split_step {bs x x' c o : List Bool} (hinv : o.reverse ++ x = bs) (hx : x = c ++ x') :
    (c.reverse ++ o).reverse ++ x' = bs := by
  rw [List.reverse_append, List.reverse_reverse, List.append_assoc, ← hx, hinv]

/-- **The compare traversal reaches the checked edge's obligation list**, with the cursor on
the countdown: the prefix, the edges it skips, the edge's source and letter, and the list's own
count. Every round's second traversal starts this way, whatever it then does with the
cursor. -/
theorem c_reach {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m key tag fl : Nat) (hm : m ≤ bs.length) (e : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) :
    ∃ (p : Nat) (inp o : List Bool) (rest : List Bool) (n : Nat),
      p ≤ bs.length * (2 * bs.length + 3) + (18 * bs.length + 16) ∧ o.reverse ++ inp = bs ∧
      n = t.2.2.2.1.length - i - 1 ∧ inp.length ≤ bs.length ∧
      decCountB (fQOb .s8).spec e.2.2.length inp = some (e.2.2, rest) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse (cst i j m 0 0 0 key tag fl 0))
        (cfg .start (QLbl.lst (.ls' .s8 .qetargets) LPos.loop) inp o
          (cst i j m m 0 e.2.2.length key tag fl n)) := by
  have hmem : e ∈ t.2.2.2.1 := List.mem_of_getElem? he
  have hedge := edge_bits h e hmem
  have hi : i ≤ bs.length := by
    have hle := edges_len_le h
    have : i < t.2.2.2.1.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at he
      simp at he
    omega
  have hmle : m ≤ bs.length := hm
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  have henter := c_enter i j m key tag fl bs
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hesle, hx1L, hc1, hrun1⟩ :=
    b_prefix .s8 (by decide) (by decide) (by decide) rfl rfl h i j m i key tag fl []
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  obtain ⟨j2, c2, inp2, rest2, n, hj2, hsp2, hinp2L, hspec2, hn, hrun2⟩ :=
    b_locateEdge bs.length .s8 (by decide) (QLbl.tag (.st' .s8 .qes) NPos.p1) rfl rfl i j m key
      tag fl t.2.2.2.1 x1 y1 (c1.reverse ++ []) i e hx1L hc1 he
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ inp2 = bs := split_step hinv1 hsp2
  obtain ⟨c3, m3, p3, hp3, hsp3, hm3L, hc3, hrun3⟩ :=
    c_target bs.length i j m key tag fl n e inp2 rest2
      (c2.reverse ++ (c1.reverse ++ [])) hinp2L hspec2
  have hinv3 : (c3.reverse ++ (c2.reverse ++ (c1.reverse ++ []))).reverse ++ m3 = bs :=
    split_step hinv2 hsp3
  have hmul : t.2.2.2.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hesle
  exact ⟨bs.length + 1 + (2 * i + 2) + j1 + j2 + p3, m3,
    c3.reverse ++ (c2.reverse ++ (c1.reverse ++ [])), rest2, n, by omega, hinv3, hn, hm3L, hc3,
    RunsTo.trans (RunsTo.trans (RunsTo.trans henter hrun1) hrun2) hrun3⟩

/-- **The lockstep compare, framed**: with the key tallied and one tick on the flag, the round's
compare traversal reads the obligation at the cursor and the flag comes back saying whether it
**is** the key — tag included — with the encoding whole and the three indices untouched. This is
the operation a deduplication pass would call at two cursors instead of one. -/
theorem c_hit {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (k : Nat ⊕ Nat) (hk : idxOf k ≤ bs.length) (e : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (ob : Nat ⊕ Nat) (hob : e.2.2[m]? = some ob) :
    ∃ (p : Nat), p ≤ 2 * (bs.length * (2 * bs.length + 3)) + (34 * bs.length + 60) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse
          (cst i j m 0 0 0 (idxOf k) (tagOf k) 1 0))
        (cfg .start (QLbl.sw .s8 .rvd) [] bs.reverse
          (cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k [ob]) 0)) := by
  have hmem : e ∈ t.2.2.2.1 := List.mem_of_getElem? he
  have hedge := edge_bits h e hmem
  have hobmem : ob ∈ e.2.2 := List.mem_of_getElem? hob
  have hoble : 2 * idxOf ob + 4 ≤ bs.length := by
    have := eob_bits e ob hobmem
    omega
  have hobslen : 2 * e.2.2.length + 2 ≤ (fQEdge.enc e).length := by
    have h2 : (fQEdge.enc e).length
        = (encStateB e.1).length + ((encNum e.2.1).length
          + ((encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length)) := by
      simp only [show fQEdge.enc = encProd encStateB (encProd encNum (encListB encStateB))
        from rfl, encProd, encListB, List.length_append]
    have h3 : (encNum e.2.2.length).length = 2 * e.2.2.length + 2 :=
      Grammar.length_encNum e.2.2.length
    omega
  have hobsle : e.2.2.length ≤ bs.length := by omega
  have hmlt : m < e.2.2.length := by
    by_contra hc
    rw [List.getElem?_eq_none (by omega)] at hob
    simp at hob
  have hesle := edges_len_le h
  obtain ⟨p0, inp, o, rest, n, hp0, hinv, hn, hinpL, hc3, hrun0⟩ :=
    c_reach h i j m (idxOf k) (tagOf k) 1 (by omega) e he
  obtain ⟨p4, c4, inp4, rest4, hp4, hsp4, hinp4, hrun4⟩ :=
    c_locateOb bs.length i j m (idxOf k) (tagOf k) 1 n e.2.2 inp rest o m ob hinpL hc3 hob
  have hinv4 : (c4.reverse ++ o).reverse ++ inp4 = bs := split_step hinv hsp4
  set o4 := c4.reverse ++ o with ho4
  set n1 := e.2.2.length - m - 1 with hn1
  have htee : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .qtee) inp4 o4 (cst i j m 0 0 n1 (idxOf k) (tagOf k) 1 n))
      (cfg .start (QLbl.sw .s8 .clr1) inp4 o4
        (cst i j m 0 0 n1 (idxOf k) (tagOf k) 0 n)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s8 .qtee) (QLbl.sw .s8 .clr1) (QLbl.sw .s8 .qrej) Ctr.flag rfl .start inp4 o4
      (cst i j m 0 0 n1 (idxOf k) (tagOf k) 1 n) [] rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, cst_flag] at h'
    exact RunsTo.one h'
  have hclr1 : RunsTo clProgram (n1 + 1)
      (cfg .start (QLbl.sw .s8 .clr1) inp4 o4 (cst i j m 0 0 n1 (idxOf k) (tagOf k) 0 n))
      (cfg .start (QLbl.sw .s8 .clr0) inp4 o4 (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 n)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s8 .clr1) (cont := QLbl.sw .s8 .clr0) (d := Ctr.c1) rfl n1 .start inp4 o4
      (cst i j m 0 0 n1 (idxOf k) (tagOf k) 0 n) rfl
    rw [cst_c1_nil] at h'
    exact h'
  have hclr0 : RunsTo clProgram (n + 1)
      (cfg .start (QLbl.sw .s8 .clr0) inp4 o4 (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 n))
      (cfg .start (QLbl.sw .s8 .qcz) inp4 o4 (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s8 .clr0) (cont := QLbl.sw .s8 .qcz) (d := Ctr.c0) rfl n .start inp4 o4
      (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 n) rfl
    rw [cst_c0_nil] at h'
    exact h'
  have hcz : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .qcz) inp4 o4 (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0))
      (cfg .start (QLbl.sw .s8 .tloop) inp4 o4
        (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 1)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s8 .qcz) (QLbl.sw .s8 .tloop)
      (d := Ctr.c0) rfl .start inp4 o4 (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0)
    have he1 : cst i j m 0 0 0 (idxOf k) (tagOf k) 0 0 Ctr.c0 = ([] : List Unit) := rfl
    rw [he1, show (() :: ([] : List Unit)) = List.replicate 1 () from rfl, cst_c0] at h'
    exact RunsTo.one h'
  obtain ⟨p5, hp5, hrun5⟩ := Work.scan_run_gen (base := cnb i j m 0 0 0) (cmpState .s8)
    (cmpState_ok .s8 (by decide) (by decide) (by decide))
    (Work.itemOk_stateAt (M := clProgram) rfl rfl rfl rfl) k [ob] rest4 o4 0
  have hflat : ([ob].flatMap encStateB) = encStateB ob := by
    simp only [List.flatMap_cons, List.flatMap_nil, List.append_nil]
  have hscanrun : RunsTo clProgram p5
      (cfg .start (QLbl.sw .s8 .tloop) inp4 o4 (cst i j m 0 0 0 (idxOf k) (tagOf k) 0 1))
      (cfg .start (QLbl.sw .s8 .tfin) rest4 ((encStateB ob).reverse ++ o4)
        (cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k [ob]) 0)) := by
    rw [hflat, show ([ob] : List (Nat ⊕ Nat)).length = 1 from rfl] at hrun5
    rw [show wkey (cnb i j m 0 0 0) k 0 1 = cst i j m 0 0 0 (idxOf k) (tagOf k) 0 1 from rfl,
      show (0 + countHits (idxOf k) (tagOf k) idxOf tagOf [ob]) = countMatches k [ob] from by
        rw [Nat.zero_add, Work.countHits_state],
      show wkey (cnb i j m 0 0 0) k (countMatches k [ob]) 0
        = cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k [ob]) 0 from rfl] at hrun5
    rw [hinp4]
    exact hrun5
  have hfin : RunsTo clProgram (rest4.length + 1)
      (cfg .start (QLbl.sw .s8 .tfin) rest4 ((encStateB ob).reverse ++ o4)
        (cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k [ob]) 0))
      (cfg .start (QLbl.sw .s8 .rvd) [] bs.reverse
        (cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k [ob]) 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s8 .tfin) (cont := QLbl.sw .s8 .rvd) rfl rest4 .start
      ((encStateB ob).reverse ++ o4)
      (cst i j m 0 0 0 (idxOf k) (tagOf k) (countMatches k [ob]) 0)
    have hout : rest4.reverse ++ ((encStateB ob).reverse ++ o4) = bs.reverse := by
      rw [← hinv4, hinp4]
      simp only [List.reverse_append, List.reverse_reverse, List.append_assoc]
    rw [hout] at h'
    exact h'
  have hscanb : scanBoundG (idxOf k) ([ob].map idxOf) ≤ 10 * bs.length + 33 := by
    rw [show ([ob].map idxOf) = [idxOf ob] from rfl,
      show scanBoundG (idxOf k) [idxOf ob] = itemBoundG (idxOf k) (idxOf ob) + 1 from rfl,
      itemBoundG]
    omega
  have hrest4 : rest4.length ≤ bs.length := by
    have h1 : inp4.length ≤ bs.length := by
      rw [← hinv4, List.length_append]
      omega
    rw [hinp4, List.length_append] at h1
    omega
  have hmul2 : e.2.2.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hobsle
  refine ⟨p0 + p4 + 1 + (n1 + 1) + (n + 1) + 1 + p5 + (rest4.length + 1), by omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans hrun0 hrun4) htee) hclr1) hclr0) hcz) hscanrun) hfin


/-! ## The rounds

A round locates the declared state its state index picks out, scans the checked edge's
obligations for it, and then either advances the state index (a miss), compares the obligation
at the cursor and advances both (a hit), or rejects. When the declared states run out, the same
compare traversal checks that the cursor came out **even** with the obligation list — which is
the conjunct's count condition — and the edge index advances. -/

theorem cent_eq (i j m : Nat) : cent i j m = cst i j m j 0 0 0 0 0 0 := rfl

/-- A bare `halt` label halts, one transition later, without accepting. -/
theorem step_halt {Λ : Type} {M : Λ → TM2.Stmt alph Λ St} (L : Λ)
    (hL : M L = TM2.Stmt.halt) (s : St) (bs o : List Bool) (cs : Ctr → List Unit) :
    TM2.step M (cfg s L bs o cs) = some (hlt s bs o cs) := by
  show some (TM2.stepAux (M L) s (stks bs o cs)) = _
  rw [hL]
  rfl

/-- Rejecting at the compare traversal's reject label. -/
theorem c_reject (inp o : List Bool) (cs : Ctr → List Unit) :
    ∃ (c : TM2.Cfg alph QLbl St), RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .qrej) inp o cs) c ∧ Halted clProgram c ∧
      accepts c = false := by
  refine ⟨hlt .start inp o cs, RunsTo.one (step_halt (QLbl.sw .s8 .qrej) rfl .start inp o cs),
    Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_⟩
  rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]
  simp

/-- **The round's scan**: the declared state the index picks out becomes the key, and the flag
comes back counting its occurrences among the checked edge's obligations. -/
theorem round_scan {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (e : EdgeTuple) (he : t.2.2.2.1[i]? = some e) (q : Nat ⊕ Nat)
    (hq : t.1[j]? = some q) :
    ∃ (p : Nat), p ≤ 2 * (bs.length * (2 * bs.length + 3))
        + (bs.length + 1) * (10 * bs.length + 44) + (24 * bs.length + 30) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m))
        (cfg .start (QLbl.sw .s7 .rvd) [] bs.reverse
          (cst i j m 0 0 0 (idxOf q) (tagOf q) (countMatches q e.2.2) 0)) := by
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hqmem : q ∈ t.1 := List.mem_of_getElem? hq
  have hkle : idxOf q ≤ bs.length := hitems (idxOf q) (List.mem_map_of_mem hqmem)
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hasle', hx1L, hc1, hrun1⟩ := a_prefix .s7 i j m j h
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  obtain ⟨j2, c2, inp, hj2, hsp2, hrun2⟩ :=
    a_walk .s7 (QLbl.sw .s7 .park) rfl rfl rfl rfl rfl rfl bs.length i j m t.1 x1 y1
      (c1.reverse ++ []) j q hx1L hc1 hq
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ inp = bs := split_step hinv1 hsp2
  have hile : i ≤ bs.length := by
    have hle := edges_len_le h
    have : i < t.2.2.2.1.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at he
      simp at he
    omega
  obtain ⟨p3, hp3, hrun3⟩ :=
    b_scan .s7 (by decide) (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl
      tblCanon_ok h i j m q hkle i hile
      (b_dup .s7 rfl rfl i j m (idxOf q) (tagOf q) 0 bs []) e he inp
      (c2.reverse ++ (c1.reverse ++ [])) hinv2
  have hmul : t.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hasle
  refine ⟨j1 + j2 + p3, by omega, ?_⟩
  rw [cent_eq]
  exact RunsTo.trans (RunsTo.trans hrun1 hrun2) hrun3

/-- The tail every advancing round shares: the state index is bumped, the encoding comes back
and the next round's countdown is loaded. -/
theorem adv_tail (bs : List Bool) (i j m : Nat) :
    RunsTo clProgram (1 + (bs.length + 1) + (j + 2) + (j + 2))
      (cfg .start (QLbl.sw .s7 .jup) [] bs.reverse (cst i j m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i (j + 1) m)) := by
  have hjup : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .jup) [] bs.reverse (cst i j m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .rstA) [] bs.reverse (cst i (j + 1) m 0 0 0 0 0 0 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s7 .jup) (QLbl.sw .s7 .rstA)
      (d := Ctr.ix2) rfl .start [] bs.reverse (cst i j m 0 0 0 0 0 0 0)
    rw [cst_ix2_val, show (() :: List.replicate j ()) = List.replicate (j + 1) () from
      (List.replicate_succ ..).symm, cst_ix2] at h'
    exact RunsTo.one h'
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s7 .rstA) [] bs.reverse (cst i (j + 1) m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .dupI) bs [] (cst i (j + 1) m 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s7 .rstA) (cont := QLbl.sw .s7 .dupI) rfl bs.reverse .start []
      (cst i (j + 1) m 0 0 0 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  have hdup : RunsTo clProgram (j + 2)
      (cfg .start (QLbl.sw .s7 .dupI) bs [] (cst i (j + 1) m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .cpI) bs [] (cst i 0 m (j + 1) (j + 1) 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := clProgram)
      (L := QLbl.sw .s7 .dupI) (cont := QLbl.sw .s7 .cpI) (src := Ctr.ix2) (d₁ := Ctr.skip)
      (d₂ := Ctr.bk3) rfl (by decide) (by decide) (by decide) (j + 1) .start bs []
      (cst i (j + 1) m 0 0 0 0 0 0 0) rfl
    have e1 : cst i (j + 1) m 0 0 0 0 0 0 0 Ctr.skip = ([] : List Unit) := rfl
    have e2 : cst i (j + 1) m 0 0 0 0 0 0 0 Ctr.bk3 = ([] : List Unit) := rfl
    rw [e1, e2, cst_ix2_nil, List.append_nil, cst_skip, cst_bk3] at h'
    rw [show j + 2 = (j + 1) + 1 from by omega]
    exact h'
  have hcp : RunsTo clProgram (j + 2)
      (cfg .start (QLbl.sw .s7 .cpI) bs [] (cst i 0 m (j + 1) (j + 1) 0 0 0 0 0))
      (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs []
        (cst i (j + 1) m (j + 1) 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := clProgram)
      (L := QLbl.sw .s7 .cpI) (cont := QLbl.lst (.ls' .s7 .dstates) LPos.l1) (src := Ctr.bk3)
      (dst := Ctr.ix2) rfl (by decide) (j + 1) .start bs []
      (cst i 0 m (j + 1) (j + 1) 0 0 0 0 0) rfl
    have e3 : cst i 0 m (j + 1) (j + 1) 0 0 0 0 0 Ctr.ix2 = ([] : List Unit) := rfl
    rw [e3, List.append_nil, cst_bk3_nil, cst_ix2] at h'
    rw [show j + 2 = (j + 1) + 1 from by omega]
    exact h'
  rw [cent_eq]
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans hjup hrst) hdup) hcp

/-- **A round whose declared state is not an obligation** advances the state index and leaves
the cursor where it was. -/
theorem round_miss {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (e : EdgeTuple) (he : t.2.2.2.1[i]? = some e) (q : Nat ⊕ Nat)
    (hq : t.1[j]? = some q) (hmiss : countMatches q e.2.2 = 0) :
    ∃ (p : Nat), p ≤ 2 * (bs.length * (2 * bs.length + 3))
        + (bs.length + 1) * (10 * bs.length + 44) + (32 * bs.length + 44) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m))
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i (j + 1) m)) := by
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hqmem : q ∈ t.1 := List.mem_of_getElem? hq
  have hkle : idxOf q ≤ bs.length := hitems (idxOf q) (List.mem_map_of_mem hqmem)
  have hjle : j ≤ bs.length := by
    have hlt : j < t.1.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hq
      simp at hq
    omega
  have htag : tagOf q ≤ 1 := by cases q <;> simp [tagOf]
  obtain ⟨p0, hp0, hrun0⟩ := round_scan h i j m e he q hq
  rw [hmiss] at hrun0
  have hrvd : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .rvd) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s7 .miss) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s7 .rvd) (QLbl.sw .s7 .hit) (QLbl.sw .s7 .miss) Ctr.flag rfl .start []
      bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0) rfl)
  have hmissclr : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .miss) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s7 .clrK) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .miss) (cont := QLbl.sw .s7 .clrK) (d := Ctr.flag) rfl 0 .start []
      bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  have hclrK : RunsTo clProgram (idxOf q + 1)
      (cfg .start (QLbl.sw .s7 .clrK) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s7 .clrKT) [] bs.reverse (cst i j m 0 0 0 0 (tagOf q) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .clrK) (cont := QLbl.sw .s7 .clrKT) (d := Ctr.key) rfl (idxOf q) .start
      [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
    rw [cst_key_nil] at h'
    exact h'
  have hclrKT : RunsTo clProgram (tagOf q + 1)
      (cfg .start (QLbl.sw .s7 .clrKT) [] bs.reverse (cst i j m 0 0 0 0 (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s7 .jup) [] bs.reverse (cst i j m 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .clrKT) (cont := QLbl.sw .s7 .jup) (d := Ctr.keyTag) rfl (tagOf q)
      .start [] bs.reverse (cst i j m 0 0 0 0 (tagOf q) 0 0) rfl
    rw [cst_keyTag_nil] at h'
    exact h'
  refine ⟨p0 + 1 + 1 + (idxOf q + 1) + (tagOf q + 1)
    + (1 + (bs.length + 1) + (j + 2) + (j + 2)), by omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    hrun0 hrvd) hmissclr) hclrK) hclrKT) (adv_tail bs i j m)

/-- **The cursor ran past the obligations**: the compare traversal walks the whole list and what
is left of the countdown says by how much. -/
theorem c_over {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m key tag fl : Nat) (hm : m ≤ bs.length) (e : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (hge : e.2.2.length ≤ m) :
    ∃ (p : Nat) (inp o : List Bool) (n : Nat),
      p ≤ 2 * (bs.length * (2 * bs.length + 3)) + (20 * bs.length + 20) ∧
      o.reverse ++ inp = bs ∧ n = t.2.2.2.1.length - i - 1 ∧
      RunsTo clProgram p
        (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse (cst i j m 0 0 0 key tag fl 0))
        (cfg .start (QLbl.sw .s8 .qex) inp o
          (cst i j m (m - e.2.2.length) 0 0 key tag fl n)) := by
  have hmem : e ∈ t.2.2.2.1 := List.mem_of_getElem? he
  have hedge := edge_bits h e hmem
  have hobslen : 2 * e.2.2.length + 2 ≤ (fQEdge.enc e).length := by
    have h2 : (fQEdge.enc e).length
        = (encStateB e.1).length + ((encNum e.2.1).length
          + ((encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length)) := by
      simp only [show fQEdge.enc = encProd encStateB (encProd encNum (encListB encStateB))
        from rfl, encProd, encListB, List.length_append]
    have h3 : (encNum e.2.2.length).length = 2 * e.2.2.length + 2 :=
      Grammar.length_encNum e.2.2.length
    omega
  have hobsle : e.2.2.length ≤ bs.length := by omega
  obtain ⟨p0, inp, o, rest, n, hp0, hinv, hn, hinpL, hc3, hrun0⟩ :=
    c_reach h i j m key tag fl hm e he
  have hsk : m = (m - e.2.2.length) + e.2.2.length := by omega
  obtain ⟨p1, c1, hp1, hsp1, hrun1⟩ :=
    c_exhObs bs.length i j m key tag fl n e.2.2 inp rest o (m - e.2.2.length) hinpL hc3
  have hinv1 : (c1.reverse ++ o).reverse ++ rest = bs := split_step hinv hsp1
  have hmul : e.2.2.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hobsle
  rw [show (m - e.2.2.length) + e.2.2.length = m from by omega] at hrun1
  exact ⟨p0 + p1, rest, c1.reverse ++ o, n, by omega, hinv1, hn,
    RunsTo.trans hrun0 hrun1⟩

/-- **A round whose declared state is an obligation and whose cursor agrees** advances both. -/
theorem round_hit {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (hm : m ≤ bs.length) (e : EdgeTuple) (he : t.2.2.2.1[i]? = some e)
    (q : Nat ⊕ Nat) (hq : t.1[j]? = some q) (hhit : 0 < countMatches q e.2.2)
    (hcur : e.2.2[m]? = some q) :
    ∃ (p : Nat), p ≤ 4 * (bs.length * (2 * bs.length + 3))
        + (bs.length + 1) * (10 * bs.length + 44) + (70 * bs.length + 110) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m))
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs []
          (cent i (j + 1) (m + 1))) := by
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hqmem : q ∈ t.1 := List.mem_of_getElem? hq
  have hkle : idxOf q ≤ bs.length := hitems (idxOf q) (List.mem_map_of_mem hqmem)
  have hjle : j ≤ bs.length := by
    have hlt : j < t.1.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at hq
      simp at hq
    omega
  have htag : tagOf q ≤ 1 := by cases q <;> simp [tagOf]
  obtain ⟨p0, hp0, hrun0⟩ := round_scan h i j m e he q hq
  -- the hit path normalises the flag to one tick
  set c := countMatches q e.2.2 with hc
  have hcpos : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  obtain ⟨c', hc'⟩ := hcpos
  have hrvd : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .rvd) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c 0))
      (cfg .start (QLbl.sw .s7 .hit) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) c' 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s7 .rvd) (QLbl.sw .s7 .hit) (QLbl.sw .s7 .miss) Ctr.flag rfl .start []
      bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c 0) (List.replicate c' ())
      (by rw [cst_flag_val, hc']; exact List.replicate_succ ..)
    rw [cst_flag] at h'
    exact RunsTo.one h'
  have hhitclr : RunsTo clProgram (c' + 1)
      (cfg .start (QLbl.sw .s7 .hit) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c' 0))
      (cfg .start (QLbl.sw .s7 .hit2) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .hit) (cont := QLbl.sw .s7 .hit2) (d := Ctr.flag) rfl c' .start []
      bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c' 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  have hhit2 : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .hit2) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 1 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s7 .hit2) (QLbl.sw .s7 .crst)
      (d := Ctr.flag) rfl .start [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)
    have he1 : cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0 Ctr.flag = ([] : List Unit) := rfl
    rw [he1, show (() :: ([] : List Unit)) = List.replicate 1 () from rfl, cst_flag] at h'
    exact RunsTo.one h'
  -- the compare, and the verdict on it
  obtain ⟨p1, hp1, hrun1⟩ := c_hit h i j m q hkle e he q hcur
  have hone : countMatches q [q] = 1 := by simp [countMatches]
  rw [hone] at hrun1
  have hrvd8 : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .rvd) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 1 0))
      (cfg .start (QLbl.sw .s8 .clrF) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
    have h' := Table.step_flagCont_cons (M := clProgram) (QLbl.sw .s8 .rvd)
      (QLbl.sw .s8 .clrF) rfl .start [] bs.reverse
      (cst i j m 0 0 0 (idxOf q) (tagOf q) 1 0) [] rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, cst_flag] at h'
    exact RunsTo.one h'
  have hclrF : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .clrF) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s8 .clrK) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s8 .clrF) (cont := QLbl.sw .s8 .clrK) (d := Ctr.flag) rfl 0 .start []
      bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  have hclrK : RunsTo clProgram (idxOf q + 1)
      (cfg .start (QLbl.sw .s8 .clrK) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s8 .clrKT) [] bs.reverse (cst i j m 0 0 0 0 (tagOf q) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s8 .clrK) (cont := QLbl.sw .s8 .clrKT) (d := Ctr.key) rfl (idxOf q) .start
      [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
    rw [cst_key_nil] at h'
    exact h'
  have hclrKT : RunsTo clProgram (tagOf q + 1)
      (cfg .start (QLbl.sw .s8 .clrKT) [] bs.reverse (cst i j m 0 0 0 0 (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s8 .mup) [] bs.reverse (cst i j m 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s8 .clrKT) (cont := QLbl.sw .s8 .mup) (d := Ctr.keyTag) rfl (tagOf q)
      .start [] bs.reverse (cst i j m 0 0 0 0 (tagOf q) 0 0) rfl
    rw [cst_keyTag_nil] at h'
    exact h'
  have hmup : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .mup) [] bs.reverse (cst i j m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .jup) [] bs.reverse (cst i j (m + 1) 0 0 0 0 0 0 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s8 .mup) (QLbl.sw .s7 .jup)
      (d := Ctr.cur) rfl .start [] bs.reverse (cst i j m 0 0 0 0 0 0 0)
    rw [cst_cur_val, show (() :: List.replicate m ()) = List.replicate (m + 1) () from
      (List.replicate_succ ..).symm, cst_cur] at h'
    exact RunsTo.one h'
  refine ⟨p0 + 1 + (c' + 1) + 1 + p1 + 1 + 1 + (idxOf q + 1) + (tagOf q + 1) + 1
    + (1 + (bs.length + 1) + (j + 2) + (j + 2)), ?_, ?_⟩
  · have hcle : c ≤ bs.length := by
      have h1 : countMatches q e.2.2 ≤ e.2.2.length := by
        rw [Work.countMatches]
        exact List.length_filter_le ..
      have hobslen : 2 * e.2.2.length + 2 ≤ (fQEdge.enc e).length := by
        have h2 : (fQEdge.enc e).length
            = (encStateB e.1).length + ((encNum e.2.1).length
              + ((encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length)) := by
          simp only [show fQEdge.enc = encProd encStateB (encProd encNum (encListB encStateB))
            from rfl, encProd, encListB, List.length_append]
        have h3 : (encNum e.2.2.length).length = 2 * e.2.2.length + 2 :=
          Grammar.length_encNum e.2.2.length
        omega
      have h4 := edge_bits h e (List.mem_of_getElem? he)
      omega
    omega
  · exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
        hrun0 hrvd) hhitclr) hhit2) hrun1) hrvd8) hclrF) hclrK) hclrKT) hmup)
      (adv_tail bs i j (m + 1))

/-- **A round whose cursor disagrees with the obligation there** rejects. -/
theorem round_hit_ne {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (_hm : m ≤ bs.length) (e : EdgeTuple) (he : t.2.2.2.1[i]? = some e)
    (q : Nat ⊕ Nat) (hq : t.1[j]? = some q) (hhit : 0 < countMatches q e.2.2)
    (ob : Nat ⊕ Nat) (hcur : e.2.2[m]? = some ob) (hne : ob ≠ q) :
    ∃ (p : Nat) (c : TM2.Cfg alph QLbl St), p ≤ 4 * (bs.length * (2 * bs.length + 3))
        + (bs.length + 1) * (10 * bs.length + 44) + (70 * bs.length + 110) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m)) c ∧
      Halted clProgram c ∧ accepts c = false := by
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hqmem : q ∈ t.1 := List.mem_of_getElem? hq
  have hkle : idxOf q ≤ bs.length := hitems (idxOf q) (List.mem_map_of_mem hqmem)
  obtain ⟨p0, hp0, hrun0⟩ := round_scan h i j m e he q hq
  set c := countMatches q e.2.2 with hc
  obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hrvd : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .rvd) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c 0))
      (cfg .start (QLbl.sw .s7 .hit) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) c' 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s7 .rvd) (QLbl.sw .s7 .hit) (QLbl.sw .s7 .miss) Ctr.flag rfl .start []
      bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c 0) (List.replicate c' ())
      (by rw [cst_flag_val, hc']; exact List.replicate_succ ..)
    rw [cst_flag] at h'
    exact RunsTo.one h'
  have hhitclr : RunsTo clProgram (c' + 1)
      (cfg .start (QLbl.sw .s7 .hit) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c' 0))
      (cfg .start (QLbl.sw .s7 .hit2) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .hit) (cont := QLbl.sw .s7 .hit2) (d := Ctr.flag) rfl c' .start []
      bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c' 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  have hhit2 : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .hit2) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 1 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s7 .hit2) (QLbl.sw .s7 .crst)
      (d := Ctr.flag) rfl .start [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)
    have he1 : cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0 Ctr.flag = ([] : List Unit) := rfl
    rw [he1, show (() :: ([] : List Unit)) = List.replicate 1 () from rfl, cst_flag] at h'
    exact RunsTo.one h'
  obtain ⟨p1, hp1, hrun1⟩ := c_hit h i j m q hkle e he ob hcur
  have hzero : countMatches q [ob] = 0 := by
    simp only [Work.countMatches, List.filter_cons, List.filter_nil]
    simp [hne]
  rw [hzero] at hrun1
  have hrej := Table.step_flagCont_nil (M := clProgram) (QLbl.sw .s8 .rvd) (QLbl.sw .s8 .clrF)
    rfl .start [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0) rfl
  have hcle : c ≤ bs.length := by
    have h1 : countMatches q e.2.2 ≤ e.2.2.length := by
      rw [Work.countMatches]
      exact List.length_filter_le ..
    have hobslen : 2 * e.2.2.length + 2 ≤ (fQEdge.enc e).length := by
      have h2 : (fQEdge.enc e).length
          = (encStateB e.1).length + ((encNum e.2.1).length
            + ((encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length)) := by
        simp only [show fQEdge.enc = encProd encStateB (encProd encNum (encListB encStateB))
          from rfl, encProd, encListB, List.length_append]
      have h3 : (encNum e.2.2.length).length = 2 * e.2.2.length + 2 :=
        Grammar.length_encNum e.2.2.length
      omega
    have h4 := edge_bits h e (List.mem_of_getElem? he)
    omega
  refine ⟨p0 + 1 + (c' + 1) + 1 + p1 + 1,
    hlt .reject [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0), by omega,
    RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      hrun0 hrvd) hhitclr) hhit2) hrun1) (RunsTo.one hrej),
    Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_⟩
  rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]
  simp

/-- **A round whose cursor has run past the obligations** rejects. -/
theorem round_hit_none {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (hm : m ≤ bs.length) (e : EdgeTuple) (he : t.2.2.2.1[i]? = some e)
    (q : Nat ⊕ Nat) (hq : t.1[j]? = some q) (hhit : 0 < countMatches q e.2.2)
    (hcur : e.2.2.length ≤ m) :
    ∃ (p : Nat) (c : TM2.Cfg alph QLbl St), p ≤ 4 * (bs.length * (2 * bs.length + 3))
        + (bs.length + 1) * (10 * bs.length + 44) + (70 * bs.length + 110) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m)) c ∧
      Halted clProgram c ∧ accepts c = false := by
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hqmem : q ∈ t.1 := List.mem_of_getElem? hq
  have hkle : idxOf q ≤ bs.length := hitems (idxOf q) (List.mem_map_of_mem hqmem)
  obtain ⟨p0, hp0, hrun0⟩ := round_scan h i j m e he q hq
  set c := countMatches q e.2.2 with hc
  obtain ⟨c', hc'⟩ : ∃ c', c = c' + 1 := ⟨c - 1, by omega⟩
  have hrvd : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .rvd) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c 0))
      (cfg .start (QLbl.sw .s7 .hit) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) c' 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s7 .rvd) (QLbl.sw .s7 .hit) (QLbl.sw .s7 .miss) Ctr.flag rfl .start []
      bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c 0) (List.replicate c' ())
      (by rw [cst_flag_val, hc']; exact List.replicate_succ ..)
    rw [cst_flag] at h'
    exact RunsTo.one h'
  have hhitclr : RunsTo clProgram (c' + 1)
      (cfg .start (QLbl.sw .s7 .hit) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c' 0))
      (cfg .start (QLbl.sw .s7 .hit2) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s7 .hit) (cont := QLbl.sw .s7 .hit2) (d := Ctr.flag) rfl c' .start []
      bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) c' 0) rfl
    rw [cst_flag_nil] at h'
    exact h'
  have hhit2 : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .hit2) [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse
        (cst i j m 0 0 0 (idxOf q) (tagOf q) 1 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s7 .hit2) (QLbl.sw .s7 .crst)
      (d := Ctr.flag) rfl .start [] bs.reverse (cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0)
    have he1 : cst i j m 0 0 0 (idxOf q) (tagOf q) 0 0 Ctr.flag = ([] : List Unit) := rfl
    rw [he1, show (() :: ([] : List Unit)) = List.replicate 1 () from rfl, cst_flag] at h'
    exact RunsTo.one h'
  obtain ⟨p1, inp, o, n, hp1, hinv, hn, hrun1⟩ := c_over h i j m (idxOf q) (tagOf q) 1 hm e he hcur
  have hqex : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .qex) inp o
        (cst i j m (m - e.2.2.length) 0 0 (idxOf q) (tagOf q) 1 n))
      (cfg .start (QLbl.sw .s8 .qrej) inp o
        (cst i j m (m - e.2.2.length) 0 0 (idxOf q) (tagOf q) 0 n)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s8 .qex) (QLbl.sw .s8 .qrej) (QLbl.sw .s8 .qend) Ctr.flag rfl .start inp o
      (cst i j m (m - e.2.2.length) 0 0 (idxOf q) (tagOf q) 1 n) [] rfl
    rw [show ([] : List Unit) = List.replicate 0 () from rfl, cst_flag] at h'
    exact RunsTo.one h'
  obtain ⟨cfin, hcfin, hhalt, hacc⟩ :=
    c_reject inp o (cst i j m (m - e.2.2.length) 0 0 (idxOf q) (tagOf q) 0 n)
  have hcle : c ≤ bs.length := by
    have h1 : countMatches q e.2.2 ≤ e.2.2.length := by
      rw [Work.countMatches]
      exact List.length_filter_le ..
    have hobslen : 2 * e.2.2.length + 2 ≤ (fQEdge.enc e).length := by
      have h2 : (fQEdge.enc e).length
          = (encStateB e.1).length + ((encNum e.2.1).length
            + ((encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length)) := by
        simp only [show fQEdge.enc = encProd encStateB (encProd encNum (encListB encStateB))
          from rfl, encProd, encListB, List.length_append]
      have h3 : (encNum e.2.2.length).length = 2 * e.2.2.length + 2 :=
        Grammar.length_encNum e.2.2.length
      omega
    have h4 := edge_bits h e (List.mem_of_getElem? he)
    omega
  exact ⟨p0 + 1 + (c' + 1) + 1 + p1 + 1 + 1, cfin, by omega,
    RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
      hrun0 hrvd) hhitclr) hhit2) hrun1) hqex) hcfin, hhalt, hacc⟩

/-- **The declared states are exhausted**: the round that ends an edge hands the compare
traversal a clear flag, which is how the tee tells the two apart. -/
theorem round_efin {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (hj : j = t.1.length) :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (4 * bs.length + 5) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m))
        (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse (cst i j m 0 0 0 0 0 0 0)) := by
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hasle, hx1L, hc1, hrun1⟩ := a_prefix .s7 i j m j h
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  obtain ⟨j2, c2, hj2, hsp2, hrun2⟩ :=
    a_exh .s7 rfl bs.length i j m t.1 x1 y1 (c1.reverse ++ []) 0 hx1L hc1
  rw [show 0 + t.1.length = j from by omega] at hrun2
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ y1 = bs := split_step hinv1 hsp2
  have hpark : RunsTo clProgram (y1.length + 1)
      (cfg .start (QLbl.sw .s7 .efin) y1 (c2.reverse ++ (c1.reverse ++ []))
        (cst i j m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .crst) [] bs.reverse (cst i j m 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s7 .efin) (cont := QLbl.sw .s7 .crst) rfl y1 .start
      (c2.reverse ++ (c1.reverse ++ [])) (cst i j m 0 0 0 0 0 0 0)
    have hout : y1.reverse ++ (c2.reverse ++ (c1.reverse ++ [])) = bs.reverse := by
      rw [← hinv2, List.reverse_append, List.reverse_reverse]
    rw [hout] at h'
    exact h'
  have hy1 : y1.length ≤ bs.length := by
    rw [← hinv2, List.length_append]
    omega
  have hmul : t.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hasle
  refine ⟨j1 + j2 + (y1.length + 1), by omega, ?_⟩
  rw [cent_eq]
  exact RunsTo.trans (RunsTo.trans hrun1 hrun2) hpark

/-- **An edge whose cursor stopped short** rejects: the obligation at the cursor is still there,
and this round's flag is clear, so the tee's test fails. -/
theorem round_end_lt {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (hm : m ≤ bs.length) (hj : j = t.1.length) (e : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (ob : Nat ⊕ Nat) (hob : e.2.2[m]? = some ob) :
    ∃ (p : Nat) (c : TM2.Cfg alph QLbl St), p ≤ 3 * (bs.length * (2 * bs.length + 3))
        + (30 * bs.length + 30) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m)) c ∧
      Halted clProgram c ∧ accepts c = false := by
  obtain ⟨p0, hp0, hrun0⟩ := round_efin h i j m hj
  obtain ⟨p1, inp, o, rest, n, hp1, hinv, hn, hinpL, hc3, hrun1⟩ :=
    c_reach h i j m 0 0 0 hm e he
  obtain ⟨p2, c2, inp2, rest2, hp2, hsp2, hinp2, hrun2⟩ :=
    c_locateOb bs.length i j m 0 0 0 n e.2.2 inp rest o m ob hinpL hc3 hob
  have htee : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .qtee) inp2 (c2.reverse ++ o)
        (cst i j m 0 0 (e.2.2.length - m - 1) 0 0 0 n))
      (cfg .start (QLbl.sw .s8 .qrej) inp2 (c2.reverse ++ o)
        (cst i j m 0 0 (e.2.2.length - m - 1) 0 0 0 n)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s8 .qtee) (QLbl.sw .s8 .clr1) (QLbl.sw .s8 .qrej) Ctr.flag rfl .start inp2
      (c2.reverse ++ o) (cst i j m 0 0 (e.2.2.length - m - 1) 0 0 0 n) rfl)
  obtain ⟨cfin, hcfin, hhalt, hacc⟩ :=
    c_reject inp2 (c2.reverse ++ o) (cst i j m 0 0 (e.2.2.length - m - 1) 0 0 0 n)
  have hobsle : e.2.2.length ≤ bs.length := by
    have hobslen : 2 * e.2.2.length + 2 ≤ (fQEdge.enc e).length := by
      have h2 : (fQEdge.enc e).length
          = (encStateB e.1).length + ((encNum e.2.1).length
            + ((encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length)) := by
        simp only [show fQEdge.enc = encProd encStateB (encProd encNum (encListB encStateB))
          from rfl, encProd, encListB, List.length_append]
      have h3 : (encNum e.2.2.length).length = 2 * e.2.2.length + 2 :=
        Grammar.length_encNum e.2.2.length
      omega
    have h4 := edge_bits h e (List.mem_of_getElem? he)
    omega
  have hmul : e.2.2.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hobsle
  exact ⟨p0 + p1 + p2 + 1 + 1, cfin, by omega,
    RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hrun0 hrun1) hrun2) htee) hcfin,
    hhalt, hacc⟩

/-- **An edge whose cursor overran** rejects: the countdown does not come out even. -/
theorem round_end_gt {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (hm : m ≤ bs.length) (hj : j = t.1.length) (e : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (hgt : e.2.2.length < m) :
    ∃ (p : Nat) (c : TM2.Cfg alph QLbl St), p ≤ 3 * (bs.length * (2 * bs.length + 3))
        + (30 * bs.length + 30) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m)) c ∧
      Halted clProgram c ∧ accepts c = false := by
  obtain ⟨p0, hp0, hrun0⟩ := round_efin h i j m hj
  obtain ⟨p1, inp, o, n, hp1, hinv, hn, hrun1⟩ :=
    c_over h i j m 0 0 0 hm e he (by omega)
  obtain ⟨sk', hsk'⟩ : ∃ sk', m - e.2.2.length = sk' + 1 := ⟨m - e.2.2.length - 1, by omega⟩
  have hqex : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .qex) inp o (cst i j m (m - e.2.2.length) 0 0 0 0 0 n))
      (cfg .start (QLbl.sw .s8 .qend) inp o
        (cst i j m (m - e.2.2.length) 0 0 0 0 0 n)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s8 .qex) (QLbl.sw .s8 .qrej) (QLbl.sw .s8 .qend) Ctr.flag rfl .start inp o
      (cst i j m (m - e.2.2.length) 0 0 0 0 0 n) rfl)
  have hqend := step_emptyContOn_cons (M := clProgram) (QLbl.sw .s8 .qend) (QLbl.sw .s8 .eok)
    (d := Ctr.skip) rfl .start inp o (cst i j m (m - e.2.2.length) 0 0 0 0 0 n)
    (List.replicate sk' ()) (by rw [cst_skip_val, hsk']; exact List.replicate_succ ..)
  refine ⟨p0 + p1 + 1 + 1,
    hlt .reject inp o
      (Function.update (cst i j m (m - e.2.2.length) 0 0 0 0 0 n) Ctr.skip
        (List.replicate sk' ())),
    by omega,
    RunsTo.trans (RunsTo.trans (RunsTo.trans hrun0 hrun1) hqex) (RunsTo.one hqend),
    Silmaril.Proofs.Computability.Pds.Grammar.halted_hlt _ _ _ _, ?_⟩
  rw [Silmaril.Proofs.Computability.Pds.Grammar.accepts_hlt]
  simp

/-- The shared tail of an edge that checked out: the cursor came out even. -/
theorem round_end_even {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (hm : m ≤ bs.length) (hj : j = t.1.length) (e : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (heq : m = e.2.2.length) :
    ∃ (p : Nat) (inp o : List Bool), p ≤ 3 * (bs.length * (2 * bs.length + 3))
        + (30 * bs.length + 30) ∧ o.reverse ++ inp = bs ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m))
        (cfg .start (QLbl.sw .s8 .eok) inp o
          (cst i j m 0 0 0 0 0 0 (t.2.2.2.1.length - i - 1))) := by
  obtain ⟨p0, hp0, hrun0⟩ := round_efin h i j m hj
  obtain ⟨p1, inp, o, n, hp1, hinv, hn, hrun1⟩ :=
    c_over h i j m 0 0 0 hm e he (by omega)
  rw [show m - e.2.2.length = 0 from by omega] at hrun1
  have hqex : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .qex) inp o (cst i j m 0 0 0 0 0 0 n))
      (cfg .start (QLbl.sw .s8 .qend) inp o (cst i j m 0 0 0 0 0 0 n)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s8 .qex) (QLbl.sw .s8 .qrej) (QLbl.sw .s8 .qend) Ctr.flag rfl .start inp o
      (cst i j m 0 0 0 0 0 0 n) rfl)
  have hqend : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .qend) inp o (cst i j m 0 0 0 0 0 0 n))
      (cfg .start (QLbl.sw .s8 .eok) inp o (cst i j m 0 0 0 0 0 0 n)) :=
    RunsTo.one (step_emptyContOn_nil (M := clProgram) (QLbl.sw .s8 .qend) (QLbl.sw .s8 .eok)
      (d := Ctr.skip) rfl .start inp o (cst i j m 0 0 0 0 0 0 n) rfl)
  rw [← hn]
  exact ⟨p0 + p1 + 1 + 1, inp, o, by omega, hinv,
    RunsTo.trans (RunsTo.trans (RunsTo.trans hrun0 hrun1) hqex) hqend⟩

/-- **An edge that checked out, with edges left**: the edge index advances and the state index
and cursor start again. -/
theorem round_end_more {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (hm : m ≤ bs.length) (hj : j = t.1.length) (e : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (heq : m = e.2.2.length)
    (hmore : i + 1 < t.2.2.2.1.length) :
    ∃ (p : Nat), p ≤ 3 * (bs.length * (2 * bs.length + 3)) + (36 * bs.length + 40) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m))
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent (i + 1) 0 0)) := by
  obtain ⟨p0, inp, o, hp0, hinv, hrun0⟩ := round_end_even h i j m hm hj e he heq
  set n := t.2.2.2.1.length - i - 1 with hn
  obtain ⟨n', hn'⟩ : ∃ n', n = n' + 1 := ⟨n - 1, by omega⟩
  have heok : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .eok) inp o (cst i j m 0 0 0 0 0 0 n))
      (cfg .start (QLbl.sw .s8 .more) inp o (cst i j m 0 0 0 0 0 0 n')) := by
    have h' := Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_cons (M := clProgram)
      (QLbl.sw .s8 .eok) (QLbl.sw .s8 .more) (QLbl.sw .s8 .qdone) Ctr.c0 rfl .start inp o
      (cst i j m 0 0 0 0 0 0 n) (List.replicate n' ())
      (by rw [cst_c0_val, hn']; exact List.replicate_succ ..)
    rw [cst_c0] at h'
    exact RunsTo.one h'
  have hmclr0 : RunsTo clProgram (n' + 1)
      (cfg .start (QLbl.sw .s8 .more) inp o (cst i j m 0 0 0 0 0 0 n'))
      (cfg .start (QLbl.sw .s8 .mclr) inp o (cst i j m 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s8 .more) (cont := QLbl.sw .s8 .mclr) (d := Ctr.c0) rfl n' .start inp o
      (cst i j m 0 0 0 0 0 0 n') rfl
    rw [cst_c0_nil] at h'
    exact h'
  have hmclr : RunsTo clProgram (m + 1)
      (cfg .start (QLbl.sw .s8 .mclr) inp o (cst i j m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s8 .jclr) inp o (cst i j 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s8 .mclr) (cont := QLbl.sw .s8 .jclr) (d := Ctr.cur) rfl m .start inp o
      (cst i j m 0 0 0 0 0 0 0) rfl
    rw [cst_cur_nil] at h'
    exact h'
  have hjclr : RunsTo clProgram (j + 1)
      (cfg .start (QLbl.sw .s8 .jclr) inp o (cst i j 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s8 .iup) inp o (cst i 0 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.clear_run (M := clProgram)
      (L := QLbl.sw .s8 .jclr) (cont := QLbl.sw .s8 .iup) (d := Ctr.ix2) rfl j .start inp o
      (cst i j 0 0 0 0 0 0 0 0) rfl
    rw [cst_ix2_nil] at h'
    exact h'
  have hiup : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .iup) inp o (cst i 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s8 .apark) inp o (cst (i + 1) 0 0 0 0 0 0 0 0 0)) := by
    have h' := Table.step_push (M := clProgram) (QLbl.sw .s8 .iup) (QLbl.sw .s8 .apark)
      (d := Ctr.idx) rfl .start inp o (cst i 0 0 0 0 0 0 0 0 0)
    rw [cst_idx_val, show (() :: List.replicate i ()) = List.replicate (i + 1) () from
      (List.replicate_succ ..).symm, cst_idx] at h'
    exact RunsTo.one h'
  have hapark : RunsTo clProgram (inp.length + 1)
      (cfg .start (QLbl.sw .s8 .apark) inp o (cst (i + 1) 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .rstA) [] bs.reverse (cst (i + 1) 0 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s8 .apark) (cont := QLbl.sw .s7 .rstA) rfl inp .start o
      (cst (i + 1) 0 0 0 0 0 0 0 0 0)
    have hout : inp.reverse ++ o = bs.reverse := by
      rw [← hinv, List.reverse_append, List.reverse_reverse]
    rw [hout] at h'
    exact h'
  have hrst : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s7 .rstA) [] bs.reverse (cst (i + 1) 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .dupI) bs [] (cst (i + 1) 0 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s7 .rstA) (cont := QLbl.sw .s7 .dupI) rfl bs.reverse .start []
      (cst (i + 1) 0 0 0 0 0 0 0 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  have hdup : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .dupI) bs [] (cst (i + 1) 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s7 .cpI) bs [] (cst (i + 1) 0 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.dup_run (M := clProgram)
      (L := QLbl.sw .s7 .dupI) (cont := QLbl.sw .s7 .cpI) (src := Ctr.ix2) (d₁ := Ctr.skip)
      (d₂ := Ctr.bk3) rfl (by decide) (by decide) (by decide) 0 .start bs []
      (cst (i + 1) 0 0 0 0 0 0 0 0 0) rfl
    have e1 : cst (i + 1) 0 0 0 0 0 0 0 0 0 Ctr.skip = ([] : List Unit) := rfl
    have e2 : cst (i + 1) 0 0 0 0 0 0 0 0 0 Ctr.bk3 = ([] : List Unit) := rfl
    rw [e1, e2, cst_ix2_nil, List.append_nil, cst_skip, cst_bk3] at h'
    simpa using h'
  have hcp : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s7 .cpI) bs [] (cst (i + 1) 0 0 0 0 0 0 0 0 0))
      (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs []
        (cst (i + 1) 0 0 0 0 0 0 0 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.copy_run (M := clProgram)
      (L := QLbl.sw .s7 .cpI) (cont := QLbl.lst (.ls' .s7 .dstates) LPos.l1) (src := Ctr.bk3)
      (dst := Ctr.ix2) rfl (by decide) 0 .start bs [] (cst (i + 1) 0 0 0 0 0 0 0 0 0) rfl
    have e3 : cst (i + 1) 0 0 0 0 0 0 0 0 0 Ctr.ix2 = ([] : List Unit) := rfl
    rw [e3, List.append_nil, cst_bk3_nil, cst_ix2] at h'
    simpa using h'
  have hjle : j ≤ bs.length := by
    obtain ⟨-, hasle⟩ := states_idx_le h
    omega
  have hesle := edges_len_le h
  have hinple : inp.length ≤ bs.length := by
    rw [← hinv, List.length_append]
    omega
  refine ⟨p0 + 1 + (n' + 1) + (m + 1) + (j + 1) + 1 + (inp.length + 1) + (bs.length + 1) + 1 + 1,
    by omega, ?_⟩
  rw [cent_eq]
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans (RunsTo.trans (RunsTo.trans hrun0 heok) hmclr0) hmclr) hjclr) hiup) hapark)
      hrst) hdup) hcp

/-- **The last edge checked out**: the pass hands over, with the encoding whole and every
counter it kept dropped. -/
theorem round_end_done {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (i j m : Nat) (hm : m ≤ bs.length) (hj : j = t.1.length) (e : EdgeTuple)
    (he : t.2.2.2.1[i]? = some e) (heq : m = e.2.2.length)
    (hlast : i + 1 = t.2.2.2.1.length) :
    ∃ (p : Nat), p ≤ 3 * (bs.length * (2 * bs.length + 3)) + (38 * bs.length + 45) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m))
        (cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) := by
  obtain ⟨p0, inp, o, hp0, hinv, hrun0⟩ := round_end_even h i j m hm hj e he heq
  have hn0 : t.2.2.2.1.length - i - 1 = 0 := by omega
  rw [hn0] at hrun0
  have heok : RunsTo clProgram 1
      (cfg .start (QLbl.sw .s8 .eok) inp o (cst i j m 0 0 0 0 0 0 0))
      (cfg .start (QLbl.sw .s8 .qdone) inp o (cst i j m 0 0 0 0 0 0 0)) :=
    RunsTo.one (Silmaril.Proofs.Computability.Pds.Grammar.step_loopCtr_nil (M := clProgram)
      (QLbl.sw .s8 .eok) (QLbl.sw .s8 .more) (QLbl.sw .s8 .qdone) Ctr.c0 rfl .start inp o
      (cst i j m 0 0 0 0 0 0 0) rfl)
  have hjle : j ≤ bs.length := by
    obtain ⟨-, hasle⟩ := states_idx_le h
    omega
  have hile : i ≤ bs.length := by
    have hle := edges_len_le h
    omega
  obtain ⟨p2, hp2, hrun2⟩ :=
    h_over (bs := bs) (QLbl.sw .s8 .qdone) rfl i j m 0 0 inp o hinv hile hjle hm (by omega)
      (by omega)
  refine ⟨p0 + 1 + p2, by omega, ?_⟩
  rw [cent_eq]
  exact RunsTo.trans (RunsTo.trans hrun0 heok) hrun2

/-! ## A query with no edges

Then the pass has nothing to check, and the walk that would locate the first edge runs off the
end of the list — which is exactly where the handover sits. Whether the key was read first
depends on whether any state is declared, so there are two ways in. -/

/-- **No edges, and a declared state**: the scan's prelude runs off the end of the edges
list. -/
theorem round_empty_s {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (hes : t.2.2.2.1 = []) (q : Nat ⊕ Nat) (hq : t.1[0]? = some q) :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (20 * bs.length + 30) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent 0 0 0))
        (cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) := by
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hqmem : q ∈ t.1 := List.mem_of_getElem? hq
  have hkle : idxOf q ≤ bs.length := hitems (idxOf q) (List.mem_map_of_mem hqmem)
  have htag : tagOf q ≤ 1 := by cases q <;> simp [tagOf]
  obtain ⟨j1, c1, x1, y1, hj1, hbs1, hasle', hx1L, hc1, hrun1⟩ := a_prefix .s7 0 0 0 0 h
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  have hinv1 : (c1.reverse ++ []).reverse ++ x1 = bs := split_step hinv0 hbs1
  obtain ⟨j2, c2, inp, hj2, hsp2, hrun2⟩ :=
    a_walk .s7 (QLbl.sw .s7 .park) rfl rfl rfl rfl rfl rfl bs.length 0 0 0 t.1 x1 y1
      (c1.reverse ++ []) 0 q hx1L hc1 hq
  have hinv2 : (c2.reverse ++ (c1.reverse ++ [])).reverse ++ inp = bs := split_step hinv1 hsp2
  -- the scan's prelude, up to the edges list
  have hpark : RunsTo clProgram (inp.length + 1)
      (cfg .start (QLbl.sw .s7 .park) inp (c2.reverse ++ (c1.reverse ++ []))
        (cst 0 0 0 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s7 .rst2) [] bs.reverse
        (cst 0 0 0 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.shift_run (M := clProgram)
      (L := QLbl.sw .s7 .park) (cont := QLbl.sw .s7 .rst2) rfl inp .start
      (c2.reverse ++ (c1.reverse ++ [])) (cst 0 0 0 0 0 0 (idxOf q) (tagOf q) 0 0)
    have hout : inp.reverse ++ (c2.reverse ++ (c1.reverse ++ [])) = bs.reverse := by
      rw [← hinv2, List.reverse_append, List.reverse_reverse]
    rw [hout] at h'
    exact h'
  have hrst2 : RunsTo clProgram (bs.length + 1)
      (cfg .start (QLbl.sw .s7 .rst2) [] bs.reverse (cst 0 0 0 0 0 0 (idxOf q) (tagOf q) 0 0))
      (cfg .start (QLbl.sw .s7 .cdup) bs [] (cst 0 0 0 0 0 0 (idxOf q) (tagOf q) 0 0)) := by
    have h' := Silmaril.Proofs.Computability.Pds.Work.restore_run (M := clProgram)
      (L := QLbl.sw .s7 .rst2) (cont := QLbl.sw .s7 .cdup) rfl bs.reverse .start []
      (cst 0 0 0 0 0 0 (idxOf q) (tagOf q) 0 0)
    rw [List.reverse_reverse, List.append_nil, List.length_reverse] at h'
    exact h'
  have hdup := b_dup .s7 rfl rfl 0 0 0 (idxOf q) (tagOf q) 0 bs []
  obtain ⟨j3, c3, x3, y3, hj3, hbs3, hesle, hx3L, hc3, hrun3⟩ :=
    b_prefix .s7 (by decide) (by decide) (by decide) rfl rfl h 0 0 0 0 (idxOf q) (tagOf q) 0 []
  have hinv3 : (c3.reverse ++ []).reverse ++ x3 = bs := split_step hinv0 hbs3
  rw [hes] at hc3 hrun3
  obtain ⟨j4, c4, hj4, hsp4, hrun4⟩ :=
    b_exhEdges bs.length .s7 (by decide) (QLbl.tag (.st' .s7 .qes) NPos.p1) rfl rfl 0 0 0
      (idxOf q) (tagOf q) 0 [] x3 y3 (c3.reverse ++ []) 0 hx3L hc3
  have hinv4 : (c4.reverse ++ (c3.reverse ++ [])).reverse ++ y3 = bs := split_step hinv3 hsp4
  simp only [List.length_nil] at hrun4
  rw [List.length_nil, Nat.zero_mul] at hj4
  obtain ⟨p5, hp5, hrun5⟩ :=
    h_over (bs := bs) (QLbl.sw .s7 .exh) rfl 0 0 0 (idxOf q) (tagOf q) y3
      (c4.reverse ++ (c3.reverse ++ [])) hinv4 (by omega) (by omega) (by omega) hkle htag
  have hinple : inp.length ≤ bs.length := by
    rw [← hinv2, List.length_append]
    omega
  have hmul : t.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ hasle
  refine ⟨j1 + j2 + (inp.length + 1) + (bs.length + 1) + 2 + j3 + j4 + p5, by omega, ?_⟩
  rw [cent_eq]
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans
    (RunsTo.trans hrun1 hrun2) hpark) hrst2) (by simpa using hdup)) hrun3) hrun4) hrun5

/-- **No edges and no declared states**: the compare traversal runs off the same end. -/
theorem round_empty_0 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, []))
    (hes : t.2.2.2.1 = []) (hst : t.1 = []) :
    ∃ (p : Nat), p ≤ bs.length * (2 * bs.length + 3) + (20 * bs.length + 30) ∧
      RunsTo clProgram p
        (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent 0 0 0))
        (cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) := by
  obtain ⟨p0, hp0, hrun0⟩ := round_efin h 0 0 0 (by rw [hst]; rfl)
  have henter := c_enter 0 0 0 0 0 0 bs
  have hinv0 : ([] : List Bool).reverse ++ bs = bs := by simp
  obtain ⟨j3, c3, x3, y3, hj3, hbs3, hesle, hx3L, hc3, hrun3⟩ :=
    b_prefix .s8 (by decide) (by decide) (by decide) rfl rfl h 0 0 0 0 0 0 0 []
  have hinv3 : (c3.reverse ++ []).reverse ++ x3 = bs := split_step hinv0 hbs3
  rw [hes] at hc3 hrun3
  obtain ⟨j4, c4, hj4, hsp4, hrun4⟩ :=
    b_exhEdges bs.length .s8 (by decide) (QLbl.tag (.st' .s8 .qes) NPos.p1) rfl rfl 0 0 0 0 0 0
      [] x3 y3 (c3.reverse ++ []) 0 hx3L hc3
  have hinv4 : (c4.reverse ++ (c3.reverse ++ [])).reverse ++ y3 = bs := split_step hinv3 hsp4
  simp only [List.length_nil] at hrun4
  rw [List.length_nil, Nat.zero_mul] at hj4
  obtain ⟨p5, hp5, hrun5⟩ :=
    h_over (bs := bs) (QLbl.sw .s8 .exh) rfl 0 0 0 0 0 y3 (c4.reverse ++ (c3.reverse ++ []))
      hinv4 (by omega) (by omega) (by omega) (by omega) (by omega)
  have hmul : t.1.length * (2 * bs.length + 3) ≤ bs.length * (2 * bs.length + 3) :=
    Nat.mul_le_mul_right _ (states_idx_le h).2
  refine ⟨p0 + (bs.length + 1 + 2) + j3 + j4 + p5, by omega, ?_⟩
  exact RunsTo.trans (RunsTo.trans (RunsTo.trans (RunsTo.trans hrun0
    (by simpa using henter)) hrun3) hrun4) hrun5

/-! ## The edges' conjunct of the validity check, in full

With canonicality decided, the machine decides `Checker.valid`'s **whole** edges conjunct: the
obligations' scope that the membership clause tests is implied by canonicality, and its tag test
**is** `Checker.edgeNoRoot`. -/

/-- Two clauses over a list are one clause over its items. -/
theorem all_pair {α : Type} (f g : α → Bool) :
    ∀ as : List α, (as.all f && as.all g) = as.all fun a => f a && g a := by
  intro as
  induction as with
  | nil => rfl
  | cons a as ih =>
    rw [List.all_cons, List.all_cons, List.all_cons, ← ih]
    cases f a <;> cases g a <;> simp

/-- One edge: the membership clause and canonicality together are `Checker.edgeOk`. -/
theorem edgeOk_clause (states : List (Nat ⊕ Nat)) (letters : List Nat)
    (e : Saturation.Edge (Nat ⊕ Nat) Nat) :
    ((decide (e.source ∈ states) && decide (e.letter ∈ letters) &&
        (e.targets.all fun x => decide (x ∈ states) && x.isRight)) &&
      decide (e.targets = Saturation.canon states e.targets))
      = Checker.edgeOk states letters e := by
  have hsplit : (e.targets.all fun x => decide (x ∈ states) && x.isRight)
      = ((e.targets.all fun x => decide (x ∈ states)) && Checker.edgeNoRoot e) := by
    rw [Checker.edgeNoRoot, all_pair]
  rw [Checker.edgeOk, hsplit]
  by_cases hc : e.targets = Saturation.canon states e.targets
  · have hscope : (e.targets.all fun x => decide (x ∈ states)) = true := by
      rw [List.all_eq_true]
      intro x hx
      exact decide_eq_true (canon_subset states e.targets hc x hx)
    rw [hscope, decide_eq_true hc]
    cases decide (e.source ∈ states) <;> cases decide (e.letter ∈ letters) <;>
      cases Checker.edgeNoRoot e <;> simp
  · rw [decide_eq_false hc]
    simp

/-- **The machine decides `Checker.valid`'s edges conjunct**: the clause the membership sweeps
decide and the clause this pass decides are, together, `Checker.edgeOk` for every edge. -/
theorem edgesOk_iff (q : Query) :
    (edgeClause q && canonClause q) = q.edges.all (Checker.edgeOk q.states q.letters) := by
  rw [edgeClause, canonClause, all_pair]
  induction q.edges with
  | nil => rfl
  | cons e es ih =>
    rw [List.all_cons, List.all_cons, ih, edgeOk_clause]

/-! ## The rounds, as one induction

The round state is three indices, so the measure is two-dimensional: how many edges are left,
and how far into the declared states this edge has got. `restOf` is what the pass still has to
check from that state, and it is the walk itself. -/

/-- **What the pass has left to check** from a round state: this edge's walk from the state
index and the cursor, and every later edge's walk from the start. -/
def restOf (S : List (Nat ⊕ Nat)) (es : List EdgeTuple) (i j m : Nat) : Bool :=
  match es[i]? with
  | none => true
  | some e => cwalk e.2.2 (S.drop j) m && (es.drop (i + 1)).all fun e' => cwalk e'.2.2 S 0

/-- At the start, what is left to check is the clause. -/
theorem restOf_start (t : QueryTuple) :
    restOf t.1 t.2.2.2.1 0 0 0 = tupleCanon t := by
  rw [cwalk_tupleCanon, restOf]
  cases t.2.2.2.1 with
  | nil => simp
  | cons e es =>
    simp only [List.getElem?_cons_zero, List.drop_zero, List.drop_succ_cons, List.all_cons]

/-- Dropping one more edge peels the next edge's walk off. -/
theorem all_drop_succ (es : List EdgeTuple) (f : EdgeTuple → Bool) (i : Nat) (e : EdgeTuple)
    (he : es[i + 1]? = some e) :
    (es.drop (i + 1)).all f = (f e && (es.drop (i + 2)).all f) := by
  have hd : es.drop (i + 1) = e :: es.drop (i + 2) := by
    have hlt : i + 1 < es.length := by
      by_contra hc
      rw [List.getElem?_eq_none (by omega)] at he
      simp at he
    have hget : es[i + 1] = e := by
      have h' := List.getElem?_eq_getElem hlt
      rw [h'] at he
      simpa using he
    rw [List.drop_eq_getElem_cons hlt, hget]
  rw [hd, List.all_cons]

/-- **The rounds**, as one induction on the remaining work. -/
theorem rounds {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    ∀ (n i j m : Nat), i < t.2.2.2.1.length → j ≤ t.1.length → m ≤ bs.length →
      (t.2.2.2.1.length - i) * (t.1.length + 1) + (t.1.length - j) ≤ n →
      ∃ (p : Nat) (c : TM2.Cfg alph QLbl St), p ≤ (n + 1) * cnRound bs.length ∧
        runSteps clProgram p
            (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent i j m)) = some c ∧
        (restOf t.1 t.2.2.2.1 i j m = true →
          c = cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) ∧
        (restOf t.1 t.2.2.2.1 i j m = false → Halted clProgram c ∧ accepts c = false) := by
  intro n
  induction n with
  | zero =>
    intro i j m hi hj hm hfuel
    -- no work left to do is impossible: an edge still has its own walk to run
    exfalso
    have h1 : 0 < t.2.2.2.1.length - i := by omega
    have h2 : 0 < (t.2.2.2.1.length - i) * (t.1.length + 1) :=
      Nat.mul_pos h1 (by omega)
    omega
  | succ n ih =>
    intro i j m hi hj hm hfuel
    obtain ⟨e, he⟩ : ∃ e, t.2.2.2.1[i]? = some e := by
      cases hget : t.2.2.2.1[i]? with
      | none => rw [List.getElem?_eq_none_iff] at hget; omega
      | some e => exact ⟨e, rfl⟩
    have hrest : restOf t.1 t.2.2.2.1 i j m
        = (cwalk e.2.2 (t.1.drop j) m
          && (t.2.2.2.1.drop (i + 1)).all fun e' => cwalk e'.2.2 t.1 0) := by
      rw [restOf, he]
    have hmem : e ∈ t.2.2.2.1 := List.mem_of_getElem? he
    have hedge := edge_bits h e hmem
    have hobslen : 2 * e.2.2.length + 2 ≤ (fQEdge.enc e).length := by
      have h2 : (fQEdge.enc e).length
          = (encStateB e.1).length + ((encNum e.2.1).length
            + ((encNum e.2.2.length).length + (e.2.2.flatMap encStateB).length)) := by
        simp only [show fQEdge.enc = encProd encStateB (encProd encNum (encListB encStateB))
          from rfl, encProd, encListB, List.length_append]
      have h3 : (encNum e.2.2.length).length = 2 * e.2.2.length + 2 :=
        Grammar.length_encNum e.2.2.length
      omega
    have hobsle : e.2.2.length ≤ bs.length := by omega
    by_cases hjlt : j < t.1.length
    · -- a declared state to check
      obtain ⟨q, hq⟩ : ∃ q, t.1[j]? = some q := by
        cases hget : t.1[j]? with
        | none => rw [List.getElem?_eq_none_iff] at hget; omega
        | some q => exact ⟨q, rfl⟩
      have hdrop : t.1.drop j = q :: t.1.drop (j + 1) := by
        have hget : t.1[j] = q := by
          have h' := List.getElem?_eq_getElem hjlt
          rw [h'] at hq
          simpa using hq
        rw [List.drop_eq_getElem_cons hjlt, hget]
      have hwalk : cwalk e.2.2 (t.1.drop j) m
          = (if q ∈ e.2.2 then (if e.2.2[m]? = some q then cwalk e.2.2 (t.1.drop (j + 1)) (m + 1)
              else false) else cwalk e.2.2 (t.1.drop (j + 1)) m) := by
        rw [hdrop]
        rfl
      by_cases hin : q ∈ e.2.2
      · -- the state is an obligation: the cursor must agree
        have hcount : 0 < countMatches q e.2.2 := (Work.countMatches_pos_iff q e.2.2).2 hin
        cases hcur : e.2.2[m]? with
        | none =>
          have hge : e.2.2.length ≤ m := by
            rw [List.getElem?_eq_none_iff] at hcur
            omega
          obtain ⟨p, c, hp, hrun, hhalt, hacc⟩ :=
            round_hit_none h i j m hm e he q hq hcount hge
          refine ⟨p, c, ?_, hrun, ?_, fun _ => ⟨hhalt, hacc⟩⟩
          · have h1 : cnRound bs.length ≤ (n + 1 + 1) * cnRound bs.length :=
              Nat.le_mul_of_pos_left _ (by omega)
            have hpc : p ≤ cnRound bs.length := by simp only [cnRound]; omega
            omega
          · intro htrue
            rw [hrest, hwalk] at htrue
            simp only [hin, ite_true, hcur, Bool.and_eq_true] at htrue
            simp at htrue
        | some ob =>
          by_cases hob : ob = q
          · rw [hob] at hcur
            obtain ⟨p, hp, hrun⟩ := round_hit h i j m hm e he q hq hcount hcur
            have hmlt : m < e.2.2.length := by
              by_contra hc
              rw [List.getElem?_eq_none (by omega)] at hcur
              simp at hcur
            obtain ⟨p2, c2, hp2, hrun2, hgood, hbad⟩ :=
              ih i (j + 1) (m + 1) hi (by omega) (by omega) (by
                have h1 : t.1.length - j = (t.1.length - (j + 1)) + 1 := by omega
                omega)
            refine ⟨p + p2, c2, ?_, RunsTo.trans hrun hrun2, ?_, ?_⟩
            · have h2 : (n + 1) * cnRound bs.length + cnRound bs.length
                  = (n + 1 + 1) * cnRound bs.length :=
                (Nat.succ_mul (n + 1) (cnRound bs.length)).symm
              have hpc : p ≤ cnRound bs.length := by simp only [cnRound]; omega
              omega
            · intro htrue
              refine hgood ?_
              rw [hrest, hwalk] at htrue
              simp only [hin, ite_true, hcur, Bool.and_eq_true] at htrue
              rw [restOf, he, Bool.and_eq_true]
              exact ⟨by simpa using htrue.1, htrue.2⟩
            · intro hfalse
              refine hbad ?_
              rw [hrest, hwalk] at hfalse
              simp only [hin, ite_true, hcur] at hfalse
              rw [restOf, he]
              simpa using hfalse
          · obtain ⟨p, c, hp, hrun, hhalt, hacc⟩ :=
              round_hit_ne h i j m hm e he q hq hcount ob hcur hob
            refine ⟨p, c, ?_, hrun, ?_, fun _ => ⟨hhalt, hacc⟩⟩
            · have h1 : cnRound bs.length ≤ (n + 1 + 1) * cnRound bs.length :=
                Nat.le_mul_of_pos_left _ (by omega)
              have hpc : p ≤ cnRound bs.length := by simp only [cnRound]; omega
              omega
            · intro htrue
              rw [hrest, hwalk] at htrue
              simp only [hin, ite_true, hcur, Option.some.injEq, hob, ite_false,
                Bool.and_eq_true] at htrue
              simp at htrue
      · -- the state is not an obligation: the cursor stands still
        have hcount : countMatches q e.2.2 = 0 := by
          by_contra hc
          exact hin ((Work.countMatches_pos_iff q e.2.2).1 (by omega))
        obtain ⟨p, hp, hrun⟩ := round_miss h i j m e he q hq hcount
        obtain ⟨p2, c2, hp2, hrun2, hgood, hbad⟩ :=
          ih i (j + 1) m hi (by omega) hm (by
            have h1 : t.1.length - j = (t.1.length - (j + 1)) + 1 := by omega
            omega)
        refine ⟨p + p2, c2, ?_, RunsTo.trans hrun hrun2, ?_, ?_⟩
        · have h2 : (n + 1) * cnRound bs.length + cnRound bs.length
              = (n + 1 + 1) * cnRound bs.length :=
            (Nat.succ_mul (n + 1) (cnRound bs.length)).symm
          have hpc : p ≤ cnRound bs.length := by simp only [cnRound]; omega
          omega
        · intro htrue
          refine hgood ?_
          rw [hrest, hwalk] at htrue
          simp only [hin, ite_false, Bool.and_eq_true] at htrue
          rw [restOf, he, Bool.and_eq_true]
          exact htrue
        · intro hfalse
          refine hbad ?_
          rw [hrest, hwalk] at hfalse
          simp only [hin, ite_false] at hfalse
          rw [restOf, he]
          exact hfalse
    · -- the declared states are exhausted: the cursor must come out even
      have hjeq : j = t.1.length := by omega
      have hwalk : cwalk e.2.2 (t.1.drop j) m = decide (m = e.2.2.length) := by
        rw [hjeq, List.drop_length]
        rfl
      by_cases hmeq : m = e.2.2.length
      · by_cases hlast : i + 1 = t.2.2.2.1.length
        · obtain ⟨p, hp, hrun⟩ := round_end_done h i j m hm hjeq e he hmeq hlast
          refine ⟨p, cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0), ?_,
            hrun, fun _ => rfl, ?_⟩
          · have h1 : cnRound bs.length ≤ (n + 1 + 1) * cnRound bs.length :=
              Nat.le_mul_of_pos_left _ (by omega)
            have hpc : p ≤ cnRound bs.length := by simp only [cnRound]; omega
            omega
          · intro hfalse
            rw [hrest, hwalk, hmeq] at hfalse
            simp only [decide_true, Bool.true_and] at hfalse
            rw [show t.2.2.2.1.drop (i + 1) = [] from by
              rw [List.drop_eq_nil_iff]; omega] at hfalse
            simp at hfalse
        · obtain ⟨e2, he2⟩ : ∃ e2, t.2.2.2.1[i + 1]? = some e2 := by
            cases hget : t.2.2.2.1[i + 1]? with
            | none => rw [List.getElem?_eq_none_iff] at hget; omega
            | some e2 => exact ⟨e2, rfl⟩
          obtain ⟨p, hp, hrun⟩ := round_end_more h i j m hm hjeq e he hmeq (by omega)
          obtain ⟨p2, c2, hp2, hrun2, hgood, hbad⟩ :=
            ih (i + 1) 0 0 (by omega) (by omega) (by omega) (by
              have h1 : t.2.2.2.1.length - i = (t.2.2.2.1.length - (i + 1)) + 1 := by omega
              have h2 : (t.2.2.2.1.length - i) * (t.1.length + 1)
                  = (t.2.2.2.1.length - (i + 1)) * (t.1.length + 1) + (t.1.length + 1) := by
                rw [h1, Nat.succ_mul]
              omega)
          refine ⟨p + p2, c2, ?_, RunsTo.trans hrun hrun2, ?_, ?_⟩
          · have h2 : (n + 1) * cnRound bs.length + cnRound bs.length
                = (n + 1 + 1) * cnRound bs.length :=
              (Nat.succ_mul (n + 1) (cnRound bs.length)).symm
            have hpc : p ≤ cnRound bs.length := by simp only [cnRound]; omega
            omega
          · intro htrue
            refine hgood ?_
            rw [hrest, hwalk, hmeq] at htrue
            simp only [decide_true, Bool.true_and] at htrue
            rw [all_drop_succ t.2.2.2.1 _ i e2 he2, Bool.and_eq_true] at htrue
            rw [restOf, he2, Bool.and_eq_true, List.drop_zero]
            exact ⟨htrue.1, by
              rw [show i + 1 + 1 = i + 2 from rfl]
              exact htrue.2⟩
          · intro hfalse
            refine hbad ?_
            rw [hrest, hwalk, hmeq] at hfalse
            simp only [decide_true, Bool.true_and] at hfalse
            rw [all_drop_succ t.2.2.2.1 _ i e2 he2] at hfalse
            rw [restOf, he2, List.drop_zero, show i + 1 + 1 = i + 2 from rfl]
            simpa using hfalse
      · have hbadwalk : restOf t.1 t.2.2.2.1 i j m = false := by
          rw [hrest, hwalk]
          simp [hmeq]
        rcases Nat.lt_or_ge m e.2.2.length with hlt | hge
        · obtain ⟨ob, hob⟩ : ∃ ob, e.2.2[m]? = some ob := by
            cases hget : e.2.2[m]? with
            | none => rw [List.getElem?_eq_none_iff] at hget; omega
            | some ob => exact ⟨ob, rfl⟩
          obtain ⟨p, c, hp, hrun, hhalt, hacc⟩ :=
            round_end_lt h i j m hm hjeq e he ob hob
          refine ⟨p, c, ?_, hrun, ?_, fun _ => ⟨hhalt, hacc⟩⟩
          · have h1 : cnRound bs.length ≤ (n + 1 + 1) * cnRound bs.length :=
              Nat.le_mul_of_pos_left _ (by omega)
            have hpc : p ≤ cnRound bs.length := by simp only [cnRound]; omega
            omega
          · intro htrue
            rw [hbadwalk] at htrue
            simp at htrue
        · obtain ⟨p, c, hp, hrun, hhalt, hacc⟩ :=
            round_end_gt h i j m hm hjeq e he (by omega)
          refine ⟨p, c, ?_, hrun, ?_, fun _ => ⟨hhalt, hacc⟩⟩
          · have h1 : cnRound bs.length ≤ (n + 1 + 1) * cnRound bs.length :=
              Nat.le_mul_of_pos_left _ (by omega)
            have hpc : p ≤ cnRound bs.length := by simp only [cnRound]; omega
            omega
          · intro htrue
            rw [hbadwalk] at htrue
            simp at htrue

/-! ## The pass, and the decision

The canonicality pass is the seventh; `Clause.pass1` … `Clause.pass6` decide the membership
clauses and `Table.Pass.seq` composes all seven into one decision. -/

/-- **The canonicality pass.** From the pass's entry, with the encoding on the input stack and
every counter clear, the machine either hands the next pass exactly that configuration — when
every edge's obligation list is the canonical one — or halts rejecting, within `cnSweep |bits|`
transitions. -/
theorem pass7 {bs : List Bool} {t : QueryTuple} (h : specQuery bs = some (t, [])) :
    Pass clProgram bs (QLbl.lst (.ls' .s7 .dstates) LPos.l1) (QLbl.sw .s13 .kini)
      (cnSweep bs.length) (tupleCanon t) := by
  have hcfg : (loc 0 0 0 0 0 : Ctr → List Unit) = cent 0 0 0 := by
    rw [loc_noCtr, cent_eq, cst_noCtr]
  have hexit : (cst 0 0 0 0 0 0 0 0 0 0 : Ctr → List Unit) = loc 0 0 0 0 0 := by
    rw [loc_noCtr, cst_noCtr]
  obtain ⟨hitems, hasle⟩ := states_idx_le h
  have hesle := edges_len_le h
  have hcnpos : 0 < cnRound bs.length := by simp only [cnRound]; omega
  cases hes : t.2.2.2.1 with
  | nil =>
    -- no edges: nothing to check, and the walk that would find the first one runs off the end
    have htrue : tupleCanon t = true := by rw [tupleCanon, hes]; rfl
    have hrun : ∃ (p : Nat), p ≤ cnSweep bs.length ∧
        RunsTo clProgram p
          (cfg .start (QLbl.lst (.ls' .s7 .dstates) LPos.l1) bs [] (cent 0 0 0))
          (cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0)) := by
      have hle : bs.length * (2 * bs.length + 3) + (20 * bs.length + 30) ≤ cnSweep bs.length := by
        have h1 : cnRound bs.length ≤ cnSweep bs.length := by
          rw [cnSweep]
          exact Nat.le_mul_of_pos_left _ (Nat.mul_pos (by omega) (by omega))
        simp only [cnRound] at h1
        omega
      cases hst : t.1 with
      | nil =>
        obtain ⟨p, hp, hr⟩ := round_empty_0 h hes hst
        exact ⟨p, by omega, hr⟩
      | cons q qs =>
        obtain ⟨p, hp, hr⟩ := round_empty_s h hes (q := q) (by rw [hst]; rfl)
        exact ⟨p, by omega, hr⟩
    obtain ⟨p, hp, hr⟩ := hrun
    refine ⟨p, cfg .start (QLbl.sw .s13 .kini) bs [] (cst 0 0 0 0 0 0 0 0 0 0), hp, ?_,
      fun _ => by rw [hexit], fun hf => absurd htrue (by rw [hf]; simp)⟩
    rw [hcfg]
    exact hr
  | cons e es =>
    -- the rounds, from the first edge and the first declared state
    have hlen : t.2.2.2.1.length = es.length + 1 := by rw [hes]; simp
    have hi : 0 < t.2.2.2.1.length := by omega
    obtain ⟨p, c, hp, hrun, hgood, hbad⟩ :=
      rounds h (t.2.2.2.1.length * (t.1.length + 1) + t.1.length) 0 0 0 hi (by omega)
        (by omega) (by simp)
    have hbound : (t.2.2.2.1.length * (t.1.length + 1) + t.1.length + 1) * cnRound bs.length
        ≤ cnSweep bs.length := by
      rw [cnSweep]
      refine Nat.mul_le_mul_right _ ?_
      have h1 : t.2.2.2.1.length * (t.1.length + 1) ≤ bs.length * (bs.length + 1) :=
        Nat.mul_le_mul hesle (by omega)
      have h2 : (bs.length + 1) * (bs.length + 1)
          = bs.length * (bs.length + 1) + (bs.length + 1) :=
        Nat.succ_mul bs.length (bs.length + 1)
      omega
    refine ⟨p, c, by omega, ?_, ?_, ?_⟩
    · rw [hcfg]
      exact hrun
    · intro hp'
      rw [hgood (by rw [restOf_start]; exact hp'), hexit]
    · intro hp'
      exact hbad (by rw [restOf_start]; exact hp')


end Silmaril.Proofs.Computability.Pds.Canon
