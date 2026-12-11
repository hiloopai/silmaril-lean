open HolKernel Parse boolLib bossLib pred_setTheory relationTheory set_relationTheory printedTheory;
val _ = new_theory "down";

Theorem pred_members:
  !r x y. y IN immediate_predecessors r x <=> (y,x) IN r
Proof
  simp [immediate_predecessors_def, domain0_def, in_domain] >> metis_tac []
QED

Definition prev_def:
  prev r s = {y | ?z. z IN s /\ (y,z) IN r}
End

Theorem down_step:
  !r x. down_closure r x = fix (CARD (domain r UNION range r)) (prev r) {x}
Proof
  simp [down_closure_def,domain0_def,range0_def] >>
  rpt gen_tac >> AP_THM_TAC >> AP_TERM_TAC >>
  simp [FUN_EQ_THM,EXTENSION,prev_def,pred_members,in_domain] >> metis_tac []
QED

Theorem rows:
  (!f s. fix 0 f s = s) /\
  (!n f s. fix (SUC n) f s = if f s SUBSET s then s else fix n f (f s UNION s))
Proof
  conj_tac >> rpt gen_tac >> CONV_TAC (LAND_CONV (ONCE_REWRITE_CONV [fix_rw])) >> simp []
QED

Theorem stop:
  !d f. FINITE d /\ (!u. f u SUBSET d) ==>
    !n s. CARD (d DIFF s) <= n ==> f (fix n f s) SUBSET fix n f s
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp [rows] >-
    (rpt strip_tac >> first_assum (qspec_then ‘s’ mp_tac) >> ASM_SET_TAC []) >>
  rpt strip_tac >> Cases_on ‘f s SUBSET s’ >> simp [] >>
  ‘f s SUBSET d’ by simp [] >>
  ‘d DIFF (f s UNION s) PSUBSET d DIFF s’ by ASM_SET_TAC [PSUBSET_DEF] >>
  ‘CARD (d DIFF (f s UNION s)) < CARD (d DIFF s)’ by metis_tac [CARD_PSUBSET,FINITE_DIFF] >>
  first_x_assum irule >> decide_tac
QED

Theorem bounds:
  !f w. (!u. u SUBSET w ==> f u SUBSET w) ==>
    !n s. s SUBSET w ==> s SUBSET fix n f s /\ fix n f s SUBSET w
Proof
  rpt gen_tac >> strip_tac >> Induct >> simp [rows] >>
  gen_tac >> strip_tac >> Cases_on ‘f s SUBSET s’ >> simp [] >>
  first_x_assum (qspec_then ‘f s UNION s’ mp_tac) >> ASM_SET_TAC []
QED

Theorem incoming:
  !r s. prev r s SUBSET s ==>
    !y x. RTC (\a b. (a,b) IN r) y x ==> x IN s ==> y IN s
Proof
  rpt gen_tac >> strip_tac >> ho_match_mp_tac RTC_INDUCT >>
  fs [SUBSET_DEF,prev_def] >> metis_tac []
QED

Theorem down_members:
  !r x y. FINITE (domain r UNION range r) ==>
    (y IN down_closure r x <=> RTC (\a b. (a,b) IN r) y x)
Proof
  rpt gen_tac >> strip_tac >>
  qabbrev_tac ‘d = domain r UNION range r’ >>
  qabbrev_tac ‘w = {a | RTC (\u v. (u,v) IN r) a x}’ >>
  ‘!s. prev r s SUBSET d’ by (simp [Abbr ‘d’,prev_def,SUBSET_DEF,in_domain] >> metis_tac []) >>
  ‘CARD (d DIFF {x}) <= CARD d’ by (irule CARD_SUBSET >> simp []) >>
  ‘prev r (down_closure r x) SUBSET down_closure r x’ by
    (rewrite_tac [down_step] >> mp_tac (Q.SPECL [‘d’,‘prev r’] stop) >> simp [] >> metis_tac []) >>
  ‘{x} SUBSET w’ by simp [Abbr ‘w’,RTC_RULES] >>
  ‘!s. s SUBSET w ==> prev r s SUBSET w’ by
    (simp [Abbr ‘w’,SUBSET_DEF,prev_def] >>
     mp_tac (Q.SPEC ‘\a b. (a,b) IN r’ RTC_RULES) >> simp [] >> metis_tac []) >>
  ‘{x} SUBSET down_closure r x /\ down_closure r x SUBSET w’ by
    (mp_tac (Q.SPECL [‘prev r’,‘w’] bounds) >> impl_tac >- (first_assum ACCEPT_TAC) >>
     disch_then (qspecl_then [‘CARD (domain r UNION range r)’,‘{x}’] mp_tac) >>
     asm_rewrite_tac [down_step]) >>
  mp_tac (Q.SPECL [‘r’,‘down_closure r x’] incoming) >>
  asm_rewrite_tac [] >> fs [Abbr ‘w’,SUBSET_DEF] >> metis_tac []
QED

Definition chain_def:
  chain = {(a,b) | a = SUC b}
End

Theorem chain_hit:
  !n. RTC (\a b. (a,b) IN chain) n 0
Proof
  Induct >> simp [RTC_RULES] >>
  irule (CONJUNCT2 (SPEC_ALL RTC_RULES)) >> qexists_tac ‘n’ >>
  asm_rewrite_tac [] >> simp [chain_def]
QED

Theorem chain_bound:
  !n b s. (!x. x IN s ==> x <= b) ==> !y. y IN fix n (prev chain) s ==> y <= b+n
Proof
  Induct >> simp [rows] >>
  rpt gen_tac >> strip_tac >> Cases_on ‘prev chain s SUBSET s’ >> simp [] >-
    (rpt strip_tac >> ‘y <= b’ by metis_tac [] >> decide_tac) >>
  first_x_assum (qspecl_then [‘SUC b’,‘prev chain s UNION s’] mp_tac) >>
  impl_tac >- (simp [prev_def,chain_def] >> rpt strip_tac >> res_tac >> decide_tac) >>
  simp [arithmeticTheory.ADD_CLAUSES]
QED

Theorem missed_path:
  ?n. RTC (\a b. (a,b) IN chain) n 0 /\ n NOTIN down_closure chain 0
Proof
  qexists_tac ‘SUC (CARD (domain chain UNION range chain))’ >>
  simp [chain_hit,down_step] >>
  mp_tac (Q.SPECL [‘CARD (domain chain UNION range chain)’,‘0’,‘{0}’] chain_bound) >>
  impl_tac >- simp [] >>
  disch_then (qspec_then ‘SUC (CARD (domain chain UNION range chain))’ mp_tac) >> simp []
QED

Theorem infinite_pred:
  (1:num) IN immediate_predecessors UNIV (0:num)
Proof
  simp [pred_members]
QED

val _ =
  if List.all (fn th => null (hyp th) andalso null (free_vars (concl th)) andalso
      List.all (fn s => s = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th))))
    [rows, pred_members, down_members, infinite_pred, missed_path]
  then () else raise Fail "free variable, hypothesis or oracle";

val _ = export_theory();
