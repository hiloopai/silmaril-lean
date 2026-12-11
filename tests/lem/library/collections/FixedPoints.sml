Theory FixedPoints
Ancestors
  lem_set lem_set_extra arithmetic integer pred_set relation pair

Theorem wf_forces_finite:
  !R. WF R /\ (!x (f:'a set -> 'a set) fx.
    fx = f x /\ ~(fx SUBSET x) ==> R (f,fx UNION x) (f,x)) ==>
    FINITE (UNIV : 'a set)
Proof
  rpt strip_tac >> CCONTR_TAC >>
  qabbrev_tac ‘g = \s:'a set. {CHOICE (UNIV DIFF s)}’ >>
  ‘!s. FINITE s ==> ~(g s SUBSET s) /\ FINITE (g s)’ by
    (rw [Abbr ‘g’] >>
     ‘s <> UNIV’ by metis_tac [] >> ‘UNIV DIFF s <> {}’ by ASM_SET_TAC [] >>
     metis_tac [CHOICE_DEF, IN_DIFF]) >>
  qpat_x_assum ‘WF R’ (qspec_then ‘\p. FST p = g /\ FINITE (SND p)’ mp_tac o
    REWRITE_RULE [WF_DEF]) >>
  simp [FORALL_PROD, EXISTS_PROD] >>
  metis_tac [FINITE_EMPTY, FINITE_UNION]
QED

fun closed th =
  if null (hyp th) andalso null (free_vars (concl th)) andalso
     List.all (fn tag => tag = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
  then () else raise Fail "open theorem or oracle"
val _ = closed wf_forces_finite
val _ = closed (GEN_ALL (DISCH_ALL leastFixedPointUnbounded_def))

(* Instantiate the actual successor equation before simplification. *)
val (zero,step) = CONJ_PAIR leastFixedPoint_def
val steps = List.tabulate (5, fn n =>
  SIMP_RULE (srw_ss()) [LET_THM] (SPEC (numSyntax.term_of_int n) step))

fun bounded key tm =
  let val th = prove (tm, simp (zero::steps) >> simp [EXTENSION] >> metis_tac [])
      val _ = closed th
      val _ = if aconv tm (concl th) then () else raise Fail key
  in print ("PROVED " ^ key ^ "\n"); save_thm(key,th) end

(* Check the hypotheses of the actual generated equation at the type
   of the head of each printed assertion. This does not decide the assertion. *)
fun obstructed key tm =
  let
    val head = fst (strip_comb (lhs tm))
    val def = lem_set_extraTheory.leastFixedPointUnbounded_def
    val orig = fst (strip_comb (lhs (snd (strip_forall (concl def)))))
    val substTy = match_type (type_of orig) (type_of head)
    val prems = hyp (INST_TYPE substTy def)
    val _ = if aconv (inst substTy orig) head andalso length prems = 2 andalso
               null (free_vars tm) then () else raise Fail key
    val both = list_mk_conj prems
    val neg = mk_neg (list_mk_exists (free_vars both, both))
    val th = prove (neg, metis_tac [INST_TYPE substTy wf_forces_finite, INFINITE_NUM_UNIV, INFINITE_INT_UNIV])
    val _ = closed th
    val _ = if aconv neg (concl th) then () else raise Fail key
  in print ("OBSTRUCTED " ^ key ^ "\n"); save_thm ("no_relation_" ^ key, th) end
