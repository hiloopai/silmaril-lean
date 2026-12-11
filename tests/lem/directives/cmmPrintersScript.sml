Theory cmmPrinters
Ancestors
  cmm lem_relation pair pred_set set_relation countable_types string
Libs
  countable_typesLib

(* Inspect the constants HOL4 resolved in the two exported definitions. *)
fun expect thy name def =
  let val body = rhs (concl (SPEC_ALL def))
      val heads = find_terms (fn t => is_const t andalso #Name (dest_thy_const t) = name) body
  in case heads of
       [h] => if #Thy (dest_thy_const h) = thy then () else raise Fail name
     | _ => raise Fail name
  end

val _ = expect "pred_set" "countable" cmmTheory.well_formed_threads_def
val _ = expect "set_relation" "minimal_elements" cmmTheory.fringe_set_def

Theorem countable_formula:
  !s. pred_set$countable s <=>
    ?f : 'a -> num. !x y. x IN s /\ y IN s /\ f x = f y ==> x = y
Proof
  simp [countable_def, INJ_DEF, GSYM AND_IMP_INTRO]
QED

Theorem minimal_formula:
  !s r x. x IN set_relation$minimal_elements s r <=>
    x IN s /\ !y. y IN s /\ (y,x) IN r ==> x = y
Proof
  simp [minimal_elements_def]
QED

Theorem aid_countable:
  pred_set$countable (UNIV : aid set)
Proof
  rw [list_countable] >> irule finite_countable >> irule SUBSET_FINITE >>
  qexists_tac ‘UNIV’ >> simp []
QED

Theorem inj_aid_suffices:
  !s. cmm$inj_on cmm$aid_of s ==> pred_set$countable s
Proof
  rpt strip_tac >>
  ‘INJ aid_of s UNIV’ by (fs [inj_on_def, RES_FORALL_THM, INJ_DEF] >> metis_tac []) >>
  metis_tac [inj_countable, aid_countable]
QED

(* This stronger result uses the actual selected HOL4 wrappers in action. *)
Theorem actions_countable:
  !s : action set. pred_set$countable s
Proof
  gen_tac >>
  ‘countable (UNIV : action set)’ by
    (irule (countable_typesLib.mk_countable “:action”) >>
     irule finite_countable >> simp []) >>
  metis_tac [subset_countable, SUBSET_UNIV]
QED

Theorem fringe_agrees_iff:
  !e a. cmm$fringe_set e a = e.actions DIFF a <=>
    !x y. x IN e.actions DIFF a /\ y IN e.actions DIFF a /\
          (y,x) IN cmm$sbasw e ==> x = y
Proof
  rw [fringe_set_def, Once EXTENSION, minimal_formula] >> metis_tac []
QED

Theorem uncountable_example:
  ~pred_set$countable (POW (UNIV : num set))
Proof
  simp [infinite_pow_uncountable]
QED

Theorem fringe_differs:
  ?e. (!w rl. cmm$well_formed_threads (e,w,rl)) /\ cmm$fringe_set e {} <> e.actions
Proof
  qabbrev_tac ‘x = Fence "x" (Tid_hol 0) Seq_cst’ >>
  qabbrev_tac ‘y = Fence "y" (Tid_hol 0) Seq_cst’ >>
  qexists_tac ‘<| actions := {x;y}; threads := {Tid_hol 0}; lk := K Mutex;
                   sb := {(y,x)}; asw := {}; dd := {} |>’ >>
  ‘x <> y’ by simp [Abbr ‘x’, Abbr ‘y’] >>
  ‘transitive_closure {(y,x)} = {(y,x)}’ by
    (irule transitive_tc >> simp [transitive_def]) >>
  conj_tac
  >- (simp [well_formed_threads_def, actions_countable, sbasw_def, blocking_observed_def,
            well_formed_action_def, actions_respect_location_kinds_def, inj_on_def,
            relation_over_def, rel_over_def, domain_def, range_def, SUBSET_DEF,
            interthread_def, threadwise_def, indeterminate_sequencing_def,
            lem_is_strict_partial_order_def, lem_is_irreflexive_def, transitive_def,
            finite_prefixes_def, RES_FORALL_THM, RES_EXISTS_THM, FORALL_PROD,
            DISJ_IMP_THM, FORALL_AND_THM] >>
      simp [Abbr ‘x’, Abbr ‘y’, is_blocked_rmw_def, is_blocked_lock_def, aid_of_def, tid_of_def]) >>
  simp [fringe_set_def, sbasw_def, Once EXTENSION, minimal_formula] >>
  qexists_tac ‘x’ >> simp []
QED

fun closed th =
  if null (hyp th) andalso null (free_vars (concl th)) andalso
     List.all (fn s => s = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
  then () else raise Fail "open theorem or oracle"

val _ = List.app closed [countable_formula, minimal_formula, aid_countable,
  inj_aid_suffices, actions_countable, fringe_agrees_iff, uncountable_example, fringe_differs]
