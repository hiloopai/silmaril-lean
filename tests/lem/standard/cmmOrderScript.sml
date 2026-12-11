Theory cmmOrder
Ancestors
  cmm lem_relation set_relation pred_set pair

(* The unused source binding is suppressed. Compare its RHS using the
   actual exported constants, keeping the native argument order explicit. *)

val _ = if #Thy (dest_thy_const “strict_linear_order”) = "set_relation" then ()
        else raise Fail "unexpected order constant"

Theorem predecessors:
  !r s. set_relation$finite_prefixes r s <=> !y. y IN s ==> FINITE {x | (x,y) IN r}
Proof
  simp [finite_prefixes_def]
QED

Theorem source_linear:
  !s r. cmm$relation_over s r /\ lem_relation$lem_is_total_order_on r s <=>
    set_relation$linear_order r s
Proof
  simp [relation_over_def, rel_over_def, lem_is_total_order_on_def,
        lem_is_partial_order_on_def, lem_is_reflexive_on_def,
        lem_transitive_on_def, lem_is_antisymmetric_on_def, lem_is_total_on_def,
        RES_FORALL_THM, linear_order_def, transitive_def, antisym_def,
        domain_def, range_def, SUBSET_DEF] >> metis_tac []
QED

Theorem strict_part:
  !s r. cmm$relation_over s r /\ lem_relation$lem_is_total_order_on r s ==>
    set_relation$strict_linear_order (set_relation$strict r) s
Proof
  metis_tac [source_linear, set_relationTheory.strict_linear_order]
QED

Theorem both_iff_empty:
  !s r. (cmm$relation_over s r /\ lem_relation$lem_is_total_order_on r s) /\
         set_relation$strict_linear_order r s <=> s = {} /\ r = {}
Proof
  rewrite_tac [source_linear] >>
  metis_tac [linear_order_def, strict_linear_order_def, MEMBER_NOT_EMPTY,
             empty_linear_order, empty_strict_linear_order]
QED

Theorem two_counterexamples:
  (cmm$relation_over {T} {(T,T)} /\ lem_relation$lem_is_total_order_on {(T,T)} {T}) /\
  ~set_relation$strict_linear_order {(T,T)} {T} /\
  ~(cmm$relation_over {T} {} /\ lem_relation$lem_is_total_order_on {} {T}) /\
  set_relation$strict_linear_order {} {T}
Proof
  rewrite_tac [source_linear] >>
  simp [linear_order_def, strict_linear_order_def, domain_def, range_def,
        SUBSET_DEF, transitive_def, antisym_def]
QED

(* Only the matching rows occur in the printed equations. Two
   completions that preserve every such hit can disagree elsewhere. *)

Theorem hb_hit:
  !x y r tail. cmm$consistent_hb (x,y,("hb",r)::tail) <=>
    lem_relation$lem_is_irreflexive (transitive_closure r)
Proof
  simp [consistent_hb_def]
QED

Theorem det_read_hit:
  !xo xw head r tail.
    cmm$det_read (xo,xw,head::("vse",r)::tail) <=>
    (!a. a IN xo.actions /\ is_load a ==>
         ((?w. w IN xo.actions /\ (w,a) IN r) <=>
          (?w. w IN xo.actions /\ (w,a) IN xw.rf)))
Proof
  simp [det_read_def, RES_FORALL_THM, RES_EXISTS_THM] >> metis_tac []
QED

Definition completed_read_def:
  completed_read d (xo,xw,rows) =
    if (?h r tail. rows = h::("vse",r)::tail)
    then cmm$det_read (xo,xw,rows) else d
End

Theorem completion_preserves_hits:
  !d xo xw h r tail.
    completed_read d (xo,xw,h::("vse",r)::tail) =
      cmm$det_read (xo,xw,h::("vse",r)::tail)
Proof
  simp [completed_read_def]
QED

Theorem misses_underdetermined:
  !xo xw h r.
    completed_read T (xo,xw,[]) /\ ~completed_read F (xo,xw,[]) /\
    completed_read T (xo,xw,[h;("hb",r)]) /\ ~completed_read F (xo,xw,[h;("hb",r)])
Proof
  simp [completed_read_def]
QED

Theorem completion_agrees_iff:
  !xo xw rows.
    (completed_read F (xo,xw,rows) = cmm$det_read (xo,xw,rows)) <=>
    (?h r tail. rows = h::("vse",r)::tail) \/ ~cmm$det_read (xo,xw,rows)
Proof
  rpt gen_tac >> Cases_on `?h r tail. rows = h::("vse",r)::tail` >> simp [completed_read_def]
QED

Theorem composition_member:
  !r s a c. (a,c) IN cmm$compose r s <=> ?b. (a,b) IN r /\ (b,c) IN s
Proof
  simp [cmmTheory.compose_def] >> metis_tac []
QED

fun closed th =
  if null (hyp th) andalso null (free_vars (concl th)) andalso
     List.all (fn s => s = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
  then () else raise Fail "open theorem or oracle"

val _ = List.app closed [predecessors, source_linear, strict_part, both_iff_empty, two_counterexamples,
                        hb_hit, det_read_hit, completion_preserves_hits, misses_underdetermined,
                        completion_agrees_iff, composition_member]
