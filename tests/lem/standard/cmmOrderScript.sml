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

fun closed th =
  if null (hyp th) andalso null (free_vars (concl th)) andalso
     List.all (fn s => s = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
  then () else raise Fail "open theorem or oracle"

val _ = List.app closed [predecessors, source_linear, strict_part, both_iff_empty, two_counterexamples]
