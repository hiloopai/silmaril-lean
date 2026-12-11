open HolKernel Parse boolLib bossLib pred_setTheory printedTheory;

val _ = new_theory "utils";

Theorem step_commutes:
  !f x y z.
    (\x k. if f x then x INSERT k else k) x ((\x k. if f x then x INSERT k else k) y z) =
    (\x k. if f x then x INSERT k else k) y ((\x k. if f x then x INSERT k else k) x z)
Proof
  rpt gen_tac >> Cases_on ‘f x’ >> Cases_on ‘f y’ >> simp [INSERT_COMM]
QED

Theorem filter_members:
  !s. FINITE s ==> !f y. (y IN set_filter f s <=> y IN s /\ f y)
Proof
  simp [set_filter_def] >> Induct_on ‘FINITE’ >>
  simp [MATCH_MP ITSET_REDUCTION (Q.SPEC ‘f’ step_commutes)] >>
  rpt strip_tac >> Cases_on ‘f e’ >> Cases_on ‘y = e’ >> simp []
QED

Theorem restrict_members:
  !r s x y. FINITE r ==> ((x,y) IN restrict r s <=> (x,y) IN r /\ x IN s /\ y IN s)
Proof
  simp [restrict_def, filter_members]
QED

Theorem option_members:
  !f s y. y IN set_option_map f s <=> ?x. x IN s /\ f x = SOME y
Proof
  simp [set_option_map_def] >> rpt gen_tac >> eq_tac >> strip_tac >>
  qexists_tac ‘x’ >> Cases_on ‘f x’ >> fs []
QED

val _ =
  if List.all (fn th => null (hyp th) andalso null (free_vars (concl th)) andalso
      List.all (fn s => s = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th))))
    [filter_members, restrict_members, option_members]
  then () else raise Fail "free variable, hypothesis or oracle";

val _ = export_theory();
