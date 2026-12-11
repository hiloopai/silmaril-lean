open HolKernel Parse boolLib bossLib printedTheory;

val _ = new_theory "product";

Theorem implicit_full:
  !x. x IN test48
Proof
  simp [test48_def]
QED

Theorem explicit_full:
  !x. x IN test49
Proof
  simp [test49_def]
QED

Theorem plane_full:
  !x y. (x,y) IN test50
Proof
  simp [test50_def]
QED

Theorem product_iff:
  !s xs x y. (x,y) IN test51 s xs <=> x IN s /\ MEM y xs
Proof
  simp [test51_def]
QED

Theorem empty:
  !x. ~(x IN test53)
Proof
  simp [test53_def]
QED

Theorem both_iff:
  !p xs. test54 p xs <=>
    (!y. MEM y xs ==> !z. MEM z xs ==> p y (FST z) (SND z))
Proof
  simp [test54_def, RES_FORALL_THM, pairTheory.FORALL_PROD]
QED

Theorem first_iff:
  !p xs. test55 p xs <=>
    (!y. MEM y xs ==> !z. MEM z xs ==> p y (FST z))
Proof
  simp [test55_def, RES_FORALL_THM, pairTheory.FORALL_PROD]
QED

Theorem seconds:
  !xs z. test62 z xs = MAP SND xs
Proof
  simp [test62_def] >> Induct >> simp [pairTheory.FORALL_PROD]
QED

Theorem projection:
  test66 = {2}
Proof
  simp [pred_setTheory.EXTENSION, test66_def]
QED

val _ =
  if List.all (fn th => null (hyp th) andalso null (free_vars (concl th)) andalso
      List.all (fn s => s = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th))))
    [implicit_full, explicit_full, plane_full, product_iff, empty, both_iff, first_iff, seconds, projection]
  then () else raise Fail "free variable, hypothesis or oracle";

val _ = export_theory();
