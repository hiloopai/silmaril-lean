open HolKernel Parse boolLib bossLib mTheory missedTheory
val _ = new_theory "cases";

Theorem first_five:
 test1 = SOME 4 /\ (test2:'a option) = NONE /\ (test3:'b option) = NONE /\
 test4 = SOME 3 /\ test5 = SOME (1,1,1)
Proof
  simp [test1_def, test2_def, test3_def, test4_def, test5_def, return_def, bind_def]
QED

Theorem sixth:
 !f x. test6 f x =
  (case f x of NONE => NONE | SOME a =>
     (case f (a + 4) of NONE => NONE | SOME b => f (a + b)))
Proof
  simp [test6_def, bind_def]
QED

Theorem unmatched:
 missed () = ARB
Proof
  simp [missed_def, return_def, bind_def]
QED

val _ =
  if List.all (fn th => null (hyp th) andalso null (free_vars (concl th)) andalso
      List.all (fn s => s = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))) [first_five, sixth, unmatched]
  then () else raise Fail "free variable, hypothesis or oracle";
val _ = export_theory();
