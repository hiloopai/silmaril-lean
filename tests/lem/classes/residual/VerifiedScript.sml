open HolKernel Parse boolLib bossLib probeTheory;
val _ = new_theory "Verified"

val (narrow_eq, _) = Defn.tprove_no_defn
  ((narrow_def, narrow_ind), WF_REL_TAC `measure (\(d,b,x). if b then 0 else 1)` >> simp [])
val (wide_eq, _) = Defn.tprove_no_defn
  ((wide_def, wide_ind), WF_REL_TAC `measure (\(e,d,b,x,y). if b then 0 else 1)` >> simp [])

Theorem narrow_result:
  narrow d b x = d.probe_method x
Proof
  Cases_on `b` >> simp[Once narrow_eq] >> simp[Once narrow_eq]
QED

Theorem wide_result:
  wide e d b x y = d.probe_method x
Proof
  Cases_on `b` >> simp[Once wide_eq, narrow_result] >> simp[Once wide_eq, narrow_result]
QED

fun check th =
  let val (oracles, _) = Tag.dest_tag (Thm.tag th)
  in if null (hyp th) andalso (Tag.isDisk (Thm.tag th) orelse Tag.isEmpty (Thm.tag th)) then
       print ("Verified with " ^ String.concatWith ", " oracles ^ "\n")
     else raise Fail "unexpected hypothesis or oracle" end

val _ = List.app check [wide_result, narrow_result]
val _ = export_theory()
