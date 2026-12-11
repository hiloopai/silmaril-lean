open HolKernel Parse boolLib bossLib
open lem_boolTheory lem_basic_classesTheory lem_maybeTheory lem_functionTheory lem_tupleTheory sumTheory stringTheory
val _ = new_theory "Structural"
val _ = numLib.prefer_num()
fun checked label th =
  if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
  then print (label ^ " checked\n") else raise Fail (label ^ " unexpected tag or hypothesis")
fun verify label term tac =
  let val _ = print (label ^ " proving\n")
      val th = prove (term, tac)
  in if aconv term (concl th) then checked label th else raise Fail label end
(* INSERT_DECLARATIONS *)

val partition = DB.fetch "Structural" "SUM_PARTITION_def"
val sumBy = DB.fetch "Structural" "eitherEqualBy_def"
val ord = DB.fetch "Structural" "either_setElemCompare_def"

val partition_eq = prove (
  ``!xs. SUM_PARTITION xs = (MAP OUTL (FILTER ISL xs), MAP OUTR (FILTER ISR xs))``,
  Induct >> once_rewrite_tac [partition] >> simp [] >> Cases_on `h` >> simp [])
val _ = checked "partition_eq" partition_eq
val _ = verify "function_curry" ``!f a b. lem_function$curry f a b = CURRY f a b``
  (simp [curry_def])
val _ = verify "function_uncurry" ``!f x. lem_function$uncurry f x = UNCURRY f x``
  (gen_tac >> Cases >> simp [uncurry_def])
val _ = verify "option_cmp"
  ``!f x y. maybeCompare f NONE NONE = EQUAL /\ maybeCompare f NONE (SOME y) = LESS /\
    maybeCompare f (SOME x) NONE = GREATER /\ maybeCompare f (SOME x) (SOME y) = f x y``
  (simp [maybeCompare_def])
val _ = verify "sum_cmp"
  ``!f g l r s t. either_setElemCompare f g (INL l) (INR r) = LESS /\
    either_setElemCompare f g (INR s) (INL t) = GREATER /\
    either_setElemCompare f g (INL l) (INL t) = f l t /\
    either_setElemCompare f g (INR s) (INR r) = g s r`` (simp [ord])
val _ = verify "option_eq" ``maybeEqualBy (=) = (=)``
  (rw [FUN_EQ_THM] >> Cases_on `x` >> Cases_on `x'` >> simp [maybeEqualBy_def])
val _ = verify "sum_eq" ``eitherEqualBy (=) (=) = (=)``
  (rw [FUN_EQ_THM] >> Cases_on `x` >> Cases_on `x'` >> simp [sumBy])
val _ = verify "selector_iff"
  ``(!z:'a option. (case z of SOME v => v | NONE => failwith "fromJust of Nothing") = THE z)
       <=> (failwith "fromJust of Nothing" = THE (NONE : 'a option))``
  (simp [optionTheory.FORALL_OPTION])
val {Thy,Name,Ty} = dest_thy_const ``$THE``
val _ = if (Thy,Name) = ("option","THE") then () else raise Fail "THE resolved elsewhere"
val _ = ignore (Type.match_type Ty ``:'a option -> 'a``)
val _ = ignore (Type.match_type ``:'a option -> 'a`` Ty)
val _ = verify "unique_choice"
  ``!p x. ((some z. p z /\ !y. p y ==> z = y) = SOME x) <=>
    (p x /\ !y. p y ==> x = y)``
  (rpt gen_tac >> DEEP_INTRO_TAC optionTheory.some_intro >> simp [] >> metis_tac [])
val _ = verify "multiple"
  ``(some z:bool. T /\ !y. T ==> z = y) = NONE /\ (some z:bool. T) <> NONE``
  (simp [optionTheory.some_def, boolTheory.FORALL_BOOL])
