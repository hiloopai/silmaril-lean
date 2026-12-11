open HolKernel Parse boolLib bossLib vineTheory clientTheory CheckedGoals
val _ = new_theory "verifyVine"

val recursion =
  ``!leaf rise load back. ?(v:vine$vine2 -> 'a) (k:vine$knot3 -> 'b).
    (!b. v (vine$Leaf b) = leaf b) /\
    (!p. v (vine$Rise p) = rise p (FST p, k (SND p))) /\
    (!p. k (vine$Load p) = load p) /\
    (!xs. k (vine$Back xs) = back xs (MAP v xs))``
val _ = matches recursion vine2_Axiom
val _ = matches
  ``!P Q. (!b. P (vine$Leaf b)) /\
    (!p. (!k. k IN setSND p ==> Q k) ==> P (vine$Rise p)) /\
    (!p. Q (vine$Load p)) /\
    (!xs. (!x. MEM x xs ==> P x) ==> Q (vine$Back xs)) ==>
    (!v. P v) /\ (!k. Q k)`` vine2_induction

val _ = matches
  ``(!b (f:bool -> 'a) g. vine$vine2_CASE (vine$Leaf b) f g = f b) /\
    (!p (f:bool -> 'a) g. vine$vine2_CASE (vine$Rise p) f g = g p)`` vine2_case_def
val _ = matches
  ``(!p (f:bool # bool -> 'a) g. vine$knot3_CASE (vine$Load p) f g = f p) /\
    (!xs (f:bool # bool -> 'a) g. vine$knot3_CASE (vine$Back xs) f g = g xs)`` knot3_case_def

val _ = matches ``!x. client$bud x = vine$Rise (F, vine$Load (T, x))`` bud_def
val _ = matches ``!t. client$read t =
   (case t of vine$Rise (_, vine$Load (_, x)) => x | _ => F)`` read_def
val _ = matches ``client$fallen = vine$Rise (T, vine$Back [vine$Leaf T])`` fallen_def

val _ = checkGoal (
  ``(!x. client$read (client$bud x) = x) /\
    (!b xs. ~client$read (vine$Rise (b, vine$Back xs))) /\
    client$read (client$bud T) /\ ~client$read client$fallen``,
  simp [read_def,bud_def,fallen_def])

val _ = checkGoal (
  ``(!x y. vine$Leaf x = vine$Leaf y <=> x = y) /\
    (!p q. vine$Rise p = vine$Rise q <=> p = q) /\
    (!b p. vine$Leaf b <> vine$Rise p) /\
    (!p q. vine$Load p = vine$Load q <=> p = q) /\
    (!xs ys. vine$Back xs = vine$Back ys <=> xs = ys) /\
    (!p xs. vine$Load p <> vine$Back xs)``,
  simp [vine2_11,vine2_distinct,knot3_11,knot3_distinct])

val clauses =
  let val (steps,body) = strip_forall recursion
      val (fs,eqs) = strip_exists body
  in list_mk_abs (steps @ fs,eqs) end

val _ = checkGoal (
  ``!leaf rise load back v k u j.
    ^clauses leaf rise load back v k /\ ^clauses leaf rise load back u j ==>
    v = u /\ k = j``,
  rpt gen_tac >> BETA_TAC >> strip_tac >> rewrite_tac [FUN_EQ_THM] >>
  ho_match_mp_tac vine2_induction >> simp [] >> rpt strip_tac >>
  AP_TERM_TAC >> simp [listTheory.MAP_EQ_f] >> Cases_on `p` >> fs [])

val _ = checkGoal (
  ``!leaf rise load back v k. ^clauses leaf rise load back v k ==>
    v client$fallen =
      rise (T, vine$Back [vine$Leaf T]) (T, back [vine$Leaf T] [leaf T])``,
  BETA_TAC >> rewrite_tac [fallen_def] >> rpt strip_tac >> simp [])

(* Prefix order agrees with the repository's typeFields.
   A type variable here is an error. *)
fun typ t =
  let val {Thy,Tyop,Args} = dest_thy_type t
  in [Thy,Tyop,Int.toString (length Args)] @ List.concat (map typ Args) end
val rows = TextIO.openOut "vine.fields"
fun write thy name =
  let val {Thy,Name,Ty} = dest_thy_const (prim_mk_const {Thy=thy,Name=name})
  in TextIO.output (rows, String.concatWith " " ([Thy,Name] @ typ Ty) ^ "\n") end
val _ = List.app (write "vine") ["Leaf","Rise","Load","Back"]
val _ = List.app (write "client") ["bud","read","fallen"]
val _ = TextIO.closeOut rows
val _ = export_theory()
