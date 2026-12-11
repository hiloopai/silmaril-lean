open HolKernel Parse boolLib bossLib vineTheory layersTheory graftTheory CheckedGoals
val _ = new_theory "verifyGraft"

(* Lem resolves the conflict with the names of the closed cycle by
   suffixing every constructor of the two new types. *)
val _ = matches
  ``(!x (f:'a -> 'r) g. layers$knot_CASE (layers$Load0 x) f g = f x) /\
    (!xs:vine$vine2 list. !(f:'a -> 'r) g. layers$knot_CASE (layers$Back0 xs) f g = g xs)`` knot_case_def
val _ = matches
  ``(!x (f:'a -> 'r) g. layers$vine_CASE (layers$Leaf0 x) f g = f x) /\
    (!p:'a # (bool # 'a) layers$knot. !(f:'a -> 'r) g. layers$vine_CASE (layers$Rise0 p) f g = g p)`` vine_case_def
val _ = matches
  ``!f x:'a. graft$grow f x = layers$Rise0 (f, layers$Load0 (T,x))`` grow_def
val _ = matches
  ``!d:'a. !t. graft$fetch d t =
       case t of layers$Rise0 (_, layers$Load0 (_, x)) => x | _ => d`` fetch_def
val _ = if can (matches ``!f x:bool. graft$grow f x = layers$Rise0 (f, layers$Load0 (T,x))``) grow_def
        then raise Fail "accepted a monomorphic specialization" else ()

val _ = checkGoal (
  ``!d f x:'a. graft$fetch d (graft$grow f x) = x``, simp [fetch_def,grow_def])

val _ = checkGoal (
  ``(!d x:'a. graft$fetch d (layers$Leaf0 x) = d) /\
    (!d f:'a. !xs:vine$vine2 list. graft$fetch d (layers$Rise0 (f,layers$Back0 xs)) = d) /\
    (!d f x:'a. !b. graft$fetch d (layers$Rise0 (f,layers$Load0 (b,x))) = x)``,
  simp [fetch_def])

(* The three guarded cases characterize the entire polymorphic function. *)
val _ = checkGoal (
  ``!g:'a -> 'a layers$vine -> 'a.
    ((!d x. g d (layers$Leaf0 x) = d) /\
     (!d f xs. g d (layers$Rise0 (f,layers$Back0 xs)) = d) /\
     (!d f b x. g d (layers$Rise0 (f,layers$Load0 (b,x))) = x)) <=>
    g = graft$fetch``,
  gen_tac >> eq_tac >-
   (strip_tac >> rewrite_tac [FUN_EQ_THM] >> gen_tac >>
    Cases >> fs [fetch_def] >> Cases_on `p` >>
    Cases_on `r` >> fs [fetch_def] >> Cases_on `b` >> fs [fetch_def]) >>
  simp [fetch_def])

val _ = export_theory()
