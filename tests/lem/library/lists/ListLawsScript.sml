open HolKernel Parse boolLib bossLib lem_list_extraTheory lem_listTheory lem_sortingTheory relationTheory;
val _ = new_theory "ListLaws";

fun checked name th =
  if null (hyp th) andalso null (free_vars (concl th)) andalso
     List.all (fn tag => tag = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
  then save_thm (name, th)
  else raise Fail ("hypothesis, free variable or oracle in " ^ name);

val stop = checked "stop" (prove (
  ``!f x. f x = NONE ==> unfoldr f x = []``,
  simp [unfoldr_curried_def, unfoldr_tupled_primitive_def, WFREC_DEF]));

val head = checked "head" (prove (
  ``!f x b y. f x = SOME (b,y) ==> ?ys. unfoldr f x = b::ys``,
  simp [unfoldr_curried_def, unfoldr_tupled_primitive_def, WFREC_DEF]));

(* Check the hypotheses of the saved theorem itself. *)
val _ = if length (hyp unfoldr_def) = 2 then () else raise Fail "unexpected unfoldr hypotheses";
val eq = Q.SPECL [`x:'a`, `\z:'a. SOME (b:'b, z)`] unfoldr_def;
val bad = AP_TERM ``LENGTH : 'b list -> num`` eq;
val obstruction = checked "obstruction" (GEN_ALL (prove (
  mk_neg (list_mk_conj (hyp unfoldr_def)),
  strip_tac >> mp_tac bad >> simp [])));

val loop_nonempty = checked "loop_nonempty" (prove (
  ``!b x. unfoldr (\y. SOME (b,y)) x <> []``,
  simp [unfoldr_curried_def, unfoldr_tupled_primitive_def, WFREC_DEF]));

val index = checked "index" (prove (
  ``!xs n. list_index xs n = if n < LENGTH xs then SOME (EL n xs) else NONE``,
  Induct >> Cases_on `n` >> rw [list_index_def, listTheory.EL] >> fs [] >> decide_tac));

val invalid = checked "invalid" (prove (
  ``!n xs. LENGTH xs <= n ==> EL n xs = HD []``,
  Induct >> Cases_on `xs` >> simp [listTheory.EL]));

(* HOL4 checks adjacent elements, so transitivity is unnecessary. *)
val insertion_sorted = checked "insertion_sorted" (prove (
  ``!cmp e. (!x y. cmp x y \/ cmp y x) ==>
     !xs. SORTED cmp xs ==> SORTED cmp (INSERT_SORT_INSERT cmp e xs)``,
  rpt gen_tac >> strip_tac >> Induct >>
  simp [INSERT_SORT_INSERT_def] >> Cases_on `xs` >>
  rw [INSERT_SORT_INSERT_def] >> fs [INSERT_SORT_INSERT_def] >> metis_tac []));

(* The empty relation is transitive. Inserting into a sorted singleton
   is a counterexample to the implication of Sorting.insertBy_1. *)
val insertion = checked "insertion" (prove (
  ``let cmp = (\x:bool. \y:bool. F) in
      (!x y z. cmp x y /\ cmp y z ==> cmp x z) /\ SORTED cmp [F] /\
      INSERT_SORT_INSERT cmp T [F] = [T; F] /\
      ~SORTED cmp (INSERT_SORT_INSERT cmp T [F])``,
  EVAL_TAC >> simp []));

val dest = checked "dest" (prove (
  ``!xs acc x. dest_init_aux acc x xs =
       (REVERSE acc ++ FRONT (x::xs), LAST (x::xs))``,
  Induct >> simp [dest_init_aux_def, listTheory.FRONT_DEF, listTheory.LAST_DEF]));

val _ = export_theory();
