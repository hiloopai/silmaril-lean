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

open listTheory rich_listTheory sortingTheory;
val _ = numLib.prefer_num();

val map_tr_law = checked "map_tr_law" (prove (
  ``!xs a f. map_tr a f xs = REVERSE a ++ MAP f xs``,
  Induct >> simp [map_tr_def]));
val count_map_law = checked "count_map_law" (prove (
  ``!xs n f. count_map f xs n = MAP f xs``,
  Induct >> simp [count_map_def, map_tr_law]));

(* The saved equation requires a well-founded decrease on the third argument. *)
val split_eq = let
  val eq = Q.INST [`R` |-> `measure (\(a,n,xs). LENGTH xs)`] splitAtAcc_def
  fun discharge (t, result) =
    PROVE_HYP (prove (t, simp [prim_recTheory.measure_thm])) result
in checked "split_eq" (foldl discharge eq (hyp eq)) end;
val split_law = checked "split_law" (prove (
  ``!xs n a. splitAtAcc a n xs = (REVERSE a ++ TAKE n xs, DROP n xs)``,
  Induct >> Cases_on `n` >> simp [Once split_eq]));

val part = checked "part" (prove (
  ``!xs p a b. PART p xs a b =
        (REVERSE (FILTER p xs) ++ a, REVERSE (FILTER (\x. ~p x) xs) ++ b)``,
  Induct >> rw [PART_DEF] >> simp []));
val every = checked "every" (prove (
  ``!xs p a. FOLDL (\r e. p e /\ r) a xs = (EVERY p xs /\ a)``,
  Induct >> simp [] >> metis_tac []));
val exists = checked "exists" (prove (
  ``!xs p a. FOLDL (\r e. p e \/ r) a xs = (EXISTS p xs \/ a)``,
  Induct >> simp [] >> metis_tac []));

val insert_perm = checked "insert_perm" (prove (
  ``!xs p x. PERM (INSERT_SORT_INSERT p x xs) (x::xs)``,
  Induct >> rw [INSERT_SORT_INSERT_def] >>
  metis_tac [PERM_TRANS, PERM_CONS_IFF, PERM_REFL, PERM_SWAP_AT_FRONT]));
val fold_perm = checked "fold_perm" (prove (
  ``!xs acc p. PERM (FOLDL (\l e. INSERT_SORT_INSERT p e l) acc xs) (acc ++ xs)``,
  Induct >> simp [] >> rpt gen_tac >>
  irule PERM_TRANS >> qexists_tac `INSERT_SORT_INSERT p h acc ++ xs` >>
  simp [] >> irule PERM_TRANS >> qexists_tac `(h::acc) ++ xs` >>
  SIMP_TAC (srw_ss() ++ permLib.PERM_ss) [insert_perm] >> metis_tac [insert_perm, PERM_SYM]));
val fold_sorted = checked "fold_sorted" (prove (
  ``!xs p acc. total p /\ SORTED p acc ==> SORTED p (FOLDL (\l e. INSERT_SORT_INSERT p e l) acc xs)``,
  Induct >> simp [] >> metis_tac [insertion_sorted, total_def]));

val update_index = checked "update_index" (prove (
  ``!l n e i. list_index (LUPDATE e n l) i =
    (if i = n /\ n < LENGTH l then SOME e else list_index l i)``,
  rw [index, EL_LUPDATE]));

val index_cases = BETA_RULE (Q.SPEC
  `\n. list_index (u:'a list) n = list_index v n` arithmeticTheory.FORALL_NUM);

val equality_equation = checked "equality_equation" (prove (
  ``!xs ys. listEqualBy (=) xs ys <=> xs = ys``,
  Induct >> rpt gen_tac >> Cases_on `ys` >> simp [listEqualBy_def]));

val equality_iff = checked "equality_iff" (prove (
  ``!p. (!xs ys. listEqualBy p xs ys <=> xs = ys) <=> (p = $=)``,
  gen_tac >> eq_tac >-
    (strip_tac >> REWRITE_TAC [FUN_EQ_THM] >>
     map_every qx_gen_tac [`x`, `y`] >>
     first_x_assum (qspecl_then [`[x]`, `[y]`] mp_tac) >> simp [listEqualBy_def]) >>
  simp [equality_equation]));

val deletion = checked "deletion" (prove (
  ``!xs x. case list_delete_first ($= x) xs of
    NONE => ~MEM x xs | SOME ys => PERM (x::ys) xs``,
  Induct >> rw [list_delete_first_def] >>
  first_x_assum (qspec_then `x` mp_tac) >>
  Cases_on `list_delete_first ($= x) xs` >> simp [] >>
  metis_tac [PERM_SWAP_AT_FRONT, PERM_TRANS, PERM_CONS_IFF, PERM_REFL]));
val permutation_equation = checked "permutation_equation" (prove (
  ``!xs ys. PERM_BY (=) xs ys = PERM xs ys``,
  Induct >- (Cases >> simp [PERM_BY_def]) >> rpt gen_tac >> simp [PERM_BY_def] >>
  mp_tac (Q.SPECL [`ys`, `h`] deletion) >>
  Cases_on `list_delete_first ($= h) ys` >> simp [] >>
  strip_tac >- metis_tac [PERM_MEM_EQ, MEM] >>
  metis_tac [PERM_CONS_IFF, PERM_TRANS, PERM_SYM]));

val sort_equation = checked "sort_equation" (prove (
  ``!p xs. total p /\ transitive p /\ antisymmetric p ==> QSORT p xs = INSERT_SORT p xs``,
  rpt strip_tac >> irule (Q.SPEC `p` SORTED_PERM_EQ) >>
  simp [INSERT_SORT_def, fold_sorted, QSORT_SORTED] >>
  mp_tac (Q.SPECL [`xs`, `[]`, `p`] fold_perm) >> simp [] >>
  strip_tac >> conj_tac >- metis_tac [QSORT_PERM, PERM_TRANS, PERM_SYM] >>
  qexists_tac `p` >> simp [fold_sorted, QSORT_SORTED]));

val _ = export_theory();
