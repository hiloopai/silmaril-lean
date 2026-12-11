Theory Ordered
Ancestors
  lem_set_extra lem_list lem_basic_classes sorting arithmetic list relation pred_set

Theorem comparison:
  !cmp s t. setCompareBy cmp s t =
    lexicographic_compare cmp (ARB (\x y. cmp x y = LESS) s) (ARB (\x y. cmp x y = LESS) t)
Proof
  simp [setCompareBy_def]
QED

Theorem method:
  !d. setCompare d = setCompareBy d.compare_method
Proof
  simp [setCompare_def]
QED

Theorem empty_choice:
  (ARB : ('a -> 'a -> bool) -> 'a set -> 'a list) = (\p s. []) ==>
  !cmp (s:'a set) t. setCompareBy cmp s t = EQUAL
Proof
  strip_tac >> simp [comparison, lexicographic_compare_def]
QED

Theorem lex_step:
  (lexicographic_compare cmp (x::xs) (y::ys) = EQUAL) <=>
    cmp x y = EQUAL /\ lexicographic_compare cmp xs ys = EQUAL
Proof
  Cases_on ‘cmp x y’ >> simp [lexicographic_compare_def]
QED

Theorem lex_eq:
  !cmp. (!x y. (cmp x y = EQUAL) <=> (x = y)) ==>
  !xs ys. (lexicographic_compare cmp xs ys = EQUAL) <=> (xs = ys)
Proof
  gen_tac >> strip_tac >> Induct_on ‘xs’ >> Cases_on ‘ys’ >>
  simp [lex_step] >> simp [lexicographic_compare_def]
QED

Theorem eq_criterion:
  !cmp. (!x y. (cmp x y = EQUAL) <=> (x = y)) ==>
  !(s:'a set) t. (setCompareBy cmp s t = EQUAL) <=>
    ((ARB (\x y. cmp x y = LESS) s : 'a list) = ARB (\x y. cmp x y = LESS) t)
Proof
  simp [comparison, lex_eq]
QED

Theorem ordinary:
  !r xs. total r /\ transitive r /\ antisymmetric r /\ ALL_DISTINCT xs /\ SORTED r xs ==>
         QSORT r (SET_TO_LIST (set xs)) = xs
Proof
  metis_tac [QSORT_SORTED, QSORT_PERM, ALL_DISTINCT_PERM_LIST_TO_SET_TO_LIST,
             PERM_SYM, PERM_TRANS, SORTED_PERM_EQ]
QED

Theorem num_sorted:
  !xs:num list. ALL_DISTINCT xs /\ SORTED (<=) xs ==>
         QSORT (<=) (SET_TO_LIST (set xs)) = xs
Proof
  rpt strip_tac >> irule ordinary >>
  simp [total_def, transitive_def, antisymmetric_def]
QED

(* A choice of the whole function. On a strict order QSORT receives its
   reflexive closure. Nothing in the pinned theory forces this choice. *)
Definition finite_order_def:
  finite_order p s = if FINITE s then QSORT (\x y. x = y \/ p x y) (SET_TO_LIST s) else []
End

Theorem enumerates:
  !p s. FINITE s ==> ALL_DISTINCT (finite_order p s) /\ set (finite_order p s) = s
Proof
  rw [finite_order_def] >>
  metis_tac [QSORT_PERM, ALL_DISTINCT_PERM, ALL_DISTINCT_SET_TO_LIST, PERM_LIST_TO_SET, SET_TO_LIST_INV]
QED

Theorem eq_finite:
  (ARB : ('a -> 'a -> bool) -> 'a set -> 'a list) = finite_order ==>
  !cmp (s:'a set) t. FINITE s /\ FINITE t /\ (!x y. (cmp x y = EQUAL) <=> (x = y)) ==>
    ((setCompareBy cmp s t = EQUAL) <=> (s = t))
Proof
  rpt strip_tac >> simp [eq_criterion] >> metis_tac [enumerates]
QED

Theorem less_nonempty:
  (ARB : (num -> num -> bool) -> num set -> num list) = finite_order ==>
  setCompareBy (\(x:num) y. if x < y then LESS else if x = y then EQUAL else GREATER)
    (set [1;2;6]) (set [1;3]) = LESS
Proof
  strip_tac >>
  ‘(\(x:num) y. x = y \/ (if x < y then LESS else if x = y then EQUAL else GREATER) = LESS)
    = (<=)’ by (simp [FUN_EQ_THM] >> rw [] >> decide_tac) >>
  simp [comparison, finite_order_def, SIMP_RULE (srw_ss()) [SORTED_DEF] (Q.SPEC ‘[1;2;6]’ num_sorted),
        SIMP_RULE (srw_ss()) [SORTED_DEF] (Q.SPEC ‘[1;3]’ num_sorted),
        SORTED_DEF, lexicographic_compare_def]
QED

fun closed th =
  if null (hyp th) andalso null (free_vars (concl th)) andalso
     List.all (fn tag => tag = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
  then () else raise Fail "open theorem or oracle"
val _ = List.app closed [comparison, method, empty_choice, eq_criterion, ordinary, num_sorted,
                         enumerates, eq_finite, less_nonempty]

(* Prove the actual printed assertion using its RHS as a proposed sorted enumeration. *)
fun check key tm =
  let val xs = rhs tm
      val eq = SPEC xs num_sorted
      val (prem, result) = dest_imp (concl eq)
      val sorted = MP eq (prove (prem, simp [SORTED_DEF]))
      fun input t = rand (rand (lhs t))
      val same = prove (mk_eq (input result, input tm), simp [EXTENSION] >> metis_tac [])
      val th = PURE_REWRITE_RULE [same] sorted
      val _ = closed th
      val _ = if aconv tm (concl th) then () else raise Fail key
  in print ("PROVED " ^ key ^ "\n"); save_thm(key, th) end
