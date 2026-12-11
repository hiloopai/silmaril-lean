Theory StringDisplay
Ancestors
  lem_show_extra lem_show lem_string_extra lem_relation lem_basic_classes string list pred_set lem_string
  arithmetic ASCIInumbers numposrep integer lem_num_extra migration_client collections_client finite_map lem_set_extra prim_rec

Theorem byte_codes:
  (!c. CHR (ORD c) = c) /\
  (!n. ORD (CHR n) = n <=> n < 256)
Proof
  metis_tac [CHR_ORD, ORD_CHR, ORD_BOUND]
QED

Theorem empty_separator:
  !xs. lem_string$concat "" xs = CONCAT xs
Proof
  Induct >> simp [lem_stringTheory.concat_def] >> Cases_on ‘xs’ >> simp []
QED

Theorem concat_boundary:
  !xs x y ys sep. lem_string$concat sep ((x :: xs) ++ (y :: ys)) =
    lem_string$concat sep (x :: xs) ++ sep ++ lem_string$concat sep (y :: ys)
Proof
  ‘(!s x. lem_string$concat s [x] = x) /\
   (!s x y ys. lem_string$concat s (x::y::ys) = x ++ s ++ lem_string$concat s (y::ys))’ by
    simp [lem_stringTheory.concat_def] >>
  Induct >> full_simp_tac std_ss [APPEND, GSYM APPEND_ASSOC]
QED

Theorem byte_offset:
  !a b c. SUB (a ++ c :: b, LENGTH a) = c
Proof
  simp [SUB_def, EL_APPEND_EQN]
QED

Theorem replicated_byte:
  (!n c. LENGTH (REPLICATE n (c:char)) = n) /\
  (!n c i. i < n ==> SUB (REPLICATE n c, i) = c)
Proof
  simp [SUB_def, rich_listTheory.LENGTH_REPLICATE, rich_listTheory.EL_REPLICATE]
QED

Theorem comparisons:
  !x y. instance_Basic_classes_Ord_string_dict.compare_method x y = EQUAL /\
    ~stringLess x y /\ stringLessEq x y
Proof
  simp [instance_Basic_classes_Ord_string_dict_def, stringLess_def, stringLessEq_def,
        orderingIsLess_def, orderingIsGreater_def]
QED

(* Both generated helper equations carry termination hypotheses. *)
fun decreasing th = let
  val eqn = Q.INST [`R` |-> `measure FST`] th
  fun discharge (t, result) = PROVE_HYP (prove (t, simp [prim_recTheory.measure_thm, DIV_LESS])) result
in foldl discharge eqn (hyp eqn) end

val nat_helper = decreasing stringFromNatHelper_def
val natural_helper = decreasing stringFromNaturalHelper_def

Theorem decimal_helper:
  !n acc. stringFromNatHelper n acc =
    if n = 0 then acc else n2lA acc HEX 10 n
Proof
  completeInduct_on ‘n’ >>
  Cases_on ‘n = 0’ >> simp [Once nat_helper] >>
  ‘n DIV 10 < n’ by simp [DIV_LESS] >>
  simp [Once n2lA_10, SimpRHS] >>
  simp [DIV_EQ_0, HEX, ADD_COMM, EVAL “ORD #"0"”]
QED

Theorem decimal_helpers:
  !n acc. stringFromNatHelper n acc = stringFromNaturalHelper n acc
Proof
  completeInduct_on ‘n’ >> once_rewrite_tac [nat_helper, natural_helper] >>
  Cases_on ‘n = 0’ >> simp [DIV_LESS]
QED

Theorem decimal_printed:
  !n. (if n = 0 then "0" else stringFromNatHelper n []) = num_to_dec_string n
Proof
  gen_tac >> Cases_on ‘n = 0’ >- (rw [] >> EVAL_TAC) >>
  simp [decimal_helper, num_to_dec_string_compute]
QED

Theorem decimal_dictionaries:
  (!n. instance_Show_Show_nat_dict.show_method n =
       instance_Show_Show_Num_natural_dict.show_method n) /\
  (!i. instance_Show_Show_Num_int_dict.show_method i =
       instance_Show_Show_Num_integer_dict.show_method i)
Proof
  simp [instance_Show_Show_nat_dict_def, instance_Show_Show_Num_natural_dict_def,
        instance_Show_Show_Num_int_dict_def, instance_Show_Show_Num_integer_dict_def,
        stringFromInt_def, stringFromInteger_def]
QED

Theorem decimal_unsigned:
  !n. toNum (num_to_dec_string n) = n /\
      ~MEM #"-" (num_to_dec_string n)
Proof
  gen_tac >> conj_tac
  >- (mp_tac num_dec_string >> simp [FUN_EQ_THM]) >>
  ‘~isDigit #"-"’ by EVAL_TAC >>
  metis_tac [EVERY_isDigit_num_to_dec_string, EVERY_MEM]
QED

Theorem read_unsigned:
  !n. integerOfString (num_to_dec_string n) = &n
Proof
  gen_tac >> mp_tac (Q.SPEC ‘n’ decimal_unsigned) >>
  Cases_on ‘num_to_dec_string n’ >> simp [integerOfString_def]
QED

Theorem signed_roundtrip:
  !i. integerOfString (instance_Show_Show_Num_int_dict.show_method i) = i
Proof
  rw [instance_Show_Show_Num_int_dict_def, stringFromInt_def] >>
  simp [read_unsigned, integerOfString_def, decimal_unsigned] >>
  intLib.ARITH_TAC
QED

Theorem integer_roundtrip:
  !i. integerOfString (instance_Show_Show_Num_integer_dict.show_method i) = i
Proof
  metis_tac [decimal_dictionaries, signed_roundtrip]
QED

Theorem quote_bytes:
  !s. instance_Show_Show_string_dict.show_method s = [CHR 34] ++ s ++ [CHR 34]
Proof
  simp [instance_Show_Show_string_dict_def]
QED

Theorem display_list:
  !xs f. stringFromList f xs = "[" ++ lem_string$concat "; " (MAP f xs) ++ "]"
Proof
  ‘!xs f. stringFromListAux f xs = lem_string$concat "; " (MAP f xs)’ by
    (Induct >> simp [stringFromListAux_def, lem_stringTheory.concat_def] >>
     Cases_on ‘xs’ >> simp []) >>
  simp [stringFromList_def]
QED

Theorem list_display_collision:
  !x y. (instance_Show_Show_list_dict instance_Show_Show_string_dict).show_method
          [x ++ [CHR 34] ++ "; " ++ [CHR 34] ++ y] =
        (instance_Show_Show_list_dict instance_Show_Show_string_dict).show_method [x; y]
Proof
  simp [instance_Show_Show_list_dict_def, display_list, lem_stringTheory.concat_def,
        quote_bytes, APPEND_ASSOC]
QED

Theorem display_set:
  !f s. FINITE s ==>
    ?xs. set xs = s /\ ALL_DISTINCT xs /\
         stringFromSet f s = "{" ++ stringFromListAux f xs ++ "}"
Proof
  rpt strip_tac >> qexists_tac ‘SET_TO_LIST s’ >>
  simp [stringFromSet_def, EXTENSION]
QED

Theorem set_display_collision:
  !s. FINITE s /\ CARD s = 2 ==>
    ?z. s <> {z} /\
        (instance_Show_Show_set_dict instance_Show_Show_string_dict).show_method s =
        (instance_Show_Show_set_dict instance_Show_Show_string_dict).show_method {z}
Proof
  rpt strip_tac >>
  ‘LENGTH (SET_TO_LIST s) = 2’ by simp [SET_TO_LIST_CARD] >>
  ‘?x y. SET_TO_LIST s = [x; y]’ by
    (Cases_on ‘SET_TO_LIST s’ >> fs [] >> Cases_on ‘t’ >> fs []) >>
  qexists_tac ‘x ++ [CHR 34] ++ "; " ++ [CHR 34] ++ y’ >>
  conj_tac >- (strip_tac >> fs []) >>
  simp [instance_Show_Show_set_dict_def, stringFromSet_def,
        stringFromListAux_def, quote_bytes, APPEND_ASSOC]
QED

Theorem display_relation:
  !f r. stringFromRelation f r =
    if transitive r /\ ~(r SUBSET withoutTransitiveEdges r)
    then "trancl of " ++ stringFromSet f (withoutTransitiveEdges r)
    else stringFromSet f r
Proof
  rw [stringFromRelation_def, SUBSET_DEF, RES_FORALL_THM, IN_DEF] >> metis_tac []
QED

Theorem display_instances:
  (!b. instance_Show_Show_bool_dict.show_method b = if b then "true" else "false") /\
  (!d. (instance_Show_Show_Maybe_maybe_dict d).show_method NONE = "Nothing") /\
  (!d x. (instance_Show_Show_Maybe_maybe_dict d).show_method (SOME x) =
    "Just (" ++ d.show_method x ++ ")") /\
  (!d e x y. (instance_Show_Show_tup2_dict d e).show_method (x,y) =
    "(" ++ d.show_method x ++ ", " ++ e.show_method y ++ ")") /\
  (!d xs. (instance_Show_Show_list_dict d).show_method xs = stringFromList d.show_method xs) /\
  (!d s. (instance_Show_Show_set_dict d).show_method s = stringFromSet d.show_method s)
Proof
  simp [instance_Show_Show_bool_dict_def, instance_Show_Show_Maybe_maybe_dict_def, stringFromMaybe_def,
        instance_Show_Show_tup2_dict_def, stringFromPair_def, instance_Show_Show_list_dict_def,
        instance_Show_Show_set_dict_def, APPEND_ASSOC]
QED

(* Different payload types and printers may share display bytes. *)
Theorem maybe_display_iff:
  !d e x y.
    ((instance_Show_Show_Maybe_maybe_dict d).show_method x =
     (instance_Show_Show_Maybe_maybe_dict e).show_method y) <=>
    (OPTION_MAP d.show_method x = OPTION_MAP e.show_method y)
Proof
  rpt gen_tac >> Cases_on ‘x’ >> Cases_on ‘y’ >> simp [display_instances]
QED

(* Every proper subedge in a removed path has a smaller rank difference. *)
Theorem ranked_reduction:
  !r (h:'a -> num).
    transitive r /\ (!x y. (x,y) IN r /\ x <> y ==> h x < h y) ==>
    transitive_closure (withoutTransitiveEdges r) = r
Proof
  rpt strip_tac >>
  ‘transitive_closure r = r’ by metis_tac [set_relationTheory.transitive_tc] >>
  ‘withoutTransitiveEdges r SUBSET r’ by
    simp [SUBSET_DEF, pairTheory.FORALL_PROD, withoutTransitiveEdges_def] >>
  ‘!x y. (x,y) IN r /\ (x,y) NOTIN withoutTransitiveEdges r ==>
     ?z. x <> z /\ z <> y /\ (x,z) IN r /\ (z,y) IN r’ by
    (simp [withoutTransitiveEdges_def, RES_FORALL_THM] >> metis_tac []) >>
  ‘!n x y. h y - h x = n /\ (x,y) IN r ==>
     (x,y) IN transitive_closure (withoutTransitiveEdges r)’ by
    (completeInduct_on ‘n’ >> rpt strip_tac >>
     Cases_on ‘(x,y) IN withoutTransitiveEdges r’
     >- metis_tac [set_relationTheory.tc_rules] >>
     ‘?z. x <> z /\ z <> y /\ (x,z) IN r /\ (z,y) IN r’ by metis_tac [] >>
     ‘h x < h z /\ h z < h y’ by metis_tac [] >>
     ‘h z - h x < n /\ h y - h z < n’ by decide_tac >>
     metis_tac [set_relationTheory.tc_rules]) >>
  ‘r SUBSET transitive_closure (withoutTransitiveEdges r)’ by
    (simp [SUBSET_DEF, pairTheory.FORALL_PROD] >> metis_tac []) >>
  metis_tac [set_relationTheory.tc_mono, SUBSET_ANTISYM]
QED

Theorem finite_order_reduction:
  !r. FINITE r /\ transitive r /\ set_relation$antisym r ==>
    transitive_closure (withoutTransitiveEdges r) = r
Proof
  rpt strip_tac >>
  qabbrev_tac ‘p = \x. {z | (z,x) IN r /\ z <> x}’ >>
  irule ranked_reduction >> simp [] >>
  qexists_tac ‘\x. CARD (p x)’ >> simp [] >> rpt strip_tac >>
  ‘p y SUBSET IMAGE FST r’ by
    (simp [Abbr ‘p’, SUBSET_DEF, pairTheory.EXISTS_PROD] >> metis_tac []) >>
  ‘FINITE (p y)’ by metis_tac [IMAGE_FINITE, SUBSET_FINITE] >>
  ‘p x PSUBSET p y’ by
    (simp [Abbr ‘p’, PSUBSET_DEF, SUBSET_DEF, EXTENSION] >>
     metis_tac [set_relationTheory.transitive_def, set_relationTheory.antisym_def]) >>
  metis_tac [CARD_PSUBSET]
QED

Definition triangle_def:
  triangle = {0:num;1;2} CROSS {0:num;1;2}
End

Theorem pruned_triangle:
  withoutTransitiveEdges triangle = {}
Proof
  ‘transitive_closure triangle = triangle’ by
    (irule set_relationTheory.transitive_tc >> simp [triangle_def, set_relationTheory.transitive_def]) >>
  ‘range triangle = {0;1;2}’ by
    (simp [lemTheory.range_eval, EXTENSION, triangle_def, pairTheory.EXISTS_PROD] >> metis_tac []) >>
  simp [withoutTransitiveEdges_def, EXTENSION, pairTheory.FORALL_PROD, RES_FORALL_THM] >>
  qx_genl_tac [‘x’, ‘y’] >> Cases_on ‘(x,y) IN triangle’ >> simp [] >>
  fs [triangle_def] >> rfs [] >>
  FIRST (map (fn v => qexists_tac v >> simp [] >> NO_TAC) [‘0’, ‘1’, ‘2’])
QED

Theorem display_triangle:
  FINITE triangle /\ transitive triangle /\
  (!f. stringFromRelation f triangle = "trancl of {}") /\
  transitive_closure (withoutTransitiveEdges triangle) <> triangle
Proof
  ‘transitive triangle’ by simp [triangle_def, set_relationTheory.transitive_def] >>
  ‘triangle <> {}’ by (simp [EXTENSION, triangle_def] >> qexists_tac ‘(0,0)’ >> simp []) >>
  ‘transitive_closure ({}:(num # num) set) = {}’ by
    (irule set_relationTheory.transitive_tc >> simp [set_relationTheory.transitive_def]) >>
  simp [display_relation, pruned_triangle, stringFromSet_def, stringFromListAux_def] >>
  simp [triangle_def]
QED

Theorem migration_option:
  legacy_absent = NONE /\
  (!x. legacy_present x = SOME x) /\
  (!d. legacy_project d legacy_absent = d) /\
  (!d. legacy_project d (legacy_present legacy_absent) = d) /\
  (!d x. legacy_project d (legacy_present (legacy_present x)) = x)
Proof
  simp [legacy_absent_def, legacy_present_def, legacy_project_def]
QED

Theorem migration_list:
  (!xs ys. legacy_both xs ys = xs ++ ys) /\
  (!x xs. legacy_first (x::xs) = x) /\
  (!x xs. legacy_rest (x::xs) = xs) /\
  (!f xs z. legacy_folded f xs z = FOLDR f z xs)
Proof
  simp [legacy_both_def, legacy_first_def, legacy_rest_def, legacy_folded_def]
QED

Theorem migration_collections:
  (!xs n. legacy_at xs n = EL n xs) /\
  (!s d. legacy_choose s d = CHOICE s) /\
  (!s d. s <> {} ==> legacy_choose s d IN s) /\
  (!s. FINITE s ==> set (legacy_elements s) = s /\ ALL_DISTINCT (legacy_elements s) /\
    LENGTH (legacy_elements s) = legacy_size s)
Proof
  simp [legacy_at_def, legacy_choose_def, legacy_elements_def, legacy_size_def, SET_TO_LIST_INV, SET_TO_LIST_CARD, CHOICE_DEF]
QED

Theorem migration_lfp:
  !s f. legacy_lfp s f = lem_set_extra$leastFixedPointUnbounded f s
Proof
  simp [legacy_lfp_def]
QED

(* Discharge the two generated termination hypotheses on finite element types. *)
Theorem complement_decreases[local]:
  FINITE (UNIV : 'a set) ==> !s t : 'a set.
    ~(t SUBSET s) ==> CARD (UNIV DIFF (t UNION s)) < CARD (UNIV DIFF s)
Proof
  rpt strip_tac >>
  ‘(UNIV DIFF (t UNION s)) PSUBSET (UNIV DIFF s)’ by
    (fs [PSUBSET_DEF, SUBSET_DEF, EXTENSION] >> metis_tac []) >>
  metis_tac [FINITE_DIFF, CARD_PSUBSET]
QED

val closed_step =
  Q.INST [‘R’ |-> ‘measure (λp. CARD (UNIV DIFF SND p))’]
    (DISCH_ALL lem_set_extraTheory.leastFixedPointUnbounded_def)

Theorem migration_lfp_step:
  FINITE (UNIV : 'a set) ==> !s:'a set. !f.
    legacy_lfp s f = if f s SUBSET s then s else legacy_lfp (f s UNION s) f
Proof
  strip_tac >> rewrite_tac [legacy_lfp_def] >>
  match_mp_tac (SIMP_RULE (srw_ss()) [prim_recTheory.WF_measure, LET_THM] closed_step) >>
  rw [measure_def, relationTheory.inv_image_def] >>
  metis_tac [complement_decreases]
QED

val bool_step = MATCH_MP migration_lfp_step (prove (``FINITE (UNIV : bool set)``, simp [UNIV_BOOL]))

Theorem migration_lfp_bool:
  legacy_lfp {} (λ_. {T}) = {T}
Proof
  once_rewrite_tac [bool_step] >> simp [] >>
  once_rewrite_tac [bool_step] >> simp []
QED

Theorem migration_lfp_result:
  FINITE (UNIV : 'a set) ==> !s:'a set. !f.
    s SUBSET legacy_lfp s f /\ f (legacy_lfp s f) SUBSET legacy_lfp s f
Proof
  strip_tac >> gen_tac >> completeInduct_on ‘CARD (UNIV DIFF s)’ >>
  rpt gen_tac >> strip_tac >> gen_tac >>
  Cases_on ‘f s SUBSET s’ >-
    (‘legacy_lfp s f = s’ by metis_tac [migration_lfp_step] >> simp []) >>
  ‘legacy_lfp s f = legacy_lfp (f s UNION s) f’ by metis_tac [migration_lfp_step] >>
  ‘s SUBSET (f s UNION s)’ by simp [SUBSET_DEF] >>
  metis_tac [complement_decreases, SUBSET_TRANS]
QED

Theorem migration_lfp_agreement:
  FINITE (UNIV : 'a set) ==> !s:'a set. !f.
    (legacy_lfp s f = s <=> f s SUBSET s)
Proof
  metis_tac [migration_lfp_result, migration_lfp_step]
QED

Theorem migration_map:
  (!p m. legacy_all p m <=> (!k v. FLOOKUP m k = SOME v ==> p k v)) /\
  (!x y p m. legacy_exist x y p m <=> (?k v. FLOOKUP m k = SOME v /\ p k v))
Proof
  simp [legacy_all_def, legacy_exist_def, FEVERY_DEF, FLOOKUP_DEF,
        pairTheory.UNCURRY_DEF] >> metis_tac []
QED

(* Map.all conjoins the lookup with the predicate. Compare the
   printed tests with that unrestricted conjunction and its dual. *)
Theorem migration_map_agreement:
  (!p m. (legacy_all p m <=> (!k v. p k v /\ FLOOKUP m k = SOME v)) <=>
     (!k v. FLOOKUP m k = SOME v) \/ ~legacy_all p m) /\
  (!x y p m. (legacy_exist x y p m <=> ~(!k v. ~p k v /\ FLOOKUP m k = SOME v)) <=>
     (!k v. FLOOKUP m k = SOME v) \/ legacy_exist x y p m)
Proof
  rewrite_tac [migration_map] >> metis_tac []
QED

Theorem migration_empty_map:
  !x y p. legacy_all p FEMPTY /\ ~legacy_exist x y p FEMPTY /\
    ~(!k v. p k v /\ FLOOKUP FEMPTY k = SOME v) /\
    ~(!k v. ~p k v /\ FLOOKUP FEMPTY k = SOME v)
Proof
  simp [migration_map]
QED

val _ = List.app (fn th =>
  if null (hyp th) andalso null (free_vars (concl th)) andalso
     List.all (fn tag => tag = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
  then () else raise Fail "unexpected free name, hypothesis or oracle")
  [byte_codes, empty_separator, concat_boundary, byte_offset, replicated_byte, comparisons,
   decimal_helper, decimal_helpers, decimal_printed,
   decimal_dictionaries, decimal_unsigned, read_unsigned, signed_roundtrip, integer_roundtrip,
   quote_bytes, display_list, list_display_collision, display_set, set_display_collision, display_relation, display_instances, maybe_display_iff,
   ranked_reduction, finite_order_reduction, pruned_triangle, display_triangle, migration_option, migration_list,
   migration_collections, migration_lfp, migration_lfp_step, migration_lfp_bool, migration_lfp_result,
   migration_lfp_agreement, migration_map, migration_map_agreement, migration_empty_map]
