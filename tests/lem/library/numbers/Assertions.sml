(* Inserted after new_theory in the generated HOL4 auxiliary scripts. *)
open integer_wordTheory

fun checked name th =
  if null (hyp th) andalso
     List.all (fn tag => tag = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
  then th
  else raise Fail ("hypothesis or oracle in " ^ name)

(* The generated signed power equations still have termination hypotheses. *)
fun power th = let
  val eqn = Q.INST [`R` |-> `measure (\(b,e). Num (ABS (e:int)))`] th
  fun discharge (t, result) =
    PROVE_HYP (prove (t, simp[prim_recTheory.measure_thm, integerTheory.NUM_LT] >>
                          intLib.ARITH_TAC)) result
in checked "power" (foldl discharge eqn (hyp eqn)) end

val _ = computeLib.add_funs
  (map power [lem_numTheory.rationalPowInteger_def, lem_numTheory.realPowInteger_def])

(* These names are free variables in the printed statements. Report the
   instantiated results separately and reject all other free variables. *)
fun interpretation v =
  case fst (dest_var v) of
    "Numerator" => ``RATN``
  | "Denominator" => ``\r. int_of_num (RATD r)``
  | name => raise Fail ("unexpected free name " ^ name)

val rational_rules =
  [lem_basic_classesTheory.minByLessEqual_def, lem_basic_classesTheory.maxByLessEqual_def,
   ratTheory.rat_cons_def, ratTheory.rat_gre_def, ratTheory.rat_geq_def,
   ratTheory.RAT_OF_NUM_CALCULATE, ratTheory.RAT_OF_INT_CALCULATE,
   ratTheory.RAT_AINV_CALCULATE, fracTheory.FRAC_AINV_CALCULATE,
   ratTheory.RAT_ADD_CALCULATE, ratTheory.RAT_SUB_CALCULATE,
   ratTheory.RAT_MUL_CALCULATE, ratTheory.RAT_DIV_CALCULATE,
   ratTheory.RAT_EQ_CALCULATE, ratTheory.RAT_LES_CALCULATE, ratTheory.RAT_LEQ_CALCULATE,
   fracTheory.FRAC_ADD_CALCULATE, fracTheory.FRAC_SUB_CALCULATE,
   fracTheory.FRAC_MULT_CALCULATE, fracTheory.FRAC_DIV_CALCULATE,
   fracTheory.NMR, fracTheory.DNM, intExtensionTheory.SGN_def]

fun arithmetic name =
  if String.isPrefix "real" name then
    EVAL_TAC >> simp[realTheory.min_def, realTheory.max_def, realTheory.POW_2] >>
    realLib.REAL_ARITH_TAC
  else if String.isPrefix "rational" name then
    (if String.isPrefix "rational_test5" name then EVAL_TAC
     else simp[ratTheory.rat_of_int_of_num, ratTheory.RATN_DIV_RATD]) >>
    SIMP_TAC intLib.int_ss rational_rules
  else if name = "integer_test29" then
    EVAL_TAC >> simp[intrealTheory.INT_FLOOR] >>
    mp_tac (Q.SPECL [`2 pow 2`,`5`] realTheory.SQRT_MONO_LE) >>
    mp_tac (Q.SPECL [`5`,`3 pow 2`] realTheory.SQRT_MONO_LT) >>
    simp[realTheory.POW_2_SQRT] >> realLib.REAL_ARITH_TAC
  else raise Fail ("could not prove " ^ name)

(* The universal closure of each open assertion is false. Test an
   interpretation that always returns the pair (0,1). *)
fun refute name vars raw = let
  fun dummy v = if fst (dest_var v) = "Numerator" then ``\r : rat. 0i``
                else ``\r : rat. 1i``
  val t = mk_neg (subst (map (fn v => v |-> dummy v) vars) raw)
  val th = checked name (prove (t, simp[] >> SIMP_TAC intLib.int_ss rational_rules))
in ignore (save_thm (name ^ "_counterexample", th)) end

fun lem_assertion name raw = let
  val vars = free_vars raw
  val t = subst (map (fn v => v |-> interpretation v) vars) raw
  val th = EQT_ELIM (EVAL t) handle HOL_ERR _ =>
    (TAC_PROOF (([], t), simp[]) handle HOL_ERR _ => prove (t, arithmetic name))
  val _ = if null (free_vars t) andalso aconv (concl th) t then ()
          else raise Fail ("invalid conclusion for " ^ name)
  val _ = if null vars then () else refute name vars raw
  val _ = save_thm (name, checked name th)
in print ("PROVED " ^ name ^ " " ^ String.concatWith "," (map (fst o dest_var) vars) ^ "\n") end

val _ = save_thm ("signed_word", checked "signed_word" (prove (
  ``!w : 'a word. lem$w2int w = integer_word$w2i w``,
  rw[lemTheory.w2int_def, integer_wordTheory.w2i_eq_w2n, wordsTheory.INT_MAX_def,
     wordsTheory.UINT_MAX_def] >>
  mp_tac wordsTheory.ZERO_LT_INT_MIN >> mp_tac wordsTheory.ZERO_LT_dimword >>
  intLib.ARITH_TAC)))
