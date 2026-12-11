open HolKernel Parse boolLib bossLib domainsTheory castsTheory wordsTheory integer_wordTheory
val _ = new_theory "verifyDomains"
fun checked th =
  if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
  then () else raise Fail "hypotheses or tags"
fun proveClosed (goal,tac) =
  let val th = prove (goal,tac)
  in checked th;
     if null (free_vars goal) andalso aconv (concl th) goal then th
     else raise Fail "unexpected goal" end
fun verify p = ignore (proveClosed p)

(* These schemes have at most one parameter. Record the type of the
   stored constant rather than parsing HOL's abbreviation pretty-printer. *)
fun typ a =
  if is_vartype a then ["param", "0"]
  else let val {Thy,Tyop,Args} = dest_thy_type a
       in [Thy,Tyop,Int.toString (length Args)] @ List.concat (map typ Args) end
val rows = TextIO.openOut "domains.fields"
fun index 0 = mk_thy_type {Thy="one",Tyop="one",Args=[]}
  | index n = mk_thy_type {Thy="fcp",Tyop="bit0",Args=[index (n-1)]}
fun word k = mk_thy_type {Thy="fcp",Tyop="cart",Args=[bool, index k]}
val _ = if word 5 = ``:word32`` andalso word 6 = ``:word64`` then ()
        else raise Fail "wrong expansion of word abbreviation"
fun inspect (name,operand,neg,law) =
  let val stored = prim_mk_const {Thy="domains",Name=name}
      val wantTy = operand --> operand --> bool
      val _ = ignore (Type.match_type (type_of stored) wantTy)
      val _ = ignore (Type.match_type wantTy (type_of stored))
      val (_,eq) = strip_forall (concl law)
      val (f, args) = strip_comb (lhs eq)
      val (x,y) = case args of [x,y] => (x,y) | _ => raise Fail "wrong arity"
      val equal = mk_eq (x,y)
      val isNeg = if aconv (rhs eq) equal then false
                  else if aconv (rhs eq) (mk_neg equal) then true
                  else raise Fail ("unexpected operands: " ^ name)
      val normalized = if isNeg then mk_eq (equal, boolSyntax.F) else equal
      val {Thy,Name,Ty} = dest_thy_const stored
      val fields = [Thy,Name,if isNeg then "<>" else "="] @ typ Ty
  in checked law;
     if same_const stored f andalso is_var x andalso is_var y andalso not (aconv x y)
        andalso neg = isNeg then () else raise Fail ("wrong definition: " ^ name);
     ignore (Type.match_type (type_of f) Ty);
     verify (mk_eq (f, list_mk_abs ([x,y],normalized)), simp [FUN_EQ_THM,law]);
     TextIO.output (rows, String.concatWith " " fields ^ "\n") end
val _ = List.app inspect [
  ("optional",``:bool option``,false,optional_def),
  ("sameNat",``:num``,false,sameNat_def),
  ("sameList",``:bool list``,false,sameList_def),
  ("distinctWord",``:word32``,true,distinctWord_def),
  ("equalLong",``:word64``,false,equalLong_def),
  ("callbacks",``:num -> 'a list option``,false,callbacks_def)]
val _ = verify (``(!x y. domains$optional x y <=> x = y) /\
  (!x y. domains$sameNat x y <=> x = y) /\
  (!x y. domains$sameList x y <=> x = y) /\
  (!x y. domains$distinctWord x y <=> w2n x <> w2n y) /\
  (!x y. domains$equalLong x y <=> w2n x = w2n y) /\
  (!(f:num -> 'a list option) g. domains$callbacks f g <=> !x. f x = g x)``,
  simp [optional_def, sameNat_def, sameList_def, distinctWord_def, equalLong_def, callbacks_def, FUN_EQ_THM, w2n_11])
(* Check coordinate equality at the two concrete dimensions. *)
val _ = verify (``(!(x:word32) y. (x = y) <=> !i. i < 32 ==> (x ' i = y ' i)) /\
                   (!(x:word64) y. (x = y) <=> !i. i < 64 ==> (x ' i = y ' i))``,
  SIMP_TAC (std_ss ++ wordsLib.SIZES_ss) [fcpTheory.CART_EQ])
val _ = TextIO.closeOut rows

(* One polymorphic import at two distinct pairs of index types. *)
val conv = prim_mk_const {Thy="words",Name="sw2sw"}
val _ = ignore (Type.match_type (type_of conv) ``:'a word -> 'b word``)
val _ = ignore (Type.match_type ``:'a word -> 'b word`` (type_of conv))
val _ = List.app checked [narrow_def,widen_def,sw2sw,word_msb_def]
val equations = proveClosed (``(casts$narrow = (words$sw2sw:word64 -> word32)) /\
                  (casts$widen = (words$sw2sw:word32 -> word64))``,
  simp [FUN_EQ_THM,narrow_def,widen_def])
(* Check the uninstantiated generated constant and record the qualified
   primitive at the ground type of the function equation. *)
val casts = TextIO.openOut "casts.fields"
fun writeCast eq =
  let val (f,g) = dest_eq eq
      val {Thy=t,Name=n,Ty=a} = dest_thy_const f
      val {Thy=u,Name=m,Ty=b} = dest_thy_const g
      val stored = prim_mk_const {Thy=t,Name=n}
      val fields = [t,n,u,m] @ typ b
  in if aconv f stored andalso a = b andalso null (type_vars a)
     then TextIO.output (casts, String.concatWith " " fields ^ "\n")
     else raise Fail "wrong cast scheme" end
val _ = List.app writeCast (strip_conj (concl equations))
val _ = TextIO.closeOut casts
val _ = verify (``(!x i. i < 32 ==> (casts$narrow x ' i = x ' i)) /\
                  (!x i. i < 64 ==> (casts$widen x ' i = if i < 32 then x ' i else x ' 31))``,
  SIMP_TAC (arith_ss ++ wordsLib.SIZES_ss) [narrow_def,widen_def,sw2sw,word_msb_def])
val backwards = proveClosed (``!x. casts$narrow (casts$widen x) = x``,
  SIMP_TAC (std_ss ++ wordsLib.SIZES_ss) [narrow_def,widen_def,sw2sw_sw2sw,sw2sw_id])
val _ = verify (``casts$widen (casts$narrow (0x80000000w:word64)) = 0xFFFFFFFF80000000w /\
                  casts$widen (casts$narrow (0x80000000w:word64)) <> 0x80000000w``,
  REWRITE_TAC [narrow_def,widen_def] THEN EVAL_TAC)
val bounds = proveClosed (``!y. INT_MIN (:32) <= w2i (casts$widen y) /\ w2i (casts$widen y) <= INT_MAX (:32)``,
  REWRITE_TAC [widen_def] THEN MATCH_ACCEPT_TAC w2i_sw2sw_bounds)
val inRange = proveClosed (``!x:word64. INT_MIN (:32) <= w2i x /\ w2i x <= INT_MAX (:32) ==>
  casts$widen (i2w (w2i x)) = x``,
  REPEAT STRIP_TAC THEN ASM_SIMP_TAC (std_ss ++ wordsLib.SIZES_ss) [widen_def,sw2sw_i2w,i2w_w2i])
val _ = verify (``!x:word64. casts$widen (casts$narrow x) = x <=>
  INT_MIN (:32) <= w2i x /\ w2i x <= INT_MAX (:32)``,
  metis_tac [backwards, bounds, inRange])
val _ = verify (``(INT_MIN (:32) : int) = -2147483648 /\ (INT_MAX (:32) : int) = 2147483647``, EVAL_TAC)
(* A substitution of w2w is undetectable by narrowing alone. *)
val _ = verify (``!x. casts$narrow x = words$w2w x``,
  SIMP_TAC (arith_ss ++ wordsLib.SIZES_ss) [narrow_def,fcpTheory.CART_EQ,sw2sw,w2w])
val _ = verify (``!x. (casts$widen x = words$w2w x) <=> ~word_msb x``,
  GEN_TAC THEN EQ_TAC THENL [
    DISCH_THEN (MP_TAC o AP_TERM ``\y:word64. y ' 32``) THEN
      SIMP_TAC (std_ss ++ wordsLib.SIZES_ss) [widen_def,sw2sw,w2w],
    DISCH_TAC THEN ASM_SIMP_TAC (std_ss ++ wordsLib.SIZES_ss) [widen_def,sw2sw_w2w_add,WORD_ADD_0]])
val _ = export_theory()
