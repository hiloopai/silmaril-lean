open HolKernel Parse boolLib bossLib domainsTheory wordsTheory
val _ = new_theory "verifyDomains"
fun checked th =
  if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
  then () else raise Fail "hypotheses or tags"
fun verify (goal,tac) =
  let val th = prove (goal,tac)
  in checked th;
     if null (free_vars goal) andalso aconv (concl th) goal then ()
     else raise Fail "unexpected goal" end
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
val _ = export_theory()
