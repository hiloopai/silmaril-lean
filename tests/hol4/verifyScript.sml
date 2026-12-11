open HolKernel Parse boolLib bossLib ternaryComparisonsTheory lem_basic_classesTheory
open observeTheory dispatchTheory observeAuxiliaryTheory clientAuxiliaryTheory combinedAuxiliaryTheory lemLib
val _ = new_theory "verify"
val {Thy,Tyop,Args} = Type.dest_thy_type ``:bool # bool``
val _ = if (Thy,Tyop,length Args) = ("pair","prod",2) then () else raise Fail "type"
fun check (thy,name,expected) =
  let val stored = type_of (prim_mk_const {Thy=thy,Name=name})
  in ignore (Type.match_type stored expected);
     ignore (Type.match_type expected stored) end
val _ = List.app check
  [("observe","equal", ``:bool # bool -> bool # bool -> bool``),
   ("observe","unequal", ``:bool # bool -> bool # bool -> bool``),
   ("observe","samePair", ``:bool # bool -> bool # bool -> bool``),
   ("observe","sameFunction", ``:('a -> 'b) -> ('a -> 'b) -> bool``),
   ("dispatch","agrees", ``:'a -> 'a -> bool``),
   ("dispatch","disagrees", ``:'a -> 'a -> bool``),
   ("bool","~", ``:bool -> bool``),
   ("min","=", ``:'a -> 'a -> bool``), ("pair",",", ``:'a -> 'b -> 'a # 'b``),
   ("pair","FST", ``:'a # 'b -> 'a``), ("pair","SND", ``:'a # 'b -> 'b``)]
val law = exactGoal (``(!x y a b. observe$equal (x,y) (a,b) <=> x = a /\ y = b) /\
    (!p q. observe$samePair p q <=> FST p = FST q /\ SND p = SND q) /\
    (!p q. observe$unequal p q <=> ~observe$equal p q) /\
    (!(f:'a -> 'b) g. observe$sameFunction f g <=> !x. f x = g x)``,
  REWRITE_TAC [equal_def,samePair_def,unequal_def,sameFunction_def,
               pairTheory.PAIR_FST_SND_EQ, pairTheory.FST, pairTheory.SND, FUN_EQ_THM])

(* The auxiliary theories store the proved polarity. Inspect the original formulas. *)
val yes = concl observeAuxiliaryTheory.yes
val no = dest_neg (concl observeAuxiliaryTheory.no)
val composed = concl clientAuxiliaryTheory.composed
val different = dest_neg (concl clientAuxiliaryTheory.different)
fun head tm =
  let val {Thy,Name,Ty} = Term.dest_thy_const (fst (strip_comb tm))
  in (Thy,Name) end
fun shape tm =
  if head tm = ("min","=") andalso head (lhs tm) = ("pair",",") andalso
     head (rhs tm) = ("pair",",") andalso type_of (lhs tm) = ``:(bool -> bool) # bool``
  then () else raise Fail "assertion"
val _ = List.app shape [yes,no]
fun mixed (tm, v) =
  let val (f, [g,_]) = strip_comb tm
      val (_,cmp) = dest_abs g
      val expanded = ``observe$sameFunction
        (\(b:bool). (\p q. p = q) (b,^v) (T,T)) (\b. b)``
      val beta = DEPTH_CONV BETA_CONV expanded
  in if head f = ("observe","sameFunction") andalso head cmp = ("min","=")
        andalso head (lhs cmp) = ("pair",",") andalso head (rhs cmp) = ("pair",",")
        andalso aconv tm (rhs (concl beta)) then beta else raise Fail "linked call" end
val reductions = List.map mixed [(composed,``T``),(different,``F``)]
fun inspect (expected,neg,th) =
  let val (_,eq) = strip_forall (concl th)
      val (name,[x,y]) = strip_comb (lhs eq)
      val both = mk_eq (x,y)
      val body = if neg then mk_neg both else both
  in if head name = expected andalso is_var x andalso is_var y andalso not (aconv x y)
        andalso head both = ("min","=") andalso (not neg orelse head body = ("bool","~"))
        andalso aconv (rhs eq) body then () else raise Fail "comparison definition" end
val _ = List.app inspect
  [(("observe","equal"),false,equal_def), (("observe","unequal"),true,unequal_def),
   (("observe","samePair"),false,samePair_def), (("observe","sameFunction"),false,sameFunction_def),
   (("dispatch","agrees"),false,agrees_def), (("dispatch","disagrees"),true,disagrees_def)]
val expansion = exactGoal (``(dispatch$agrees = (\(x:'a) y. x = y)) /\
                           (dispatch$disagrees = (\(x:'a) y. (x = y) = F))``,
  simp [FUN_EQ_THM, agrees_def, disagrees_def])
val _ = List.app checked reductions
val _ = List.app checked [pairTheory.FST, pairTheory.SND, pairTheory.PAIR, sameFunction_def,
  boolTheory.NOT_DEF, equal_def, unequal_def, samePair_def, agrees_def, disagrees_def,
  observeAuxiliaryTheory.yes, observeAuxiliaryTheory.no,
  clientAuxiliaryTheory.composed, clientAuxiliaryTheory.different]

val _ = checked combinedAuxiliaryTheory.together
val combined = ``observe$equal (observe$unequal (T,F) (F,T), observe$samePair (T,F) (T,F))
                               (T, observe$sameFunction (\(b:bool). b) (\b. b))``
val _ = if aconv combined (concl combinedAuxiliaryTheory.together) then () else raise Fail "combined claim"

val {Thy,Tyop,Args} = dest_thy_type ``:ordering``
val _ = if (Thy,Tyop,length Args) = ("ternaryComparisons","ordering",0)
        then () else raise Fail "ordering type"
fun ctor (tm, key) =
  let val {Thy,Name,Ty} = Term.dest_thy_const tm
  in if (Thy,Name) = ("ternaryComparisons",key) andalso Ty = ``:ordering``
     then () else raise Fail "ordering constructor" end
val _ = List.app ctor [(``LESS``,"LESS"),(``EQUAL``,"EQUAL"),(``GREATER``,"GREATER")]
val _ = List.app check
  [("lem_basic_classes","ordering_cases", ``:ordering -> 'a -> 'a -> 'a -> 'a``),
   ("lem_basic_classes","genericCompare", ``:('a -> 'a -> bool) -> ('a -> 'a -> bool) -> 'a -> 'a -> ordering``)]
val _ = List.app checked [ordering_cases_def, orderingIsLess_def, orderingIsEqual_def, genericCompare_def]
val ordering = exactGoal (``(!(lt:'a) eq gt.
       lem_basic_classes$ordering_cases LESS lt eq gt = lt /\
       lem_basic_classes$ordering_cases EQUAL lt eq gt = eq /\
       lem_basic_classes$ordering_cases GREATER lt eq gt = gt) /\
     (!less eq (x:'b) y. lem_basic_classes$genericCompare less eq x y =
       if less x y then LESS else if eq x y then EQUAL else GREATER)``,
     simp [ordering_cases_def,orderingIsLess_def,orderingIsEqual_def,genericCompare_def])
val _ = export_theory()
