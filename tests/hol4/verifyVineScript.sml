open HolKernel Parse boolLib bossLib vineTheory clientTheory gardenTheory sproutTheory CheckedGoals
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

(* The linked pattern compiler uses guarded tests and packed selectors.
   These four definitions belong to the check theory only. *)
val isRise_def = Define `isRise (Leaf b) = F /\ isRise (Rise p) = T`
val isLoad_def = Define `isLoad (Load p) = T /\ isLoad (Back xs) = F`
val riseArg_def = Define `riseArg (Leaf b) = (F, Load (F,F)) /\ riseArg (Rise p) = p`
val loadArg_def = Define `loadArg (Load p) = p /\ loadArg (Back xs) = (F,F)`
val _ = List.app checked [isRise_def,isLoad_def,riseArg_def,loadArg_def]

(* Record closed theorem conclusions, including every constant's
   theory and instantiated type, with de Bruijn indices for binders. *)
fun bound x [] = raise Fail "free variable"
  | bound x (y::ys) = if aconv x y then 0 else 1 + bound x ys
fun fields env tm =
  if aconv tm boolSyntax.T then ["true"]
  else if aconv tm boolSyntax.F then ["false"]
  else if is_var tm then ["bound",Int.toString (bound tm env)]
  else if is_abs tm then
    let val (x,b) = dest_abs tm in "abs" :: typ (type_of x) @ fields (x::env) b end
  else if is_eq tm then "eq" :: fields env (lhs tm) @ fields env (rhs tm)
  else if is_comb tm then "app" :: fields env (rator tm) @ fields env (rand tm)
  else let val {Thy,Name,Ty} = dest_thy_const tm in ["const",Thy,Name] @ typ Ty end
val equations = TextIO.openOut "equations.fields"
fun record (goal,tac) =
  let val th = prove (goal,tac)
  in matches goal th;
     TextIO.output (equations, String.concatWith " " (fields [] (concl th)) ^ "\n") end

val _ = record (``client$bud = (\x. vine$Rise (F, vine$Load (T, x)))``,
  simp [FUN_EQ_THM,bud_def])
val x = ``t:vine$vine2``
val child = ``SND (riseArg ^x)``
val value = ``SND (loadArg ^child)``
fun both p q = boolSyntax.mk_cond (p,q,boolSyntax.F)
fun tag t p = both t (both (both boolSyntax.T boolSyntax.T) (both boolSyntax.T p))
val guard = tag ``isRise ^x`` (tag ``isLoad ^child`` boolSyntax.T)
val _ = record (mk_eq (``client$read``,
    mk_abs (x, ``if ^guard then ^value else if T then F else ^value``)),
  rewrite_tac [FUN_EQ_THM] >> Cases >>
  simp [read_def,isRise_def,riseArg_def] >> Cases_on `p` >>
  Cases_on `r` >> simp [isLoad_def,loadArg_def] >> Cases_on `p` >> simp [])
val _ = record (``client$fallen = vine$Rise (T, vine$Back [vine$Leaf T])``, simp [fallen_def])
(* Term.all closes a predicate by equality to the constant true function. *)
val _ = record (
  ``(\xs:vine$vine2 list.
       (\f:vine$vine2 list -> bool. client$read (client$bud (f xs)) = f xs) = (\f. T)) =
     (\xs. T)``, simp [FUN_EQ_THM,read_def,bud_def])
(* The three closed equations quantify all pattern variables via
   function equality. No verification helper occurs on either side. *)
val _ = record (
  ``(\r b. r (vine$Leaf b)) client$read = (\b:bool. F)``,
  simp [FUN_EQ_THM,read_def])
val _ = record (
  ``(\r b c x. r (vine$Rise (b, vine$Load (c,x)))) client$read = (\b c x. x)``,
  simp [FUN_EQ_THM,read_def])
val _ = record (
  ``(\r b xs. r (vine$Rise (b, vine$Back xs))) client$read = (\b xs. F)``,
  simp [FUN_EQ_THM,read_def])

val _ = checkGoal (
  ``!r. ((!b. r (vine$Leaf b) = F) /\
        (!b c x. r (vine$Rise (b, vine$Load (c,x))) = x) /\
        (!b xs. r (vine$Rise (b, vine$Back xs)) = F)) <=> r = client$read``,
  gen_tac >> eq_tac >-
    (strip_tac >> rewrite_tac [FUN_EQ_THM] >> Cases >> simp [read_def] >>
     Cases_on `p` >> Cases_on `r'` >> simp [] >> Cases_on `p` >> simp []) >>
  simp [read_def])

(* Omitting the Load clause admits a different function. *)
val _ = checkGoal (
  ``?r. (!b. r (vine$Leaf b) = F) /\
        (!b xs. r (vine$Rise (b, vine$Back xs)) = F) /\ r <> client$read``,
  qexists_tac `\t. F` >> simp [FUN_EQ_THM] >>
  qexists_tac `vine$Rise (F, vine$Load (F,T))` >> simp [read_def])

(* Close over the free observer and retain the negative sign in the export. *)
val different = prove (
  ``~(!f:vine$vine2 -> bool. f (client$bud T) = f client$fallen)``,
  disch_then (mp_tac o Q.SPEC `client$read`) >> simp [bud_def,fallen_def,read_def])

val _ = matches ``~(!f:vine$vine2 -> bool. f (client$bud T) = f client$fallen)`` different
val _ = record (
  ``((\f:vine$vine2 -> bool. f (client$bud T) = f client$fallen) = (\f. T)) = F``,
  simp [FUN_EQ_THM, different])
(* A hit law suffices under the guard. Removing the inner test
   makes the result depend on the selector's unspecified miss value. *)
val _ = checkGoal (
  ``!s. (!p. s (vine$Load p) = p) ==>
    !b k. client$read (vine$Rise (b,k)) = if isLoad k then SND (s k) else F``,
  rpt strip_tac >> Cases_on `k` >> simp [read_def,isLoad_def] >> Cases_on `p` >> simp [])

val _ = checkGoal (
  ``?s. (!p. s (vine$Load p) = p) /\
    client$read client$fallen <> SND (s (SND (riseArg client$fallen)))``,
  qexists_tac `\k. if isLoad k then loadArg k else (T,T)` >>
  simp [read_def,fallen_def,riseArg_def,isLoad_def,loadArg_def])

(* Retain the signs and the qualified calls of the two linked assertions. *)
val _ = record (``client$read (client$bud T) = T``, simp [read_def,bud_def])
val _ = record (``client$read client$fallen = F``, simp [read_def,fallen_def])
val _ = TextIO.closeOut equations

val _ = checkGoal (
  ``!(xs:vine$vine2 list) (f:vine$vine2 list -> bool). client$read (client$bud (f xs)) = f xs``,
  simp [read_def,bud_def])

(* This change preserves the observed Boolean but violates the defining equation. *)
val _ = checkGoal (
  ``!x. client$read (vine$Rise (T, vine$Load (T,x))) = x /\
        client$bud x <> vine$Rise (T, vine$Load (T,x))``,
  simp [read_def,bud_def,vine2_11])

(* Further native checks on the unchanged ground files from the shared driver. *)
val _ = matches ``!b. garden$plant b = if b then client$bud T else client$fallen`` plant_def
val _ = matches ``!b. garden$swap b = if b then client$fallen else client$bud T`` swap_def
val _ = checkGoal (
  ``!b. client$read (garden$plant b) = b /\ client$read (garden$swap b) = ~b /\
    garden$plant b <> garden$swap b``,
  Cases >> simp [plant_def,swap_def,bud_def,fallen_def,read_def,vine2_11])

val _ = matches ``!x. sprout$tip x = vine$Leaf x`` tip_def
val _ = matches ``!d t. sprout$pick d t = (case t of vine$Leaf x => x | _ => d)`` pick_def
val _ = checkGoal (
  ``(!d x. sprout$pick d (sprout$tip x) = x) /\
    (!d p. sprout$pick d (vine$Rise p) = d) /\ sprout$pick F (sprout$tip T)``,
  simp [tip_def,pick_def])

val _ = export_theory()
