open HolKernel Parse boolLib bossLib lem_basic_classesTheory groveTheory clientTheory
val _ = new_theory "verifyGrove"

fun checked th =
  if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
  then () else raise Fail "hypotheses or tags"

(* Match modulo renaming of bound and type variables, in both directions.
   One-way type matching could accept a specialization. *)
fun matches goal th =
  let fun check (a,b) =
        let val (tm,ty) = match_term a b
        in null tm andalso aconv (inst ty a) b end
      val t = concl th
  in checked th;
     if null (free_vars t) andalso null (free_vars goal) andalso
        check (t,goal) andalso check (goal,t)
     then () else raise Fail "different proposition" end

val recursion =
  ``!tip fork bud link. ?(t:'a grove$tree -> 'b) (b:'a grove$branch -> 'c).
    (!x. t (grove$Tip x) = tip x) /\
    (!p. t (grove$Fork p) = fork p (t (FST p), MAP b (SND p))) /\
    (b grove$Bud = bud) /\
    (!k x. b (grove$Link k x) = link k x (t x))``
val _ = matches recursion tree_Axiom

val _ = matches
  ``!P Q. (!a. P (grove$Tip a)) /\
    (!p. (!t. t IN setFST p ==> P t) /\ (!b l. MEM b l /\ l IN setSND p ==> Q b) ==> P (grove$Fork p)) /\
    Q grove$Bud /\ (!x. P x ==> !k. Q (grove$Link k x)) ==>
    (!t. P t) /\ (!b. Q b)`` tree_induction

val _ = matches
  ``(!x (f:'a -> 'b) g. grove$tree_CASE (grove$Tip x) f g = f x) /\
    (!p (f:'a -> 'b) g. grove$tree_CASE (grove$Fork p) f g = g p)`` tree_case_def
val _ = matches
  ``(!(v:'b) (f:ordering -> 'a grove$tree -> 'b). grove$branch_CASE grove$Bud v f = v) /\
    (!k (t:'a grove$tree) (v:'b) f. grove$branch_CASE (grove$Link k t) v f = f k t)`` branch_case_def

val _ = List.app checked [tree_11,tree_distinct,tree_nchotomy,branch_11,branch_distinct,branch_nchotomy]

val _ = matches
  ``!x. client$request x =
        grove$Fork (grove$Tip x, [grove$Link ternaryComparisons$GREATER (grove$Tip x); grove$Bud])`` request_def
val _ = matches
  ``!d t. client$pick d t =
      (case t of grove$Fork (_, [grove$Link ternaryComparisons$GREATER (grove$Tip v); grove$Bud]) => v
               | _ => d)`` pick_def
val _ = matches ``!x. client$twice x = client$request (client$request x)`` twice_def
fun checkGoal (goal,tac) = matches goal (prove (goal,tac))
val _ = checkGoal (``(!d x. client$pick d (client$request x) = x) /\
                     (!d x. client$pick (client$request d) (client$twice x) = client$request x) /\
                     (!d x. client$pick d (client$pick (client$request d) (client$twice x)) = x) /\
                     (!d x. client$pick d (grove$Fork (grove$Tip x,
                            [grove$Link ternaryComparisons$LESS (grove$Tip x); grove$Bud])) = d)``,
                   simp [pick_def, request_def, twice_def])

val _ = checkGoal (
  ``(!x y. grove$Tip x = grove$Tip y <=> x = y) /\
    (!p q. grove$Fork p = grove$Fork q <=> p = q) /\
    (!x p. grove$Tip x <> grove$Fork p) /\
    (!a t b u. grove$Link a t = grove$Link b u <=> a = b /\ t = u) /\
    (!a t. grove$Bud <> grove$Link a t)``,
  simp [tree_11,tree_distinct,branch_11,branch_distinct])

(* Reuse the four clauses from the proposition matched above. *)
val clauses =
  let val (steps,body) = strip_forall recursion
      val (fs,eqs) = strip_exists body
  in list_mk_abs (steps @ fs,eqs) end

val _ = checkGoal (
  ``!tip fork bud link t b u v.
    ^clauses tip fork bud link t b /\ ^clauses tip fork bud link u v ==>
    t = u /\ b = v``,
  rpt gen_tac >> BETA_TAC >> strip_tac >> rewrite_tac [FUN_EQ_THM] >>
  ho_match_mp_tac tree_induction >> simp [] >>
  rpt strip_tac >> Cases_on `p` >> fs [] >>
  `MAP b r = MAP v r` by simp [listTheory.MAP_EQ_f] >> simp [])

val _ = checkGoal (
  ``!tip fork bud link t b. ^clauses tip fork bud link t b ==>
      !x. t (client$request x) =
        fork (grove$Tip x, [grove$Link ternaryComparisons$GREATER (grove$Tip x); grove$Bud])
          (tip x, [link ternaryComparisons$GREATER (grove$Tip x) (tip x); bud])``,
  BETA_TAC >> rewrite_tac [request_def] >> rpt strip_tac >> simp [])

(* Only one type parameter in each exported scheme. *)
fun typ a =
  if is_vartype a then ["param", "0"]
  else let val {Thy,Tyop,Args} = dest_thy_type a
       in [Thy,Tyop,Int.toString (length Args)] @ List.concat (map typ Args) end
val rows = TextIO.openOut "grove.fields"
fun write thy name =
  let val {Thy, Name, Ty} = dest_thy_const (prim_mk_const {Thy=thy,Name=name})
  in if length (type_vars Ty) = 1 then
       TextIO.output (rows, String.concatWith " " ([Thy,Name] @ typ Ty) ^ "\n")
     else raise Fail "expected one type parameter" end
val _ = List.app (write "grove") ["Tip","Fork","Bud","Link"]
val _ = List.app (write "client") ["request","pick","twice"]
val _ = TextIO.closeOut rows
val _ = export_theory()
