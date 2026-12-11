(* In place of open lemLib, prove and inspect the actual assertion term. *)
fun wordBits a =
  case dest_thy_type a of
    {Thy="one", Tyop="one", Args=[]} => 1
  | {Thy="fcp", Tyop="bit0", Args=[x]} => 2 * wordBits x
  | _ => raise Fail "unsupported word index"

fun typ a =
  case dest_thy_type a of
    {Thy="min", Tyop="bool", Args=[]} => ["bool"]
  | {Thy="num", Tyop="num", Args=[]} => ["nat"]
  | {Thy="integer", Tyop="int", Args=[]} => ["int"]
  | {Thy="fcp", Tyop="cart", Args=[b,n]} =>
      (case (dest_thy_type b, wordBits n) of
        ({Thy="min", Tyop="bool", Args=[]}, 32) => ["word32"]
      | ({Thy="min", Tyop="bool", Args=[]}, 64) => ["word64"]
      | _ => raise Fail "unsupported Cartesian product")
  | {Thy="rat", Tyop="rat", Args=[]} => ["rat"]
  | {Thy="realax", Tyop="real", Args=[]} => ["real"]
  | {Thy="string", Tyop="char", Args=[]} => ["char"]
  | {Thy="option", Tyop="option", Args=[x]} => "option" :: typ x
  | {Thy="ternaryComparisons", Tyop="ordering", Args=[]} => ["ordering"]
  | {Thy="list", Tyop="list", Args=[x]} => "list" :: typ x
  | {Thy="sum", Tyop="sum", Args=[x,y]} => "sum" :: typ x @ typ y
  | {Thy="pair", Tyop="prod", Args=[x,y]} => "prod" :: typ x @ typ y
  | {Thy="min", Tyop="fun", Args=[x,y]} => "arr" :: typ x @ typ y
  | _ => raise Fail "unsupported type"

fun index x [] = raise Fail "free variable"
  | index x (v::vs) = if aconv x v then 0 else 1 + index x vs

fun exprWith typ vs t =
  if is_var t then ["bound", Int.toString (index t vs)]
  else if is_abs t then
    let val (x,b) = dest_abs t in "abs" :: typ (type_of x) @ exprWith typ (x::vs) b end
  else if is_comb t then "app" :: exprWith typ vs (rator t) @ exprWith typ vs (rand t)
  else if aconv t boolSyntax.T then ["true"]
  else if aconv t boolSyntax.F then ["false"]
  else let val {Thy,Name,Ty} = dest_thy_const t
       in ["const", Thy, Name] @ typ Ty end

val expr = exprWith typ

fun proposition th =
  if null (hyp th) andalso
     List.all (fn t => t = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
  then concl th else raise Fail "unexpected theorem dependencies"

fun definition th =
  let val (lhs,rhs) = dest_eq (proposition th)
      val {Thy,Name,Ty} = dest_thy_const lhs
  in ["hol", "def", Thy, Name] @ typ Ty @ expr [] rhs end

fun row fields =
  if List.exists (fn s => s = "" orelse List.exists Char.isSpace (String.explode s)) fields
  then raise Fail "invalid field" else String.concatWith " " fields ^ "\n"

val out = TextIO.openOut "readback"
fun definitions defs = List.app (fn th => TextIO.output (out, row (definition th))) defs

fun assertion simps name tm =
  let val body = proposition (prove (tm, simp simps))
  in if aconv body tm then
       TextIO.output (out, row (["hol","claim",current_theory (),name] @ typ (type_of body) @ expr [] body))
     else raise Fail "different assertion" end
