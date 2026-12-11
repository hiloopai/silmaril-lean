structure CheckedGoals =
struct
open HolKernel Parse boolLib bossLib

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

fun checkGoal (goal,tac) = matches goal (prove (goal,tac))

(* Use quotations from the emitted file. Each expected conclusion is
   closed and specifies whether to prove or refute the raw statement. *)
fun statements path tac expected =
  let val goals = TextIO.openIn path
      fun verify (positive, want) =
        case TextIO.inputLine goals of
          NONE => raise Fail "missing statement"
        | SOME s =>
            let val raw = Parse.Term [QUOTE s]
                val goal = if positive then raw else mk_neg raw
                val th = prove (goal,tac)
            in matches goal th; matches want th end
  in List.app verify expected;
     if TextIO.endOfStream goals then TextIO.closeIn goals else raise Fail "extra statement"
  end
end
