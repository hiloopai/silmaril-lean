(* Test driver loaded by the unmodified auxiliary scripts. *)
structure lemLib =
struct
  open HolKernel Parse boolLib bossLib

  fun checked th =
    if null (hyp th) andalso (Tag.isEmpty (Thm.tag th) orelse Tag.isDisk (Thm.tag th))
    then () else raise Fail "hypotheses or tags"

  fun exactGoal (tm,tac) =
    let val th = prove (tm,tac)
    in checked th;
       if null (free_vars tm) andalso aconv tm (concl th) then th
       else raise Fail "unexpected theorem conclusion"
    end

  fun append file fields =
    let val out = TextIO.openAppend file
    in TextIO.output (out, reader.row fields); TextIO.closeOut out end

  fun lem_assertion name tm =
    let val thy = current_theory ()
        fun ground laws =
          (ignore (exactGoal (tm, simp laws)); append (thy ^ ".claims") [name])
        fun client neg laws =
          let val goal = if neg then mk_neg tm else tm
              val th = exactGoal (goal, simp laws)
          in ignore (save_thm (name, th));
             append (thy ^ ".fields")
               (["hol", "claim", thy, name] @ reader.typ (type_of tm) @ reader.expr [] tm)
          end
    in case thy of
         "lem_boolAuxiliary" => ground []
       | "lem_basic_classesAuxiliary" => ground (List.map (DB.fetch "lem_basic_classes")
           ["ordering_cases_def", "orderingIsLess_def", "orderingIsEqual_def"])
       | "observeAuxiliary" => client (name = "no") []
       | "clientAuxiliary" => client (name = "different") [DB.fetch "observe" "sameFunction_def", FUN_EQ_THM]
       | "combinedAuxiliary" => client false (List.map (DB.fetch "observe")
           ["equal_def", "unequal_def", "samePair_def", "sameFunction_def"])
       | _ => raise Fail ("unexpected auxiliary theory: " ^ thy)
    end
end
