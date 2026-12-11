(* Prove and audit each unmodified term from the generated auxiliary file. *)
open ASCIInumbersTheory

fun lem_assertion name t = let
  val th = prove (t, EVAL_TAC >>
    simp [num_to_dec_string_def, n2s_def] >> EVAL_TAC)
  val _ = if null (free_vars t) andalso aconv t (concl th) andalso null (hyp th)
             andalso List.all (fn tag => tag = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
          then () else raise Fail ("open assertion or oracle in " ^ name)
  val body = proposition (save_thm (name, th))
  val _ = TextIO.output (out, row (["hol","claim",current_theory (),name] @ typ (type_of body) @ expr [] body))
in print ("PROVED " ^ name ^ "\n") end
