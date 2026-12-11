(* Prove the unedited auxiliary statement and reject free names and oracles. *)
fun lem_assertion name t = let
  val perm = SIMP_TAC (srw_ss() ++ permLib.PERM_ss) []
  val th = prove (t, (if String.isPrefix "perm_" name then perm else ALL_TAC) >> EVAL_TAC >> simp [])
  val _ = if null (free_vars t) andalso aconv t (concl th) andalso null (hyp th)
             andalso List.all (fn tag => tag = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
          then () else raise Fail ("open assertion or oracle in " ^ name)
  val _ = save_thm (name, th)
in print ("PROVED " ^ name ^ "\n") end
