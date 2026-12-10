(* Check the original printed terms, including the universally quantified lemmas. *)
fun checked name tm th = let
  val _ = if null (free_vars tm) andalso aconv tm (concl th) andalso null (hyp th)
             andalso List.all (fn tag => tag = "DISK_THM") (fst (Tag.dest_tag (Thm.tag th)))
          then () else raise Fail ("open or changed statement or oracle in " ^ name)
  val result = save_thm (name, th)
in print ("PROVED " ^ name ^ "\n"); result end

fun lem_assertion name tm = ignore (checked name tm
  (EQT_ELIM (EVAL tm) handle HOL_ERR _ => prove (tm, simp[])))

fun word_lemma (name, tm, tac) = checked name tm (prove (tm, tac))
