theory DoSyntax imports Main
begin

text \<open>Syntax for the printed local module M. Each step calls the declared
bind with a single Isabelle case arm. Bound 0 names the new argument
without capturing a variable from the continuation.\<close>

nonterminal lem_tail
syntax
  "_lem_do" :: "lem_tail => 'a" ("do M _ end")
  "_lem_next" :: "[logic, logic, lem_tail] => lem_tail" ("_ <- _; _")
  "_lem_final" :: "logic => lem_tail" ("in _")
parse_translation \<open>
  let
    fun step ctxt [p, t, rest] =
          let val arm = Syntax.const \<^syntax_const>\<open>_case1\<close> $ p $ rest
              val body = Case_Translation.case_tr true ctxt [Bound 0, arm]
          in Syntax.const (Lexicon.mark_const "M.bind") $ t $ Abs ("input", dummyT, body) end
      | step _ _ = raise Match
  in
    [(\<^syntax_const>\<open>_lem_next\<close>, step),
     (\<^syntax_const>\<open>_lem_do\<close>, fn _ => the_single),
     (\<^syntax_const>\<open>_lem_final\<close>, fn _ => the_single)]
  end
\<close>

end
