theory Inspect
  imports Client
begin

lemma linked: "pick d (request x) = x"
  by (simp add: request_def)

lemma reused: "pick (request d) (twice x) = request x"
  by (simp add: twice_def linked)

lemma different: "pick d (Fork (Tip x, [Link EQ (Tip x), Bud])) = d"
  by simp

lemma swapped: "pick d (Fork (Tip x, [Bud, Link GT (Tip x)])) = d"
  by simp

lemma nested:
  "case_tree (\<lambda>_. d) (\<lambda>p. case_branch d (\<lambda>ord t.
      case_ordering d d (case_tree id (\<lambda>_. d) t) ord) (hd (snd p))) (request x) = x"
  by (simp add: request_def)

thm tree.case branch.case linked reused different swapped nested
thm_oracles tree.case branch.case request_def twice_def pick.simps linked reused different swapped nested

ML_val \<open>
  fun expected p th =
    if Logic.varify_global p aconv Thm.prop_of th then ()
    else error (Thm_Name.print (Thm.get_name_hint th) ^ ": unexpected proposition")
  val _ = expected @{prop "Client.request (x::'a) =
    Grove.Fork (Grove.Tip x, [Grove.Link Lem_basic_classes.GT (Grove.Tip x), Grove.Bud])"} @{thm request_def}
  val _ = expected @{prop "Client.twice (x::'a) = Client.request (Client.request x)"} @{thm twice_def}
  val _ = expected @{prop "Client.pick d (Client.request (x::'a)) = x"} @{thm linked}
  val _ = expected @{prop "Client.pick (Client.request d) (Client.twice (x::'a)) = Client.request x"} @{thm reused}
  fun inspect th =
    let val n = Thm_Name.print (Thm.get_name_hint th)
    in if null (Thm_Deps.all_oracles [th]) andalso null (Thm.hyps_of th) andalso
        null (Thm.extra_shyps th) andalso null (Thm.tpairs_of th) andalso Thm.nprems_of th = 0
      then n ^ " " ^ ML_Syntax.print_term (Thm.full_prop_of th) ^ "\n"
      else error ("unexpected dependencies in " ^ n)
    end
  val facts = @{thms tree.case branch.case request_def twice_def pick.simps linked reused different swapped nested}
  val _ = File.write (Path.append (Resources.master_directory @{theory}) (Path.ext "txt" (Path.basic "terms")))
    (String.concat (map inspect facts))
\<close>

end
