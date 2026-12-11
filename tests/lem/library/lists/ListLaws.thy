theory ListLaws
  imports Lem_list_extra Lem_sorting
begin

inductive trace for f :: "'a \<Rightarrow> ('b \<times> 'a) option" where
  stop: "f x = None \<Longrightarrow> trace f x []"
| emit: "f x = Some (b,y) \<Longrightarrow> trace f y ys \<Longrightarrow> trace f x (b # ys)"

lemma dom_trace: "unfoldr_dom (f,x) \<Longrightarrow> trace f x (unfoldr f x)"
proof (induction f x rule: unfoldr.pinduct)
  case (1 f x)
  show ?case
    apply (subst unfoldr.psimps[OF 1(1)])
    using 1(2) by (auto split: option.splits prod.splits intro: trace.intros)
qed

lemma trace_dom: "trace f x ys \<Longrightarrow> unfoldr_dom (f,x) \<and> unfoldr f x = ys"
proof (induction rule: trace.induct)
  case (stop x)
  have a: "unfoldr_dom (f,x)" by (rule unfoldr.domintros) (simp add: stop)
  show ?case by (subst unfoldr.psimps[OF a]) (simp add: stop a)
next
  case (emit x b y ys)
  have a: "unfoldr_dom (f,x)" by (rule unfoldr.domintros) (use emit in auto)
  show ?case by (subst unfoldr.psimps[OF a]) (simp add: emit a)
qed

lemma trace_iff: "trace f x ys \<longleftrightarrow> unfoldr_dom (f,x) \<and> unfoldr f x = ys"
  using dom_trace[of f x] trace_dom[of f x ys] by auto

lemma loop_outside: "f x = Some (b,x) \<longrightarrow> \<not> unfoldr_dom (f,x)"
proof (intro impI notI)
  assume e: "f x = Some (b,x)" and a: "unfoldr_dom (f,x)"
  have "unfoldr f x = b # unfoldr f x"
    by (subst unfoldr.psimps[OF a]) (simp only: e option.case prod.case)
  then show False by simp
qed

lemma index_meaning:
  "LemExtraDefs.index xs n = (if n < length xs then Some (xs ! n) else None)"
  by auto

lemma index_outside:
  "length xs \<le> n \<longrightarrow> xs ! n = [] ! (n - length xs)"
proof (induction xs arbitrary: n)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases n) auto
qed

lemma insertion_set:
  "set (insert_sort_insert_by cmp e xs) = insert e (set xs)"
  by (induction xs) auto

lemma insertion_sorted:
  "(\<forall>x y. cmp x y \<or> cmp y x) \<and> (\<forall>x y z. cmp x y \<and> cmp y z \<longrightarrow> cmp x z) \<and>
    sorted_wrt cmp xs \<longrightarrow> sorted_wrt cmp (insert_sort_insert_by cmp e xs)"
proof (intro impI)
  assume h: "(\<forall>x y. cmp x y \<or> cmp y x) \<and> (\<forall>x y z. cmp x y \<and> cmp y z \<longrightarrow> cmp x z) \<and> sorted_wrt cmp xs"
  have total: "\<And>x y. \<not> cmp x y \<Longrightarrow> cmp y x" using h by blast
  have trans: "\<And>x y z. cmp x y \<Longrightarrow> cmp y z \<Longrightarrow> cmp x z" using h by blast
  from h have "sorted_wrt cmp xs" by blast
  then show "sorted_wrt cmp (insert_sort_insert_by cmp e xs)"
  proof (induction xs)
    case Nil
    then show ?case by simp
  next
    case (Cons a xs)
    have forward: "cmp e a \<Longrightarrow> \<forall>y \<in> set xs. cmp e y"
      using Cons.prems trans[of e a] by auto
    show ?case using Cons forward total[of e a] by (auto simp: insertion_set)
  qed
qed

lemma insertion:
  "let cmp = (\<lambda>x::bool. \<lambda>y::bool. False) in
    (\<forall>x y z. cmp x y \<and> cmp y z \<longrightarrow> cmp x z) \<and> sorted_wrt cmp [False] \<and>
    insert_sort_insert_by cmp True [False] = [False, True] \<and>
    \<not> sorted_wrt cmp (insert_sort_insert_by cmp True [False])"
  by auto

lemma dest:
  "dest_init_aux acc x xs = (rev acc @ butlast (x # xs), last (x # xs))"
  by (induction xs arbitrary: acc x) simp_all

ML_val \<open>
  val laws = @{thms trace_iff loop_outside index_meaning index_outside dest
                    insertion_set insertion insertion_sorted}
  fun check th = null (Thm.hyps_of th) andalso null (Thm.extra_shyps th) andalso
    null (Thm.tpairs_of th) andalso Thm.nprems_of th = 0
  val _ = if forall check laws andalso null (Thm_Deps.all_oracles laws) then ()
          else error "Unexpected dependency in list laws"
\<close>
end
