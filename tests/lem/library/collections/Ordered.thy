theory Ordered imports Lem_set_extra begin

lemma distinct_insert:
  "distinct (insert_sort_insert_by p x xs) = distinct (x # xs)"
  by (induction xs) auto

lemma distinct_sort_by [simp]:
  "distinct (insert_sort_by p xs) = distinct xs"
  by (induction xs) (simp_all add: distinct_insert)

lemma ordered_witness:
  assumes "finite S"
  shows "\<exists>xs. distinct xs \<and> set xs = S \<and> ordered_list_of_set p S = insert_sort_by p xs"
proof -
  have "sort_by p ` list_of_set_set S \<noteq> {}"
    using list_of_set_in[OF assms] by blast
  from set_choose_thm[OF this] show ?thesis
    unfolding ordered_list_of_set_def list_of_set_set_def sort_by_def by blast
qed

lemma enumerates:
  "\<forall>p S. (distinct (ordered_list_of_set p S) \<and> set (ordered_list_of_set p S) = S) = finite S"
  by (metis ordered_witness distinct_sort_by insert_sort_by_set finite_set)

lemma infinite_choice:
  "\<forall>p S. infinite S \<longrightarrow> ordered_list_of_set p S = set_choose {}"
  by (metis ordered_list_of_set_def list_of_set_set_is_empty image_empty)

lemma insert_false [simp]:
  "insert_sort_insert_by (\<lambda>_ _. False) x xs = xs @ [x]"
  by (induction xs) auto

lemma insert_true [simp]:
  "insert_sort_insert_by (\<lambda>_ _. True) x xs = x # xs"
  by (cases xs) auto

lemma sort_constant [simp]:
  "insert_sort_by (\<lambda>_ _. False) xs = rev xs"
  "insert_sort_by (\<lambda>_ _. True) xs = xs"
  by (induction xs) auto

lemma same_choice:
  "\<forall>S. ordered_list_of_set (\<lambda>_ _. False) S = ordered_list_of_set (\<lambda>_ _. True) S"
proof
  fix S :: "'a set"
  let ?E = "list_of_set_set S"
  have stable: "\<And>xs. rev xs \<in> ?E \<longleftrightarrow> xs \<in> ?E"
    by (simp add: list_of_set_set_def)
  have image: "rev ` ?E = ?E"
  proof (rule equalityI)
    show "rev ` ?E \<subseteq> ?E" by (simp add: image_subset_iff stable)
    show "?E \<subseteq> rev ` ?E"
      by (intro subsetI) (metis stable rev_rev_ident imageI)
  qed
  have f: "sort_by (\<lambda>_ _. False) = (rev :: 'a list \<Rightarrow> 'a list)"
    and t: "sort_by (\<lambda>_ _. True) = (id :: 'a list \<Rightarrow> 'a list)"
    by (auto simp: sort_by_def fun_eq_iff)
  show "ordered_list_of_set (\<lambda>_ _. False) S = ordered_list_of_set (\<lambda>_ _. True) S"
    unfolding ordered_list_of_set_def f t image by simp
qed

lemma insert_linear:
  assumes "\<And>x y. x \<noteq> y \<Longrightarrow> p x y = (x \<le> y)" "a \<notin> set xs"
  shows "insert_sort_insert_by p a xs = insort a xs"
  using assms(2) by (induction xs) (auto simp: assms(1))

lemma sort_linear:
  assumes "\<And>x y. x \<noteq> y \<Longrightarrow> p x y = (x \<le> y)" "distinct xs"
  shows "insert_sort_by p xs = sort xs"
  using assms(2) by (induction xs) (auto simp: insert_linear[OF assms(1)])

lemma ordered_linear:
  assumes "finite S" "\<And>x y. x \<noteq> y \<Longrightarrow> p x y = (x \<le> y)"
  shows "ordered_list_of_set p S = sorted_list_of_set S"
proof -
  obtain xs where "distinct xs" "set xs = S" "ordered_list_of_set p S = insert_sort_by p xs"
    using ordered_witness[OF assms(1), of p] by blast
  hence "ordered_list_of_set p S = sort xs" by (simp add: sort_linear[OF assms(2)])
  also have "sort xs = sorted_list_of_set S"
    by (rule sorted_distinct_set_unique) (simp_all add: \<open>distinct xs\<close> \<open>set xs = S\<close> assms(1))
  finally show ?thesis .
qed

lemma strict_weak:
  "\<forall>S. finite S \<longrightarrow> ordered_list_of_set (<) S = sorted_list_of_set S \<and>
          ordered_list_of_set (\<le>) S = sorted_list_of_set S"
  by (auto intro!: ordered_linear)

lemma lex_step:
  "(lexicographicCompareBy cmp (x#xs) (y#ys) = EQ) =
    (cmp x y = EQ \<and> lexicographicCompareBy cmp xs ys = EQ)"
  by (cases "cmp x y") simp_all

lemma lex_eq:
  assumes "\<And>x y. (cmp x y = EQ) = (x = y)"
  shows "(lexicographicCompareBy cmp xs ys = EQ) = (xs = ys)"
proof (induction xs arbitrary: ys)
  case Nil thus ?case by (cases ys) auto
next
  case (Cons x xs)
  show ?case by (cases ys) (simp_all only: lexicographicCompareBy.simps(3)
    lex_step assms Cons.IH list.inject list.distinct ordering.distinct)
qed

lemma comparison:
  "\<forall>(cmp::'a \<Rightarrow> 'a \<Rightarrow> ordering) S T. finite S \<and> finite T \<and> (\<forall>x y. (cmp x y = EQ) = (x = y)) \<longrightarrow>
     (setCompareBy cmp S T = EQ) = (S = T)"
proof (intro allI impI)
  fix cmp :: "'a \<Rightarrow> 'a \<Rightarrow> ordering" and S T :: "'a set"
  assume "finite S \<and> finite T \<and> (\<forall>x y. (cmp x y = EQ) = (x = y))"
  hence eq: "\<And>x y. (cmp x y = EQ) = (x = y)" and fin: "finite S" "finite T" by blast+
  let ?f = "ordered_list_of_set (\<lambda>x y. cmp x y = LT)"
  have "set (?f S) = S" "set (?f T) = T"
    using enumerates[rule_format, of "\<lambda>x y. cmp x y = LT" S]
          enumerates[rule_format, of "\<lambda>x y. cmp x y = LT" T] fin by blast+
  thus "(setCompareBy cmp S T = EQ) = (S = T)"
    unfolding setCompareBy_def Let_def lex_eq[OF eq] by metis
qed

lemma method:
  "\<forall>d. setCompare d = setCompareBy (compare_method d)"
  by (simp add: setCompare_def)

lemma less_nonempty:
  "setCompareBy (\<lambda>x y::nat. if x < y then LT else if x = y then EQ else GT) {6,1,2} {1,3} = LT"
proof -
  have "(\<lambda>x y::nat. (if x < y then LT else if x = y then EQ else GT) = LT) = (<)"
    by auto
  thus ?thesis by (simp add: setCompareBy_def Let_def strict_weak sorted_list_of_set_insert)
qed
