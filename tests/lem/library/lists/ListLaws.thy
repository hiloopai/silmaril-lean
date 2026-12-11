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

lemma insertion_sorted:
  "(\<forall>x y. cmp x y \<or> cmp y x) \<and> (\<forall>x y z. cmp x y \<and> cmp y z \<longrightarrow> cmp x z) \<and>
    sorted_wrt cmp xs \<longrightarrow> sorted_wrt cmp (insert_sort_insert_by cmp e xs)"
  apply (intro impI, elim conjE, rule insert_sort_insert_by_sorted_wrt)
    apply blast
   apply (rule transpI, blast)
  apply assumption
  done

lemma insertion:
  "let cmp = (\<lambda>x::bool. \<lambda>y::bool. False) in
    (\<forall>x y z. cmp x y \<and> cmp y z \<longrightarrow> cmp x z) \<and> sorted_wrt cmp [False] \<and>
    insert_sort_insert_by cmp True [False] = [False, True] \<and>
    \<not> sorted_wrt cmp (insert_sort_insert_by cmp True [False])"
  by auto

lemma dest:
  "dest_init_aux acc x xs = (rev acc @ butlast (x # xs), last (x # xs))"
  by (induction xs arbitrary: acc x) simp_all

termination map_tr by lexicographic_order
termination count_map by lexicographic_order
termination splitAtAcc by lexicographic_order

lemma map_tr_law: "map_tr a f xs = rev a @ map f xs"
  by (induction xs arbitrary: a) simp_all

lemma count_map_law: "count_map f xs n = map f xs"
  by (induction xs arbitrary: n) (simp_all add: map_tr_law)

lemma split_law: "splitAtAcc a n xs = (rev a @ take n xs, drop n xs)"
  by (induction xs arbitrary: a n) (auto simp: take_Cons drop_Cons split: nat.splits)

lemma every: "foldl (\<lambda>r e. p e \<and> r) a xs = ((\<forall>x\<in>set xs. p x) \<and> a)"
  by (induction xs arbitrary: a) auto

lemma some_of: "foldl (\<lambda>r e. p e \<or> r) a xs = ((\<exists>x\<in>set xs. p x) \<or> a)"
  by (induction xs arbitrary: a) auto

lemma indices: "findIndices_aux i P xs = map (\<lambda>j. i + j) (find_indices P xs)"
  by (induction xs arbitrary: i) (auto simp: comp_def)

lemma prefix: "isPrefixOf xs ys \<longleftrightarrow> (\<exists>zs. ys = xs @ zs)"
  by (induction xs ys rule: isPrefixOf.induct) auto

lemma sort_sorted:
  assumes "\<forall>x y. p x y \<or> p y x" and "\<forall>x y z. p x y \<and> p y z \<longrightarrow> p x z"
  shows "sorted_wrt p (insert_sort_by p xs)"
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  show ?case unfolding insert_sort_by.simps
    by (rule insertion_sorted[THEN mp], intro conjI, fact+)
qed

lemma indexes_eq: "(\<forall>n. index xs n = index ys n) \<longleftrightarrow> xs = ys"
proof
  assume h: "\<forall>n. index xs n = index ys n"
  have len: "length xs = length ys"
    using h[rule_format,of "length xs"] h[rule_format,of "length ys"] by (auto simp: index_meaning split: if_splits)
  show "xs = ys"
  proof (rule nth_equalityI[OF len])
    fix i assume "i < length xs"
    then show "xs ! i = ys ! i" using len h[rule_format, of i] by (simp add: index_meaning)
  qed
qed simp

lemma update_index:
  "index (list_update l n e) i = (if i = n \<and> n < length l then Some e else index l i)"
  by (auto simp: index_meaning)

lemma head_sorted:
  "transp p \<Longrightarrow> (case xs of [] \<Rightarrow> True | x # ys \<Rightarrow>
    (case ys of [] \<Rightarrow> True | y # _ \<Rightarrow> p x y \<and> sorted_wrt p ys)) = sorted_wrt p xs"
  by (auto elim: transpE split: list.splits)

lemma insert_front:
  "(\<forall>y\<in>set xs. p e y) \<Longrightarrow> insert_sort_insert_by p e xs = e # xs"
  by (cases xs) auto

lemma insert_clause:
  assumes "\<forall>x y. p x y \<or> p y x" "antisymp p" "sorted_wrt p xs"
  shows "(case xs of [] \<Rightarrow> [e] | x # ys \<Rightarrow>
    if p x e then x # insert_sort_insert_by p e ys else e # x # ys) = insert_sort_insert_by p e xs"
proof (cases xs)
  case Nil
  then show ?thesis by simp
next
  case (Cons x ys)
  have "p x e \<or> p e x" using assms(1) by blast
  moreover have "p x e \<Longrightarrow> p e x \<Longrightarrow> x = e" using assms(2) by (rule antisympD)
  ultimately show ?thesis using Cons assms(3) by (auto simp: insert_front)
qed

lemma perm_unique:
  "antisymp p \<Longrightarrow> sorted_wrt p xs \<Longrightarrow> sorted_wrt p ys \<Longrightarrow> xs <~~> ys \<Longrightarrow> xs = ys"
proof (induction xs arbitrary: ys)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then obtain y zs where ys: "ys = y # zs" by (cases ys) auto
  have sets: "set (x # xs) = set (y # zs)" using perm_set_eq[OF Cons.prems(4)] ys by simp
  have eq: "x = y"
  proof (rule ccontr)
    assume ne: "x \<noteq> y"
    have "y \<in> set (x # xs)" unfolding sets by simp
    then have xy: "p x y" using ne Cons.prems(2) by auto
    have "x \<in> set (y # zs)" unfolding sets[symmetric] by simp
    then have yx: "p y x" using ne Cons.prems(3) ys by auto
    show False using ne antisympD[OF Cons.prems(1) xy yx] by simp
  qed
  have "xs = zs" by (rule Cons.IH) (use Cons.prems ys eq in auto)
  then show ?case using ys eq by simp
qed

lemma sort_fold:
  assumes "\<forall>x y. p x y \<or> p y x" "\<forall>x y z. p x y \<and> p y z \<longrightarrow> p x z" "antisymp p"
  shows "foldl (\<lambda>l e. insert_sort_insert_by p e l) [] xs = insert_sort_by p xs"
proof -
  have "insert_sort_by p (rev xs) = insert_sort_by p xs"
    by (rule perm_unique[OF assms(3) sort_sorted[OF assms(1,2)] sort_sorted[OF assms(1,2)]])
       (simp add: insert_sort_by_perm)
  then show ?thesis by (simp add: foldl_conv_foldr insert_sort_by_eq_foldr)
qed

lemma equality_equation: "listEqualBy (=) xs ys \<longleftrightarrow> xs = ys"
  by (induction xs arbitrary: ys) (case_tac ys, simp_all)+

lemma equality_iff: "(\<forall>xs ys. listEqualBy p xs ys \<longleftrightarrow> xs = ys) \<longleftrightarrow> p = (=)"
proof
  assume h: "\<forall>xs ys. listEqualBy p xs ys \<longleftrightarrow> xs = ys"
  have "p x y \<longleftrightarrow> x = y" for x y using h[rule_format, of "[x]" "[y]"] by simp
  then show "p = (=)" by auto
qed (simp add: equality_equation)

lemma delete_equation: "deleteBy (=) x xs = remove1 x xs"
  unfolding deleteBy_def
  by (induction xs) (auto simp: delete_first_unroll simp del: delete_first_eq_none split: option.splits)

lemma delete_iff: "(\<forall>x xs. deleteBy p x xs = remove1 x xs) \<longleftrightarrow> p = (=)"
proof
  assume h: "\<forall>x xs. deleteBy p x xs = remove1 x xs"
  have "p x y \<longleftrightarrow> x = y" for x y using h[rule_format, of x "[y]"]
    by (auto simp: deleteBy_def delete_first_unroll split: if_splits)
  then show "p = (=)" by auto
qed (simp add: delete_equation)

lemma lookup_equation: "lookupBy (=) k xs = map_of xs k"
  unfolding lookupBy_def by (induction xs) (auto split: prod.splits)

lemma permutation_equation: "isPermutationBy (=) xs ys \<longleftrightarrow> xs <~~> ys"
proof (induction xs arbitrary: ys)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  have eq: "(=) x = (\<lambda>y. y = x)" by auto
  show ?case by (cases "delete_first (\<lambda>e. e = x) ys")
    (simp_all only: isPermutationBy.simps perm_eval eq Cons.IH option.case)
qed

lemma sort_equation: "sort_by cmp xs = insert_sort_by cmp xs"
  by (simp add: sort_by_def)

ML_val \<open>
  val laws = @{thms trace_iff loop_outside index_meaning index_outside dest
                    insertion insertion_sorted update_index equality_equation equality_iff
                    delete_equation delete_iff lookup_equation permutation_equation sort_equation}
  fun check th = null (Thm.hyps_of th) andalso null (Thm.extra_shyps th) andalso
    null (Thm.tpairs_of th) andalso Thm.nprems_of th = 0
  val _ = if forall check laws andalso null (Thm_Deps.all_oracles laws) then ()
          else error "Unexpected dependency in list laws"
\<close>
end
