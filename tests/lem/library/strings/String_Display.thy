theory String_Display
  imports Lem_show_extra Lem_stringAuxiliary Lem_string_extraAuxiliary NumberLaws Migration_client Collections_client
begin

termination Lem_string.concat by lexicographic_order
termination Lem_show.stringFromListAux by lexicographic_order

lemma byte_codes:
  "char_of (of_char c :: nat) = c"
  "(of_char (char_of (n :: nat)) :: nat) = n mod 256"
  by simp_all

lemma empty_separator:
  "Lem_string.concat '''' xs = stringConcat xs"
  unfolding stringConcat_def
proof (induction xs)
  case Nil
  then show ?case by simp
next
  case (Cons x xs)
  then show ?case by (cases xs) simp_all
qed

lemma concat_boundary:
  "Lem_string.concat sep ((x # xs) @ y # ys) =
    Lem_string.concat sep (x # xs) @ sep @ Lem_string.concat sep (y # ys)"
  by (induction xs arbitrary: x) simp_all

lemma byte_offset:
  "Lem_string_extra.nth (a @ c # b) (length a) = c"
  by (simp add: Lem_string_extra.nth_def)

lemma replicated_byte:
  "length (List.replicate n (c :: char)) = n"
  "i < n \<Longrightarrow> Lem_string_extra.nth (List.replicate n c) i = c"
  by (simp_all add: Lem_string_extra.nth_def)

lemma comparisons:
  "compare_method instance_Basic_classes_Ord_string_dict x y = EQ"
  "\<not> stringLess x y" "stringLessEq x y"
  by (simp_all add: instance_Basic_classes_Ord_string_dict_def stringLess_def stringLessEq_def)

lemma decimal_helpers:
  "stringFromNatHelper n acc = stringFromNaturalHelper n acc"
  apply (induction n acc rule: stringFromNatHelper.induct)
  apply (subst stringFromNatHelper.simps)
  apply (subst stringFromNaturalHelper.simps)
  apply (split if_splits)
  apply (auto simp del: stringFromNatHelper.simps stringFromNaturalHelper.simps)
  done

lemma decimal_dictionaries:
  "show_method instance_Show_Show_nat_dict n =
     show_method instance_Show_Show_Num_natural_dict n"
  "show_method instance_Show_Show_Num_int_dict i =
     show_method instance_Show_Show_Num_integer_dict i"
  by (simp_all add: instance_Show_Show_nat_dict_def instance_Show_Show_Num_natural_dict_def
      instance_Show_Show_Num_int_dict_def instance_Show_Show_Num_integer_dict_def
      stringFromInt_def stringFromInteger_def stringFromNat_def stringFromNatural_def
      decimal_helpers del: stringFromNatHelper.simps stringFromNaturalHelper.simps)

lemma decimal_digit:
  assumes "d < 10"
  shows "integerOfChar (char_of (d + 48 :: nat)) = int d"
    "char_of (d + 48 :: nat) \<noteq> CHR ''-''"
proof -
  have code: "(of_char (char_of (d + 48 :: nat)) :: nat) = d + 48"
    using assms by simp
  have "(of_char (char_of (d + 48 :: nat)) :: int) = int d + 48"
    using code by (metis of_nat_of_char of_nat_add of_nat_numeral)
  then show "integerOfChar (char_of (d + 48 :: nat)) = int d"
    using assms by (simp add: NumberLaws.digit)
  show "char_of (d + 48 :: nat) \<noteq> CHR ''-''"
  proof
    assume h: "char_of (d + 48 :: nat) = CHR ''-''"
    from code[unfolded h] show False by simp
  qed
qed

lemma parse_acc:
  "integerOfStringHelper (rev (stringFromNatHelper n acc)) =
    foldl (\<lambda>k c. integerOfChar c + 10 * k) (int n) acc \<and>
   (CHR ''-'' \<in> set (stringFromNatHelper n acc) \<longleftrightarrow> CHR ''-'' \<in> set acc)"
proof (induction n acc rule: stringFromNatHelper.induct)
  case (1 n acc)
  have step: "int (n mod 10) + 10 * int (n div 10) = int n"
    by presburger
  have neq: "CHR ''-'' \<noteq> char_of (n mod 10 + 48)"
    using decimal_digit(2)[of "n mod 10"] by auto
  show ?case
    using 1 step neq
    by (subst (1 2) stringFromNatHelper.simps;
        auto simp add: NumberLaws.helper decimal_digit simp del: stringFromNatHelper.simps)
qed

lemma decimal_unsigned:
  "integerOfStringHelper (rev (stringFromNat n)) = int n"
  "CHR ''-'' \<notin> set (stringFromNat n)"
  by (simp_all add: stringFromNat_def integerOfChar_def parse_acc del: stringFromNatHelper.simps)

lemma signed_roundtrip:
  "integerOfString (show_method instance_Show_Show_Num_int_dict i) = i"
proof -
  have guard: "\<not> (stringFromNat n \<noteq> [] \<and> hd (stringFromNat n) = CHR ''-'')" for n
    using decimal_unsigned(2)[of n] by (cases "stringFromNat n") auto
  have pos: "integerOfString (stringFromNat n) = int n" for n
    by (simp only: NumberLaws.signed_decimal guard if_False NumberLaws.helper[symmetric] decimal_unsigned)
  have neg: "integerOfString (CHR ''-'' # stringFromNat n) = - int n" for n
    by (simp add: NumberLaws.signed_decimal NumberLaws.helper[symmetric] decimal_unsigned)
  show ?thesis by (simp add: pos neg instance_Show_Show_Num_int_dict_def stringFromInt_def abs_if)
qed

lemma integer_roundtrip:
  "integerOfString (show_method instance_Show_Show_Num_integer_dict i) = i"
  by (simp only: decimal_dictionaries(2)[symmetric] signed_roundtrip)

lemma quote_bytes:
  "show_method instance_Show_Show_string_dict s = [CHR 0x22] @ s @ [CHR 0x22]"
  by (simp add: instance_Show_Show_string_dict_def)

lemma display_list:
  "stringFromList f xs = ''['' @ Lem_string.concat ''; '' (map f xs) @ '']''"
proof -
  have "stringFromListAux f xs = Lem_string.concat ''; '' (map f xs)"
    proof (induction xs)
    case Nil
    then show ?case by simp
  next
    case (Cons x xs)
    then show ?case by (cases xs) simp_all
  qed
  then show ?thesis by (simp add: stringFromList_def)
qed

lemma list_display_collision:
  "show_method (instance_Show_Show_list_dict instance_Show_Show_string_dict)
     [x @ [CHR 0x22] @ ''; '' @ [CHR 0x22] @ y] =
   show_method (instance_Show_Show_list_dict instance_Show_Show_string_dict) [x, y]"
  by (simp add: instance_Show_Show_list_dict_def display_list quote_bytes)

lemma display_set:
  assumes "finite s"
  shows "\<exists>xs. set xs = s \<and> distinct xs \<and>
    stringFromSet f s = ''{'' @ stringFromListAux f xs @ ''}''"
  by (rule exI[of _ "list_of_set s"]) (simp add: stringFromSet_def assms)

lemma set_display_collision:
  assumes "finite s" "card s = 2"
  shows "\<exists>z. s \<noteq> {z} \<and>
    show_method (instance_Show_Show_set_dict instance_Show_Show_string_dict) s =
    show_method (instance_Show_Show_set_dict instance_Show_Show_string_dict) {z}"
proof -
  have "length (list_of_set s) = 2"
    by (simp add: distinct_card[symmetric] assms)
  then obtain x y where e: "list_of_set s = [x,y]"
    by (auto simp: numeral_2_eq_2 length_Suc_conv)
  define z where "z = x @ [CHR 0x22] @ ''; '' @ [CHR 0x22] @ y"
  have "length (list_of_set {z}) = 1"
    by (simp add: distinct_card[symmetric])
  then obtain u where single: "list_of_set {z} = [u]" by (auto simp: length_Suc_conv)
  have "z \<in> set [u]" by (subst single[symmetric]) simp
  then have one: "list_of_set {z} = [z]" using single by simp
  have different: "s \<noteq> {z}" using assms(2) by auto
  show ?thesis
    by (rule exI[of _ "z"])
       (simp add: different instance_Show_Show_set_dict_def stringFromSet_def e one quote_bytes,
        simp add: z_def)
qed

lemma display_relation:
  "stringFromRelation f r =
    (if trans r \<and> \<not> r \<subseteq> without_trans_edges r
     then ''trancl of '' @ stringFromSet f (without_trans_edges r)
     else stringFromSet f r)"
  by (auto simp add: stringFromRelation_def Let_def)

lemma display_instances:
  "show_method instance_Show_Show_bool_dict b = (if b then ''true'' else ''false'')"
  "show_method (instance_Show_Show_Maybe_maybe_dict d) None = ''Nothing''"
  "show_method (instance_Show_Show_Maybe_maybe_dict d) (Some x) = ''Just ('' @ show_method d x @ '')''"
  "show_method (instance_Show_Show_tup2_dict d e) (x, y) =
    ''('' @ show_method d x @ '', '' @ show_method e y @ '')''"
  "show_method (instance_Show_Show_list_dict d) xs = stringFromList (show_method d) xs"
  "show_method (instance_Show_Show_set_dict d) s = stringFromSet (show_method d) s"
  by (simp_all add: instance_Show_Show_bool_dict_def instance_Show_Show_Maybe_maybe_dict_def
    instance_Show_Show_tup2_dict_def instance_Show_Show_list_dict_def instance_Show_Show_set_dict_def)

lemma maybe_display_iff:
  "show_method (instance_Show_Show_Maybe_maybe_dict d) x =
     show_method (instance_Show_Show_Maybe_maybe_dict e) y \<longleftrightarrow>
   map_option (show_method d) x = map_option (show_method e) y"
  by (cases x; cases y; simp add: display_instances)

text \<open>When every edge between distinct vertices advances in rank,
  the closure named by the shorter display recovers the input.\<close>

lemma ranked_reduction:
  fixes h :: "'a \<Rightarrow> nat"
  assumes T: "trans r" and rank: "\<And>x y. (x,y) \<in> r \<Longrightarrow> x \<noteq> y \<Longrightarrow> h x < h y"
  shows "(without_trans_edges r)\<^sup>+ = r"
proof -
  let ?s = "without_trans_edges r"
  have step: "(x,y) \<in> r \<Longrightarrow>
    (x,y) \<in> ?s \<or> (\<exists>z. x \<noteq> z \<and> z \<noteq> y \<and> (x,z) \<in> r \<and> (z,y) \<in> r)" for x y
    unfolding without_trans_edges_def Let_def trancl_id[OF T] by auto
  have path: "h y - h x = n \<Longrightarrow> (x,y) \<in> r \<Longrightarrow> (x,y) \<in> ?s\<^sup>+" for n x y
  proof (induction n arbitrary: x y rule: less_induct)
    case (less n x y)
    show ?case
    proof (cases "(x,y) \<in> ?s")
      case True
      then show ?thesis by simp
    next
      case False
      obtain z where edges: "(x,z) \<in> r" "(z,y) \<in> r" and distinct: "x \<noteq> z" "z \<noteq> y"
        using False step[OF less.prems(2)] by blast
      have a: "h z - h x < n" and b: "h y - h z < n"
        using rank[OF edges(1) distinct(1)] rank[OF edges(2) distinct(2)] less.prems(1) by arith+
      show ?thesis
        using less.IH[OF a refl edges(1)] less.IH[OF b refl edges(2)] by (rule trancl_trans)
    qed
  qed
  have "?s \<subseteq> r" by (auto simp: without_trans_edges_def Let_def)
  then have "?s\<^sup>+ \<subseteq> r" using trancl_mono trancl_id[OF T] by blast
  moreover have "r \<subseteq> ?s\<^sup>+" using path[OF refl] by auto
  ultimately show ?thesis by blast
qed

lemma finite_order_reduction:
  assumes "finite r" "trans r" "antisym r"
  shows "(without_trans_edges r)\<^sup>+ = r"
proof -
  let ?pred = "\<lambda>x. {z. (z,x) \<in> r \<and> z \<noteq> x}"
  let ?height = "\<lambda>x. card (?pred x)"
  show ?thesis
  proof (rule ranked_reduction[OF assms(2), where h="?height"])
    fix x y
    assume edge: "(x,y) \<in> r" "x \<noteq> y"
    have "?pred y \<subseteq> fst ` r" by force
    then have "finite (?pred y)" using assms(1) finite_subset by blast
    moreover have "?pred x \<subset> ?pred y"
      using edge assms(2,3) by (auto simp: trans_def antisym_def; blast)
    ultimately show "?height x < ?height y" by (rule psubset_card_mono)
  qed
qed

text \<open>Every edge has another vertex between its endpoints. Pruning drops
  all edges, even though the original relation is finite and transitive.\<close>

abbreviation triangle :: "(nat \<times> nat) set" where
  "triangle \<equiv> {0,1,2} \<times> {0,1,2}"

lemma trans_triangle: "trans triangle"
proof -
  have "trans (s \<times> s)" for s :: "nat set" by (auto simp: trans_def)
  then show ?thesis by blast
qed

lemma pruned_triangle:
  "without_trans_edges triangle = {}"
proof (rule equals0I)
  fix edge :: "nat \<times> nat"
  obtain x y where xy: "edge = (x,y)" by (cases edge)
  assume "edge \<in> without_trans_edges triangle"
  then have both: "(x,y) \<in> triangle \<and>
    (\<forall>z \<in> snd ` triangle. x \<noteq> z \<and> y \<noteq> z \<longrightarrow>
      \<not> ((x,z) \<in> triangle \<and> (z,y) \<in> triangle))"
    unfolding xy without_trans_edges_def Let_def trancl_id[OF trans_triangle]
    by (simp only: mem_Collect_eq split_conv; iprover)
  note endpoints = both[THEN conjunct1] and middle = both[THEN conjunct2]
  have "\<exists>z \<in> {0,1,2}. x \<noteq> z \<and> y \<noteq> z"
    by (simp; presburger)
  then obtain z where z: "z \<in> {0,1,2}" and diffs: "x \<noteq> z \<and> y \<noteq> z" by (elim bexE)
  have range: "z \<in> snd ` triangle" using z by simp
  have path: "(x,z) \<in> triangle \<and> (z,y) \<in> triangle"
    using endpoints z by (simp only: mem_Sigma_iff; iprover)
  show False using middle[THEN bspec, OF range] diffs path by iprover
qed

lemma display_triangle:
  "finite triangle \<and> trans triangle"
  "stringFromRelation f triangle = ''trancl of {}''"
  "(without_trans_edges triangle)\<^sup>+ \<noteq> triangle"
proof -
  show "finite triangle \<and> trans triangle" by (intro conjI) (simp, rule trans_triangle)
  have empty: "list_of_set {} = []" using list_of_set_in[of "{}"] by simp
  have braces: "stringFromSet f {} = ''{}''" by (simp add: stringFromSet_def empty)
  show "stringFromRelation f triangle = ''trancl of {}''"
    unfolding display_relation pruned_triangle
    by (simp only: trans_triangle braces; simp)
  show "(without_trans_edges triangle)\<^sup>+ \<noteq> triangle"
    unfolding pruned_triangle by simp
qed

lemma migration_option:
  "legacy_absent = None"
  "legacy_present x = Some x"
  "legacy_project d legacy_absent = d"
  "legacy_project d (legacy_present legacy_absent) = d"
  "legacy_project d (legacy_present (legacy_present x)) = x"
  by (simp_all add: legacy_absent_def legacy_present_def legacy_project_def)

lemma migration_list:
  "legacy_both xs ys = xs @ ys"
  "legacy_first (x # xs) = x"
  "legacy_rest (x # xs) = xs"
  "legacy_folded f xs z = List.foldr f xs z"
  by (simp_all add: legacy_both_def legacy_first_def legacy_rest_def legacy_folded_def)

lemma migration_collections:
  "legacy_at xs n = List.nth xs n"
  "legacy_choose s d = set_choose s"
  "s \<noteq> {} \<Longrightarrow> legacy_choose s d \<in> s"
  "finite s \<Longrightarrow> set (legacy_elements s) = s \<and> distinct (legacy_elements s) \<and>
    length (legacy_elements s) = legacy_size s"
  by (simp_all add: legacy_at_def legacy_choose_def legacy_size_def legacy_elements_def
    distinct_card[symmetric])

lemma migration_lfp:
  "legacy_lfp s f = s"
  unfolding legacy_lfp_def unbounded_lfp_def
  by (subst while_unfold) simp

lemma migration_not_prefixed:
  "\<not> {True} \<subseteq> legacy_lfp {} (\<lambda>_. {True})"
  by (simp add: migration_lfp)

lemma migration_map:
  "legacy_all P m \<longleftrightarrow> (\<forall>k v. m k = Some v \<longrightarrow> P k v)"
  "legacy_exist x y P m \<longleftrightarrow> (\<exists>k v. m k = Some v \<and> P k v)"
  by (auto simp add: legacy_all_def legacy_exist_def map_to_set_def)

text \<open>The imported Map.all conjoins the lookup with the predicate.
  Compare it and its negated dual with the actual printed aliases.\<close>

lemma migration_map_agreement:
  "(legacy_all P m = (\<forall>k v. P k v \<and> m k = Some v)) \<longleftrightarrow>
    (\<forall>k v. m k = Some v) \<or> \<not> legacy_all P m"
  "(legacy_exist x y P m = (\<not> (\<forall>k v. \<not> P k v \<and> m k = Some v))) \<longleftrightarrow>
    (\<forall>k v. m k = Some v) \<or> legacy_exist x y P m"
  unfolding migration_map by blast+

lemma migration_empty_map:
  "legacy_all P Map.empty"
  "\<not> legacy_exist x y P Map.empty"
  "\<not> (\<forall>k v. P k v \<and> Map.empty k = Some v)"
  "\<not> (\<forall>k v. \<not> P k v \<and> Map.empty k = Some v)"
  by (simp_all add: migration_map)

ML \<open>
  val proofs = @{thms byte_codes empty_separator concat_boundary byte_offset replicated_byte comparisons decimal_helpers decimal_dictionaries
    decimal_digit parse_acc decimal_unsigned signed_roundtrip integer_roundtrip
    quote_bytes display_list list_display_collision display_set set_display_collision display_relation display_instances maybe_display_iff
    ranked_reduction finite_order_reduction trans_triangle pruned_triangle display_triangle migration_option migration_list
    migration_collections migration_lfp migration_not_prefixed migration_map migration_map_agreement migration_empty_map}
  val _ = if forall (null o Thm.hyps_of) proofs andalso null (Thm_Deps.all_oracles proofs)
          then () else error "unexpected hypothesis or oracle"
\<close>

end
