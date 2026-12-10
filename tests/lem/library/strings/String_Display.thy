theory String_Display
  imports Lem_show_extra Lem_stringAuxiliary Lem_string_extraAuxiliary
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

lemma display_set:
  assumes "finite s"
  shows "\<exists>xs. set xs = s \<and> distinct xs \<and>
    stringFromSet f s = ''{'' @ stringFromListAux f xs @ ''}''"
  by (rule exI[of _ "list_of_set s"]) (simp add: stringFromSet_def assms)

lemma display_relation:
  "stringFromRelation f r =
    (if trans r \<and> \<not> r \<subseteq> without_trans_edges r
     then ''trancl of '' @ stringFromSet f (without_trans_edges r)
     else stringFromSet f r)"
  by (auto simp add: stringFromRelation_def Let_def)

ML \<open>
  val proofs = @{thms byte_codes empty_separator comparisons decimal_helpers decimal_dictionaries
    quote_bytes display_list display_set display_relation}
  val _ = if forall (null o Thm.hyps_of) proofs andalso null (Thm_Deps.all_oracles proofs)
          then () else error "unexpected hypothesis or oracle"
\<close>

end
