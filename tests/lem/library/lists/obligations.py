"""Native proofs, domain restrictions and refutations for Lem's list auxiliary theories."""

import re


HOL_EQUATIONS = {
    "null": "Cases >> simp []",
    "length": "Cases >> simp []",
    "append": "gen_tac >> Cases >> simp []",
    "snoc": "simp [SNOC_APPEND]",
    "reverseAppend": "Cases >> simp [REV_DEF]",
    "reverse": "simp [REV_REVERSE_LEM]",
    "map": "simp [count_map_law]",
    "foldl": "gen_tac >> Cases >> simp []",
    "foldr": "gen_tac >> Cases >> simp []",
    "concat": "simp [FUN_EQ_THM] >> Induct >> simp []",
    "all": "simp [every]",
    "any": "simp [exists]",
    "genlist": "Cases >> simp [GENLIST]",
    "replicate": "Cases >> simp []",
    "splitAt": "simp [split_law]",
    "take": "simp []",
    "drop": "simp []",
    "isPrefixOf": "Cases >> Cases >> simp [isPREFIX_THM]",
    "update": "gen_tac >> Cases >> Cases >> simp [LUPDATE_DEF]",
    "elem": "simp [FUN_EQ_THM, elemBy_def, EXISTS_MEM]",
    "filter": "gen_tac >> Cases >> simp []",
    "partition": "simp [PARTITION_DEF, part, FILTER_REVERSE]",
    "reversePartition": "simp []",
    "unzip": "Cases >> simp [] >> PairCases_on `h` >> Cases_on `UNZIP t` >> simp []",
    "allDistinct": "Cases >> simp []",
    "head": "Cases >> simp []",
    "tail": "Cases >> simp []",
    "last": "Cases >> simp [] >> Cases_on `t` >> simp [LAST_DEF]",
    "init": "Cases >> simp [] >> Cases_on `t` >> simp [FRONT_DEF]",
    "nth": "simp [index]",
    "zipSameLength": "Cases >> Cases >> simp []",
    "isSortedBy": "gen_tac >> Cases >> simp [] >> Cases_on `t` >> simp []",
}

ISA_EQUATIONS = {
    "null": "by (auto split: list.splits)",
    "length": "by (auto split: list.splits)",
    "append": "by (auto split: list.splits)",
    "snoc": "by simp",
    "reverseAppend": "by (auto split: list.splits)",
    "reverse": "by simp",
    "map": "by (simp add: count_map_law)",
    "foldl": "by (auto split: list.splits)",
    "foldr": "by (auto split: list.splits)",
    "concat": "by (rule ext, rename_tac l, induct_tac l) simp_all",
    "all": "by (simp add: every)",
    "any": "by (simp add: some_of)",
    "index": "by (intro allI, rename_tac n l, case_tac n) (auto split: list.splits)",
    "findIndices": "by (simp add: indices)",
    "findIndex": "by (simp add: find_index_def)",
    "genlist": "by (auto split: nat.splits)",
    "replicate": "by (auto split: nat.splits)",
    "splitAt": "by (simp add: split_law split_at_def del: splitAtAcc.simps)",
    "take": "by (simp add: split_at_def)",
    "drop": "by (simp add: split_at_def)",
    "update": "by (intro allI, rename_tac e n l, case_tac n) (auto split: list.splits)",
    "elem": "by (auto simp: elemBy_def fun_eq_iff)",
    "find": "by (auto split: list.splits)",
    "filter": "by (auto split: list.splits)",
    "partition": "by (simp add: comp_def)",
    "deleteFirst": "by (auto split: list.splits)",
    "zip": "by (auto split: list.splits)",
    "unzip": "by (auto split: list.splits prod.splits)",
    "head": "by (auto split: list.splits)",
    "tail": "by (auto split: list.splits)",
    "last": "by (auto split: list.splits)",
    "init": "by (auto split: list.splits)",
    "nth": "by (simp add: index_meaning)",
    "isSortedBy": r'by (intro notI, drule spec[where x="\<lambda>x y. Suc x = y"], drule spec[where x="[0,1,2]"]) simp',
    "insertBy": r'by (intro notI, drule spec[where x="1::nat"], drule spec[where x="\<lambda>x y. False"], drule spec[where x="[0]"]) simp',
    "insertSortBy": r'by (intro notI, drule spec[where x="\<lambda>x y. True"], drule spec[where x="[0,1]"]) simp',
}

HOL_LEMMAS = {
    "snoc_length": "simp [SNOC_APPEND]",
    "snoc_append": "simp [SNOC_APPEND]",
    "reverseAppend": "simp [REV_REVERSE_LEM]",
    "concatMap_alt_def": "gen_tac >> Induct >> simp []",
    "dest_init_nil": "simp [dest_init_def]",
    "dest_init_snoc": "gen_tac >> Cases >> simp [dest_init_def, dest, FRONT_DEF, LAST_DEF] >> simp [GSYM SNOC_APPEND, FRONT_SNOC, LAST_SNOC]",
    "index_is_none": "simp [index]",
    "index_list_eq": "Induct >> Cases_on `l2` >> ONCE_REWRITE_TAC [index_cases] >> simp [list_index_def]",
    "genlist_index": "simp [index, EL_GENLIST]",
    "replicate_index": "simp [index, EL_REPLICATE]",
    "splitAt_append": "simp [TAKE_DROP]",
    "splitAt_length": "rpt gen_tac >> Cases_on `n <= LENGTH xs` >> simp [LENGTH_TAKE, TAKE_LENGTH_TOO_LONG, DROP_LENGTH_TOO_LONG]",
    "isPrefixOf_alt_def": "simp [IS_PREFIX_APPEND]",
    "isPrefixOf_trans": "metis_tac [isPREFIX_TRANS]",
    "isPrefixOf_antisym": "metis_tac [isPREFIX_ANTISYM]",
    "list_update_length": "simp [LENGTH_LUPDATE]",
    "list_update_index": "strip_tac >> first_x_assum (qspecl_then [`0`, `[7;8]`, `1`, `2`] mp_tac) >> EVAL_TAC",
    "find_in": "gen_tac >> Induct >> rw [list_find_opt_def] >> metis_tac []",
    "find_not_in": "gen_tac >> Induct >> rw [list_find_opt_def]",
    "partition_fst": "simp [PARTITION_DEF, part, FILTER_REVERSE]",
    "partition_snd": "simp [PARTITION_DEF, part, FILTER_REVERSE]",
    "isPermutation_2": "metis_tac [PERM_SYM]",
    "isPermutation_3": "metis_tac [PERM_TRANS]",
    "isPermutation_4": "metis_tac [PERM_LENGTH]",
    "isPermutation_5": "metis_tac [PERM_MEM_EQ]",
    "insertBy_1": r"strip_tac >> first_x_assum (qspecl_then [`[F]`, `T`, `\x y. F`] mp_tac) >> simp [INSERT_SORT_INSERT_def]",
    "insertBy_2": "Induct >> rw [INSERT_SORT_INSERT_def]",
    "insertBy_3": "metis_tac [insert_perm, PERM_MEM_EQ, MEM]",
    "insertSort_1": "simp [INSERT_SORT_def] >> metis_tac [fold_perm, APPEND]",
    "insertSort_2": "simp [INSERT_SORT_def, fold_sorted]",
    "sort_4": "metis_tac [QSORT_PERM, PERM_SYM]",
    "sort_5": "metis_tac [QSORT_SORTED]",
}
ISA_LEMMAS = {
    "concatMap_alt_def": "by (intro allI, rename_tac f l, induct_tac l) simp_all",
    "dest_init_snoc": "by (intro allI, rename_tac x xs, case_tac xs) (simp_all add: dest)",
    "index_list_eq": "by (simp add: indexes_eq)",
    "genlist_index": "by (simp add: genlist_def)",
    "splitAt_append": "by (simp add: split_at_def)",
    "splitAt_length": "by (auto simp: split_at_def)",
    "splitAt_take_drop": "by (simp add: split_at_def)",
    "isPrefixOf_alt_def": "by (simp add: prefix)",
    "isPrefixOf_sym": "by (simp add: prefix)",
    "isPrefixOf_trans": "by (auto simp: prefix)",
    "isPrefixOf_antisym": "by (auto simp: prefix)",
    "list_update_index": 'by (intro notI, drule spec[where x=0], drule spec[where x="[7,8]"], drule spec[where x=1], drule spec[where x=2]) simp',
    "isPermutation_4": "by (auto dest: mset_eq_length)",
    "isPermutation_5": "by (auto dest: mset_eq_setD)",
    "find_not_in": "by (auto simp: find_None_iff)",
    "find_in": "by (auto simp: find_Some_iff)",
    "partition_snd": "by (simp add: comp_def)",
    "insertBy_1": r'by (intro notI, drule spec[where x="[0]"], drule spec[where x="1::nat"], drule spec[where x="\<lambda>x y. False"]) simp',
    "insertSort_1": "by (simp add: insert_sort_by_perm)",
    "insertSort_2": "by (intro allI impI, elim conjE, rule sort_sorted; assumption)",
    "sort_4": "by (simp add: sort_by_perm)",
    "sort_5": "unfolding sort_by_def by (intro allI impI, elim conjE, rule sort_sorted; assumption)",
}

EXTRA = {
    "head_tail_cons": ("Cases >> simp []", "by auto"),
    "init_last_append": ("Cases >> simp [listTheory.APPEND_FRONT_LAST]", "by simp"),
    "init_last_dest": ("Cases >> simp [dest_init_def, dest]",
                       "by (intro allI, rename_tac l, case_tac l) (simp_all add: dest)"),
    "nth_index": ("simp [index]", "by simp"),
}

def proof(isa, name, term, method):
    if isa:
        return f'lemma {name}:\n"{term}"\n{method}\n'
    return f'val _ = checked "{name}" (prove (\n``{term}``,\n{method}));\n'


def replace_once(text, old, new):
    if text.count(old) != 1:
        raise SystemExit(f"expected one occurrence of {old!r}")
    return text.replace(old, new)


def equation(isa, key, term):
    name = key + "_def_lemma"
    if key in ("head", "tail", "last", "init", "nth", "zipSameLength"):
        name += "_on_domain"
        if isa:
            guard = "n < List.length l" if key == "nth" else r"l \<noteq> []"
            binder = r"\<forall> l."
            term = replace_once(term, binder, binder + " " + guard + r" \<longrightarrow>")
        else:
            guard = {"nth": "n < LENGTH l", "zipSameLength": "LENGTH l1 = LENGTH l2"}.get(key, "l <> []")
            binders, body = term.split(".", 1)
            term = f"{binders}. {guard} ==> {body}"
    if isa and key in ("isSortedBy", "insertBy", "insertSortBy"):
        name += "_false"
        cmp_nat = r"\<forall> cmp :: nat \<Rightarrow> nat \<Rightarrow> bool."
        term = r"\<not> " + replace_once(term, r"\<forall> cmp.", cmp_nat)
    if not isa and key in ("concat", "elem"):
        # Lem emits an empty quantifier in front of these function equalities.
        term = replace_once(term, "(!.", "(")
    return name, term


def ordered_equation(key, term):
    total = r"(\<forall>x y. cmp x y \<or> cmp y x)"
    trans = r"(\<forall>x y z. cmp x y \<and> cmp y z \<longrightarrow> cmp x z)"
    guard, rule = {
        "isSortedBy": ("transp cmp", "head_sorted"),
        "insertBy": (rf"{total} \<and> antisymp cmp \<and> sorted_wrt cmp l", "insert_clause"),
        "insertSortBy": (rf"{total} \<and> {trans} \<and> antisymp cmp", "sort_fold"),
    }[key]
    term = replace_once(term, r"\<forall> l.", rf"\<forall> l. {guard} \<longrightarrow>")
    name = key + "_def_lemma_ordered"
    return name, proof(True, name, term, f"by (intro allI impI, (elim conjE)?, rule {rule}; assumption)")


def lemma(isa, key, term):
    name = "src_" + key
    if key in ("list_update_index", "insertBy_1"):
        name += "_false"
        if key == "insertBy_1":
            if isa:
                term = replace_once(term, r"\<forall> e.", r"\<forall> e::nat.")
            else:
                term = replace_once(term, "! l e cmp.", "! l (e:bool) cmp.")
        term = (r"\<not> " if isa else "~") + term
    if key in ("insertSort_1", "insertSort_2", "sort_4", "sort_5"):
        # The printed order dictionary is free. Bind it universally, retain
        # the unused cmp binder and constrain only the method actually called.
        d = "dict_Basic_classes_Ord_a"
        if key in ("insertSort_2", "sort_5"):
            name += "_ordered"
            if isa:
                p = f"(isLessEqual_method {d})"
                term = (rf"(\<forall>x y. {p} x y \<or> {p} y x) \<and> "
                        rf"(\<forall>x y z. {p} x y \<and> {p} y z \<longrightarrow> {p} x z) "
                        rf"\<longrightarrow> {term}")
            else:
                p = f"{d}.isLessEqual_method"
                law = f"total {p}" if key == "insertSort_2" else f"total {p} /\\ transitive {p}"
                term = f"{law} ==> {term}"
        term = (r"\<forall>" if isa else "!") + d + ". " + term
    return name, term


def obligations(target, labels, text):
    """Match both inventories against the pinned all-lemmas output before adding proofs."""
    isa = target == "isa"
    pattern = (r'^lemma (\w+)\s*:\s*"([^"]*)"' if isa else
               r'^val (\w+) = store_thm\("\1",\s*``([^`]+)``')
    printed = re.findall(pattern, text, re.M)
    methods = ISA_EQUATIONS if isa else HOL_EQUATIONS
    equations = [(k.removesuffix("_def_lemma"), t) for k, t in printed if k.endswith("_def_lemma")]
    claims = [(k, t) for k, t in printed if k in labels]
    if [k for k, _ in equations] != list(methods) or [k for k, _ in claims] != labels:
        raise SystemExit("unexpected auxiliary equations or lemma labels")
    proofs = {}
    for k, t in equations:
        name, term = equation(isa, k, t)
        proofs[name] = proof(isa, name, term, methods[k])
        if name.endswith("_false"):
            name, theorem = ordered_equation(k, t)
            proofs[name] = theorem
    for k, t in claims:
        name, term = lemma(isa, k, t)
        if k in EXTRA:
            method = EXTRA[k][1 if isa else 0]
        elif isa:
            method = ISA_LEMMAS.get(k, "by auto")
        else:
            method = HOL_LEMMAS.get(k, "simp []")
        proofs[name] = proof(isa, name, term, method)
    return proofs
