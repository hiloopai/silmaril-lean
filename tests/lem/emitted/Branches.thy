theory Branches
  imports Lem_boolAuxiliary Lem_basic_classesAuxiliary Lem_maybeAuxiliary
begin

ML_file "Readback.ML"

lemma option_equations:
  fixes d x :: bool and f :: "bool \<Rightarrow> bool" and k :: "bool \<Rightarrow> bool option"
  shows "Fun.id x = x"
    "case_option d f None = d"
    "case_option d f (Some x) = f x"
    "map_option f None = None"
    "map_option f (Some x) = Some (f x)"
    "Option.bind None k = None"
    "Option.bind (Some x) k = k x"
  by simp_all

lemma ordering_equations:
  fixes l m g :: bool
  shows "case_ordering l m g LT = l"
    "case_ordering l m g EQ = m"
    "case_ordering l m g GT = g"
    "ordering_cases LT l m g = l"
    "ordering_cases EQ l m g = m"
    "ordering_cases GT l m g = g"
  by (simp_all add: ordering_cases_def)

ML_val \<open>List.app (ignore o Readback.proposition) @{thms option_equations ordering_equations}\<close>

end
