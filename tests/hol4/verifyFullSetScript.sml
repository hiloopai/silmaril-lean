open HolKernel Parse boolLib bossLib CheckedGoals

val _ = new_theory "verifyFullSet"

(* Every HOL type is inhabited. Use one label at the diagonal point. *)
val goal = ``!node : ('a # 't) set -> 't. ~(!s t. node s = node t ==> s = t)``
val th = prove (goal,
  gen_tac >> strip_tac >>
  `!s t. (node s = node t) <=> (s = t)` by metis_tac [] >>
  qabbrev_tac `d = \p. !s. node s = SND p ==> ~s p` >>
  `!p. d p <=> (!s. node s = SND p ==> ~s p)` by simp [Abbr`d`] >>
  pop_assum (qspec_then `(ARB, node d)` mp_tac) >>
  qpat_x_assum `!s t. _ <=> _` (fn inj => SIMP_TAC (srw_ss()) [inj]) >> DECIDE_TAC)
val _ = matches ``!node : (('a # 't) -> bool) -> 't. ~(!s t. node s = node t ==> s = t)`` th
val _ = export_theory()
