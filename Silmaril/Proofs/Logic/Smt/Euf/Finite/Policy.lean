module

public import Silmaril.Logic.Smt.Euf.Finite.Defs
import Silmaril.Logic.Smt.Euf.Thms
import Silmaril.Proofs.Logic.Smt.Euf.Finite.Complete
import Silmaril.Proofs.Logic.Smt.Euf.Finite.Saturate

public section

namespace Silmaril.Proofs.Logic.Smt.Euf.Finite

open Silmaril.Logic.Smt
open Silmaril.Logic.Smt.Euf
open Silmaril.Logic.Smt.Euf.Finite
open Silmaril.Logic.Egg

variable {U : Type} {A : Uflia.Signature U} [DecidableEq U]

private theorem matchTerm_self (ops : OpMatch A) (self : MatchesSelf ops) :
    ∀ {s : Uflia.SortCode U} (t : Term A s), (Core.Replay.matchTerm ops t t).isSome
  | _, .var i => i.elim0
  | _, .app op args => by
    obtain ⟨symbol, hs⟩ := Option.isSome_iff_exists.mp (self op)
    have ha (i) : (Core.Replay.matchTerm ops (args i) (args i)).isSome :=
      matchTerm_self ops self (args i)
    simp [Core.Replay.matchTerm, hs, ha]

theorem packed_ne_of_no_match (ops : OpMatch A) (self : MatchesSelf ops)
    {s : Uflia.SortCode U} {a b : Term A s} (h : Core.Replay.matchTerm ops a b = none) :
    (⟨s, a⟩ : Node A) ≠ ⟨s, b⟩ := by
  intro e
  have e' : a = b := eq_of_heq (Sigma.ext_iff.mp e).2
  subst b
  have accepted := matchTerm_self ops self a
  simp [h] at accepted

theorem test_correct [DecidableEq (Node A)] (ops : OpMatch A) (self : MatchesSelf ops)
    (p : Problem A) (i : Fin p.disequalities.length) :
    decide (endpoints p.disequalities[i] ∈ table ops p) = true ↔
      Closure p.equalities p.disequalities[i].lhs p.disequalities[i].rhs := by
  have hm := endpoints_mem (List.mem_append_right p.equalities (List.getElem_mem (n := i.val) i.isLt))
  exact decide_eq_true_iff.trans (mem_table_iff ops self p hm.1 hm.2)

omit [DecidableEq U] in
theorem sat_of_no_hit {p : Problem A} (pure : p.UsesUserSorts)
    {test : Fin p.disequalities.length → Bool}
    (correct : ∀ i, test i = true ↔ Closure p.equalities p.disequalities[i].lhs p.disequalities[i].rhs)
    (noneFound : (List.finRange p.disequalities.length).find? test = none) : p.toSmt.Sat := by
  apply (Problem.sat_iff_not_collapsed pure).mpr
  rintro ⟨e, he, proof⟩
  obtain ⟨i, rfl⟩ := List.mem_iff_get.mp he
  exact List.find?_eq_none.mp noneFound i (List.mem_finRange i) ((correct i).mpr proof)

end Silmaril.Proofs.Logic.Smt.Euf.Finite
