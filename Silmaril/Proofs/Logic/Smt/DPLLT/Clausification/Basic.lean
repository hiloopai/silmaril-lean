module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Defs
import Silmaril.Logic.Smt.DPLLT.Thms
import Silmaril.Logic.SAT.CNF.Thms
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Extraction
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Tseitin

public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification.Proofs

variable {U : Type} {A : Uflia.Signature U} {Γ : Uflia.Problem A} {test : Option (AtomTest A)}
variable {M : Uflia.Model A} {τ : Assignment}

theorem holds_iff_eval_extend (h : Realizes (skeleton Γ test).atoms M τ) :
    Γ.Holds M ↔ (skeleton Γ test).cnf.eval ((skeleton Γ test).extend τ) = true := by
  rw [eval_extend]
  apply holds_iff_denote
  intro i hi _
  simpa [Skeleton.atomAssignment, hi] using (h ⟨i, hi⟩).symm

theorem holds_of_cnf (hr : Realizes (skeleton Γ test).atoms M τ)
    (h : (skeleton Γ test).cnf.eval τ = true) : Γ.Holds M := by
  obtain ⟨v, hv, hdenote⟩ := cnf_project _ _ h
  exact (holds_iff_denote Γ test M v (fun i hi hm => (hv i hi hm).trans (hr ⟨i, hi⟩).symm)).2
    hdenote

theorem holds_iff_exists_assignment (Γ : Uflia.Problem A) (test : Option (AtomTest A))
    (M : Uflia.Model A) :
    Γ.Holds M ↔ ∃ τ, Realizes (skeleton Γ test).atoms M τ ∧ (skeleton Γ test).cnf.eval τ = true := by
  let s := skeleton Γ test
  refine ⟨fun h => ⟨s.extend (project s.atoms M), ?_, ?_⟩, fun ⟨_, hr, h⟩ => holds_of_cnf hr h⟩
  · intro i
    rw [extend_atoms]
    exact project_realizes s.atoms M i
  · exact (holds_iff_eval_extend (project_realizes s.atoms M)).1 h

theorem sat_iff (Γ : Uflia.Problem A) (test : Option (AtomTest A)) :
    Γ.Sat ↔ ∃ τ, (skeleton Γ test).cnf.eval τ = true ∧ Realizable (skeleton Γ test).atoms τ := by
  constructor
  · rintro ⟨M, hM⟩
    obtain ⟨τ, hr, h⟩ := (holds_iff_exists_assignment Γ test M).1 hM
    exact ⟨τ, h, M, hr⟩
  · rintro ⟨τ, h, M, hr⟩
    exact ⟨M, holds_of_cnf hr h⟩

theorem unsat_of_learned_unsat {G : Problem (skeleton Γ test).atoms}
    (hG : ∀ C ∈ G, ValidClause (skeleton Γ test).atoms C)
    (h : SAT.CNF.Unsat ((skeleton Γ test).cnf ++ abstract (skeleton Γ test).atoms G)) :
    Γ.Unsat := by
  intro ⟨M, hM⟩
  obtain ⟨τ, hr, hF⟩ := (holds_iff_exists_assignment Γ test M).1 hM
  have hTheory := (eval_append_learned_iff hr [] G hG).2 (by simp [abstract])
  have hc : (abstract (skeleton Γ test).atoms G).eval τ = true := by
    simpa [abstract] using hTheory
  have he := h τ
  simp [SAT.CNF.eval_append, hF, hc] at he

theorem abstract_of_theoryLiteral {s : Skeleton A} {l : SAT.Lit} {k : Literal s.atoms}
    (h : s.theoryLiteral? l = some k) : abstractLiteral s.atoms k = l := by
  cases l with
  | ofNat n =>
    cases n with
    | zero => simp [Skeleton.theoryLiteral?, SAT.Lit.var] at h
    | succ n =>
      have hv : SAT.Lit.var (Int.ofNat (n + 1)) = n + 1 := rfl
      unfold Skeleton.theoryLiteral? at h
      rw [hv] at h
      by_cases hn : n < s.atoms.formulas.size
      · have hk : (⟨⟨n, hn⟩, true⟩ : Literal s.atoms) = k := by
          simpa [SAT.Lit.pos, hn] using h
        subst k
        rfl
      · simp [hn] at h
  | negSucc n =>
    by_cases hn : n < s.atoms.formulas.size
    · have hk : (⟨⟨n, hn⟩, false⟩ : Literal s.atoms) = k := by
        simpa [Skeleton.theoryLiteral?, SAT.Lit.var, SAT.Lit.pos, hn] using h
      subst k
      rfl
    · simp [Skeleton.theoryLiteral?, SAT.Lit.var, hn] at h

theorem projectTrail_holds (s : Skeleton A) (hr : Realizes s.atoms M τ) (trail : List SAT.Lit)
    (h : ∀ l ∈ trail, l.eval τ = true) : (s.projectTrail trail).Holds M := by
  apply (holds_trail_iff hr _).2
  intro k hk
  obtain ⟨l, hl, hd⟩ := List.mem_filterMap.mp hk
  simpa only [abstract_of_theoryLiteral hd] using h l hl

/-- DIMACS reads the emitted clauses back with the same variable numbers. -/
theorem dimacs_roundtrip (s : Skeleton A) : SAT.Dimacs.cnf (SAT.Dimacs.write s.cnf) = s.cnf :=
  SAT.Dimacs.cnf_write (cnf_no_zero s)

end Silmaril.Logic.Smt.DPLLT.Clausification.Proofs
