module

public import Silmaril.Logic.Smt.DPLLT.Clausification.Direct.Defs
public import Silmaril.Logic.Smt.DPLLT.Clausification.Thms
public import Silmaril.Logic.Smt.DPLLT.Thms
public import Silmaril.Logic.Reduction.Defs
public import Silmaril.Logic.SAT.CNF.Thms
import Silmaril.Proofs.Logic.Smt.DPLLT.Clausification.Direct

/-! # Direct clausification: soundness

`encode_faithful`: every model of the source extends to an assignment that realizes the
encoder's atom table and satisfies its CNF. `Faithful` is all that refutation needs
(`unsat_of_faithful`): with theory-valid clauses appended over the same table, an
unsatisfiable CNF refutes the source. The AIG `skeleton` is faithful as well
(`skeleton_faithful`), so both front ends share that seam.

`Candidate.faithful` transfers the property to a compiler-supplied table and CNF accepted
by `Candidate.check`. The converse direction (realizable satisfying assignments give models)
is not stated for the direct encoder; refutation does not use it.
-/

@[expose] public section

namespace Silmaril.Logic.Smt.DPLLT.Clausification

variable {U : Type} {A : Uflia.Signature U} {Γ : Uflia.Problem A}

/-- Theory-valid clauses over a faithful table, appended to its CNF, preserve refutation. -/
theorem unsat_of_faithful {atoms : AtomMap A} {cnf : SAT.CNF} {G : Problem atoms}
    (hF : Faithful atoms Γ cnf) (hG : ∀ C ∈ G, ValidClause atoms C)
    (h : SAT.CNF.Unsat (cnf ++ abstract atoms G)) : Γ.Unsat := by
  rintro ⟨M, hM⟩
  obtain ⟨τ, hr, hc⟩ := hF M hM
  have hg : (abstract atoms G).eval τ = true :=
    (holds_recompose_iff hr G).1 fun φ hφ => by
      obtain ⟨C, hC, rfl⟩ := List.mem_map.mp hφ
      exact hG C hC M
  have h := h τ
  rw [SAT.CNF.eval_append, hc, hg] at h
  cases h

/-- The AIG skeleton is faithful. -/
theorem skeleton_faithful (Γ : Uflia.Problem A) (test : Option (AtomTest A)) :
    Faithful (skeleton Γ test).atoms Γ (skeleton Γ test).cnf :=
  fun M hM => (holds_iff_exists_assignment Γ test M).1 hM

namespace Direct

theorem encode_faithful (test : Option (AtomTest A)) (Γ : Uflia.Problem A) :
    Faithful (encode test Γ).atoms Γ (encode test Γ).cnf :=
  Proofs.encode_faithful test Γ

/-- An accepted candidate is the encoder's table and CNF. -/
theorem Candidate.check_sound {test : AtomTest A} {c : Candidate A} (h : c.check test Γ = true) :
    c.atoms = (encode (some test) Γ).atoms ∧ c.cnf = (encode (some test) Γ).cnf :=
  Proofs.check_sound h

theorem Candidate.faithful {test : AtomTest A} {c : Candidate A} (h : c.check test Γ = true) :
    Faithful c.atoms Γ c.cnf := by
  rw [(Candidate.check_sound h).1, (Candidate.check_sound h).2]
  exact encode_faithful _ Γ

theorem encode_cnf_no_zero (test : Option (AtomTest A)) (Γ : Uflia.Problem A) :
    ∀ C ∈ (encode test Γ).cnf, (0 : SAT.Lit) ∉ C :=
  Proofs.cnf_no_zero _ _ rfl

/-- The CNF survives the existing DIMACS writer and reader unchanged. -/
theorem encode_dimacs_roundtrip (test : Option (AtomTest A)) (Γ : Uflia.Problem A) :
    SAT.Dimacs.cnf (SAT.Dimacs.write (encode test Γ).cnf) = (encode test Γ).cnf :=
  SAT.Dimacs.cnf_write (encode_cnf_no_zero test Γ)

/-- Pure propositional refutation of the direct encoding, as a sound reduction. -/
def unsatReduction (test : Option (AtomTest A) := none) :
    SoundReduction (Uflia.Problem.Unsat (A := A)) SAT.CNF.Unsat :=
  .ofFunction (fun Γ => (encode test Γ).cnf) fun Γ h =>
    unsat_of_faithful (G := []) (encode_faithful test Γ) (by simp) (by simpa [abstract] using h)

end Direct

end Silmaril.Logic.Smt.DPLLT.Clausification
