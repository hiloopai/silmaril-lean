module

public import Silmaril.SSA.SSAOrdinary.Paper.Defs
import Silmaril.Proofs.SSA.SSAOrdinary.Atomic
import Silmaril.Proofs.SSA.SSAOrdinary.Normalize

/-! # ANF and strict typing for Ghalayini and Krishnaswami's algorithms -/

public section

namespace SSA.Ord.Paper

variable {S : Sig} {Γ Δ L N : Ctx S} {ε : Eff} {A : S.Ty}

/-- Equation 20 gives priority to a single binding for an atomic operand. -/
theorem anfLet_atomic (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) (h : atomic a) :
    anfLet a r = .let_ a r := by
  rw [anfLet, Proofs.name_atom _ _ _ h, Tm.ren_id]

/-- Lemma 4.4 applies even when the continuation is outside ANF. -/
theorem anfLet_eqv (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) :
    Rgn.Eqv (anfLet a r) (.let_ a r) :=
  Proofs.anfLet_eqv a r

theorem anfLet_normal (a : Tm S ε Γ A) (r : Rgn S (A :: Γ) L) (h : Normal r) :
    Normal (anfLet a r) :=
  Proofs.name_normal a _ r h

theorem anf_normal (r : Rgn S Γ L) : Normal (anf r) :=
  Proofs.anf_normal r

theorem anf_eqv (r : Rgn S Γ L) : Rgn.Eqv (anf r) r :=
  Proofs.anf_eqv r

theorem anf_port (r : Rgn S Γ L) : Rgn.Eqv (anf r) r.ANF.rgn :=
  (anf_eqv r).trans r.ANF_eqv.symm

end SSA.Ord.Paper
