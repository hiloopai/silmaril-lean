module

public import Silmaril.SSA.SSASharing.Defs
import Silmaril.Proofs.SSA.SSASharing.Normalize

/-! # Correctness of the sharing variants of Neel Krishnaswami's SSA translations -/

public section

namespace SSA.Sharing

open SSA.Ord

variable {S : Sig} {Γ Δ K : Ctx S} {A : S.Ty} {ε : Eff}

/-- The join is Krishnaswami's nonrecursive singleton where-block. -/
theorem join_rgn (r : ARgn S (A :: Γ) K) (b : ARgn S Γ [A]) :
    (join r b).rgn = Rgn.sletWh [A] (Rgn.single r.rgn) b.rgn :=
  Proofs.join_rgn r b

/-- Correct with any continuation, renaming and effect. -/
theorem tr_bind (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : ARgn S (A :: Δ) K) :
    LEqv (bind a ρ r).rgn.tr (a.Cren ρ r.rgn.tr) :=
  Proofs.tr_bind a ρ r

/-- The sharing and copying ANF translations agree in lexical SSA. -/
theorem bind_eqv (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : ARgn S (A :: Δ) K) :
    Rgn.Eqv (bind a ρ r).rgn (ANFren a ρ r).rgn :=
  (tr_bind a ρ r).trans (tr_ANFren a ρ r).symm

/-- Normalization also respects recursive groups in existing regions. -/
theorem normalize_eqv (r : Rgn S Γ K) : Rgn.Eqv (normalize r).rgn r :=
  Proofs.normalize_eqv r

end SSA.Sharing
