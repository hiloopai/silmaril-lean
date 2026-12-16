module

public import Silmaril.SSA.Refinement.ThreadAxioms.Defs
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.EqPoolGoals.Thms
public import Silmaril.SSA.KrishnaswamiBridge.Thread.PoolStuck.Thms
import Silmaril.SSA.Refinement.OpenLock.Correspondence.Thms

/-! Recover the typed SC observations for Neel Krishnaswami’s regions.
See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref
open SC Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref.ThreadAxioms

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation}
  {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

namespace Proofs

variable {P : CAssn T Γ} {x y : CTm T Γ ξ l .reg} {L : LTyR T.parts Γ l}

/-- A full lock in the precondition suffices even with an arbitrary frame. -/
theorem guard_of_full (v w : Tm S .pure ξ.ctx (.base T.lck)) (R : FmlIn T Γ)
    (h : P.Entails ((lockA 1 one_pos (le_refl 1) v.lg R).star .top)) :
    SwapGuard (ξ := ξ) v w P := by
  intro γ q hq
  obtain ⟨lk, f, hlk, _, join⟩ := h γ hq
  have whole := join_comm join.1
  rw [hlk.1] at whole
  exact .inr ⟨f.1, R.at γ, .inl whole⟩

/-- Under the original validity premises recover the original pool
equation and joint-deadlock inclusion in both directions. -/
theorem typed (h : OnDomain x y P) (hx : CValidReg L x P) (hy : CValidReg L y P) :
    SC.PoolEqAt x y P ∧
    ∀ γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      Pool.ShowsStuckS I.Mt T.sem (fun _ => ∅) D (x.den γ) (y.den γ) q.1 ∧
      Pool.ShowsStuckS I.Mt T.sem (fun _ => ∅) D (y.den γ) (x.den γ) q.1 := by
  constructor <;> intro γ q hq D hD hp
  all_goals
    have e := h γ q hq D hD hp (Refinement.NoFault.Domain.of_safe (safeD_univ (hx γ q hq D hD hp)))
      (Refinement.NoFault.Domain.of_safe (safeD_univ (hy γ q hq D hD hp)))
  · exact ⟨e.1.shows, e.2.shows⟩
  · exact ⟨(Refinement.OpenLock.Correspondence.on_iff.mp e.1).2.2.2,
      (Refinement.OpenLock.Correspondence.on_iff.mp e.2).2.2.2⟩

end Proofs

end Ref.ThreadAxioms

end SSA.Interpreted
