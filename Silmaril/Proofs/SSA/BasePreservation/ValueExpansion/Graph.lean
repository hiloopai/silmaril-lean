module

public import Silmaril.Proofs.SSA.BasePreservation.ValueExpansion.Arguments
import Silmaril.SSA.RuleCorrespondence.Control

/-! Reverse substitution at an embedded region. It suffices that
evaluating the arguments recovers the formal environment on enabled inputs. -/

public section

namespace SSA.BasePreservation.ValueExpansion.Proofs
open Ref Nom SSA.Std BaseStructure Escape Conservativity.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l : sig.LTy}
  {L : LTyR (model N) Γ l} {m : Mode} {P : Assn (model N) Γ} {ε : Fx} {A B : sig.Ty}

theorem graph {u : Reg sig Δ l} {ι : Subst Δ Γ} (σ : Subst Γ Δ) {Q : Assn (model N) Δ}
    (d : Proven (.reg m L ((embed (model N) u).subst ι) P ε))
    (hp : Q.Entails (P.substS σ))
    (hg : ∀ δ, (Q.sat δ).Nonempty → (model N).substEnv ι ((model N).substEnv σ δ) = δ) :
    Proven (.reg m (L.substS σ) (embed (model N) u) Q ε) := by
  have h := AddressTest.point_reg d hp (by
    intro δ hd
    have sub := supp_substEnv ι ((model N).substEnv σ δ)
    rwa [hg δ hd] at sub)
  rw [subst_subst] at h
  have a : Agree Q (ι.comp σ) (Subst.id Δ) := by
    intro δ hd
    rw [Model.substEnv_comp, Model.substEnv_id, hg δ hd]
  simpa only [RuleCorrespondence.subst_identity] using (arguments a h).1

theorem one {u : Reg sig (A :: Γ) l} {v : Tm sig .pure Γ A}
    (d : Proven (.reg m L ((embed (model N) u).subst₁ v) P ε)) :
    Proven (.reg m L.wk (embed (model N) u) (P.wk.and (Assn.eqTop v)) ε) := by
  rw [LTyR.wk_eq_ren, ← LTyR.substS_ofRen]
  refine graph _ d ?_ ?_
  · rw [Assn.substS_ofRen, ← Assn.wk_eq_ren]
    exact fun _ _ a => a.1
  · rintro ⟨γ, x⟩ ⟨_, _, hx⟩
    change x = (model N).val v γ at hx
    rw [Model.substEnv_ofRen, Model.renEnv_wk, Model.substEnv_cons, Model.substEnv_id, hx]

theorem two {u : Reg sig (B :: A :: Γ) l} {v : Tm sig .pure Γ A} {w : Tm sig .pure Γ B}
    (d : Proven (.reg m L ((embed (model N) u).subst₂ v w) P ε)) :
    Proven (.reg m L.wk.wk (embed (model N) u) (P.wk.wk.and (Assn.pairTop (.pair v w))) ε) := by
  rw [LTyR.wk_eq_ren, ← LTyR.substS_ofRen, LTyR.wk_eq_ren, ← LTyR.substS_ofRen, subst_type_comp]
  refine graph _ d ?_ ?_
  · rw [← Assn.substS_substS, Assn.substS_ofRen, Assn.substS_ofRen, ← Assn.wk_eq_ren, ← Assn.wk_eq_ren]
    exact fun _ _ a => a.1
  · rintro ⟨⟨γ, x⟩, y⟩ ⟨_, _, hx⟩
    change (model N).val (.pair v w) γ = (x, y) at hx
    simp only [Model.val, Prod.mk.injEq] at hx
    rw [Model.substEnv_comp, Model.substEnv_ofRen, Model.substEnv_ofRen, Model.renEnv_wk, Model.renEnv_wk,
      Model.substEnv_cons, Model.substEnv_cons, Model.substEnv_id, hx.1, hx.2]

end SSA.BasePreservation.ValueExpansion.Proofs
