module

public import Silmaril.SSA.BaseInsertion.Signature.RecordTests.Defs
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Sound
import Silmaril.Proofs.SSA.BaseInsertion.Signature.Watch

/-!
# Reindex a redirect without exposing a new name

Use the support-preserving substitution theorem and the redirection
invariant of the full extensions of Krishnaswami's base rules.
-/

public section

namespace SSA.BaseInsertion.Signature.RecordTests.Proofs

open Ref Nom SepAlg BaseStructure

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {L : LTyR (model N) Γ l} {M R : LTyR (model N) Γ k} {t u : RTm (model N) Γ l (.lab k)}
  {γ : (model N).env Γ} {x : (model N).lab k} {p f w : Heap N} {a : N}

private theorem redirect_at (t : RTm (model N) Γ l (.lab k))
    (σ : Subst Γ Δ) (v : Var Δ loc) (δ : (model N).env Δ) :
    (external t).den ((model N).substEnv σ δ, (model N).var v δ) = (redirect v (t.subst σ)).den δ := by
  let τ := σ.cons (.var v)
  have h : (external t).subst τ = redirect v (t.subst σ) := by
    rw [external, Signature.Proofs.redirect_subst _ _ v τ rfl, wk_eq_subst, subst_subst]
    congr 2
    funext C y
    exact Tm.up_pure _
  rw [← h, RTm.den_subst, show τ = σ.cons (.var v) from rfl, Model.substEnv_cons, Model.val_var]

theorem exposed_match (d : Der (specs N) (effects N) (.eqLab L t u M))
    (e : Exposed γ a) (hp : p ∈ M.at γ x) (j : Join p f w) : Matches t u γ x w a := by
  obtain ⟨Δ, σ, δ, v, hs, rfl, rfl⟩ := e
  have h := der_subst (Signature.Proofs.effectSubst N) d σ hs
  have eq := Signature.Proofs.red_sound (Signature.Proofs.ofHeap (Signature.Proofs.ofDer h)) v
  have hd : p ∈ (M.substS σ).at δ x := by
    rw [LTyR.substS, LTyR.at_map]
    exact hp
  unfold Matches
  rw [redirect_at, redirect_at]
  exact eq.2.2 δ x p hd f w j

theorem exposed_meet (d : Der (specs N) (effects N) (.eqLab L t u M))
    (d' : Der (specs N) (effects N) (.eqLab L t u R))
    (e : Exposed γ a) (hp : p ∈ (M.meet R).at γ x) (j : Join p f w) : Matches t u γ x w a := by
  rw [LTyR.at_meet] at hp
  exact hp.elim (fun h => exposed_match d e h j) (fun h => exposed_match d' e h j)

theorem lift_exposed {A : sig.Ty} (e : Exposed γ a) (y : (model N).ty A) :
    Exposed (Γ := A :: Γ) (γ, y) a := by
  obtain ⟨Δ, σ, δ, v, hs, rfl, rfl⟩ := e
  refine ⟨A :: Δ, σ.lift, (δ, y), .s v, ?_, Model.substEnv_lift .., ?_⟩
  · rintro ⟨z, b⟩
    rw [Model.substEnv_lift, supp_prod, supp_prod, hs]
  · simp only [Model.var]

theorem exposed_ex {A : sig.Ty} {B : LTyR (model N) (A :: Γ) k}
    (d : Der (specs N) (effects N) (.eqLab L.wk t.wk u.wk B))
    (e : Exposed γ a) (hp : p ∈ B.ex.at γ x) (j : Join p f w) : Matches t u γ x w a := by
  rw [LTyR.at_ex] at hp
  obtain ⟨y, hy⟩ := hp
  have h := exposed_match d (lift_exposed e y) hy j
  obtain ⟨Δ, σ, δ, v, hs, rfl, rfl⟩ := e
  have same (r : RTm (model N) Γ l (.lab k)) :
      (external r.wk).den (((model N).substEnv σ δ, y), (model N).var v δ) =
        (external r).den ((model N).substEnv σ δ, (model N).var v δ) := by
    have he := redirect_at (r.wk (A := A)) σ.lift (.s v) (δ, y)
    rw [subst_wk, Signature.Proofs.redirect_wk, RTm.den_wk, ← redirect_at, Model.substEnv_lift] at he
    simpa only [Model.var] using he
  unfold Matches at *
  rwa [same, same] at h

end SSA.BaseInsertion.Signature.RecordTests.Proofs
