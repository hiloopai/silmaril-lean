module

public import Silmaril.SSA.SpawnLaws.Image.Thms

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref SepAlg Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}
  {Sg : Specs I} {𝓔 : EffAlg I} {m : Mode} {L : LTyR I Γ l}

variable {A B : S.Ty} {P P₁ P₂ F : Assn I Γ} {Q₁ : Assn I (A :: Γ)} {Q₂ : Assn I (B :: Γ)}
  {e e₁ e₂ : 𝓔.E Γ}

-- Frame the first region and put the continuation effect on its exit.
theorem derive_then {a : RTm I Γ (.arr A) .reg} {b : RTm I (A :: Γ) l .reg}
    {e' : 𝓔.E (A :: Γ)} (h : (𝓔.fx e').le (𝓔.fx e₂))
    (ha : Der Sg 𝓔 (.reg m (.arr A Q₁ Fx.one) a P e₁))
    (hb : Der Sg 𝓔 (.reg m L.wk b (Q₁.star F.wk) e')) :
    Der Sg 𝓔 (.reg m L (.slet (.lam b) a) (P.star F) (𝓔.seq e₁ e₂)) := by
  refine Der.sletReg (Der.lam hb) (Der.narrowReg (Der.thenReg (Der.frameReg ha F) e₂) ?_)
  exact .arr (fun _ _ hh => hh) (h.trans (Fx.both_le_right _ _))

theorem derive_spawn_image {a : RTm I Γ (.arr .unit) .reg} {b : RTm I Γ l .reg}
    (ha : Der Sg 𝓔 (.reg m (.arr .unit .emp Fx.one) a P e₁))
    (hb : Der Sg 𝓔 (.reg m (L.wk (A := .unit)) b.wk F.wk (𝓔.wk e₂))) :
    Der Sg 𝓔 (.reg m L (.slet (.lam b.wk) a) (P.star F) (𝓔.seq e₁ e₂)) := by
  apply derive_then (𝓔.fx_wk e₂) ha (Der.conseq hb ?_)
  rintro _ _ ⟨_, h, rfl, hh, j⟩
  exact join_func (join_comm (join_emp h)) j ▸ hh

theorem derive_ordered {a : RTm I Γ (.arr A) .reg} {b : RTm I Γ (.arr B) .reg}
    {k : RTm I (B :: A :: Γ) l .reg}
    (wk : (𝓔.fx (𝓔.seq (𝓔.wk (A := A) e₂) (𝓔.wk e))).le (𝓔.fx (𝓔.seq e₂ e)))
    (ha : Der Sg 𝓔 (.reg m (.arr A Q₁ Fx.one) a P₁ e₁))
    (hb : Der Sg 𝓔 (.reg m (.arr B (Q₂.ren Ren.wk.lift) Fx.one)
      (b.wk (A := A)) P₂.wk (𝓔.wk e₂)))
    (hk : Der Sg 𝓔 (.reg m L.wk.wk k ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk)
      (𝓔.wk (𝓔.wk e)))) :
    Der Sg 𝓔 (.reg m L (ordered a b k) ((P₁.star P₂).star F) (𝓔.seq e₁ (𝓔.seq e₂ e))) := by
  have h₁ : ((Q₂.ren Ren.wk.lift).star (Q₁.star F.wk).wk).Entails
      ((Q₁.wk.star (Q₂.ren Ren.wk.lift)).star F.wk.wk) := by
    rintro _ _ ⟨v, _, hv, ⟨u, f, hu, hf, j⟩, j'⟩
    obtain ⟨vu, jvu, jf⟩ := join_assoc' j' j
    exact ⟨vu, f, ⟨u, v, hu, hv, join_comm jvu⟩, hf, jf⟩
  have h₂ : (Q₁.star (P₂.star F).wk).Entails (P₂.wk.star (Q₁.star F.wk)) := by
    rintro _ _ ⟨u, _, hu, ⟨v, f, hv, hf, j⟩, j'⟩
    obtain ⟨uv, juv, jf⟩ := join_assoc' j' j
    obtain ⟨uf, juf, jv⟩ := join_assoc (join_comm juv) jf
    exact ⟨v, uf, hv, ⟨u, f, hu, hf, juf⟩, jv⟩
  have inner := derive_then (L := L.wk) (𝓔.fx_wk (𝓔.wk e)) hb (Der.conseq hk h₁)
  apply Der.conseq (derive_then wk ha (Der.conseq inner h₂))
  rintro _ _ ⟨_, f, ⟨u, v, hu, hv, j⟩, hf, j'⟩
  obtain ⟨vf, jv, ju⟩ := join_assoc j j'
  exact ⟨u, vf, hu, ⟨v, f, hv, hf, jv⟩, ju⟩

end Silmaril.SSA.SpawnLaws.Proofs
