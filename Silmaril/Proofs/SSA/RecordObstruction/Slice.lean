module

public import Silmaril.Proofs.SSA.RecordObstruction.Tag

/-! Substituting a definable witness keeps all original variables, so even
the support-sensitive replacement rule transports. -/

@[expose] public noncomputable section
namespace SSA.RecordObstruction.Proofs
open Ref Nom BaseStructure BaseRuleRepair
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Sg : Specs I} {E : EffAlg I} {Γ : Ctx S} {l k : S.LTy}
  {L : LTyR I Γ l} {A : S.Ty} {B : LTyR I (A :: Γ) k} {t u : RTm I Γ l (.lab k)}

abbrev slice (B : LTyR I (A :: Γ) k) (v : Tm S .pure Γ A) := B.substS ((Subst.id Γ).cons v)

theorem domain (v : Tm S .pure Γ A) (γ : I.env Γ) (x : I.lab k) :
    (slice B v).at γ x = B.at (γ, I.val v γ) x := by
  rw [slice, LTyR.substS, LTyR.at_map, Model.substEnv_cons, Model.substEnv_id]

theorem instantiate (g : EffectSubst E) (d : TypedEquation Sg E L.wk t.wk u.wk B)
    (v : Tm S .pure Γ A) : TypedEquation Sg E L t u (slice B v) := by
  let σ := (Subst.id Γ).cons v
  have h (δ : I.env Γ) : supp (𝔸 := 𝔸) (I.substEnv σ δ) = supp δ := by
    rw [show σ = (Subst.id Γ).cons v from rfl, Model.substEnv_cons, Model.substEnv_id, supp_cons_val]
  have hs : L.wk.substS σ = L := by rw [show σ = (Subst.id Γ).cons v from rfl, LTyR.substS_wk_cons, LTyR.substS_id]
  have ht : t.wk.subst σ = t := drop t v
  have hu : u.wk.subst σ = u := drop u v
  constructor
  · simpa only [subst, hs, ht, subst_set] using der_subst g d.left σ h
  · simpa only [subst, hs, hu, subst_set] using der_subst g d.right σ h
  · simpa only [subst, hs, ht, hu] using der_subst g d.equation σ h

theorem bit_domain (F : LTyR I (Bit :: Γ) k) (γ : I.env Γ) (x : I.lab k) :
    F.ex.at γ x = ((slice F yes).meet (slice F no)).at γ x := by
  rw [LTyR.at_ex, LTyR.at_meet, domain, domain]
  ext w
  constructor
  · rintro ⟨(a | b), h⟩
    · left; cases a; simpa only [yes, Model.val] using h
    · right; cases b; simpa only [no, Model.val] using h
  · rintro (h | h)
    · exact ⟨_, h⟩
    · exact ⟨_, h⟩

theorem ex_failure_requires_crossing {Z : S.Ty} {F : LTyR I (Z :: Γ) k} (g : EffectSubst E)
    (d : TypedEquation Sg E L.wk t.wk u.wk F)
    (f : ¬ Der Sg E (.eqLab L t u F.ex)) (a b : Tm S .pure Γ Z)
    (cover : ∀ γ x, F.ex.at γ x ⊆ F.at (γ, I.val a γ) x ∪ F.at (γ, I.val b γ) x) :
    ∃ γ x, Crosses (F.at (γ, I.val a γ) x) (F.at (γ, I.val b γ) x) := by
  by_contra hn
  have eq := separated g (instantiate g d a) (instantiate g d b) (by
    intro γ x h
    rw [domain, domain] at h
    exact hn ⟨γ, x, h⟩)
  exact f (down (by intro γ x; rw [LTyR.at_meet, domain, domain]; exact cover γ x) eq)

theorem failure_iff (g : EffectSubst E) :
    (∃ M N, TypedEquation Sg E L t u M ∧ TypedEquation Sg E L t u N ∧
      Separation Sg E L t u (M.meet N)) ↔
    (∃ F : LTyR I (Bit :: Γ) k, TypedEquation Sg E L.wk t.wk u.wk F ∧
      Separation Sg E L t u F.ex) := by
  constructor
  · rintro ⟨M, N, d, e, f⟩
    exact ⟨tagged M N, tagged_eq g d e, transfer hide f⟩
  · rintro ⟨F, d, f⟩
    exact ⟨_, _, instantiate g d yes, instantiate g d no, transfer (bit_domain F) f⟩

end SSA.RecordObstruction.Proofs
