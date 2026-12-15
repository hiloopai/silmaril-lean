module

public import Silmaril.SSA.Krishnaswami.Lab.Record.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Lab.Record

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Record.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

variable {S : Sig}

namespace LEqv

open LTm

variable {Γ : Ctx S} {L : S.LTy}

/-- (Rec)(2): records with equal components are equal. -/
theorem rcd_ext : (K : Ctx S) → {t t' : Lbl S Γ L (lty K)} →
    (∀ ⦃A : S.Ty⦄ (x : Var K A), LEqv (proj x t) (proj x t')) → LEqv t t' :=
  proof_rcd_ext

/-- (Rec)(2), second half: `t = ⟨π_ℓ(t)⟩_{ℓ ∈ K}`. -/
theorem rcd_proj (K : Ctx S) (t : Lbl S Γ L (lty K)) : LEqv (rcd K fun _ x => proj x t) t :=
  rcd_ext K fun _ x => proj_rcd x _

/-- A record is determined by its components. -/
theorem eq_rcd (K : Ctx S) {t : Lbl S Γ L (lty K)}
    {o : ∀ ⦃A : S.Ty⦄, Var K A → Lbl S Γ L (.arr A)}
    (h : ∀ ⦃A : S.Ty⦄ (x : Var K A), LEqv (proj x t) (o x)) : LEqv t (rcd K o) :=
  rcd_ext K fun _ x => (h x).trans (proj_rcd x o).symm

/-- (Rec)(3): `π_ℓ(t|_K) = π_ℓ(t)`. -/
theorem proj_rstr {K K' : Ctx S} {A : S.Ty} (ρ : Ren K K') (t : Lbl S Γ L (lty K'))
    (x : Var K A) : LEqv (proj x (rstr ρ t)) (proj (ρ x) t) :=
  proj_rcd x _

theorem rstr_congr {K K' : Ctx S} (ρ : Ren K K') {t t' : Lbl S Γ L (lty K')} (h : LEqv t t') :
    LEqv (rstr ρ t) (rstr ρ t') :=
  rcd_congr K fun _ x => proj_congr (ρ x) h

/-- Restriction along the identity. -/
theorem rstr_id (K : Ctx S) (t : Lbl S Γ L (lty K)) : LEqv (rstr (Ren.id K) t) t :=
  rcd_proj K t

theorem cat_congr {K : Ctx S} : (N : Ctx S) → {s s' : Lbl S Γ L (lty K)} →
    {t t' : Lbl S Γ L (lty N)} → LEqv s s' → LEqv t t' → LEqv (cat N s t) (cat N s' t')
  | [], _, _, _, _, hs, _ => hs
  | _ :: N, _, _, _, _, hs, ht =>
      .pair_congr (cat_congr N hs (.fst_congr ht)) (.snd_congr ht)

/-- (Rec)(3): the components of `s ⋆ t` at the labels of `t`. -/
theorem proj_cat_appL {K : Ctx S} : {N : Ctx S} → {A : S.Ty} → (x : Var N A) →
    (s : Lbl S Γ L (lty K)) → (t : Lbl S Γ L (lty N)) →
    LEqv (proj x.appL (cat N s t)) (proj x t) :=
  @proof_proj_cat_appL S Γ L K

/-- (Rec)(3): the components of `s ⋆ t` at the labels of `s`. -/
theorem proj_cat_appR {K : Ctx S} {A : S.Ty} : (N : Ctx S) → (x : Var K A) →
    (s : Lbl S Γ L (lty K)) → (t : Lbl S Γ L (lty N)) →
    LEqv (proj (Var.appR N x) (cat N s t)) (proj x s) :=
  proof_proj_cat_appR

/-- An `(K, N)`-record is determined by its components at the labels of `N` and of `K`. -/
theorem eq_cat {K : Ctx S} (N : Ctx S) {u : Lbl S Γ L (lty (N ++ K))} {s : Lbl S Γ L (lty K)}
    {t : Lbl S Γ L (lty N)}
    (hl : ∀ ⦃A : S.Ty⦄ (x : Var N A), LEqv (proj x.appL u) (proj x t))
    (hr : ∀ ⦃A : S.Ty⦄ (x : Var K A), LEqv (proj (Var.appR N x) u) (proj x s)) :
    LEqv u (cat N s t) :=
  proof_eq_cat N hl hr

end LEqv

end SSA
