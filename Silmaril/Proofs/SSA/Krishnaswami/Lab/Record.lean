module

public import Silmaril.SSA.Krishnaswami.Lab.Record.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Lab/Record.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

namespace SSA

variable {S : Sig}

namespace LEqv

open LTm

variable {Γ : Ctx S} {L : S.LTy}

theorem proof_rcd_ext : (K : Ctx S) → {t t' : Lbl S Γ L (lty K)} →
    (∀ ⦃A : S.Ty⦄ (x : Var K A), LEqv (proj x t) (proj x t')) → LEqv t t'
  | [], t, t', _ => (LEqv.top_eta t).trans (LEqv.top_eta t').symm
  | _ :: K, t, t', h =>
      (LEqv.pair_eta t).symm.trans
        ((LEqv.pair_congr (proof_rcd_ext K fun _ x => h (.s x)) (h .z)).trans (LEqv.pair_eta t'))

theorem proof_proj_cat_appL {K : Ctx S} : {N : Ctx S} → {A : S.Ty} → (x : Var N A) →
    (s : Lbl S Γ L (lty K)) → (t : Lbl S Γ L (lty N)) →
    LEqv (proj x.appL (cat N s t)) (proj x t)
  | _, _, .z, _, _ => .snd_pair _ _
  | _, _, .s x, s, t => (proj_congr x.appL (.fst_pair _ _)).trans (proof_proj_cat_appL x s (fst t))

theorem proof_proj_cat_appR {K : Ctx S} {A : S.Ty} : (N : Ctx S) → (x : Var K A) →
    (s : Lbl S Γ L (lty K)) → (t : Lbl S Γ L (lty N)) →
    LEqv (proj (Var.appR N x) (cat N s t)) (proj x s)
  | [], _, _, _ => .refl _
  | _ :: N, x, s, t =>
      (proj_congr (Var.appR N x) (.fst_pair _ _)).trans (proof_proj_cat_appR N x s (fst t))

theorem proof_eq_cat {K : Ctx S} (N : Ctx S) {u : Lbl S Γ L (lty (N ++ K))} {s : Lbl S Γ L (lty K)}
    {t : Lbl S Γ L (lty N)}
    (hl : ∀ ⦃A : S.Ty⦄ (x : Var N A), LEqv (proj x.appL u) (proj x t))
    (hr : ∀ ⦃A : S.Ty⦄ (x : Var K A), LEqv (proj (Var.appR N x) u) (proj x s)) :
    LEqv u (cat N s t) :=
  proof_rcd_ext (N ++ K) fun _ x =>
    Var.appCases N (motive := fun x => LEqv (proj x u) (proj x (cat N s t)))
      (fun x => (hl x).trans (proof_proj_cat_appL x s t).symm)
      (fun x => (hr x).trans (proof_proj_cat_appR N x s t).symm) x

end LEqv

end SSA
