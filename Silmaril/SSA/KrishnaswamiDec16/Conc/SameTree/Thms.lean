module

public import Silmaril.SSA.Krishnaswami.Conc.SameTree.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Conc.Subst.Thms
import Silmaril.Proofs.SSA.KrishnaswamiDec16.Conc.SameTree

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Conc/SameTree.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

@[expose] public section

namespace SSA

open Nom

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : ModelD16 𝔸 S W} {T : ThrModelD16 I} {Γ : Ctx S} {l k k' : S.LTy}

namespace CTmD16

/-! ### β and η of label terms (4.5) -/

/-- &-β₁: `fst ⟨t, s⟩ = t`. -/
theorem den_fst_pair (t : CTmD16 T Γ l (.lab k)) (s : CTmD16 T Γ l (.lab k')) (γ : I.env Γ) :
    (CTmD16.fst (.pair t s)).den γ = t.den γ := rfl

/-- &-β₂: `snd ⟨t, s⟩ = s`. -/
theorem den_snd_pair (t : CTmD16 T Γ l (.lab k)) (s : CTmD16 T Γ l (.lab k')) (γ : I.env Γ) :
    (CTmD16.snd (.pair t s)).den γ = s.den γ := rfl

/-- &-η: `⟨fst t, snd t⟩ = t`. -/
theorem den_pair_eta (t : CTmD16 T Γ l (.lab (.prod k k'))) (γ : I.env Γ) :
    (CTmD16.pair (.fst t) (.snd t)).den γ = t.den γ := by
  funext e
  cases e <;> rfl

/-- ⊤-η: `t = ⟨⟩` at `⊤`; any two label terms at `⊤` have the same trees. -/
theorem den_top_eta (t t' : CTmD16 T Γ l (.lab .top)) (γ : I.env Γ) : t.den γ = t'.den γ := by
  funext e
  exact e.elim

/-- ⇒-η: `λx. t(x) = t`, for `x` not free in `t`. -/
theorem den_lam_eta {A : S.Ty} (t : CTmD16 T Γ l (.lab (.arr A))) (γ : I.env Γ) :
    (CTmD16.lam (.app t.wk (.var .z))).den γ = t.den γ :=
  proof_den_lam_eta t γ

/-- stoup-β: `let k' = t; u = u[t/k']`, for `u` a label term or a region. -/
theorem den_slet_beta {P : S.CTy} (t : CTmD16 T Γ l (.lab k)) (u : CTmD16 T Γ k P) (γ : I.env Γ) :
    (CTmD16.slet t u).den γ = (u.ssubst t).den γ := (den_ssubst u t γ).symm

/-! ### β and η of regions (4.5) -/

/-- ⇒-β: `(λx. r)(v) = r[v/x]`. -/
theorem den_app_lam {A : S.Ty} (r : CTmD16 T (A :: Γ) l .reg) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (CTmD16.app (.lam r) v).den γ = (r.subst₁ v).den γ := (den_subst₁ r v γ).symm

/-- let-β: `let x = v; r = r[v/x]`. -/
theorem den_let_beta {A : S.Ty} (r : CTmD16 T (A :: Γ) l .reg) (v : Tm S .pure Γ A) (γ : I.env Γ) :
    (CTmD16.let_ v r).den γ = (r.subst₁ v).den γ := (den_subst₁ r v γ).symm

/-- ×-β: `let (x, y) = (v₁, v₂); r = r[v₁/x, v₂/y]`. -/
theorem den_pair_beta {A B : S.Ty} (r : CTmD16 T (B :: A :: Γ) l .reg) (v : Tm S .pure Γ A)
    (w : Tm S .pure Γ B) (γ : I.env Γ) :
    (CTmD16.letpair (.pair v w) r).den γ = (r.subst₂ v w).den γ := by
  rw [den_subst₂]
  simp only [den, ModelD16.val]

/-- ×-η: `let (x, y) = v; r[(x, y)/z] = r[v/z]`. -/
theorem den_letpair_eta {A B : S.Ty} (r : CTmD16 T (.prod A B :: Γ) l .reg)
    (v : Tm S .pure Γ (.prod A B)) (γ : I.env Γ) :
    (CTmD16.letpair v (r.subst Subst.pair)).den γ = (r.subst₁ v).den γ :=
  proof_den_letpair_eta r v γ

/-- +-βl: `case (ιl v) {ιl x. r₁; ιr y. r₂} = r₁[v/x]`. -/
theorem den_case_inl {A B : S.Ty} (v : Tm S .pure Γ A) (r₁ : CTmD16 T (A :: Γ) l .reg)
    (r₂ : CTmD16 T (B :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.case (.inl v) r₁ r₂).den γ = (r₁.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den, ModelD16.val]

/-- +-βr: `case (ιr v) {ιl x. r₁; ιr y. r₂} = r₂[v/y]`. -/
theorem den_case_inr {A B : S.Ty} (v : Tm S .pure Γ B) (r₁ : CTmD16 T (A :: Γ) l .reg)
    (r₂ : CTmD16 T (B :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.case (.inr v) r₁ r₂).den γ = (r₂.subst₁ v).den γ := by
  rw [den_subst₁]
  simp only [den, ModelD16.val]

/-- +-η: `case v {ιl x. r[ιl x/z]; ιr y. r[ιr y/z]} = r[v/z]`. -/
theorem den_case_eta {A B : S.Ty} (v : Tm S .pure Γ (.sum A B))
    (r : CTmD16 T (.sum A B :: Γ) l .reg) (γ : I.env Γ) :
    (CTmD16.case v (r.substTop (.inl (.var .z))) (r.substTop (.inr (.var .z)))).den γ =
      (r.subst₁ v).den γ :=
  proof_den_case_eta v r γ

/-- 0-η: in a context with a value of type `0`, any two terms of one shape have the same trees:
there is no environment. -/
theorem den_zero_eta {P : S.CTy} (u : Tm S .pure Γ .zero) (r r' : CTmD16 T Γ l P) (γ : I.env Γ) :
    r.den γ = r'.den γ := (I.val u γ).elim

/-- rewrite: `r[v/z] = r[w/z]` at each environment at which `v` and `w` have one value.  The
premise `Γ ; P ⊢ v = w` of the rule gives that at each environment at which `P` has a part. -/
theorem den_rewrite {P : S.CTy} {A : S.Ty} (r : CTmD16 T (A :: Γ) l P) {v w : Tm S .pure Γ A}
    {γ : I.env Γ} (h : I.val v γ = I.val w γ) : (r.subst₁ v).den γ = (r.subst₁ w).den γ := by
  rw [den_subst₁, den_subst₁, h]

/-! ### Fix (4.6) -/

/-- fix-β: `fix s (k'. t) = t[⟨s, fix s (k'. t)⟩/k']`. -/
theorem den_fix_beta (s : CTmD16 T Γ l (.lab k)) (t : CTmD16 T Γ (.prod k k') (.lab k'))
    (γ : I.env Γ) : (CTmD16.fix s t).den γ = (t.ssubst (.pair s (.fix s t))).den γ :=
  proof_den_fix_beta s t γ

/-- fix-nat: `fix (u[s/k₀]) (k'. t) = fix s (k'. t[⟨u[fst k'/k₀], snd k'⟩/k'])`. -/
theorem den_fix_nat {m : S.LTy} (s : CTmD16 T Γ l (.lab k')) (u : CTmD16 T Γ k' (.lab k))
    (t : CTmD16 T Γ (.prod k m) (.lab m)) (γ : I.env Γ) :
    (CTmD16.fix (u.ssubst s) t).den γ =
      (CTmD16.fix s (t.ssubst (.pair (u.ssubst (.fst .stoup)) (.snd .stoup)))).den γ :=
  proof_den_fix_nat s u t γ

/-- fix-diag: `fix s (k₁. fix k₁ (k₂. t)) = fix s (k'. t[⟨k', snd k'⟩/k₂])`. -/
theorem den_fix_diag {m : S.LTy} (s : CTmD16 T Γ l (.lab k))
    (t : CTmD16 T Γ (.prod (.prod k m) m) (.lab m)) (γ : I.env Γ) :
    (CTmD16.fix s (.fix .stoup t)).den γ =
      (CTmD16.fix s (t.ssubst (.pair .stoup (.snd .stoup)))).den γ :=
  proof_den_fix_diag s t γ

/-! ### The laws of the monad, as equations of terms

Not rules of the notes: each is derivable from stoup-β.  Sequencing `c ; x. r` is
`let k₀ = λx. r; c` (equations.md 4.0), so these are the unit laws and the associativity of `;`. -/

/-- `let k' = t; k' = t`. -/
theorem den_stoup_slet (t : CTmD16 T Γ l (.lab k)) (γ : I.env Γ) :
    (CTmD16.slet t .stoup).den γ = t.den γ := den_slet_beta t .stoup γ

/-- `let k' = k; u = u`. -/
theorem den_slet_stoup : {P : S.CTy} → (u : CTmD16 T Γ l P) → (γ : I.env Γ) →
    (CTmD16.slet .stoup u).den γ = u.den γ :=
  @proof_den_slet_stoup 𝔸 _ _ S W _ I T Γ l

/-- `let k' = t; (let k'' = s; u) = let k'' = (let k' = t; s); u`. -/
theorem den_slet_assoc : {P : S.CTy} → (t : CTmD16 T Γ l (.lab k)) → (s : CTmD16 T Γ k (.lab k')) →
    (u : CTmD16 T Γ k' P) → (γ : I.env Γ) →
    (CTmD16.slet t (.slet s u)).den γ = (CTmD16.slet (.slet t s) u).den γ :=
  @proof_den_slet_assoc 𝔸 _ _ S W _ I T Γ l k k'

end CTmD16

end Ref

end SSA
