module

public import Silmaril.Proofs.SSA.StandardResetLoop.Typing

/-! Congruence for the nonrecursive term formers.
Adapted from Neel Krishnaswami’s Ref/Equal and Silmaril’s StandardReset. -/

@[expose] public noncomputable section
namespace SSA.StandardResetLoop.Proofs
open StandardReset
open Ref Nom SepAlg Machine
open scoped Pointwise
variable {Γ : Ctx sig} {k k' l : sig.LTy}

def AR (r s : RTm I Γ l .reg) (P : Assn I Γ) := ∀ γ, Same (r.den γ) (s.den γ) (P.sat γ)
def AL (r s : RTm I Γ l (.lab k)) (M : LTyR I Γ k) :=
  ∀ γ x, Same (r.den γ x) (s.den γ x) (M.at γ x)

theorem AR.of_eq {r s : RTm I Γ l .reg} (h : ∀ γ, r.den γ = s.den γ) (P) : AR r s P :=
  fun γ => by rw [h]; exact same_refl _ _

theorem AL.of_eq {r s : RTm I Γ l (.lab k)} (h : ∀ γ, r.den γ = s.den γ) (M) : AL r s M :=
  fun γ _ => by rw [h]; exact same_refl _ _

theorem AL.pair {M₁ : LTyR I Γ k} {M₂ : LTyR I Γ k'} {t t' : RTm I Γ l (.lab k)}
    {s s' : RTm I Γ l (.lab k')} (ht : AL t t' M₁) (hs : AL s s' M₂) :
    AL (.pair t s) (.pair t' s') (.prod M₁ M₂) := fun γ e => by
  cases e with
  | inl e => exact ht γ e
  | inr e => exact hs γ e

theorem AR.app {A : sig.Ty} {P : Assn I (A :: Γ)} {φ : Fx}
    {t t' : RTm I Γ l (.lab (.arr A))}
    {v v' : Tm sig .pure Γ A} (h : AL t t' (.arr A P φ)) (hv : I.ValEq v v') :
    AR (.app t v) (.app t' v') (P.subst v) := fun γ => by
  show Same (t.den γ (I.val v γ)) (t'.den γ (I.val v' γ)) (P.sat (γ, I.val v γ))
  rw [← hv γ]
  exact h γ _

theorem AR.let_ {A : sig.Ty} {P : Assn I Γ} {v v' : Tm sig .pure Γ A}
    {r r' : RTm I (A :: Γ) l .reg} (hv : I.ValEq v v')
    (h : AR r r' (P.wk.and (Assn.eqTop v))) :
    AR (.let_ v r) (.let_ v' r') P := fun γ => by
  show Same (r.den (γ, I.val v γ)) (r'.den (γ, I.val v' γ)) (P.sat γ)
  rw [← hv γ]
  exact (h (γ, I.val v γ)).mono fun w hw => ⟨hw, rfl⟩

theorem AR.letpair {A B : sig.Ty} {P : Assn I Γ} {v v' : Tm sig .pure Γ (.prod A B)}
    {r r' : RTm I (B :: A :: Γ) l .reg} (hv : I.ValEq v v')
    (h : AR r r' (P.wk.wk.and (Assn.pairTop v))) :
    AR (.letpair v r) (.letpair v' r') P := fun γ => by
  show Same (r.den ((γ, (I.val v γ).1), (I.val v γ).2))
    (r'.den ((γ, (I.val v' γ).1), (I.val v' γ).2)) (P.sat γ)
  rw [← hv γ]
  exact (h ((γ, (I.val v γ).1), (I.val v γ).2)).mono fun w hw => ⟨hw, rfl⟩

theorem AR.case {A B : sig.Ty} {P : Assn I Γ} {v v' : Tm sig .pure Γ (.sum A B)}
    {r₁ r₁' : RTm I (A :: Γ) l .reg} {r₂ r₂' : RTm I (B :: Γ) l .reg} (hv : I.ValEq v v')
    (h₁ : AR r₁ r₁' (P.wk.and (Assn.inlTop v)))
    (h₂ : AR r₂ r₂' (P.wk.and (Assn.inrTop v))) :
    AR (.case v r₁ r₂) (.case v' r₁' r₂') P := fun γ => by
  simp only [RTm.den]
  rw [← hv γ]
  cases hval : I.val v γ with
  | inl a => exact (h₁ (γ, a)).mono fun w hw => ⟨hw, hval⟩
  | inr b => exact (h₂ (γ, b)).mono fun w hw => ⟨hw, hval⟩

theorem AL.slet {M : LTyR I Γ k} {K : LTyR I Γ k'}
    {t t' : RTm I Γ l (.lab k)} {s s' : RTm I Γ k (.lab k')} (hs : TypLab M s K)
    (htt : AL t t' M) (hss : AL s s' K) :
    AL (.slet t s) (.slet t' s') K := fun γ e =>
  agree_bind
    ((s.funSupports_den γ).apply e) (t.funSupports_den γ)
    (t'.funSupports_den γ) (M.supports_post γ) (hs γ e) (hss γ e) fun x => htt γ x

theorem AR.slet {M : LTyR I Γ k} {P : Assn I Γ}
    {t t' : RTm I Γ l (.lab k)} {r r' : RTm I Γ k .reg} (hr : TypReg M r P)
    (htt : AL t t' M) (hrr : AR r r' P) :
    AR (.slet t r) (.slet t' r') P := fun γ =>
  agree_bind
    (r.supports_den γ) (t.funSupports_den γ)
    (t'.funSupports_den γ) (M.supports_post γ) (hr γ) (hrr γ) fun x => htt γ x

theorem agree_step {A : sig.Ty} {X : Type} [Nominal ℕ X] {c : I.T X}
    {r r' : RTm I (A :: Γ) l .reg} {P' : Assn I (A :: Γ)} (γ : I.env Γ) (j : X → I.ty A)
    (hj : ∀ (π : FinPerm ℕ) x, j (π • x) = π • j x)
    (hc : Supports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) c) {Pre : Set W}
    (hT : I.M.Triple c Pre {q | q.2 ∈ P'.sat (γ, j q.1)}) (hr : AR r r' P') :
    Same (Tree.bind c fun x => r.den (γ, j x)) (Tree.bind c fun x => r'.den (γ, j x))
      Pre :=
  agree_bind
    hc (funSupports_cont r γ j hj) (funSupports_cont r' γ j hj) (supports_postOf P' γ j hj)
    hT (same_refl _ _) fun x => hr (γ, j x)

theorem AR.exhale {A : sig.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r r' : RTm I (A :: Γ) l .reg} (e : Tm sig .pure Γ A) (hdet : ∀ γ, (P.fam γ).Determinate)
    (hr : AR r r' (F.wk.and (Assn.eqTop e))) :
    AR (.exhale A P r) (.exhale A P r') ((P.subst e).star F) := fun γ =>
  agree_step (P' := F.wk.and (Assn.eqTop e)) γ id (fun _ _ => rfl)
    (supports_exhale P γ)
    (triple_exhale (M₀ := I.mach) w1 (hdet γ) (I.val e γ) (F.supports γ)).1 hr

theorem AR.observe {A : sig.Ty} {P : Assn I (A :: Γ)} {F : Assn I Γ}
    {r r' : RTm I (A :: Γ) l .reg} (e : Tm sig .pure Γ A) (hfun : ∀ γ, (P.fam γ).Functional)
    (hr : AR r r' (((P.subst e).star F).wk.and (Assn.eqTop e))) :
    AR (.observe A P r) (.observe A P r') ((P.subst e).star F) := fun γ => by
  have hPe : ((P.subst e).star F).sat γ ⊆ SepAlg.star ((P.fam γ).sat (I.val e γ)) Set.univ :=
    fun w ⟨h, f, hh, _, hj⟩ => ⟨h, f, hh, trivial, hj⟩
  exact agree_step (P' := ((P.subst e).star F).wk.and (Assn.eqTop e)) γ id
    (fun _ _ => rfl) (supports_observe P γ)
    (triple_observe (M₀ := I.mach) w1 (hfun γ) (I.val e γ) (((P.subst e).star F).supports γ)
      hPe).1 hr

theorem AR.new {P : Assn I Γ} {r r' : RTm I (.base I.loc :: Γ) l .reg}
    (hr : AR r r' (P.wk.and Assn.fresh)) : AR (.new r) (.new r') P := fun γ => by
  let j : ℕ → I.ty (.base I.loc) := fun x => I.ofName x
  have hj : ∀ (π : FinPerm ℕ) (x : ℕ), j (π • x) = π • j x := I.ofName_smul
  have hc : Supports (↑(supp (𝔸 := ℕ) γ) : Set ℕ) I.new := fun π _ => I.smul_new π
  have hT : I.M.Triple I.new (P.sat γ)
      {q | q.2 ∈ (P.wk.and (Assn.fresh (A := .base I.loc))).sat (γ, j q.1)} :=
    triple_new_fresh (I := I) equivariant P γ
  exact agree_step (X := ℕ) (c := I.new) (P' := P.wk.and Assn.fresh) γ j hj hc hT hr


theorem AR.op {f : sig.EOp} {v v' : Tm sig .pure Γ (sig.esrc f)} (e : Tm sig .pure Γ (sg.sp f).G)
    {F : Assn I Γ} {r r' : RTm I (sig.etrg f :: Γ) l .reg} (hv : I.ValEq v v')
    (hr : AR r r' (((sg.sp f).postAt v e).star F.wk)) :
    AR (.op f v r) (.op f v' r') (((sg.sp f).preAt v e).star F) := fun γ => by
  change Same ((I.act f (I.val v γ)).bind fun x => r.den (γ,x))
    ((I.act f (I.val v' γ)).bind fun x => r'.den (γ,x)) _
  rw [←hv γ]
  exact agree_bind (supports_act v γ)
    (funSupports_cont r γ id fun _ _ => rfl) (funSupports_cont r' γ id fun _ _ => rfl)
    (act_support v e F γ) (act_contract v e F γ).1 (same_refl _ _)
    (fun x => Same.mono (hr (γ,x)) fun _ h => h.1)

end SSA.StandardResetLoop.Proofs
