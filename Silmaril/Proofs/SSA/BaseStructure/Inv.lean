module

public import Silmaril.SSA.BaseStructure.Defs

/-!
# Base syntax rule inversion

Extends Neel Krishnaswami's *ssa-v2*, §§1 and 6.6 of `notes/lab-assertions-theory.md`.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Proofs

open Nom SepAlg Ref
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {𝓔 : EffAlg I} {Sg : Specs I} {Γ : Ctx S}

variable {X : Judg I 𝓔 → Prop} {c : Rule} {μ : Mode} {l : S.LTy} {L : LTyR I Γ l}

theorem stoup_inv (hc : c.isStr = false) {M : LTyR I Γ l}
    (h : Step Sg 𝓔 X c (.lab μ L .stoup M)) : M = L := by
  cases h with
  | stoup => rfl
  | _ => exact absurd hc (by decide)

theorem fst_inv (hc : c.isStr = false) {k k' : S.LTy} {t : RTm I Γ l (.lab (.prod k k'))}
    {M : LTyR I Γ k} (h : Step Sg 𝓔 X c (.lab μ L (.fst t) M)) :
    ∃ M₂ : LTyR I Γ k', X (.lab μ L t (.prod M M₂)) := by
  cases h with
  | fst h => exact ⟨_, h⟩
  | _ => exact absurd hc (by decide)

theorem snd_inv (hc : c.isStr = false) {k k' : S.LTy} {t : RTm I Γ l (.lab (.prod k k'))}
    {M : LTyR I Γ k'} (h : Step Sg 𝓔 X c (.lab μ L (.snd t) M)) :
    ∃ M₁ : LTyR I Γ k, X (.lab μ L t (.prod M₁ M)) := by
  cases h with
  | snd h => exact ⟨_, h⟩
  | _ => exact absurd hc (by decide)

theorem pair_inv (hc : c.isStr = false) {k k' : S.LTy} {t : RTm I Γ l (.lab k)}
    {s : RTm I Γ l (.lab k')} {M : LTyR I Γ (.prod k k')}
    (h : Step Sg 𝓔 X c (.lab μ L (.pair t s) M)) :
    ∃ M₁ M₂, M = .prod M₁ M₂ ∧ X (.lab μ L t M₁) ∧ X (.lab μ L s M₂) := by
  cases h with
  | pair h h' => exact ⟨_, _, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

/-- `⇒-intro` -/
theorem lam_inv (hc : c.isStr = false) {A : S.Ty} {r : RTm I (A :: Γ) l .reg}
    {M : LTyR I Γ (.arr A)} (h : Step Sg 𝓔 X c (.lab μ L (.lam r) M)) :
    ∃ (P : Assn I (A :: Γ)) (ε : 𝓔.E (A :: Γ)),
      M = .arr A P (𝓔.fx ε) ∧ X (.reg μ L.wk r P ε) := by
  cases h with
  | lam h => exact ⟨_, _, rfl, h⟩
  | _ => exact absurd hc (by decide)

/-- `fix`: the rule of the partial mode, or that of the total mode. -/
theorem fix_inv (hc : c.isStr = false) {k k' : S.LTy} {s : RTm I Γ l (.lab k)}
    {t : RTm I Γ (.prod k k') (.lab k')} {M : LTyR I Γ k'}
    (h : Step Sg 𝓔 X c (.lab μ L (.fix s t) M)) :
    (μ = .part ∧ ∃ K : LTyR I Γ k, X (.lab .part L s K) ∧ X (.lab .part (.prod K M) t M)) ∨
    (μ = .tot ∧ ∃ (O : S.Ty) (K : LTyR I Γ k) (M₀ : LTyR I (O :: Γ) k')
        (ρ : I.ty O → I.ty O → Prop)
        (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)),
      WellFounded ρ ∧ M = M₀.ex ∧ X (.lab .tot L s K) ∧
        X (.lab .tot (.prod K.wk (M₀.lower ρ hρ)) t.wk M₀)) := by
  cases h with
  | fix h h' => exact .inl ⟨rfl, _, h, h'⟩
  | fixTotal ρ hρ hwf h h' => exact .inr ⟨rfl, _, _, _, ρ, hρ, hwf, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

/-- `stoup-let`, for a label term. -/
theorem sletLab_inv (hc : c.isStr = false) {k k' : S.LTy} {t : RTm I Γ l (.lab k)}
    {s : RTm I Γ k (.lab k')} {K : LTyR I Γ k'}
    (h : Step Sg 𝓔 X c (.lab μ L (.slet t s) K)) :
    ∃ M : LTyR I Γ k, X (.lab μ L t M) ∧ X (.lab μ M s K) := by
  cases h with
  | sletLab h h' => exact ⟨_, h, h'⟩
  | _ => exact absurd hc (by decide)

/-- `jump` -/
theorem app_inv (hc : c.isStr = false) {A : S.Ty} {t : RTm I Γ l (.lab (.arr A))}
    {v : Tm S .pure Γ A} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.app t v) P ε)) :
    ∃ (P' : Assn I (A :: Γ)) (φ : Fx),
      P = P'.subst v ∧ φ.le (𝓔.fx ε) ∧ X (.lab μ L t (.arr A P' φ)) := by
  cases h with
  | app h v hφ => exact ⟨_, _, rfl, hφ, h⟩
  | _ => exact absurd hc (by decide)

theorem let_inv (hc : c.isStr = false) {A : S.Ty} {v : Tm S .pure Γ A}
    {r : RTm I (A :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.let_ v r) P ε)) :
    X (.reg μ L.wk r (P.wk.and (Assn.eqTop v)) (𝓔.wk ε)) := by
  cases h with
  | let_ h => exact h
  | _ => exact absurd hc (by decide)

theorem letpair_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.prod A B)}
    {r : RTm I (B :: A :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.letpair v r) P ε)) :
    X (.reg μ L.wk.wk r (P.wk.wk.and (Assn.pairTop v)) (𝓔.wk (𝓔.wk ε))) := by
  cases h with
  | letpair h => exact h
  | _ => exact absurd hc (by decide)

theorem case_inv (hc : c.isStr = false) {A B : S.Ty} {v : Tm S .pure Γ (.sum A B)}
    {r₁ : RTm I (A :: Γ) l .reg} {r₂ : RTm I (B :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.case v r₁ r₂) P ε)) :
    ∃ ε₁ ε₂ : 𝓔.E Γ, ε = 𝓔.join ε₁ ε₂ ∧
      X (.reg μ L.wk r₁ (P.wk.and (Assn.inlTop v)) (𝓔.wk ε₁)) ∧
      X (.reg μ L.wk r₂ (P.wk.and (Assn.inrTop v)) (𝓔.wk ε₂)) := by
  cases h with
  | case h h' => exact ⟨_, _, rfl, h, h'⟩
  | _ => exact absurd hc (by decide)

theorem abort_inv (hc : c.isStr = false) {v : Tm S .pure Γ .zero} {P : Assn I Γ}
    {ε : 𝓔.E Γ} (h : Step Sg 𝓔 X c (.reg μ L (.abort v) P ε)) : ε = 𝓔.one := by
  cases h with
  | abort v => rfl
  | _ => exact absurd hc (by decide)

/-- `stoup-let`, for a region. -/
theorem sletReg_inv (hc : c.isStr = false) {k : S.LTy} {t : RTm I Γ l (.lab k)}
    {r : RTm I Γ k .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.slet t r) P ε)) :
    ∃ M : LTyR I Γ k, X (.lab μ L t M) ∧ X (.reg μ M r P ε) := by
  cases h with
  | sletReg h h' => exact ⟨_, h, h'⟩
  | _ => exact absurd hc (by decide)

/-- `op`: the precondition is `Pre_f[v, e] ∗ F`, and the rest has the type `Post_f[v, e, x] ∗ F`;
for an action that returns fresh names the rest may also have `x # Γ`. -/
theorem op_inv (hc : c.isStr = false) {f : S.EOp} {v : Tm S .pure Γ (S.esrc f)}
    {r : RTm I (S.etrg f :: Γ) l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (h : Step Sg 𝓔 X c (.reg μ L (.op f v r) P ε)) :
    ∃ (e : Tm S .pure Γ (Sg.sp f).G) (F : Assn I Γ) (ε₀ : 𝓔.E Γ),
      P = ((Sg.sp f).preAt v e).star F ∧ ε = 𝓔.seq (𝓔.act f v) ε₀ ∧
      (X (.reg μ L.wk r (((Sg.sp f).postAt v e).star F.wk) (𝓔.wk ε₀)) ∨
        (Sg.fresh f ∧ X (.reg μ L.wk r
          ((((Sg.sp f).postAt v e).star F.wk).and Assn.fresh) (𝓔.wk ε₀)))) := by
  cases h with
  | op v e h => exact ⟨e, _, _, rfl, rfl, .inl h⟩
  | opFresh v e hf h => exact ⟨e, _, _, rfl, rfl, .inr ⟨hf, h⟩⟩
  | _ => exact absurd hc (by decide)

end SSA.BaseStructure.Proofs
