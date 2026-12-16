module

public import Silmaril.SSA.ImplementationMaps.Rules.Defs

/-! Preservation of the derived logical operations in Krishnaswami's calculus. -/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ Δ : Ctx S} {l : S.LTy} {A B : S.Ty} {F : Syntax I} (H : Logic F)
  {E D : EffAlg I} (G : Effects F E D)

theorem fx (e : E.E Γ) : D.fx (G.send e) = E.fx e := by
  simp only [EffAlg.fx, G.pred]

include H

theorem entails {P Q : Assn I Γ} (h : P.Entails Q) : (F.assn P).Entails (F.assn Q) := by
  have e : P.and Q = P := assn_ext fun γ => Set.inter_eq_left.mpr (h γ)
  have k := (H.and P Q).symm.trans (congrArg F.assn e)
  intro γ w hw
  exact (show w ∈ ((F.assn P).and (F.assn Q)).sat γ from k.symm ▸ hw).2

theorem valEq {v w : Tm S .pure Γ A} (h : I.ValEq v w) : I.ValEq (F.value v) (F.value w) :=
  fun γ => (H.val v γ).trans ((h γ).trans (H.val w γ).symm)

theorem conditional {P : Assn I Γ} {v w : Tm S .pure Γ A}
    (h : ∀ γ, (P.sat γ).Nonempty → I.val v γ = I.val w γ) :
    ∀ γ, ((F.assn P).sat γ).Nonempty → I.val (F.value v) γ = I.val (F.value w) γ := by
  have e : P.Entails (.eq v w) := fun γ x hx => h γ ⟨x, hx⟩
  have k := entails H e
  rw [Assn.eq, H.pure] at k
  rintro γ ⟨x, hx⟩
  rw [H.val, H.val]
  exact k γ hx

theorem subtype {L M : LTyR I Γ l} (h : SubD L M) : SubD (F.label L) (F.label M) := by
  induction h with
  | arr e p => exact .arr (entails H e) p
  | prod _ _ i j => exact .prod i j
  | top => exact .top

theorem assn_wk (P : Assn I Γ) : F.assn (P.wk (A := A)) = (F.assn P).wk := H.map P _ _

theorem assn_subst (P : Assn I (A :: Γ)) (v : Tm S .pure Γ A) :
    F.assn (P.subst v) = (F.assn P).subst (F.value v) := by
  let g : I.env Γ → I.env (A :: Γ) := fun γ => (γ, I.val v γ)
  have hg : ∀ (π : FinPerm 𝔸) γ, g (π • γ) = π • g γ := fun π γ => by
    change (_, I.val v _) = (_, π • I.val v γ)
    rw [I.val_smul]
  change F.assn (P.map g hg) = _
  rw [H.map]
  exact assn_ext fun γ => congrArg (fun x => (F.assn P).sat (γ, x)) (H.val v γ).symm

theorem label_map (L : LTyR I Γ l) (g : I.env Δ → I.env Γ)
    (hg : ∀ (π : FinPerm 𝔸) γ, g (π • γ) = π • g γ) :
    F.label (L.map g hg) = (F.label L).map g hg := by
  induction L <;> simp only [Syntax.label, LTyR.map, H.map, *]

theorem label_wk (L : LTyR I Γ l) : F.label (L.wk (A := A)) = (F.label L).wk :=
  label_map H L _ _

theorem label_subst (L : LTyR I Γ l) (σ : Subst Γ Δ) :
    F.label (L.substS σ) = (F.label L).substS (F.sub σ) := by
  have e : I.substEnv (F.sub σ) = I.substEnv σ := funext fun γ =>
    I.env_ext fun _ x => by rw [I.var_substEnv, I.var_substEnv]; exact H.val _ _
  simp only [LTyR.substS, label_map H, e]

theorem label_ex (L : LTyR I (A :: Γ) l) : F.label L.ex = (F.label L).ex := by
  induction L <;> simp only [LTyR.ex, Syntax.label, H.ex, H.map, *]

theorem label_star (L : LTyR I Γ l) (P : Assn I Γ) :
    F.label (L.star P) = (F.label L).star (F.assn P) := by
  induction L <;> simp only [LTyR.star, Syntax.label, H.star, assn_wk H, *]

theorem label_and (L : LTyR I Γ l) (P : Assn I Γ) :
    F.label (L.and P) = (F.label L).and (F.assn P) := by
  induction L <;> simp only [LTyR.and, Syntax.label, H.and, assn_wk H, *]

theorem label_meet (L M : LTyR I Γ l) : F.label (L.meet M) = (F.label L).meet (F.label M) := by
  induction L <;> cases M <;> simp only [Syntax.label, LTyR.meet, H.or, *]

theorem label_lower (L : LTyR I (A :: Γ) l) (ρ : I.ty A → I.ty A → Prop)
    (hρ : ∀ (π : FinPerm 𝔸) m n, ρ m n → ρ (π • m) (π • n)) :
    F.label (L.lower ρ hρ) = (F.label L).lower ρ hρ := by
  induction L with
  | top => rfl
  | prod _ _ i j => simp only [LTyR.lower, Syntax.label, i, j]
  | arr B P φ =>
    let g : I.env (A :: B :: A :: Γ) → I.env (B :: A :: Γ) :=
      fun γ => ((γ.1.1.1, γ.2), γ.1.2)
    let R : Assn I (A :: B :: A :: Γ) :=
      .pure (fun γ => ρ γ.2 γ.1.1.2) (fun π γ => hρ π _ _)
    have hg : ∀ (π : FinPerm 𝔸) γ, g (π • γ) = π • g γ := fun _ _ => rfl
    change LTyR.arr B (F.assn (R.and (P.map g hg)).ex) φ =
      .arr B (R.and ((F.assn P).map g hg)).ex φ
    simp only [H.ex, H.and, H.map, R, H.pure]

omit H

theorem label_seq (L : LTyR I Γ l) (φ : Fx) : F.label (L.seq φ) = (F.label L).seq φ := by
  induction L <;> simp only [LTyR.seq, Syntax.label, *]

theorem label_set (L : LTyR I Γ l) (φ : Fx) : F.label (L.set φ) = (F.label L).set φ := by
  induction L <;> simp only [LTyR.set, Syntax.label, *]

theorem label_mask {L M : LTyR I Γ l} (h : L.set Fx.none = M.set Fx.none) :
    (F.label L).set Fx.none = (F.label M).set Fx.none := by
  rw [← label_set, ← label_set, h]

theorem sub_cons (σ : Subst Γ Δ) (v : Tm S .pure Δ A) :
    F.sub (σ.cons v) = (F.sub σ).cons (F.value v) := by
  funext _ x; cases x <;> rfl

theorem sub_id : F.sub (Subst.id Γ) = Subst.id Γ := funext fun _ => funext fun x => F.value_var x

theorem sub_wk : F.sub (Subst.wk (Γ := Γ) (A := A)) = Subst.wk :=
  funext fun _ => funext fun x => F.value_var (.s x)

include H

theorem sub_pair : F.sub (Subst.pair (Γ := Γ) (A := A) (B := B)) = Subst.pair := by
  funext _ x
  cases x with
  | z => exact (H.pair _ _).trans (congrArg₂ Tm.pair (F.value_var _) (F.value_var _))
  | s y => exact F.value_var _

theorem assn_top : F.assn (Assn.top (Γ := Γ)) = .top := H.pure (fun _ => True) (fun _ _ => id)

theorem assn_bot : F.assn (Assn.bot (Γ := Γ)) = .bot := H.pure (fun _ => False) (fun _ _ => id)

theorem fresh : F.assn (Assn.fresh (Γ := Γ) (A := A)) = .fresh := H.pure _ _

theorem fresh₂ : F.assn (Assn.fresh₂ (Γ := Γ) (A := A) (B := B)) = .fresh₂ := H.pure _ _

theorem eqTop (v : Tm S .pure Γ A) : F.assn (Assn.eqTop v) = .eqTop (F.value v) := by
  simp only [Assn.eqTop, H.pure, H.val]

theorem pairTop (v : Tm S .pure Γ (.prod A B)) : F.assn (Assn.pairTop v) = .pairTop (F.value v) := by
  simp only [Assn.pairTop, H.pure, H.val]

theorem inlTop (v : Tm S .pure Γ (.sum A B)) : F.assn (Assn.inlTop v) = .inlTop (F.value v) := by
  simp only [Assn.inlTop, H.pure, H.val]

theorem inrTop (v : Tm S .pure Γ (.sum A B)) : F.assn (Assn.inrTop v) = .inrTop (F.value v) := by
  simp only [Assn.inrTop, H.pure, H.val]

end SSA.Ref.ImplementationMaps.Proofs
