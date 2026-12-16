module

public import Silmaril.Proofs.SSA.AssertionFlowcharts.Nested.Const

public section

namespace Silmaril.SSA.AssertionFlowcharts.Nested.Proofs

open _root_.SSA Ref Nom
open AssertionCompleteness (realize ControlEq)
open PureLoop (Control)
open Partial (Leaf)

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {S : Sig} {I : Model N S W} {Γ Δ : Ctx S} {l k j : S.LTy} {p : S.CTy} {A B : S.Ty}
    {sg : Specs I} {e : EffAlg I}

/-- Select a leaf of a label record. -/
inductive Route : S.LTy → S.Ty → Type
  | here {A : S.Ty} : Route (.arr A) A
  | left {k j : S.LTy} {A : S.Ty} : Route k A → Route (.prod k j) A
  | right {k j : S.LTy} {A : S.Ty} : Route j A → Route (.prod k j) A

namespace Route

@[expose] def proj : {k : S.LTy} → Route k A → RTm I Γ l (.lab k) → RTm I Γ l (.lab (.arr A))
  | _, .here, t => t
  | _, .left f, t => proj f (.fst t)
  | _, .right f, t => proj f (.snd t)

@[expose] def inj (I : Model N S W) : {k : S.LTy} → Route k A → I.ty A → I.lab k
  | _, .here, x => x
  | _, .left f, x => .inl (inj I f x)
  | _, .right f, x => .inr (inj I f x)

@[expose] def pre : {k : S.LTy} → Route k A → LTyR I Γ k → Assn I (A :: Γ)
  | _, .here, .arr _ P _ => P
  | _, .left f, .prod L _ => pre f L
  | _, .right f, .prod _ L => pre f L

variable (f : Route k A) {t u : RTm I Γ l (.lab k)} {M : LTyR I Γ k}

theorem pre_sat (M : LTyR I Γ k) (γ : I.env Γ) (x : I.ty A) :
    (f.pre M).sat (γ, x) = M.at γ (inj I f x) := by
  induction f <;> cases M <;> simp_all only [pre, inj, LTyR.at]

theorem den (t : RTm I Γ l (.lab k)) (γ : I.env Γ) (x : I.ty A) :
    (f.proj t).den γ x = t.den γ (inj I f x) := by
  induction f <;> simp_all only [proj, inj, RTm.den]

theorem wk (t : RTm I Γ l (.lab k)) : (f.proj t).wk (A := B) = f.proj t.wk := by
  induction f <;> simp_all only [proj, RTm.wk, RTm.ren]

theorem pure (h : Pure t) : Pure (f.proj t) := by
  induction f with
  | here => exact h
  | left _ ih => exact ih (t := .fst t) h
  | right _ ih => exact ih (t := .snd t) h

theorem congr (hM : One M) (q : LabEq sg e t u M) :
    LabEq sg e (f.proj t) (f.proj u) (.arr A (f.pre M) .one) := by
  induction f with
  | here =>
    cases M with
    | arr _ _ φ => change φ = .one at hM; subst φ; exact q
  | left _ ih => cases M; exact ih hM.1 ⟨_, q.choose_spec.congFst⟩
  | right _ ih => cases M; exact ih hM.2 ⟨_, q.choose_spec.congSnd⟩

end Route

variable (E : PureEffects e)
include E

/-- Prove a record equation leaf by leaf. Each arrow is compared
after binding its argument as a fresh value variable. -/
theorem ext_const {t : RTm I Γ l (.lab k)} {z : RTm I Γ l .reg} {M : LTyR I Γ k}
    (ht : Pure t) (hM : One M)
    (h : ∀ A (f : Route k A), RegEq sg e (.app (f.proj t).wk (.var .z)) z.wk (f.pre M)) :
    LabEq sg e t (const z k) M := by
  induction M with
  | top => exact ⟨_, .topEta (d1 := lab E ht hM) (d2 := .top)⟩
  | arr A P φ =>
    have hu : Pure (RTm.lam (.app t.wk (.var .z))) := pure_wk ht
    have q := h A .here
    unfold RegEq at q
    rw [← free_wk] at q
    exact ⟨_, (ControlEq.arrEta (d1 := lab E hu hM) (d2 := lab E ht hM)).symmLab.transLab
      (q.choose_spec.congLam (L := free I Γ l) (φ := φ))⟩
  | prod U V ia ib =>
    have a := ia (t := .fst t) ht hM.1 (fun A f => h A (.left f))
    have b := ib (t := .snd t) ht hM.2 (fun A f => h A (.right f))
    have hu : Pure (RTm.pair (.fst t) (.snd t)) := ⟨ht, ht⟩
    exact ⟨_, (ControlEq.andEta (d1 := lab E hu hM) (d2 := lab E ht hM)).symmLab.transLab
      (a.choose_spec.congPair b.choose_spec)⟩

theorem empty_const {t : RTm I Γ l (.lab k)} {z : RTm I Γ l .reg} {M : LTyR I Γ k}
    (ht : Pure t) (hM : One M) (h : ∀ γ x w, w ∈ M.at γ x → False) :
    LabEq sg e t (const z k) M := by
  refine ext_const E ht hM (fun A f => ?_)
  have hp : (f.pre M).Entails .bot := by
    rintro ⟨γ, x⟩ w hw
    rw [Route.pre_sat] at hw
    exact h _ _ _ hw
  exact ⟨_, ControlEq.botEq.conseqEq (h2 := hp)⟩

theorem fst_const {z : RTm I Γ l .reg} {M : LTyR I Γ k} (hz : Pure z) (hM : One M) :
    LabEq sg e (.fst (const z (.prod k j))) (const z k) M :=
  ⟨_, .andBeta1 (d1 := lab E (t := .fst (const z (.prod k j))) (pure_const hz _) hM)
    (d2 := lab E (pure_const hz k) hM)⟩

theorem snd_const {z : RTm I Γ l .reg} {M : LTyR I Γ j} (hz : Pure z) (hM : One M) :
    LabEq sg e (.snd (const z (.prod k j))) (const z j) M :=
  ⟨_, .andBeta2 (d1 := lab E (t := .snd (const z (.prod k j))) (pure_const hz _) hM)
    (d2 := lab E (pure_const hz j) hM)⟩

private theorem select_const {z : RTm I Γ l .reg} {M : LTyR I Γ k}
    (f : Route k A) (hz : Pure z) (hM : One M) :
    LabEq sg e (f.proj (const z k)) (const z (.arr A)) (.arr A (f.pre M) .one) := by
  induction f with
  | here => exact lab_refl E (pure_const hz _) rfl
  | left f ih =>
    cases M
    exact lab_chain (f.congr hM.1 (fst_const E hz hM.1)) (ih hM.1)
  | right f ih =>
    cases M
    exact lab_chain (f.congr hM.2 (snd_const E hz hM.2)) (ih hM.2)

theorem project_const {z : RTm I Γ l .reg} {t : RTm I Γ l (.lab k)} {M : LTyR I Γ k} {P : Assn I Γ}
    (hz : Pure z) (hM : One M) (h : LabEq sg e t (const z k) M)
    (f : Route k A) (x : Tm S .pure Γ A)
    (hp : ∀ γ w, w ∈ P.sat γ → w ∈ M.at γ (f.inj I (I.val x γ))) :
    RegEq sg e (.app (f.proj t) x) z P := by
  have hs : P.Entails ((f.pre M).subst x) := by
    intro γ w hw
    change w ∈ (f.pre M).sat (γ, I.val x γ)
    rw [Route.pre_sat]; exact hp _ _ hw
  exact PureLoop.Proofs.chain (arg_eq (lab_chain (f.congr hM h) (select_const E f hz hM)) x hs)
    (arg_const E hz x)

end Silmaril.SSA.AssertionFlowcharts.Nested.Proofs
