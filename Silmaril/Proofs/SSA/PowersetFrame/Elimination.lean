module

public import Silmaril.SSA.PowersetFrame.Defs

/-! # Pushing an ambient frame through finite equations -/

public section

namespace Silmaril.SSA.PowersetFrame.Proofs

open _root_.SSA SSA.SepAlg AssertionPowerset PowersetC1.Finite PowersetNormal

variable {H : Type} [SepAlg H] {S : Sig} {C : Spec H S}
    {Γ : Ctx S} {L M : S.LTy} {P : S.CTy} {I : Type} {t s : LTm S Γ L P}
    {U : Pred C I Γ P} {Q : Pred C I Γ (.lab L)}
    {Ax : Leaves.{0} C} {effects : Bool}

theorem schemas_stable (A : C.Schemas) : Stable C (fromSchemas C A) := by
  intro I Γ L t s W R F h i γ
  obtain ⟨D, a, sub⟩ := h i γ
  refine ⟨D, a, ?_⟩
  rintro w ⟨k, g, hk, _, j⟩
  obtain ⟨d, f, hd, _, l⟩ := sub hk
  obtain ⟨fg, _, m⟩ := join_assoc l j
  exact ⟨d, fg, hd, trivial, m⟩

private theorem frame_combine (K : Pred C I Γ (.lab L)) (J : Pred C I Γ (.lab M))
    (F : I → C.Env Γ → Set H) :
    framed (combine K J) F = combine (framed K F) (framed J F) := by
  funext i γ x
  cases x <;> rfl

private theorem frame_normal (G : Ghosts C) (d : Normal C t U Q) (F : I → C.Env Γ → Set H) :
    Normal C t (framed U F) (framed Q F) :=
  (finite_iff_normal G).mp (.frame F d.typing)

private theorem frame_test (T : Prop) (W F : Set H) :
    {w | w ∈ star W F ∧ T} ⊆ star {w | w ∈ W ∧ T} F := by
  rintro w ⟨⟨h, g, a, b, j⟩, e⟩
  exact ⟨h, g, ⟨a, e⟩, b, j⟩

theorem frame (G : Ghosts C) (closed : Stable C Ax) (e : Free C Ax effects t s U Q)
    (F : I → C.Env Γ → Set H) : Free C Ax effects t s (framed U F) (framed Q F) := by
  induction e with
  | refl d => exact .refl (frame_normal G d F)
  | symm _ ih => exact .symm (ih F)
  | trans _ _ a b => exact .trans (a F) (b F)
  | conseq _ sub post ih =>
    exact .conseq (ih F) (fun i γ x => Spec.star_mono_left (sub i γ x) _)
      (fun i γ x => Spec.star_mono_left (post i γ x) _)
  | union _ _ a b =>
    refine .conseq (.union (a F) (b F)) ?_ le_rfl
    rintro i γ x w ⟨h, g, u | v, b, j⟩
    · exact Or.inl ⟨h, g, u, b, j⟩
    · exact Or.inr ⟨h, g, v, b, j⟩
  | existsGhost _ ih =>
    refine .conseq (.existsGhost (ih (fun ij γ => F ij.1 γ))) ?_ le_rfl
    exact fun i γ x => (star_union _ _).le
  | existsData _ ih =>
    refine .conseq (.existsData (ih (fun i δ => F i δ.1))) ?_ le_rfl
    exact fun i γ x => (star_union _ _).le
  | empty t s Q =>
    refine .conseq (.empty t s (framed Q F)) ?_ le_rfl
    rintro i γ x w ⟨_, _, no, _⟩
    exact no
  | fst _ ih => exact .fst (ih F)
  | snd _ ih => exact .snd (ih F)
  | pair _ _ a b =>
    rw [frame_combine]
    exact .pair (a F) (b F)
  | @lam _ _ _ _ _ R _ _ _ ih => exact .lam (Q := framed R F) (ih (fun i δ => F i δ.1))
  | app v _ ih => exact .app v (ih F)
  | let_ v _ ih =>
    exact .let_ v (.conseq (ih (fun i δ => F i δ.1)) (fun i δ _ => frame_test _ _ _) le_rfl)
  | letpair v _ ih =>
    exact .letpair v (.conseq (ih (fun i δ => F i δ.1.1)) (fun i δ _ => frame_test _ _ _) le_rfl)
  | case v _ _ a b =>
    exact .case v (.conseq (a (fun i δ => F i δ.1)) (fun i δ _ => frame_test _ _ _) le_rfl)
      (.conseq (b (fun i δ => F i δ.1)) (fun i δ _ => frame_test _ _ _) le_rfl)
  | op a eq _ ih =>
    let b := {a with frame := fun i γ => star (a.frame i γ) (F i γ)}
    refine .conseq (.op b eq (.conseq (ih (fun i δ => F i δ.1)) ?_ le_rfl)) ?_ le_rfl
    · exact fun i δ _ => (Spec.star_assoc _ _ _).ge
    · exact fun i γ _ => (Spec.star_assoc _ _ _).le
  | slet _ _ a b => exact .slet (a F) (b F)
  | fix _ _ a b =>
    refine .fix (a F) ?_
    rw [← frame_combine]
    exact b F
  | plain p a b => exact .plain p (frame_normal G a F) (frame_normal G b F)
  | zero v a b => exact .zero v (frame_normal G a F) (frame_normal G b F)
  | rewrite r v w eq a b =>
    refine .rewrite r v w ?_ (frame_normal G a F) (frame_normal G b F)
    rintro i γ z ⟨h, _, a, _⟩
    exact eq i γ h a
  | sim allowed a b c h _ d ih =>
    refine .sim allowed (frame_normal G a F) ?_ ?_ (frame_normal G h F) ?_ (frame_normal G d F)
    · rw [← frame_combine]; exact frame_normal G b F
    · rw [← frame_combine]; exact frame_normal G c F
    · rw [← frame_combine]; exact ih F
  | given p a b => exact .given (closed _ _ _ _ F p) (frame_normal G a F) (frame_normal G b F)

theorem remove (G : Ghosts C) (closed : Stable C Ax) (e : Proof C Ax t s U Q) :
    Free C Ax effects t s U Q := by
  induction e with
  | refl d => exact .refl ((finite_iff_normal G).mp d)
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b
  | conseq _ sub post ih => exact .conseq ih sub post
  | union _ _ a b => exact .union a b
  | existsGhost _ ih => exact .existsGhost ih
  | existsData _ ih => exact .existsData ih
  | empty => exact .empty ..
  | frame F _ ih => exact frame G closed ih F
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pair _ _ a b => exact .pair a b
  | lam _ ih => exact .lam ih
  | app e _ ih => exact .app e ih
  | let_ e _ ih => exact .let_ e ih
  | letpair e _ ih => exact .letpair e ih
  | case e _ _ a b => exact .case e a b
  | op a e _ ih => exact .op a e ih
  | slet _ _ a b => exact .slet a b
  | fix _ _ a b => exact .fix a b
  | plain p a b => exact .plain p ((finite_iff_normal G).mp a) ((finite_iff_normal G).mp b)
  | zero v a b => exact .zero v ((finite_iff_normal G).mp a) ((finite_iff_normal G).mp b)
  | rewrite r v w eq a b =>
    exact .rewrite r v w eq ((finite_iff_normal G).mp a) ((finite_iff_normal G).mp b)
  | unif pure a b c h _ d ih =>
    exact .sim (.inr pure) ((finite_iff_normal G).mp a) ((finite_iff_normal G).mp b)
      ((finite_iff_normal G).mp c) ((finite_iff_normal G).mp h) ih ((finite_iff_normal G).mp d)
  | given p a b => exact .given p ((finite_iff_normal G).mp a) ((finite_iff_normal G).mp b)

theorem proof (e : Free C Ax false t s U Q) : Proof C Ax t s U Q := by
  induction e with
  | refl d => exact .refl d.typing
  | symm _ ih => exact .symm ih
  | trans _ _ a b => exact .trans a b
  | conseq _ sub post ih => exact .conseq ih sub post
  | union _ _ a b => exact .union a b
  | existsGhost _ ih => exact .existsGhost ih
  | existsData _ ih => exact .existsData ih
  | empty => exact .empty ..
  | fst _ ih => exact .fst ih
  | snd _ ih => exact .snd ih
  | pair _ _ a b => exact .pair a b
  | lam _ ih => exact .lam ih
  | app e _ ih => exact .app e ih
  | let_ e _ ih => exact .let_ e ih
  | letpair e _ ih => exact .letpair e ih
  | case e _ _ a b => exact .case e a b
  | op a e _ ih => exact .op a e ih
  | slet _ _ a b => exact .slet a b
  | fix _ _ a b => exact .fix a b
  | plain p a b => exact .plain p a.typing b.typing
  | zero v a b => exact .zero v a.typing b.typing
  | rewrite r v w eq a b => exact .rewrite r v w eq a.typing b.typing
  | sim allowed a b c h _ d ih =>
    exact .unif (allowed.resolve_left (by decide)) a.typing b.typing c.typing h.typing ih d.typing
  | given p a b => exact .given p a.typing b.typing

end Silmaril.SSA.PowersetFrame.Proofs
