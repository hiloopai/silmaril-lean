module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Register

/-!
# Project a batch without changing the history of names

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs
open UniformSwap.Proofs

abbrev logAt (V : Finset 𝔸) (s : State S E) : State S (record E) := (s.1, s.2.1, V, s.2.2)

omit [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] [∀ k, Nominal 𝔸 (S.Arg k)] in
theorem log_sim (V : Finset 𝔸) :
    Sys.Sim (sys M sem E) (sys M sem (record E)) (fun u v => ∃ U, V ⊆ U ∧ v = logAt U u) where
  bot := by rintro u _ ⟨_, _, rfl⟩ h; exact h
  step := by
    rintro u _ u' ⟨U, sub, rfl⟩ h
    cases h with
    | mk fit step disj => exact ⟨_, EStep.mk fit step disj, U, sub, rfl⟩
  move := by
    rintro u _ b u' ⟨U, sub, rfl⟩ h
    cases h with
    | @mk _ _ _ _ _ B N l _ fit m mv fit' disj =>
      refine ⟨b, logAt (U ∪ B ∪ receipt l) _, ?_, id, _, ?_, rfl⟩
      · exact EMove.mk fit ⟨m, rfl⟩ mv fit' disj
      · exact sub.trans (Finset.subset_union_left.trans Finset.subset_union_left)

omit [Nominal 𝔸 Y] [Nominal 𝔸 A] [MulAction (FinPerm 𝔸) E.Q] [Nominal 𝔸 A'] in
theorem log_resume :
    Sys.Sim (sys M sem (record (Choose M sem E ∅ c τ F))) (sys M sem (record (E.loop M sem c F))) Eq where
  bot := by rintro _ _ rfl h; exact h
  step := by rintro _ _ _ rfl h; exact ⟨_, h, rfl⟩
  move := by
    rintro _ _ b _ rfl h
    cases h with
    | @mk _ _ _ x y _ _ _ _ fit m mv fit' disj =>
      refine ⟨b, _, EMove.mk (q := x) (q' := y) (part := (record (E.loop M sem c F)).part)
        fit ⟨⟨?_, m.1.2⟩, m.2⟩ mv fit' disj, id, rfl⟩
      refine guess_resume m.1.1 ?_
      rintro _ (z | a) _ _ _ _ h
      · exact h
      · obtain ⟨_, _, no, _⟩ := h
        exact no.elim

theorem allowed_mono {U V : Finset 𝔸} (h : U ⊆ V) : Allowed J U τ ⊆ Allowed J V τ :=
  fun _ mem => ⟨mem.1, mem.2.trans (Finset.union_subset_union_left (Finset.union_subset_union_left h))⟩

omit [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
theorem project_log (R : Finset 𝔸) (K : Set (A × Part 𝔸 W Fml)) :
    Sys.Sim (sys M sem (record (Choose M sem E K c τ fun _ => False))) (sys M sem (cache M sem E J c τ))
      (fun u v => v.1 = u.1 ∧ PRel (Img τ) (ImgX τ) u.2.1 v.2.1 ∧
        (v.2.2 = (u.2.2.1 ∪ R, u.2.2.2) ∧ K ⊆ Allowed J v.2.2.1 τ) ∧ True) := by
  apply sim_rel (E₁ := record (Choose M sem E K c τ fun _ => False)) (E₂ := cache M sem E J c τ)
    (I := fun _ => True) (Rq := fun x y => y = (x.1 ∪ R, x.2) ∧ K ⊆ Allowed J y.1 τ)
  · intro c₁ c₂ eq h
    rw [show c₂ = Tree.bind c₁ (Tree.rmap τ) from eq]
    exact head_img τ h
  · intro c₂ eq
    rw [show c₂ = Tree.bind ⊥ (Tree.rmap τ) from eq, Tree.bot_bind]
  · rintro _ _ ⟨rfl, _⟩
    rfl
  · exact fun _ _ _ _ => trivial
  · exact fun _ _ _ _ _ => trivial
  · rintro u _ B N l l' bit x _ ⟨rfl, sub⟩ hl _ ⟨⟨move, fl, gate⟩, reg⟩
    refine ⟨(x.1 ∪ R, x.2), ⟨⟨?_, fl, ?_⟩, ?_⟩, rfl, ?_⟩
    · refine guess_map move hl ?_
      intro _ z z' _ _ _ _ eq hu
      rw [show z' = Sum.map id τ z from eq]
      cases z with
      | inl _ => exact hu
      | inr _ =>
        obtain ⟨a, e, mem, t⟩ := hu
        exact ⟨a, e, sub mem, t⟩
    · intro s x r o eq
      subst l'
      cases hl with
      | @cont _ z _ _ _ hz =>
        cases z with
        | inl _ => cases hz
        | inr _ => exact gate _ _ _ _ rfl
    · have e : receipt l' = receipt l := by cases hl <;> rfl
      change x.1 ∪ R = u.2.2.1 ∪ R ∪ B ∪ receipt l'
      rw [reg, e]
      ac_rfl
    · apply sub.trans
      apply allowed_mono
      change u.2.2.1 ∪ R ⊆ x.1 ∪ R
      rw [reg]
      exact Finset.union_subset_union_left (Finset.subset_union_left.trans Finset.subset_union_left)

end Proofs
end SSA.Pool.UniformSwap.Contact
