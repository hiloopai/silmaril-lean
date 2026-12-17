module

public import Silmaril.SSA.RoundSides.Run.Defs

/-! Invariant transport along paths in Neel Krishnaswami's SC pool. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W] [Nominal A F]
  {S : ActSig.{u}} {X : Type u}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {D₀ D B C : Finset A} {m n : Sides A} {sym i : Bool} {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {g g' : Part A W F} {M : Machine A S W}
  {E : Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q}

variable {s t : State S E} {e : Event A W F X} {es : List (Event A W F X × State S E)}

omit [MulAction (FinPerm A) E.Q] [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem tr_iff : (sys M sem E).tr s t ↔ ∃ e, Tick M sem E s e t := by
  constructor
  · rintro (st | ⟨b, mv⟩)
    · cases st with | mk f st d => exact ⟨_, .thread f st d⟩
    · cases mv with | mk f act mv dst d => exact ⟨_, .observer f act mv dst d⟩
  · rintro ⟨_, h⟩
    cases h with
    | thread f st d => exact Or.inl (.mk f st d)
    | observer f act mv dst d => exact Or.inr ⟨_, .mk f act mv dst d⟩

omit [MulAction (FinPerm A) E.Q] [∀ k, Nominal A (S.Arg k)] [Nominal A X] in
theorem reach_iff : (sys M sem E).Reach s t ↔ ∃ es, Path M sem E s es t := by
  constructor
  · intro run
    induction run using Relation.ReflTransGen.head_induction_on with
    | refl => exact ⟨[], .nil _⟩
    | head st _ ih =>
      obtain ⟨_, tick⟩ := tr_iff.mp st
      obtain ⟨_, tail⟩ := ih
      exact ⟨_, .cons tick tail⟩
  · rintro ⟨es, run⟩
    induction run with
    | nil => exact .refl _
    | cons st _ ih => exact Relation.ReflTransGen.head (tr_iff.mpr ⟨_, st⟩) ih

theorem initial (known : Known E D σ q) {ids : Finset A} (sub : ids ⊆ D) :
    Maintained sem E D sym (Sides.start ids) (D, σ, q) := by
  refine ⟨init known sub, ?_⟩
  intro _ a _ own
  simp [Sides.start] at own

theorem advance_ok (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Maintained sem E D₀ sym m s) (tick : Tick M sem E s e t) (guard : Guard sem sym m s.2.1 e t.2.1) :
    Extends m (advance m e t.2.1) ∧ Maintained sem E D₀ sym (advance m e t.2.1) t := by
  cases tick with
  | thread fit st fresh =>
    exact ⟨extend _ _ _ _, step hW named fixed h.toInvariant fit st fresh guard,
      fun mode => retained_step named h.known (h.retained mode) st (fresh.mono_right Finset.subset_union_left)⟩
  | observer fit act mv dst fresh =>
    refine ⟨extend _ _ _ _, move M named fixed h.toInvariant fit act mv dst fresh
      (fun mode => retained_stop (h.retained mode) fit mv), ?_⟩
    intro mode
    subst sym
    have sub := h.known.env.fresh _ _ _ _ _ _ act
    exact retained_move named h.toInvariant (h.retained rfl) mv
      ((fresh.mono_left sub).mono_right Finset.subset_union_left) (guard rfl)

theorem along (hW : NomSepAlg.W1 A W) (named : NamedKeys sem) (fixed : sym = false → FixedKeys sem)
    (h : Maintained sem E D₀ sym m s) (path : Path M sem E s es t) (guard : Admissible sem sym m s es) :
    Extends m (track m es) ∧ Maintained sem E D₀ sym (track m es) t := by
  induction path generalizing m with
  | nil => exact ⟨⟨subset_rfl, subset_rfl, subset_rfl⟩, h⟩
  | cons st _ ih =>
    obtain ⟨ext, inv⟩ := advance_ok hW named fixed h st guard.1
    obtain ⟨ext', inv'⟩ := ih inv guard.2
    exact ⟨⟨ext.ids.trans ext'.ids, ext.inside.trans ext'.inside, ext.outside.trans ext'.outside⟩, inv'⟩

end SSA.Pool.RoundSides.Proofs
