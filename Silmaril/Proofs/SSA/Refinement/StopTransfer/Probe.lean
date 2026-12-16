module

public import Silmaril.Proofs.SSA.Refinement.StopTransfer.Handle

/-! A fresh, joinable id for a principal thread in Neel Krishnaswami's pool model.
Independent proof for *ssa-v2*, invariant-safety §§1.1, 4, 6. -/

@[expose] public section

namespace SSA.Refinement.StopTransfer.Proofs

open Nom SepAlg Pool Filter
open scoped ProdAlg

universe u

variable {A W F X : Type u} [DecidableEq A] {S : ActSig.{u}}

variable [Infinite A] [NomSepAlg A W] [Nominal A F]
  {sem : F → Set (Part A W F)}
  {σ τ : Cfg A S W F X} {t a i : A} {φ : F} {p r g z : Part A W F}
  {c : Tree (thrSigF A F S).R X}

/-- The right summand records the *unmixed* part from a single join. -/
abbrev State (E : Pool.Env A W F X) := E.Q ⊕ (Part A W F × Part A W F)

/-- An observer must not manufacture evidence by stopping the principal
itself, e.g. after taking its token from the outbox. -/
inductive Record (E : Pool.Env A W F X) (t a : A) (φ : F) :
    State E → Finset A → Finset A → MvLbl A W F X → Bool → State E → Prop
  | follow {q B N l b q'} :
      E.move q B N l b q' → (∀ r, l ≠ .node (.stop a r)) →
      Record E t a φ (.inl q) B N l b (.inl q')
  | collect {q h r g'} : Join (E.part q) (runTok W t φ) h → Join h r g' →
      Record E t a φ (.inl q) ∅ ∅ (.node (.join a r)) false (.inr (r, g'))

def probe (E : Pool.Env A W F X) (t a : A) (φ : F) : Pool.Env A W F X where
  Q := State E
  part := Sum.elim (fun q => pad t a φ (E.part q)) Prod.snd
  move := Record E t a φ

instance (E : Pool.Env A W F X) [MulAction (FinPerm A) E.Q] :
    MulAction (FinPerm A) (probe E t a φ).Q :=
  inferInstanceAs (MulAction (FinPerm A) (State E))

omit [Infinite A] in
private theorem smul_pad (π : FinPerm A) (t a : A) (φ : F) (g : Part A W F) :
    π • pad t a φ g = pad (π t) (π a) (π • φ) (π • g) := by
  unfold pad
  change (π • g.1, π • (g.2.1.insert a ⟨φ⟩), π • g.2.2.1, π • (g.2.2.2.insert t ⟨φ⟩)) = _
  rw [FMap.smul_insert, FMap.smul_insert]
  rfl

variable [Nominal A X] {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q]
  {D : Finset A} {q : E.Q} {T : Tbl A W F}

private theorem named (h : E.Named D) (ht : t ∈ D) (ha : a ∈ D) (hp : Supports (↑D : Set A) φ) :
    (probe E t a φ).Named D := by
  constructor
  · intro π fix q
    cases q with
    | inl q =>
      change pad t a φ (E.part (π • q)) = π • pad t a φ (E.part q)
      rw [h.part π fix, smul_pad, fix t ht, fix a ha, hp π fix]
    | inr _ => rfl
  · intro π fix _ _ _ l _ _ hm
    cases hm with
    | follow hm no =>
      refine .follow (h.move π fix _ _ _ _ _ _ hm) ?_
      intro r he
      apply no (π⁻¹ • r)
      apply smul_left_cancel π
      simpa [fix a ha] using he
    | collect h₁ h₂ =>
      have hj := NomSepAlg.join_smul π h₁
      rw [smul_runTok, fix t ht, hp π fix, ← h.part π fix] at hj
      simp only [Finset.map_empty, MvLbl.smul_node, Lbl.smul_join, fix a ha]
      exact .collect hj (NomSepAlg.join_smul π h₂)
  · intro _ _ _ _ _ _ hm
    cases hm with
    | follow hm _ => exact h.known _ _ _ _ _ _ hm
    | collect => exact Finset.Subset.refl _
  · intro s _ _ _ _ _ _ hs hq hm
    cases hm with
    | follow hm _ =>
      obtain ⟨hq', hl⟩ := h.made _ _ _ _ _ _ _ hs (fun π fix => Sum.inl.inj (hq π fix)) hm
      exact ⟨fun π fix => congrArg Sum.inl (hq' π fix), hl⟩
    | @collect q b r g' h₁ h₂ =>
      let Z := s ∪ ∅ ∪ supp r
      have hz : s ⊆ Z := Finset.subset_union_left.trans Finset.subset_union_left
      have hr : Supports (↑Z : Set A) r := (supp_supports r).mono Finset.subset_union_right
      constructor
      · intro π fix
        have fixD := fun i hi => fix i (hz (hs hi))
        have hq' : π • q = q := Sum.inl.inj (hq π (fun i hi => fix i (hz hi)))
        have hj := NomSepAlg.join_smul π h₁
        rw [← h.part π fixD, hq', smul_runTok, fixD t ht, hp π fixD] at hj
        have hk := NomSepAlg.join_smul π h₂
        rw [join_func hj h₁, hr π fix] at hk
        change Sum.inr (π • r, π • g') = Sum.inr (r, g')
        rw [hr π fix, join_func hk h₂]
      · intro π fix
        rw [MvLbl.smul_node, Lbl.smul_join, fix a (hz (hs ha)), hr π fix]
  · intro _ _ _ _ _ _ hm
    cases hm with
    | follow hm _ => exact h.fresh _ _ _ _ _ _ hm
    | collect => exact Finset.Subset.refl _

theorem start (h : Start E D T t p (some φ) q) (a : A) :
    Start (probe E t a φ) (insert a D) (T.thIns a (φ, .running)) a p (some φ) (.inl q) := by
  have sub := Finset.subset_insert a D
  have ha := Finset.mem_insert_self a D
  have hp : Supports (↑(insert a D) : Set A) φ := (supp_supports φ).mono ((h.tok φ rfl).trans sub)
  refine ⟨named (h.env.mono sub) (sub h.id) ha hp, ha, ?_, h.part.trans sub,
    fun Q he => (h.tok Q he).trans sub, fun π fix => congrArg Sum.inl (h.state.mono sub π fix)⟩
  apply Tbl.supports_thIns (h.tbl.mono sub) ha
  intro π fix
  exact Prod.ext (hp π fix) rfl

end SSA.Refinement.StopTransfer.Proofs
