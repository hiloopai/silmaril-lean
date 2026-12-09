module

public import Silmaril.SSA.Isotope.LetCase.Ordered.Identify.Defs
public import Silmaril.SSA.Isotope.LetCase.Ordered.Thms
public import Silmaril.Raw.SSA.Isotope.Morphism.Instructions.LetIter
public import Silmaril.Proofs.SSA.Isotope.LetCase.Ordered

/-! # Proofs: ordered Elgot conservativity for identification theories

The collapse is a signature map with identity types and effects (`sigMap`).
It sends every instance of the substitution closure of an identification
theory to a diagonal pair (`closure_collapse`), and abort sequencing to abort
sequencing. Compiled refinement over the identification theory therefore
collapses to compiled refinement over the empty theory (`collapse_compiled`).
#7938's empty-theory conservativity then gives repaired equality of the
collapsed terms. A term and its collapse are related both ways by the
identification theory (`collapse_refines`).
-/

public section

namespace Silmaril.Isotope.LetCase.Ordered.IdentifyProofs

open Silmaril.Isotope.LetCase.LocallyNameless (AbortEquiv Derivation HasType Refinement TypedRelation Tm)
open LetIter.Semantics.Categorical.Syntactic (repairedTheory)
open LetIter.Semantics.Categorical.Ordered (substClosure OrderedLocallySmallValidity)
open Identify
open scoped LetSeq.StraightLine.Structural

variable {α Φ : Type} [HasTy Φ (Ty α)]

local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))

/-- The collapse as a signature map with identity types and effects. -/
def sigMap (c : Collapse (α := α) Φ) : Morphism.SignatureMap Φ Φ (Ty α) (Ty α) Bool Bool where
  instr := c.map
  ty := id
  eff := id
  source := c.source
  target := c.target
  effect _ := rfl

instance (c : Collapse (α := α) Φ) : (sigMap c).PreservesProducts := ⟨rfl, fun _ _ => rfl⟩
instance (c : Collapse (α := α) Φ) : (sigMap c).PreservesSums := ⟨rfl, fun _ _ => rfl⟩

omit [HasTy Φ (Ty α)] in
theorem embed_mapInstr (g : Φ → Φ) {n : Nat} (t : Tm Empty Φ n) :
    Morphism.CaseIter.embed (Tm.mapInstr g t) =
      LetIter.LocallyNameless.Tm.mapInstr g (Morphism.CaseIter.embed t) := by
  induction t with
  | fv | bv | unit => rfl
  | op _ _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [Tm.mapInstr, Morphism.CaseIter.embed, LetIter.LocallyNameless.Tm.mapInstr, ih]
  | let₁ _ _ iha ihb | pair _ _ iha ihb | let₂ _ _ iha ihb =>
    simp only [Tm.mapInstr, Morphism.CaseIter.embed, LetIter.LocallyNameless.Tm.mapInstr, iha, ihb]
  | case _ _ _ ihe ihl ihr =>
    simp only [Tm.mapInstr, Morphism.CaseIter.embed, LetIter.LocallyNameless.Tm.mapInstr, ihe, ihl, ihr]

/-- The identification theory is closed under arbitrary bound substitution. -/
theorem identTheory_bsubst (c : Collapse (α := α) Φ) {n m : Nat}
    {β : BoundCtx (Ty α) n} {β' : BoundCtx (Ty α) m} {a b : Tm Empty Φ n} {A : Ty α}
    (σ : Fin n → Tm Empty Φ m) (h : identTheory c β a b A) :
    identTheory c β' (Tm.bsubst σ a) (Tm.bsubst σ b) A := by
  obtain ⟨f, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := h
  · exact ⟨f, Tm.bsubst σ t, Or.inl ⟨rfl, rfl⟩⟩
  · exact ⟨f, Tm.bsubst σ t, Or.inr ⟨rfl, rfl⟩⟩

/-- Every instance of the substitution closure collapses to a diagonal pair. -/
theorem closure_collapse (c : Collapse (α := α) Φ) {n : Nat} {β : BoundCtx (Ty α) n}
    {x y : LetIter.LocallyNameless.Tm Empty Φ n} {A : Ty α}
    (h : substClosure false (embedTheory (identTheory c)) β x y A) :
    LetIter.LocallyNameless.Tm.mapInstr c.map x = LetIter.LocallyNameless.Tm.mapInstr c.map y := by
  obtain ⟨m, β', a, b, σ, ⟨a₀, b₀, hr, rfl, rfl⟩, _, _, _, rfl, rfl⟩ := h
  obtain ⟨f, t, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ := hr <;>
    simp [LetIter.LocallyNameless.Tm.mapInstr_bsubst, Morphism.CaseIter.embed, c.idem]

/-- **Compiled refinement over an identification theory collapses to compiled
refinement over the empty theory.** -/
theorem collapse_compiled (c : Collapse (α := α) Φ) {n : Nat} {β : BoundCtx (Ty α) n}
    {t u : Tm Empty Φ n} {A : Ty α}
    (h : LetIter.LocallyNameless.Refinement false Γ₀
      (repairedTheory (substClosure false (embedTheory (identTheory c)))) β
      (Morphism.CaseIter.embed t) (Morphism.CaseIter.embed u) A) :
    LetIter.LocallyNameless.Refinement false Γ₀
      (repairedTheory (substClosure false (embedTheory (emptyCase (τ := Ty α) (Φ := Φ))))) β
      (Morphism.CaseIter.embed (collapse c t)) (Morphism.CaseIter.embed (collapse c u)) A := by
  have h' := LetIter.LocallyNameless.Refinement.mapInstr (sigMap c)
    (Q := fun β x y A => x = y ∨ LetIter.LocallyNameless.AbortSequence Γ₀ β x y A)
    (fun r => by
      rcases r with r | r
      · exact Or.inl (closure_collapse c r)
      · right
        cases r with
        | sequence ha => exact .sequence (ha.mapInstr (sigMap c))
        | unsequence ha => exact .unsequence (ha.mapInstr (sigMap c))) h
  simp only [sigMap, Ctx.mapTypes_id, BoundCtx.mapTypes_id, id] at h'
  rw [embed_mapInstr, embed_mapInstr]
  refine LetIter.LocallyNameless.Refinement.bind (fun r ha hb => ?_) h'
  rcases r with rfl | r
  · exact .refl ha
  · exact .primitive (Or.inr r) ha hb

theorem collapse_hasType (c : Collapse (α := α) Φ) {n : Nat} {β : BoundCtx (Ty α) n}
    {t : Tm Empty Φ n} {A : Ty α} (ht : HasType Φ Γ₀ β t A) : HasType Φ Γ₀ β (collapse c t) A := by
  simpa [sigMap] using ht.mapInstr (sigMap c)

/-- A term and its collapse refine each other over the identification theory. -/
theorem collapse_refines (c : Collapse (α := α) Φ) {n : Nat} {β : BoundCtx (Ty α) n}
    {t : Tm Empty Φ n} {A : Ty α} (ht : HasType Φ Γ₀ β t A) :
    Refinement false Γ₀ (caseTheory (identTheory c)) β t (collapse c t) A ∧
      Refinement false Γ₀ (caseTheory (identTheory c)) β (collapse c t) t A := by
  induction ht with
  | fv h => simp [Ctx.lookup] at h
  | bv => exact ⟨.refl .bv, .refl .bv⟩
  | @op _ β a f ha ih =>
    have hca := collapse_hasType c ha
    have hop : HasType Φ Γ₀ β (.op f (collapse c a)) (instrTrg f) := .op hca
    have hopc : HasType Φ Γ₀ β (.op (c.map f) (collapse c a)) (instrTrg f) := by
      have := HasType.op (Φ := Φ) (Γ := Γ₀) (β := β) (f := c.map f) ((c.source f).symm ▸ hca)
      rwa [c.target] at this
    exact ⟨(Refinement.op ih.1).trans (.primitive (Or.inl ⟨f, _, Or.inl ⟨rfl, rfl⟩⟩) hop hopc),
      (Refinement.primitive (Or.inl ⟨f, _, Or.inr ⟨rfl, rfl⟩⟩) hopc hop).trans (Refinement.op ih.2)⟩
  | let₁ _ _ iha ihb => exact ⟨.let₁ iha.1 ihb.1, .let₁ iha.2 ihb.2⟩
  | unit => exact ⟨.refl .unit, .refl .unit⟩
  | pair _ _ iha ihb => exact ⟨.pair iha.1 ihb.1, .pair iha.2 ihb.2⟩
  | let₂ _ _ iha ihb => exact ⟨.let₂ iha.1 ihb.1, .let₂ iha.2 ihb.2⟩
  | inl _ ih => exact ⟨.inl ih.1, .inl ih.2⟩
  | inr _ ih => exact ⟨.inr ih.1, .inr ih.2⟩
  | case _ _ _ ihe ihl ihr => exact ⟨.case ihe.1 ihl.1 ihr.1, .case ihe.2 ihl.2 ihr.2⟩
  | abort _ ih => exact ⟨.abort ih.1, .abort ih.2⟩

/-- **Ordered Elgot conservativity for an identification theory.** -/
theorem refinement_of_valid (c : Collapse (α := α) Φ) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A)
    (h : OrderedLocallySmallValidity false (embedTheory (identTheory c))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)) :
    Refinement false Γ₀ (caseTheory (identTheory c)) Γ t u A := by
  have hc := collapse_compiled c ((compiled_iff false d e).2 h)
  obtain ⟨dc⟩ := Derivation.ofHasType (collapse_hasType c d.toHasType)
  obtain ⟨ec⟩ := Derivation.ofHasType (collapse_hasType c e.toHasType)
  have hq := OrderedProofs.Stop.conservative_empty dc ec hc
  exact ((collapse_refines c d.toHasType).1.trans (hq.monotone fun s => Or.inr s)).trans
    (collapse_refines c e.toHasType).2

/-- Refinement over an identification theory is repaired equality of collapses. -/
theorem refinement_iff_collapse (c : Collapse (α := α) Φ) {n : Nat} {Γ : BoundCtx (Ty α) n}
    {t u : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ Γ t A) (e : Derivation Φ Γ₀ Γ u A) :
    Refinement false Γ₀ (caseTheory (identTheory c)) Γ t u A ↔
      AbortEquiv false Γ₀ Γ (collapse c t) (collapse c u) A := by
  constructor
  · intro h
    have h' := Refinement.mapInstr (sigMap c)
      (Q := fun β x y A => x = y ∨ LocallyNameless.AbortSequence Γ₀ β x y A)
      (fun r => by
        rcases r with ⟨f, s, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | r
        · exact Or.inl (by simp [sigMap, Tm.mapInstr, c.idem])
        · exact Or.inl (by simp [sigMap, Tm.mapInstr, c.idem])
        · right
          cases r with
          | sequence ha => exact .sequence (ha.mapInstr (sigMap c))
          | unsequence ha => exact .unsequence (ha.mapInstr (sigMap c))) h
    simp only [sigMap, Ctx.mapTypes_id, BoundCtx.mapTypes_id, id] at h'
    refine Refinement.bind (fun r ha hb => ?_) h'
    rcases r with rfl | r
    · exact .refl ha
    · exact .primitive r ha hb
  · intro h
    exact ((collapse_refines c d.toHasType).1.trans (h.monotone fun s => Or.inr s)).trans
      (collapse_refines c e.toHasType).2

end Silmaril.Isotope.LetCase.Ordered.IdentifyProofs
