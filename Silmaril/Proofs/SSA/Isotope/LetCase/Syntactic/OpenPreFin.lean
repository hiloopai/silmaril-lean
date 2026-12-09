module

public import Silmaril.SSA.Isotope.LetCase.Syntactic.OpenPreFin.Defs
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Syntactic.OpenPreProd

/-! # Proofs: pure generators with finite inputs over name-resolved free contexts

#8192/#8198's transport (`OpenPreProdProofs`), now parametric in the purity
test, instantiated at `PreFin.FinEff.pure`:
- the family's own theory and `PrSig`'s full primitive preorder theory have the
  same refinements and the same models. The extra axioms on the generator keys
  have a trivial fibre, so they are reflexive, by derivation reflexivity and by
  typing coherence (`refine_prod_to_fam`, `openValid_prod_iff_fam`);
- closed completeness at `FinEff.pure` is the closed `PreFin.refinement_iff_valid`
  (`closed_complete`);
- the typed pullback of the closed family axioms and the direct open family
  axioms generate the same refinement (`direct_of_pullback`,
  `pullback_of_direct`).
-/

public section

set_option backward.isDefEq.respectTransparency false

namespace Silmaril.Isotope.LetCase.Syntactic.OpenPreFinProofs

open CategoryTheory
open Silmaril.Isotope.LetCase.LocallyNameless (HasType Derivation Refinement Tm AbortSequence)
open Silmaril.Isotope.LetCase.Semantics.Categorical (TypingCoherent)
open Structural.Finite.Stop.PureAtom.PreProd (PrSig PTy prodTheory)
open Structural.Finite.Stop.PureAtom.PreEnum (ETy)
open Structural.Finite.Stop.PureAtom.PreFin (FTy)
open Structural.Finite.Stop.PureAtom.PreFin (FinSig finTheory FinEff FinP finsrc fintrg)
open OpenPreProd (openProdTheory)
open OpenPreFin (openFinTheory)

variable {G : Type} {α : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {K : Type} {P : K → Type}
  {src trg : K → Ty α} {J : ETy} {din : J.Idx → FTy} {dout : J.Idx → Ty α} [∀ k, Preorder (P k)]

local notation "Σ'" => FinSig G gsrc gtrg K P src trg J din dout
local notation "Γ₀" => (Ctx.nil : Ctx Empty (Ty α))
local notation "Qf₀" => finTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg) (J := J) (din := din) (dout := dout)
local notation "Qp₀" => prodTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ J.Idx)
  (P := FinP J P) (src := finsrc din src) (trg := fintrg dout trg)

section Theories

variable {ν : Type} [DecidableEq ν]

local notation "Qfo" => openFinTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg) (J := J) (din := din) (dout := dout) (ν := ν)
local notation "Qpo" => openProdTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ J.Idx)
  (P := FinP J P) (src := finsrc din src) (trg := fintrg dout trg) (ν := ν)

/-- The family axioms are axioms of the full primitive theory. -/
theorem fam_to_prod {Γ : Ctx ν (Ty α)} {m : Nat} {γ : BoundCtx (Ty α) m} {x y : Tm ν Σ' m}
    {B : Ty α} (h : Qfo γ x y B ∨ AbortSequence Γ γ x y B) : Qpo γ x y B ∨ AbortSequence Γ γ x y B := by
  rcases h with ⟨k, p, q, t, hpq, rfl, rfl⟩ | h
  · exact Or.inl ⟨.inl k, p, q, t, hpq, rfl, rfl⟩
  · exact Or.inr h

/-- **The full primitive theory derives no more**: its generator-key axioms are
reflexive. -/
theorem refine_prod_to_fam {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α}
    (h : Refinement FinEff.pure Γ (fun γ x y B => Qpo γ x y B ∨ AbortSequence Γ γ x y B) β a b A) :
    Refinement FinEff.pure Γ (fun γ x y B => Qfo γ x y B ∨ AbortSequence Γ γ x y B) β a b A := by
  refine Refinement.bind (fun {m γ' x y B} r ha hb => ?_) h
  rcases r with ⟨key, p, q, t, hpq, rfl, rfl⟩ | r
  · cases key with
    | inl k => exact .primitive (Or.inl ⟨k, p, q, t, hpq, rfl, rfl⟩) ha hb
    | inr j =>
      cases p
      cases q
      exact Refinement.refl ha
  · exact .primitive (Or.inr r) ha hb

theorem refine_iff_prod_fam {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α} :
    Refinement FinEff.pure Γ (fun γ x y B => Qpo γ x y B ∨ AbortSequence Γ γ x y B) β a b A ↔
      Refinement FinEff.pure Γ (fun γ x y B => Qfo γ x y B ∨ AbortSequence Γ γ x y B) β a b A :=
  ⟨refine_prod_to_fam, fun h => h.monotone fam_to_prod⟩

/-- **The two theories have the same models**: in a model of the class, the
generator-key axioms hold by typing coherence. -/
theorem openValid_prod_iff_fam {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α} (da : Derivation Σ' Γ β a A) (db : Derivation Σ' Γ β b A) :
    OpenElgotValid FinEff.pure Γ Qpo da db ↔ OpenElgotValid FinEff.pure Γ Qfo da db := by
  constructor
  · intro hv V C _ _ _ _ _ _ _ _ _ _ _ _ J' _ _ M _ ord L coh₀ shared pure hOpen
    refine hv J' M ord L coh₀ shared pure (fun {m γ x y B} hr dx dy => ?_)
    rcases hr with ⟨key, p, q, t, hpq, rfl, rfl⟩
    cases key with
    | inl k => exact hOpen ⟨k, p, q, t, hpq, rfl, rfl⟩ dx dy
    | inr j =>
      cases p
      cases q
      let _ := ord
      have cohC : TypingCoherent J' M ν Σ' :=
        OpenPreorderProofs.coherent_open J' M (OpenPreorderProofs.coherent_closed J' M coh₀)
      rw [Semantics.Categorical.Embedded.denote_derivation,
        Semantics.Categorical.Embedded.denote_derivation, cohC dx dy]
  · intro hv V C _ _ _ _ _ _ _ _ _ _ _ _ J' _ _ M _ ord L coh₀ shared pure hOpen
    exact hv J' M ord L coh₀ shared pure (fun {m γ x y B} hr dx dy => by
      rcases hr with ⟨k, p, q, t, hpq, rfl, rfl⟩
      exact hOpen ⟨.inl k, p, q, t, hpq, rfl, rfl⟩ dx dy)

end Theories

/-- **Closed completeness at `FinEff.pure`** for the full primitive theory, from
the closed `PreFin` theorem. -/
theorem closed_complete {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (da : Derivation Σ' Γ₀ β a A) (db : Derivation Σ' Γ₀ β b A)
    (hv : LetIter.Semantics.Categorical.Ordered.OrderedLocallySmallValidity FinEff.pure
      (Ordered.embedTheory Qp₀) (Morphism.CaseIter.derivation da)
      (Morphism.CaseIter.derivation db)) :
    Refinement FinEff.pure Γ₀ (Ordered.caseTheory Qp₀) β a b A := by
  have hf : LetIter.Semantics.Categorical.Ordered.OrderedLocallySmallValidity FinEff.pure
      (Ordered.embedTheory Qf₀) (Morphism.CaseIter.derivation da)
      (Morphism.CaseIter.derivation db) := by
    intro V C _ _ _ _ _ _ _ _ _ _ _ _ J' _ _ M _ ord L coh₀ shared pure hR
    refine hv J' M ord L coh₀ shared pure (fun {m γ x y B} hr dx dy => ?_)
    obtain ⟨x₀, y₀, ⟨key, p, q, t, hpq, rfl, rfl⟩, rfl, rfl⟩ := hr
    cases key with
    | inl k => exact hR ⟨_, _, ⟨k, p, q, t, hpq, rfl, rfl⟩, rfl, rfl⟩ dx dy
    | inr j =>
      cases p
      cases q
      let _ := ord
      rw [coh₀ dx dy]
  exact ((Structural.Finite.Stop.PureAtom.PreFin.refinement_iff_valid da db).2 hf).monotone
    (fun h => by
      rcases h with ⟨k, p, q, t, hpq, rfl, rfl⟩ | h
      · exact Or.inl ⟨.inl k, p, q, t, hpq, rfl, rfl⟩
      · exact Or.inr h)

section Pullback

variable {ν : Type} [DecidableEq ν]

local notation "Qfo" => openFinTheory (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg) (J := J) (din := din) (dout := dout) (ν := ν)

/-- The typed pure interpretation of the closed family axioms is contained in
the direct open family axioms. -/
theorem direct_of_pullback {Γ : Ctx ν (Ty α)} {m : Nat} {γ : BoundCtx (Ty α) m}
    {x y : Tm ν Σ' m} {B : Ty α} (h : openTheory FinEff.pure Qf₀ Γ γ x y B) :
    Qfo γ x y B ∨ AbortSequence Γ γ x y B := by
  rcases h with h | h
  · cases h with
    | interp h₀ _ _ _ _ =>
      obtain ⟨k, p, q, t, hpq, rfl, rfl⟩ := h₀
      exact Or.inl ⟨k, p, q, _, hpq, rfl, rfl⟩
  · exact Or.inr h

/-- The direct open family axioms are derivable from the typed pure
interpretation of the closed ones, by sequencing the argument. -/
theorem pullback_of_direct {Γ : Ctx ν (Ty α)} {n : Nat} {β : BoundCtx (Ty α) n}
    {a b : Tm ν Σ' n} {A : Ty α}
    (h : Refinement FinEff.pure Γ (fun γ x y B => Qfo γ x y B ∨ AbortSequence Γ γ x y B) β a b A) :
    Refinement FinEff.pure Γ (openTheory FinEff.pure Qf₀ Γ) β a b A := by
  refine Refinement.bind (fun {m γ' x y B} r ha hb => ?_) h
  rcases r with ⟨k, p, q, t, hpq, rfl, rfl⟩ | r
  · cases ha with
    | op ht =>
      have inst : openTheory FinEff.pure Qf₀ Γ (γ'.snoc (src k)) (.op (FinSig.eprim k p : Σ') (.bv 0))
          (.op (FinSig.eprim k q : Σ') (.bv 0)) (trg k) :=
        Or.inl (OpenInstance.interp (β₀ := BoundCtx.nil.snoc (src k)) (σ := fun _ => .bv 0)
          (show Qf₀ (BoundCtx.nil.snoc (src k)) (.op (FinSig.eprim k p : Σ') (.bv 0))
            (.op (FinSig.eprim k q : Σ') (.bv 0)) (trg k) from ⟨k, p, q, .bv 0, hpq, rfl, rfl⟩)
          (.op .bv) (.op .bv) (fun i => Fin.cases .bv (fun j => j.elim0) i) (fun _ => .bv))
      have step : Refinement FinEff.pure Γ (openTheory FinEff.pure Qf₀ Γ) γ'
          (.let₁ t (.op (FinSig.eprim k p : Σ') (.bv 0))) (.let₁ t (.op (FinSig.eprim k q : Σ') (.bv 0)))
          (trg k) :=
        Refinement.let₁ (Refinement.refl ht) (.primitive inst (.op .bv) (.op .bv))
      exact (Refinement.equiv (OpenPreProdProofs.op_seq_at FinEff.pure ht)).trans
        (step.trans (Refinement.equiv
          (OpenPreProdProofs.op_seq_at FinEff.pure (f := (FinSig.eprim k q : Σ')) ht).symm))
  · exact .primitive (Or.inr r) ha hb

end Pullback

end Silmaril.Isotope.LetCase.Syntactic.OpenPreFinProofs
