module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTable.Elim
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Reflect
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Proofs: truth-table models and Elgot conservativity with a Boolean discriminator

- `tableModel tt` is in the ordered strong Elgot class at `TEff.pure` for every
  truth table `tt`: typing coherent, `d` denotes `J.map` of the table, the
  generators are value maps, and the axioms hold by inclusion of downsets. So
  validity includes `trun tt` runs (`trun_le_of_valid`);
- on `d`-free terms, `trun tt` is `PreProd.ocrun`, where `d` would be a request
  (`trun_eq_ocrun`);
- `run_elim`: the run of `t` at the table `tt` is the run of `tAbs 0 t` with the
  slot at `(tt.1, tt.2)`;
- `refine_mono_table`: refinement at `PrSig`'s test `false` is refinement at
  `TEff.pure`;
- `refine_of_trun`: inclusion at all four truth tables covers every value of
  the slot, so `PreProd`'s readback gives the body refinement, which
  `let x = table in _` reassembles.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableProofs

open CategoryTheory
open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open PreProd (PrSig PTy)
open PreTable

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg
local notation "TM" => tableModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg)
local notation "OM" => PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := Option K)
  (P := TP P) (src := tsrc src) (trg := ttrg trg)
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg)))
local notation "MT" => ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg))
local notation "Qd" => Ordered.caseTheory (tableTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg))
local notation "Qp" => Ordered.caseTheory (PreProd.prodTheory (G := G) (gsrc := gsrc)
  (gtrg := gtrg) (K := Option K) (P := TP P) (src := tsrc src) (trg := ttrg trg))

/-! ## The truth-table models -/

theorem tag_eval_of {tt : Bool × Bool} {f : Σ'} (hf : isDisc f = false) (x : CVal α Σ' (instrSrc f)) :
    Isotope.Semantics.InstructionModel.eval (TM tt) f x =
      Isotope.Semantics.InstructionModel.eval OM f x := by
  cases f with
  | gen g => rfl
  | prim key p =>
    cases key with
    | none => cases hf
    | some k => rfl

theorem tag_eval_disc (tt : Bool × Bool) (x : CVal α Σ' BTy) :
    Isotope.Semantics.InstructionModel.eval (TM tt) (TSig.disc : Σ') x = pure (tableFun tt x) :=
  rfl

omit [∀ k, Preorder (P k)] in
theorem eff_not_pure (k : K) (p : P k) : ¬ IsPure TEff.pure (TSig.eprim k p : Σ') := by
  intro h
  cases h

theorem tag_respectsPure (tt : Bool × Bool) :
    Isotope.Semantics.InstructionModel.RespectsPure (ε := TEff) (TM tt) := by
  intro f h
  cases f with
  | gen g => exact ⟨PreProdProofs.genVal g, fun _ => rfl⟩
  | prim key p =>
    cases key with
    | none => exact ⟨tableFun tt, fun _ => rfl⟩
    | some k => exact (eff_not_pure k p h).elim

/-- Repaired equations at `TEff.pure` are sound in the truth-table models. -/
theorem trun_of_abortEquiv (tt : Bool × Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : AbortEquiv TEff.pure Γ₀ β t u A) (ρ : BoundEnv (CVal α Σ') β) :
    trun tt d ρ = trun tt e ρ := by
  classical
  have := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (fun _ : α => Code Σ') (TM tt)
    (tag_respectsPure tt) h.toLetIter (Morphism.CaseIter.derivation d)
    (Morphism.CaseIter.derivation e) ρ
  simp only [Morphism.CaseIter.denote_derivation] at this
  exact this

/-- **On `d`-free terms a truth-table model is the request model.** -/
theorem trun_eq_ocrun (tt : Bool × Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (hd : TFree t) (ρ : BoundEnv (CVal α Σ') β) :
    trun tt d ρ = PreProd.ocrun d ρ := by
  induction d with
  | fv => rfl
  | bv => rfl
  | unit => rfl
  | op _ ih =>
    simp only [trun, PreProd.ocrun] at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hd.2]
    apply bind_congr
    intro x
    exact tag_eval_of hd.1 x
  | inl _ ih | inr _ ih | abort _ ih =>
    simp only [trun, PreProd.ocrun] at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hd]
  | pair _ _ left right =>
    simp only [trun, PreProd.ocrun] at left right ⊢
    simp only [LocallyNameless.Derivation.denote, left hd.1, right hd.2]
  | let₁ _ _ producer body =>
    simp only [trun, PreProd.ocrun] at producer body ⊢
    simp only [LocallyNameless.Derivation.denote, producer hd.1]
    apply bind_congr
    intro value
    exact body hd.2 _
  | let₂ _ _ producer body =>
    simp only [trun, PreProd.ocrun] at producer body ⊢
    simp only [LocallyNameless.Derivation.denote, producer hd.1]
    apply bind_congr
    intro value
    exact body hd.2 _
  | case _ _ _ scrutinee left right =>
    simp only [trun, PreProd.ocrun] at scrutinee left right ⊢
    simp only [LocallyNameless.Derivation.denote, scrutinee hd.1]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Σ') _ _ value with
    | inl a => exact left hd.2.1 _
    | inr c => exact right hd.2.2 _

theorem tag_coherent (tt : Bool × Bool) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    TypingCoherent (ν := Empty) JT MT Σ' := by
  classical
  exact typingCoherent_ofType (ν := Empty) (fun _ : α => Code Σ') (TM tt)

/-- In a truth-table model, `d` and the generators are value maps. -/
theorem tag_pureInstr (tt : Bool × Bool) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    ∀ f : Σ', IsPure TEff.pure f → ∃ p : (MT).obj (instrSrc f) ⟶ (MT).obj (instrTrg f),
      InstructionModel.denote (J := JT) (M := MT) f = (JT).map p := by
  let _ := ofInstructionModel (CVal α Σ') (TM tt)
  intro f hf
  obtain ⟨g, hg⟩ := tag_respectsPure tt f hf
  refine ⟨TypeCat.ofHom g, ?_⟩
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x
  exact hg x

/-- **The truth-table models satisfy every axiom.** -/
theorem tag_sound (tt : Bool × Bool) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      Ordered.embedTheory tableTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy := by
  let _ := ofInstructionModel (CVal α Σ') (TM tt)
  intro m γ x y B ⟨a, c, ⟨k, p, q, t, hpq, ha, hc⟩, hx, hy⟩ dx dy
  subst ha hc hx hy
  have h := dx.toHasType
  change LetIter.LocallyNameless.HasType Σ' Γ₀ γ (.op (TSig.eprim k p) (Morphism.CaseIter.embed t)) B
    at h
  cases h with
  | op ht =>
    obtain ⟨dt⟩ := LetIter.LocallyNameless.Derivation.ofHasType ht
    rw [tag_coherent tt dx (.op dt), tag_coherent tt dy (.op (f := (TSig.eprim k q : Σ')) dt)]
    exact traceLaws.comp_mono le_rfl (fun z => PreProdProofs.oeval_mono (k := some k) hpq z)

omit [∀ k, Preorder (P k)] in
private theorem boundEnv_surjective {n : Nat} (β : BoundCtx (Ty α) n) :
    Function.Surjective (boundEnv (CVal α Σ') (β := β)) := by
  induction β with
  | nil =>
    intro ρ
    exact ⟨PUnit.unit, funext (fun i => i.elim0)⟩
  | @snoc _ β A ih =>
    intro ρ
    obtain ⟨packed, equal⟩ := ih (fun i => ρ i.succ)
    refine ⟨(packed, ρ 0), ?_⟩
    rw [boundEnv_snoc, equal]
    exact funext (Fin.cases rfl (fun _ => rfl))

theorem tag_arrow_apply (tt : Bool × Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (packed : boundObj MT β) :
    let _ := ofInstructionModel (CVal α Σ') (TM tt)
    (denote JT MT (Morphism.CaseIter.derivation d)).of (PUnit.unit, packed) =
      trun tt d (boundEnv (CVal α Σ') packed) := by
  intro _
  refine (denoteOfType_eq (Γ := Γ₀) (CVal α Σ') (TM tt) (Morphism.CaseIter.derivation d)
    PUnit.unit packed).trans ?_
  simp only [Morphism.CaseIter.denote_derivation, trun]
  congr 1
  funext x
  exact x.elim

/-- Validity at `TEff.pure` includes the runs of every truth-table model. -/
theorem trun_le_of_valid (tt : Bool × Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hv : OrderedLocallySmallValidity TEff.pure (Ordered.embedTheory (tableTheory (G := G)
      (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (CVal α Σ') β) : Tagged.outcomes (trun tt d ρ) ⊆ Tagged.outcomes (trun tt e ρ) := by
  classical
  let _ := ofInstructionModel (CVal α Σ') (TM tt)
  have hle := hv JT MT (fun X Y => traceHomPreorder X Y) traceLaws (tag_coherent tt)
    (fun _ _ => ⟨rfl, rfl⟩) (tag_pureInstr tt) (tag_sound tt)
  obtain ⟨packed, hpacked⟩ := boundEnv_surjective β ρ
  have hin := hle (PUnit.unit, packed)
  rw [tag_arrow_apply tt d packed, tag_arrow_apply tt e packed, hpacked] at hin
  exact hin

/-! ## Elimination in the runs -/

/-- The derivation of the abstracted body. -/
noncomputable def absDerivation {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) :
    Derivation Σ' Γ₀ (Δ.snoc TabTy) (tAbs 0 t) A :=
  Classical.choice (Derivation.ofHasType
    (tAbs_typed d.toHasType 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)))

/-- The table derivation. -/
abbrev tableDer {n : Nat} {Δ : BoundCtx (Ty α) n} : Derivation Σ' Γ₀ Δ (table (n := n)) TabTy :=
  .pair (.op (f := (TSig.disc : Σ')) (.inl .unit)) (.op (f := (TSig.disc : Σ')) (.inr .unit))

theorem trun_table (tt : Bool × Bool) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) : trun tt (tableDer (Δ := Δ)) ρ = pure (tabVal tt) := by
  change ((((pure PUnit.unit >>= fun x => pure (Sum.inl x)) >>=
      Isotope.Semantics.InstructionModel.eval (TM tt) (TSig.disc : Σ')) >>= fun a =>
    ((pure PUnit.unit >>= fun x => pure (Sum.inr x)) >>=
      Isotope.Semantics.InstructionModel.eval (TM tt) (TSig.disc : Σ')) >>= fun c =>
    pure (a, c)) : CObs α Σ' (CVal α Σ' TabTy)) = _
  simp only [pure_bind, tag_eval_disc]
  rfl

/-- **The run of `t` at the table `tt` is the run of its body with the slot at
`tt`.** -/
theorem run_elim (tt : Bool × Bool) {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (ρ : BoundEnv (CVal α Σ') Δ) :
    trun tt d ρ = PreProd.ocrun (absDerivation d) (ρ.snoc (tabVal tt)) := by
  rw [trun_of_abortEquiv tt d (.let₁ tableDer (absDerivation d))
    (Refinement.equiv (elim_equiv d.toHasType)) ρ]
  rw [← trun_eq_ocrun tt (absDerivation d) (tAbs_dfree 0 t)]
  change (trun tt tableDer ρ >>= fun x => trun tt (absDerivation d) (ρ.snoc x)) = _
  rw [trun_table, pure_bind]

/-! ## Transport and completeness -/

omit [∀ k, Preorder (P k)] in
theorem pure_incl (f : Σ') (h : IsPure false f) : IsPure TEff.pure f := by
  cases f with
  | gen g => rfl
  | prim key p => cases h

/-- **Refinement at `PrSig`'s test `false` is refinement at `TEff.pure`.** -/
theorem refine_mono_table {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : Refinement false Γ₀ Qp β a b A) : Refinement TEff.pure Γ₀ Qd β a b A := by
  induction h with
  | equiv h => exact .equiv (ProdCallsProofs.equiv_mono pure_incl h)
  | primitive law ha hb =>
    rcases law with ⟨key, p, q, t, hpq, rfl, rfl⟩ | law
    · cases key with
      | none =>
        cases p
        cases q
        exact Refinement.refl ha
      | some k => exact .primitive (Or.inl ⟨k, p, q, t, hpq, rfl, rfl⟩) ha hb
    · exact .primitive (Or.inr law) ha hb
  | trans _ _ iha ihb => exact .trans iha ihb
  | op _ ih => exact .op ih
  | let₁ _ _ iha ihb => exact .let₁ iha ihb
  | pair _ _ iha ihb => exact .pair iha ihb
  | let₂ _ _ iha ihb => exact .let₂ iha ihb
  | inl _ ih => exact .inl ih
  | inr _ ih => exact .inr ih
  | case _ _ _ ihe ihl ihr => exact .case ihe ihl ihr
  | abort _ ih => exact .abort ih

omit [∀ k, Preorder (P k)] in
private theorem slot_cases {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ' : BoundEnv (CVal α Σ') (Δ.snoc TabTy)) :
    ∃ (ρ : BoundEnv (CVal α Σ') Δ) (tt : Bool × Bool), ρ' = ρ.snoc (tabVal tt) := by
  refine ⟨fun i => ρ' i.succ, ?_⟩
  have h0 : ∀ v : CVal α Σ' BTy, ∃ b, v = tagVal b := fun v => by
    rcases v with ⟨⟩ | ⟨⟩
    · exact ⟨true, rfl⟩
    · exact ⟨false, rfl⟩
  obtain ⟨b₁, h₁⟩ := h0 (ρ' 0).1
  obtain ⟨b₂, h₂⟩ := h0 (ρ' 0).2
  refine ⟨(b₁, b₂), funext fun i => ?_⟩
  cases i using Fin.cases with
  | zero => exact Prod.ext h₁ h₂
  | succ i => rfl

/-- **Readback from the truth-table models**, at every bound context: inclusion
of the runs at all four truth tables implies refinement at `TEff.pure`. -/
theorem refine_of_trun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (tt : Bool × Bool) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (trun tt d ρ) ⊆ Tagged.outcomes (trun tt e ρ)) :
    Refinement TEff.pure Γ₀ Qd Δ t u A := by
  have body : Refinement false Γ₀ Qp (Δ.snoc TabTy) (tAbs 0 t) (tAbs 0 u) A := by
    apply PreProd.refine_of_ocrun (absDerivation d) (absDerivation e)
    intro ρ'
    obtain ⟨ρ, tt, rfl⟩ := slot_cases ρ'
    rw [← run_elim tt d ρ, ← run_elim tt e ρ]
    exact le tt ρ
  have hd : HasType Σ' Γ₀ Δ (table (n := n)) TabTy := table_typed
  exact (Refinement.equiv (elim_equiv d.toHasType)).trans
    ((Refinement.let₁ (Refinement.refl hd) (refine_mono_table body)).trans
      (Refinement.equiv (elim_equiv e.toHasType).symm))

/-- **Completeness with a Boolean discriminator**, at every bound context. -/
theorem refinement_of_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (hv : OrderedLocallySmallValidity TEff.pure (Ordered.embedTheory (tableTheory (G := G)
      (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)) :
    Refinement TEff.pure Γ₀ Qd Δ t u A :=
  refine_of_trun d e (fun tt ρ => trun_le_of_valid tt d e hv ρ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTableProofs
