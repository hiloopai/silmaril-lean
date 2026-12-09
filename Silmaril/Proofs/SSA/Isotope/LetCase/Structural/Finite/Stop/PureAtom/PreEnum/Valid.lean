module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnum.Elim
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Reflect
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Proofs: truth-table models and Elgot conservativity for an enumeration generator

- `enumModel tt` is in the ordered strong Elgot class at `EEff.pure` for every
  truth table `tt : In.Idx → Out.Idx`: typing coherent, `d` denotes `J.map` of
  the table, the generators are value maps, and the axioms hold by inclusion of
  downsets. So validity includes `erun tt` runs (`erun_le_of_valid`);
- on `d`-free terms, `erun tt` is `PreProd.ocrun`, where `d` would be a request
  (`erun_eq_ocrun`);
- `run_elim`: the run of `t` at the table `tt` is the run of `eAbs 0 t` with the
  slot at `tabVal tt id`;
- `slot_cases`: **every value of the table slot is realized** by a truth table;
- `refine_mono_enum`: refinement at `PrSig`'s test `false` is refinement at
  `EEff.pure`;
- `refine_of_erun`: inclusion at every truth table covers every value of the
  slot, so `PreProd`'s readback gives the body refinement, which
  `let x = table in _` reassembles.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumProofs

open CategoryTheory
open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open PreProd (PrSig PTy)
open PreEnum
open PreEnum.ETy

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {In Out : ETy} [∀ k, Preorder (P k)]

local notation "Σ'" => ESig G gsrc gtrg K P src trg In Out
local notation "TM" => enumModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg)
local notation "OM" => PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := Option K)
  (P := EP P) (src := esrc In src) (trg := etrg Out trg)
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (ESig G gsrc gtrg K P src trg In Out)))
local notation "MT" => ofTypeModel (CVal α (ESig G gsrc gtrg K P src trg In Out))
local notation "Qd" => Ordered.caseTheory (enumTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (In := In) (Out := Out))
local notation "Qp" => Ordered.caseTheory (PreProd.prodTheory (G := G) (gsrc := gsrc)
  (gtrg := gtrg) (K := Option K) (P := EP P) (src := esrc In src) (trg := etrg Out trg))

/-! ## The truth-table models -/

theorem tag_eval_of {tt : In.Idx → Out.Idx} {f : Σ'} (hf : isDisc f = false) (x : CVal α Σ' (instrSrc f)) :
    Isotope.Semantics.InstructionModel.eval (TM tt) f x =
      Isotope.Semantics.InstructionModel.eval OM f x := by
  cases f with
  | gen g => rfl
  | prim key p =>
    cases key with
    | none => cases hf
    | some k => rfl

theorem tag_eval_disc (tt : In.Idx → Out.Idx) (x : CVal α Σ' (In.ty (α := α))) :
    Isotope.Semantics.InstructionModel.eval (TM tt) (ESig.disc : Σ') x =
      pure (val (tt (In.toIdx x))) :=
  rfl

omit [∀ k, Preorder (P k)] in
theorem eff_not_pure (k : K) (p : P k) : ¬ IsPure EEff.pure (ESig.eprim k p : Σ') := by
  intro h
  cases h

theorem tag_respectsPure (tt : In.Idx → Out.Idx) :
    Isotope.Semantics.InstructionModel.RespectsPure (ε := EEff) (TM tt) := by
  intro f h
  cases f with
  | gen g => exact ⟨PreProdProofs.genVal g, fun _ => rfl⟩
  | prim key p =>
    cases key with
    | none => exact ⟨fun x => val (tt (In.toIdx x)), fun _ => rfl⟩
    | some k => exact (eff_not_pure k p h).elim

/-- Repaired equations at `EEff.pure` are sound in the truth-table models. -/
theorem erun_of_abortEquiv (tt : In.Idx → Out.Idx) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : AbortEquiv EEff.pure Γ₀ β t u A) (ρ : BoundEnv (CVal α Σ') β) :
    erun tt d ρ = erun tt e ρ := by
  classical
  have := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (fun _ : α => Code Σ') (TM tt)
    (tag_respectsPure tt) h.toLetIter (Morphism.CaseIter.derivation d)
    (Morphism.CaseIter.derivation e) ρ
  simp only [Morphism.CaseIter.denote_derivation] at this
  exact this

/-- **On `d`-free terms a truth-table model is the request model.** -/
theorem erun_eq_ocrun (tt : In.Idx → Out.Idx) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (hd : EFree t) (ρ : BoundEnv (CVal α Σ') β) :
    erun tt d ρ = PreProd.ocrun d ρ := by
  induction d with
  | fv => rfl
  | bv => rfl
  | unit => rfl
  | op _ ih =>
    simp only [erun, PreProd.ocrun] at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hd.2]
    apply bind_congr
    intro x
    exact tag_eval_of hd.1 x
  | inl _ ih | inr _ ih | abort _ ih =>
    simp only [erun, PreProd.ocrun] at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hd]
  | pair _ _ left right =>
    simp only [erun, PreProd.ocrun] at left right ⊢
    simp only [LocallyNameless.Derivation.denote, left hd.1, right hd.2]
  | let₁ _ _ producer body =>
    simp only [erun, PreProd.ocrun] at producer body ⊢
    simp only [LocallyNameless.Derivation.denote, producer hd.1]
    apply bind_congr
    intro value
    exact body hd.2 _
  | let₂ _ _ producer body =>
    simp only [erun, PreProd.ocrun] at producer body ⊢
    simp only [LocallyNameless.Derivation.denote, producer hd.1]
    apply bind_congr
    intro value
    exact body hd.2 _
  | case _ _ _ scrutinee left right =>
    simp only [erun, PreProd.ocrun] at scrutinee left right ⊢
    simp only [LocallyNameless.Derivation.denote, scrutinee hd.1]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Σ') _ _ value with
    | inl a => exact left hd.2.1 _
    | inr c => exact right hd.2.2 _

theorem tag_coherent (tt : In.Idx → Out.Idx) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    TypingCoherent (ν := Empty) JT MT Σ' := by
  classical
  exact typingCoherent_ofType (ν := Empty) (fun _ : α => Code Σ') (TM tt)

/-- In a truth-table model, `d` and the generators are value maps. -/
theorem tag_pureInstr (tt : In.Idx → Out.Idx) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    ∀ f : Σ', IsPure EEff.pure f → ∃ p : (MT).obj (instrSrc f) ⟶ (MT).obj (instrTrg f),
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
theorem tag_sound (tt : In.Idx → Out.Idx) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      Ordered.embedTheory enumTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy := by
  let _ := ofInstructionModel (CVal α Σ') (TM tt)
  intro m γ x y B ⟨a, c, ⟨k, p, q, t, hpq, ha, hc⟩, hx, hy⟩ dx dy
  subst ha hc hx hy
  have h := dx.toHasType
  change LetIter.LocallyNameless.HasType Σ' Γ₀ γ (.op (ESig.eprim k p) (Morphism.CaseIter.embed t)) B
    at h
  cases h with
  | op ht =>
    obtain ⟨dt⟩ := LetIter.LocallyNameless.Derivation.ofHasType ht
    rw [tag_coherent tt dx (.op dt), tag_coherent tt dy (.op (f := (ESig.eprim k q : Σ')) dt)]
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

theorem tag_arrow_apply (tt : In.Idx → Out.Idx) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (packed : boundObj MT β) :
    let _ := ofInstructionModel (CVal α Σ') (TM tt)
    (denote JT MT (Morphism.CaseIter.derivation d)).of (PUnit.unit, packed) =
      erun tt d (boundEnv (CVal α Σ') packed) := by
  intro _
  refine (denoteOfType_eq (Γ := Γ₀) (CVal α Σ') (TM tt) (Morphism.CaseIter.derivation d)
    PUnit.unit packed).trans ?_
  simp only [Morphism.CaseIter.denote_derivation, erun]
  congr 1
  funext x
  exact x.elim

/-- Validity at `EEff.pure` includes the runs of every truth-table model. -/
theorem erun_le_of_valid (tt : In.Idx → Out.Idx) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hv : OrderedLocallySmallValidity EEff.pure (Ordered.embedTheory (enumTheory (G := G)
      (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (In := In) (Out := Out)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (CVal α Σ') β) : Tagged.outcomes (erun tt d ρ) ⊆ Tagged.outcomes (erun tt e ρ) := by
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
    Derivation Σ' Γ₀ (Δ.snoc (tabTy (α := α) Out In)) (eAbs 0 t) A :=
  Classical.choice (Derivation.ofHasType
    (eAbs_typed d.toHasType 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)))

omit [∀ k, Preorder (P k)] in
theorem toIdx_val {D : α → Type} {A : ETy} (p : A.Idx) :
    A.toIdx (val (D := D) p) = p := by
  induction p with
  | here => rfl
  | inl p ih => exact congrArg Idx.inl ih
  | inr p ih => exact congrArg Idx.inr ih

omit [∀ k, Preorder (P k)] in
theorem val_toIdx {D : α → Type} : (A : ETy) → (v : Ty.denote D (A.ty (α := α))) →
    val (A.toIdx v) = v
  | .one, PUnit.unit => rfl
  | .sum A _, Sum.inl x => congrArg Sum.inl (val_toIdx A x)
  | .sum _ B, Sum.inr y => congrArg Sum.inr (val_toIdx B y)

/-- The derivation of a literal. -/
abbrev litDer {n : Nat} {Δ : BoundCtx (Ty α) n} {A : ETy} (p : A.Idx) :
    Derivation Σ' Γ₀ Δ (lit p) (A.ty (α := α)) :=
  litDerivation p

theorem erun_lit (tt : In.Idx → Out.Idx) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) {A : ETy} (p : A.Idx) :
    erun tt (litDer (Δ := Δ) p) ρ = pure (val p) := by
  induction p with
  | here => rfl
  | inl p ih =>
    change (erun tt (litDer p) ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr p ih =>
    change (erun tt (litDer p) ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

/-- The derivation of the sub-table over `A`, embedded into `In` by `e`. -/
def tabDer {n : Nat} {Δ : BoundCtx (Ty α) n} : (A : ETy) → (e : A.Idx → In.Idx) →
    Derivation Σ' Γ₀ Δ (tableTm A (fun p => .op (ESig.disc : Σ') (lit (e p)))) (tabTy (α := α) Out A)
  | .one, e => .op (f := (ESig.disc : Σ')) (litDer (e .here))
  | .sum A B, e => .pair (tabDer A (fun p => e (.inl p))) (tabDer B (fun p => e (.inr p)))

theorem erun_tabDer (tt : In.Idx → Out.Idx) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) : (A : ETy) → (e : A.Idx → In.Idx) →
    erun tt (tabDer (Δ := Δ) A e) ρ = pure (tabVal tt e)
  | .one, e => by
    change (erun tt (litDer (e .here)) ρ >>=
      Isotope.Semantics.InstructionModel.eval (TM tt) (ESig.disc : Σ')) = _
    rw [erun_lit, pure_bind, tag_eval_disc, toIdx_val]
    rfl
  | .sum A B, e => by
    change (erun tt (tabDer A _) ρ >>= fun a => erun tt (tabDer B _) ρ >>= fun c =>
      pure (a, c)) = _
    rw [erun_tabDer tt ρ A, pure_bind, erun_tabDer tt ρ B, pure_bind]
    rfl

/-- The table derivation. -/
abbrev tableDer {n : Nat} {Δ : BoundCtx (Ty α) n} :
    Derivation Σ' Γ₀ Δ (table (n := n)) (tabTy (α := α) Out In) :=
  tabDer In id

/-- **The run of `t` at the table `tt` is the run of its body with the slot at
`tt`.** -/
theorem run_elim (tt : In.Idx → Out.Idx) {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (ρ : BoundEnv (CVal α Σ') Δ) :
    erun tt d ρ = PreProd.ocrun (absDerivation d) (ρ.snoc (tabVal tt id)) := by
  rw [erun_of_abortEquiv tt d (.let₁ tableDer (absDerivation d))
    (Refinement.equiv (elim_equiv d.toHasType)) ρ]
  rw [← erun_eq_ocrun tt (absDerivation d) (eAbs_efree 0 t)]
  change (erun tt tableDer ρ >>= fun x => erun tt (absDerivation d) (ρ.snoc x)) = _
  rw [show erun tt (tableDer (Δ := Δ)) ρ = pure (tabVal tt id) from erun_tabDer tt ρ In id,
    pure_bind]

/-! ## Transport and completeness -/

omit [∀ k, Preorder (P k)] in
theorem pure_incl (f : Σ') (h : IsPure false f) : IsPure EEff.pure f := by
  cases f with
  | gen g => rfl
  | prim key p => cases h

/-- **Refinement at `PrSig`'s test `false` is refinement at `EEff.pure`.** -/
theorem refine_mono_enum {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : Refinement false Γ₀ Qp β a b A) : Refinement EEff.pure Γ₀ Qd β a b A := by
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

/-- The entry of a table value at a canonical input. -/
def entry : {A : ETy} → CVal α Σ' (tabTy (α := α) Out A) → A.Idx → CVal α Σ' (Out.ty (α := α))
  | .one, v, _ => v
  | .sum _ _, v, .inl p => entry v.1 p
  | .sum _ _, v, .inr p => entry v.2 p

omit [∀ k, Preorder (P k)] in
theorem tabVal_of_entries (tt : In.Idx → Out.Idx) : (A : ETy) → (e : A.Idx → In.Idx) →
    (v : CVal α Σ' (tabTy (α := α) Out A)) → (∀ p, val (tt (e p)) = entry v p) →
    tabVal tt e = v
  | .one, _, _, h => h .here
  | .sum A B, e, (v₁, v₂), h => Prod.ext
      (tabVal_of_entries tt A (fun p => e (.inl p)) v₁ (fun p => h (.inl p)))
      (tabVal_of_entries tt B (fun p => e (.inr p)) v₂ (fun p => h (.inr p)))

omit [∀ k, Preorder (P k)] in
/-- **Every value of the table slot is realized by a truth table.** -/
theorem slot_cases {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ' : BoundEnv (CVal α Σ') (Δ.snoc (tabTy (α := α) Out In))) :
    ∃ (ρ : BoundEnv (CVal α Σ') Δ) (tt : In.Idx → Out.Idx), ρ' = ρ.snoc (tabVal tt id) := by
  refine ⟨fun i => ρ' i.succ, fun p => Out.toIdx (entry (ρ' 0) p), funext fun i => ?_⟩
  cases i using Fin.cases with
  | zero =>
    exact (tabVal_of_entries _ In id (ρ' 0) (fun p => val_toIdx Out _)).symm
  | succ i => rfl

/-- **Readback from the truth-table models**, at every bound context: inclusion
of the runs at every truth table implies refinement at `EEff.pure`. -/
theorem refine_of_erun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (tt : In.Idx → Out.Idx) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (erun tt d ρ) ⊆ Tagged.outcomes (erun tt e ρ)) :
    Refinement EEff.pure Γ₀ Qd Δ t u A := by
  have body : Refinement false Γ₀ Qp (Δ.snoc (tabTy (α := α) Out In)) (eAbs 0 t) (eAbs 0 u) A := by
    apply PreProd.refine_of_ocrun (absDerivation d) (absDerivation e)
    intro ρ'
    obtain ⟨ρ, tt, rfl⟩ := slot_cases ρ'
    rw [← run_elim tt d ρ, ← run_elim tt e ρ]
    exact le tt ρ
  have hd : HasType Σ' Γ₀ Δ (table (n := n)) (tabTy (α := α) Out In) := table_typed
  exact (Refinement.equiv (elim_equiv d.toHasType)).trans
    ((Refinement.let₁ (Refinement.refl hd) (refine_mono_enum body)).trans
      (Refinement.equiv (elim_equiv e.toHasType).symm))

/-- **Completeness with an enumeration generator**, at every bound context. -/
theorem refinement_of_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (hv : OrderedLocallySmallValidity EEff.pure (Ordered.embedTheory (enumTheory (G := G)
      (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (In := In) (Out := Out)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)) :
    Refinement EEff.pure Γ₀ Qd Δ t u A :=
  refine_of_erun d e (fun tt ρ => erun_le_of_valid tt d e hv ρ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreEnumProofs
