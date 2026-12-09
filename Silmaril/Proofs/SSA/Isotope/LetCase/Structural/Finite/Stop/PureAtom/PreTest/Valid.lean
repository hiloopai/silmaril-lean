module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTest.Elim
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Reflect
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Proofs: test models and readback for tests on input atoms

- `testModel δ` is in the ordered strong Elgot class at `TEff.pure` for every
  function `δ : Code → Bool` on atom codes (`tag_respectsPure`,
  `tag_pureInstr`, `tag_sound`). Validity includes its runs
  (`trun_le_of_valid`);
- on terms with no test call, `trun δ` is `PreProd.ocrun` (`trun_eq_ocrun`);
- `refine_mono_test`: refinement at `PrSig`'s test `false` is refinement at
  `TEff.pure`;
- `fin_ext_ref`: refinement extensionality over a finite input, by unit, case
  and pair eta;
- **finite constraints on input codes extend to a model** (`realize`): at the
  canonical input environment, the input slots carry distinct codes, so any
  table literal `p` is the value of the test table in the model `δ p`, which
  reads the bit of each tested slot from `p` and answers `inr` elsewhere;
- `refine_of_trun_atomic`: inclusion of runs at every test model gives
  refinement. For each table literal `p`, the run of the body at `p` is the run
  of the term in the model `δ p`, so `PreProd`'s atomic readback gives the body
  refinement at `p`. Finite extensionality and `let x = dTable S in _`
  reassemble them.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs

open CategoryTheory
open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open PreProd (PrSig PTy)
open PreFin (FTy)
open PreFin.FTy (Idx lit litDerivation val)
open PreTest
open scoped LetSeq.StraightLine.Structural

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {a₀ : α} [∀ k, Preorder (P k)]

local notation "Σ'" => TSig G gsrc gtrg K P src trg a₀
local notation "TM" => testModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg)
local notation "OM" => PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ Unit)
  (P := TP P) (src := tsrc a₀ src) (trg := ttrg trg)
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (TSig G gsrc gtrg K P src trg a₀)))
local notation "MT" => ofTypeModel (CVal α (TSig G gsrc gtrg K P src trg a₀))
local notation "Qd" => Ordered.caseTheory (tTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀))
local notation "Qp" => Ordered.caseTheory (PreProd.prodTheory (G := G) (gsrc := gsrc)
  (gtrg := gtrg) (K := K ⊕ Unit) (P := TP P) (src := tsrc a₀ src) (trg := ttrg trg))

/-! ## The test models -/

theorem tag_eval_of {δ : Code Σ' → Bool} {f : Σ'} (hf : isTest f = false) (x : CVal α Σ' (instrSrc f)) :
    Isotope.Semantics.InstructionModel.eval (TM δ) f x =
      Isotope.Semantics.InstructionModel.eval OM f x := by
  cases f with
  | gen g => rfl
  | prim key p =>
    cases key with
    | inr u => cases hf
    | inl k => rfl

theorem tag_eval_test (δ : Code Σ' → Bool) (x : CVal α Σ' (.base a₀)) :
    Isotope.Semantics.InstructionModel.eval (TM δ) (TSig.test : Σ') x =
      pure (if δ x then (Sum.inl PUnit.unit : CVal α Σ' (.coprod .unit .unit))
        else Sum.inr PUnit.unit) :=
  rfl

omit [∀ k, Preorder (P k)] in
theorem eff_not_pure (k : K) (p : P k) : ¬ IsPure TEff.pure (TSig.eprim k p : Σ') := by
  intro h
  cases h

theorem tag_respectsPure (δ : Code Σ' → Bool) :
    Isotope.Semantics.InstructionModel.RespectsPure (ε := TEff) (TM δ) := by
  intro f h
  cases f with
  | gen g => exact ⟨PreProdProofs.genVal g, fun _ => rfl⟩
  | prim key p =>
    cases key with
    | inr u => exact ⟨fun x => if δ x then Sum.inl PUnit.unit else Sum.inr PUnit.unit,
        fun _ => rfl⟩
    | inl k => exact (eff_not_pure k p h).elim

/-- Repaired equations at `TEff.pure` are sound in every test model. -/
theorem trun_of_abortEquiv (δ : Code Σ' → Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : AbortEquiv TEff.pure Γ₀ β t u A) (ρ : BoundEnv (CVal α Σ') β) :
    trun δ d ρ = trun δ e ρ := by
  classical
  have := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (fun _ : α => Code Σ') (TM δ)
    (tag_respectsPure δ) h.toLetIter (Morphism.CaseIter.derivation d)
    (Morphism.CaseIter.derivation e) ρ
  simp only [Morphism.CaseIter.denote_derivation] at this
  exact this

/-- **On terms with no test call a test model is the request model.** -/
theorem trun_eq_ocrun (δ : Code Σ' → Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (hd : TFree t) (ρ : BoundEnv (CVal α Σ') β) :
    trun δ d ρ = PreProd.ocrun d ρ := by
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

theorem tag_coherent (δ : Code Σ' → Bool) :
    letI := ofInstructionModel (CVal α Σ') (TM δ)
    TypingCoherent (ν := Empty) JT MT Σ' := by
  classical
  exact typingCoherent_ofType (ν := Empty) (fun _ : α => Code Σ') (TM δ)

/-- In a test model, the test and the product generators are value maps. -/
theorem tag_pureInstr (δ : Code Σ' → Bool) :
    letI := ofInstructionModel (CVal α Σ') (TM δ)
    ∀ f : Σ', IsPure TEff.pure f → ∃ p : (MT).obj (instrSrc f) ⟶ (MT).obj (instrTrg f),
      InstructionModel.denote (J := JT) (M := MT) f = (JT).map p := by
  let _ := ofInstructionModel (CVal α Σ') (TM δ)
  intro f hf
  obtain ⟨g, hg⟩ := tag_respectsPure δ f hf
  refine ⟨TypeCat.ofHom g, ?_⟩
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x
  exact hg x

/-- **The test models satisfy every axiom.** -/
theorem tag_sound (δ : Code Σ' → Bool) :
    letI := ofInstructionModel (CVal α Σ') (TM δ)
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      Ordered.embedTheory tTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy := by
  let _ := ofInstructionModel (CVal α Σ') (TM δ)
  intro m γ x y B ⟨a, c, ⟨k, p, q, t, hpq, ha, hc⟩, hx, hy⟩ dx dy
  subst ha hc hx hy
  have h := dx.toHasType
  change LetIter.LocallyNameless.HasType Σ' Γ₀ γ (.op (TSig.eprim k p) (Morphism.CaseIter.embed t)) B
    at h
  cases h with
  | op ht =>
    obtain ⟨dt⟩ := LetIter.LocallyNameless.Derivation.ofHasType ht
    rw [tag_coherent δ dx (.op dt), tag_coherent δ dy (.op (f := (TSig.eprim k q : Σ')) dt)]
    exact traceLaws.comp_mono le_rfl (fun z => PreProdProofs.oeval_mono (k := Sum.inl k) hpq z)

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

theorem tag_arrow_apply (δ : Code Σ' → Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (packed : boundObj MT β) :
    let _ := ofInstructionModel (CVal α Σ') (TM δ)
    (denote JT MT (Morphism.CaseIter.derivation d)).of (PUnit.unit, packed) =
      trun δ d (boundEnv (CVal α Σ') packed) := by
  intro _
  refine (denoteOfType_eq (Γ := Γ₀) (CVal α Σ') (TM δ) (Morphism.CaseIter.derivation d)
    PUnit.unit packed).trans ?_
  simp only [Morphism.CaseIter.denote_derivation, trun]
  congr 1
  funext x
  exact x.elim

/-- **An inequality of the test model's arrows includes the runs.** -/
theorem trun_le_of_arrow (δ : Code Σ' → Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hle : letI := ofInstructionModel (CVal α Σ') (TM δ)
      denote JT MT (Morphism.CaseIter.derivation d) ≤ denote JT MT (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (CVal α Σ') β) : Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ) := by
  classical
  let _ := ofInstructionModel (CVal α Σ') (TM δ)
  obtain ⟨packed, hpacked⟩ := boundEnv_surjective β ρ
  have hin := hle (PUnit.unit, packed)
  rw [tag_arrow_apply δ d packed, tag_arrow_apply δ e packed, hpacked] at hin
  exact hin

/-- Validity at `TEff.pure` includes the runs of every test model. -/
theorem trun_le_of_valid (δ : Code Σ' → Bool) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hv : OrderedLocallySmallValidity TEff.pure (Ordered.embedTheory (tTheory (G := G)
      (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (a₀ := a₀)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (CVal α Σ') β) : Tagged.outcomes (trun δ d ρ) ⊆ Tagged.outcomes (trun δ e ρ) := by
  let _ := ofInstructionModel (CVal α Σ') (TM δ)
  exact trun_le_of_arrow δ d e (hv JT MT (fun X Y => traceHomPreorder X Y) traceLaws (tag_coherent δ)
    (fun _ _ => ⟨rfl, rfl⟩) (tag_pureInstr δ) (tag_sound δ)) ρ

/-! ## Transport, extensionality and readback -/

omit [∀ k, Preorder (P k)] in
theorem pure_incl (f : Σ') (h : IsPure false f) : IsPure TEff.pure f := by
  cases f with
  | gen g => rfl
  | prim key p => cases h

/-- **Refinement at `PrSig`'s test `false` is refinement at `TEff.pure`.** -/
theorem refine_mono_test {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : Refinement false Γ₀ Qp β a b A) : Refinement TEff.pure Γ₀ Qd β a b A := by
  induction h with
  | equiv h => exact .equiv (ProdCallsProofs.equiv_mono pure_incl h)
  | primitive law ha hb =>
    rcases law with ⟨key, p, q, t, hpq, rfl, rfl⟩ | law
    · cases key with
      | inr j =>
        cases p
        cases q
        exact Refinement.refl ha
      | inl k => exact .primitive (Or.inl ⟨k, p, q, t, hpq, rfl, rfl⟩) ha hb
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

theorem test_renameStable : RenameStable (Φ := Σ') Qd := by
  intro n m β β' a b A ρ h
  rcases h with ⟨k, p, q, t, hpq, rfl, rfl⟩ | h
  · exact Or.inl ⟨k, p, q, t.rename ρ.toFun, hpq, rfl, rfl⟩
  · right
    cases h with
    | sequence h => exact .sequence (h.rename ρ)
    | unsequence h => exact .unsequence (h.rename ρ)

theorem seq_test {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : AbortSequence Γ₀ β a b A) : Qd β a b A :=
  Or.inr h

section Ext

variable {Φ : Type} [HasTy Φ (Ty α)] {ε : Type} [HasEff Φ ε] {pe : ε}
  {Q : LocallyNameless.TypedRelation Empty Φ (Ty α)}
  (hS : ∀ {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Φ n} {A : Ty α},
    AbortSequence Γ₀ β a b A → Q β a b A)
  (hQ : RenameStable Q)

include hS hQ in
/-- **Refinement extensionality over a finite input**: two terms that refine at
every literal refine, by unit, case and pair eta on the input. -/
theorem fin_ext_ref : (A : FTy) → {m : Nat} → {γ : BoundCtx (Ty α) m} → {D : Ty α} →
    {F F' : Tm Empty Φ (m + 1)} → HasType Φ Γ₀ (γ.snoc A.ty) F D →
    HasType Φ Γ₀ (γ.snoc A.ty) F' D →
    (∀ p : A.Idx, Refinement pe Γ₀ Q γ (F.instantiate (lit p)) (F'.instantiate (lit p)) D) →
    Refinement pe Γ₀ Q (γ.snoc A.ty) F F' D
  | .one, _, γ, _, _, _, hF, hG, h =>
    (PreProdProofs.refine_allTrue hS (unit_replay hF)).trans
      ((PreProdProofs.refine_rename_at hQ (h .here) (BoundCtx.Renaming.succ γ _)).trans
        (PreProdProofs.refine_allTrue hS (unit_replay hG).symm))
  | .sum A B, _, γ, D, F, F', hF, hG, h => by
    have spec : ∀ {H : Tm Empty Φ (_ + 1)},
        HasType Φ Γ₀ (γ.snoc (FTy.ty (α := α) (.sum A B))) H D →
        HasType Φ Γ₀ (γ.snoc A.ty) (Reply.specialize H (.inl (.bv 0))) D ∧
          HasType Φ Γ₀ (γ.snoc B.ty) (Reply.specialize H (.inr (.bv 0))) D := fun hH =>
      ⟨hH.bsubst (fun i => by
        cases i using Fin.cases with
        | zero => exact .inl .bv
        | succ j => exact .bv),
       hH.bsubst (fun i => by
        cases i using Fin.cases with
        | zero => exact .inr .bv
        | succ j => exact .bv)⟩
    have left := fin_ext_ref A (spec hF).1 (spec hG).1 (fun p => by
      rw [PreFinProofs.spec_inst F Tm.inl (fun _ _ => rfl),
        PreFinProofs.spec_inst F' Tm.inl (fun _ _ => rfl)]
      exact h (.inl p))
    have right := fin_ext_ref B (spec hF).2 (spec hG).2 (fun p => by
      rw [PreFinProofs.spec_inst F Tm.inr (fun _ _ => rfl),
        PreFinProofs.spec_inst F' Tm.inr (fun _ _ => rfl)]
      exact h (.inr p))
    exact (PreProdProofs.refine_allTrue hS (split_slot hF)).trans
      ((Refinement.case (Refinement.refl .bv)
        (PreProdProofs.refine_rename_at hQ left (BoundCtx.Renaming.underBinder γ _ _))
        (PreProdProofs.refine_rename_at hQ right (BoundCtx.Renaming.underBinder γ _ _))).trans
        (PreProdProofs.refine_allTrue hS (split_slot hG).symm))
  | .prod A B, _, γ, _, F, F', hF, hG, h => by
    have inner := fin_ext_ref B (γ := γ.snoc A.ty) (pairBody_typed hF) (pairBody_typed hG)
      (fun q => fin_ext_ref A (γ := γ) ((pairBody_typed hF).instantiate (PreFinProofs.lit_typed q))
        ((pairBody_typed hG).instantiate (PreFinProofs.lit_typed q)) (fun p => by
          rw [PreFinProofs.pairBody_inst, PreFinProofs.pairBody_inst]
          exact h (.pair p q)))
    exact (PreProdProofs.refine_allTrue hS (pair_replay hF)).trans
      ((Refinement.let₂ (Refinement.refl .bv)
        (PreProdProofs.refine_rename_at hQ inner
          (BoundCtx.Renaming.underTwoBinders γ _ _ _))).trans
        (PreProdProofs.refine_allTrue hS (pair_replay hG).symm))

end Ext

section Readback

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [∀ k, Preorder (P k)] in
/-- **Finite consistent constraints extend to a total answer function.** -/
theorem consistent_extends {C : Type} (L : List (C × Bool))
    (h : ∀ c b b', (c, b) ∈ L → (c, b') ∈ L → b = b') :
    ∃ δ : C → Bool, ∀ c b, (c, b) ∈ L → δ c = b := by
  classical
  refine ⟨fun c => if hc : ∃ b, (c, b) ∈ L then hc.choose else false, fun c b hb => ?_⟩
  have hc : ∃ b, (c, b) ∈ L := ⟨b, hb⟩
  simp only [hc, dite_true]
  exact h c _ b hc.choose_spec hb

theorem ocrun_lit {Δ : BoundCtx (Ty α) n} (ρ : BoundEnv (CVal α Σ') Δ) {A : FTy} (p : A.Idx) :
    PreProd.ocrun (litDerivation (Φ := Σ') (Δ := Δ) p) ρ = pure (val p) := by
  induction p with
  | here => rfl
  | inl p ih =>
    change (PreProd.ocrun (litDerivation p) ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr p ih =>
    change (PreProd.ocrun (litDerivation p) ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl
  | pair p q ihp ihq =>
    change (PreProd.ocrun (litDerivation p) ρ >>= fun a => PreProd.ocrun (litDerivation q) ρ >>=
      fun c => pure (a, c)) = _
    rw [ihp, pure_bind, ihq, pure_bind]
    rfl

theorem trun_var (δ : Code Σ' → Bool) (i : Fin n) {B : Ty α} (h : Δ.get i = B)
    (ρ : BoundEnv (CVal α Σ') Δ) :
    trun δ (varDerivation (Φ := Σ') i h) ρ = pure (cast (congrArg (CVal α Σ') h) (ρ i)) := by
  subst h
  rfl

/-- **The run of the test table** is the literal whose bits are the answers of
`δ` at the codes of the tested slots. -/
theorem trun_dTable (δ : Code Σ' → Bool) : (S : List (Fin n)) → S.Nodup →
    (hS : ∀ j ∈ S, Δ.get j = .base a₀) → (p : (tabFTy S.length).Idx) →
    (ρ : BoundEnv (CVal α Σ') Δ) →
    (∀ j (hj : j ∈ S), δ (cast (congrArg (CVal α Σ') (hS j hj)) (ρ j)) = bitAt S p j.val) →
    trun δ (dTableDer S hS) ρ = pure (val p)
  | [], _, _, .here, _, _ => rfl
  | j :: S, nd, hS, .pair b q, ρ, h => by
    have hS' : ∀ i ∈ S, Δ.get i = .base a₀ := fun i hi => hS i (List.mem_cons_of_mem j hi)
    obtain ⟨hj, nd'⟩ := List.nodup_cons.mp nd
    have rest := trun_dTable δ S nd' hS' q ρ (fun i hi => by
      have := h i (List.mem_cons_of_mem j hi)
      have ne : i.val ≠ j.val := fun e => hj (Fin.ext e ▸ hi)
      have e : bitAt (j :: S) (.pair b q) i.val = bitAt S q i.val := by
        show (if i.val = j.val then isInl b else bitAt S q i.val) = _
        split
        · exact absurd ‹_› ne
        · rfl
      exact this.trans e)
    have hd := (h j List.mem_cons_self).trans
      (show bitAt (j :: S) (.pair b q) j.val = isInl b by
        show (if j.val = j.val then isInl b else bitAt S q j.val) = _
        split
        · rfl
        · exact absurd rfl ‹_›)
    change ((trun δ (varDerivation j (hS j List.mem_cons_self)) ρ >>=
      Isotope.Semantics.InstructionModel.eval (TM δ) (TSig.test : Σ')) >>= fun a =>
        trun δ (dTableDer S hS') ρ >>= fun c => pure (a, c)) = _
    rw [trun_var, pure_bind, tag_eval_test, hd, pure_bind, rest, pure_bind]
    cases b with
    | inl b => cases b; rfl
    | inr b => cases b; rfl

/-- **Every table literal is realized** at the canonical input environment: the
input slots carry the distinct codes `input j`. -/
theorem realize_table (hΔ : Atomic Δ) (S : List (Fin n)) (nd : S.Nodup)
    (hS : ∀ j ∈ S, Δ.get j = .base a₀) (p : (tabFTy S.length).Idx) :
    trun (realize (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src)
      (trg := trg) (a₀ := a₀) S p) (dTableDer S hS) (codeEnv hΔ) = pure (val p) :=
  trun_dTable _ S nd hS p _ (fun j hj => by
    rw [PureAtomProofs.codeEnv_var hΔ j (hS j hj)]
    rfl)

/-- The run of the body at a table literal is the run of the term in the model
realizing that literal. -/
theorem body_run (hΔ : Atomic Δ) (S : List (Fin n)) (nd : S.Nodup)
    (hS : ∀ j ∈ S, Δ.get j = .base a₀) (p : (tabFTy S.length).Idx) {w : Tm Empty Σ' n} {A : Ty α}
    (dw : Derivation Σ' Γ₀ Δ w A) (hw : TArgs S w)
    (dB : Derivation Σ' Γ₀ (Δ.snoc (tabFTy S.length).ty) (dAbs (S.map Fin.val) 0 w) A)
    (dp : Derivation Σ' Γ₀ Δ ((dAbs (S.map Fin.val) 0 w).instantiate (lit p)) A) :
    PreProd.ocrun dp (codeEnv hΔ) = trun (realize S p) dw (codeEnv hΔ) := by
  rw [PreProdProofs.ocrun_of_abortEquiv dp (.let₁ (litDerivation p) dB)
    (.equiv (Equiv.letBeta (PreFinProofs.lit_pure p) (PreFinProofs.lit_typed p)
      dB.toHasType).symm)]
  rw [trun_of_abortEquiv (realize S p) dw (.let₁ (dTableDer S hS) dB)
    (.equiv (elim_equiv S hS dw.toHasType))]
  change (PreProd.ocrun (litDerivation p) _ >>= fun x => PreProd.ocrun dB (_ : BoundEnv _ _)) =
    (trun _ (dTableDer S hS) _ >>= fun x => trun _ dB (_ : BoundEnv _ _))
  rw [ocrun_lit, pure_bind, realize_table hΔ S nd hS p, pure_bind,
    trun_eq_ocrun (realize S p) dB hw]

/-- **Readback from the test models at an atomic context.** -/
theorem refine_of_trun_atomic (hΔ : Atomic Δ) (S : List (Fin n)) (nd : S.Nodup)
    (hS : ∀ j ∈ S, Δ.get j = .base a₀) {t u : Tm Empty Σ' n} {A : Ty α}
    (ht : TArgs S t) (hu : TArgs S u) (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ δ : Code Σ' → Bool,
      Tagged.outcomes (trun δ d (codeEnv hΔ)) ⊆ Tagged.outcomes (trun δ e (codeEnv hΔ))) :
    Refinement TEff.pure Γ₀ Qd Δ t u A := by
  have hBt := dAbs_typed_top S d.toHasType
  have hBu := dAbs_typed_top S e.toHasType
  have body : Refinement TEff.pure Γ₀ Qd (Δ.snoc (tabFTy S.length).ty)
      (dAbs (S.map Fin.val) 0 t) (dAbs (S.map Fin.val) 0 u) A := by
    apply fin_ext_ref seq_test test_renameStable (tabFTy S.length) hBt hBu
    intro p
    obtain ⟨dB⟩ := Derivation.ofHasType hBt
    obtain ⟨eB⟩ := Derivation.ofHasType hBu
    obtain ⟨dp⟩ := Derivation.ofHasType (hBt.instantiate (PreFinProofs.lit_typed p))
    obtain ⟨ep⟩ := Derivation.ofHasType (hBu.instantiate (PreFinProofs.lit_typed p))
    have inc := le (realize S p)
    rw [← body_run hΔ S nd hS p d ht dB dp, ← body_run hΔ S nd hS p e hu eB ep] at inc
    exact refine_mono_test ((PreProd.refinement_iff_ocrun_atomic hΔ dp ep).2 inc)
  exact (Refinement.equiv (elim_equiv S hS d.toHasType)).trans
    ((Refinement.let₁ (Refinement.refl (dTable_typed S hS)) body).trans
      (Refinement.equiv (elim_equiv S hS e.toHasType).symm))

end Readback

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreTestProofs
