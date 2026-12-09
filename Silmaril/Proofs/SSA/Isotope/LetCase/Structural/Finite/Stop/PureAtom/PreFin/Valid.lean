module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFin.Elim
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Reflect
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Proofs: value-table models and Elgot conservativity for finite-input generators

- `finModel tt` is in the ordered strong Elgot class at `FinEff.pure` for every
  family of value tables `tt j : (din j).Idx → CVal (dout j)`, chosen
  independently per generator. Each `fam j` is the central pure lookup map
  `x ↦ tt j (canonical x)` (`tag_respectsPure`, `tag_pureInstr`). Validity
  includes `finrun tt` runs (`finrun_le_of_valid`);
- on terms with no family call, `finrun tt` is `PreProd.ocrun` (`finrun_eq_ocrun`);
- `run_elim`: the run of `t` at `tt` is the run of `finAbs 0 t` with the slot at
  `famVal tt id`;
- `slot_cases`: **every value of the family slot is realized** by value tables:
  each entry of the slot value, whatever codes it holds, is a table entry;
- `refine_mono_fin`: refinement at `PrSig`'s test `false` is refinement at
  `FinEff.pure`;
- `refine_of_finrun`: inclusion at every family of value tables covers every value
  of the slot, so `PreProd`'s readback gives the body refinement, which
  `let x = famTable in _` reassembles.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinProofs

open CategoryTheory
open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open PreProd (PrSig PTy)
open PreFin
open PreRes (depTy)
open PreEnum (ETy)
open PreFin.FTy (Idx lit litDerivation val tabTyOf)

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {J : ETy} {din : J.Idx → FTy} {dout : J.Idx → Ty α} [∀ k, Preorder (P k)]

local notation "Σ'" => FinSig G gsrc gtrg K P src trg J din dout
local notation "TM" => finModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg)
local notation "OM" => PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ J.Idx)
  (P := FinP J P) (src := finsrc din src) (trg := fintrg dout trg)
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (FinSig G gsrc gtrg K P src trg J din dout)))
local notation "MT" => ofTypeModel (CVal α (FinSig G gsrc gtrg K P src trg J din dout))
local notation "Qd" => Ordered.caseTheory (finTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout))
local notation "Qp" => Ordered.caseTheory (PreProd.prodTheory (G := G) (gsrc := gsrc)
  (gtrg := gtrg) (K := K ⊕ J.Idx) (P := FinP J P) (src := finsrc din src) (trg := fintrg dout trg))

/-! ## The value-table models -/

theorem tag_eval_of {tt : FinTables α Σ' J din dout} {f : Σ'} (hf : isFam f = false) (x : CVal α Σ' (instrSrc f)) :
    Isotope.Semantics.InstructionModel.eval (TM tt) f x =
      Isotope.Semantics.InstructionModel.eval OM f x := by
  cases f with
  | gen g => rfl
  | prim key p =>
    cases key with
    | inr j => cases hf
    | inl k => rfl

theorem tag_eval_disc (tt : FinTables α Σ' J din dout) (j : J.Idx) (x : CVal α Σ' ((din j).ty (α := α))) :
    Isotope.Semantics.InstructionModel.eval (TM tt) (FinSig.fam j : Σ') x =
      pure (tt j ((din j).toIdx x)) :=
  rfl

omit [∀ k, Preorder (P k)] in
theorem eff_not_pure (k : K) (p : P k) : ¬ IsPure FinEff.pure (FinSig.eprim k p : Σ') := by
  intro h
  cases h

theorem tag_respectsPure (tt : FinTables α Σ' J din dout) :
    Isotope.Semantics.InstructionModel.RespectsPure (ε := FinEff) (TM tt) := by
  intro f h
  cases f with
  | gen g => exact ⟨PreProdProofs.genVal g, fun _ => rfl⟩
  | prim key p =>
    cases key with
    | inr j => exact ⟨fun x => tt j ((din j).toIdx x), fun _ => rfl⟩
    | inl k => exact (eff_not_pure k p h).elim

/-- Repaired equations at `FinEff.pure` are sound in the value-table models. -/
theorem finrun_of_abortEquiv (tt : FinTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : AbortEquiv FinEff.pure Γ₀ β t u A) (ρ : BoundEnv (CVal α Σ') β) :
    finrun tt d ρ = finrun tt e ρ := by
  classical
  have := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (fun _ : α => Code Σ') (TM tt)
    (tag_respectsPure tt) h.toLetIter (Morphism.CaseIter.derivation d)
    (Morphism.CaseIter.derivation e) ρ
  simp only [Morphism.CaseIter.denote_derivation] at this
  exact this

/-- **On terms with no family call a value-table model is the request model.** -/
theorem finrun_eq_ocrun (tt : FinTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (hd : FinFree t) (ρ : BoundEnv (CVal α Σ') β) :
    finrun tt d ρ = PreProd.ocrun d ρ := by
  induction d with
  | fv => rfl
  | bv => rfl
  | unit => rfl
  | op _ ih =>
    simp only [finrun, PreProd.ocrun] at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hd.2]
    apply bind_congr
    intro x
    exact tag_eval_of hd.1 x
  | inl _ ih | inr _ ih | abort _ ih =>
    simp only [finrun, PreProd.ocrun] at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hd]
  | pair _ _ left right =>
    simp only [finrun, PreProd.ocrun] at left right ⊢
    simp only [LocallyNameless.Derivation.denote, left hd.1, right hd.2]
  | let₁ _ _ producer body =>
    simp only [finrun, PreProd.ocrun] at producer body ⊢
    simp only [LocallyNameless.Derivation.denote, producer hd.1]
    apply bind_congr
    intro value
    exact body hd.2 _
  | let₂ _ _ producer body =>
    simp only [finrun, PreProd.ocrun] at producer body ⊢
    simp only [LocallyNameless.Derivation.denote, producer hd.1]
    apply bind_congr
    intro value
    exact body hd.2 _
  | case _ _ _ scrutinee left right =>
    simp only [finrun, PreProd.ocrun] at scrutinee left right ⊢
    simp only [LocallyNameless.Derivation.denote, scrutinee hd.1]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Σ') _ _ value with
    | inl a => exact left hd.2.1 _
    | inr c => exact right hd.2.2 _

theorem tag_coherent (tt : FinTables α Σ' J din dout) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    TypingCoherent (ν := Empty) JT MT Σ' := by
  classical
  exact typingCoherent_ofType (ν := Empty) (fun _ : α => Code Σ') (TM tt)

/-- In a value-table model, the family and product generators are value maps. -/
theorem tag_pureInstr (tt : FinTables α Σ' J din dout) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    ∀ f : Σ', IsPure FinEff.pure f → ∃ p : (MT).obj (instrSrc f) ⟶ (MT).obj (instrTrg f),
      InstructionModel.denote (J := JT) (M := MT) f = (JT).map p := by
  let _ := ofInstructionModel (CVal α Σ') (TM tt)
  intro f hf
  obtain ⟨g, hg⟩ := tag_respectsPure tt f hf
  refine ⟨TypeCat.ofHom g, ?_⟩
  apply Kleisli.hom_ext
  apply ConcreteCategory.coe_ext
  funext x
  exact hg x

/-- **The value-table models satisfy every axiom.** -/
theorem tag_sound (tt : FinTables α Σ' J din dout) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      Ordered.embedTheory finTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy := by
  let _ := ofInstructionModel (CVal α Σ') (TM tt)
  intro m γ x y B ⟨a, c, ⟨k, p, q, t, hpq, ha, hc⟩, hx, hy⟩ dx dy
  subst ha hc hx hy
  have h := dx.toHasType
  change LetIter.LocallyNameless.HasType Σ' Γ₀ γ (.op (FinSig.eprim k p) (Morphism.CaseIter.embed t)) B
    at h
  cases h with
  | op ht =>
    obtain ⟨dt⟩ := LetIter.LocallyNameless.Derivation.ofHasType ht
    rw [tag_coherent tt dx (.op dt), tag_coherent tt dy (.op (f := (FinSig.eprim k q : Σ')) dt)]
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

theorem tag_arrow_apply (tt : FinTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (packed : boundObj MT β) :
    let _ := ofInstructionModel (CVal α Σ') (TM tt)
    (denote JT MT (Morphism.CaseIter.derivation d)).of (PUnit.unit, packed) =
      finrun tt d (boundEnv (CVal α Σ') packed) := by
  intro _
  refine (denoteOfType_eq (Γ := Γ₀) (CVal α Σ') (TM tt) (Morphism.CaseIter.derivation d)
    PUnit.unit packed).trans ?_
  simp only [Morphism.CaseIter.denote_derivation, finrun]
  congr 1
  funext x
  exact x.elim

/-- Validity at `FinEff.pure` includes the runs of every value-table model. -/
theorem finrun_le_of_valid (tt : FinTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hv : OrderedLocallySmallValidity FinEff.pure (Ordered.embedTheory (finTheory (G := G)
      (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (CVal α Σ') β) : Tagged.outcomes (finrun tt d ρ) ⊆ Tagged.outcomes (finrun tt e ρ) := by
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
    Derivation Σ' Γ₀ (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout))) (finAbs 0 t) A :=
  Classical.choice (Derivation.ofHasType
    (finAbs_typed d.toHasType 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)))

omit [∀ k, Preorder (P k)] in
theorem toIdx_val {D : α → Type} {A : FTy} (p : A.Idx) :
    A.toIdx (val (D := D) p) = p := by
  induction p with
  | here => rfl
  | inl p ih => exact congrArg Idx.inl ih
  | inr p ih => exact congrArg Idx.inr ih
  | pair p q ihp ihq => exact congrArg₂ Idx.pair ihp ihq

omit [∀ k, Preorder (P k)] in
theorem val_toIdx {D : α → Type} : (A : FTy) → (v : Ty.denote D (A.ty (α := α))) →
    val (A.toIdx v) = v
  | .one, PUnit.unit => rfl
  | .sum A _, Sum.inl x => congrArg Sum.inl (val_toIdx A x)
  | .sum _ B, Sum.inr y => congrArg Sum.inr (val_toIdx B y)
  | .prod A B, (x, y) => Prod.ext (val_toIdx A x) (val_toIdx B y)

/-- The derivation of a literal. -/
abbrev litDer {n : Nat} {Δ : BoundCtx (Ty α) n} {A : FTy} (p : A.Idx) :
    Derivation Σ' Γ₀ Δ (lit p) (A.ty (α := α)) :=
  litDerivation p

theorem finrun_lit (tt : FinTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) {A : FTy} (p : A.Idx) :
    finrun tt (litDer (Δ := Δ) p) ρ = pure (val p) := by
  induction p with
  | here => rfl
  | inl p ih =>
    change (finrun tt (litDer p) ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr p ih =>
    change (finrun tt (litDer p) ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl
  | pair p q ihp ihq =>
    change (finrun tt (litDer p) ρ >>= fun a => finrun tt (litDer q) ρ >>= fun c =>
      pure (a, c)) = _
    rw [ihp, pure_bind, ihq, pure_bind]
    rfl

/-- The derivation of a curried table over `A` with entries `f ∘ e`. -/
def tabDer {n : Nat} {Δ : BoundCtx (Ty α) n} {In : FTy} {O : Ty α} (f : In.Idx → Tm Empty Σ' n)
    (df : ∀ p, Derivation Σ' Γ₀ Δ (f p) O) : (A : FTy) → (e : A.Idx → In.Idx) →
    Derivation Σ' Γ₀ Δ (FTy.tableTm A (fun p => f (e p))) (tabTyOf O A)
  | .one, e => df (e .here)
  | .sum A B, e => .pair (tabDer f df A (fun p => e (.inl p))) (tabDer f df B (fun p => e (.inr p)))
  | .prod A B, e => tabDer (In := A) (O := tabTyOf O B)
      (fun p => FTy.tableTm B (fun q => f (e (.pair p q))))
      (fun p => tabDer f df B (fun q => e (.pair p q))) A id

theorem finrun_tabDer (tt : FinTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) : {In : FTy} → {O : Ty α} → (f : In.Idx → Tm Empty Σ' n) →
    (df : ∀ p, Derivation Σ' Γ₀ Δ (f p) O) → (v : In.Idx → CVal α Σ' O) →
    (∀ p, finrun tt (df p) ρ = pure (v p)) → (A : FTy) → (e : A.Idx → In.Idx) →
    finrun tt (tabDer f df A e) ρ = pure (tabValF v e)
  | _, _, _, _, _, hv, .one, e => hv (e .here)
  | _, _, f, df, v, hv, .sum A B, e => by
    change (finrun tt (tabDer f df A _) ρ >>= fun a => finrun tt (tabDer f df B _) ρ >>= fun c =>
      pure (a, c)) = _
    rw [finrun_tabDer tt ρ f df v hv A, pure_bind, finrun_tabDer tt ρ f df v hv B, pure_bind]
    rfl
  | _, _, f, df, v, hv, .prod A B, e =>
    finrun_tabDer tt ρ _ _ _ (fun p => finrun_tabDer tt ρ f df v hv B (fun q => e (.pair p q))) A id

/-- The derivation of the table of the generator `j`. -/
abbrev genDer {n : Nat} {Δ : BoundCtx (Ty α) n} (j : J.Idx) :
    Derivation Σ' Γ₀ Δ (tableOf (n := n) j) (tabTyOf (dout j) (din j)) :=
  tabDer (fun p => .op (FinSig.fam j : Σ') (lit p))
    (fun p => .op (f := (FinSig.fam j : Σ')) (litDer p)) (din j) id

theorem finrun_genDer (tt : FinTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) (j : J.Idx) :
    finrun tt (genDer (Δ := Δ) j) ρ = pure (tabValF (tt j) id) :=
  finrun_tabDer tt ρ _ _ (tt j) (fun p => by
    change (finrun tt (litDer p) ρ >>=
      Isotope.Semantics.InstructionModel.eval (TM tt) (FinSig.fam j : Σ')) = _
    rw [finrun_lit, pure_bind, tag_eval_disc, toIdx_val]) (din j) id

/-- The derivation of the sub-family table over `A`, embedded into `J` by `e`. -/
def famDer {n : Nat} {Δ : BoundCtx (Ty α) n} : (A : ETy) → (e : A.Idx → J.Idx) →
    Derivation Σ' Γ₀ Δ (PreEnum.tableTm A (fun q => tableOf (e q)))
      (depTy A (fun q => tabTyOf (dout (e q)) (din (e q))))
  | .one, e => genDer (e .here)
  | .sum A B, e => .pair (famDer A (fun q => e (.inl q))) (famDer B (fun q => e (.inr q)))

theorem finrun_famDer (tt : FinTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) : (A : ETy) → (e : A.Idx → J.Idx) →
    finrun tt (famDer (Δ := Δ) A e) ρ = pure (famVal tt e)
  | .one, e => finrun_genDer tt ρ (e .here)
  | .sum A B, e => by
    change (finrun tt (famDer A _) ρ >>= fun a => finrun tt (famDer B _) ρ >>= fun c =>
      pure (a, c)) = _
    rw [finrun_famDer tt ρ A, pure_bind, finrun_famDer tt ρ B, pure_bind]
    rfl

/-- The family table derivation. -/
abbrev tableDer {n : Nat} {Δ : BoundCtx (Ty α) n} :
    Derivation Σ' Γ₀ Δ (famTable (n := n)) (famTy (α := α) (J := J) (din := din) (dout := dout)) :=
  famDer J id

/-- **The run of `t` at the table `tt` is the run of its body with the slot at
`tt`.** -/
theorem run_elim (tt : FinTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (ρ : BoundEnv (CVal α Σ') Δ) :
    finrun tt d ρ = PreProd.ocrun (absDerivation d) (ρ.snoc (famVal tt id)) := by
  rw [finrun_of_abortEquiv tt d (.let₁ tableDer (absDerivation d))
    (Refinement.equiv (elim_equiv d.toHasType)) ρ]
  rw [← finrun_eq_ocrun tt (absDerivation d) (finAbs_finfree 0 t)]
  change (finrun tt tableDer ρ >>= fun x => finrun tt (absDerivation d) (ρ.snoc x)) = _
  rw [show finrun tt (tableDer (Δ := Δ)) ρ = pure (famVal tt id) from finrun_famDer tt ρ J id,
    pure_bind]

/-! ## Transport and completeness -/

omit [∀ k, Preorder (P k)] in
theorem pure_incl (f : Σ') (h : IsPure false f) : IsPure FinEff.pure f := by
  cases f with
  | gen g => rfl
  | prim key p => cases h

/-- **Refinement at `PrSig`'s test `false` is refinement at `FinEff.pure`.** -/
theorem refine_mono_fin {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : Refinement false Γ₀ Qp β a b A) : Refinement FinEff.pure Γ₀ Qd β a b A := by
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

/-- The entry of a table value at a canonical input. -/
def entry {O : Ty α} : {A : FTy} → CVal α Σ' (tabTyOf O A) → A.Idx → CVal α Σ' O
  | .one, v, _ => v
  | .sum _ _, v, .inl p => entry v.1 p
  | .sum _ _, v, .inr p => entry v.2 p
  | .prod _ B, v, .pair p q => entry (A := B) (entry (O := tabTyOf O B) v p) q

omit [∀ k, Preorder (P k)] in
theorem tabValF_of_entries : {In : FTy} → {O : Ty α} → (t : In.Idx → CVal α Σ' O) → (A : FTy) →
    (e : A.Idx → In.Idx) → (v : CVal α Σ' (tabTyOf O A)) →
    (∀ p, t (e p) = entry v p) → tabValF t e = v
  | _, _, _, .one, _, _, h => h .here
  | _, _, t, .sum A B, e, (v₁, v₂), h => Prod.ext
      (tabValF_of_entries t A (fun p => e (.inl p)) v₁ (fun p => h (.inl p)))
      (tabValF_of_entries t B (fun p => e (.inr p)) v₂ (fun p => h (.inr p)))
  | _, O, t, .prod A B, e, v, h => tabValF_of_entries (O := tabTyOf O B) _ A id v
      (fun p => tabValF_of_entries t B (fun q => e (.pair p q)) _ (fun q => h (.pair p q)))

/-- The entry of a family table value at a generator. -/
def famEntry : {A : ETy} → (e : A.Idx → J.Idx) →
    CVal α Σ' (depTy A (fun q => tabTyOf (dout (e q)) (din (e q)))) → (q : A.Idx) →
    CVal α Σ' (tabTyOf (dout (e q)) (din (e q)))
  | .one, _, v, .here => v
  | .sum _ _, e, v, .inl q => famEntry (fun r => e (.inl r)) v.1 q
  | .sum _ _, e, v, .inr q => famEntry (fun r => e (.inr r)) v.2 q

omit [∀ k, Preorder (P k)] in
theorem famVal_of_entries (tt : FinTables α Σ' J din dout) : (A : ETy) → (e : A.Idx → J.Idx) →
    (v : CVal α Σ' (depTy A (fun q => tabTyOf (dout (e q)) (din (e q))))) →
    (∀ q, tabValF (tt (e q)) id = famEntry e v q) → famVal tt e = v
  | .one, _, _, h => h .here
  | .sum A B, e, (v₁, v₂), h => Prod.ext
      (famVal_of_entries tt A (fun q => e (.inl q)) v₁ (fun q => h (.inl q)))
      (famVal_of_entries tt B (fun q => e (.inr q)) v₂ (fun q => h (.inr q)))

omit [∀ k, Preorder (P k)] in
/-- Every family table value is the value of independent value tables. -/
theorem slot_realized (v : CVal α Σ' (famTy (α := α) (J := J) (din := din) (dout := dout))) :
    ∃ tt : FinTables α Σ' J din dout, famVal tt id = v :=
  ⟨fun j p => entry (famEntry id v j) p,
    famVal_of_entries _ J id v (fun j => tabValF_of_entries _ (din j) id _ (fun _ => rfl))⟩

omit [∀ k, Preorder (P k)] in
/-- **Every value of the family slot is realized by independent value tables.** -/
theorem slot_cases {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ' : BoundEnv (CVal α Σ') (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout)))) :
    ∃ (ρ : BoundEnv (CVal α Σ') Δ) (tt : FinTables α Σ' J din dout), ρ' = ρ.snoc (famVal tt id) := by
  refine ⟨fun i => ρ' i.succ, fun j p => entry (famEntry id (ρ' 0) j) p,
    funext fun i => ?_⟩
  cases i using Fin.cases with
  | zero =>
    exact (famVal_of_entries _ J id (ρ' 0) (fun j =>
      tabValF_of_entries _ (din j) id _ (fun _ => rfl))).symm
  | succ i => rfl

/-- **Readback from the value-table models**, at every bound context: inclusion
of the runs at every truth table implies refinement at `FinEff.pure`. -/
theorem refine_of_finrun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (tt : FinTables α Σ' J din dout) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (finrun tt d ρ) ⊆ Tagged.outcomes (finrun tt e ρ)) :
    Refinement FinEff.pure Γ₀ Qd Δ t u A := by
  have body : Refinement false Γ₀ Qp (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout))) (finAbs 0 t) (finAbs 0 u) A := by
    apply PreProd.refine_of_ocrun (absDerivation d) (absDerivation e)
    intro ρ'
    obtain ⟨ρ, tt, rfl⟩ := slot_cases ρ'
    rw [← run_elim tt d ρ, ← run_elim tt e ρ]
    exact le tt ρ
  have hd : HasType Σ' Γ₀ Δ (famTable (n := n)) (famTy (α := α) (J := J) (din := din) (dout := dout)) :=
    famTable_typed
  exact (Refinement.equiv (elim_equiv d.toHasType)).trans
    ((Refinement.let₁ (Refinement.refl hd) (refine_mono_fin body)).trans
      (Refinement.equiv (elim_equiv e.toHasType).symm))

/-- **Completeness with typed-result generators**, at every bound context. -/
theorem refinement_of_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (hv : OrderedLocallySmallValidity FinEff.pure (Ordered.embedTheory (finTheory (G := G)
      (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)) :
    Refinement FinEff.pure Γ₀ Qd Δ t u A :=
  refine_of_finrun d e (fun tt ρ => finrun_le_of_valid tt d e hv ρ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreFinProofs
