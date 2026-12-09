module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreRes.Elim
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Thms
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreProd.Reflect
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ProdCalls
public import Silmaril.SSA.Isotope.LetIter.Categorical.Ordered.TraceModel.Thms
public import Silmaril.SSA.Isotope.LetIter.Categorical.Kleisli.Thms

/-! # Proofs: value-table models and Elgot conservativity for typed results

- `resModel tt` is in the ordered strong Elgot class at `REff.pure` for every
  family of value tables `tt j : (din j).Idx → CVal (dout j)`, chosen
  independently per generator. Each `fam j` is the central pure lookup map
  `x ↦ tt j (canonical x)` (`tag_respectsPure`, `tag_pureInstr`). Validity
  includes `rrun tt` runs (`rrun_le_of_valid`);
- on terms with no family call, `rrun tt` is `PreProd.ocrun` (`rrun_eq_ocrun`);
- `run_elim`: the run of `t` at `tt` is the run of `rAbs 0 t` with the slot at
  `famVal tt id`;
- `slot_cases`: **every value of the family slot is realized** by value tables:
  each entry of the slot value, whatever codes it holds, is a table entry;
- `refine_mono_res`: refinement at `PrSig`'s test `false` is refinement at
  `REff.pure`;
- `refine_of_rrun`: inclusion at every family of value tables covers every value
  of the slot, so `PreProd`'s readback gives the body refinement, which
  `let x = famTable in _` reassembles.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreResProofs

open CategoryTheory
open LocallyNameless (AbortEquiv AbortSequence Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open LetIter.Semantics.Categorical
open LetIter.Semantics.Categorical.Ordered (OrderedLocallySmallValidity)
open LetIter.Semantics.Categorical.Ordered.TraceModel
open PreProd (PrSig PTy)
open PreRes
open PreEnum (ETy tableTm proj look)
open PreEnum.ETy
open PreEnumProofs (lit_rename)

set_option backward.isDefEq.respectTransparency false

variable {α : Type} {K : Type} {G : Type} {gsrc : G → Ty α} {gtrg : G → PTy α} {P : K → Type}
  {src trg : K → Ty α} {J : ETy} {din : J.Idx → ETy} {dout : J.Idx → Ty α} [∀ k, Preorder (P k)]

local notation "Σ'" => RSig G gsrc gtrg K P src trg J din dout
local notation "TM" => resModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P)
  (src := src) (trg := trg)
local notation "OM" => PreProd.ocodeModel (G := G) (gsrc := gsrc) (gtrg := gtrg) (K := K ⊕ J.Idx)
  (P := RP J P) (src := rsrc din src) (trg := rtrg dout trg)
local notation "JT" => Kleisli.Adjunction.toKleisli (ofTypeMonad (CObs α (RSig G gsrc gtrg K P src trg J din dout)))
local notation "MT" => ofTypeModel (CVal α (RSig G gsrc gtrg K P src trg J din dout))
local notation "Qd" => Ordered.caseTheory (resTheory (G := G) (gsrc := gsrc) (gtrg := gtrg)
  (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout))
local notation "Qp" => Ordered.caseTheory (PreProd.prodTheory (G := G) (gsrc := gsrc)
  (gtrg := gtrg) (K := K ⊕ J.Idx) (P := RP J P) (src := rsrc din src) (trg := rtrg dout trg))

/-! ## The value-table models -/

theorem tag_eval_of {tt : ResTables α Σ' J din dout} {f : Σ'} (hf : isFam f = false) (x : CVal α Σ' (instrSrc f)) :
    Isotope.Semantics.InstructionModel.eval (TM tt) f x =
      Isotope.Semantics.InstructionModel.eval OM f x := by
  cases f with
  | gen g => rfl
  | prim key p =>
    cases key with
    | inr j => cases hf
    | inl k => rfl

theorem tag_eval_disc (tt : ResTables α Σ' J din dout) (j : J.Idx) (x : CVal α Σ' ((din j).ty (α := α))) :
    Isotope.Semantics.InstructionModel.eval (TM tt) (RSig.fam j : Σ') x =
      pure (tt j ((din j).toIdx x)) :=
  rfl

omit [∀ k, Preorder (P k)] in
theorem eff_not_pure (k : K) (p : P k) : ¬ IsPure REff.pure (RSig.eprim k p : Σ') := by
  intro h
  cases h

theorem tag_respectsPure (tt : ResTables α Σ' J din dout) :
    Isotope.Semantics.InstructionModel.RespectsPure (ε := REff) (TM tt) := by
  intro f h
  cases f with
  | gen g => exact ⟨PreProdProofs.genVal g, fun _ => rfl⟩
  | prim key p =>
    cases key with
    | inr j => exact ⟨fun x => tt j ((din j).toIdx x), fun _ => rfl⟩
    | inl k => exact (eff_not_pure k p h).elim

/-- Repaired equations at `REff.pure` are sound in the value-table models. -/
theorem rrun_of_abortEquiv (tt : ResTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (h : AbortEquiv REff.pure Γ₀ β t u A) (ρ : BoundEnv (CVal α Σ') β) :
    rrun tt d ρ = rrun tt e ρ := by
  classical
  have := LetIter.Semantics.Categorical.denote_eq_of_abortEquiv_nil (fun _ : α => Code Σ') (TM tt)
    (tag_respectsPure tt) h.toLetIter (Morphism.CaseIter.derivation d)
    (Morphism.CaseIter.derivation e) ρ
  simp only [Morphism.CaseIter.denote_derivation] at this
  exact this

/-- **On terms with no family call a value-table model is the request model.** -/
theorem rrun_eq_ocrun (tt : ResTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (hd : RFree t) (ρ : BoundEnv (CVal α Σ') β) :
    rrun tt d ρ = PreProd.ocrun d ρ := by
  induction d with
  | fv => rfl
  | bv => rfl
  | unit => rfl
  | op _ ih =>
    simp only [rrun, PreProd.ocrun] at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hd.2]
    apply bind_congr
    intro x
    exact tag_eval_of hd.1 x
  | inl _ ih | inr _ ih | abort _ ih =>
    simp only [rrun, PreProd.ocrun] at ih ⊢
    simp only [LocallyNameless.Derivation.denote, ih hd]
  | pair _ _ left right =>
    simp only [rrun, PreProd.ocrun] at left right ⊢
    simp only [LocallyNameless.Derivation.denote, left hd.1, right hd.2]
  | let₁ _ _ producer body =>
    simp only [rrun, PreProd.ocrun] at producer body ⊢
    simp only [LocallyNameless.Derivation.denote, producer hd.1]
    apply bind_congr
    intro value
    exact body hd.2 _
  | let₂ _ _ producer body =>
    simp only [rrun, PreProd.ocrun] at producer body ⊢
    simp only [LocallyNameless.Derivation.denote, producer hd.1]
    apply bind_congr
    intro value
    exact body hd.2 _
  | case _ _ _ scrutinee left right =>
    simp only [rrun, PreProd.ocrun] at scrutinee left right ⊢
    simp only [LocallyNameless.Derivation.denote, scrutinee hd.1]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Σ') _ _ value with
    | inl a => exact left hd.2.1 _
    | inr c => exact right hd.2.2 _

theorem tag_coherent (tt : ResTables α Σ' J din dout) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    TypingCoherent (ν := Empty) JT MT Σ' := by
  classical
  exact typingCoherent_ofType (ν := Empty) (fun _ : α => Code Σ') (TM tt)

/-- In a value-table model, the family and product generators are value maps. -/
theorem tag_pureInstr (tt : ResTables α Σ' J din dout) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    ∀ f : Σ', IsPure REff.pure f → ∃ p : (MT).obj (instrSrc f) ⟶ (MT).obj (instrTrg f),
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
theorem tag_sound (tt : ResTables α Σ' J din dout) :
    letI := ofInstructionModel (CVal α Σ') (TM tt)
    ∀ {m : Nat} {γ : BoundCtx (Ty α) m} {x y : LetIter.LocallyNameless.Tm Empty Σ' m} {B : Ty α},
      Ordered.embedTheory resTheory γ x y B →
      ∀ (dx : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ x B)
        (dy : LetIter.LocallyNameless.Derivation Σ' Γ₀ γ y B), denote JT MT dx ≤ denote JT MT dy := by
  let _ := ofInstructionModel (CVal α Σ') (TM tt)
  intro m γ x y B ⟨a, c, ⟨k, p, q, t, hpq, ha, hc⟩, hx, hy⟩ dx dy
  subst ha hc hx hy
  have h := dx.toHasType
  change LetIter.LocallyNameless.HasType Σ' Γ₀ γ (.op (RSig.eprim k p) (Morphism.CaseIter.embed t)) B
    at h
  cases h with
  | op ht =>
    obtain ⟨dt⟩ := LetIter.LocallyNameless.Derivation.ofHasType ht
    rw [tag_coherent tt dx (.op dt), tag_coherent tt dy (.op (f := (RSig.eprim k q : Σ')) dt)]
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

theorem tag_arrow_apply (tt : ResTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ β t A) (packed : boundObj MT β) :
    let _ := ofInstructionModel (CVal α Σ') (TM tt)
    (denote JT MT (Morphism.CaseIter.derivation d)).of (PUnit.unit, packed) =
      rrun tt d (boundEnv (CVal α Σ') packed) := by
  intro _
  refine (denoteOfType_eq (Γ := Γ₀) (CVal α Σ') (TM tt) (Morphism.CaseIter.derivation d)
    PUnit.unit packed).trans ?_
  simp only [Morphism.CaseIter.denote_derivation, rrun]
  congr 1
  funext x
  exact x.elim

/-- Validity at `REff.pure` includes the runs of every value-table model. -/
theorem rrun_le_of_valid (tt : ResTables α Σ' J din dout) {n : Nat} {β : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n}
    {A : Ty α} (d : Derivation Σ' Γ₀ β t A) (e : Derivation Σ' Γ₀ β u A)
    (hv : OrderedLocallySmallValidity REff.pure (Ordered.embedTheory (resTheory (G := G)
      (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e))
    (ρ : BoundEnv (CVal α Σ') β) : Tagged.outcomes (rrun tt d ρ) ⊆ Tagged.outcomes (rrun tt e ρ) := by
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
    Derivation Σ' Γ₀ (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout))) (rAbs 0 t) A :=
  Classical.choice (Derivation.ofHasType
    (rAbs_typed d.toHasType 0 rfl (fun i => by rw [Fin.succAbove_zero]; rfl)))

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

theorem rrun_lit (tt : ResTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) {A : ETy} (p : A.Idx) :
    rrun tt (litDer (Δ := Δ) p) ρ = pure (val p) := by
  induction p with
  | here => rfl
  | inl p ih =>
    change (rrun tt (litDer p) ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr p ih =>
    change (rrun tt (litDer p) ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

/-- The derivation of the sub-table over `A` of the generator `j`. -/
def tabDer {n : Nat} {Δ : BoundCtx (Ty α) n} (j : J.Idx) : (A : ETy) → (e : A.Idx → (din j).Idx) →
    Derivation Σ' Γ₀ Δ (tableTm A (fun p => .op (RSig.fam j : Σ') (lit (e p))))
      (tabTyOf (dout j) A)
  | .one, e => .op (f := (RSig.fam j : Σ')) (litDer (e .here))
  | .sum A B, e => .pair (tabDer j A (fun p => e (.inl p))) (tabDer j B (fun p => e (.inr p)))

theorem rrun_tabDer (tt : ResTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) (j : J.Idx) : (A : ETy) → (e : A.Idx → (din j).Idx) →
    rrun tt (tabDer (Δ := Δ) j A e) ρ = pure (tabValV (tt j) e)
  | .one, e => by
    change (rrun tt (litDer (e .here)) ρ >>=
      Isotope.Semantics.InstructionModel.eval (TM tt) (RSig.fam j : Σ')) = _
    rw [rrun_lit, pure_bind, tag_eval_disc, toIdx_val]
    rfl
  | .sum A B, e => by
    change (rrun tt (tabDer j A _) ρ >>= fun a => rrun tt (tabDer j B _) ρ >>= fun c =>
      pure (a, c)) = _
    rw [rrun_tabDer tt ρ j A, pure_bind, rrun_tabDer tt ρ j B, pure_bind]
    rfl

/-- The derivation of the sub-family table over `A`, embedded into `J` by `e`. -/
def famDer {n : Nat} {Δ : BoundCtx (Ty α) n} : (A : ETy) → (e : A.Idx → J.Idx) →
    Derivation Σ' Γ₀ Δ (tableTm A (fun q => tableOf (e q)))
      (depTy A (fun q => tabTyOf (dout (e q)) (din (e q))))
  | .one, e => tabDer (e .here) (din (e .here)) id
  | .sum A B, e => .pair (famDer A (fun q => e (.inl q))) (famDer B (fun q => e (.inr q)))

theorem rrun_famDer (tt : ResTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ : BoundEnv (CVal α Σ') Δ) : (A : ETy) → (e : A.Idx → J.Idx) →
    rrun tt (famDer (Δ := Δ) A e) ρ = pure (famVal tt e)
  | .one, e => rrun_tabDer tt ρ (e .here) (din (e .here)) id
  | .sum A B, e => by
    change (rrun tt (famDer A _) ρ >>= fun a => rrun tt (famDer B _) ρ >>= fun c =>
      pure (a, c)) = _
    rw [rrun_famDer tt ρ A, pure_bind, rrun_famDer tt ρ B, pure_bind]
    rfl

/-- The family table derivation. -/
abbrev tableDer {n : Nat} {Δ : BoundCtx (Ty α) n} :
    Derivation Σ' Γ₀ Δ (famTable (n := n)) (famTy (α := α) (J := J) (din := din) (dout := dout)) :=
  famDer J id

/-- **The run of `t` at the table `tt` is the run of its body with the slot at
`tt`.** -/
theorem run_elim (tt : ResTables α Σ' J din dout) {n : Nat} {Δ : BoundCtx (Ty α) n} {t : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (ρ : BoundEnv (CVal α Σ') Δ) :
    rrun tt d ρ = PreProd.ocrun (absDerivation d) (ρ.snoc (famVal tt id)) := by
  rw [rrun_of_abortEquiv tt d (.let₁ tableDer (absDerivation d))
    (Refinement.equiv (elim_equiv d.toHasType)) ρ]
  rw [← rrun_eq_ocrun tt (absDerivation d) (rAbs_rfree 0 t)]
  change (rrun tt tableDer ρ >>= fun x => rrun tt (absDerivation d) (ρ.snoc x)) = _
  rw [show rrun tt (tableDer (Δ := Δ)) ρ = pure (famVal tt id) from rrun_famDer tt ρ J id,
    pure_bind]

/-! ## Transport and completeness -/

omit [∀ k, Preorder (P k)] in
theorem pure_incl (f : Σ') (h : IsPure false f) : IsPure REff.pure f := by
  cases f with
  | gen g => rfl
  | prim key p => cases h

/-- **Refinement at `PrSig`'s test `false` is refinement at `REff.pure`.** -/
theorem refine_mono_res {n : Nat} {β : BoundCtx (Ty α) n} {a b : Tm Empty Σ' n} {A : Ty α}
    (h : Refinement false Γ₀ Qp β a b A) : Refinement REff.pure Γ₀ Qd β a b A := by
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
def entry {O : Ty α} : {A : ETy} → CVal α Σ' (tabTyOf O A) → A.Idx → CVal α Σ' O
  | .one, v, _ => v
  | .sum _ _, v, .inl p => entry v.1 p
  | .sum _ _, v, .inr p => entry v.2 p

omit [∀ k, Preorder (P k)] in
theorem tabValV_of_entries {In : ETy} {O : Ty α} (t : In.Idx → CVal α Σ' O) : (A : ETy) →
    (e : A.Idx → In.Idx) → (v : CVal α Σ' (tabTyOf O A)) →
    (∀ p, t (e p) = entry v p) → tabValV t e = v
  | .one, _, _, h => h .here
  | .sum A B, e, (v₁, v₂), h => Prod.ext
      (tabValV_of_entries t A (fun p => e (.inl p)) v₁ (fun p => h (.inl p)))
      (tabValV_of_entries t B (fun p => e (.inr p)) v₂ (fun p => h (.inr p)))

/-- The entry of a family table value at a generator. -/
def famEntry : {A : ETy} → (e : A.Idx → J.Idx) →
    CVal α Σ' (depTy A (fun q => tabTyOf (dout (e q)) (din (e q)))) → (q : A.Idx) →
    CVal α Σ' (tabTyOf (dout (e q)) (din (e q)))
  | .one, _, v, .here => v
  | .sum _ _, e, v, .inl q => famEntry (fun r => e (.inl r)) v.1 q
  | .sum _ _, e, v, .inr q => famEntry (fun r => e (.inr r)) v.2 q

omit [∀ k, Preorder (P k)] in
theorem famVal_of_entries (tt : ResTables α Σ' J din dout) : (A : ETy) → (e : A.Idx → J.Idx) →
    (v : CVal α Σ' (depTy A (fun q => tabTyOf (dout (e q)) (din (e q))))) →
    (∀ q, tabValV (tt (e q)) id = famEntry e v q) → famVal tt e = v
  | .one, _, _, h => h .here
  | .sum A B, e, (v₁, v₂), h => Prod.ext
      (famVal_of_entries tt A (fun q => e (.inl q)) v₁ (fun q => h (.inl q)))
      (famVal_of_entries tt B (fun q => e (.inr q)) v₂ (fun q => h (.inr q)))

omit [∀ k, Preorder (P k)] in
/-- Every family table value is the value of independent value tables. -/
theorem slot_realized (v : CVal α Σ' (famTy (α := α) (J := J) (din := din) (dout := dout))) :
    ∃ tt : ResTables α Σ' J din dout, famVal tt id = v :=
  ⟨fun j p => entry (famEntry id v j) p,
    famVal_of_entries _ J id v (fun j => tabValV_of_entries _ (din j) id _ (fun _ => rfl))⟩

omit [∀ k, Preorder (P k)] in
/-- **Every value of the family slot is realized by independent value tables.** -/
theorem slot_cases {n : Nat} {Δ : BoundCtx (Ty α) n}
    (ρ' : BoundEnv (CVal α Σ') (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout)))) :
    ∃ (ρ : BoundEnv (CVal α Σ') Δ) (tt : ResTables α Σ' J din dout), ρ' = ρ.snoc (famVal tt id) := by
  refine ⟨fun i => ρ' i.succ, fun j p => entry (famEntry id (ρ' 0) j) p,
    funext fun i => ?_⟩
  cases i using Fin.cases with
  | zero =>
    exact (famVal_of_entries _ J id (ρ' 0) (fun j =>
      tabValV_of_entries _ (din j) id _ (fun _ => rfl))).symm
  | succ i => rfl

/-- **Readback from the value-table models**, at every bound context: inclusion
of the runs at every truth table implies refinement at `REff.pure`. -/
theorem refine_of_rrun {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (le : ∀ (tt : ResTables α Σ' J din dout) (ρ : BoundEnv (CVal α Σ') Δ),
      Tagged.outcomes (rrun tt d ρ) ⊆ Tagged.outcomes (rrun tt e ρ)) :
    Refinement REff.pure Γ₀ Qd Δ t u A := by
  have body : Refinement false Γ₀ Qp (Δ.snoc (famTy (α := α) (J := J) (din := din) (dout := dout))) (rAbs 0 t) (rAbs 0 u) A := by
    apply PreProd.refine_of_ocrun (absDerivation d) (absDerivation e)
    intro ρ'
    obtain ⟨ρ, tt, rfl⟩ := slot_cases ρ'
    rw [← run_elim tt d ρ, ← run_elim tt e ρ]
    exact le tt ρ
  have hd : HasType Σ' Γ₀ Δ (famTable (n := n)) (famTy (α := α) (J := J) (din := din) (dout := dout)) :=
    famTable_typed
  exact (Refinement.equiv (elim_equiv d.toHasType)).trans
    ((Refinement.let₁ (Refinement.refl hd) (refine_mono_res body)).trans
      (Refinement.equiv (elim_equiv e.toHasType).symm))

/-- **Completeness with typed-result generators**, at every bound context. -/
theorem refinement_of_valid {n : Nat} {Δ : BoundCtx (Ty α) n} {t u : Tm Empty Σ' n} {A : Ty α}
    (d : Derivation Σ' Γ₀ Δ t A) (e : Derivation Σ' Γ₀ Δ u A)
    (hv : OrderedLocallySmallValidity REff.pure (Ordered.embedTheory (resTheory (G := G)
      (gsrc := gsrc) (gtrg := gtrg) (K := K) (P := P) (src := src) (trg := trg) (J := J) (din := din) (dout := dout)))
      (Morphism.CaseIter.derivation d) (Morphism.CaseIter.derivation e)) :
    Refinement REff.pure Γ₀ Qd Δ t u A :=
  refine_of_rrun d e (fun tt ρ => rrun_le_of_valid tt d e hv ρ)

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.PreResProofs
