module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure.Defs

/-! # Symbolic substitution of control trees

- `Agree`, `symT`: a symbol read over a context with the same atom slots.
- `SymSub`, `treeSubst`: a control tree read through a substitution that
  sends atom slots to atom variables and every slot to a pure,
  product-calling, exactly typed term. Symbols mention atom slots only, so a
  slot of product type may go to a pair of variables: this is the eta step
  that destructures a whole request reply (`ClosureProofs.req_pair`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSubstProofs

open LocallyNameless (Derivation HasType Pure Tm)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

/-- Two contexts with the same atom slots. -/
@[expose] def Agree {n : Nat} (Γ Γ' : BoundCtx (Ty α) n) : Prop :=
  ∀ (i : Fin n) (a : α), Γ.get i = .base a ↔ Γ'.get i = .base a

theorem agree_refl {n : Nat} (Γ : BoundCtx (Ty α) n) : Agree Γ Γ := fun _ _ => Iff.rfl

theorem agree_snoc {n : Nat} {Γ Γ' : BoundCtx (Ty α) n} (h : Agree Γ Γ') {X X' : Ty α}
    (hX : ∀ a : α, X = .base a ↔ X' = .base a) : Agree (Γ.snoc X) (Γ'.snoc X') := by
  intro i a
  cases i using Fin.cases with
  | zero => exact hX a
  | succ i => exact h i a

/-- A symbol read over a context with the same atom slots. -/
@[expose] def symT {n : Nat} {Γ Γ' : BoundCtx (Ty α) n} (h : Agree Γ Γ') :
    {A : Ty α} → Symbol Γ A → Symbol Γ' A
  | _, .var i a hi => .var i a ((h i a).mp hi)
  | _, .unit => .unit
  | _, .pair a b => .pair (symT h a) (symT h b)
  | _, .inl a => .inl (symT h a)
  | _, .inr b => .inr (symT h b)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem symT_term {n : Nat} {Γ Γ' : BoundCtx (Ty α) n} (h : Agree Γ Γ') :
    {A : Ty α} → (s : Symbol Γ A) → ((symT h s).term : Tm Empty Φ n) = s.term
  | _, .var _ _ _ => rfl
  | _, .unit => rfl
  | _, .pair a b => by
    change Tm.pair (symT h a).term (symT h b).term = Tm.pair a.term b.term
    rw [symT_term h a, symT_term h b]
  | _, .inl a => by
    change Tm.inl (symT h a).term = Tm.inl a.term
    rw [symT_term h a]
  | _, .inr b => by
    change Tm.inr (symT h b).term = Tm.inr b.term
    rw [symT_term h b]

theorem sym_prodCalls {n : Nat} {Γ : BoundCtx (Ty α) n} :
    {A : Ty α} → (s : Symbol Γ A) → ProdCalls (α := α) pe (s.term : Tm Empty Φ n)
  | _, .var _ _ _ => trivial
  | _, .unit => trivial
  | _, .pair a b => ⟨sym_prodCalls a, sym_prodCalls b⟩
  | _, .inl a => sym_prodCalls a
  | _, .inr b => sym_prodCalls b

omit [HasEff Φ ε] in
/-- A symbol typed at an atom type is a variable. -/
theorem sym_base {n : Nat} {Γ Γ' : BoundCtx (Ty α) n} {A X : Ty α} (s : Symbol Γ A)
    (hs : HasType Φ Γ₀ Γ' (s.term : Tm Empty Φ n) X) {a : α} (hX : X = .base a) :
    ∃ j : Fin n, (s.term : Tm Empty Φ n) = .bv j ∧ Γ'.get j = .base a := by
  cases s with
  | var i b hi =>
    cases hs
    exact ⟨i, rfl, hX⟩
  | unit => cases hs; cases hX
  | pair a b => cases hs; cases hX
  | inl a => cases hs; cases hX
  | inr b => cases hs; cases hX

/-- A symbolic substitution: atom slots go to atom variables; every image is
pure, product-calling and exactly typed. -/
@[expose] def SymSub (pe : ε) {n m : Nat} (Γ : BoundCtx (Ty α) n) (Δ : BoundCtx (Ty α) m)
    (σ : Fin n → Tm Empty Φ m) : Prop :=
  (∀ i a, Γ.get i = .base a → ∃ j, σ i = .bv j ∧ Δ.get j = .base a) ∧ (∀ i, Pure pe (σ i)) ∧
    (∀ i, ProdCalls (α := α) pe (σ i)) ∧ LocallyNameless.TypedSubst (Φ := Φ) (Γ := Γ₀) Γ Δ σ

/-- A symbol read through a symbolic substitution. -/
@[expose] noncomputable def symS {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}
    {σ : Fin n → Tm Empty Φ m} (h : SymSub pe Γ Δ σ) : {A : Ty α} → Symbol Γ A → Symbol Δ A
  | _, .var i a hi => .var (h.1 i a hi).choose a (h.1 i a hi).choose_spec.2
  | _, .unit => .unit
  | _, .pair a b => .pair (symS h a) (symS h b)
  | _, .inl a => .inl (symS h a)
  | _, .inr b => .inr (symS h b)

theorem symS_term {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}
    {σ : Fin n → Tm Empty Φ m} (h : SymSub pe Γ Δ σ) :
    {A : Ty α} → (s : Symbol Γ A) → ((symS h s).term : Tm Empty Φ m) = (s.term).bsubst σ
  | _, .var i a hi => (h.1 i a hi).choose_spec.1.symm
  | _, .unit => rfl
  | _, .pair a b => by
    change Tm.pair (symS h a).term (symS h b).term = Tm.pair (a.term.bsubst σ) (b.term.bsubst σ)
    rw [symS_term h a, symS_term h b]
  | _, .inl a => by
    change Tm.inl (symS h a).term = Tm.inl (a.term.bsubst σ)
    rw [symS_term h a]
  | _, .inr b => by
    change Tm.inr (symS h b).term = Tm.inr (b.term.bsubst σ)
    rw [symS_term h b]

theorem sub_up {n m : Nat} {Γ : BoundCtx (Ty α) n} {Δ : BoundCtx (Ty α) m}
    {σ : Fin n → Tm Empty Φ m} (h : SymSub pe Γ Δ σ) (X : Ty α) :
    SymSub pe (Γ.snoc X) (Δ.snoc X) (Tm.upSub σ) := by
  refine ⟨fun i a hi => ?_, LocallyNameless.Pure.upSub h.2.1,
    fun i => Fin.cases trivial (fun j => QueryReplayProofs.prodCalls_rename _ (h.2.2.1 j)) i,
    h.2.2.2.up X⟩
  cases i using Fin.cases with
  | zero => exact ⟨0, rfl, hi⟩
  | succ i =>
    obtain ⟨j, hj, hΔ⟩ := h.1 i a hi
    refine ⟨j.succ, ?_, hΔ⟩
    change (σ i).lift = _
    rw [hj]
    rfl

/-- A control tree read through a symbolic substitution. -/
@[expose] noncomputable def treeSubst : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Δ : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (σ : Fin n → Tm Empty Φ m) → SymSub pe Γ Δ σ → ControlTree Φ Δ
  | _, _, _, _, .leaf, _, _ => .leaf
  | _, _, _, _, .node f arg (A := A) (B := B) htrg l r, σ, h =>
      .node f (symS h arg) htrg (treeSubst l (Tm.upSub σ) (sub_up h A))
        (treeSubst r (Tm.upSub σ) (sub_up h B))
  | _, _, _, _, .req g a t, σ, h => .req g (symS h a) (treeSubst t (Tm.upSub σ) (sub_up h _))
  | _, _, _, _, .pair g a (A := A) (B := B) htrg t, σ, h =>
      .pair g (symS h a) htrg (treeSubst t (Tm.upSub (Tm.upSub σ)) (sub_up (sub_up h A) B))
  | _, _, _, _, .sum g a (A := A) (B := B) htrg l r, σ, h =>
      .sum g (symS h a) htrg (treeSubst l (Tm.upSub σ) (sub_up h A))
        (treeSubst r (Tm.upSub σ) (sub_up h B))

@[expose] noncomputable def fillSubst {C : Ty α} : {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Δ : BoundCtx (Ty α) m} → (T : ControlTree Φ Γ) → (σ : Fin n → Tm Empty Φ m) →
    (h : SymSub pe Γ Δ σ) → T.Fill C → (treeSubst T σ h).Fill C
  | _, _, _, _, .leaf, σ, h, F =>
      (⟨0, Fin.elim0, (bindQueries F.q F.body).bsubst σ,
        Classical.choice (Derivation.ofHasType
          (HasType.bsubst h.2.2.2 (bindDerivation F.q F.deriv).toHasType))⟩ : LeafFill Φ _ C)
  | _, _, _, _, .node _ _ _ l r, _, _, F => (fillSubst l _ _ F.1, fillSubst r _ _ F.2)
  | _, _, _, _, .req _ _ t, _, _, F => fillSubst t _ _ F
  | _, _, _, _, .pair _ _ _ t, _, _, F => fillSubst t _ _ F
  | _, _, _, _, .sum _ _ _ l r, _, _, F => (fillSubst l _ _ F.1, fillSubst r _ _ F.2)

theorem treeSubst_term {C : Ty α} : {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Δ : BoundCtx (Ty α) m} → (T : ControlTree Φ Γ) → (σ : Fin n → Tm Empty Φ m) →
    (h : SymSub pe Γ Δ σ) → (F : T.Fill C) →
      (treeSubst T σ h).term (fillSubst T σ h F) = (T.term F).bsubst σ
  | _, _, _, _, .leaf, _, _, _ => rfl
  | _, _, _, _, .node f arg _ l r, σ, h, F => by
    change Tm.case (.op f (symS h arg).term) ((treeSubst l _ _).term (fillSubst l _ _ F.1))
        ((treeSubst r _ _).term (fillSubst r _ _ F.2)) =
      Tm.case (.op f (arg.term.bsubst σ)) ((l.term F.1).bsubst (Tm.upSub σ))
        ((r.term F.2).bsubst (Tm.upSub σ))
    rw [symS_term, treeSubst_term l, treeSubst_term r]
  | _, _, _, _, .req g a t, σ, h, F => by
    change Tm.let₁ (.op g (symS h a).term) ((treeSubst t _ _).term (fillSubst t _ _ F)) =
      Tm.let₁ (.op g (a.term.bsubst σ)) ((t.term F).bsubst (Tm.upSub σ))
    rw [symS_term, treeSubst_term t]
  | _, _, _, _, .pair g a _ t, σ, h, F => by
    change Tm.let₂ (.op g (symS h a).term) ((treeSubst t _ _).term (fillSubst t _ _ F)) =
      Tm.let₂ (.op g (a.term.bsubst σ)) ((t.term F).bsubst (Tm.upSub (Tm.upSub σ)))
    rw [symS_term, treeSubst_term t]
  | _, _, _, _, .sum g a _ l r, σ, h, F => by
    change Tm.case (.op g (symS h a).term) ((treeSubst l _ _).term (fillSubst l _ _ F.1))
        ((treeSubst r _ _).term (fillSubst r _ _ F.2)) =
      Tm.case (.op g (a.term.bsubst σ)) ((l.term F.1).bsubst (Tm.upSub σ))
        ((r.term F.2).bsubst (Tm.upSub σ))
    rw [symS_term, treeSubst_term l, treeSubst_term r]

theorem treeSubst_opsOK : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Δ : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (σ : Fin n → Tm Empty Φ m) → (h : SymSub pe Γ Δ σ) →
      T.OpsOK pe → (treeSubst T σ h).OpsOK pe
  | _, _, _, _, .leaf, _, _, _ => trivial
  | _, _, _, _, .node _ _ _ l r, _, _, hT =>
    ⟨hT.1, treeSubst_opsOK l _ _ hT.2.1, treeSubst_opsOK r _ _ hT.2.2⟩
  | _, _, _, _, .req _ _ t, _, _, hT => ⟨hT.1, treeSubst_opsOK t _ _ hT.2⟩
  | _, _, _, _, .pair _ _ _ t, _, _, hT => ⟨hT.1, treeSubst_opsOK t _ _ hT.2⟩
  | _, _, _, _, .sum _ _ _ l r, _, _, hT =>
    ⟨hT.1, treeSubst_opsOK l _ _ hT.2.1, treeSubst_opsOK r _ _ hT.2.2⟩

theorem treeSubst_retOK {C : Ty α} : {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Δ : BoundCtx (Ty α) m} → (T : ControlTree Φ Γ) → (σ : Fin n → Tm Empty Φ m) →
    (h : SymSub pe Γ Δ σ) → (F : T.Fill C) → T.RetOK pe F →
      (treeSubst T σ h).RetOK pe (fillSubst T σ h F)
  | _, _, _, _, .leaf, _, h, F, hF => by
    obtain ⟨k, q, b, e⟩ := F
    cases k with
    | zero => exact ⟨hF.1.bsubst h.2.1, AdaptiveMixedProofs.prodCalls_bsubst h.2.2.1 hF.2⟩
    | succ k => exact hF.elim
  | _, _, _, _, .node _ _ _ l r, _, _, F, hF =>
    ⟨treeSubst_retOK l _ _ F.1 hF.1, treeSubst_retOK r _ _ F.2 hF.2⟩
  | _, _, _, _, .req _ _ t, _, _, F, hF => treeSubst_retOK t _ _ F hF
  | _, _, _, _, .pair _ _ _ t, _, _, F, hF => treeSubst_retOK t _ _ F hF
  | _, _, _, _, .sum _ _ _ l r, _, _, F, hF =>
    ⟨treeSubst_retOK l _ _ F.1 hF.1, treeSubst_retOK r _ _ F.2 hF.2⟩

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlSubstProofs
