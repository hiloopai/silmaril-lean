module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Frag.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure

/-! # Compiling the fragment to control trees

- `compile`: every well-typed term of `Frag` is natively equal to a typed
  control tree with pure case operations, effectful requests and return
  leaves. Cases and requests are translated node for node, and `beta` is
  native `letBeta`.
- `frag_iff`: `AbortEquiv ↔ ValidAt` for any two typed terms of the
  fragment, through `ClosureProofs.ctl_iff`.
- `frag_tree`: a fixed test tree with residuals of a fragment kit is in the
  fragment. The kits of `Ragged`, `Phase`, `DeepSeg` and `SegSpec` are
  fragment kits, so their programs compare across kits and depths
  (`tree_iff`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FragProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

omit [HasEff Φ ε] in
private theorem op_inv {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {X : Ty α}
    (h : HasType Φ Γ₀ Γ t X) {f : Φ} {a : Tm Empty Φ n} (ht : t = .op f a) :
    X = instrTrg (τ := Ty α) f ∧ HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) f) := by
  cases h <;> cases ht
  exact ⟨rfl, ‹_›⟩

section Subst

open ControlNormalProofs (treeRename fillRename term_rename opsOK_rename)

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

@[expose] noncomputable def fillSubst {C : Ty α} : {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Δ : BoundCtx (Ty α) m} → (T : ControlTree Φ Γ) → (σ : Fin n → Tm Empty Φ m) →
    (h : SymSub pe Γ Δ σ) → T.Fill C → (treeSubst T σ h).Fill C
  | _, _, _, _, .leaf, σ, h, F =>
      (⟨0, Fin.elim0, (bindQueries F.q F.body).bsubst σ,
        Classical.choice (Derivation.ofHasType
          (HasType.bsubst h.2.2.2 (bindDerivation F.q F.deriv).toHasType))⟩ : LeafFill Φ _ C)
  | _, _, _, _, .node _ _ _ l r, _, _, F => (fillSubst l _ _ F.1, fillSubst r _ _ F.2)
  | _, _, _, _, .req _ _ t, _, _, F => fillSubst t _ _ F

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

theorem treeSubst_opsOK : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Δ : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (σ : Fin n → Tm Empty Φ m) → (h : SymSub pe Γ Δ σ) →
      T.OpsOK pe → (treeSubst T σ h).OpsOK pe
  | _, _, _, _, .leaf, _, _, _ => trivial
  | _, _, _, _, .node _ _ _ l r, _, _, hT =>
    ⟨hT.1, treeSubst_opsOK l _ _ hT.2.1, treeSubst_opsOK r _ _ hT.2.2⟩
  | _, _, _, _, .req _ _ t, _, _, hT => ⟨hT.1, treeSubst_opsOK t _ _ hT.2⟩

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

/-- The result type of a bound computation agrees with any typing of it on
being an atom. -/
theorem comp_base : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → {m : Tm Empty Φ n} →
    Comp pe Γ A m → ∀ {Γ' : BoundCtx (Ty α) n}, Agree Γ Γ' → ∀ {X : Ty α},
      HasType Φ Γ₀ Γ' m X → ∀ a : α, A = .base a ↔ X = .base a := by
  intro n Γ A m hc
  induction hc with
  | ret s =>
    intro Γ' hag X hm a
    cases s with
    | var i b hi =>
      cases hm
      rw [(hag i b).mp hi]
    | unit => cases hm; exact Iff.rfl
    | pair x y => cases hm; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | inl x => cases hm; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
    | inr y => cases hm; exact ⟨fun h => (by cases h), fun h => (by cases h)⟩
  | case f s htrg _ _ _ ihl _ =>
    intro Γ' hag X hm a
    cases hm with
    | case he hl hr =>
      obtain ⟨hX, _⟩ := op_inv he rfl
      have hAB := hX.trans htrg
      cases hAB
      exact ihl (agree_snoc hag (fun _ => Iff.rfl)) hl a
  | req g s _ _ ih =>
    intro Γ' hag X hm a
    cases hm with
    | let₁ ha hk =>
      obtain ⟨hX, _⟩ := op_inv ha rfl
      subst hX
      exact ih (agree_snoc hag (fun _ => Iff.rfl)) hk a
  | beta _ _ ih =>
    intro Γ' hag X hm a
    cases hm with
    | let₁ ha hb => exact ih hag (hb.instantiate ha) a
  | bind _ _ ih₁ ih₂ =>
    intro Γ' hag X hm a
    cases hm with
    | let₁ ha hb => exact ih₂ (agree_snoc hag (ih₁ hag ha)) hb a

/-- **Normalizing a bound computation.** A continuation, already a control
tree, is pushed through the bound computation by `bindLetCase` and
`bindLet`; a pure `let` is removed by beta; at each return the returned
symbol is substituted into the continuation. -/
theorem bind_tree {C : Ty α} : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} →
    {m : Tm Empty Φ n} → Comp pe Γ A m → ∀ {Γ' : BoundCtx (Ty α) n}, Agree Γ Γ' →
      ∀ {X : Ty α}, HasType Φ Γ₀ Γ' m X → (T : ControlTree Φ (Γ'.snoc X)) → (F : T.Fill C) →
        T.OpsOK pe → T.RetOK pe F →
          ∃ T' : ControlTree Φ Γ', ∃ F' : T'.Fill C,
            Equiv pe Γ₀ Γ' (.let₁ m (T.term F)) (T'.term F') C ∧ T'.OpsOK pe ∧ T'.RetOK pe F' := by
  intro n Γ A m hc
  induction hc with
  | @ret n Γ A s =>
    intro Γ' hag X hm T F hO hR
    have hT := (T.derivation F).toHasType
    let σ : Fin (n + 1) → Tm Empty Φ n := Fin.cases s.term Tm.bv
    have hσ : SymSub pe (Γ'.snoc X) Γ' σ := by
      refine ⟨fun i a hi => ?_, fun i => ?_, fun i => ?_, fun i => ?_⟩
      · cases i using Fin.cases with
        | zero => exact sym_base s hm hi
        | succ i => exact ⟨i, rfl, hi⟩
      · cases i using Fin.cases with
        | zero => exact Bool.BoolProofs.symbol_pure s
        | succ i => exact .bv
      · cases i using Fin.cases with
        | zero => exact sym_prodCalls s
        | succ i => trivial
      · cases i using Fin.cases with
        | zero => exact hm
        | succ i => exact .bv
    refine ⟨treeSubst T σ hσ, fillSubst T σ hσ F, ?_, treeSubst_opsOK T σ hσ hO,
      treeSubst_retOK T σ hσ F hR⟩
    rw [treeSubst_term]
    exact Equiv.letBeta (Bool.BoolProofs.symbol_pure s) hm hT
  | @case n Γ A f s A₁ B₁ htrg l r hf _ _ ihl ihr =>
    intro Γ' hag X hm T F hO hR
    have hT := (T.derivation F).toHasType
    cases hm with
    | case he hl hr =>
      obtain ⟨hX, _⟩ := op_inv he rfl
      have hAB := hX.trans htrg
      cases hAB
      let ρA := BoundCtx.Renaming.underBinder Γ' A₁ X
      let ρB := BoundCtx.Renaming.underBinder Γ' B₁ X
      have tA : (T.term F).underBinder = (treeRename T ρA).term (fillRename T ρA F) := by
        rw [term_rename]; rfl
      have tB : (T.term F).underBinder = (treeRename T ρB).term (fillRename T ρB F) := by
        rw [term_rename]; rfl
      obtain ⟨Tl, Fl, El, ol, rl⟩ := ihl (agree_snoc hag (fun _ => Iff.rfl)) hl (treeRename T ρA)
        (fillRename T ρA F) (opsOK_rename T ρA hO) (ClosureProofs.retOK_rename T ρA F hR)
      obtain ⟨Tr, Fr, Er, or_, rr⟩ := ihr (agree_snoc hag (fun _ => Iff.rfl)) hr (treeRename T ρB)
        (fillRename T ρB F) (opsOK_rename T ρB hO) (ClosureProofs.retOK_rename T ρB F hR)
      rw [← tA] at El
      rw [← tB] at Er
      refine ⟨.node f (symT hag s) htrg Tl Tr, (Fl, Fr), ?_, ⟨hf, ol, or_⟩, rl, rr⟩
      change Equiv pe Γ₀ Γ' _ (.case (.op f (symT hag s).term) (Tl.term Fl) (Tr.term Fr)) C
      rw [symT_term]
      exact (Equiv.bindLetCase he hl hr hT).trans (Equiv.case (.refl he) El Er)
  | @req n Γ A g s k hg _ ih =>
    intro Γ' hag X hm T F hO hR
    have hT := (T.derivation F).toHasType
    cases hm with
    | let₁ ha hk =>
      obtain ⟨hX, _⟩ := op_inv ha rfl
      subst hX
      let ρ := BoundCtx.Renaming.underBinder Γ' (instrTrg (τ := Ty α) g) X
      have tR : (T.term F).underBinder = (treeRename T ρ).term (fillRename T ρ F) := by
        rw [term_rename]; rfl
      obtain ⟨Tk, Fk, Ek, ok, rk⟩ := ih (agree_snoc hag (fun _ => Iff.rfl)) hk (treeRename T ρ)
        (fillRename T ρ F) (opsOK_rename T ρ hO) (ClosureProofs.retOK_rename T ρ F hR)
      rw [← tR] at Ek
      refine ⟨.req g (symT hag s) Tk, Fk, ?_, ⟨hg, ok⟩, rk⟩
      change Equiv pe Γ₀ Γ' _ (.let₁ (.op g (symT hag s).term) (Tk.term Fk)) C
      rw [symT_term]
      exact (Equiv.bindLet ha hk hT).trans (Equiv.let₁ (.refl ha) Ek)
  | beta hp _ ih =>
    intro Γ' hag X hm T F hO hR
    have hT := (T.derivation F).toHasType
    cases hm with
    | let₁ ha hb =>
      obtain ⟨T', F', E', o, r⟩ := ih hag (hb.instantiate ha) T F hO hR
      exact ⟨T', F', (Equiv.let₁ (Equiv.letBeta hp ha hb) (.refl hT)).trans E', o, r⟩
  | bind h₁ _ ih₁ ih₂ =>
    intro Γ' hag X hm T F hO hR
    have hT := (T.derivation F).toHasType
    cases hm with
    | @let₁ _ _ _ Y _ _ ha hb =>
      let ρ := BoundCtx.Renaming.underBinder Γ' Y X
      have tR : (T.term F).underBinder = (treeRename T ρ).term (fillRename T ρ F) := by
        rw [term_rename]; rfl
      obtain ⟨T₂, F₂, E₂, o₂, r₂⟩ := ih₂ (agree_snoc hag (comp_base h₁ hag ha)) hb (treeRename T ρ)
        (fillRename T ρ F) (opsOK_rename T ρ hO) (ClosureProofs.retOK_rename T ρ F hR)
      rw [← tR] at E₂
      obtain ⟨T', F', E', o', r'⟩ := ih₁ hag ha T₂ F₂ o₂ r₂
      exact ⟨T', F', ((Equiv.bindLet ha hb hT).trans (Equiv.let₁ (.refl ha) E₂)).trans E', o', r'⟩

end Subst

/-- **Compilation, over any context with the same atom slots.** -/
theorem compile' : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t : Tm Empty Φ n} → Frag pe Γ t →
    ∀ {Γ' : BoundCtx (Ty α) n}, Agree Γ Γ' → ∀ {C : Ty α}, HasType Φ Γ₀ Γ' t C →
      ∃ T : ControlTree Φ Γ', ∃ F : T.Fill C,
        Equiv pe Γ₀ Γ' t (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F := by
  intro n Γ t h
  induction h with
  | ret hp hc =>
    intro Γ' _ C ht
    exact ⟨.leaf, ⟨0, Fin.elim0, _, Classical.choice (Derivation.ofHasType ht)⟩, .refl ht, trivial,
      hp, hc⟩
  | @case n Γ f s A B htrg l r hf _ _ ihl ihr =>
    intro Γ' hag C ht
    cases ht with
    | case he hl hr =>
      obtain ⟨hX, _⟩ := op_inv he rfl
      have hAB := hX.trans htrg
      cases hAB
      obtain ⟨Tl, Fl, El, ol, rl⟩ := ihl (agree_snoc hag (fun _ => Iff.rfl)) hl
      obtain ⟨Tr, Fr, Er, or_, rr⟩ := ihr (agree_snoc hag (fun _ => Iff.rfl)) hr
      refine ⟨.node f (symT hag s) htrg Tl Tr, (Fl, Fr), ?_, ⟨hf, ol, or_⟩, rl, rr⟩
      change Equiv pe Γ₀ Γ' _ (.case (.op f (symT hag s).term) (Tl.term Fl) (Tr.term Fr)) C
      rw [symT_term]
      exact Equiv.case (.refl he) El Er
  | @req n Γ g s k hg _ ih =>
    intro Γ' hag C ht
    cases ht with
    | let₁ ha hk =>
      obtain ⟨hX, _⟩ := op_inv ha rfl
      subst hX
      obtain ⟨Tk, Fk, Ek, ok, rk⟩ := ih (agree_snoc hag (fun _ => Iff.rfl)) hk
      refine ⟨.req g (symT hag s) Tk, Fk, ?_, ⟨hg, ok⟩, rk⟩
      change Equiv pe Γ₀ Γ' _ (.let₁ (.op g (symT hag s).term) (Tk.term Fk)) C
      rw [symT_term]
      exact Equiv.let₁ (.refl ha) Ek
  | beta hp _ ih =>
    intro Γ' hag C ht
    cases ht with
    | let₁ ha hb =>
      obtain ⟨T, F, E, o, r⟩ := ih hag (hb.instantiate ha)
      exact ⟨T, F, (Equiv.letBeta hp ha hb).trans E, o, r⟩
  | bind hc _ ih =>
    intro Γ' hag C ht
    cases ht with
    | let₁ hm hk =>
      obtain ⟨Tk, Fk, Ek, ok, rk⟩ := ih (agree_snoc hag (comp_base hc hag hm)) hk
      obtain ⟨T', F', E', o, r⟩ := bind_tree hc hag hm Tk Fk ok rk
      exact ⟨T', F', (Equiv.let₁ (.refl hm) Ek).trans E', o, r⟩
  | caseInl _ ih =>
    intro Γ' hag C ht
    cases ht with
    | case he hl hr =>
      cases he with
      | inl ha =>
        obtain ⟨T, F, E, o, r⟩ := ih hag (.let₁ ha hl)
        exact ⟨T, F, (Equiv.caseBetaL ha hl hr).trans E, o, r⟩
  | caseInr _ ih =>
    intro Γ' hag C ht
    cases ht with
    | case he hl hr =>
      cases he with
      | inr hb =>
        obtain ⟨T, F, E, o, r⟩ := ih hag (.let₁ hb hr)
        exact ⟨T, F, (Equiv.caseBetaR hb hl hr).trans E, o, r⟩
  | pairLet _ ih =>
    intro Γ' hag C ht
    cases ht with
    | let₂ he hk =>
      cases he with
      | pair ha hb =>
        obtain ⟨T, F, E, o, r⟩ := ih hag (.let₁ ha (.let₁ hb.lift hk))
        exact ⟨T, F, (Equiv.pairBeta ha hb hk).trans E, o, r⟩

/-- **Compilation.** A typed term of the fragment is natively a typed
control tree with pure cases, effectful requests and returns. -/
theorem compile {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} (h : Frag pe Γ t) {C : Ty α}
    (ht : HasType Φ Γ₀ Γ t C) :
    ∃ T : ControlTree Φ Γ, ∃ F : T.Fill C,
      Equiv pe Γ₀ Γ t (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F :=
  compile' h (agree_refl Γ) ht

/-- **Completeness for the fragment.** -/
theorem frag_iff (hps : PureSum (α := α) (Φ := Φ) pe) {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}
    {t u : Tm Empty Φ d} (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : Frag pe Δ t) (hu : Frag pe Δ u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨T, F, Et, oT, rT⟩ := compile ht e₁.toHasType
  obtain ⟨U, G, Eu, oU, rU⟩ := compile hu e₂.toHasType
  have valid : ValidAt pe (T.derivation F) (U.derivation G) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv (T.derivation F) e₁ (.equiv Et.symm)) h)
      (validAt_of_abortEquiv e₂ (U.derivation G) (.equiv Eu))
  have core := (ClosureProofs.ctl_iff hps T U F G oT oU rT rU).mpr valid
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv Et
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv Eu.symm
  exact N.trans (core.trans N')

section Kits

variable {C : Ty α}

theorem fragKit_ret : FragKit pe (retKit (Φ := Φ) (C := C) pe) := fun _ hx => .ret hx.1 hx.2

theorem frag_spine {n : Nat} {Γ : BoundCtx (Ty α) n} : (sp : Spine Φ Γ) →
    {body : Tm Empty Φ sp.size} → sp.Effectful pe → Pure pe body → ProdCalls (α := α) pe body →
      Frag pe Γ (sp.requests body)
  | .done, _, _, hp, hc => .ret hp hc
  | .step g a rest, _, he, hp, hc => .req g a he.1 (frag_spine rest he.2 hp hc)

theorem fragKit_spine : FragKit pe (spineKit (Φ := Φ) (C := C) pe) :=
  fun x hx => frag_spine x.sp hx.1 hx.2.1 hx.2.2

theorem fragKit_or {K₁ K₂ : LeafKit Φ C} (h₁ : FragKit pe K₁) (h₂ : FragKit pe K₂) :
    FragKit pe (orKit K₁ K₂) := fun x hx =>
  match x, hx with
  | .inl x, hx => h₁ x hx
  | .inr y, hy => h₂ y hy

/-- **A fixed test tree with fragment residuals is in the fragment.** -/
theorem frag_tree {K : LeafKit Φ C} (hK : FragKit pe K) {d : Nat} {Δ : BoundCtx (Ty α) d} :
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) → (W : BoundCtx.Renaming Δ Γ) →
      (F : T.LFill K) → T.TestsPure pe → T.LOK K F → Frag pe Γ (T.term W (T.toFillL K F))
  | _, _, .leaf, _, x, _, hx => hK x hx
  | _, Γ, .node k (A := A) (B := B) htrg l r, W, F, hP, hF =>
    .case k.op (k.arg.rename W) htrg hP.1
      (frag_tree hK l (W.comp (BoundCtx.Renaming.succ Γ A)) F.1 hP.2.1 hF.1)
      (frag_tree hK r (W.comp (BoundCtx.Renaming.succ Γ B)) F.2 hP.2.2 hF.2)

theorem fragKit_step (KO : {n : Nat} → {Δ : BoundCtx (Ty α) (n + 1)} → Query Φ Δ → Prop)
    {K : LeafKit Φ C} (hK : FragKit pe K) : FragKit pe (stepKit pe KO K) := fun L h =>
  .req L.g L.a h.1 (frag_tree hK L.next _ L.fill h.2.1 h.2.2.2)

theorem fragKit_req {K : LeafKit Φ C} (hK : FragKit pe K) : FragKit pe (reqKit pe K) := fun L h =>
  .req L.g L.a h.1 (frag_tree hK L.next _ L.fill h.2.1 h.2.2.2)

theorem fragKit_ragged : (k : Nat) → FragKit pe (raggedKit (Φ := Φ) (C := C) pe k)
  | 0 => fragKit_ret
  | k + 1 => fragKit_or fragKit_ret (fragKit_req (fragKit_ragged k))

theorem fragKit_phase (rk : Φ → Nat) : (d k : Nat) → FragKit pe (phaseKit (Φ := Φ) (C := C) pe rk d k)
  | _, 0 => fragKit_ret
  | d, k + 1 => fragKit_or fragKit_ret (fragKit_step _ (fragKit_phase rk (d + 1) k))

theorem fragKit_seg : (k : Nat) → FragKit pe (segKit (Φ := Φ) (C := C) pe k)
  | 0 => fragKit_spine
  | k + 1 => fragKit_req (fragKit_seg k)

theorem fragKit_one {K0 : LeafKit Φ C} (h0 : FragKit pe K0) : FragKit pe (oneKit K0 pe) :=
  fragKit_or fragKit_ret (fragKit_step _ h0)

/-- **Completeness across kits.** Two fixed-test programs with fragment
residuals, of any kits and depths. -/
theorem tree_iff (hps : PureSum (α := α) (Φ := Φ) pe) {K K' : LeafKit Φ C} (hK : FragKit pe K)
    (hK' : FragKit pe K') {d : Nat} {Δ : BoundCtx (Ty α) d} (T T' : TestTree Φ Δ Δ)
    (F : T.LFill K) (F' : T'.LFill K') (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.LOK K F) (hF' : T'.LOK K' F') :
    AbortEquiv pe Γ₀ Δ (T.term (.id Δ) (T.toFillL K F)) (T'.term (.id Δ) (T'.toFillL K' F')) C ↔
      ValidAt pe (T.derivation (.id Δ) (T.toFillL K F)) (T'.derivation (.id Δ) (T'.toFillL K' F')) :=
  frag_iff hps _ _ (frag_tree hK T _ F hP hF) (frag_tree hK' T' _ F' hP' hF')

end Kits

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.FragProofs
