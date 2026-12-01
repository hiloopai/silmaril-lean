module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Truth
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Sum.Model
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Model

/-! # Boolean query trees in the branch-oracle models -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs

open LocallyNameless (AbortEquiv Derivation HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Silmaril.Semantics.NondeterministicTrace (Tagged)
open Stop.Pure (ValidAt)
open SumProofs (orun_of_validAt orun_var orun_case_inl orun_case_inr eval_oracle)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Realize

omit [HasTy Φ (Ty α)] [HasEff Φ ε]

/-- Distinct query keys can be assigned independently by one oracle. -/
theorem realize {k : Nat} (keys : Fin k → Φ × Code Φ) (hinj : Function.Injective keys)
    (σ : Fin k → Bool) : ∃ o : Oracle Φ, ∀ i, o (keys i).1 (keys i).2 = σ i := by
  classical
  refine ⟨fun f c => if h : ∃ i, keys i = (f, c) then σ h.choose else false, fun i => ?_⟩
  have h : ∃ j, keys j = ((keys i).1, (keys i).2) := ⟨i, rfl⟩
  simp only [h, dite_true]
  exact congrArg σ (hinj h.choose_spec)

/-- Aliased keys receive equal answers from every oracle, so an assignment
that separates them is not realizable. -/
theorem not_realize_alias {k : Nat} (keys : Fin k → Φ × Code Φ) {i j : Fin k}
    (same : keys i = keys j) {σ : Fin k → Bool} (hσ : σ i ≠ σ j) :
    ¬ ∃ o : Oracle Φ, ∀ l, o (keys l).1 (keys l).2 = σ l := by
  rintro ⟨o, ho⟩
  exact hσ ((ho i).symm.trans (same ▸ ho j))

end Realize

section Runs

variable {o : Oracle Φ}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem extend_agreement [HasTy Φ (Ty α)] {n m : Nat} {β : BoundCtx (Ty α) n}
    {δ : BoundCtx (Ty α) m} (ren : BoundCtx.Renaming β δ) {src : BoundEnv (CVal α Φ) β}
    {tgt : BoundEnv (CVal α Φ) δ}
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) {A : Ty α} (a : CVal α Φ A) :
    ∀ i, HEq ((tgt.snoc a) ((ren.up A).toFun i)) ((src.snoc a) i) :=
  Fin.cases HEq.rfl (fun i => agree i)

/-- Renaming reads the environment through the index map. -/
theorem orun_rename {n m : Nat} {β : BoundCtx (Ty α) n} {δ : BoundCtx (Ty α) m}
    {t : Tm Empty Φ n} {A : Ty α} (d : Derivation Φ Γ₀ β t A)
    (ren : BoundCtx.Renaming β δ) (src : BoundEnv (CVal α Φ) β) (tgt : BoundEnv (CVal α Φ) δ)
    (agree : ∀ i, HEq (tgt (ren.toFun i)) (src i)) :
    orun pe o (d.rename ren) tgt = orun pe o d src := by
  induction d generalizing m with
  | fv | unit => rfl
  | @bv n β i =>
    rw [Derivation.rename]
    have typed : δ.get (ren.toFun i) = β.get i := ren.typed i
    have interpret : ∀ {B} (h : δ.get (ren.toFun i) = B),
        orun pe o (h ▸ (.bv : Derivation Φ Γ₀ δ (.bv (ren.toFun i)) _) :
          Derivation Φ Γ₀ δ (.bv (ren.toFun i)) B) tgt =
        pure (cast (congrArg (CVal α Φ) h) (tgt (ren.toFun i))) := by
      intro B h
      cases h
      rfl
    exact (interpret typed).trans (congrArg pure (eq_of_heq ((cast_heq _ _).trans (agree i))))
  | op _ ih | inl _ ih | inr _ ih | abort _ ih =>
    simp only [orun] at ih ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, ih ren src tgt agree]
  | pair _ _ left right =>
    simp only [orun] at left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, left ren src tgt agree,
      right ren src tgt agree]
  | let₁ _ _ producer body =>
    simp only [orun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement ren agree value)
  | let₂ _ _ producer body =>
    simp only [orun] at producer body ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, producer ren src tgt agree]
    apply bind_congr
    intro value
    exact body _ _ _ (extend_agreement _ (extend_agreement ren agree _) _)
  | case _ _ _ scrutinee left right =>
    simp only [orun] at scrutinee left right ⊢
    simp only [Derivation.rename, LocallyNameless.Derivation.denote, scrutinee ren src tgt agree]
    apply bind_congr
    intro value
    cases Isotope.Semantics.CoproductModel.coprodEquiv (D := CVal α Φ) _ _ value with
    | inl a => exact left _ _ _ (extend_agreement ren agree a)
    | inr b => exact right _ _ _ (extend_agreement ren agree b)

theorem orun_symbol {n : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}
    (a : Symbol Δ A) (ρ : BoundEnv (CVal α Φ) Δ) :
    orun pe o (a.derivation (Φ := Φ)) ρ = pure ((Free.ofSymbol (Φ := Φ) (pe := pe) a).eval ρ) := by
  induction a with
  | var i _ h => exact orun_var i h ρ
  | unit => rfl
  | pair a b ha hb =>
    change (orun pe o a.derivation ρ >>= fun x => orun pe o b.derivation ρ >>= fun y =>
      pure (x, y)) = _
    rw [ha, hb, pure_bind, pure_bind]
    rfl
  | inl a ih =>
    change (orun pe o a.derivation ρ >>= fun x => pure (Sum.inl x)) = _
    rw [ih, pure_bind]
    rfl
  | inr a ih =>
    change (orun pe o a.derivation ρ >>= fun x => pure (Sum.inr x)) = _
    rw [ih, pure_bind]
    rfl

/-- The code of a Boolean answer. -/
@[expose] def bval (b : Bool) : CVal α Φ boolTy :=
  if b then Sum.inl PUnit.unit else Sum.inr PUnit.unit

omit [HasTy Φ (Ty α)] in
private theorem oracle_bool {T : Ty α} (h : T = boolTy) (f : Φ) (pos : Code Φ) :
    oracleValue o f T pos = some (h ▸ bval (o f pos)) := by
  subst h
  unfold oracleValue oracleTagged
  by_cases hb : o f pos = true
  · simp only [id, hb, ite_true]
    rfl
  · simp only [id, hb]
    rfl

private theorem orun_opDerivation {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ}
    {a : Tm Empty Φ n} {B : Ty α} (h : instrTrg (τ := Ty α) f = B)
    (d : Derivation Φ Γ₀ Δ a (instrSrc (τ := Ty α) f)) (ρ : BoundEnv (CVal α Φ) Δ) :
    orun pe o (opDerivation h d) ρ = h ▸ orun pe o (.op d) ρ := by
  subst h
  rfl

private theorem cast_pure_bval {T : Ty α} (h : T = boolTy) (b : Bool) :
    h ▸ (pure (h.symm ▸ bval b : CVal α Φ T) : CObs α Φ (CVal α Φ T)) =
      (pure (bval b) : CObs α Φ (CVal α Φ boolTy)) := by
  subst h
  rfl

/-- A Boolean query answers the oracle bit at its key. -/
theorem query_run {n k : Nat} {Δ : BoundCtx (Ty α) n} (f : Fin k → Φ)
    (hf : ∀ i, IsPure pe (f i)) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i))) (ρ : BoundEnv (CVal α Φ) Δ)
    (i : Fin k) :
    orun pe o (queryDerivation f htrg arg i) ρ =
      pure (bval (o (f i) (encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg i)).eval ρ)))) := by
  unfold queryDerivation
  rw [orun_opDerivation]
  have hop : orun pe o (.op (f := f i) (arg i).derivation) ρ =
      pure ((htrg i).symm ▸ bval (o (f i) (encode ((Free.ofSymbol (Φ := Φ) (pe := pe)
        (arg i)).eval ρ)))) := by
    change (orun pe o (arg i).derivation ρ >>= (oracleModel pe o).eval (f i)) = _
    rw [orun_symbol, pure_bind]
    exact eval_oracle (hf i) _ (by rw [oracle_bool (htrg i)])
  rw [hop]
  exact cast_pure_bval (htrg i) _

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem select_map {k : Nat} {L M : Type} (g : L → M) (σ : Fin k → Bool) :
    (T : QTree k L) → (T.map g).select σ = g (T.select σ)
  | .leaf _ => rfl
  | .node i l r => by
    simp only [QTree.map, QTree.select]
    split <;> exact select_map g σ _

/-- A raw tree runs to the value of the leaf its query answers select. -/
theorem symRaw_run {n k : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α} (f : Fin k → Φ)
    (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i))) (ρ : BoundEnv (CVal α Φ) Δ)
    (σ : Fin k → Bool)
    (hans : ∀ i, orun pe o (queryDerivation f htrg arg i) ρ = pure (bval (σ i))) :
    (T : QTree k (Symbol Δ A)) →
      orun pe o (symRawDerivation f htrg arg T) ρ =
        pure ((Free.ofSymbol (Φ := Φ) (pe := pe) (T.select σ)).eval ρ)
  | .leaf v => orun_symbol v ρ
  | .node i l r => by
    have ihl := symRaw_run f htrg arg ρ σ hans l
    have ihr := symRaw_run f htrg arg ρ σ hans r
    cases hσ : σ i
    · have q : orun pe o (queryDerivation f htrg arg i) ρ = pure (Sum.inr PUnit.unit) := by
        rw [hans i, hσ]; rfl
      rw [symRawDerivation, orun_case_inr _ _ q,
        orun_rename _ _ ρ _ (fun _ => HEq.rfl), ihr]
      simp only [QTree.select, hσ]
      rfl
    · have q : orun pe o (queryDerivation f htrg arg i) ρ = pure (Sum.inl PUnit.unit) := by
        rw [hans i, hσ]; rfl
      rw [symRawDerivation, orun_case_inl _ _ q,
        orun_rename _ _ ρ _ (fun _ => HEq.rfl), ihl]
      simp only [QTree.select, hσ]
      rfl

end Runs

section Reflection

variable {n k : Nat} {Δ : BoundCtx (Ty α) n} {A : Ty α}

theorem symbol_pure (v : Symbol Δ A) : Pure pe (v.term : Tm Empty Φ n) := by
  have := PureAtomProofs.free_pure (Free.ofSymbol (Φ := Φ) (pe := pe) v)
  rwa [MixedProofs.ofSymbol_term] at this

omit [HasEff Φ ε] in
theorem typed_map : (T : QTree k (Symbol Δ A)) → (T.map (fun v => v.term (Φ := Φ))).Typed Δ A
  | .leaf v => symbol_typed v
  | .node _ l r => ⟨typed_map l, typed_map r⟩

private theorem pure_inj {X : Type} {x y : X} (h : (pure x : CObs α Φ X) = pure y) : x = y := by
  have mine : ((Except.ok x : Except (CCall α Φ) X), (1 : FreeMonoid (CEvent α Φ))) ∈
      Tagged.outcomes (pure x : CObs α Φ X) := MixedProofs.mem_pure.mpr ⟨rfl, rfl⟩
  rw [h] at mine
  exact Except.ok.inj (MixedProofs.mem_pure.mp mine).1

/-- Raw Boolean query trees with symbolic-value leaves, whose query keys are
distinct at the canonical inputs, are natively equal when valid-equal. -/
theorem symTree_reflect (hps : PureSum (α := α) (Φ := Φ) pe) (hΔ : Atomic Δ)
    (f : Fin k → Φ) (hf : ∀ i, IsPure pe (f i)) (htrg : ∀ i, instrTrg (τ := Ty α) (f i) = boolTy)
    (arg : (i : Fin k) → Symbol Δ (instrSrc (τ := Ty α) (f i)))
    (hkey : Function.Injective fun i =>
      (f i, encode ((Free.ofSymbol (Φ := Φ) (pe := pe) (arg i)).eval (codeEnv hΔ))))
    (T U : QTree k (Symbol Δ A))
    (h : ValidAt pe (symRawDerivation f htrg arg T) (symRawDerivation f htrg arg U)) :
    AbortEquiv pe Γ₀ Δ (symRaw f arg T) (symRaw f arg U) A := by
  refine tree_reflect (qs := queryTerm f arg) (fun i => (queryDerivation f htrg arg i).toHasType)
    (fun i => .op (hf i) (symbol_pure (arg i))) (typed_map T) (typed_map U) ?_
  intro σ
  obtain ⟨o, ho⟩ := realize _ hkey σ
  have hans : ∀ i, orun pe o (queryDerivation f htrg arg i) (codeEnv hΔ) = pure (bval (σ i)) :=
    fun i => by
      rw [query_run f hf htrg arg _ i]
      exact congrArg (fun b => pure (bval b)) (ho i)
  have runs := orun_of_validAt hps o h (codeEnv hΔ)
  rw [symRaw_run f htrg arg _ σ hans T, symRaw_run f htrg arg _ σ hans U] at runs
  have values := MixedProofs.eval_injective_of (MixedProofs.codeEnv_separated hΔ)
    (MixedProofs.codeEnv_bounded hΔ) (pure_inj runs)
  have terms := congrArg (fun v => Free.term v) values
  simp only [MixedProofs.ofSymbol_term] at terms
  rw [select_map, select_map, terms]
  exact Refinement.refl (symbol_typed (U.select σ))

end Reflection

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs
