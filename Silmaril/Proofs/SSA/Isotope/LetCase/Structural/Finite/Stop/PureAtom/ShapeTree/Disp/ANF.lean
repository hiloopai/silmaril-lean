module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.ANF.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Src

/-! # Derivation-directed compilation of ANF programs

Compilation is indexed by a symbolic assignment `σ : FAssign Φ pe β Δ`: each
slot of the program's own context `β` is read as a canonical symbolic value
over the tree's context `Δ`, and substitution under binders is explicit.
- `cps`: a pure argument expression, read under `σ`, is bound to its
  canonical value and passed to a continuation that compiles at every
  renaming and every value. A product-generated call is its canonical value
  (`call_equiv`); a call with a sum result becomes a `DispTree.test` whose
  shapes are the continuation's inputs (`pure_test`). Recursion is on the
  `PExpr` witness, never on rewritten terms.
- `compile`: every `AProg` program compiles under every assignment, by
  recursion on the `AProg` witness: requests and tests enumerate their reply
  and payload shapes, extending `σ` with each shape's symbol.
- `aprog_iff`: at an atomic context (identity assignment), completeness for
  two independently given `AProg` programs.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open PureAtomProofs (FAssign free_pure free_typed fassign_typed)
open DispSrcProofs (Compiles Opens test_of pure_test)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {C : Ty α}

section Algebra

/-- An assignment read over a renamed context. -/
@[expose] def renameF {m n p : Nat} {β : BoundCtx (Ty α) m} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) p}
    (W : BoundCtx.Renaming Δ Δ') (σ : FAssign Φ pe β Δ) : FAssign Φ pe β Δ' :=
  fun i => (σ i).rename W

theorem renameF_terms {m n p : Nat} {β : BoundCtx (Ty α) m} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) p}
    (W : BoundCtx.Renaming Δ Δ') (σ : FAssign Φ pe β Δ) :
    (renameF W σ).terms = fun i => (σ.terms i).rename W.toFun :=
  funext fun i => MixedProofs.Free.rename_term W (σ i)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem rename_upSub {m n p : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) p}
    (W : BoundCtx.Renaming Δ Δ') (X : Ty α) (τ : Fin m → Tm Empty Φ n) (t : Tm Empty Φ (m + 1)) :
    (t.bsubst (Tm.upSub τ)).rename (W.up X).toFun = t.bsubst (Tm.upSub (fun i => (τ i).rename W.toFun)) := by
  rw [Tm.rename_bsubst]
  refine Tm.bsubst_congr (fun i => ?_) t
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change ((τ i).rename Fin.succ).rename _ = ((τ i).rename W.toFun).rename Fin.succ
    rw [Tm.rename_comp, Tm.rename_comp]
    rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_rename {n p : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) p}
    (W : BoundCtx.Renaming Δ Δ') (X T : Ty α) (k : Tm Empty Φ (n + 1)) :
    (Tm.underBinder k).rename ((W.up X).up T).toFun = Tm.underBinder (k.rename (W.up T).toFun) := by
  unfold Tm.underBinder
  rw [Tm.rename_comp, Tm.rename_comp]
  exact Tm.rename_congr (fun i => Fin.cases rfl (fun _ => rfl) i) k

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underTwo_rename {n p : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) p}
    (W : BoundCtx.Renaming Δ Δ') (P A B : Ty α) (k : Tm Empty Φ (n + 2)) :
    (Tm.underTwoBinders k).rename (((W.up P).up A).up B).toFun =
      Tm.underTwoBinders (k.rename ((W.up A).up B).toFun) := by
  unfold Tm.underTwoBinders
  rw [Tm.rename_comp, Tm.rename_comp]
  exact Tm.rename_congr (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i) k

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underTwo_inst {n : Nat} (L : Tm Empty Φ (n + 2)) (e : Tm Empty Φ n) :
    (Tm.underTwoBinders L).bsubst (Tm.upSub (Tm.upSub (Fin.cases e Tm.bv))) = L := by
  unfold Tm.underTwoBinders
  rw [Tm.bsubst_rename]
  exact (Tm.bsubst_congr (fun i => Fin.cases rfl (fun j => Fin.cases rfl (fun _ => rfl) j) i) L).trans
    (Tm.bsubst_id L)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem open_eq {R : Ty α} (sh : Shape R) {n : Nat} (Δ : BoundCtx (Ty α) n) (Y : Tm Empty Φ (n + 1)) :
    sh.open Δ Y = (Y.rename ((sh.weaken Δ).up R).toFun).instantiate (sh.symbol Δ).term := by
  unfold Shape.open Tm.instantiate
  rw [Tm.bsubst_rename]
  exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) Y

/-- Opening a continuation read under an assignment extends the assignment
with the shape's symbol. -/
theorem open_bsubst {m n : Nat} {β : BoundCtx (Ty α) m} {Δ : BoundCtx (Ty α) n} {R : Ty α}
    (sh : Shape R) (τ : FAssign Φ pe β Δ) (k : Tm Empty Φ (m + 1)) :
    sh.open Δ (k.bsubst (Tm.upSub τ.terms)) =
      k.bsubst ((renameF (sh.weaken Δ) τ).snoc (Free.ofSymbol (sh.symbol Δ))).terms := by
  rw [open_eq, rename_upSub, ← renameF_terms, ← MixedProofs.ofSymbol_term (pe := pe) (sh.symbol Δ),
    PureAtomProofs.FAssign.instantiate]

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem rename_comp_up {n p q : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) p}
    {Δ'' : BoundCtx (Ty α) q} (W : BoundCtx.Renaming Δ Δ') (V : BoundCtx.Renaming Δ' Δ'') (X Y : Ty α)
    (k : Tm Empty Φ (n + 1)) :
    (k.rename (W.up X).toFun).rename (V.up Y).toFun = k.rename ((W.comp V).up X).toFun := by
  rw [Tm.rename_comp]
  exact Tm.rename_congr (fun i => Fin.cases rfl (fun _ => rfl) i) k

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem upSub_rename {m n p : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) p}
    (W : BoundCtx.Renaming Δ Δ') (X : Ty α) (τ : Fin m → Tm Empty Φ n) :
    (fun i => (Tm.upSub τ i).rename (W.up X).toFun) = Tm.upSub (fun i => (τ i).rename W.toFun) := by
  funext i
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change ((τ i).rename Fin.succ).rename _ = ((τ i).rename W.toFun).rename Fin.succ
    rw [Tm.rename_comp, Tm.rename_comp]
    rfl

end Algebra

section Basics

theorem compiles_of_abort {n : Nat} {Γ : BoundCtx (Ty α) n} {t u : Tm Empty Φ n}
    (h : AbortEquiv pe Γ₀ Γ t u C) (hc : Compiles pe Γ C u) : Compiles pe Γ C t := by
  obtain ⟨T, F, E, o, r⟩ := hc
  exact ⟨T, F, h.trans E, o, r⟩

theorem pexpr_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → {e : Tm Empty Φ n} →
    PExpr pe Γ A e → HasType Φ Γ₀ Γ e A
  | _, _, _, _, .var _ => .bv
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .call _ _ he => .op (pexpr_typed he)
  | _, _, _, _, .pair ha hb => .pair (pexpr_typed ha) (pexpr_typed hb)
  | _, _, _, _, .inl ha => .inl (pexpr_typed ha)
  | _, _, _, _, .inr hb => .inr (pexpr_typed hb)
  | _, _, _, _, .let₁ ha hb => .let₁ (pexpr_typed ha) (pexpr_typed hb)
  | _, _, _, _, .let₂ ha hc => .let₂ (pexpr_typed ha) (pexpr_typed hc)
  | _, _, _, _, .case he hl hr => .case (pexpr_typed he) (pexpr_typed hl) (pexpr_typed hr)
  | _, _, _, _, .abort ha => .abort (pexpr_typed ha)

theorem pexpr_raw : {m : Nat} → {β : BoundCtx (Ty α) m} → {A : Ty α} → {e : Tm Empty Φ m} →
    PExpr pe β A e → Pure pe e
  | _, _, _, _, .var _ => .bv
  | _, _, _, _, .unit => .unit
  | _, _, _, _, .call _ hf he => .op hf (pexpr_raw he)
  | _, _, _, _, .pair ha hb => .pair (pexpr_raw ha) (pexpr_raw hb)
  | _, _, _, _, .inl ha => .inl (pexpr_raw ha)
  | _, _, _, _, .inr hb => .inr (pexpr_raw hb)
  | _, _, _, _, .let₁ ha hb => .let₁ (pexpr_raw ha) (pexpr_raw hb)
  | _, _, _, _, .let₂ ha hc => .let₂ (pexpr_raw ha) (pexpr_raw hc)
  | _, _, _, _, .case he hl hr => .case (pexpr_raw he) (pexpr_raw hl) (pexpr_raw hr)
  | _, _, _, _, .abort ha => .abort (pexpr_raw ha)

theorem pexpr_pure {m : Nat} {β : BoundCtx (Ty α) m} {A : Ty α} {e : Tm Empty Φ m}
    (he : PExpr pe β A e) {n : Nat} {Δ : BoundCtx (Ty α) n} (σ : FAssign Φ pe β Δ) :
    Pure pe (e.bsubst σ.terms) :=
  (pexpr_raw he).bsubst (fun i => free_pure (σ i))

/-- **Every typed pure term has a structural witness.** -/
theorem PExpr.of_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → {e : Tm Empty Φ n} →
    HasType Φ Γ₀ Γ e A → Pure pe e → PExpr pe Γ A e
  | _, _, _, _, .fv (x := x) _, _ => x.elim
  | _, _, _, _, .bv, _ => .var _
  | _, _, _, _, .op ha, hp => .call _ (PureAtomProofs.pure_op_inv hp).1
      (PExpr.of_typed ha (PureAtomProofs.pure_op_inv hp).2)
  | _, _, _, _, .let₁ ha hb, hp => .let₁ (PExpr.of_typed ha (PureAtomProofs.pure_let₁_inv hp).1)
      (PExpr.of_typed hb (PureAtomProofs.pure_let₁_inv hp).2)
  | _, _, _, _, .unit, _ => .unit
  | _, _, _, _, .pair ha hb, hp => .pair (PExpr.of_typed ha (PureAtomProofs.pure_pair_inv hp).1)
      (PExpr.of_typed hb (PureAtomProofs.pure_pair_inv hp).2)
  | _, _, _, _, .let₂ ha hc, hp => .let₂ (PExpr.of_typed ha (PureAtomProofs.pure_let₂_inv hp).1)
      (PExpr.of_typed hc (PureAtomProofs.pure_let₂_inv hp).2)
  | _, _, _, _, .inl ha, hp => .inl (PExpr.of_typed ha (PureAtomProofs.pure_inl_inv hp))
  | _, _, _, _, .inr hb, hp => .inr (PExpr.of_typed hb (PureAtomProofs.pure_inr_inv hp))
  | _, _, _, _, .case he hl hr, hp => .case (PExpr.of_typed he (PureAtomProofs.pure_case_inv hp).1)
      (PExpr.of_typed hl (PureAtomProofs.pure_case_inv hp).2.1)
      (PExpr.of_typed hr (PureAtomProofs.pure_case_inv hp).2.2)
  | _, _, _, _, .abort ha, hp => .abort (PExpr.of_typed ha (PureAtomProofs.pure_abort_inv hp))

theorem aprog_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {C : Ty α} → {t : Tm Empty Φ n} →
    AProg pe Γ C t → HasType Φ Γ₀ Γ t C
  | _, _, _, _, .ret he => pexpr_typed he
  | _, _, _, _, .bind he hk => .let₁ (pexpr_typed he) (aprog_typed hk)
  | _, _, _, _, .destr he hk => .let₂ (pexpr_typed he) (aprog_typed hk)
  | _, _, _, _, .req _ _ he hk => .let₁ (.op (pexpr_typed he)) (aprog_typed hk)
  | _, _, _, _, .test _ _ htrg he hl hr =>
    .case (FreeReqProofs.op_typed htrg (pexpr_typed he)) (aprog_typed hl) (aprog_typed hr)

/-- `let₁ (f a) k` is `let₁ a (let₁ (f #0) k)`, for a pure argument. -/
theorem op_assoc {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {a : Tm Empty Φ n} (hp : Pure pe a)
    (ha : HasType Φ Γ₀ Δ a (instrSrc (τ := Ty α) f)) {k : Tm Empty Φ (n + 1)}
    (hk : HasType Φ Γ₀ (Δ.snoc (instrTrg (τ := Ty α) f)) k C) :
    Equiv pe Γ₀ Δ (.let₁ (.op f a) k) (.let₁ a (.let₁ (.op f (.bv 0)) (Tm.underBinder k))) C := by
  have hb : HasType Φ Γ₀ (Δ.snoc (instrSrc (τ := Ty α) f)) (.op f (.bv 0)) (instrTrg (τ := Ty α) f) := .op .bv
  have E : Equiv pe Γ₀ Δ (.op f a) (.let₁ a (.op f (.bv 0))) (instrTrg (τ := Ty α) f) :=
    (Equiv.letBeta hp ha hb).symm
  exact (Equiv.let₁ E (.refl hk)).trans (Equiv.bindLet ha hb hk)

/-- **Left-to-right sequencing of a pure subterm.** `let₁ (F[a]) k` is
`let₁ a (let₁ F k)`: the subterm is evaluated first. -/
theorem hole_assoc {n : Nat} {Δ : BoundCtx (Ty α) n} {X T : Ty α} {a : Tm Empty Φ n} (hp : Pure pe a)
    (ha : HasType Φ Γ₀ Δ a X) {F : Tm Empty Φ (n + 1)} (hF : HasType Φ Γ₀ (Δ.snoc X) F T)
    {k : Tm Empty Φ (n + 1)} (hk : HasType Φ Γ₀ (Δ.snoc T) k C) :
    Equiv pe Γ₀ Δ (.let₁ (F.instantiate a) k) (.let₁ a (.let₁ F (Tm.underBinder k))) C :=
  (Equiv.let₁ (Equiv.letBeta hp ha hF).symm (.refl hk)).trans (Equiv.bindLet ha hF hk)

/-- The continuation of a hole, read at a renaming and a value. -/
theorem step_hole {n p : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) p}
    (W : BoundCtx.Renaming Δ Δ') {X T : Ty α} {F : Tm Empty Φ (n + 1)} (hF : HasType Φ Γ₀ (Δ.snoc X) F T)
    {k : Tm Empty Φ (n + 1)} (hk : HasType Φ Γ₀ (Δ.snoc T) k C) (va : Free Φ pe Δ' X)
    (h : Compiles pe Δ' C (.let₁ ((F.rename (W.up X).toFun).instantiate va.term) (k.rename (W.up T).toFun))) :
    Compiles pe Δ' C (.let₁ va.term ((Tm.let₁ F (Tm.underBinder k)).rename (W.up X).toFun)) := by
  change Compiles pe Δ' C (.let₁ va.term (.let₁ (F.rename (W.up X).toFun)
    ((Tm.underBinder k).rename ((W.up X).up T).toFun)))
  rw [underBinder_rename]
  exact compiles_of_abort (Refinement.equiv (hole_assoc (free_pure va) (free_typed va) (hF.rename (W.up X))
    (hk.rename (W.up T))).symm) h

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem lift_inst {n : Nat} (t a : Tm Empty Φ n) : (Tm.lift t).instantiate a = t := by
  unfold Tm.lift Tm.instantiate
  rw [Tm.bsubst_rename]
  exact (Tm.bsubst_congr (fun _ => rfl) t).trans (Tm.bsubst_id t)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem lift_rename_inst {n p : Nat} {Δ : BoundCtx (Ty α) n} {Δ' : BoundCtx (Ty α) p}
    (W : BoundCtx.Renaming Δ Δ') (X : Ty α) (t : Tm Empty Φ n) (v : Tm Empty Φ p) :
    ((Tm.lift t).rename (W.up X).toFun).instantiate v = t.rename W.toFun := by
  have : (Tm.lift t).rename (W.up X).toFun = Tm.lift (t.rename W.toFun) := by
    unfold Tm.lift
    rw [Tm.rename_comp, Tm.rename_comp]
    rfl
  rw [this, lift_inst]

theorem bsubst_renameF {m n p : Nat} {β : BoundCtx (Ty α) m} {Δ : BoundCtx (Ty α) n}
    {Δ' : BoundCtx (Ty α) p} (W : BoundCtx.Renaming Δ Δ') (σ : FAssign Φ pe β Δ) (t : Tm Empty Φ m) :
    (t.bsubst σ.terms).rename W.toFun = t.bsubst (renameF W σ).terms := by
  rw [Tm.rename_bsubst, renameF_terms]

/-- A canonical value returned at a leaf. -/
theorem leaf_compiles {n : Nat} {Δ : BoundCtx (Ty α) n} (v : Free Φ pe Δ C) :
    Compiles pe Δ C (.let₁ v.term (.bv 0)) :=
  compiles_of_abort (.equiv (Equiv.letBeta (free_pure v) (free_typed v) .bv))
    ⟨.leaf, ⟨0, Fin.elim0, v.term, Classical.choice (Derivation.ofHasType (free_typed v))⟩,
      Refinement.refl (free_typed v), trivial, free_pure v, FreeReqProofs.free_prodCalls v⟩

end Basics

section CPS

/-- **Continuation-passing normalization of a pure argument expression.** -/
theorem cps (hT : PureShaped (α := α) (Φ := Φ) pe) : {m : Nat} → {β : BoundCtx (Ty α) m} → {A : Ty α} →
    {e : Tm Empty Φ m} → PExpr pe β A e → {n : Nat} → {Δ : BoundCtx (Ty α) n} →
    (σ : FAssign Φ pe β Δ) → {k : Tm Empty Φ (n + 1)} → HasType Φ Γ₀ (Δ.snoc A) k C →
    (∀ {p : Nat} {Δ' : BoundCtx (Ty α) p} (W : BoundCtx.Renaming Δ Δ') (v : Free Φ pe Δ' A),
      Compiles pe Δ' C (.let₁ v.term (k.rename (W.up A).toFun))) →
    Compiles pe Δ C (.let₁ (e.bsubst σ.terms) k)
  | _, _, _, _, .var i, _, Δ, σ, k, _, K => by
    have h := K (BoundCtx.Renaming.id Δ) (σ i)
    rwa [ShapeTreeProofs.rename_up_id] at h
  | _, _, _, _, .unit, _, Δ, σ, k, _, K => by
    have h := K (BoundCtx.Renaming.id Δ) .unit
    rwa [ShapeTreeProofs.rename_up_id] at h
  | _, _, _, _, .call f hf he, _, Δ, σ, k, hk, K => by
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    refine compiles_of_abort (.equiv (op_assoc (pexpr_pure he σ) ha hk)) ?_
    refine cps hT he σ (.let₁ (.op .bv) hk.underBinder) (fun {p} {Δ'} W va => ?_)
    have hk₁ := hk.rename (W.up (instrTrg (τ := Ty α) f))
    show Compiles pe _ C (.let₁ va.term (.let₁ (.op f (.bv 0))
      ((Tm.underBinder k).rename ((W.up (instrSrc (τ := Ty α) f)).up (instrTrg (τ := Ty α) f)).toFun)))
    rw [underBinder_rename]
    refine compiles_of_abort (.equiv (op_assoc (free_pure va) (free_typed va) hk₁).symm) ?_
    rcases hT f hf with prod | ⟨A, B, htrg⟩
    · exact compiles_of_abort (.equiv (Equiv.let₁ (SplitProofs.call_equiv f hf prod va (free_pure va)
        (free_typed va)) (.refl hk₁))) (K W (Free.call f hf prod va))
    · have hk₂ : HasType Φ Γ₀ (Δ'.snoc (.coprod A B)) (k.rename (W.up (instrTrg (τ := Ty α) f)).toFun) C := by
        rw [htrg] at hk₁
        exact hk₁
      refine pure_test f va htrg hf hk₂ (fun sh => ?_)
      let sv : Free Φ pe (sh.extend Δ').2 (.coprod A B) := Free.ofSymbol (sh.symbol Δ')
      have hv := K (W.comp (sh.weaken Δ')) (htrg.symm ▸ sv)
      rw [PureAtomProofs.term_cast htrg.symm sv, MixedProofs.ofSymbol_term,
        ← rename_comp_up W (sh.weaken Δ') _ (.coprod A B)] at hv
      rw [open_eq]
      exact compiles_of_abort (Refinement.equiv (Equiv.letBeta (Bool.BoolProofs.symbol_pure _)
        (sh.symbol Δ').derivation.toHasType (hk₂.rename ((sh.weaken Δ').up _))).symm) hv

  | _, _, _, _, .inl (A := A) (B := B) he, _, Δ, σ, k, hk, K => by
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have hF : HasType Φ Γ₀ (Δ.snoc A) (.inl (.bv 0)) (.coprod A B) := .inl .bv
    refine compiles_of_abort (.equiv (hole_assoc (pexpr_pure he σ) ha hF hk)) ?_
    exact cps hT he σ (.let₁ hF hk.underBinder) (fun W va => step_hole W hF hk va (K W (.inl va)))
  | _, _, _, _, .inr (A := A) (B := B) he, _, Δ, σ, k, hk, K => by
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have hF : HasType Φ Γ₀ (Δ.snoc B) (.inr (.bv 0)) (.coprod A B) := .inr .bv
    refine compiles_of_abort (.equiv (hole_assoc (pexpr_pure he σ) ha hF hk)) ?_
    exact cps hT he σ (.let₁ hF hk.underBinder) (fun W va => step_hole W hF hk va (K W (.inr va)))
  | _, _, D, _, .abort he, _, Δ, σ, k, hk, K => by
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have hF : HasType Φ Γ₀ (Δ.snoc .empty) (.abort (.bv 0)) D := .abort .bv
    refine compiles_of_abort (.equiv (hole_assoc (pexpr_pure he σ) ha hF hk)) ?_
    exact cps hT he σ (.let₁ hF hk.underBinder) (fun W va => va.emptyElim)
  | _, _, _, _, .pair (A := A) (B := B) (a := a) (b := b) he hb, n, Δ, σ, k, hk, K => by
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have htb := (pexpr_typed hb).bsubst (fassign_typed σ)
    have hF : HasType Φ Γ₀ (Δ.snoc A) (.pair (.bv 0) (Tm.lift (b.bsubst σ.terms))) (.product A B) :=
      .pair .bv htb.lift
    have E := hole_assoc (pexpr_pure he σ) ha hF hk
    rw [show (Tm.pair (.bv 0) (Tm.lift (b.bsubst σ.terms))).instantiate (a.bsubst σ.terms) =
        .pair (a.bsubst σ.terms) (b.bsubst σ.terms) from by
      change Tm.pair _ ((Tm.lift _).instantiate _) = _
      rw [lift_inst]
      rfl] at E
    refine compiles_of_abort (.equiv E) ?_
    refine cps hT he σ (.let₁ hF hk.underBinder) (fun {p} {Δ'} W va => step_hole W hF hk va ?_)
    rw [show ((Tm.pair (.bv 0) (Tm.lift (b.bsubst σ.terms))).rename (W.up A).toFun).instantiate va.term =
        .pair va.term (b.bsubst (renameF W σ).terms) from by
      change Tm.pair va.term (((Tm.lift _).rename _).instantiate _) = _
      rw [lift_rename_inst, bsubst_renameF]]
    have hkW := hk.rename (W.up (.product A B))
    have hG : HasType Φ Γ₀ (Δ'.snoc B) (.pair (Tm.lift va.term) (.bv 0)) (.product A B) :=
      .pair (free_typed va).lift .bv
    have E₂ := hole_assoc (pexpr_pure hb (renameF W σ)) ((pexpr_typed hb).bsubst (fassign_typed _)) hG hkW
    rw [show (Tm.pair (Tm.lift va.term) (.bv 0)).instantiate (b.bsubst (renameF W σ).terms) =
        .pair va.term (b.bsubst (renameF W σ).terms) from by
      change Tm.pair ((Tm.lift _).instantiate _) _ = _
      rw [lift_inst]
      rfl] at E₂
    refine compiles_of_abort (.equiv E₂) ?_
    refine cps hT hb (renameF W σ) (.let₁ hG hkW.underBinder) (fun {q} {Δ''} W' vb => step_hole W' hG hkW vb ?_)
    rw [show ((Tm.pair (Tm.lift va.term) (.bv 0)).rename (W'.up B).toFun).instantiate vb.term =
        (Free.pair (va.rename W') vb).term from by
      change Tm.pair (((Tm.lift _).rename _).instantiate _) vb.term = Tm.pair (va.rename W').term vb.term
      rw [lift_rename_inst, MixedProofs.Free.rename_term], rename_comp_up]
    exact K (W.comp W') (.pair (va.rename W') vb)
  | _, _, _, _, .let₁ (A := A) (a := a) (b := b) he hb, n, Δ, σ, k, hk, K => by
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have hb' : HasType Φ Γ₀ (Δ.snoc A) (b.bsubst (Tm.upSub σ.terms)) _ := (pexpr_typed hb).bsubst ((fassign_typed σ).up A)
    refine compiles_of_abort (.equiv (Equiv.bindLet ha hb' hk)) ?_
    refine cps hT he σ (.let₁ hb' hk.underBinder) (fun {p} {Δ'} W va => step_hole W hb' hk va ?_)
    rw [rename_upSub, ← renameF_terms, PureAtomProofs.FAssign.instantiate]
    exact cps hT hb _ (hk.rename (W.up _)) (fun W' vb => by rw [rename_comp_up]; exact K (W.comp W') vb)
  | _, _, D, _, .let₂ (A := A) (B := B) (a := a) (c := c) he hc, n, Δ, σ, k, hk, K => by
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have hc' : HasType Φ Γ₀ ((Δ.snoc A).snoc B) (c.bsubst (Tm.upSub (Tm.upSub σ.terms))) D :=
      (pexpr_typed hc).bsubst (((fassign_typed σ).up A).up B)
    have hF : HasType Φ Γ₀ (Δ.snoc (.product A B))
        (.let₂ (.bv 0) (Tm.underTwoBinders (c.bsubst (Tm.upSub (Tm.upSub σ.terms))))) D :=
      .let₂ .bv hc'.underTwoBinders
    have E := hole_assoc (pexpr_pure he σ) ha hF hk
    rw [show (Tm.let₂ (.bv 0) (Tm.underTwoBinders (c.bsubst (Tm.upSub (Tm.upSub σ.terms))))).instantiate
        (a.bsubst σ.terms) = .let₂ (a.bsubst σ.terms) (c.bsubst (Tm.upSub (Tm.upSub σ.terms))) from by
      unfold Tm.instantiate
      change Tm.let₂ _ ((Tm.underTwoBinders _).bsubst _) = _
      rw [underTwo_inst]
      rfl] at E
    refine compiles_of_abort (.equiv E) ?_
    refine cps hT he σ (.let₁ hF hk.underBinder) (fun {p} {Δ'} W va => step_hole W hF hk va ?_)
    rw [show ((Tm.let₂ (.bv 0) (Tm.underTwoBinders (c.bsubst (Tm.upSub (Tm.upSub σ.terms))))).rename
        (W.up (.product A B)).toFun).instantiate va.term =
        .let₂ va.term (c.bsubst (Tm.upSub (Tm.upSub (renameF W σ).terms))) from by
      change Tm.let₂ va.term (((Tm.underTwoBinders _).rename (((W.up (.product A B)).up A).up B).toFun).bsubst _) = _
      rw [underTwo_rename, underTwo_inst, Tm.rename_bsubst, upSub_rename, upSub_rename, ← renameF_terms]]
    have hkW := hk.rename (W.up _)
    rw [PureAtomProofs.Free.eq_pair va]
    refine compiles_of_abort (.equiv (Equiv.let₁ (PureAtomProofs.replay_pair (renameF W σ) _ _ (pexpr_typed hc))
      (.refl hkW))) ?_
    exact cps hT hc _ hkW (fun W' vb => by rw [rename_comp_up]; exact K (W.comp W') vb)
  | _, _, D, _, .case (A := A) (B := B) (e := e) (l := l) (r := r) he hl hr, n, Δ, σ, k, hk, K => by
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have hl' : HasType Φ Γ₀ (Δ.snoc A) (l.bsubst (Tm.upSub σ.terms)) D := (pexpr_typed hl).bsubst ((fassign_typed σ).up A)
    have hr' : HasType Φ Γ₀ (Δ.snoc B) (r.bsubst (Tm.upSub σ.terms)) D := (pexpr_typed hr).bsubst ((fassign_typed σ).up B)
    have hF : HasType Φ Γ₀ (Δ.snoc (.coprod A B))
        (.case (.bv 0) (Tm.underBinder (l.bsubst (Tm.upSub σ.terms))) (Tm.underBinder (r.bsubst (Tm.upSub σ.terms)))) D :=
      .case .bv hl'.underBinder hr'.underBinder
    have hi : ∀ {q : Nat} (x : Tm Empty Φ q) (L R : Tm Empty Φ (q + 1)),
        Tm.instantiate (.case (.bv 0) (Tm.underBinder L) (Tm.underBinder R)) x = .case x L R := by
      intro q x L R
      unfold Tm.instantiate
      change Tm.case x (Tm.bsubst _ (Tm.underBinder L)) (Tm.bsubst _ (Tm.underBinder R)) = _
      rw [ShapeTreeProofs.underBinder_inst, ShapeTreeProofs.underBinder_inst]
    have E := hole_assoc (pexpr_pure he σ) ha hF hk
    rw [hi] at E
    refine compiles_of_abort (.equiv E) ?_
    refine cps hT he σ (.let₁ hF hk.underBinder) (fun {p} {Δ'} W va => step_hole W hF hk va ?_)
    change Compiles pe Δ' _ (.let₁ (Tm.instantiate (.case (.bv 0)
      ((Tm.underBinder (l.bsubst (Tm.upSub σ.terms))).rename ((W.up (.coprod A B)).up A).toFun)
      ((Tm.underBinder (r.bsubst (Tm.upSub σ.terms))).rename ((W.up (.coprod A B)).up B).toFun)) va.term) _)
    rw [underBinder_rename, underBinder_rename, hi, rename_upSub, rename_upSub, ← renameF_terms]
    have hkW := hk.rename (W.up _)
    have hlW : HasType Φ Γ₀ (Δ'.snoc A) (l.bsubst (Tm.upSub (renameF W σ).terms)) D :=
      (pexpr_typed hl).bsubst ((fassign_typed (renameF W σ)).up A)
    have hrW : HasType Φ Γ₀ (Δ'.snoc B) (r.bsubst (Tm.upSub (renameF W σ).terms)) D :=
      (pexpr_typed hr).bsubst ((fassign_typed (renameF W σ)).up B)
    rcases PureAtomProofs.Free.coprod_cases va with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have red := (Equiv.caseBetaL (free_typed x) hlW hrW).trans (Equiv.letBeta (free_pure x) (free_typed x) hlW)
      rw [PureAtomProofs.FAssign.instantiate] at red
      refine compiles_of_abort (.equiv (Equiv.let₁ red (.refl hkW))) ?_
      exact cps hT hl _ hkW (fun W' vb => by rw [rename_comp_up]; exact K (W.comp W') vb)
    · have red := (Equiv.caseBetaR (free_typed y) hlW hrW).trans (Equiv.letBeta (free_pure y) (free_typed y) hrW)
      rw [PureAtomProofs.FAssign.instantiate] at red
      refine compiles_of_abort (.equiv (Equiv.let₁ red (.refl hkW))) ?_
      exact cps hT hr _ hkW (fun W' vb => by rw [rename_comp_up]; exact K (W.comp W') vb)

end CPS

section Compile

/-- **Compilation of ANF programs** under every symbolic assignment, by
recursion on the program witness. -/
theorem compile (hT : PureShaped (α := α) (Φ := Φ) pe) : {m : Nat} → {β : BoundCtx (Ty α) m} → {C : Ty α} →
    {t : Tm Empty Φ m} → AProg pe β C t → {n : Nat} → {Δ : BoundCtx (Ty α) n} →
    (σ : FAssign Φ pe β Δ) → Compiles pe Δ C (t.bsubst σ.terms)
  | _, _, C, _, .ret he, _, Δ, σ => by
    have hp := pexpr_pure he σ
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    refine compiles_of_abort (Refinement.equiv
      (Equiv.letBeta hp ha (.bv : HasType Φ Γ₀ (Δ.snoc C) (.bv 0) C)).symm) ?_
    exact cps hT he σ .bv (fun W v => leaf_compiles v)
  | _, _, _, _, .bind (A := A) he hk, _, Δ, σ => by
    have hk' := (aprog_typed hk).bsubst ((fassign_typed σ).up A)
    refine cps hT he σ hk' (fun {p} {Δ'} W v => ?_)
    rw [rename_upSub, ← renameF_terms]
    refine compiles_of_abort (Refinement.equiv (Equiv.letBeta (free_pure v) (free_typed v)
      ((aprog_typed hk).bsubst ((fassign_typed (renameF W σ)).up A)))) ?_
    rw [PureAtomProofs.FAssign.instantiate]
    exact compile hT hk _
  | _, _, C, _, .destr (A := A) (B := B) (e := e) (k := k) he hk, n, Δ, σ => by
    have hp := pexpr_pure he σ
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have hK := (aprog_typed hk).bsubst (((fassign_typed σ).up A).up B)
    let L : Tm Empty Φ (n + 1) := .let₂ (.bv 0) (Tm.underTwoBinders (k.bsubst (Tm.upSub (Tm.upSub σ.terms))))
    have hL : HasType Φ Γ₀ (Δ.snoc (.product A B)) L C := .let₂ .bv hK.underTwoBinders
    have E := Equiv.letBeta hp ha hL
    have hi : L.instantiate (e.bsubst σ.terms) = .let₂ (e.bsubst σ.terms) (k.bsubst (Tm.upSub (Tm.upSub σ.terms))) := by
      unfold Tm.instantiate
      change Tm.let₂ _ ((Tm.underTwoBinders _).bsubst _) = _
      rw [underTwo_inst]
      rfl
    rw [hi] at E
    refine compiles_of_abort (Refinement.equiv E.symm) ?_
    refine cps hT he σ hL (fun {p} {Δ'} W v => ?_)
    change Compiles pe Δ' C (.let₁ v.term (.let₂ (.bv 0)
      ((Tm.underTwoBinders (k.bsubst (Tm.upSub (Tm.upSub σ.terms)))).rename
        (((W.up (.product A B)).up A).up B).toFun)))
    rw [underTwo_rename, Tm.rename_bsubst, upSub_rename, upSub_rename, ← renameF_terms]
    have hKW := (aprog_typed hk).bsubst (((fassign_typed (renameF W σ)).up A).up B)
    have E' := Equiv.letBeta (free_pure v) (free_typed v)
      (.let₂ .bv hKW.underTwoBinders : HasType Φ Γ₀ (Δ'.snoc (.product A B)) (.let₂ (.bv 0)
        (Tm.underTwoBinders (k.bsubst (Tm.upSub (Tm.upSub (renameF W σ).terms))))) C)
    have hi' : Tm.instantiate (.let₂ (.bv 0)
        (Tm.underTwoBinders (k.bsubst (Tm.upSub (Tm.upSub (renameF W σ).terms))))) v.term =
        .let₂ v.term (k.bsubst (Tm.upSub (Tm.upSub (renameF W σ).terms))) := by
      unfold Tm.instantiate
      change Tm.let₂ _ ((Tm.underTwoBinders _).bsubst _) = _
      rw [underTwo_inst]
      rfl
    rw [hi'] at E'
    refine compiles_of_abort (Refinement.equiv E') ?_
    rw [PureAtomProofs.Free.eq_pair v]
    exact compiles_of_abort (Refinement.equiv (PureAtomProofs.replay_pair (renameF W σ) _ _ (aprog_typed hk)))
      (compile hT hk _)
  | _, _, _, _, .req g (k := k) hg he hk, _, Δ, σ => by
    have hp := pexpr_pure he σ
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have hK := (aprog_typed hk).bsubst ((fassign_typed σ).up (instrTrg (τ := Ty α) g))
    refine compiles_of_abort (Refinement.equiv (op_assoc hp ha hK)) ?_
    refine cps hT he σ (.let₁ (.op .bv) hK.underBinder) (fun {p} {Δ'} W v => ?_)
    change Compiles pe Δ' _ (.let₁ v.term (.let₁ (.op g (.bv 0))
      ((Tm.underBinder (k.bsubst (Tm.upSub σ.terms))).rename
        ((W.up (instrSrc (τ := Ty α) g)).up (instrTrg (τ := Ty α) g)).toFun)))
    rw [underBinder_rename]
    have hKW := hK.rename (W.up (instrTrg (τ := Ty α) g))
    refine compiles_of_abort (Refinement.equiv (op_assoc (free_pure v) (free_typed v) hKW).symm) ?_
    show Compiles pe Δ' _ (.let₁ (.op g v.term)
      ((k.bsubst (Tm.upSub σ.terms)).rename (W.up (instrTrg (τ := Ty α) g)).toFun))
    rw [rename_upSub, ← renameF_terms]
    have each : ∀ sh : Shape (instrTrg (τ := Ty α) g), ∃ T : DispTree Φ (sh.extend Δ').2, ∃ F : T.Fill _,
        AbortEquiv pe Γ₀ (sh.extend Δ').2 (sh.open Δ' (k.bsubst (Tm.upSub (renameF W σ).terms))) (T.term F) _ ∧
          T.OpsOK pe ∧ T.RetOK pe F := fun sh => by
      rw [open_bsubst]
      exact compile hT hk _
    choose T F E o r using each
    have hX := (aprog_typed hk).bsubst ((fassign_typed (renameF W σ)).up (instrTrg (τ := Ty α) g))
    exact ⟨.req g v.term (free_typed v) T, F, FreeReqProofs.request_congrT (free_typed v)
      ((ShapeDispProofs.disp_eta _ hX).trans (ShapeDispProofs.disp_congr _ E)), ⟨hg, ⟨v, rfl⟩, o⟩, r⟩
  | _, _, _, _, .test (A := A) (B := B) (l := l) (r := r) f hf htrg he hl hr, n, Δ, σ => by
    have hp := pexpr_pure he σ
    have ha := (pexpr_typed he).bsubst (fassign_typed σ)
    have hL := (aprog_typed hl).bsubst ((fassign_typed σ).up A)
    have hR := (aprog_typed hr).bsubst ((fassign_typed σ).up B)
    have hZ : HasType Φ Γ₀ (Δ.snoc (instrSrc (τ := Ty α) f))
        (.case (.op f (.bv 0)) (Tm.underBinder (l.bsubst (Tm.upSub σ.terms)))
          (Tm.underBinder (r.bsubst (Tm.upSub σ.terms)))) _ :=
      .case (FreeReqProofs.op_typed htrg .bv) hL.underBinder hR.underBinder
    have E := Equiv.letBeta hp ha hZ
    have hi : ∀ {q : Nat} (x : Tm Empty Φ q) (L R : Tm Empty Φ (q + 1)),
        Tm.instantiate (.case (.op f (.bv 0)) (Tm.underBinder L) (Tm.underBinder R)) x = .case (.op f x) L R := by
      intro q x L R
      unfold Tm.instantiate
      change Tm.case (Tm.op f x) (Tm.bsubst _ (Tm.underBinder L)) (Tm.bsubst _ (Tm.underBinder R)) = _
      rw [ShapeTreeProofs.underBinder_inst, ShapeTreeProofs.underBinder_inst]
    rw [hi] at E
    refine compiles_of_abort (Refinement.equiv E.symm) ?_
    refine cps hT he σ hZ (fun {p} {Δ'} W v => ?_)
    change Compiles pe Δ' _ (.let₁ v.term (.case (.op f (.bv 0))
      ((Tm.underBinder (l.bsubst (Tm.upSub σ.terms))).rename ((W.up (instrSrc (τ := Ty α) f)).up A).toFun)
      ((Tm.underBinder (r.bsubst (Tm.upSub σ.terms))).rename ((W.up (instrSrc (τ := Ty α) f)).up B).toFun)))
    rw [underBinder_rename, underBinder_rename]
    have hZW : HasType Φ Γ₀ (Δ'.snoc (instrSrc (τ := Ty α) f))
        (.case (.op f (.bv 0)) (Tm.underBinder ((l.bsubst (Tm.upSub σ.terms)).rename (W.up A).toFun))
          (Tm.underBinder ((r.bsubst (Tm.upSub σ.terms)).rename (W.up B).toFun))) _ :=
      .case (FreeReqProofs.op_typed htrg .bv) (hL.rename (W.up A)).underBinder (hR.rename (W.up B)).underBinder
    have E' := Equiv.letBeta (free_pure v) (free_typed v) hZW
    rw [hi] at E'
    refine compiles_of_abort (Refinement.equiv E') ?_
    rw [rename_upSub, rename_upSub, ← renameF_terms]
    exact test_of f v htrg hf ((aprog_typed hl).bsubst ((fassign_typed (renameF W σ)).up A))
      ((aprog_typed hr).bsubst ((fassign_typed (renameF W σ)).up B))
      (fun sh => by rw [open_bsubst]; exact compile hT hl _)
      (fun sh => by rw [open_bsubst]; exact compile hT hr _)

/-- **Completeness for ANF programs**, derivation-directed: at an atomic
context, two independently given `AProg` programs are repaired-equivalent
exactly when valid. -/
theorem aprog_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hT : PureShaped (α := α) (Φ := Φ) pe)
    {d : Nat} {Δ : BoundCtx (Ty α) d} (hΔ : Atomic Δ) {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C) (ht : AProg pe Δ C t) (hu : AProg pe Δ C u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  have ct := compile hT ht (PureAtomProofs.idAssign (Φ := Φ) (pe := pe) hΔ)
  have cu := compile hT hu (PureAtomProofs.idAssign (Φ := Φ) (pe := pe) hΔ)
  rw [PureAtomProofs.idAssign_terms, Tm.bsubst_id] at ct cu
  obtain ⟨T, F, Et, oT, rT⟩ := ct
  obtain ⟨U, G, Eu, oU, rU⟩ := cu
  have valid : ValidAt pe (DispTreeProofs.der T F) (DispTreeProofs.der U G) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv (DispTreeProofs.der T F) e₁ Et.symm) h)
      (validAt_of_abortEquiv e₂ (DispTreeProofs.der U G) Eu)
  have core := (DispTreeProofs.disp_iff hps T U F G oT oU rT rU _ _).mpr valid
  exact Et.trans (core.trans Eu.symm)

end Compile

section Effects

theorem eexpr_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → {e : Tm Empty Φ n} →
    EExpr pe Γ A e → HasType Φ Γ₀ Γ e A
  | _, _, _, _, .pure he => pexpr_typed he
  | _, _, _, _, .op _ he => .op (eexpr_typed he)
  | _, _, _, _, .let₁ ha hb => .let₁ (eexpr_typed ha) (eexpr_typed hb)
  | _, _, _, _, .let₂ ha hc => .let₂ (eexpr_typed ha) (eexpr_typed hc)
  | _, _, _, _, .case he hl hr => .case (eexpr_typed he) (eexpr_typed hl) (eexpr_typed hr)

/-- **Every typed term whose constructor arguments are pure has a witness.** -/
theorem EExpr.of_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → {e : Tm Empty Φ n} →
    HasType Φ Γ₀ Γ e A → CtorPure pe e → EExpr pe Γ A e
  | _, _, _, _, .fv (x := x) _, _ => x.elim
  | _, _, _, _, .bv, _ => .pure (.var _)
  | _, _, _, _, .unit, _ => .pure .unit
  | _, _, _, _, .op ha, h => .op _ (EExpr.of_typed ha h)
  | _, _, _, _, .let₁ ha hb, h => .let₁ (EExpr.of_typed ha h.1) (EExpr.of_typed hb h.2)
  | _, _, _, _, .let₂ ha hc, h => .let₂ (EExpr.of_typed ha h.1) (EExpr.of_typed hc h.2)
  | _, _, _, _, .case he hl hr, h =>
    .case (EExpr.of_typed he h.1) (EExpr.of_typed hl h.2.1) (EExpr.of_typed hr h.2.2)
  | _, _, _, _, .pair ha hb, h => .pure (PExpr.of_typed (.pair ha hb) (.pair h.1 h.2))
  | _, _, _, _, .inl ha, h => .pure (PExpr.of_typed (.inl ha) (.inl h))
  | _, _, _, _, .inr hb, h => .pure (PExpr.of_typed (.inr hb) (.inr h))
  | _, _, _, _, .abort ha, h => .pure (PExpr.of_typed (.abort ha) (.abort h))

/-- **A request on a value**, dispatched by reply shape and resumed. A reply
type without shapes (`empty`) has no continuation. -/
theorem req_value {p : Nat} {Δ' : BoundCtx (Ty α) p} {g : Φ} (hg : ¬ IsPure pe g)
    (va : Free Φ pe Δ' (instrSrc (τ := Ty α) g)) {k : Tm Empty Φ (p + 1)}
    (hk : HasType Φ Γ₀ (Δ'.snoc (instrTrg (τ := Ty α) g)) k C)
    (K : ∀ {q : Nat} {Δ'' : BoundCtx (Ty α) q} (W : BoundCtx.Renaming Δ' Δ'')
      (v : Free Φ pe Δ'' (instrTrg (τ := Ty α) g)),
        Compiles pe Δ'' C (.let₁ v.term (k.rename (W.up (instrTrg (τ := Ty α) g)).toFun))) :
    Compiles pe Δ' C (.let₁ (.op g va.term) k) := by
  have each : ∀ sh : Shape (instrTrg (τ := Ty α) g), ∃ T : DispTree Φ (sh.extend Δ').2, ∃ F : T.Fill C,
      AbortEquiv pe Γ₀ (sh.extend Δ').2 (sh.open Δ' k) (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F := fun sh => by
    have hv := K (sh.weaken Δ') (Free.ofSymbol (sh.symbol Δ'))
    rw [MixedProofs.ofSymbol_term] at hv
    rw [open_eq]
    exact compiles_of_abort (Refinement.equiv (Equiv.letBeta (Bool.BoolProofs.symbol_pure _)
      (sh.symbol Δ').derivation.toHasType (hk.rename ((sh.weaken Δ').up _))).symm) hv
  choose T F E o r using each
  exact ⟨.req g va.term (free_typed va) T, F, FreeReqProofs.request_congrT (free_typed va)
    ((ShapeDispProofs.disp_eta _ hk).trans (ShapeDispProofs.disp_congr _ E)), ⟨hg, ⟨va, rfl⟩, o⟩, r⟩

/-- A declared-pure call on a value: a canonical value or a test. -/
theorem call_value (hT : PureShaped (α := α) (Φ := Φ) pe) {p : Nat} {Δ' : BoundCtx (Ty α) p} {f : Φ}
    (hf : IsPure pe f) (va : Free Φ pe Δ' (instrSrc (τ := Ty α) f)) {k : Tm Empty Φ (p + 1)}
    (hk : HasType Φ Γ₀ (Δ'.snoc (instrTrg (τ := Ty α) f)) k C)
    (K : ∀ {q : Nat} {Δ'' : BoundCtx (Ty α) q} (W : BoundCtx.Renaming Δ' Δ'')
      (v : Free Φ pe Δ'' (instrTrg (τ := Ty α) f)),
        Compiles pe Δ'' C (.let₁ v.term (k.rename (W.up (instrTrg (τ := Ty α) f)).toFun))) :
    Compiles pe Δ' C (.let₁ (.op f va.term) k) := by
  rcases hT f hf with prod | ⟨A, B, htrg⟩
  · have h := K (BoundCtx.Renaming.id Δ') (Free.call f hf prod va)
    rw [ShapeTreeProofs.rename_up_id] at h
    exact compiles_of_abort (.equiv (Equiv.let₁ (SplitProofs.call_equiv f hf prod va (free_pure va)
      (free_typed va)) (.refl hk))) h
  · have hk₂ : HasType Φ Γ₀ (Δ'.snoc (.coprod A B)) k C := by
      have h := hk
      rw [htrg] at h
      exact h
    refine pure_test f va htrg hf hk₂ (fun sh => ?_)
    let sv : Free Φ pe (sh.extend Δ').2 (.coprod A B) := Free.ofSymbol (sh.symbol Δ')
    have hv := K (sh.weaken Δ') (htrg.symm ▸ sv)
    rw [PureAtomProofs.term_cast htrg.symm sv, MixedProofs.ofSymbol_term] at hv
    rw [open_eq]
    exact compiles_of_abort (Refinement.equiv (Equiv.letBeta (Bool.BoolProofs.symbol_pure _)
      (sh.symbol Δ').derivation.toHasType (hk₂.rename ((sh.weaken Δ').up _))).symm) hv

/-- **Continuation-passing compilation with requests**, in evaluation order:
each former is first rewritten by its own sequencing law (`bindOp`,
`bindLet`, `bindPair`, `bindCase`), so its effectful subterm runs first;
afterwards only canonical values (pure) are substituted. -/
theorem ecps (hT : PureShaped (α := α) (Φ := Φ) pe) : {m : Nat} → {β : BoundCtx (Ty α) m} → {A : Ty α} →
    {e : Tm Empty Φ m} → EExpr pe β A e → {n : Nat} → {Δ : BoundCtx (Ty α) n} →
    (σ : FAssign Φ pe β Δ) → {k : Tm Empty Φ (n + 1)} → HasType Φ Γ₀ (Δ.snoc A) k C →
    (∀ {p : Nat} {Δ' : BoundCtx (Ty α) p} (W : BoundCtx.Renaming Δ Δ') (v : Free Φ pe Δ' A),
      Compiles pe Δ' C (.let₁ v.term (k.rename (W.up A).toFun))) →
    Compiles pe Δ C (.let₁ (e.bsubst σ.terms) k)
  | _, _, _, _, .pure he, _, _, σ, _, hk, K => cps hT he σ hk K
  | _, _, _, _, .op f he, _, Δ, σ, k, hk, K => by
    have ha := (eexpr_typed he).bsubst (fassign_typed σ)
    refine compiles_of_abort (Refinement.equiv (Equiv.bindOp ha hk)) ?_
    refine ecps hT he σ (.let₁ (.op .bv) hk.underBinder) (fun {p} {Δ'} W va => ?_)
    have hk₁ := hk.rename (W.up (instrTrg (τ := Ty α) f))
    show Compiles pe _ C (.let₁ va.term (.let₁ (.op f (.bv 0))
      ((Tm.underBinder k).rename ((W.up (instrSrc (τ := Ty α) f)).up (instrTrg (τ := Ty α) f)).toFun)))
    rw [underBinder_rename]
    refine compiles_of_abort (Refinement.equiv (op_assoc (free_pure va) (free_typed va) hk₁).symm) ?_
    by_cases hf : IsPure pe f
    · exact call_value hT hf va hk₁ (fun W' v => by rw [rename_comp_up]; exact K (W.comp W') v)
    · exact req_value hf va hk₁ (fun W' v => by rw [rename_comp_up]; exact K (W.comp W') v)
  | _, _, _, _, .let₁ (A := A) (b := b) he hb, n, Δ, σ, k, hk, K => by
    have ha := (eexpr_typed he).bsubst (fassign_typed σ)
    have hb' : HasType Φ Γ₀ (Δ.snoc A) (b.bsubst (Tm.upSub σ.terms)) _ :=
      (eexpr_typed hb).bsubst ((fassign_typed σ).up A)
    refine compiles_of_abort (.equiv (Equiv.bindLet ha hb' hk)) ?_
    refine ecps hT he σ (.let₁ hb' hk.underBinder) (fun {p} {Δ'} W va => step_hole W hb' hk va ?_)
    rw [rename_upSub, ← renameF_terms, PureAtomProofs.FAssign.instantiate]
    exact ecps hT hb _ (hk.rename (W.up _)) (fun W' vb => by rw [rename_comp_up]; exact K (W.comp W') vb)
  | _, _, D, _, .let₂ (A := A) (B := B) (a := a) (c := c) he hc, n, Δ, σ, k, hk, K => by
    have ha := (eexpr_typed he).bsubst (fassign_typed σ)
    have hc' : HasType Φ Γ₀ ((Δ.snoc A).snoc B) (c.bsubst (Tm.upSub (Tm.upSub σ.terms))) D :=
      (eexpr_typed hc).bsubst (((fassign_typed σ).up A).up B)
    have hF : HasType Φ Γ₀ (Δ.snoc (.product A B))
        (.let₂ (.bv 0) (Tm.underTwoBinders (c.bsubst (Tm.upSub (Tm.upSub σ.terms))))) D :=
      .let₂ .bv hc'.underTwoBinders
    refine compiles_of_abort (.equiv ((Equiv.let₁ (Equiv.bindPair ha hc') (.refl hk)).trans
      (Equiv.bindLet ha hF hk))) ?_
    refine ecps hT he σ (.let₁ hF hk.underBinder) (fun {p} {Δ'} W va => step_hole W hF hk va ?_)
    rw [show ((Tm.let₂ (.bv 0) (Tm.underTwoBinders (c.bsubst (Tm.upSub (Tm.upSub σ.terms))))).rename
        (W.up (.product A B)).toFun).instantiate va.term =
        .let₂ va.term (c.bsubst (Tm.upSub (Tm.upSub (renameF W σ).terms))) from by
      change Tm.let₂ va.term (((Tm.underTwoBinders _).rename (((W.up (.product A B)).up A).up B).toFun).bsubst _) = _
      rw [underTwo_rename, underTwo_inst, Tm.rename_bsubst, upSub_rename, upSub_rename, ← renameF_terms]]
    have hkW := hk.rename (W.up _)
    rw [PureAtomProofs.Free.eq_pair va]
    refine compiles_of_abort (.equiv (Equiv.let₁ (PureAtomProofs.replay_pair (renameF W σ) _ _ (eexpr_typed hc))
      (.refl hkW))) ?_
    exact ecps hT hc _ hkW (fun W' vb => by rw [rename_comp_up]; exact K (W.comp W') vb)
  | _, _, D, _, .case (A := A) (B := B) (e := e) (l := l) (r := r) he hl hr, n, Δ, σ, k, hk, K => by
    have ha := (eexpr_typed he).bsubst (fassign_typed σ)
    have hl' : HasType Φ Γ₀ (Δ.snoc A) (l.bsubst (Tm.upSub σ.terms)) D :=
      (eexpr_typed hl).bsubst ((fassign_typed σ).up A)
    have hr' : HasType Φ Γ₀ (Δ.snoc B) (r.bsubst (Tm.upSub σ.terms)) D :=
      (eexpr_typed hr).bsubst ((fassign_typed σ).up B)
    have hF : HasType Φ Γ₀ (Δ.snoc (.coprod A B))
        (.case (.bv 0) (Tm.underBinder (l.bsubst (Tm.upSub σ.terms))) (Tm.underBinder (r.bsubst (Tm.upSub σ.terms)))) D :=
      .case .bv hl'.underBinder hr'.underBinder
    have hi : ∀ {q : Nat} (x : Tm Empty Φ q) (L R : Tm Empty Φ (q + 1)),
        Tm.instantiate (.case (.bv 0) (Tm.underBinder L) (Tm.underBinder R)) x = .case x L R := by
      intro q x L R
      unfold Tm.instantiate
      change Tm.case x (Tm.bsubst _ (Tm.underBinder L)) (Tm.bsubst _ (Tm.underBinder R)) = _
      rw [ShapeTreeProofs.underBinder_inst, ShapeTreeProofs.underBinder_inst]
    refine compiles_of_abort (.equiv ((Equiv.let₁ (Equiv.bindCase ha hl' hr') (.refl hk)).trans
      (Equiv.bindLet ha hF hk))) ?_
    refine ecps hT he σ (.let₁ hF hk.underBinder) (fun {p} {Δ'} W va => step_hole W hF hk va ?_)
    change Compiles pe Δ' _ (.let₁ (Tm.instantiate (.case (.bv 0)
      ((Tm.underBinder (l.bsubst (Tm.upSub σ.terms))).rename ((W.up (.coprod A B)).up A).toFun)
      ((Tm.underBinder (r.bsubst (Tm.upSub σ.terms))).rename ((W.up (.coprod A B)).up B).toFun)) va.term) _)
    rw [underBinder_rename, underBinder_rename, hi, rename_upSub, rename_upSub, ← renameF_terms]
    have hkW := hk.rename (W.up _)
    have hlW : HasType Φ Γ₀ (Δ'.snoc A) (l.bsubst (Tm.upSub (renameF W σ).terms)) D :=
      (eexpr_typed hl).bsubst ((fassign_typed (renameF W σ)).up A)
    have hrW : HasType Φ Γ₀ (Δ'.snoc B) (r.bsubst (Tm.upSub (renameF W σ).terms)) D :=
      (eexpr_typed hr).bsubst ((fassign_typed (renameF W σ)).up B)
    rcases PureAtomProofs.Free.coprod_cases va with ⟨x, rfl⟩ | ⟨y, rfl⟩
    · have red := (Equiv.caseBetaL (free_typed x) hlW hrW).trans (Equiv.letBeta (free_pure x) (free_typed x) hlW)
      rw [PureAtomProofs.FAssign.instantiate] at red
      refine compiles_of_abort (.equiv (Equiv.let₁ red (.refl hkW))) ?_
      exact ecps hT hl _ hkW (fun W' vb => by rw [rename_comp_up]; exact K (W.comp W') vb)
    · have red := (Equiv.caseBetaR (free_typed y) hlW hrW).trans (Equiv.letBeta (free_pure y) (free_typed y) hrW)
      rw [PureAtomProofs.FAssign.instantiate] at red
      refine compiles_of_abort (.equiv (Equiv.let₁ red (.refl hkW))) ?_
      exact ecps hT hr _ hkW (fun W' vb => by rw [rename_comp_up]; exact K (W.comp W') vb)

/-- A term with an `EExpr` witness compiles at an atomic context. -/
theorem eexpr_compiles (hT : PureShaped (α := α) (Φ := Φ) pe) {d : Nat} {Δ : BoundCtx (Ty α) d}
    (hΔ : Atomic Δ) {t : Tm Empty Φ d} (he : EExpr pe Δ C t) : Compiles pe Δ C t := by
  have h := ecps hT he (PureAtomProofs.idAssign (Φ := Φ) (pe := pe) hΔ) (.bv : HasType Φ Γ₀ (Δ.snoc C) (.bv 0) C)
    (fun W v => leaf_compiles v)
  rw [PureAtomProofs.idAssign_terms, Tm.bsubst_id] at h
  exact compiles_of_abort (.equiv (Equiv.letEta (eexpr_typed he)).symm) h

/-- **Completeness from ordinary typings with requests.** -/
theorem eff_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hT : PureShaped (α := α) (Φ := Φ) pe)
    {d : Nat} {Δ : BoundCtx (Ty α) d} (hΔ : Atomic Δ) {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C) (ht : CtorPure pe t) (hu : CtorPure pe u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨T, F, Et, oT, rT⟩ := eexpr_compiles hT hΔ (EExpr.of_typed e₁.toHasType ht)
  obtain ⟨U, G, Eu, oU, rU⟩ := eexpr_compiles hT hΔ (EExpr.of_typed e₂.toHasType hu)
  have valid : ValidAt pe (DispTreeProofs.der T F) (DispTreeProofs.der U G) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv (DispTreeProofs.der T F) e₁ Et.symm) h)
      (validAt_of_abortEquiv e₂ (DispTreeProofs.der U G) Eu)
  have core := (DispTreeProofs.disp_iff hps T U F G oT oU rT rU _ _).mpr valid
  exact Et.trans (core.trans Eu.symm)

end Effects

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ANFProofs
