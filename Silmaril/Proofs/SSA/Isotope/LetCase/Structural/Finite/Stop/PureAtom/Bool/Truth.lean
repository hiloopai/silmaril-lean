module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Mixed.Shape
import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Substitution

/-! # Truth tables over Boolean slots reflect natively -/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs

open LocallyNameless (AbortEquiv AbortSequence Equiv HasType Pure PureSubst PureTypedSubst
  Refinement Tm TypedSubst)
open Reply (Γ₀)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε} {n : Nat}
set_option backward.isDefEq.respectTransparency false

section Substitution

omit [HasTy Φ (Ty α)] [HasEff Φ ε]

theorem lit_bsubst {m : Nat} (b : Bool) (σ : Fin n → Tm Empty Φ m) :
    (lit b : Tm Empty Φ n).bsubst σ = lit b := by
  cases b <;> rfl

theorem keySlot_succ {k : Nat} (i : Fin k) :
    (keySlot (n := n) i.succ : Fin (n + (k + 1))) = Fin.succ (keySlot i) :=
  Fin.ext rfl

theorem litSubst_keySlot : ∀ {k : Nat} (σ : Fin k → Bool) (i : Fin k),
    (litSubst σ (keySlot i) : Tm Empty Φ n) = lit (σ i)
  | 0, _, i => i.elim0
  | k + 1, σ, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [keySlot_succ]
      exact litSubst_keySlot (k := k) (fun j => σ j.succ) j

theorem querySubst_keySlot : ∀ {k : Nat} (qs : Fin k → Tm Empty Φ n) (i : Fin k),
    querySubst qs (keySlot i) = qs i
  | 0, _, i => i.elim0
  | k + 1, qs, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [keySlot_succ]
      exact querySubst_keySlot (k := k) (fun j => qs j.succ) j

private theorem skip_succ {k : Nat} (j : Fin n) :
    (⟨j + (k + 1), by omega⟩ : Fin (n + (k + 1))) = Fin.succ (⟨j + k, by omega⟩ : Fin (n + k)) :=
  Fin.ext (by show (j : Nat) + (k + 1) = (j : Nat) + k + 1; omega)

theorem litSubst_skip : ∀ {k : Nat} (σ : Fin k → Bool) (j : Fin n),
    (litSubst σ ⟨j + k, by omega⟩ : Tm Empty Φ n) = .bv j
  | 0, _, j => rfl
  | k + 1, σ, j => by
    rw [skip_succ]
    exact litSubst_skip (k := k) (fun j => σ j.succ) j

theorem querySubst_skip : ∀ {k : Nat} (qs : Fin k → Tm Empty Φ n) (j : Fin n),
    querySubst qs ⟨j + k, by omega⟩ = .bv j
  | 0, _, j => rfl
  | k + 1, qs, j => by
    rw [skip_succ]
    exact querySubst_skip (k := k) (fun j => qs j.succ) j

theorem liftK_bsubst {k : Nat} (t : Tm Empty Φ n) (θ : Fin (n + k) → Tm Empty Φ n)
    (h : ∀ j : Fin n, θ ⟨j + k, by omega⟩ = .bv j) : (liftK k t).bsubst θ = t := by
  rw [liftK, Tm.bsubst_rename]
  exact (Tm.bsubst_congr h t).trans (Tm.bsubst_id t)

/-- Substituting the queries into the slots gives the raw tree. -/
theorem raw_eq {k : Nat} (qs : Fin k → Tm Empty Φ n) :
    (T : QTree k (Tm Empty Φ n)) → T.raw qs = T.body.bsubst (querySubst qs)
  | .leaf t => (liftK_bsubst t _ (querySubst_skip qs)).symm
  | .node i l r => by
    simp only [QTree.raw, QTree.body, Tm.bsubst_case, Tm.bsubst_bv, Tm.bsubst_lift,
      querySubst_keySlot, ← raw_eq qs l, ← raw_eq qs r]

end Substitution

section Typing

theorem boolCtx_skip (Δ : BoundCtx (Ty α) n) : ∀ (k : Nat) (j : Fin n),
    (boolCtx Δ k).get ⟨j + k, by omega⟩ = Δ.get j
  | 0, _ => rfl
  | k + 1, j => by
    rw [skip_succ]
    exact boolCtx_skip Δ k j

theorem boolCtx_keySlot (Δ : BoundCtx (Ty α) n) : ∀ {k : Nat} (i : Fin k),
    (boolCtx Δ k).get (keySlot i) = boolTy
  | 0, i => i.elim0
  | k + 1, i => by
    cases i using Fin.cases with
    | zero => rfl
    | succ j =>
      rw [keySlot_succ]
      exact boolCtx_keySlot Δ j

omit [HasEff Φ ε] in
theorem body_typed {Δ : BoundCtx (Ty α) n} {k : Nat} {A : Ty α} :
    (T : QTree k (Tm Empty Φ n)) → T.Typed Δ A → HasType Φ Γ₀ (boolCtx Δ k) T.body A
  | .leaf _, h => h.rename ⟨fun j => ⟨j + k, by omega⟩, fun j => boolCtx_skip Δ k j⟩
  | .node i l r, h =>
    have hv : HasType Φ Γ₀ (boolCtx Δ k) (.bv (keySlot i)) boolTy :=
      boolCtx_keySlot Δ i ▸ HasType.bv
    .case hv ((body_typed l h.1).lift) ((body_typed r h.2).lift)

omit [HasEff Φ ε] in
theorem raw_typed {Δ : BoundCtx (Ty α) n} {k : Nat} {A : Ty α} {qs : Fin k → Tm Empty Φ n}
    (hq : ∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) :
    (T : QTree k (Tm Empty Φ n)) → T.Typed Δ A → HasType Φ Γ₀ Δ (T.raw qs) A
  | .leaf _, h => h
  | .node i l r, h => .case (hq i) ((raw_typed hq l h.1).lift) ((raw_typed hq r h.2).lift)

omit [HasEff Φ ε] in
theorem lit_typed {Δ : BoundCtx (Ty α) n} (b : Bool) :
    HasType Φ Γ₀ Δ (lit b : Tm Empty Φ n) boolTy := by
  cases b
  · exact .inr .unit
  · exact .inl .unit

omit [HasTy Φ (Ty α)] in
theorem lit_pure (b : Bool) : Pure pe (lit b : Tm Empty Φ n) := by
  cases b
  · exact .inr .unit
  · exact .inl .unit

/-- The queries form a pure typed substitution out of the Boolean slots. -/
theorem querySubst_pure_typed {Δ : BoundCtx (Ty α) n} :
    ∀ {k : Nat} {qs : Fin k → Tm Empty Φ n},
    (∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) → (∀ i, Pure pe (qs i)) →
      PureTypedSubst pe Γ₀ (boolCtx Δ k) Δ (querySubst qs)
  | 0, _, _, _ => ⟨fun _ => .bv, fun _ => .bv⟩
  | k + 1, qs, hq, hp =>
    have rest := querySubst_pure_typed (k := k) (qs := fun j => qs j.succ)
      (fun j => hq j.succ) (fun j => hp j.succ)
    ⟨Fin.cases (hq 0) rest.typed, Fin.cases (hp 0) rest.pure⟩

end Typing

/-- Repaired equations are stable under pure typed substitution. -/
theorem abortEquiv_bsubst {m : Nat} {β : BoundCtx (Ty α) n} {β' : BoundCtx (Ty α) m}
    {a b : Tm Empty Φ n} {A : Ty α} {σ : Fin n → Tm Empty Φ m}
    (h : AbortEquiv pe Γ₀ β a b A) (s : PureTypedSubst pe Γ₀ β β' σ) :
    AbortEquiv pe Γ₀ β' (a.bsubst σ) (b.bsubst σ) A :=
  Refinement.bsubst (fun s law => by
    cases law with
    | sequence h => exact .sequence (h.bsubst s.typed)
    | unsequence h => exact .unsequence (h.bsubst s.typed)) h s

/-- Boolean slot extensionality at any purity test. -/
theorem bool_ext {E : BoundCtx (Ty α) n} {D : Ty α} {t u : Tm Empty Φ (n + 1)}
    (dt : HasType Φ Γ₀ (E.snoc boolTy) t D) (du : HasType Φ Γ₀ (E.snoc boolTy) u D)
    (h : ∀ b : Bool, AbortEquiv pe Γ₀ E (Tm.instantiate t (lit b)) (Tm.instantiate u (lit b)) D) :
    AbortEquiv pe Γ₀ (E.snoc boolTy) t u D := by
  apply MixedProofs.shape_ext_at boolTy dt du
  intro s
  cases s with
  | inl s =>
    cases s
    exact h true
  | inr s =>
    cases s
    exact h false

/-- Equality under every literal assignment of `k` Boolean slots reflects. -/
theorem truth_table {Δ : BoundCtx (Ty α) n} {A : Ty α} :
    ∀ (k : Nat) {t u : Tm Empty Φ (n + k)},
    HasType Φ Γ₀ (boolCtx Δ k) t A → HasType Φ Γ₀ (boolCtx Δ k) u A →
    (∀ σ : Fin k → Bool, AbortEquiv pe Γ₀ Δ (t.bsubst (litSubst σ)) (u.bsubst (litSubst σ)) A) →
      AbortEquiv pe Γ₀ (boolCtx Δ k) t u A
  | 0, t, u, _, _, h => by
    have := h Fin.elim0
    rwa [show (litSubst (n := n) (Φ := Φ) (k := 0) Fin.elim0) = Tm.bv from rfl, Tm.bsubst_id,
      Tm.bsubst_id] at this
  | k + 1, t, u, dt, du, h => by
    apply bool_ext dt du
    intro b
    apply truth_table k (dt.instantiate (lit_typed b)) (du.instantiate (lit_typed b))
    intro σ
    have step : ∀ w : Tm Empty Φ (n + k + 1),
        (Tm.instantiate w (lit b)).bsubst (litSubst σ) = w.bsubst (litSubst (Fin.cons b σ)) := by
      intro w
      rw [Tm.instantiate, Tm.bsubst_comp]
      apply Tm.bsubst_congr
      intro i
      refine Fin.cases ?_ (fun j => rfl) i
      exact lit_bsubst b _
    rw [step, step]
    exact h (Fin.cons b σ)

/-- A case on a literal reduces to the selected branch. -/
theorem case_lit {Δ : BoundCtx (Ty α) n} {A : Ty α} (b : Bool) {X Y : Tm Empty Φ n}
    (hX : HasType Φ Γ₀ Δ X A) (hY : HasType Φ Γ₀ Δ Y A) :
    Equiv pe Γ₀ Δ (.case (lit b) X.lift Y.lift) (if b then X else Y) A := by
  have hX' : HasType Φ Γ₀ (Δ.snoc .unit) X.lift A := hX.lift
  have hY' : HasType Φ Γ₀ (Δ.snoc .unit) Y.lift A := hY.lift
  cases b
  · have beta := Equiv.letBeta (pureEff := pe) .unit (HasType.unit (β := Δ)) hY'
    rw [open_lift] at beta
    exact (Equiv.caseBetaR .unit hX' hY').trans beta
  · have beta := Equiv.letBeta (pureEff := pe) .unit (HasType.unit (β := Δ)) hX'
    rw [open_lift] at beta
    exact (Equiv.caseBetaL .unit hX' hY').trans beta

/-- Under a literal assignment, the body evaluates to the selected leaf. -/
theorem body_select {Δ : BoundCtx (Ty α) n} {A : Ty α} {k : Nat} (σ : Fin k → Bool) :
    (T : QTree k (Tm Empty Φ n)) → T.Typed Δ A →
      Equiv pe Γ₀ Δ (T.body.bsubst (litSubst σ)) (T.select σ) A
  | .leaf t, h => by
    change Equiv pe Γ₀ Δ ((liftK k t).bsubst (litSubst σ)) t A
    rw [liftK_bsubst t _ (litSubst_skip σ)]
    exact .refl h
  | .node i l r, h => by
    have hl := body_select σ l h.1
    have hr := body_select σ r h.2
    change Equiv pe Γ₀ Δ (.case ((Tm.bv (keySlot i)).bsubst (litSubst σ))
      (l.body.lift.bsubst (Tm.upSub (litSubst σ))) (r.body.lift.bsubst (Tm.upSub (litSubst σ))))
      (if σ i then l.select σ else r.select σ) A
    rw [Tm.bsubst_lift, Tm.bsubst_lift, Tm.bsubst_bv, litSubst_keySlot]
    refine (Equiv.case (.refl (lit_typed (σ i))) (Equiv.lift hl) (Equiv.lift hr)).trans ?_
    have := case_lit (pe := pe) (σ i) hl.hasType.2 hr.hasType.2
    exact this

/-- Raw query trees whose selected leaves agree under every assignment are
natively equal. -/
theorem tree_reflect {Δ : BoundCtx (Ty α) n} {A : Ty α} {k : Nat} {qs : Fin k → Tm Empty Φ n}
    (hq : ∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) (hp : ∀ i, Pure pe (qs i))
    {T U : QTree k (Tm Empty Φ n)} (hT : T.Typed Δ A) (hU : U.Typed Δ A)
    (h : ∀ σ : Fin k → Bool, AbortEquiv pe Γ₀ Δ (T.select σ) (U.select σ) A) :
    AbortEquiv pe Γ₀ Δ (T.raw qs) (U.raw qs) A := by
  have bodies := truth_table k (body_typed T hT) (body_typed U hU) (fun σ =>
    (Refinement.equiv (body_select σ T hT)).trans ((h σ).trans
      (LocallyNameless.AbortEquiv.symm (.equiv (body_select σ U hU)))))
  rw [raw_eq, raw_eq]
  exact abortEquiv_bsubst bodies (querySubst_pure_typed hq hp)

section Equations

variable {Δ : BoundCtx (Ty α) n} {A : Ty α}

/-- Two pure Boolean queries commute. -/
theorem query_interchange {qs : Fin 2 → Tm Empty Φ n}
    (hq : ∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) (hp : ∀ i, Pure pe (qs i))
    {a b c d : Tm Empty Φ n} (ha : HasType Φ Γ₀ Δ a A) (hb : HasType Φ Γ₀ Δ b A)
    (hc : HasType Φ Γ₀ Δ c A) (hd : HasType Φ Γ₀ Δ d A) :
    AbortEquiv pe Γ₀ Δ
      ((QTree.node 0 (.node 1 (.leaf a) (.leaf b)) (.node 1 (.leaf c) (.leaf d))).raw qs)
      ((QTree.node 1 (.node 0 (.leaf a) (.leaf c)) (.node 0 (.leaf b) (.leaf d))).raw qs) A := by
  refine tree_reflect hq hp ⟨⟨ha, hb⟩, ⟨hc, hd⟩⟩ ⟨⟨ha, hc⟩, ⟨hb, hd⟩⟩ (fun σ => ?_)
  simp only [QTree.select]
  cases σ 0 <;> cases σ 1
  · exact Refinement.refl hd
  · exact Refinement.refl hc
  · exact Refinement.refl hb
  · exact Refinement.refl ha

/-- A pure Boolean query with equal branches is redundant. -/
theorem query_constant {qs : Fin 1 → Tm Empty Φ n}
    (hq : ∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) (hp : ∀ i, Pure pe (qs i))
    {a : Tm Empty Φ n} (ha : HasType Φ Γ₀ Δ a A) :
    AbortEquiv pe Γ₀ Δ ((QTree.node 0 (.leaf a) (.leaf a)).raw qs) ((QTree.leaf a).raw qs) A := by
  refine tree_reflect hq hp (k := 1) ⟨ha, ha⟩ ha (fun σ => ?_)
  simp only [QTree.select]
  cases σ 0 <;> exact Refinement.refl ha

/-- A pure Boolean query repeated inside its own branch is specialized. -/
theorem query_repeat {qs : Fin 1 → Tm Empty Φ n}
    (hq : ∀ i, HasType Φ Γ₀ Δ (qs i) boolTy) (hp : ∀ i, Pure pe (qs i))
    {a b c : Tm Empty Φ n} (ha : HasType Φ Γ₀ Δ a A) (hb : HasType Φ Γ₀ Δ b A)
    (hc : HasType Φ Γ₀ Δ c A) :
    AbortEquiv pe Γ₀ Δ ((QTree.node 0 (.node 0 (.leaf a) (.leaf b)) (.leaf c)).raw qs)
      ((QTree.node 0 (.leaf a) (.leaf c)).raw qs) A := by
  refine tree_reflect hq hp ⟨⟨ha, hb⟩, hc⟩ ⟨ha, hc⟩ (fun σ => ?_)
  simp only [QTree.select]
  cases σ 0
  · exact Refinement.refl hc
  · exact Refinement.refl ha

end Equations

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.BoolProofs
