module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlTree
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreeRepeat

/-! # Leaf repeats across requests

This is `TreeRepeatProofs` for control trees. The leaf-level machinery
(`knownSubst`, `holeSubst`, `subK`, `leaf_norm`) is reused unchanged; only
the tree traversals gain a request case.

At a request `r ← g(a)` the known-key list is weakened across the reply
binder (`liftK`) and nothing is added. The request stays in place: it is not
pinned, erased, commuted or duplicated. In the hole form its argument is
renamed with the rest of the context.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlLeavesProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm TypedSubst)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open TreeRepeatProofs

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Terms

/-- Leaves in substitution form, reading known keys as their values. -/
@[expose] noncomputable def termR : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → T.Fill C → List (Query Φ Γ × Tm Empty Φ n) → Tm Empty Φ n
  | _, _, .leaf, _, F, Kn => F.body.bsubst (knownSubst Kn F.q)
  | _, _, .node f arg (A := A) (B := B) _ l r, _, F, Kn =>
      .case (.op f arg.term) (termR l F.1 (liftK A Kn)) (termR r F.2 (liftK B Kn))
  | _, _, .req g a t, _, F, Kn =>
      .let₁ (.op g a.term) (termR t F (liftK (instrTrg (τ := Ty α) g) Kn))
  | _, _, .pair g a (A := A) (B := B) _ t, _, F, Kn =>
      .let₂ (.op g a.term) (termR t F (liftK B (liftK A Kn)))
  | _, _, .sum g a (A := A) (B := B) _ l r, _, F, Kn =>
      .case (.op g a.term) (termR l F.1 (liftK A Kn)) (termR r F.2 (liftK B Kn))

/-- The same over a context with a hole for `kq`. -/
@[expose] noncomputable def termH : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → T.Fill C → {m : Nat} → {Γ' : BoundCtx (Ty α) m} → BoundCtx.Renaming Γ Γ' →
    Fin m → List (Query Φ Γ × Tm Empty Φ n) → Query Φ Γ → Tm Empty Φ m
  | _, _, .leaf, _, F, _, _, W, h, Kn, kq => F.body.bsubst (holeSubst W h Kn kq F.q)
  | _, Γ, .node f arg (A := A) (B := B) _ l r, _, F, _, _, W, h, Kn, kq =>
      .case (.op f ((arg.rename W).term))
        (termH l F.1 (W.up A) h.succ (liftK A Kn) (kq.rename (BoundCtx.Renaming.succ Γ A)))
        (termH r F.2 (W.up B) h.succ (liftK B Kn) (kq.rename (BoundCtx.Renaming.succ Γ B)))
  | _, Γ, .req g a t, _, F, _, _, W, h, Kn, kq =>
      .let₁ (.op g ((a.rename W).term))
        (termH t F (W.up _) h.succ (liftK (instrTrg (τ := Ty α) g) Kn)
          (kq.rename (BoundCtx.Renaming.succ Γ _)))
  | _, Γ, .pair g a (A := A) (B := B) _ t, _, F, _, _, W, h, Kn, kq =>
      .let₂ (.op g ((a.rename W).term))
        (termH t F ((W.up A).up B) h.succ.succ (liftK B (liftK A Kn))
          ((kq.rename (BoundCtx.Renaming.succ Γ A)).rename (BoundCtx.Renaming.succ (Γ.snoc A) B)))
  | _, Γ, .sum g a (A := A) (B := B) _ l r, _, F, _, _, W, h, Kn, kq =>
      .case (.op g ((a.rename W).term))
        (termH l F.1 (W.up A) h.succ (liftK A Kn) (kq.rename (BoundCtx.Renaming.succ Γ A)))
        (termH r F.2 (W.up B) h.succ (liftK B Kn) (kq.rename (BoundCtx.Renaming.succ Γ B)))

/-- Every ancestor case key known as its payload injection. -/
@[expose] noncomputable def termN : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → T.Fill C → List (Query Φ Γ × Tm Empty Φ n) → Tm Empty Φ n
  | _, _, .leaf, _, F, Kn => F.body.bsubst (knownSubst Kn F.q)
  | _, _, .node f arg (A := A) (B := B) _ l r, _, F, Kn =>
      .case (.op f arg.term)
        (termN l F.1 (liftK A Kn ++ [(branchKey f arg A, .inl (.bv 0))]))
        (termN r F.2 (liftK B Kn ++ [(branchKey f arg B, .inr (.bv 0))]))
  | _, _, .req g a t, _, F, Kn =>
      .let₁ (.op g a.term) (termN t F (liftK (instrTrg (τ := Ty α) g) Kn))
  | _, _, .pair g a (A := A) (B := B) _ t, _, F, Kn =>
      .let₂ (.op g a.term) (termN t F (liftK B (liftK A Kn)))
  | _, _, .sum g a (A := A) (B := B) _ l r, _, F, Kn =>
      .case (.op g a.term) (termN l F.1 (liftK A Kn)) (termN r F.2 (liftK B Kn))

omit [HasEff Φ ε] in
theorem termH_bsubst : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {m : Nat} → {Γ' : BoundCtx (Ty α) m} → (W : BoundCtx.Renaming Γ Γ') →
    (h : Fin m) → (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (kq : Query Φ Γ) →
    (τ : Fin m → Tm Empty Φ n) → (∀ i, τ (W.toFun i) = .bv i) →
      (termH T F W h Kn kq).bsubst τ = termR T F (Kn ++ [(kq, τ h)])
  | _, _, .leaf, _, F, _, _, W, h, Kn, kq, τ, hτ => by
    change (F.body.bsubst (holeSubst W h Kn kq F.q)).bsubst τ = _
    rw [Tm.bsubst_comp]
    exact Tm.bsubst_congr (fun j => holeSubst_bsubst W h Kn kq τ hτ F.q j) _
  | _, Γ, .node f arg (A := A) (B := B) _ l r, _, F, _, _, W, h, Kn, kq, τ, hτ => by
    have up : ∀ X : Ty α, ∀ i, Tm.upSub τ ((W.up X).toFun i) = .bv i := fun X i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Tm.lift (τ (W.toFun i)) = _
        rw [hτ]
        rfl
    have harg : ((arg.rename W).term : Tm Empty Φ _).bsubst τ = arg.term := by
      rw [Symbol.rename_term, Tm.bsubst_rename]
      exact (Tm.bsubst_congr (fun i => hτ i) _).trans (Tm.bsubst_id _)
    change Tm.case (.op f (((arg.rename W).term : Tm Empty Φ _).bsubst τ))
      ((termH l F.1 (W.up A) h.succ (liftK A Kn) _).bsubst (Tm.upSub τ))
      ((termH r F.2 (W.up B) h.succ (liftK B Kn) _).bsubst (Tm.upSub τ)) = _
    rw [harg, termH_bsubst l F.1 (W.up A) h.succ (liftK A Kn) _ (Tm.upSub τ) (up A),
      termH_bsubst r F.2 (W.up B) h.succ (liftK B Kn) _ (Tm.upSub τ) (up B)]
    change _ = Tm.case _ (termR l F.1 (liftK A (Kn ++ [(kq, τ h)])))
      (termR r F.2 (liftK B (Kn ++ [(kq, τ h)])))
    simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    rfl
  | _, Γ, .req g a t, _, F, _, _, W, h, Kn, kq, τ, hτ => by
    have up : ∀ i, Tm.upSub τ ((W.up (instrTrg (τ := Ty α) g)).toFun i) = .bv i := fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Tm.lift (τ (W.toFun i)) = _
        rw [hτ]
        rfl
    have harg : ((a.rename W).term : Tm Empty Φ _).bsubst τ = a.term := by
      rw [Symbol.rename_term, Tm.bsubst_rename]
      exact (Tm.bsubst_congr (fun i => hτ i) _).trans (Tm.bsubst_id _)
    change Tm.let₁ (.op g (((a.rename W).term : Tm Empty Φ _).bsubst τ))
      ((termH t F (W.up _) h.succ (liftK _ Kn) _).bsubst (Tm.upSub τ)) = _
    rw [harg, termH_bsubst t F (W.up _) h.succ (liftK _ Kn) _ (Tm.upSub τ) up]
    change _ = Tm.let₁ _ (termR t F (liftK _ (Kn ++ [(kq, τ h)])))
    simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    rfl
  | _, Γ, .pair g a (A := A) (B := B) _ t, _, F, _, _, W, h, Kn, kq, τ, hτ => by
    have up1 : ∀ i, Tm.upSub τ ((W.up A).toFun i) = .bv i := fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Tm.lift (τ (W.toFun i)) = _
        rw [hτ]
        rfl
    have up : ∀ i, Tm.upSub (Tm.upSub τ) (((W.up A).up B).toFun i) = .bv i := fun i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Tm.lift (Tm.upSub τ ((W.up A).toFun i)) = _
        rw [up1]
        rfl
    have harg : ((a.rename W).term : Tm Empty Φ _).bsubst τ = a.term := by
      rw [Symbol.rename_term, Tm.bsubst_rename]
      exact (Tm.bsubst_congr (fun i => hτ i) _).trans (Tm.bsubst_id _)
    change Tm.let₂ (.op g (((a.rename W).term : Tm Empty Φ _).bsubst τ))
      ((termH t F ((W.up A).up B) h.succ.succ (liftK B (liftK A Kn)) _).bsubst
        (Tm.upSub (Tm.upSub τ))) = _
    rw [harg, termH_bsubst t F ((W.up A).up B) h.succ.succ (liftK B (liftK A Kn)) _
      (Tm.upSub (Tm.upSub τ)) up]
    change _ = Tm.let₂ _ (termR t F (liftK B (liftK A (Kn ++ [(kq, τ h)]))))
    simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    rfl
  | _, Γ, .sum g a (A := A) (B := B) _ l r, _, F, _, _, W, h, Kn, kq, τ, hτ => by
    have up : ∀ X : Ty α, ∀ i, Tm.upSub τ ((W.up X).toFun i) = .bv i := fun X i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Tm.lift (τ (W.toFun i)) = _
        rw [hτ]
        rfl
    have harg : ((a.rename W).term : Tm Empty Φ _).bsubst τ = a.term := by
      rw [Symbol.rename_term, Tm.bsubst_rename]
      exact (Tm.bsubst_congr (fun i => hτ i) _).trans (Tm.bsubst_id _)
    change Tm.case (.op g (((a.rename W).term : Tm Empty Φ _).bsubst τ))
      ((termH l F.1 (W.up A) h.succ (liftK A Kn) _).bsubst (Tm.upSub τ))
      ((termH r F.2 (W.up B) h.succ (liftK B Kn) _).bsubst (Tm.upSub τ)) = _
    rw [harg, termH_bsubst l F.1 (W.up A) h.succ (liftK A Kn) _ (Tm.upSub τ) (up A),
      termH_bsubst r F.2 (W.up B) h.succ (liftK B Kn) _ (Tm.upSub τ) (up B)]
    change _ = Tm.case _ (termR l F.1 (liftK A (Kn ++ [(kq, τ h)])))
      (termR r F.2 (liftK B (Kn ++ [(kq, τ h)])))
    simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    rfl

omit [HasEff Φ ε] in
theorem termR_self : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → (Kn Ex : List (Query Φ Γ × Tm Empty Φ n)) →
    (∀ p ∈ Ex, p.2 = keyTerm p.1) → termR T F (Kn ++ Ex) = termR T F Kn
  | _, _, .leaf, _, F, Kn, Ex, hEx =>
    congrArg (Tm.bsubst · F.body) (funext (knownSubst_self Kn Ex hEx F.q))
  | _, _, .node f arg (A := A) (B := B) _ l r, _, F, Kn, Ex, hEx => by
    change Tm.case _ (termR l F.1 (liftK A (Kn ++ Ex))) (termR r F.2 (liftK B (Kn ++ Ex))) = _
    rw [show liftK A (Kn ++ Ex) = liftK A Kn ++ liftK A Ex from List.map_append ..,
      show liftK B (Kn ++ Ex) = liftK B Kn ++ liftK B Ex from List.map_append ..,
      termR_self l F.1 _ _ (liftK_self A Ex hEx), termR_self r F.2 _ _ (liftK_self B Ex hEx)]
    rfl
  | _, _, .req g a t, _, F, Kn, Ex, hEx => by
    change Tm.let₁ _ (termR t F (liftK _ (Kn ++ Ex))) = _
    rw [show liftK (instrTrg (τ := Ty α) g) (Kn ++ Ex) =
        liftK (instrTrg (τ := Ty α) g) Kn ++ liftK _ Ex from List.map_append ..,
      termR_self t F _ _ (liftK_self _ Ex hEx)]
    rfl
  | _, _, .pair g a (A := A) (B := B) _ t, _, F, Kn, Ex, hEx => by
    change Tm.let₂ _ (termR t F (liftK B (liftK A (Kn ++ Ex)))) = _
    rw [show liftK A (Kn ++ Ex) = liftK A Kn ++ liftK A Ex from List.map_append ..,
      show liftK B (liftK A Kn ++ liftK A Ex) = liftK B (liftK A Kn) ++ liftK B (liftK A Ex) from
        List.map_append ..,
      termR_self t F _ _ (liftK_self B _ (liftK_self A Ex hEx))]
    rfl
  | _, _, .sum g a (A := A) (B := B) _ l r, _, F, Kn, Ex, hEx => by
    change Tm.case _ (termR l F.1 (liftK A (Kn ++ Ex))) (termR r F.2 (liftK B (Kn ++ Ex))) = _
    rw [show liftK A (Kn ++ Ex) = liftK A Kn ++ liftK A Ex from List.map_append ..,
      show liftK B (Kn ++ Ex) = liftK B Kn ++ liftK B Ex from List.map_append ..,
      termR_self l F.1 _ _ (liftK_self A Ex hEx), termR_self r F.2 _ _ (liftK_self B Ex hEx)]
    rfl

end Terms

section Typing

omit [HasEff Φ ε] in
theorem reqTyped {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Γ (instrSrc (τ := Ty α) g)) :
    HasType Φ Γ₀ Γ (.op g a.term) (instrTrg (τ := Ty α) g) :=
  (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ Γ _ _).toHasType

omit [HasEff Φ ε] in
theorem pairTyped {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Γ (instrSrc (τ := Ty α) g))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) g = .product A B) :
    HasType Φ Γ₀ Γ (.op g a.term) (.product A B) :=
  (opDerivation htrg a.derivation).toHasType

omit [HasEff Φ ε] in
theorem termR_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn →
      HasType Φ Γ₀ Γ (termR T F Kn) C
  | _, _, .leaf, _, F, _, hK => F.deriv.toHasType.bsubst (knownSubst_typed hK F.q)
  | _, _, .node _ arg htrg l r, _, F, _, hK =>
    .case (opDerivation htrg arg.derivation).toHasType (termR_typed l F.1 (liftK_typed _ hK))
      (termR_typed r F.2 (liftK_typed _ hK))
  | _, _, .req g a t, _, F, _, hK => .let₁ (reqTyped g a) (termR_typed t F (liftK_typed _ hK))
  | _, _, .pair g a htrg t, _, F, _, hK =>
    .let₂ (pairTyped g a htrg) (termR_typed t F (liftK_typed _ (liftK_typed _ hK)))
  | _, _, .sum _ a htrg l r, _, F, _, hK =>
    .case (opDerivation htrg a.derivation).toHasType (termR_typed l F.1 (liftK_typed _ hK))
      (termR_typed r F.2 (liftK_typed _ hK))

omit [HasEff Φ ε] in
theorem termH_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {m : Nat} → {Γ' : BoundCtx (Ty α) m} → (W : BoundCtx.Renaming Γ Γ') →
    {h : Fin m} → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → {kq : Query Φ Γ} →
    Γ'.get h = instrTrg (τ := Ty α) kq.op → TypedK Kn → HasType Φ Γ₀ Γ' (termH T F W h Kn kq) C
  | _, _, .leaf, _, F, _, _, W, _, _, _, hh, hK =>
    F.deriv.toHasType.bsubst (holeSubst_typed W hh hK F.q)
  | _, _, .node _ arg htrg l r, _, F, _, _, W, _, _, _, hh, hK =>
    .case (opDerivation htrg (arg.rename W).derivation).toHasType
      (termH_typed l F.1 (W.up _) hh (liftK_typed _ hK))
      (termH_typed r F.2 (W.up _) hh (liftK_typed _ hK))
  | _, _, .req g a t, _, F, _, _, W, _, _, _, hh, hK =>
    .let₁ (reqTyped g (a.rename W)) (termH_typed t F (W.up _) hh (liftK_typed _ hK))
  | _, _, .pair g a htrg t, _, F, _, _, W, _, _, _, hh, hK =>
    .let₂ (pairTyped g (a.rename W) htrg)
      (termH_typed t F ((W.up _).up _) hh (liftK_typed _ (liftK_typed _ hK)))
  | _, _, .sum _ a htrg l r, _, F, _, _, W, _, _, _, hh, hK =>
    .case (opDerivation htrg (a.rename W).derivation).toHasType
      (termH_typed l F.1 (W.up _) hh (liftK_typed _ hK))
      (termH_typed r F.2 (W.up _) hh (liftK_typed _ hK))

omit [HasEff Φ ε] in
theorem termN_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn →
      HasType Φ Γ₀ Γ (termN T F Kn) C
  | _, _, .leaf, _, F, _, hK => F.deriv.toHasType.bsubst (knownSubst_typed hK F.q)
  | _, _, .node _ arg htrg l r, _, F, _, hK =>
    .case (opDerivation htrg arg.derivation).toHasType
      (termN_typed l F.1 (known_left_typed htrg arg hK))
      (termN_typed r F.2 (known_right_typed htrg arg hK))
  | _, _, .req g a t, _, F, _, hK => .let₁ (reqTyped g a) (termN_typed t F (liftK_typed _ hK))
  | _, _, .pair g a htrg t, _, F, _, hK =>
    .let₂ (pairTyped g a htrg) (termN_typed t F (liftK_typed _ (liftK_typed _ hK)))
  | _, _, .sum _ a htrg l r, _, F, _, hK =>
    .case (opDerivation htrg a.derivation).toHasType (termN_typed l F.1 (liftK_typed _ hK))
      (termN_typed r F.2 (liftK_typed _ hK))

end Typing

section Collapse

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

/-- **Left node collapse across requests.** -/
theorem node_left (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (l : ControlTree Φ (Γ.snoc A)) (F : l.Fill C)
    {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) {R : Tm Empty Φ (n + 1)}
    (tR : HasType Φ Γ₀ (Γ.snoc B) R C) :
    Equiv pe Γ₀ Γ (.case (.op f arg.term) (termR l F (liftK A Kn)) R)
      (.case (.op f arg.term) (termR l F (liftK A Kn ++ [(branchKey f arg A, .inl (.bv 0))])) R)
      C := by
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) :=
    (opDerivation htrg arg.derivation).toHasType
  have hself : termR l F (liftK A Kn) =
      termR l F (liftK A Kn ++ [(branchKey f arg A, (Tm.op f arg.term).rename Fin.succ)]) :=
    (termR_self l F _ _ (by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact (keyTerm_branchKey arg A).symm)).symm
  let W := BoundCtx.Renaming.succ (Γ.snoc A) (.coprod A B)
  have hz : ∀ z : Tm Empty Φ (n + 1),
      Tm.instantiate (termH l F W 0 (liftK A Kn) (branchKey f arg A)) z =
        termR l F (liftK A Kn ++ [(branchKey f arg A, z)]) := fun z =>
    termH_bsubst l F W 0 (liftK A Kn) (branchKey f arg A)
      (Fin.cases (motive := fun _ => Tm Empty Φ (n + 1)) z Tm.bv) (fun _ => rfl)
  have tS := termH_typed l F W (h := 0) (kq := branchKey f arg A) htrg.symm (liftK_typed A hK)
  rw [hself, ← hz, ← hz]
  exact AdaptiveMixedProofs.collapse_hole_left pe' te tS tR

/-- **Right node collapse across requests.** -/
theorem node_right (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (r : ControlTree Φ (Γ.snoc B)) (F : r.Fill C)
    {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) {L : Tm Empty Φ (n + 1)}
    (tL : HasType Φ Γ₀ (Γ.snoc A) L C) :
    Equiv pe Γ₀ Γ (.case (.op f arg.term) L (termR r F (liftK B Kn)))
      (.case (.op f arg.term) L (termR r F (liftK B Kn ++ [(branchKey f arg B, .inr (.bv 0))])))
      C := by
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) :=
    (opDerivation htrg arg.derivation).toHasType
  have hself : termR r F (liftK B Kn) =
      termR r F (liftK B Kn ++ [(branchKey f arg B, (Tm.op f arg.term).rename Fin.succ)]) :=
    (termR_self r F _ _ (by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact (keyTerm_branchKey arg B).symm)).symm
  let W := BoundCtx.Renaming.succ (Γ.snoc B) (.coprod A B)
  have hz : ∀ z : Tm Empty Φ (n + 1),
      Tm.instantiate (termH r F W 0 (liftK B Kn) (branchKey f arg B)) z =
        termR r F (liftK B Kn ++ [(branchKey f arg B, z)]) := fun z =>
    termH_bsubst r F W 0 (liftK B Kn) (branchKey f arg B)
      (Fin.cases (motive := fun _ => Tm Empty Φ (n + 1)) z Tm.bv) (fun _ => rfl)
  have tS := termH_typed r F W (h := 0) (kq := branchKey f arg B) htrg.symm (liftK_typed B hK)
  rw [hself, ← hz, ← hz]
  exact AdaptiveMixedProofs.collapse_hole_right pe' te tL tS

/-- **Whole-tree leaf normalization across requests.** -/
theorem termR_termN : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn → T.OpsOK pe →
      Equiv pe Γ₀ Γ (termR T F Kn) (termN T F Kn) C
  | _, _, .leaf, _, F, _, hK, _ => .refl (termR_typed .leaf F hK)
  | _, _, .node f arg htrg l r, _, F, Kn, hK, hP => by
    obtain ⟨hf, hl, hr⟩ := hP
    have kl := known_left_typed htrg arg hK
    have kr := known_right_typed htrg arg hK
    have te : HasType Φ Γ₀ _ (.op f arg.term) _ := (opDerivation htrg arg.derivation).toHasType
    exact ((node_left hf htrg arg l F.1 hK (termR_typed r F.2 (liftK_typed _ hK))).trans
      (node_right hf htrg arg r F.2 hK (termR_typed l F.1 kl))).trans
      (Equiv.case (.refl te) (termR_termN l F.1 kl hl) (termR_termN r F.2 kr hr))
  | _, _, .req g a t, _, F, _, hK, hP =>
    Equiv.let₁ (.refl (reqTyped g a)) (termR_termN t F (liftK_typed _ hK) hP.2)
  | _, _, .pair g a htrg t, _, F, _, hK, hP =>
    Equiv.let₂ (.refl (pairTyped g a htrg))
      (termR_termN t F (liftK_typed _ (liftK_typed _ hK)) hP.2)
  | _, _, .sum _ a htrg l r, _, F, _, hK, hP =>
    Equiv.case (.refl (opDerivation htrg a.derivation).toHasType)
      (termR_termN l F.1 (liftK_typed _ hK) hP.2.1) (termR_termN r F.2 (liftK_typed _ hK) hP.2.2)

end Collapse

section Tree

/-- **Tree normalization across requests.** -/
theorem tree_norm : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → (P : TreePath Φ Γ) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} →
    Kn.map Prod.fst = P.keys → TypedK Kn → (∀ p ∈ Kn, ProdCalls (α := α) pe p.2) →
    T.LeafOK pe F → ∃ F' : T.Fill C, Equiv pe Γ₀ Γ (termN T F Kn) (T.term F') C ∧ T.FillOK pe P F'
  | _, _, .leaf, _, F, P, Kn, hkeys, hK, hP, hF => by
    obtain ⟨F', E, hq, hb⟩ := leaf_norm F hK hP hF.1 hF.2
    refine ⟨F', E, fun i => ?_, hb⟩
    obtain ⟨hn, hpure⟩ := hq i
    exact ⟨hkeys ▸ hn, hpure⟩
  | _, Γ, .node f arg (A := A) (B := B) htrg l r, _, F, P, Kn, hkeys, hK, hP, hF => by
    have kl : (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ (_ + 1)))]).map
        Prod.fst = (P.left f arg htrg).keys := by
      rw [List.map_append, liftK_keys, hkeys]
      rfl
    have kr : (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ (_ + 1)))]).map
        Prod.fst = (P.right f arg htrg).keys := by
      rw [List.map_append, liftK_keys, hkeys]
      rfl
    have pl : ∀ p ∈ liftK A Kn ++ [(branchKey f arg A, .inl (.bv 0))],
        ProdCalls (α := α) pe p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact liftK_prodCalls A hP p hp
      · rw [List.mem_singleton] at hp
        subst hp
        trivial
    have pr : ∀ p ∈ liftK B Kn ++ [(branchKey f arg B, .inr (.bv 0))],
        ProdCalls (α := α) pe p.2 := by
      intro p hp
      rcases List.mem_append.mp hp with hp | hp
      · exact liftK_prodCalls B hP p hp
      · rw [List.mem_singleton] at hp
        subst hp
        trivial
    obtain ⟨Fl, El, hl⟩ := tree_norm l F.1 (P.left f arg htrg) kl (known_left_typed htrg arg hK) pl
      hF.1
    obtain ⟨Fr, Er, hr⟩ := tree_norm r F.2 (P.right f arg htrg) kr (known_right_typed htrg arg hK)
      pr hF.2
    exact ⟨(Fl, Fr), Equiv.case (.refl (opDerivation htrg arg.derivation).toHasType) El Er, hl, hr⟩
  | _, _, .req g a t, _, F, P, Kn, hkeys, hK, hP, hF => by
    have kt : (liftK (instrTrg (τ := Ty α) g) Kn).map Prod.fst = (P.req _).keys := by
      rw [liftK_keys, hkeys]
      rfl
    obtain ⟨Ft, Et, ht⟩ := tree_norm t F (P.req _) kt (liftK_typed _ hK) (liftK_prodCalls _ hP) hF
    exact ⟨Ft, Equiv.let₁ (.refl (reqTyped g a)) Et, ht⟩
  | _, _, .pair g a (A := A) (B := B) htrg t, _, F, P, Kn, hkeys, hK, hP, hF => by
    have kt : (liftK B (liftK A Kn)).map Prod.fst = ((P.req A).req B).keys := by
      rw [liftK_keys, liftK_keys, hkeys]
      rfl
    obtain ⟨Ft, Et, ht⟩ := tree_norm t F ((P.req A).req B) kt (liftK_typed _ (liftK_typed _ hK))
      (liftK_prodCalls _ (liftK_prodCalls _ hP)) hF
    exact ⟨Ft, Equiv.let₂ (.refl (pairTyped g a htrg)) Et, ht⟩
  | _, _, .sum g a (A := A) (B := B) htrg l r, _, F, P, Kn, hkeys, hK, hP, hF => by
    have kl : (liftK A Kn).map Prod.fst = (P.req A).keys := by
      rw [liftK_keys, hkeys]
      rfl
    have kr : (liftK B Kn).map Prod.fst = (P.req B).keys := by
      rw [liftK_keys, hkeys]
      rfl
    obtain ⟨Fl, El, hl⟩ := tree_norm l F.1 (P.req A) kl (liftK_typed _ hK) (liftK_prodCalls _ hP) hF.1
    obtain ⟨Fr, Er, hr⟩ := tree_norm r F.2 (P.req B) kr (liftK_typed _ hK) (liftK_prodCalls _ hP) hF.2
    exact ⟨(Fl, Fr), Equiv.case (.refl (opDerivation htrg a.derivation).toHasType) El Er, hl, hr⟩

/-- Leaves in substitution form. -/
theorem term_termR : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → T.LeafOK pe F → Equiv pe Γ₀ Γ (T.term F) (termR T F []) C
  | _, _, .leaf, _, F, hF => by
    have E := QueryReplayProofs.bind_beta F.q (fun i => (hF.1 i).1) F.deriv.toHasType
    change Equiv pe Γ₀ _ _ (F.body.bsubst (knownSubst [] F.q)) _
    rw [Tm.bsubst_congr (knownSubst_nil F.q) F.body]
    exact E
  | _, _, .node _ arg htrg l r, _, F, hF =>
    Equiv.case (.refl (opDerivation htrg arg.derivation).toHasType) (term_termR l F.1 hF.1)
      (term_termR r F.2 hF.2)
  | _, _, .req g a t, _, F, hF => Equiv.let₁ (.refl (reqTyped g a)) (term_termR t F hF)
  | _, _, .pair g a htrg t, _, F, hF => Equiv.let₂ (.refl (pairTyped g a htrg)) (term_termR t F hF)
  | _, _, .sum _ a htrg l r, _, F, hF =>
    Equiv.case (.refl (opDerivation htrg a.derivation).toHasType) (term_termR l F.1 hF.1)
      (term_termR r F.2 hF.2)

theorem opsOK_of_keysOK : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (P : TreePath Φ Γ) →
    (T : ControlTree Φ Γ) → T.KeysOK pe P → T.OpsOK pe
  | _, _, _, .leaf, _ => trivial
  | _, _, _, .node _ _ _ l r, hk => ⟨hk.1, opsOK_of_keysOK _ l hk.2.2.1, opsOK_of_keysOK _ r hk.2.2.2⟩
  | _, _, _, .req _ _ t, hk => ⟨hk.1, opsOK_of_keysOK _ t hk.2⟩
  | _, _, _, .pair _ _ _ t, hk => ⟨hk.1, opsOK_of_keysOK _ t hk.2⟩
  | _, _, _, .sum _ _ _ l r, hk => ⟨hk.1, opsOK_of_keysOK _ l hk.2.1, opsOK_of_keysOK _ r hk.2.2⟩

/-- **Leaf normalization across requests.** -/
theorem tree_normalize {n : Nat} {Δ : BoundCtx (Ty α) n} (T : ControlTree Φ Δ) {C : Ty α}
    (F : T.Fill C) (hk : T.KeysOK pe .root) (hF : T.LeafOK pe F) :
    ∃ F' : T.Fill C, Equiv pe Γ₀ Δ (T.term F) (T.term F') C ∧ T.FillOK pe .root F' := by
  obtain ⟨F', E, hF'⟩ := tree_norm T F .root (Kn := []) rfl (fun _ h => by cases h)
    (fun _ h => by cases h) hF
  exact ⟨F', ((term_termR T F hF).trans (termR_termN T F (fun _ h => by cases h)
    (opsOK_of_keysOK _ T hk))).trans E, hF'⟩

/-- **Completeness with leaf repeats across requests.** -/
theorem tree_repeats_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (T : ControlTree Φ Δ) {C : Ty α} (F F' : T.Fill C) (hk : T.KeysOK pe .root)
    (hF : T.LeafOK pe F) (hF' : T.LeafOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨G, E, hG⟩ := tree_normalize T F hk hF
  obtain ⟨G', E', hG'⟩ := tree_normalize T F' hk hF'
  have valid : ValidAt pe (T.derivation G) (T.derivation G') :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv _ (T.derivation F) (.equiv E.symm)) h)
      (validAt_of_abortEquiv _ _ (.equiv E'))
  have core := (ControlTreeProofs.ctl_iff hps T G G' hk hG hG').mpr valid
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

end Tree

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlLeavesProofs
