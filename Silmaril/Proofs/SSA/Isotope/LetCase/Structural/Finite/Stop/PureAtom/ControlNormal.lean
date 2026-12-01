module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal.Leaves
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TreePrune

/-! # Pruning repeated case nodes across requests

This is `TreePruneProofs` for control trees. The leaf- and key-level parts
(`upR`, `bind_rename`, `scrut`, `asInj`, `contract`, `ShapeK`) are reused
unchanged; the traversals gain a request case.

- A request `r ← g(a)` is kept in place. Known keys are weakened across its
  reply binder; nothing is pinned, erased, commuted or duplicated.
- Renaming a request renames its argument and continues under the reply
  binder (`treeRename`). So when a repeated case is contracted, every request
  below it reads its argument through the same contraction (`term_rename`).
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormalProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm TypedSubst)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open TreeRepeatProofs
open TreePruneProofs (upR leafRename bind_rename scrut lookupK_shadow scrut_typed
  leaf_typed ShapeK asInj contract shape_left shape_right asInj_known instantiate_contract)
open ControlLeavesProofs (reqTyped pairTyped)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Rename

/-- A control tree read over a renamed context. -/
@[expose] def treeRename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    ControlTree Φ Γ → BoundCtx.Renaming Γ Γ' → ControlTree Φ Γ'
  | _, _, _, _, .leaf, _ => .leaf
  | _, _, _, _, .node f arg (A := A) (B := B) htrg l r, W =>
      .node f (arg.rename W) htrg (treeRename l (W.up A)) (treeRename r (W.up B))
  | _, _, _, _, .req g a t, W => .req g (a.rename W) (treeRename t (W.up _))
  | _, _, _, _, .pair g a (A := A) (B := B) htrg t, W =>
      .pair g (a.rename W) htrg (treeRename t ((W.up A).up B))
  | _, _, _, _, .sum g a (A := A) (B := B) htrg l r, W =>
      .sum g (a.rename W) htrg (treeRename l (W.up A)) (treeRename r (W.up B))

/-- A fill read over a renamed context. -/
@[expose] noncomputable def fillRename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Γ' : BoundCtx (Ty α) m} → (T : ControlTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → {C : Ty α} →
    T.Fill C → (treeRename T W).Fill C
  | _, _, _, _, .leaf, W, _, F => leafRename W F
  | _, _, _, _, .node _ _ (A := A) (B := B) _ l r, W, _, F =>
      (fillRename l (W.up A) F.1, fillRename r (W.up B) F.2)
  | _, _, _, _, .req _ _ t, W, _, F => fillRename t (W.up _) F
  | _, _, _, _, .pair _ _ (A := A) (B := B) _ t, W, _, F => fillRename t ((W.up A).up B) F
  | _, _, _, _, .sum _ _ (A := A) (B := B) _ l r, W, _, F =>
      (fillRename l (W.up A) F.1, fillRename r (W.up B) F.2)

/-- The number of case nodes. -/
@[expose] def size : {n : Nat} → {Γ : BoundCtx (Ty α) n} → ControlTree Φ Γ → Nat
  | _, _, .leaf => 0
  | _, _, .node _ _ _ l r => size l + size r + 1
  | _, _, .req _ _ t => size t
  | _, _, .pair _ _ _ t => size t
  | _, _, .sum _ _ _ l r => size l + size r + 1

omit [HasEff Φ ε] in
theorem term_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → {C : Ty α} → (F : T.Fill C) →
      (treeRename T W).term (fillRename T W F) = (T.term F).rename W.toFun
  | _, _, _, _, .leaf, W, _, F => (bind_rename W F.q F.body).symm
  | _, _, _, _, .node f arg (A := A) (B := B) _ l r, W, _, F => by
    change Tm.case (.op f ((arg.rename W).term)) ((treeRename l (W.up A)).term (fillRename l _ F.1))
      ((treeRename r (W.up B)).term (fillRename r _ F.2)) = Tm.case (.op f (arg.term.rename W.toFun))
        ((l.term F.1).rename (W.up A).toFun) ((r.term F.2).rename (W.up B).toFun)
    rw [Symbol.rename_term, term_rename l, term_rename r]
  | _, _, _, _, .req g a t, W, _, F => by
    change Tm.let₁ (.op g ((a.rename W).term))
        ((treeRename t (W.up (instrTrg (τ := Ty α) g))).term (fillRename t _ F)) =
      Tm.let₁ (.op g (a.term.rename W.toFun))
        ((t.term F).rename (W.up (instrTrg (τ := Ty α) g)).toFun)
    rw [Symbol.rename_term, term_rename t]
  | _, _, _, _, .pair g a (A := A) (B := B) _ t, W, _, F => by
    change Tm.let₂ (.op g ((a.rename W).term))
        ((treeRename t ((W.up A).up B)).term (fillRename t _ F)) =
      Tm.let₂ (.op g (a.term.rename W.toFun)) ((t.term F).rename ((W.up A).up B).toFun)
    rw [Symbol.rename_term, term_rename t]
  | _, _, _, _, .sum g a (A := A) (B := B) _ l r, W, _, F => by
    change Tm.case (.op g ((a.rename W).term)) ((treeRename l (W.up A)).term (fillRename l _ F.1))
      ((treeRename r (W.up B)).term (fillRename r _ F.2)) = Tm.case (.op g (a.term.rename W.toFun))
        ((l.term F.1).rename (W.up A).toFun) ((r.term F.2).rename (W.up B).toFun)
    rw [Symbol.rename_term, term_rename l, term_rename r]

theorem opsOK_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → T.OpsOK pe → (treeRename T W).OpsOK pe
  | _, _, _, _, .leaf, _, _ => trivial
  | _, _, _, _, .node _ _ _ l r, _, h => ⟨h.1, opsOK_rename l _ h.2.1, opsOK_rename r _ h.2.2⟩
  | _, _, _, _, .req _ _ t, _, h => ⟨h.1, opsOK_rename t _ h.2⟩
  | _, _, _, _, .pair _ _ _ t, _, h => ⟨h.1, opsOK_rename t _ h.2⟩
  | _, _, _, _, .sum _ _ _ l r, _, h => ⟨h.1, opsOK_rename l _ h.2.1, opsOK_rename r _ h.2.2⟩

theorem leafOK_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → {C : Ty α} → (F : T.Fill C) →
      T.LeafOK pe F → (treeRename T W).LeafOK pe (fillRename T W F)
  | _, _, _, _, .leaf, _, _, _, h => ⟨h.1, QueryReplayProofs.prodCalls_rename _ h.2⟩
  | _, _, _, _, .node _ _ _ l r, _, _, F, h =>
    ⟨leafOK_rename l _ F.1 h.1, leafOK_rename r _ F.2 h.2⟩
  | _, _, _, _, .req _ _ t, _, _, F, h => leafOK_rename t _ F h
  | _, _, _, _, .pair _ _ _ t, _, _, F, h => leafOK_rename t _ F h
  | _, _, _, _, .sum _ _ _ l r, _, _, F, h =>
    ⟨leafOK_rename l _ F.1 h.1, leafOK_rename r _ F.2 h.2⟩

omit [HasEff Φ ε] in
theorem size_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → size (treeRename T W) = size T
  | _, _, _, _, .leaf, _ => rfl
  | _, _, _, _, .node _ _ _ l r, _ => by
    simp only [treeRename, size, size_rename l, size_rename r]
  | _, _, _, _, .req _ _ t, _ => by
    simp only [treeRename, size, size_rename t]
  | _, _, _, _, .pair _ _ _ t, _ => by
    simp only [treeRename, size, size_rename t]
  | _, _, _, _, .sum _ _ _ l r, _ => by
    simp only [treeRename, size, size_rename l, size_rename r]

end Rename

section Read

/-- Case scrutinees read through known keys; requests and leaves unchanged. -/
@[expose] noncomputable def termP : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → T.Fill C → List (Query Φ Γ × Tm Empty Φ n) → Tm Empty Φ n
  | _, _, .leaf, _, F, _ => bindQueries F.q F.body
  | _, _, .node f arg (A := A) (B := B) _ l r, _, F, Kn =>
      .case (scrut Kn ⟨f, arg⟩) (termP l F.1 (liftK A Kn)) (termP r F.2 (liftK B Kn))
  | _, _, .req g a t, _, F, Kn =>
      .let₁ (.op g a.term) (termP t F (liftK (instrTrg (τ := Ty α) g) Kn))
  | _, _, .pair g a (A := A) (B := B) _ t, _, F, Kn =>
      .let₂ (.op g a.term) (termP t F (liftK B (liftK A Kn)))
  | _, _, .sum g a (A := A) (B := B) _ l r, _, F, Kn =>
      .case (.op g a.term) (termP l F.1 (liftK A Kn)) (termP r F.2 (liftK B Kn))

/-- The same with every ancestor case key known as its payload injection. -/
@[expose] noncomputable def termQ : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → T.Fill C → List (Query Φ Γ × Tm Empty Φ n) → Tm Empty Φ n
  | _, _, .leaf, _, F, _ => bindQueries F.q F.body
  | _, _, .node f arg (A := A) (B := B) _ l r, _, F, Kn =>
      .case (scrut Kn ⟨f, arg⟩)
        (termQ l F.1 (liftK A Kn ++ [(branchKey f arg A, .inl (.bv 0))]))
        (termQ r F.2 (liftK B Kn ++ [(branchKey f arg B, .inr (.bv 0))]))
  | _, _, .req g a t, _, F, Kn =>
      .let₁ (.op g a.term) (termQ t F (liftK (instrTrg (τ := Ty α) g) Kn))
  | _, _, .pair g a (A := A) (B := B) _ t, _, F, Kn =>
      .let₂ (.op g a.term) (termQ t F (liftK B (liftK A Kn)))
  | _, _, .sum g a (A := A) (B := B) _ l r, _, F, Kn =>
      .case (.op g a.term) (termQ l F.1 (liftK A Kn)) (termQ r F.2 (liftK B Kn))

/-- The hole form: scrutinees equal to `kq` read the hole `h`. -/
@[expose] noncomputable def termHP : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → T.Fill C → {m : Nat} → {Γ' : BoundCtx (Ty α) m} → BoundCtx.Renaming Γ Γ' →
    Fin m → List (Query Φ Γ × Tm Empty Φ n) → Query Φ Γ → Tm Empty Φ m
  | _, _, .leaf, _, F, _, _, W, _, _, _ => (bindQueries F.q F.body).rename W.toFun
  | _, Γ, .node f arg (A := A) (B := B) _ l r, _, F, _, _, W, h, Kn, kq =>
      .case (holeSubst W h Kn kq (fun _ : Fin 1 => (⟨f, arg⟩ : Query Φ Γ)) 0)
        (termHP l F.1 (W.up A) h.succ (liftK A Kn) (kq.rename (BoundCtx.Renaming.succ Γ A)))
        (termHP r F.2 (W.up B) h.succ (liftK B Kn) (kq.rename (BoundCtx.Renaming.succ Γ B)))
  | _, Γ, .req g a t, _, F, _, _, W, h, Kn, kq =>
      .let₁ (.op g ((a.rename W).term))
        (termHP t F (W.up _) h.succ (liftK (instrTrg (τ := Ty α) g) Kn)
          (kq.rename (BoundCtx.Renaming.succ Γ _)))
  | _, Γ, .pair g a (A := A) (B := B) _ t, _, F, _, _, W, h, Kn, kq =>
      .let₂ (.op g ((a.rename W).term))
        (termHP t F ((W.up A).up B) h.succ.succ (liftK B (liftK A Kn))
          ((kq.rename (BoundCtx.Renaming.succ Γ A)).rename (BoundCtx.Renaming.succ (Γ.snoc A) B)))
  | _, Γ, .sum g a (A := A) (B := B) _ l r, _, F, _, _, W, h, Kn, kq =>
      .case (.op g ((a.rename W).term))
        (termHP l F.1 (W.up A) h.succ (liftK A Kn) (kq.rename (BoundCtx.Renaming.succ Γ A)))
        (termHP r F.2 (W.up B) h.succ (liftK B Kn) (kq.rename (BoundCtx.Renaming.succ Γ B)))

omit [HasEff Φ ε] in
theorem termP_nil : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → termP T F [] = T.term F
  | _, _, .leaf, _, _ => rfl
  | _, _, .node f arg _ l r, _, F => by
    change Tm.case _ (termP l F.1 []) (termP r F.2 []) = _
    rw [termP_nil l, termP_nil r]
    rfl
  | _, _, .req g a t, _, F => by
    change Tm.let₁ _ (termP t F []) = _
    rw [termP_nil t]
    rfl
  | _, _, .pair g a _ t, _, F => by
    change Tm.let₂ _ (termP t F []) = _
    rw [termP_nil t]
    rfl
  | _, _, .sum g a _ l r, _, F => by
    change Tm.case _ (termP l F.1 []) (termP r F.2 []) = _
    rw [termP_nil l, termP_nil r]
    rfl

omit [HasEff Φ ε] in
theorem termHP_bsubst : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {m : Nat} → {Γ' : BoundCtx (Ty α) m} → (W : BoundCtx.Renaming Γ Γ') →
    (h : Fin m) → (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (kq : Query Φ Γ) →
    (τ : Fin m → Tm Empty Φ n) → (∀ i, τ (W.toFun i) = .bv i) →
      (termHP T F W h Kn kq).bsubst τ = termP T F (Kn ++ [(kq, τ h)])
  | _, _, .leaf, _, F, _, _, W, _, _, _, τ, hτ => by
    change ((bindQueries F.q F.body).rename W.toFun).bsubst τ = bindQueries F.q F.body
    rw [Tm.bsubst_rename]
    exact (Tm.bsubst_congr (fun i => hτ i) _).trans (Tm.bsubst_id _)
  | _, Γ, .node f arg (A := A) (B := B) _ l r, _, F, _, _, W, h, Kn, kq, τ, hτ => by
    have up : ∀ X : Ty α, ∀ i, Tm.upSub τ ((W.up X).toFun i) = .bv i := fun X i => by
      cases i using Fin.cases with
      | zero => rfl
      | succ i =>
        change Tm.lift (τ (W.toFun i)) = _
        rw [hτ]
        rfl
    change Tm.case ((holeSubst W h Kn kq (fun _ : Fin 1 => (⟨f, arg⟩ : Query Φ Γ)) 0).bsubst τ)
      ((termHP l F.1 (W.up A) h.succ (liftK A Kn) _).bsubst (Tm.upSub τ))
      ((termHP r F.2 (W.up B) h.succ (liftK B Kn) _).bsubst (Tm.upSub τ)) = _
    rw [holeSubst_bsubst W h Kn kq τ hτ, termHP_bsubst l F.1 (W.up A) h.succ (liftK A Kn) _
      (Tm.upSub τ) (up A), termHP_bsubst r F.2 (W.up B) h.succ (liftK B Kn) _ (Tm.upSub τ) (up B)]
    change _ = Tm.case _ (termP l F.1 (liftK A (Kn ++ [(kq, τ h)])))
      (termP r F.2 (liftK B (Kn ++ [(kq, τ h)])))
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
      ((termHP t F (W.up _) h.succ (liftK _ Kn) _).bsubst (Tm.upSub τ)) = _
    rw [harg, termHP_bsubst t F (W.up _) h.succ (liftK _ Kn) _ (Tm.upSub τ) up]
    change _ = Tm.let₁ _ (termP t F (liftK _ (Kn ++ [(kq, τ h)])))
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
      ((termHP t F ((W.up A).up B) h.succ.succ (liftK B (liftK A Kn)) _).bsubst
        (Tm.upSub (Tm.upSub τ))) = _
    rw [harg, termHP_bsubst t F ((W.up A).up B) h.succ.succ (liftK B (liftK A Kn)) _
      (Tm.upSub (Tm.upSub τ)) up]
    change _ = Tm.let₂ _ (termP t F (liftK B (liftK A (Kn ++ [(kq, τ h)]))))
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
      ((termHP l F.1 (W.up A) h.succ (liftK A Kn) _).bsubst (Tm.upSub τ))
      ((termHP r F.2 (W.up B) h.succ (liftK B Kn) _).bsubst (Tm.upSub τ)) = _
    rw [harg, termHP_bsubst l F.1 (W.up A) h.succ (liftK A Kn) _ (Tm.upSub τ) (up A),
      termHP_bsubst r F.2 (W.up B) h.succ (liftK B Kn) _ (Tm.upSub τ) (up B)]
    change _ = Tm.case _ (termP l F.1 (liftK A (Kn ++ [(kq, τ h)])))
      (termP r F.2 (liftK B (Kn ++ [(kq, τ h)])))
    simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    rfl

omit [HasEff Φ ε] in
theorem termP_self : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → (Kn Ex : List (Query Φ Γ × Tm Empty Φ n)) →
    (∀ p ∈ Ex, p.2 = keyTerm p.1) → termP T F (Kn ++ Ex) = termP T F Kn
  | _, _, .leaf, _, _, _, _, _ => rfl
  | _, _, .node f arg (A := A) (B := B) _ l r, _, F, Kn, Ex, hEx => by
    change Tm.case (scrut (Kn ++ Ex) ⟨f, arg⟩) (termP l F.1 (liftK A (Kn ++ Ex)))
      (termP r F.2 (liftK B (Kn ++ Ex))) = _
    rw [show liftK A (Kn ++ Ex) = liftK A Kn ++ liftK A Ex from List.map_append ..,
      show liftK B (Kn ++ Ex) = liftK B Kn ++ liftK B Ex from List.map_append ..,
      termP_self l F.1 _ _ (liftK_self A Ex hEx), termP_self r F.2 _ _ (liftK_self B Ex hEx)]
    change Tm.case (knownSubst (Kn ++ Ex) (fun _ : Fin 1 => _) 0) _ _ = _
    rw [knownSubst_self Kn Ex hEx]
    rfl
  | _, _, .req g a t, _, F, Kn, Ex, hEx => by
    change Tm.let₁ _ (termP t F (liftK _ (Kn ++ Ex))) = _
    rw [show liftK (instrTrg (τ := Ty α) g) (Kn ++ Ex) =
        liftK (instrTrg (τ := Ty α) g) Kn ++ liftK _ Ex from List.map_append ..,
      termP_self t F _ _ (liftK_self _ Ex hEx)]
    rfl
  | _, _, .pair g a (A := A) (B := B) _ t, _, F, Kn, Ex, hEx => by
    change Tm.let₂ _ (termP t F (liftK B (liftK A (Kn ++ Ex)))) = _
    rw [show liftK A (Kn ++ Ex) = liftK A Kn ++ liftK A Ex from List.map_append ..,
      show liftK B (liftK A Kn ++ liftK A Ex) = liftK B (liftK A Kn) ++ liftK B (liftK A Ex) from
        List.map_append ..,
      termP_self t F _ _ (liftK_self B _ (liftK_self A Ex hEx))]
    rfl
  | _, _, .sum g a (A := A) (B := B) _ l r, _, F, Kn, Ex, hEx => by
    change Tm.case _ (termP l F.1 (liftK A (Kn ++ Ex))) (termP r F.2 (liftK B (Kn ++ Ex))) = _
    rw [show liftK A (Kn ++ Ex) = liftK A Kn ++ liftK A Ex from List.map_append ..,
      show liftK B (Kn ++ Ex) = liftK B Kn ++ liftK B Ex from List.map_append ..,
      termP_self l F.1 _ _ (liftK_self A Ex hEx), termP_self r F.2 _ _ (liftK_self B Ex hEx)]
    rfl

omit [HasEff Φ ε] in
theorem termP_shadow : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → (Kn : List (Query Φ Γ × Tm Empty Φ n)) → (k : Query Φ Γ) →
    (z : Tm Empty Φ n) → k ∈ Kn.map Prod.fst → termP T F (Kn ++ [(k, z)]) = termP T F Kn
  | _, _, .leaf, _, _, _, _, _, _ => rfl
  | _, Γ, .node f arg (A := A) (B := B) _ l r, _, F, Kn, k, z, hk => by
    have lift : ∀ X : Ty α, liftK X (Kn ++ [(k, z)]) =
        liftK X Kn ++ [(k.rename (BoundCtx.Renaming.succ Γ X), z.rename Fin.succ)] := fun X => by
      simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    have mem : ∀ X : Ty α, k.rename (BoundCtx.Renaming.succ Γ X) ∈ (liftK X Kn).map Prod.fst :=
      fun X => by
        rw [liftK_keys]
        exact List.mem_map_of_mem hk
    change Tm.case (knownSubst (Kn ++ [(k, z)]) (fun _ : Fin 1 => _) 0)
      (termP l F.1 (liftK A (Kn ++ [(k, z)]))) (termP r F.2 (liftK B (Kn ++ [(k, z)]))) = _
    rw [lift A, lift B, termP_shadow l F.1 _ _ _ (mem A), termP_shadow r F.2 _ _ _ (mem B)]
    change Tm.case ((lookupK (Kn ++ [(k, z)]) _).getD _) _ _ = Tm.case ((lookupK Kn _).getD _) _ _
    rw [lookupK_shadow hk]
  | _, Γ, .req g a t, _, F, Kn, k, z, hk => by
    have lift : liftK (instrTrg (τ := Ty α) g) (Kn ++ [(k, z)]) = liftK _ Kn ++
        [(k.rename (BoundCtx.Renaming.succ Γ (instrTrg (τ := Ty α) g)), z.rename Fin.succ)] := by
      simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    have mem : k.rename (BoundCtx.Renaming.succ Γ (instrTrg (τ := Ty α) g)) ∈
        (liftK _ Kn).map Prod.fst := by
      rw [liftK_keys]
      exact List.mem_map_of_mem hk
    change Tm.let₁ _ (termP t F (liftK _ (Kn ++ [(k, z)]))) = _
    rw [lift, termP_shadow t F _ _ _ mem]
    rfl
  | _, Γ, .pair g a (A := A) (B := B) _ t, _, F, Kn, k, z, hk => by
    have lift : liftK B (liftK A (Kn ++ [(k, z)])) = liftK B (liftK A Kn) ++
        [((k.rename (BoundCtx.Renaming.succ Γ A)).rename (BoundCtx.Renaming.succ (Γ.snoc A) B),
          (z.rename Fin.succ).rename Fin.succ)] := by
      simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    have mem : (k.rename (BoundCtx.Renaming.succ Γ A)).rename (BoundCtx.Renaming.succ (Γ.snoc A) B) ∈
        (liftK B (liftK A Kn)).map Prod.fst := by
      rw [liftK_keys, liftK_keys]
      exact List.mem_map_of_mem (List.mem_map_of_mem hk)
    change Tm.let₂ _ (termP t F (liftK B (liftK A (Kn ++ [(k, z)])))) = _
    rw [lift, termP_shadow t F _ _ _ mem]
    rfl
  | _, Γ, .sum g a (A := A) (B := B) _ l r, _, F, Kn, k, z, hk => by
    have lift : ∀ X : Ty α, liftK X (Kn ++ [(k, z)]) =
        liftK X Kn ++ [(k.rename (BoundCtx.Renaming.succ Γ X), z.rename Fin.succ)] := fun X => by
      simp only [liftK, List.map_append, List.map_cons, List.map_nil]
    have mem : ∀ X : Ty α, k.rename (BoundCtx.Renaming.succ Γ X) ∈ (liftK X Kn).map Prod.fst :=
      fun X => by
        rw [liftK_keys]
        exact List.mem_map_of_mem hk
    change Tm.case _ (termP l F.1 (liftK A (Kn ++ [(k, z)]))) (termP r F.2 (liftK B (Kn ++ [(k, z)]))) = _
    rw [lift A, lift B, termP_shadow l F.1 _ _ _ (mem A), termP_shadow r F.2 _ _ _ (mem B)]
    rfl

end Read

section Collapse

omit [HasEff Φ ε] in
theorem termP_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn →
      HasType Φ Γ₀ Γ (termP T F Kn) C
  | _, _, .leaf, _, F, _, _ => leaf_typed F
  | _, _, .node _ arg htrg l r, _, F, _, hK =>
    .case (scrut_typed hK arg htrg) (termP_typed l F.1 (liftK_typed _ hK))
      (termP_typed r F.2 (liftK_typed _ hK))
  | _, _, .req g a t, _, F, _, hK => .let₁ (reqTyped g a) (termP_typed t F (liftK_typed _ hK))
  | _, _, .pair g a htrg t, _, F, _, hK =>
    .let₂ (pairTyped g a htrg) (termP_typed t F (liftK_typed _ (liftK_typed _ hK)))
  | _, _, .sum _ a htrg l r, _, F, _, hK =>
    .case (opDerivation htrg a.derivation).toHasType (termP_typed l F.1 (liftK_typed _ hK))
      (termP_typed r F.2 (liftK_typed _ hK))

omit [HasEff Φ ε] in
theorem termQ_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn →
      HasType Φ Γ₀ Γ (termQ T F Kn) C
  | _, _, .leaf, _, F, _, _ => leaf_typed F
  | _, _, .node _ arg htrg l r, _, F, _, hK =>
    .case (scrut_typed hK arg htrg) (termQ_typed l F.1 (known_left_typed htrg arg hK))
      (termQ_typed r F.2 (known_right_typed htrg arg hK))
  | _, _, .req g a t, _, F, _, hK => .let₁ (reqTyped g a) (termQ_typed t F (liftK_typed _ hK))
  | _, _, .pair g a htrg t, _, F, _, hK =>
    .let₂ (pairTyped g a htrg) (termQ_typed t F (liftK_typed _ (liftK_typed _ hK)))
  | _, _, .sum _ a htrg l r, _, F, _, hK =>
    .case (opDerivation htrg a.derivation).toHasType (termQ_typed l F.1 (liftK_typed _ hK))
      (termQ_typed r F.2 (liftK_typed _ hK))

open Classical in
omit [HasEff Φ ε] in
theorem termHP_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {m : Nat} → {Γ' : BoundCtx (Ty α) m} → (W : BoundCtx.Renaming Γ Γ') →
    {h : Fin m} → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → {kq : Query Φ Γ} →
    Γ'.get h = instrTrg (τ := Ty α) kq.op → TypedK Kn → HasType Φ Γ₀ Γ' (termHP T F W h Kn kq) C
  | _, _, .leaf, _, F, _, _, W, _, _, _, _, _ => (leaf_typed F).rename W
  | _, Γ, .node f arg htrg l r, _, F, _, _, W, _, _, _, hh, hK => by
    have h0 : HasType Φ Γ₀ _ (holeSubst W _ _ _ (fun _ : Fin 1 => (⟨f, arg⟩ : Query Φ Γ)) 0)
        (instrTrg (τ := Ty α) f) :=
      holeSubst_typed W hh hK (fun _ : Fin 1 => (⟨f, arg⟩ : Query Φ Γ)) 0
    rw [htrg] at h0
    exact .case h0 (termHP_typed l F.1 (W.up _) hh (liftK_typed _ hK))
      (termHP_typed r F.2 (W.up _) hh (liftK_typed _ hK))
  | _, _, .req g a t, _, F, _, _, W, _, _, _, hh, hK =>
    .let₁ (reqTyped g (a.rename W)) (termHP_typed t F (W.up _) hh (liftK_typed _ hK))
  | _, _, .pair g a htrg t, _, F, _, _, W, _, _, _, hh, hK =>
    .let₂ (pairTyped g (a.rename W) htrg)
      (termHP_typed t F ((W.up _).up _) hh (liftK_typed _ (liftK_typed _ hK)))
  | _, _, .sum _ a htrg l r, _, F, _, _, W, _, _, _, hh, hK =>
    .case (opDerivation htrg (a.rename W).derivation).toHasType
      (termHP_typed l F.1 (W.up _) hh (liftK_typed _ hK))
      (termHP_typed r F.2 (W.up _) hh (liftK_typed _ hK))

variable {n : Nat} {Γ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

theorem nodeP_left (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (l : ControlTree Φ (Γ.snoc A)) (F : l.Fill C)
    {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) {R : Tm Empty Φ (n + 1)}
    (tR : HasType Φ Γ₀ (Γ.snoc B) R C) :
    Equiv pe Γ₀ Γ (.case (.op f arg.term) (termP l F (liftK A Kn)) R)
      (.case (.op f arg.term) (termP l F (liftK A Kn ++ [(branchKey f arg A, .inl (.bv 0))])) R)
      C := by
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) :=
    (opDerivation htrg arg.derivation).toHasType
  have hself : termP l F (liftK A Kn) =
      termP l F (liftK A Kn ++ [(branchKey f arg A, (Tm.op f arg.term).rename Fin.succ)]) :=
    (termP_self l F _ _ (by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact (keyTerm_branchKey arg A).symm)).symm
  let W := BoundCtx.Renaming.succ (Γ.snoc A) (.coprod A B)
  have hz : ∀ z : Tm Empty Φ (n + 1),
      Tm.instantiate (termHP l F W 0 (liftK A Kn) (branchKey f arg A)) z =
        termP l F (liftK A Kn ++ [(branchKey f arg A, z)]) := fun z =>
    termHP_bsubst l F W 0 (liftK A Kn) (branchKey f arg A)
      (Fin.cases (motive := fun _ => Tm Empty Φ (n + 1)) z Tm.bv) (fun _ => rfl)
  have tS := termHP_typed l F W (h := 0) (kq := branchKey f arg A) htrg.symm (liftK_typed A hK)
  rw [hself, ← hz, ← hz]
  exact AdaptiveMixedProofs.collapse_hole_left pe' te tS tR

theorem nodeP_right (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) (r : ControlTree Φ (Γ.snoc B)) (F : r.Fill C)
    {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : TypedK Kn) {L : Tm Empty Φ (n + 1)}
    (tL : HasType Φ Γ₀ (Γ.snoc A) L C) :
    Equiv pe Γ₀ Γ (.case (.op f arg.term) L (termP r F (liftK B Kn)))
      (.case (.op f arg.term) L (termP r F (liftK B Kn ++ [(branchKey f arg B, .inr (.bv 0))])))
      C := by
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) :=
    (opDerivation htrg arg.derivation).toHasType
  have hself : termP r F (liftK B Kn) =
      termP r F (liftK B Kn ++ [(branchKey f arg B, (Tm.op f arg.term).rename Fin.succ)]) :=
    (termP_self r F _ _ (by
      intro p hp
      rw [List.mem_singleton] at hp
      subst hp
      exact (keyTerm_branchKey arg B).symm)).symm
  let W := BoundCtx.Renaming.succ (Γ.snoc B) (.coprod A B)
  have hz : ∀ z : Tm Empty Φ (n + 1),
      Tm.instantiate (termHP r F W 0 (liftK B Kn) (branchKey f arg B)) z =
        termP r F (liftK B Kn ++ [(branchKey f arg B, z)]) := fun z =>
    termHP_bsubst r F W 0 (liftK B Kn) (branchKey f arg B)
      (Fin.cases (motive := fun _ => Tm Empty Φ (n + 1)) z Tm.bv) (fun _ => rfl)
  have tS := termHP_typed r F W (h := 0) (kq := branchKey f arg B) htrg.symm (liftK_typed B hK)
  rw [hself, ← hz, ← hz]
  exact AdaptiveMixedProofs.collapse_hole_right pe' te tL tS

/-- **Scrutinee normalization across requests.** -/
theorem termP_termQ : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn → T.OpsOK pe →
      Equiv pe Γ₀ Γ (termP T F Kn) (termQ T F Kn) C
  | _, _, .leaf, _, F, _, _, _ => .refl (leaf_typed F)
  | _, Γ, .node f arg (A := A) (B := B) htrg l r, _, F, Kn, hK, hP => by
    obtain ⟨hf, hl, hr⟩ := hP
    have kl := known_left_typed htrg arg hK
    have kr := known_right_typed htrg arg hK
    have ts := scrut_typed hK arg htrg
    have ih := Equiv.case (.refl ts) (termP_termQ l F.1 kl hl) (termP_termQ r F.2 kr hr)
    rcases hlk : lookupK Kn ⟨f, arg⟩ with _ | v
    · have hs : scrut Kn ⟨f, arg⟩ = .op f arg.term := by
        change (lookupK Kn _).getD _ = _
        rw [hlk]
        rfl
      change Equiv pe Γ₀ Γ (.case (scrut Kn ⟨f, arg⟩) (termP l F.1 (liftK A Kn))
        (termP r F.2 (liftK B Kn))) (.case (scrut Kn ⟨f, arg⟩) _ _) _
      rw [hs] at ih ⊢
      exact ((nodeP_left hf htrg arg l F.1 hK (termP_typed r F.2 (liftK_typed _ hK))).trans
        (nodeP_right hf htrg arg r F.2 hK (termP_typed l F.1 kl))).trans ih
    · have mem : (⟨f, arg⟩ : Query Φ Γ) ∈ Kn.map Prod.fst :=
        List.mem_map_of_mem (f := Prod.fst) (lookupK_mem hlk)
      have mA : branchKey f arg A ∈ (liftK A Kn).map Prod.fst := by
        rw [liftK_keys]
        exact List.mem_map_of_mem mem
      have mB : branchKey f arg B ∈ (liftK B Kn).map Prod.fst := by
        rw [liftK_keys]
        exact List.mem_map_of_mem mem
      change Equiv pe Γ₀ Γ (.case (scrut Kn ⟨f, arg⟩) (termP l F.1 (liftK A Kn))
        (termP r F.2 (liftK B Kn))) _ _
      rw [← termP_shadow l F.1 _ _ (.inl (.bv 0)) mA, ← termP_shadow r F.2 _ _ (.inr (.bv 0)) mB]
      exact ih
  | _, _, .req g a t, _, F, _, hK, hP =>
    Equiv.let₁ (.refl (reqTyped g a)) (termP_termQ t F (liftK_typed _ hK) hP.2)
  | _, _, .pair g a htrg t, _, F, _, hK, hP =>
    Equiv.let₂ (.refl (pairTyped g a htrg)) (termP_termQ t F (liftK_typed _ (liftK_typed _ hK)) hP.2)
  | _, _, .sum _ a htrg l r, _, F, _, hK, hP =>
    Equiv.case (.refl (opDerivation htrg a.derivation).toHasType)
      (termP_termQ l F.1 (liftK_typed _ hK) hP.2.1) (termP_termQ r F.2 (liftK_typed _ hK) hP.2.2)

end Collapse

section Round

/-- A node, or its known branch renamed by the contraction. -/
@[expose] def nodeStep {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) :
    Option (Σ' (b : Bool) (j : Fin n), Γ.get j = cond b A B) →
      ControlTree Φ (Γ.snoc A) → ControlTree Φ (Γ.snoc B) → ControlTree Φ Γ
  | some ⟨true, j, h⟩, L, _ => treeRename L (contract j h)
  | some ⟨false, j, h⟩, _, R => treeRename R (contract j h)
  | none, L, R => .node f arg htrg L R

@[expose] noncomputable def fillStep {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) {C : Ty α} :
    (o : Option (Σ' (b : Bool) (j : Fin n), Γ.get j = cond b A B)) →
      (L : ControlTree Φ (Γ.snoc A)) → (R : ControlTree Φ (Γ.snoc B)) → L.Fill C → R.Fill C →
        (nodeStep f arg htrg o L R).Fill C
  | some ⟨true, j, h⟩, L, _, FL, _ => fillRename L (contract j h) FL
  | some ⟨false, j, h⟩, _, R, _, FR => fillRename R (contract j h) FR
  | none, _, _, FL, FR => (FL, FR)

/-- One pruning round; requests are kept in place. The result depends on the
tree only. -/
@[expose] noncomputable def rnd : {n : Nat} → {Γ : BoundCtx (Ty α) n} → ControlTree Φ Γ →
    List (Query Φ Γ × Tm Empty Φ n) → ControlTree Φ Γ
  | _, _, .leaf, _ => .leaf
  | _, _, .node f arg (A := A) (B := B) htrg l r, Kn =>
      nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩))
        (rnd l (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]))
        (rnd r (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]))
  | _, _, .req g a t, Kn => .req g a (rnd t (liftK (instrTrg (τ := Ty α) g) Kn))
  | _, _, .pair g a (A := A) (B := B) htrg t, Kn => .pair g a htrg (rnd t (liftK B (liftK A Kn)))
  | _, _, .sum g a (A := A) (B := B) htrg l r, Kn =>
      .sum g a htrg (rnd l (liftK A Kn)) (rnd r (liftK B Kn))

@[expose] noncomputable def rndF : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → {C : Ty α} → T.Fill C → (rnd T Kn).Fill C
  | _, _, .leaf, _, _, F => F
  | _, _, .node f arg (A := A) (B := B) htrg l r, Kn, _, F =>
      fillStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩))
        (rnd l (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]))
        (rnd r (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]))
        (rndF l _ F.1) (rndF r _ F.2)
  | _, _, .req g _ t, Kn, _, F => rndF t (liftK (instrTrg (τ := Ty α) g) Kn) F
  | _, _, .pair _ _ (A := A) (B := B) _ t, Kn, _, F => rndF t (liftK B (liftK A Kn)) F
  | _, _, .sum _ _ (A := A) (B := B) _ l r, Kn, _, F => (rndF l (liftK A Kn) F.1, rndF r (liftK B Kn) F.2)

omit [HasEff Φ ε] in
theorem shape_lift {n : Nat} {Γ : BoundCtx (Ty α) n} (X : Ty α)
    {Kn : List (Query Φ Γ × Tm Empty Φ n)} (hK : ShapeK Kn) : ShapeK (liftK X Kn) := by
  intro p hp
  simp only [liftK, List.mem_map] at hp
  obtain ⟨p₀, hp₀, rfl⟩ := hp
  obtain ⟨A', B', j, ht, hv⟩ := hK p₀ hp₀
  refine ⟨A', B', j.succ, ht, ?_⟩
  rcases hv with ⟨hv, hj⟩ | ⟨hv, hj⟩
  · exact .inl ⟨by rw [hv]; rfl, hj⟩
  · exact .inr ⟨by rw [hv]; rfl, hj⟩

/-- **One pruning round across requests.** -/
theorem termQ_rnd : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) → {C : Ty α} →
    (F : T.Fill C) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → TypedK Kn → ShapeK Kn →
      Equiv pe Γ₀ Γ (termQ T F Kn) ((rnd T Kn).term (rndF T Kn F)) C
  | _, _, .leaf, _, F, _, _, _ => .refl (leaf_typed F)
  | _, Γ, .node f arg (A := A) (B := B) htrg l r, C, F, Kn, hK, hS => by
    have kl := known_left_typed htrg arg hK
    have kr := known_right_typed htrg arg hK
    have ihl := termQ_rnd l F.1 kl (shape_left htrg arg hS)
    have ihr := termQ_rnd r F.2 kr (shape_right htrg arg hS)
    have tl := termQ_typed l F.1 kl
    have tr := termQ_typed r F.2 kr
    change Equiv pe Γ₀ Γ (.case ((lookupK Kn ⟨f, arg⟩).getD (keyTerm ⟨f, arg⟩)) _ _)
      ((nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _).term
        (fillStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _ (rndF l _ F.1)
          (rndF r _ F.2))) C
    rcases hlk : lookupK Kn ⟨f, arg⟩ with _ | v
    · exact Equiv.case (.refl (opDerivation htrg arg.derivation).toHasType) ihl ihr
    · obtain ⟨b, j, hj, hasInj, hv⟩ := asInj_known htrg arg hS hlk
      rw [hasInj]
      subst hv
      cases b with
      | true =>
        have tj : HasType Φ Γ₀ Γ (.bv j) A := by
          have hj' : Γ.get j = A := hj
          rw [← hj']; exact .bv
        have tL := (ControlTree.derivation _ (rndF l
          (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]) F.1)).toHasType
        show Equiv pe Γ₀ Γ (.case (.inl (.bv j)) _ _)
          ((treeRename _ (contract j hj)).term (fillRename _ (contract j hj) (rndF l _ F.1))) C
        rw [term_rename, ← instantiate_contract]
        exact ((Equiv.case (.refl (.inl tj)) ihl (.refl tr)).trans
          (Equiv.caseBetaL tj tL tr)).trans (Equiv.letBeta .bv tj tL)
      | false =>
        have tj : HasType Φ Γ₀ Γ (.bv j) B := by
          have hj' : Γ.get j = B := hj
          rw [← hj']; exact .bv
        have tR := (ControlTree.derivation _ (rndF r
          (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]) F.2)).toHasType
        show Equiv pe Γ₀ Γ (.case (.inr (.bv j)) _ _)
          ((treeRename _ (contract j hj)).term (fillRename _ (contract j hj) (rndF r _ F.2))) C
        rw [term_rename, ← instantiate_contract]
        exact ((Equiv.case (.refl (.inr tj)) (.refl tl) ihr).trans
          (Equiv.caseBetaR tj tl tR)).trans (Equiv.letBeta .bv tj tR)
  | _, _, .req g a t, _, F, _, hK, hS =>
    Equiv.let₁ (.refl (reqTyped g a)) (termQ_rnd t F (liftK_typed _ hK) (shape_lift _ hS))
  | _, _, .pair g a htrg t, _, F, _, hK, hS =>
    Equiv.let₂ (.refl (pairTyped g a htrg))
      (termQ_rnd t F (liftK_typed _ (liftK_typed _ hK)) (shape_lift _ (shape_lift _ hS)))
  | _, _, .sum _ a htrg l r, _, F, _, hK, hS =>
    Equiv.case (.refl (opDerivation htrg a.derivation).toHasType)
      (termQ_rnd l F.1 (liftK_typed _ hK) (shape_lift _ hS))
      (termQ_rnd r F.2 (liftK_typed _ hK) (shape_lift _ hS))

theorem round_equiv {n : Nat} {Γ : BoundCtx (Ty α) n} (T : ControlTree Φ Γ) {C : Ty α}
    (F : T.Fill C) (hP : T.OpsOK pe) :
    Equiv pe Γ₀ Γ (T.term F) ((rnd T []).term (rndF T [] F)) C := by
  have E := termP_termQ T F (Kn := []) (fun _ h => by cases h) hP
  rw [termP_nil] at E
  exact E.trans (termQ_rnd T F (fun _ h => by cases h) (fun _ h => by cases h))

end Round

section Iterate

omit [HasEff Φ ε] in
theorem size_rnd_le : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → size (rnd T Kn) ≤ size T
  | _, _, .leaf, _ => le_refl _
  | _, _, .node f arg (A := A) (B := B) htrg l r, Kn => by
    have hl := size_rnd_le l (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))])
    have hr := size_rnd_le r (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))])
    change size (nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _) ≤ size l + size r + 1
    generalize asInj A B (lookupK Kn ⟨f, arg⟩) = o
    rcases o with _ | ⟨_ | _, j, h⟩
    · change size (rnd l _) + size (rnd r _) + 1 ≤ _
      omega
    · change size (treeRename _ _) ≤ _
      rw [size_rename]
      omega
    · change size (treeRename _ _) ≤ _
      rw [size_rename]
      omega
  | _, _, .req g _ t, Kn => size_rnd_le t (liftK (instrTrg (τ := Ty α) g) Kn)
  | _, _, .pair _ _ (A := A) (B := B) _ t, Kn => size_rnd_le t (liftK B (liftK A Kn))
  | _, _, .sum _ _ (A := A) (B := B) _ l r, Kn => by
    have hl := size_rnd_le l (liftK A Kn)
    have hr := size_rnd_le r (liftK B Kn)
    change size (rnd l _) + size (rnd r _) + 1 ≤ size l + size r + 1
    omega

theorem keysOK_of_size : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (P : TreePath Φ Γ) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → Kn.map Prod.fst = P.keys →
    ShapeK Kn → T.OpsOK pe → size (rnd T Kn) = size T → T.KeysOK pe P
  | _, _, .leaf, _, _, _, _, _, _ => trivial
  | _, Γ, .node f arg (A := A) (B := B) htrg l r, P, Kn, hkeys, hS, hP, hsz => by
    obtain ⟨hf, hpl, hpr⟩ := hP
    let KA := liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]
    let KB := liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]
    have hl := size_rnd_le l KA
    have hr := size_rnd_le r KB
    change size (nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) (rnd l KA) (rnd r KB)) =
      size l + size r + 1 at hsz
    rcases hlk : lookupK Kn ⟨f, arg⟩ with _ | v
    · rw [hlk] at hsz
      change size (rnd l KA) + size (rnd r KB) + 1 = _ at hsz
      have kl : KA.map Prod.fst = (P.left f arg htrg).keys := by
        simp only [KA]
        rw [List.map_append, liftK_keys, hkeys]
        rfl
      have kr : KB.map Prod.fst = (P.right f arg htrg).keys := by
        simp only [KB]
        rw [List.map_append, liftK_keys, hkeys]
        rfl
      exact ⟨hf, hkeys ▸ lookupK_none hlk,
        keysOK_of_size l _ kl (shape_left htrg arg hS) hpl (by omega),
        keysOK_of_size r _ kr (shape_right htrg arg hS) hpr (by omega)⟩
    · exfalso
      obtain ⟨b, j, hj, hasInj, _⟩ := asInj_known htrg arg hS hlk
      rw [hlk, hasInj] at hsz
      cases b with
      | true =>
        change size (treeRename _ _) = _ at hsz
        rw [size_rename] at hsz
        omega
      | false =>
        change size (treeRename _ _) = _ at hsz
        rw [size_rename] at hsz
        omega
  | _, _, .req g a t, P, Kn, hkeys, hS, hP, hsz => by
    have kt : (liftK (instrTrg (τ := Ty α) g) Kn).map Prod.fst = (P.req _).keys := by
      rw [liftK_keys, hkeys]
      rfl
    exact ⟨hP.1, keysOK_of_size t (P.req _) kt (shape_lift _ hS) hP.2 hsz⟩
  | _, _, .pair g a (A := A) (B := B) _ t, P, Kn, hkeys, hS, hP, hsz => by
    have kt : (liftK B (liftK A Kn)).map Prod.fst = ((P.req A).req B).keys := by
      rw [liftK_keys, liftK_keys, hkeys]
      rfl
    exact ⟨hP.1, keysOK_of_size t ((P.req A).req B) kt (shape_lift _ (shape_lift _ hS)) hP.2 hsz⟩
  | _, _, .sum g a (A := A) (B := B) _ l r, P, Kn, hkeys, hS, hP, hsz => by
    have hl := size_rnd_le l (liftK A Kn)
    have hr := size_rnd_le r (liftK B Kn)
    change size (rnd l _) + size (rnd r _) + 1 = size l + size r + 1 at hsz
    have kl : (liftK A Kn).map Prod.fst = (P.req A).keys := by
      rw [liftK_keys, hkeys]
      rfl
    have kr : (liftK B Kn).map Prod.fst = (P.req B).keys := by
      rw [liftK_keys, hkeys]
      rfl
    exact ⟨hP.1, keysOK_of_size l (P.req A) kl (shape_lift _ hS) hP.2.1 (by omega),
      keysOK_of_size r (P.req B) kr (shape_lift _ hS) hP.2.2 (by omega)⟩

theorem opsOK_rnd : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → T.OpsOK pe → (rnd T Kn).OpsOK pe
  | _, _, .leaf, _, _ => trivial
  | _, _, .node f arg (A := A) (B := B) htrg l r, Kn, hP => by
    obtain ⟨hf, hpl, hpr⟩ := hP
    have il := opsOK_rnd l (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]) hpl
    have ir := opsOK_rnd r (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]) hpr
    change (nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _).OpsOK pe
    generalize asInj A B (lookupK Kn ⟨f, arg⟩) = o
    rcases o with _ | ⟨_ | _, j, h⟩
    · exact ⟨hf, il, ir⟩
    · exact opsOK_rename _ _ ir
    · exact opsOK_rename _ _ il
  | _, _, .req g _ t, Kn, hP => ⟨hP.1, opsOK_rnd t _ hP.2⟩
  | _, _, .pair _ _ _ t, Kn, hP => ⟨hP.1, opsOK_rnd t _ hP.2⟩
  | _, _, .sum _ _ _ l r, Kn, hP => ⟨hP.1, opsOK_rnd l _ hP.2.1, opsOK_rnd r _ hP.2.2⟩

theorem leafOK_rndF : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → {C : Ty α} → (F : T.Fill C) → T.LeafOK pe F →
      (rnd T Kn).LeafOK pe (rndF T Kn F)
  | _, _, .leaf, _, _, _, hF => hF
  | _, _, .node f arg (A := A) (B := B) htrg l r, Kn, _, F, hF => by
    have il := leafOK_rndF l (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))])
      F.1 hF.1
    have ir := leafOK_rndF r (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))])
      F.2 hF.2
    change (nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _).LeafOK pe
      (fillStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _ _ _)
    generalize asInj A B (lookupK Kn ⟨f, arg⟩) = o
    rcases o with _ | ⟨_ | _, j, h⟩
    · exact ⟨il, ir⟩
    · exact leafOK_rename _ _ _ ir
    · exact leafOK_rename _ _ _ il
  | _, _, .req g _ t, Kn, _, F, hF => leafOK_rndF t _ F hF
  | _, _, .pair _ _ _ t, Kn, _, F, hF => leafOK_rndF t _ F hF
  | _, _, .sum _ _ _ l r, Kn, _, F, hF => ⟨leafOK_rndF l _ F.1 hF.1, leafOK_rndF r _ F.2 hF.2⟩

/-- **Pruning across requests.** One pruned tree, depending on the tree
only, whose case keys avoid their ancestors' keys; every fill is natively a
fill of it. -/
theorem prune_exists {n : Nat} {Δ : BoundCtx (Ty α) n} (T : ControlTree Φ Δ) (hP : T.OpsOK pe) :
    ∃ T' : ControlTree Φ Δ, T'.KeysOK pe .root ∧ ∀ {C : Ty α} (F : T.Fill C), T.LeafOK pe F →
      ∃ G : T'.Fill C, Equiv pe Γ₀ Δ (T.term F) (T'.term G) C ∧ T'.LeafOK pe G := by
  by_cases heq : size (rnd T []) = size T
  · exact ⟨T, keysOK_of_size T .root rfl (fun _ h => by cases h) hP heq,
      fun F hF => ⟨F, .refl (T.derivation F).toHasType, hF⟩⟩
  · obtain ⟨T', hk, hmap⟩ := prune_exists (rnd T []) (opsOK_rnd T [] hP)
    refine ⟨T', hk, fun F hF => ?_⟩
    obtain ⟨G, E, hG⟩ := hmap (rndF T [] F) (leafOK_rndF T [] F hF)
    exact ⟨G, (round_equiv T F hP).trans E, hG⟩
termination_by size T
decreasing_by exact lt_of_le_of_ne (size_rnd_le T []) heq

/-- **Completeness with repeated case keys anywhere across requests.** -/
theorem tree_prune_iff (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Δ : BoundCtx (Ty α) n}
    (T : ControlTree Φ Δ) {C : Ty α} (F F' : T.Fill C) (hP : T.OpsOK pe) (hF : T.LeafOK pe F)
    (hF' : T.LeafOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term F) (T.term F') C ↔ ValidAt pe (T.derivation F) (T.derivation F') := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨T', hk, hmap⟩ := prune_exists T hP
  obtain ⟨G, E, hG⟩ := hmap F hF
  obtain ⟨G', E', hG'⟩ := hmap F' hF'
  have valid : ValidAt pe (T'.derivation G) (T'.derivation G') :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv _ (T.derivation F) (.equiv E.symm)) h)
      (validAt_of_abortEquiv _ _ (.equiv E'))
  have core := (ControlLeavesProofs.tree_repeats_iff hps T' G G' hk hG hG').mpr valid
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

end Iterate

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormalProofs
