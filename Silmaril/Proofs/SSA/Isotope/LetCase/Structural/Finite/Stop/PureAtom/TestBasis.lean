module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasis.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ControlNormal
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestCommute
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestTree

/-! # Replaying a test tree into an explicit basis

Let `B` be a duplicate-free list of typed keys covering a test tree `T`. The
replay has three native steps.
- **Insert** (`expand_equiv`). The basis cases are inserted around the whole
  typed program by repeated `case_insert`, weakening the program under each
  branch. Each execution reaches exactly one copy.
- **Specialize** (`ControlNormalProofs.round_equiv`). Every test of a copy
  exactly repeats a basis ancestor. One pruning round reads those tests as
  the ancestors' payload injections, which is justified under the ancestor
  cases by `case_known`. Case beta and a typed contraction then select the
  original residual, with its payload slots renamed.
- **Shape** (`rnd_expand`). The pruned tree is exactly `basisTree B`. It
  depends on the basis only, not on `T` or its residuals.

Residuals are carried as spine leaves through every renaming
(`SpineLike`). The two programs then compare on one shared basis tree by
`ControlTree.spine_iff`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasisProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open TreeRepeatProofs
open ControlNormalProofs (treeRename fillRename term_rename rnd rndF nodeStep fillStep)
open TreePruneProofs (ShapeK asInj shape_left shape_right asInj_known)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Rename

omit [HasEff Φ ε] in
theorem symbol_rename_comp {n m k : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    {Γ'' : BoundCtx (Ty α) k} (W : BoundCtx.Renaming Γ Γ') (V : BoundCtx.Renaming Γ' Γ'') {A : Ty α}
    (s : Symbol Γ A) : (s.rename W).rename V = s.rename (W.comp V) := by
  induction s with
  | var => rfl
  | unit => rfl
  | pair a b iha ihb => simp only [Symbol.rename, iha, ihb]
  | inl a ih => simp only [Symbol.rename, ih]
  | inr a ih => simp only [Symbol.rename, ih]

omit [HasEff Φ ε] in
theorem symbol_rename_congr {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    {W W' : BoundCtx.Renaming Γ Γ'} (h : ∀ i, W.toFun i = W'.toFun i) {A : Ty α}
    (s : Symbol Γ A) : s.rename W = s.rename W' := by
  induction s with
  | var i a hh =>
    simp only [Symbol.rename]
    congr 1
    exact h i
  | unit => rfl
  | pair a b iha ihb => simp only [Symbol.rename, iha, ihb]
  | inl a ih => simp only [Symbol.rename, ih]
  | inr a ih => simp only [Symbol.rename, ih]

omit [HasEff Φ ε] in
theorem query_rename_comp {n m k : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    {Γ'' : BoundCtx (Ty α) k} (W : BoundCtx.Renaming Γ Γ') (V : BoundCtx.Renaming Γ' Γ'')
    (q : Query Φ Γ) : (q.rename W).rename V = q.rename (W.comp V) := by
  change (⟨q.op, (q.arg.rename W).rename V⟩ : Query Φ Γ'') = ⟨q.op, q.arg.rename (W.comp V)⟩
  rw [symbol_rename_comp]

end Rename

section Embed

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

/-- A test tree read as a control tree, its keys placed by `W`. -/
@[expose] def toCtl : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → TestTree Φ Δ Γ₁ → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → BoundCtx.Renaming Δ Γ → ControlTree Φ Γ
  | _, _, .leaf, _, _, _ => .leaf
  | _, _, .node k (A := A) (B := B) htrg l r, _, Γ, W =>
      .node k.op (k.arg.rename W) htrg (toCtl l (W.comp (BoundCtx.Renaming.succ Γ A)))
        (toCtl r (W.comp (BoundCtx.Renaming.succ Γ B)))

/-- Its fill: each leaf body renamed by `V`, with no queries. -/
@[expose] noncomputable def toCtlF : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} →
    (T : TestTree Φ Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) →
    BoundCtx.Renaming Γ₁ Γ → {C : Ty α} → T.Fill C → (toCtl T W).Fill C
  | _, _, .leaf, _, _, _, V, _, F =>
      ⟨0, Fin.elim0, F.body.rename V.toFun,
        Classical.choice (Derivation.ofHasType (F.deriv.toHasType.rename V))⟩
  | _, _, .node _ (A := A) (B := B) _ l r, _, Γ, W, V, _, F =>
      (toCtlF l (W.comp (BoundCtx.Renaming.succ Γ A)) (V.up A) F.1,
        toCtlF r (W.comp (BoundCtx.Renaming.succ Γ B)) (V.up B) F.2)

omit [HasEff Φ ε] in
theorem toCtl_term : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) →
    (W₁ : BoundCtx.Renaming Δ Γ₁) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (W : BoundCtx.Renaming Δ Γ) → (V : BoundCtx.Renaming Γ₁ Γ) →
    (∀ i, W.toFun i = V.toFun (W₁.toFun i)) → {C : Ty α} → (F : T.Fill C) →
      (toCtl T W).term (toCtlF T W V F) = (T.term W₁ F).rename V.toFun
  | _, _, .leaf, _, _, _, _, _, _, _, _ => rfl
  | _, Γ₁, .node k (A := A) (B := B) _ l r, W₁, _, Γ, W, V, hW, _, F => by
    have hs : ((k.arg.rename W).term : Tm Empty Φ _) = ((k.arg.rename W₁).term).rename V.toFun := by
      rw [Symbol.rename_term, Symbol.rename_term, Tm.rename_comp]
      exact Tm.rename_congr (fun i => hW i) _
    change Tm.case (.op k.op ((k.arg.rename W).term))
        ((toCtl l _).term (toCtlF l _ (V.up A) F.1)) ((toCtl r _).term (toCtlF r _ (V.up B) F.2)) =
      Tm.case (.op k.op (((k.arg.rename W₁).term).rename V.toFun))
        ((l.term (W₁.comp (BoundCtx.Renaming.succ Γ₁ A)) F.1).rename (V.up A).toFun)
        ((r.term (W₁.comp (BoundCtx.Renaming.succ Γ₁ B)) F.2).rename (V.up B).toFun)
    rw [hs, toCtl_term l (W₁.comp (BoundCtx.Renaming.succ Γ₁ A)) _ (V.up A)
        (fun i => congrArg Fin.succ (hW i)) F.1,
      toCtl_term r (W₁.comp (BoundCtx.Renaming.succ Γ₁ B)) _ (V.up B)
        (fun i => congrArg Fin.succ (hW i)) F.2]

theorem toCtl_opsOK : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) →
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) → T.TestsPure pe →
      (toCtl T W).OpsOK pe
  | _, _, .leaf, _, _, _, _ => trivial
  | _, _, .node _ _ l r, _, _, _, h => ⟨h.1, toCtl_opsOK l _ h.2.1, toCtl_opsOK r _ h.2.2⟩

end Embed

section Expand

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

/-- The basis cases inserted around a copy of `T` at every leaf. -/
@[expose] def expand (T : TestTree Φ Δ Δ) : (ks : List (TKey Φ Δ)) → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → BoundCtx.Renaming Δ Γ → ControlTree Φ Γ
  | [], _, _, W => toCtl T W
  | k :: ks, _, Γ, W =>
      .node k.key.op (k.key.arg.rename W) k.htrg
        (expand T ks (W.comp (BoundCtx.Renaming.succ Γ k.A)))
        (expand T ks (W.comp (BoundCtx.Renaming.succ Γ k.B)))

@[expose] noncomputable def expandF (T : TestTree Φ Δ Δ) {C : Ty α} (F : T.Fill C) :
    (ks : List (TKey Φ Δ)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
      (W : BoundCtx.Renaming Δ Γ) → (expand T ks W).Fill C
  | [], _, _, W => toCtlF T W W F
  | k :: ks, _, Γ, W =>
      (expandF T F ks (W.comp (BoundCtx.Renaming.succ Γ k.A)),
        expandF T F ks (W.comp (BoundCtx.Renaming.succ Γ k.B)))

/-- **Basis insertion.** Inserting the basis cases around the program is
native: each insertion is `case_insert`, under the earlier ones. -/
theorem expand_equiv (T : TestTree Φ Δ Δ) {C : Ty α} (F : T.Fill C) :
    (ks : List (TKey Φ Δ)) → (∀ k ∈ ks, IsPure pe k.key.op) → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) →
      Equiv pe Γ₀ Γ ((expand T ks W).term (expandF T F ks W))
        ((T.term (BoundCtx.Renaming.id Δ) F).rename W.toFun) C
  | [], _, _, _, W => by
    have h := toCtl_term T (BoundCtx.Renaming.id Δ) W W (fun _ => rfl) F
    change Equiv pe Γ₀ _ ((toCtl T W).term (toCtlF T W W F)) _ C
    rw [h]
    exact .refl ((T.derivation _ F).toHasType.rename W)
  | k :: ks, hk, _, Γ, W => by
    have tt := (T.derivation (BoundCtx.Renaming.id Δ) F).toHasType.rename W
    have te : HasType Φ Γ₀ Γ (.op k.key.op ((k.key.arg.rename W).term)) (.coprod k.A k.B) :=
      (opDerivation k.htrg (k.key.arg.rename W).derivation).toHasType
    have pe' : Pure pe (.op k.key.op ((k.key.arg.rename W).term) : Tm Empty Φ _) :=
      .op (hk k List.mem_cons_self) (Bool.BoolProofs.symbol_pure _)
    have lift : ∀ X : Ty α, (T.term (BoundCtx.Renaming.id Δ) F).rename
        (W.comp (BoundCtx.Renaming.succ Γ X)).toFun =
        ((T.term (BoundCtx.Renaming.id Δ) F).rename W.toFun).rename Fin.succ := fun X => by
      rw [Tm.rename_comp]
      rfl
    have ihA := expand_equiv T F ks (fun k' h => hk k' (List.mem_cons_of_mem _ h))
      (W.comp (BoundCtx.Renaming.succ Γ k.A))
    have ihB := expand_equiv T F ks (fun k' h => hk k' (List.mem_cons_of_mem _ h))
      (W.comp (BoundCtx.Renaming.succ Γ k.B))
    rw [lift] at ihA ihB
    exact (Equiv.case (.refl te) ihA ihB).trans (TestTreeProofs.case_insert pe' te tt)

theorem expand_opsOK (T : TestTree Φ Δ Δ) (hT : T.TestsPure pe) :
    (ks : List (TKey Φ Δ)) → (∀ k ∈ ks, IsPure pe k.key.op) → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) → (expand T ks W).OpsOK pe
  | [], _, _, _, W => toCtl_opsOK T W hT
  | k :: ks, hk, _, _, _ =>
    ⟨hk k List.mem_cons_self, expand_opsOK T hT ks (fun k' h => hk k' (List.mem_cons_of_mem _ h)) _,
      expand_opsOK T hT ks (fun k' h => hk k' (List.mem_cons_of_mem _ h)) _⟩

end Expand

section Shape

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

omit [HasEff Φ ε] in
theorem lift_mem {n : Nat} {Γ : BoundCtx (Ty α) n} (W : BoundCtx.Renaming Δ Γ) (X : Ty α)
    {Kn : List (Query Φ Γ × Tm Empty Φ n)} {k : Query Φ Δ} (hk : k.rename W ∈ Kn.map Prod.fst)
    (z : Tm Empty Φ (n + 1)) (extra : Query Φ (Γ.snoc X)) :
    k.rename (W.comp (BoundCtx.Renaming.succ Γ X)) ∈ (liftK X Kn ++ [(extra, z)]).map Prod.fst := by
  rw [List.map_append, liftK_keys, ← query_rename_comp]
  exact List.mem_append_left _ (List.mem_map_of_mem hk)

omit [HasEff Φ ε] in
/-- A copy of a test tree whose keys are all known prunes to a leaf. -/
theorem rnd_toCtl : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} →
    ShapeK Kn → (∀ k ∈ T.keys, k.rename W ∈ Kn.map Prod.fst) → rnd (toCtl T W) Kn = .leaf
  | _, _, .leaf, _, _, _, _, _, _ => rfl
  | _, _, .node k (A := A) (B := B) htrg l r, _, Γ, W, Kn, hS, hk => by
    have mem : k.rename W ∈ Kn.map Prod.fst := hk k List.mem_cons_self
    have il := rnd_toCtl l (W.comp (BoundCtx.Renaming.succ Γ A))
      (Kn := liftK A Kn ++ [(branchKey k.op (k.arg.rename W) A, (.inl (.bv 0) : Tm Empty Φ _))])
      (shape_left htrg (k.arg.rename W) hS)
      (fun k' h => lift_mem W A (hk k' (List.mem_cons_of_mem _ (List.mem_append_left _ h))) _ _)
    have ir := rnd_toCtl r (W.comp (BoundCtx.Renaming.succ Γ B))
      (Kn := liftK B Kn ++ [(branchKey k.op (k.arg.rename W) B, (.inr (.bv 0) : Tm Empty Φ _))])
      (shape_right htrg (k.arg.rename W) hS)
      (fun k' h => lift_mem W B (hk k' (List.mem_cons_of_mem _ (List.mem_append_right _ h))) _ _)
    change nodeStep k.op (k.arg.rename W) htrg (asInj A B (lookupK Kn ⟨k.op, k.arg.rename W⟩))
      (rnd (toCtl l _) _) (rnd (toCtl r _) _) = .leaf
    rw [il, ir]
    rcases hlk : lookupK Kn ⟨k.op, k.arg.rename W⟩ with _ | v
    · exact absurd hlk (TreePruneProofs.lookupK_some_of_mem mem)
    · obtain ⟨b, j, hj, hasInj, _⟩ := asInj_known htrg (k.arg.rename W) hS hlk
      rw [hasInj]
      cases b <;> rfl

omit [HasEff Φ ε] in
/-- **Shape of the specialized tree.** One pruning round turns the expanded
program into exactly the basis tree. -/
theorem rnd_expand (T : TestTree Φ Δ Δ) : (ks : List (TKey Φ Δ)) → {n : Nat} →
    {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) → Function.Injective W.toFun →
    (ps : List (Query Φ Δ)) → {Kn : List (Query Φ Γ × Tm Empty Φ n)} → ShapeK Kn →
    Kn.map Prod.fst = ps.map (Query.rename W) → (ks.map TKey.key).Nodup →
    (∀ k ∈ ks, k.key ∉ ps) → (∀ k ∈ T.keys, k ∈ ps ∨ k ∈ ks.map TKey.key) →
      rnd (expand T ks W) Kn = basisTree ks W
  | [], _, _, W, _, ps, _, hS, hkeys, _, _, hcov => by
    refine rnd_toCtl T W hS (fun k hk => ?_)
    rcases hcov k hk with h | h
    · rw [hkeys]
      exact List.mem_map_of_mem h
    · exact absurd h (by simp)
  | k :: ks, _, Γ, W, hW, ps, Kn, hS, hkeys, hnd, hfresh, hcov => by
    have hW' : ∀ X : Ty α, Function.Injective (W.comp (BoundCtx.Renaming.succ Γ X)).toFun :=
      fun X => (Fin.succ_injective _).comp hW
    have keys' : ∀ (X : Ty α) (z : Tm Empty Φ (_ + 1)),
        (liftK X Kn ++ [(branchKey k.key.op (k.key.arg.rename W) X, z)]).map Prod.fst =
          (ps ++ [k.key]).map (Query.rename (W.comp (BoundCtx.Renaming.succ Γ X))) := by
      intro X z
      rw [List.map_append, liftK_keys, hkeys, List.map_map, List.map_append, List.map_cons,
        List.map_nil]
      congr 1
      · exact List.map_congr_left (fun q _ => query_rename_comp W _ q)
      · exact congrArg (· :: []) (query_rename_comp W (BoundCtx.Renaming.succ Γ X) k.key)
    obtain ⟨hk_ks, hnd'⟩ := List.nodup_cons.mp hnd
    have fresh' : ∀ k' ∈ ks, k'.key ∉ ps ++ [k.key] := fun k' h hmem => by
      rcases List.mem_append.mp hmem with h' | h'
      · exact hfresh k' (List.mem_cons_of_mem _ h) h'
      · rw [List.mem_singleton] at h'
        exact hk_ks (h' ▸ List.mem_map_of_mem h)
    have cov' : ∀ k' ∈ T.keys, k' ∈ ps ++ [k.key] ∨ k' ∈ ks.map TKey.key := fun k' h => by
      rcases hcov k' h with h' | h'
      · exact .inl (List.mem_append_left _ h')
      · rcases List.mem_cons.mp h' with h'' | h''
        · exact .inl (List.mem_append_right _ (List.mem_singleton.mpr h''))
        · exact .inr h''
    have il := rnd_expand T ks (W.comp (BoundCtx.Renaming.succ Γ k.A)) (hW' _) (ps ++ [k.key])
      (Kn := liftK k.A Kn ++ [(branchKey k.key.op (k.key.arg.rename W) k.A,
        (.inl (.bv 0) : Tm Empty Φ _))])
      (shape_left k.htrg (k.key.arg.rename W) hS) (keys' _ _) hnd' fresh' cov'
    have ir := rnd_expand T ks (W.comp (BoundCtx.Renaming.succ Γ k.B)) (hW' _) (ps ++ [k.key])
      (Kn := liftK k.B Kn ++ [(branchKey k.key.op (k.key.arg.rename W) k.B,
        (.inr (.bv 0) : Tm Empty Φ _))])
      (shape_right k.htrg (k.key.arg.rename W) hS) (keys' _ _) hnd' fresh' cov'
    change nodeStep k.key.op (k.key.arg.rename W) k.htrg
      (asInj k.A k.B (lookupK Kn ⟨k.key.op, k.key.arg.rename W⟩))
      (rnd (expand T ks _) _) (rnd (expand T ks _) _) = _
    rw [il, ir]
    rcases hlk : lookupK Kn ⟨k.key.op, k.key.arg.rename W⟩ with _ | v
    · rfl
    · exfalso
      have hm := List.mem_map_of_mem (f := Prod.fst) (lookupK_mem hlk)
      rw [hkeys] at hm
      obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
      exact hfresh k List.mem_cons_self
        (TestCommuteProofs.query_rename_injective W hW hpe ▸ hp)

end Shape

section Spines

/-- Every leaf runs some `OK` spine leaf. -/
@[expose] def SpineLike (pe : ε) : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → T.Fill C → Prop
  | _, Γ, .leaf, C, F => ∃ L : SpineLeaf Φ Γ C, L.OK pe ∧ bindQueries F.q F.body = L.term
  | _, _, .node _ _ _ l r, _, F => SpineLike pe l F.1 ∧ SpineLike pe r F.2
  | _, _, .req _ _ t, _, F => SpineLike pe t F
  | _, _, .pair _ _ _ t, _, F => SpineLike pe t F
  | _, _, .sum _ _ _ l r, _, F => SpineLike pe l F.1 ∧ SpineLike pe r F.2

theorem spineLike_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ControlTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → {C : Ty α} → (F : T.Fill C) →
      SpineLike pe T F → SpineLike pe (treeRename T W) (fillRename T W F)
  | _, _, _, _, .leaf, W, _, F, h => by
    obtain ⟨L, hL, he⟩ := h
    refine ⟨L.rename W, TestCommuteProofs.SpineLeaf.ok_rename W hL, ?_⟩
    change bindQueries (fun i => (F.q i).rename W)
      (F.body.rename (TreePruneProofs.upR W F.q).toFun) = _
    rw [← TreePruneProofs.bind_rename, he, TestCommuteProofs.SpineLeaf.rename_term]
  | _, _, _, _, .node _ _ _ l r, _, _, F, h =>
    ⟨spineLike_rename l _ F.1 h.1, spineLike_rename r _ F.2 h.2⟩
  | _, _, _, _, .req _ _ t, _, _, F, h => spineLike_rename t _ F h
  | _, _, _, _, .pair _ _ _ t, _, _, F, h => spineLike_rename t _ F h
  | _, _, _, _, .sum _ _ _ l r, _, _, F, h =>
    ⟨spineLike_rename l _ F.1 h.1, spineLike_rename r _ F.2 h.2⟩

theorem spineLike_rnd : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → {C : Ty α} → (F : T.Fill C) →
      SpineLike pe T F → SpineLike pe (rnd T Kn) (rndF T Kn F)
  | _, _, .leaf, _, _, _, h => h
  | _, _, .node f arg (A := A) (B := B) htrg l r, Kn, _, F, h => by
    have il := spineLike_rnd l
      (liftK A Kn ++ [(branchKey f arg A, (.inl (.bv 0) : Tm Empty Φ _))]) F.1 h.1
    have ir := spineLike_rnd r
      (liftK B Kn ++ [(branchKey f arg B, (.inr (.bv 0) : Tm Empty Φ _))]) F.2 h.2
    change SpineLike pe (nodeStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _)
      (fillStep f arg htrg (asInj A B (lookupK Kn ⟨f, arg⟩)) _ _ _ _)
    generalize asInj A B (lookupK Kn ⟨f, arg⟩) = o
    rcases o with _ | ⟨_ | _, j, hj⟩
    · exact ⟨il, ir⟩
    · exact spineLike_rename _ _ _ ir
    · exact spineLike_rename _ _ _ il
  | _, _, .req g _ t, Kn, _, F, h => spineLike_rnd t (liftK (instrTrg (τ := Ty α) g) Kn) F h
  | _, _, .pair _ _ (A := A) (B := B) _ t, Kn, _, F, h => spineLike_rnd t (liftK B (liftK A Kn)) F h
  | _, _, .sum _ _ (A := A) (B := B) _ l r, Kn, _, F, h =>
    ⟨spineLike_rnd l (liftK A Kn) F.1 h.1, spineLike_rnd r (liftK B Kn) F.2 h.2⟩

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

theorem spineLike_toCtl : {n₁ : Nat} → {Γ₁ : BoundCtx (Ty α) n₁} → (T : TestTree Φ Δ Γ₁) →
    {n : Nat} → {Γ : BoundCtx (Ty α) n} → (W : BoundCtx.Renaming Δ Γ) →
    (V : BoundCtx.Renaming Γ₁ Γ) → {C : Ty α} → (F : T.SFill C) → T.SpineOK pe F →
      SpineLike pe (toCtl T W) (toCtlF T W V (T.toFill F))
  | _, _, .leaf, _, _, _, V, _, L, hL =>
    ⟨L.rename V, TestCommuteProofs.SpineLeaf.ok_rename V hL,
      (TestCommuteProofs.SpineLeaf.rename_term V L).symm⟩
  | _, _, .node _ _ l r, _, _, _, _, _, F, hF =>
    ⟨spineLike_toCtl l _ _ F.1 hF.1, spineLike_toCtl r _ _ F.2 hF.2⟩

theorem spineLike_expand (T : TestTree Φ Δ Δ) {C : Ty α} (F : T.SFill C) (hF : T.SpineOK pe F) :
    (ks : List (TKey Φ Δ)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
      (W : BoundCtx.Renaming Δ Γ) → SpineLike pe (expand T ks W) (expandF T (T.toFill F) ks W)
  | [], _, _, W => spineLike_toCtl T W W F hF
  | _ :: ks, _, _, _ => ⟨spineLike_expand T F hF ks _, spineLike_expand T F hF ks _⟩

/-- Spine leaves read off a spine-like fill. -/
@[expose] noncomputable def ofSpineLike : {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (T : ControlTree Φ Γ) → {C : Ty α} → (F : T.Fill C) → SpineLike pe T F → T.SpineFill C
  | _, _, .leaf, _, _, h => h.choose
  | _, _, .node _ _ _ l r, _, F, h => (ofSpineLike l F.1 h.1, ofSpineLike r F.2 h.2)
  | _, _, .req _ _ t, _, F, h => ofSpineLike t F h
  | _, _, .pair _ _ _ t, _, F, h => ofSpineLike t F h
  | _, _, .sum _ _ _ l r, _, F, h => (ofSpineLike l F.1 h.1, ofSpineLike r F.2 h.2)

theorem ofSpineLike_term : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → (F : T.Fill C) → (h : SpineLike pe T F) → T.spineTerm (ofSpineLike T F h) = T.term F
  | _, _, .leaf, _, _, h => h.choose_spec.2.symm
  | _, _, .node f arg _ l r, _, F, h => by
    change Tm.case _ (l.spineTerm (ofSpineLike l F.1 h.1)) (r.spineTerm (ofSpineLike r F.2 h.2)) = _
    rw [ofSpineLike_term l F.1 h.1, ofSpineLike_term r F.2 h.2]
    rfl
  | _, _, .req g a t, _, F, h => by
    change Tm.let₁ _ (t.spineTerm (ofSpineLike t F h)) = _
    rw [ofSpineLike_term t F h]
    rfl
  | _, _, .pair g a _ t, _, F, h => by
    change Tm.let₂ _ (t.spineTerm (ofSpineLike t F h)) = _
    rw [ofSpineLike_term t F h]
    rfl
  | _, _, .sum g a _ l r, _, F, h => by
    change Tm.case _ (l.spineTerm (ofSpineLike l F.1 h.1)) (r.spineTerm (ofSpineLike r F.2 h.2)) = _
    rw [ofSpineLike_term l F.1 h.1, ofSpineLike_term r F.2 h.2]
    rfl

theorem ofSpineLike_ok : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ControlTree Φ Γ) →
    {C : Ty α} → (F : T.Fill C) → (h : SpineLike pe T F) → T.SpineOK pe (ofSpineLike T F h)
  | _, _, .leaf, _, _, h => h.choose_spec.1
  | _, _, .node _ _ _ l r, _, F, h => ⟨ofSpineLike_ok l F.1 h.1, ofSpineLike_ok r F.2 h.2⟩
  | _, _, .req _ _ t, _, F, h => ofSpineLike_ok t F h
  | _, _, .pair _ _ _ t, _, F, h => ofSpineLike_ok t F h
  | _, _, .sum _ _ _ l r, _, F, h => ⟨ofSpineLike_ok l F.1 h.1, ofSpineLike_ok r F.2 h.2⟩

end Spines

section Replay

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

omit [HasEff Φ ε] in
theorem term_cast {n : Nat} {Γ : BoundCtx (Ty α) n} {T₁ T₂ : ControlTree Φ Γ}
    (h : T₁ = T₂) {C : Ty α} (F : T₁.Fill C) : T₂.term (h ▸ F) = T₁.term F := by
  subst h
  rfl

theorem spineLike_cast {n : Nat} {Γ : BoundCtx (Ty α) n} {T₁ T₂ : ControlTree Φ Γ}
    (h : T₁ = T₂) {C : Ty α} {F : T₁.Fill C} (hF : SpineLike pe T₁ F) :
    SpineLike pe T₂ (h ▸ F) := by
  subst h
  exact hF

/-- The specialized tree is the basis tree. -/
theorem basis_shape (T : TestTree Φ Δ Δ) (B : List (TKey Φ Δ)) (hnd : (B.map TKey.key).Nodup)
    (hcov : ∀ k ∈ T.keys, k ∈ B.map TKey.key) :
    rnd (expand T B (BoundCtx.Renaming.id Δ)) [] = basisTree B (BoundCtx.Renaming.id Δ) :=
  rnd_expand T B _ (fun _ _ h => h) [] (fun _ h => by cases h) rfl hnd (fun _ _ h => by cases h)
    (fun k hk => .inr (hcov k hk))

/-- **Replay into the explicit basis, for arbitrary residuals.** A test tree
with arbitrary well-typed leaf bodies is natively a fill of the basis tree. -/
theorem basis_replay (T : TestTree Φ Δ Δ) (B : List (TKey Φ Δ)) (hnd : (B.map TKey.key).Nodup)
    (hpure : ∀ k ∈ B, IsPure pe k.key.op) (hT : T.TestsPure pe)
    (hcov : ∀ k ∈ T.keys, k ∈ B.map TKey.key) {C : Ty α} (F : T.Fill C) :
    Equiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) F)
      ((basisTree B (BoundCtx.Renaming.id Δ)).term (basis_shape T B hnd hcov ▸
        rndF (expand T B (BoundCtx.Renaming.id Δ)) [] (expandF T F B (BoundCtx.Renaming.id Δ)))) C := by
  have E₁ := expand_equiv (pe := pe) T F B hpure (BoundCtx.Renaming.id Δ)
  rw [show (T.term (BoundCtx.Renaming.id Δ) F).rename (BoundCtx.Renaming.id Δ).toFun =
    T.term (BoundCtx.Renaming.id Δ) F from Tm.rename_id _] at E₁
  have E₂ := ControlNormalProofs.round_equiv (pe := pe) (expand T B (BoundCtx.Renaming.id Δ))
    (expandF T F B (BoundCtx.Renaming.id Δ)) (expand_opsOK T hT B hpure _)
  rw [term_cast]
  exact E₁.symm.trans E₂

/-- **Replay with spine leaves.** -/
theorem basis_replay_spine (T : TestTree Φ Δ Δ) (B : List (TKey Φ Δ))
    (hnd : (B.map TKey.key).Nodup) (hpure : ∀ k ∈ B, IsPure pe k.key.op) (hT : T.TestsPure pe)
    (hcov : ∀ k ∈ T.keys, k ∈ B.map TKey.key) {C : Ty α} (F : T.SFill C) (hF : T.SpineOK pe F) :
    ∃ G : (basisTree B (BoundCtx.Renaming.id Δ)).SpineFill C,
      (basisTree B (BoundCtx.Renaming.id Δ)).SpineOK pe G ∧
      Equiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFill F))
        ((basisTree B (BoundCtx.Renaming.id Δ)).spineTerm G) C := by
  have hs := spineLike_cast (basis_shape T B hnd hcov) (spineLike_rnd _ [] _
    (spineLike_expand T F hF B (BoundCtx.Renaming.id Δ)))
  refine ⟨ofSpineLike _ _ hs, ofSpineLike_ok _ _ hs, ?_⟩
  rw [ofSpineLike_term]
  exact basis_replay T B hnd hpure hT hcov (T.toFill F)

end Replay

section Basis

variable {d : Nat} {Δ : BoundCtx (Ty α) d}

/-- **Path-distinct basis.** A duplicate-free basis of pure keys gives a
path-distinct shared tree. -/
theorem keysOK_basis : (ks : List (TKey Φ Δ)) → {n : Nat} → {Γ : BoundCtx (Ty α) n} →
    (W : BoundCtx.Renaming Δ Γ) → Function.Injective W.toFun → (ps : List (Query Φ Δ)) →
    (P : TreePath Φ Γ) → P.keys = ps.map (Query.rename W) → (ks.map TKey.key).Nodup →
    (∀ k ∈ ks, k.key ∉ ps) → (∀ k ∈ ks, IsPure pe k.key.op) → (basisTree ks W).KeysOK pe P
  | [], _, _, _, _, _, _, _, _, _, _ => trivial
  | k :: ks, _, Γ, W, hW, ps, P, hP, hnd, hfresh, hpure => by
    obtain ⟨hk_ks, hnd'⟩ := List.nodup_cons.mp hnd
    have fresh' : ∀ k' ∈ ks, k'.key ∉ ps ++ [k.key] := fun k' h hmem => by
      rcases List.mem_append.mp hmem with h' | h'
      · exact hfresh k' (List.mem_cons_of_mem _ h) h'
      · rw [List.mem_singleton] at h'
        exact hk_ks (h' ▸ List.mem_map_of_mem h)
    have keys' : ∀ X : Ty α, (P.keys.map (Query.rename (BoundCtx.Renaming.succ Γ X))) ++
        [branchKey k.key.op (k.key.arg.rename W) X] =
        (ps ++ [k.key]).map (Query.rename (W.comp (BoundCtx.Renaming.succ Γ X))) := fun X => by
      rw [hP, List.map_map, List.map_append, List.map_cons, List.map_nil]
      congr 1
      · exact List.map_congr_left (fun q _ => query_rename_comp W _ q)
      · exact congrArg (· :: []) (query_rename_comp W (BoundCtx.Renaming.succ Γ X) k.key)
    have hW' : ∀ X : Ty α, Function.Injective (W.comp (BoundCtx.Renaming.succ Γ X)).toFun :=
      fun X => (Fin.succ_injective _).comp hW
    refine ⟨hpure k List.mem_cons_self, fun hm => ?_,
      keysOK_basis ks _ (hW' _) (ps ++ [k.key]) _ (keys' k.A) hnd' fresh'
        (fun k' h => hpure k' (List.mem_cons_of_mem _ h)),
      keysOK_basis ks _ (hW' _) (ps ++ [k.key]) _ (keys' k.B) hnd' fresh'
        (fun k' h => hpure k' (List.mem_cons_of_mem _ h))⟩
    rw [hP] at hm
    obtain ⟨p, hp, hpe⟩ := List.mem_map.mp hm
    exact hfresh k List.mem_cons_self (TestCommuteProofs.query_rename_injective W hW hpe ▸ hp)

omit [HasEff Φ ε] in
theorem tkey_eq {k₁ k₂ : TKey Φ Δ} (h : k₁.key = k₂.key) : k₁ = k₂ := by
  obtain ⟨q₁, A₁, B₁, h₁⟩ := k₁
  obtain ⟨q₂, A₂, B₂, h₂⟩ := k₂
  simp only at h
  subst h
  have hc : (Ty.coprod A₁ B₁ : Ty α) = .coprod A₂ B₂ := h₁.symm.trans h₂
  injection hc with hA hB
  subst hA hB
  rfl

omit [HasEff Φ ε] in
theorem keys_tkeys : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : TestTree Φ Δ Γ) →
    T.keys = T.tkeys.map TKey.key
  | _, _, .leaf => rfl
  | _, _, .node _ _ l r => by
    change _ :: (l.keys ++ r.keys) = _ :: (l.tkeys ++ r.tkeys).map TKey.key
    rw [List.map_append, keys_tkeys l, keys_tkeys r]

open Classical in
/-- The duplicate-free union of two trees' typed keys. -/
@[expose] noncomputable def unionBasis {n n' : Nat} {Γ : BoundCtx (Ty α) n}
    {Γ' : BoundCtx (Ty α) n'} (T : TestTree Φ Δ Γ) (T' : TestTree Φ Δ Γ') : List (TKey Φ Δ) :=
  (T.tkeys ++ T'.tkeys).dedup

omit [HasEff Φ ε] in
theorem unionBasis_nodup {n n' : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) n'}
    (T : TestTree Φ Δ Γ) (T' : TestTree Φ Δ Γ') : ((unionBasis T T').map TKey.key).Nodup := by
  classical
  exact (List.nodup_dedup _).map_on (fun _ _ _ _ h => tkey_eq h)

omit [HasEff Φ ε] in
theorem unionBasis_mem {n n' : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) n'}
    {T : TestTree Φ Δ Γ} {T' : TestTree Φ Δ Γ'} {k : TKey Φ Δ} :
    k ∈ unionBasis T T' ↔ k ∈ T.tkeys ∨ k ∈ T'.tkeys := by
  classical
  unfold unionBasis
  rw [List.mem_dedup, List.mem_append]

omit [HasEff Φ ε] in
theorem unionBasis_cover {n n' : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) n'}
    (T : TestTree Φ Δ Γ) (T' : TestTree Φ Δ Γ') :
    (∀ k ∈ T.keys, k ∈ (unionBasis T T').map TKey.key) ∧
      (∀ k ∈ T'.keys, k ∈ (unionBasis T T').map TKey.key) := by
  constructor
  · intro k hk
    rw [keys_tkeys] at hk
    obtain ⟨tk, htk, rfl⟩ := List.mem_map.mp hk
    exact List.mem_map_of_mem (unionBasis_mem.mpr (.inl htk))
  · intro k hk
    rw [keys_tkeys] at hk
    obtain ⟨tk, htk, rfl⟩ := List.mem_map.mp hk
    exact List.mem_map_of_mem (unionBasis_mem.mpr (.inr htk))

theorem unionBasis_pure {n n' : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) n'}
    (T : TestTree Φ Δ Γ) (T' : TestTree Φ Δ Γ') (hP : T.TestsPure pe) (hP' : T'.TestsPure pe) :
    ∀ k ∈ unionBasis T T', IsPure pe k.key.op := by
  intro k hk
  rcases unionBasis_mem.mp hk with h | h
  · exact (TestTreeProofs.keys_spec T hP k.key (by rw [keys_tkeys]; exact List.mem_map_of_mem h)).1
  · exact (TestTreeProofs.keys_spec T' hP' k.key (by rw [keys_tkeys]; exact List.mem_map_of_mem h)).1

/-- **Completeness for different test trees over an explicit basis, with
spine leaves.** -/
theorem basis_iff (hps : PureSum (α := α) (Φ := Φ) pe) (T T' : TestTree Φ Δ Δ) {C : Ty α}
    (F : T.SFill C) (F' : T'.SFill C) (hP : T.TestsPure pe) (hP' : T'.TestsPure pe)
    (hF : T.SpineOK pe F) (hF' : T'.SpineOK pe F') :
    AbortEquiv pe Γ₀ Δ (T.term (BoundCtx.Renaming.id Δ) (T.toFill F))
        (T'.term (BoundCtx.Renaming.id Δ) (T'.toFill F')) C ↔
      ValidAt pe (T.derivation (BoundCtx.Renaming.id Δ) (T.toFill F))
        (T'.derivation (BoundCtx.Renaming.id Δ) (T'.toFill F')) := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  let B := unionBasis T T'
  have hnd := unionBasis_nodup T T'
  have hpure := unionBasis_pure T T' hP hP'
  obtain ⟨hcov, hcov'⟩ := unionBasis_cover T T'
  obtain ⟨G, hG, E⟩ := basis_replay_spine T B hnd hpure hP hcov F hF
  obtain ⟨G', hG', E'⟩ := basis_replay_spine T' B hnd hpure hP' hcov' F' hF'
  have hk : (basisTree B (BoundCtx.Renaming.id Δ)).KeysOK pe .root :=
    keysOK_basis B _ (fun _ _ h => h) [] .root rfl hnd (fun _ _ h => by cases h) hpure
  have valid : ValidAt pe ((basisTree B (BoundCtx.Renaming.id Δ)).spineDerivation G)
      ((basisTree B (BoundCtx.Renaming.id Δ)).spineDerivation G') :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans
        (validAt_of_abortEquiv _ (T.derivation _ (T.toFill F)) (.equiv E.symm)) h)
      (validAt_of_abortEquiv _ _ (.equiv E'))
  have core := (ControlSpineProofs.spine_iff hps _ G G' hk hG hG').mpr valid
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

end Basis

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.TestBasisProofs
