module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Disp.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Pin.Leaf

/-! # Completeness for uniformly dispatched shape trees

The comparison runs under a symbolic-pin closure `SCtx`, by strong induction
on the total number of tests and requests, every finite child counted:
- **A test first** (either side). If its typed key is known, its value is an
  injection of a shape symbol renamed into the current context
  (`kn_val`); the test is natively that branch's child, renamed
  (`prune_inl`/`prune_inr`, by `known_subst` and `disp_reify_sub` at the
  renaming `relocR`). Otherwise the other program is wrapped in the same
  pure test by pure-case eta (`eta_insert`), and each shape of each summand
  is compared under the fresh pin `pinL`/`pinR`, one shape at a time
  (`chain`), with run premises by one-step descent (`step_pinL`/`_pinR`).
- **A whole-shape dispatch first** (`ptest_first`): a known key is pruned
  by its whole shape symbol (`disp_at`); otherwise the other program is
  wrapped by pure-let eta (`eta_let`) and each shape is compared under the
  fresh pin `SCtx.pin` (`step_pin`).
- **Two requests**: at a realized environment the observed heads agree, and
  each reply shape is compared under `req` (`step_req`, `chain`).
- **Returns**: `leaf_leaf`, `leaf_req` (`ShapeTree.Pin.Leaf`).
Every pin added is fresh, so realization applies at the leaves.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispTreeProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ClosureProofs (shapes mem_shapes upd upd_self upd_ne)
open FreeReqProofs (FQuery liftF Inputs)
open ShapeTreeProofs (SCtx SGoal runs_eq le_sum_mem)
open TreePruneProofs (leafRename bind_rename)
open MixedProofs (cpullEnv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

section Tree

omit [HasEff Φ ε] in
theorem typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : DispTree Φ Γ) → (F : T.Fill C) →
    HasType Φ Γ₀ Γ (T.term F) C
  | _, _, .leaf, F => (bindDerivation F.q F.deriv).toHasType
  | _, _, .test _ _ harg htrg l r, F =>
    .case (FreeReqProofs.op_typed htrg harg)
      (ShapeDispProofs.disp_typed _ (fun s => typed (l s) (F.1 s)))
      (ShapeDispProofs.disp_typed _ (fun s => typed (r s) (F.2 s)))
  | _, _, .req _ _ ha k, F =>
    .let₁ (.op ha) (ShapeDispProofs.disp_typed _ (fun s => typed (k s) (F s)))
  | _, _, .ptest _ _ ha k, F =>
    .let₁ (.op ha) (ShapeDispProofs.disp_typed _ (fun s => typed (k s) (F s)))

/-- A typing derivation of a tree's program. -/
@[expose] noncomputable def der {n : Nat} {Γ : BoundCtx (Ty α) n} (T : DispTree Φ Γ) (F : T.Fill C) :
    Derivation Φ Γ₀ Γ (T.term F) C :=
  Classical.choice (Derivation.ofHasType (typed T F))

/-- A tree read over a renamed context. -/
@[expose] def rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    DispTree Φ Γ → BoundCtx.Renaming Γ Γ' → DispTree Φ Γ'
  | _, _, _, _, .leaf, _ => .leaf
  | _, _, _, _, .test f arg harg htrg l r, W =>
      .test f (arg.rename W.toFun) (harg.rename W) htrg (fun s => rename (l s) (s.extendRen W)) (fun s => rename (r s) (s.extendRen W))
  | _, _, _, _, .req g a ha k, W => .req g (a.rename W.toFun) (ha.rename W) (fun s => rename (k s) (s.extendRen W))
  | _, _, _, _, .ptest f a ha k, W =>
      .ptest f (a.rename W.toFun) (ha.rename W) (fun s => rename (k s) (s.extendRen W))

/-- A fill read over a renamed context. -/
@[expose] noncomputable def fillRename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Γ' : BoundCtx (Ty α) m} → (T : DispTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → {C : Ty α} →
    T.Fill C → (rename T W).Fill C
  | _, _, _, _, .leaf, W, _, F => leafRename W F
  | _, _, _, _, .test _ _ _ _ l r, W, _, F =>
      (fun s => fillRename (l s) (s.extendRen W) (F.1 s), fun s => fillRename (r s) (s.extendRen W) (F.2 s))
  | _, _, _, _, .req _ _ _ k, W, _, F => fun s => fillRename (k s) (s.extendRen W) (F s)
  | _, _, _, _, .ptest _ _ _ k, W, _, F => fun s => fillRename (k s) (s.extendRen W) (F s)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem disp_rename (R : Ty α) {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') (k : (s : Shape R) → Tm Empty Φ (s.extend Γ).1) :
    (Shape.disp R Γ k).rename (W.up R).toFun = Shape.disp R Γ' (fun s => (k s).rename (s.extendRen W).toFun) := by
  rw [← Tm.bsubst_bv_eq_rename (W.up _).toFun,
    show (fun i => Tm.bv ((W.up R).toFun i)) = Tm.upSub (fun i => (Tm.bv (W.toFun i) : Tm Empty Φ _)) from
      funext fun i => Fin.cases rfl (fun _ => rfl) i,
    ShapeDispProofs.disp_bsubst]
  congr 1
  funext s
  rw [← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr (fun x => ShapeTreeProofs.extSub_ren s W x) _

omit [HasEff Φ ε] in
theorem term_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : DispTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → {C : Ty α} → (F : T.Fill C) →
      (rename T W).term (fillRename T W F) = (T.term F).rename W.toFun
  | _, _, _, _, .leaf, W, _, F => (bind_rename W F.q F.body).symm
  | _, _, Γ, Γ', .test f arg _ (A := A) (B := B) _ l r, W, _, F => by
    have hl : (fun s => (rename (l s) (s.extendRen W)).term (fillRename (l s) _ (F.1 s))) =
        fun s => ((l s).term (F.1 s)).rename (s.extendRen W).toFun :=
      funext fun s => term_rename (l s) _ (F.1 s)
    have hr : (fun s => (rename (r s) (s.extendRen W)).term (fillRename (r s) _ (F.2 s))) =
        fun s => ((r s).term (F.2 s)).rename (s.extendRen W).toFun :=
      funext fun s => term_rename (r s) _ (F.2 s)
    change Tm.case (.op f (arg.rename W.toFun))
        (Shape.disp A Γ' (fun s => (rename (l s) (s.extendRen W)).term (fillRename (l s) _ (F.1 s))))
        (Shape.disp B Γ' (fun s => (rename (r s) (s.extendRen W)).term (fillRename (r s) _ (F.2 s)))) =
      Tm.case (.op f (arg.rename W.toFun))
        ((Shape.disp A Γ (fun s => (l s).term (F.1 s))).rename (W.up A).toFun)
        ((Shape.disp B Γ (fun s => (r s).term (F.2 s))).rename (W.up B).toFun)
    rw [disp_rename, disp_rename, hl, hr]
  | _, _, Γ, Γ', .req g a _ k, W, _, F => by
    have hk : (fun s => (rename (k s) (s.extendRen W)).term (fillRename (k s) _ (F s))) =
        fun s => ((k s).term (F s)).rename (s.extendRen W).toFun :=
      funext fun s => term_rename (k s) _ (F s)
    change Tm.let₁ (.op g (a.rename W.toFun))
        (Shape.disp _ Γ' (fun s => (rename (k s) (s.extendRen W)).term (fillRename (k s) _ (F s)))) =
      Tm.let₁ (.op g (a.rename W.toFun))
        ((Shape.disp _ Γ (fun s => (k s).term (F s))).rename (W.up (instrTrg (τ := Ty α) g)).toFun)
    rw [disp_rename, hk]
  | _, _, Γ, Γ', .ptest g a _ k, W, _, F => by
    have hk : (fun s => (rename (k s) (s.extendRen W)).term (fillRename (k s) _ (F s))) =
        fun s => ((k s).term (F s)).rename (s.extendRen W).toFun :=
      funext fun s => term_rename (k s) _ (F s)
    change Tm.let₁ (.op g (a.rename W.toFun))
        (Shape.disp _ Γ' (fun s => (rename (k s) (s.extendRen W)).term (fillRename (k s) _ (F s)))) =
      Tm.let₁ (.op g (a.rename W.toFun))
        ((Shape.disp _ Γ (fun s => (k s).term (F s))).rename (W.up (instrTrg (τ := Ty α) g)).toFun)
    rw [disp_rename, hk]

theorem opsOK_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : DispTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → T.OpsOK pe → (rename T W).OpsOK pe
  | _, _, _, _, .leaf, _, h => h
  | _, _, _, _, .test _ _ _ _ l r, W, h => by
    obtain ⟨hf, ⟨v, rfl⟩, hl, hr⟩ := h
    exact ⟨hf, ⟨v.rename W, MixedProofs.Free.rename_term W v⟩, fun s => opsOK_rename (l s) _ (hl s),
      fun s => opsOK_rename (r s) _ (hr s)⟩
  | _, _, _, _, .req _ _ _ k, W, h => by
    obtain ⟨hg, ⟨v, rfl⟩, hk⟩ := h
    exact ⟨hg, ⟨v.rename W, MixedProofs.Free.rename_term W v⟩, fun s => opsOK_rename (k s) _ (hk s)⟩
  | _, _, _, _, .ptest _ _ _ k, W, h => by
    obtain ⟨hg, hT, ⟨v, rfl⟩, hk⟩ := h
    exact ⟨hg, hT, ⟨v.rename W, MixedProofs.Free.rename_term W v⟩, fun s => opsOK_rename (k s) _ (hk s)⟩

theorem retOK_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : DispTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → (F : T.Fill C) → T.RetOK pe F →
      (rename T W).RetOK pe (fillRename T W F)
  | _, _, _, _, .leaf, W, F, h => ClosureProofs.retLeaf_rename W F h
  | _, _, _, _, .test _ _ _ _ l r, _, F, h =>
    ⟨fun s => retOK_rename (l s) _ (F.1 s) (h.1 s), fun s => retOK_rename (r s) _ (F.2 s) (h.2 s)⟩
  | _, _, _, _, .req _ _ _ k, _, F, h => fun s => retOK_rename (k s) _ (F s) (h s)
  | _, _, _, _, .ptest _ _ _ k, _, F, h => fun s => retOK_rename (k s) _ (F s) (h s)

omit [HasEff Φ ε] in
/-- The number of tests and requests, every child of every shape counted. -/
@[expose] def size : {n : Nat} → {Γ : BoundCtx (Ty α) n} → DispTree Φ Γ → Nat
  | _, _, .leaf => 0
  | _, _, .test _ _ _ (A := A) (B := B) _ l r =>
      ((shapes A).map fun s => size (l s)).sum + ((shapes B).map fun s => size (r s)).sum + 1
  | _, _, .req g _ _ k => ((shapes (instrTrg (τ := Ty α) g)).map fun s => size (k s)).sum + 1
  | _, _, .ptest f _ _ k => ((shapes (instrTrg (τ := Ty α) f)).map fun s => size (k s)).sum + 1

omit [HasEff Φ ε] in
theorem size_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : DispTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → size (rename T W) = size T
  | _, _, _, _, .leaf, _ => rfl
  | _, _, _, _, .test _ _ _ (A := A) (B := B) _ l r, W => by
    change ((shapes A).map fun s => size (rename (l s) (s.extendRen W))).sum +
      ((shapes B).map fun s => size (rename (r s) (s.extendRen W))).sum + 1 = _
    rw [show (fun s => size (rename (l s) (s.extendRen W))) = fun s => size (l s) from
        funext fun s => size_rename (l s) _,
      show (fun s => size (rename (r s) (s.extendRen W))) = fun s => size (r s) from
        funext fun s => size_rename (r s) _]
    rfl
  | _, _, _, _, .req g _ _ k, W => by
    change ((shapes (instrTrg (τ := Ty α) g)).map fun s => size (rename (k s) (s.extendRen W))).sum + 1 = _
    rw [show (fun s => size (rename (k s) (s.extendRen W))) = fun s => size (k s) from
      funext fun s => size_rename (k s) _]
    rfl
  | _, _, _, _, .ptest g _ _ k, W => by
    change ((shapes (instrTrg (τ := Ty α) g)).map fun s => size (rename (k s) (s.extendRen W))).sum + 1 = _
    rw [show (fun s => size (rename (k s) (s.extendRen W))) = fun s => size (k s) from
      funext fun s => size_rename (k s) _]
    rfl

omit [HasEff Φ ε] in
theorem size_l {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (arg : Tm Empty Φ n)
    (harg : HasType Φ Γ₀ Γ arg (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) (l : (s : Shape A) → DispTree Φ (s.extend Γ).2)
    (r : (s : Shape B) → DispTree Φ (s.extend Γ).2) (s : Shape A) :
    size (l s) < size (DispTree.test f arg harg htrg l r) := by
  have := le_sum_mem (List.mem_map_of_mem (f := fun s => size (l s)) (mem_shapes s))
  change _ < _ + _ + 1
  omega

omit [HasEff Φ ε] in
theorem size_r {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (arg : Tm Empty Φ n)
    (harg : HasType Φ Γ₀ Γ arg (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) (l : (s : Shape A) → DispTree Φ (s.extend Γ).2)
    (r : (s : Shape B) → DispTree Φ (s.extend Γ).2) (s : Shape B) :
    size (r s) < size (DispTree.test f arg harg htrg l r) := by
  have := le_sum_mem (List.mem_map_of_mem (f := fun s => size (r s)) (mem_shapes s))
  change _ < _ + _ + 1
  omega

omit [HasEff Φ ε] in
theorem size_k {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (a : Tm Empty Φ n)
    (ha : HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) g))
    (k : (s : Shape (instrTrg (τ := Ty α) g)) → DispTree Φ (s.extend Γ).2) (s : Shape (instrTrg (τ := Ty α) g)) :
    size (k s) < size (DispTree.req g a ha k) :=
  Nat.lt_succ_of_le (le_sum_mem (List.mem_map_of_mem (mem_shapes s)))

omit [HasEff Φ ε] in
theorem size_p {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (a : Tm Empty Φ n)
    (ha : HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) f))
    (k : (s : Shape (instrTrg (τ := Ty α) f)) → DispTree Φ (s.extend Γ).2) (s : Shape (instrTrg (τ := Ty α) f)) :
    size (k s) < size (DispTree.ptest f a ha k) :=
  Nat.lt_succ_of_le (le_sum_mem (List.mem_map_of_mem (mem_shapes s)))

end Tree

section Reloc

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- `relocate` for renamings: the base slots by `f`, the shape's atoms by `g`. -/
@[expose] def relocR : {R : Ty α} → (s : Shape R) → {n n' m : Nat} → (Γ : BoundCtx (Ty α) n) →
    (Γ' : BoundCtx (Ty α) n') → {Θ : BoundCtx (Ty α) m} → BoundCtx.Renaming Γ' Θ →
      BoundCtx.Renaming (s.extend Γ).2 Θ → BoundCtx.Renaming (s.extend Γ').2 Θ
  | _, .atom _, n, _, _, _, _, _, f, g =>
      ⟨Fin.cases (g.toFun ⟨0, Nat.succ_pos n⟩) f.toFun, fun i => by
        cases i using Fin.cases with
        | zero => exact g.typed ⟨0, Nat.succ_pos n⟩
        | succ i => exact f.typed i⟩
  | _, .unit, _, _, _, _, _, _, f, _ => f
  | _, .pair s₁ s₂, _, _, _, Γ, Γ', _, f, g =>
      relocR s₁ (s₂.extend Γ).2 (s₂.extend Γ').2 (relocR s₂ Γ Γ' f ((s₁.weaken (s₂.extend Γ).2).comp g)) g
  | _, .inl s, _, _, _, Γ, Γ', _, f, g => relocR s Γ Γ' f g
  | _, .inr s, _, _, _, Γ, Γ', _, f, g => relocR s Γ Γ' f g

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem relocR_bv : {R : Ty α} → (s : Shape R) → {n n' m : Nat} → (Γ : BoundCtx (Ty α) n) →
    (Γ' : BoundCtx (Ty α) n') → {Θ : BoundCtx (Ty α) m} → (f : BoundCtx.Renaming Γ' Θ) →
    (g : BoundCtx.Renaming (s.extend Γ).2 Θ) → ∀ x,
      (Tm.bv ((relocR s Γ Γ' f g).toFun x) : Tm Empty Φ m) =
        ShapeDispProofs.relocate s Γ Γ' (fun i => .bv (f.toFun i)) (fun i => .bv (g.toFun i)) x
  | _, .atom _, _, _, _, _, _, _, _, _, x => Fin.cases rfl (fun _ => rfl) x
  | _, .unit, _, _, _, _, _, _, _, _, _ => rfl
  | _, .pair s₁ s₂, _, _, _, Γ, Γ', _, f, g, x => by
    change Tm.bv ((relocR s₁ _ _ (relocR s₂ Γ Γ' f ((s₁.weaken (s₂.extend Γ).2).comp g)) g).toFun x) =
      ShapeDispProofs.relocate s₁ _ _ (ShapeDispProofs.relocate s₂ Γ Γ' (fun i => .bv (f.toFun i))
        (fun i => .bv (g.toFun ((s₁.weaken (s₂.extend Γ).2).toFun i)))) (fun i => .bv (g.toFun i)) x
    rw [relocR_bv s₁, show (fun i => (Tm.bv ((relocR s₂ Γ Γ' f ((s₁.weaken (s₂.extend Γ).2).comp g)).toFun i) :
        Tm Empty Φ _)) = ShapeDispProofs.relocate s₂ Γ Γ' (fun i => .bv (f.toFun i))
          (fun i => .bv (g.toFun ((s₁.weaken (s₂.extend Γ).2).toFun i))) from funext (relocR_bv s₂ Γ Γ' f _)]
  | _, .inl s, _, _, _, Γ, Γ', _, f, g, x => relocR_bv s Γ Γ' f g x
  | _, .inr s, _, _, _, Γ, Γ', _, f, g, x => relocR_bv s Γ Γ' f g x

end Reloc

section Known

/-- A shape symbol, read through a renaming into `Γ`. -/
@[expose] def SymOf {n : Nat} (Γ : BoundCtx (Ty α) n) (A : Ty α) (u : Tm Empty Φ n) : Prop :=
  ∃ (m : Nat) (Γ' : BoundCtx (Ty α) m) (s : Shape A) (W : BoundCtx.Renaming (s.extend Γ').2 Γ),
    u = ((s.symbol Γ').term : Tm Empty Φ _).rename W.toFun

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem symOf_rename {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m} {A : Ty α}
    {u : Tm Empty Φ n} (h : SymOf Γ A u) (W : BoundCtx.Renaming Γ Γ') : SymOf Γ' A (u.rename W.toFun) := by
  obtain ⟨k, Γ'', s, V, rfl⟩ := h
  exact ⟨k, Γ'', s, V.comp W, Tm.rename_comp _ _ _⟩

/-- A known value is a whole shape symbol of the call's result type. -/
@[expose] def KnownVal {n : Nat} (Γ : BoundCtx (Ty α) n) (f : Φ) (v : Tm Empty Φ n) : Prop :=
  SymOf Γ (instrTrg (τ := Ty α) f) v

omit [HasEff Φ ε] in
theorem knownVal_rename {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m} {f : Φ}
    {v : Tm Empty Φ n} (h : KnownVal Γ f v) (W : BoundCtx.Renaming Γ Γ') : KnownVal Γ' f (v.rename W.toFun) :=
  symOf_rename h W

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- A shape symbol of a sum is an injection of a summand's shape symbol. -/
theorem symOf_coprod {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {v : Tm Empty Φ n}
    (h : SymOf Γ (.coprod A B) v) : (∃ u, v = .inl u ∧ SymOf Γ A u) ∨ (∃ u, v = .inr u ∧ SymOf Γ B u) := by
  obtain ⟨m, Γ', s, W, rfl⟩ := h
  cases s with
  | inl s => exact .inl ⟨_, rfl, ⟨m, Γ', s, W, rfl⟩⟩
  | inr s => exact .inr ⟨_, rfl, ⟨m, Γ', s, W, rfl⟩⟩

private theorem lift_known {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') {Kn : List (FQuery Φ pe Γ × Tm Empty Φ n)}
    (h : ∀ p ∈ Kn, KnownVal Γ p.1.op p.2) : ∀ p ∈ liftF W Kn, KnownVal Γ' p.1.op p.2 := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact knownVal_rename (h q hq) W

theorem kn_val : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : SCtx Φ pe Δ C Γ) →
    ∀ p ∈ c.kn, KnownVal Γ p.1.op p.2
  | _, _, .root, _, h => by cases h
  | _, _, .req (Γ := Γ) c _ _ _ s _ _, p, h => lift_known (s.weaken Γ) (kn_val c) p h
  | _, _, .pinL (Γ := Γ) c _ _ (A := A) (B := B) htrg s _ _ _ _, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact lift_known (s.weaken Γ) (kn_val c) p h
    · rw [List.mem_singleton] at h
      subst h
      change SymOf _ (instrTrg (τ := Ty α) _) _
      rw [htrg]
      exact ⟨_, Γ, .inl s, BoundCtx.Renaming.id _, (Tm.rename_id _).symm⟩
  | _, _, .pinR (Γ := Γ) c _ _ (A := A) (B := B) htrg _ _ s _ _, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact lift_known (s.weaken Γ) (kn_val c) p h
    · rw [List.mem_singleton] at h
      subst h
      change SymOf _ (instrTrg (τ := Ty α) _) _
      rw [htrg]
      exact ⟨_, Γ, .inr s, BoundCtx.Renaming.id _, (Tm.rename_id _).symm⟩
  | _, _, .pin (Γ := Γ) c _ _ s _ _, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact lift_known (s.weaken Γ) (kn_val c) p h
    · rw [List.mem_singleton] at h
      subst h
      exact ⟨_, Γ, s, BoundCtx.Renaming.id _, (Tm.rename_id _).symm⟩

private theorem lift_pure {n m : Nat} {Γ : BoundCtx (Ty α) n} {Γ' : BoundCtx (Ty α) m}
    (W : BoundCtx.Renaming Γ Γ') {Kn : List (FQuery Φ pe Γ × Tm Empty Φ n)} (P : Φ → Prop)
    (h : ∀ p ∈ Kn, P p.1.op) : ∀ p ∈ liftF W Kn, P p.1.op := by
  intro p hp
  obtain ⟨q, hq, rfl⟩ := List.mem_map.mp hp
  exact h q hq

theorem kn_pure : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (c : SCtx Φ pe Δ C Γ) → c.OK pe →
    ∀ p ∈ c.kn, IsPure pe p.1.op
  | _, _, .root, _, _, h => by cases h
  | _, _, .req (Γ := Γ) c _ _ _ s _ _, hc, p, h => lift_pure (s.weaken Γ) _ (kn_pure c hc.2.1) p h
  | _, _, .pinL (Γ := Γ) c _ _ _ s _ _ _ _, hc, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact lift_pure (s.weaken Γ) _ (kn_pure c hc.2) p h
    · rw [List.mem_singleton] at h
      subst h
      exact hc.1
  | _, _, .pinR (Γ := Γ) c _ _ _ _ _ s _ _, hc, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact lift_pure (s.weaken Γ) _ (kn_pure c hc.2) p h
    · rw [List.mem_singleton] at h
      subst h
      exact hc.1
  | _, _, .pin (Γ := Γ) c _ _ s _ _, hc, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact lift_pure (s.weaken Γ) _ (kn_pure c hc.2.2) p h
    · rw [List.mem_singleton] at h
      subst h
      exact hc.1

/-- The dispatch at a renamed shape symbol is that shape's branch, renamed. -/
theorem disp_at {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} {u : Tm Empty Φ n} (hu : SymOf Γ A u)
    {L : (s : Shape A) → Tm Empty Φ (s.extend Γ).1} (hL : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (L s) C) :
    HasType Φ Γ₀ Γ u A ∧ Pure pe u ∧ ∃ (s₀ : Shape A) (V : BoundCtx.Renaming (s₀.extend Γ).2 Γ),
      Equiv pe Γ₀ Γ ((Shape.disp A Γ L).instantiate u) ((L s₀).rename V.toFun) C := by
  obtain ⟨m, Γ', s₀, W, rfl⟩ := hu
  refine ⟨((s₀.symbol Γ').derivation.toHasType).rename W, by
    rw [← Symbol.rename_term]; exact Bool.BoolProofs.symbol_pure _, s₀, relocR s₀ Γ' Γ (BoundCtx.Renaming.id Γ) W, ?_⟩
  let V := relocR s₀ Γ' Γ (BoundCtx.Renaming.id Γ) W
  let θ : Fin (s₀.extend Γ).1 → Tm Empty Φ n := fun x => .bv (V.toFun x)
  have hθ : LocallyNameless.PureTypedSubst pe Γ₀ (s₀.extend Γ).2 Γ θ :=
    ⟨fun i => by have := V.typed i; exact this ▸ .bv, fun _ => .bv⟩
  have hθr : θ = ShapeDispProofs.relocate s₀ Γ' Γ (fun i => .bv i) (fun i => .bv (W.toFun i)) :=
    funext (relocR_bv s₀ Γ' Γ (BoundCtx.Renaming.id Γ) W)
  have E := ShapeDispProofs.disp_reify_sub (pe := pe) A hL s₀ θ hθ
  have e₁ : (Shape.disp A Γ L).instantiate (((s₀.symbol Γ').term : Tm Empty Φ _).rename W.toFun) =
      (Shape.disp A Γ L).bsubst
        (Fin.cases (((s₀.symbol Γ).term : Tm Empty Φ _).bsubst θ) (fun i => θ ((s₀.weaken Γ).toFun i))) := by
    unfold Tm.instantiate
    refine Tm.bsubst_congr (fun i => ?_) _
    cases i using Fin.cases with
    | zero =>
      change _ = ((s₀.symbol Γ).term : Tm Empty Φ _).bsubst θ
      rw [hθr, ShapeDispProofs.relocate_symbol, Tm.bsubst_bv_eq_rename]
      rfl
    | succ i =>
      change Tm.bv i = θ ((s₀.weaken Γ).toFun i)
      rw [hθr, ShapeDispProofs.relocate_weaken]
  rw [e₁, ← Tm.bsubst_bv_eq_rename]
  exact E

/-- **Pure-case eta.** A term is the same under a pure test whose branches
dispatch both payloads and ignore them. -/
theorem eta_insert {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) (hf : IsPure pe f) {t : Tm Empty Φ n}
    (ht : HasType Φ Γ₀ Γ t C) :
    AbortEquiv pe Γ₀ Γ t (.case (.op f arg.term) (Shape.disp A Γ (fun s => t.rename (s.weaken Γ).toFun))
      (Shape.disp B Γ (fun s => t.rename (s.weaken Γ).toFun))) C := by
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) := (opDerivation htrg arg.derivation).toHasType
  have E := TestTreeProofs.case_insert (.op hf (PureAtomProofs.free_pure arg)) te ht
  have ho : ∀ {R : Ty α} (s : Shape R), s.open Γ (t.rename Fin.succ) = t.rename (s.weaken Γ).toFun := by
    intro R s
    unfold Shape.open
    rw [Tm.bsubst_rename]
    exact (Tm.bsubst_congr (fun _ => rfl) t).trans (Tm.bsubst_bv_eq_rename _ _)
  have hA : AbortEquiv pe Γ₀ (Γ.snoc A) (t.rename Fin.succ)
      (Shape.disp A Γ (fun s => s.open Γ (t.rename Fin.succ))) C :=
    ShapeDispProofs.disp_eta (pe := pe) A (ht.rename (BoundCtx.Renaming.succ Γ A))
  have hB : AbortEquiv pe Γ₀ (Γ.snoc B) (t.rename Fin.succ)
      (Shape.disp B Γ (fun s => s.open Γ (t.rename Fin.succ))) C :=
    ShapeDispProofs.disp_eta (pe := pe) B (ht.rename (BoundCtx.Renaming.succ Γ B))
  rw [show (fun s : Shape A => s.open Γ (t.rename Fin.succ)) = fun s => t.rename (s.weaken Γ).toFun from
    funext fun s => ho s] at hA
  rw [show (fun s : Shape B => s.open Γ (t.rename Fin.succ)) = fun s => t.rename (s.weaken Γ).toFun from
    funext fun s => ho s] at hB
  exact (Refinement.equiv E.symm).trans (Refinement.case (Refinement.refl te) hA hB)

/-- **Pure-let eta.** A term is the same under a pure call bound and
dispatched at every shape of its result, each branch ignoring it. -/
theorem eta_let {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f))
    (hf : IsPure pe f) {t : Tm Empty Φ n} (ht : HasType Φ Γ₀ Γ t C) :
    AbortEquiv pe Γ₀ Γ t (.let₁ (.op f arg.term)
      (Shape.disp (instrTrg (τ := Ty α) f) Γ (fun s => t.rename (s.weaken Γ).toFun))) C := by
  let T := instrTrg (τ := Ty α) f
  have te : HasType Φ Γ₀ Γ (.op f arg.term) T := .op arg.derivation.toHasType
  have hp : Pure pe (Tm.op f arg.term : Tm Empty Φ n) := .op hf (PureAtomProofs.free_pure arg)
  have tl : HasType Φ Γ₀ (Γ.snoc T) (t.rename Fin.succ) C := ht.rename (BoundCtx.Renaming.succ Γ T)
  have E : Equiv pe Γ₀ Γ (.let₁ (.op f arg.term) (t.rename Fin.succ)) t C := by
    have := Equiv.letBeta hp te tl
    rwa [show (t.rename Fin.succ).instantiate (.op f arg.term) = t from ShapeDispProofs.lift_inst t _] at this
  have ho : ∀ (s : Shape T), s.open Γ (t.rename Fin.succ) = t.rename (s.weaken Γ).toFun := by
    intro s
    unfold Shape.open
    rw [Tm.bsubst_rename]
    exact (Tm.bsubst_congr (fun _ => rfl) t).trans (Tm.bsubst_bv_eq_rename _ _)
  have hD : AbortEquiv pe Γ₀ (Γ.snoc T) (t.rename Fin.succ)
      (Shape.disp T Γ (fun s => s.open Γ (t.rename Fin.succ))) C :=
    ShapeDispProofs.disp_eta (pe := pe) T tl
  rw [show (fun s : Shape T => s.open Γ (t.rename Fin.succ)) = fun s => t.rename (s.weaken Γ).toFun from
    funext fun s => ho s] at hD
  exact (Refinement.equiv E.symm).trans (Refinement.let₁ (Refinement.refl te) hD)

end Known

section Steps

/-- One-step descent through a left pin. -/
theorem step_pinL {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (f : Φ)
    (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f)) {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (hf : IsPure pe f) (s : Shape A) (K : (s' : Shape A) → Tm Empty Φ (s'.extend Γ).1)
    (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C) (R : Tm Empty Φ (n + 1))
    (dR : HasType Φ Γ₀ (Γ.snoc B) R C) {k₁ k₂ : (s' : Shape A) → Tm Empty Φ (s'.extend Γ).1}
    (hk₁ : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (k₁ s') C) (hk₂ : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (k₂ s') C)
    {R₁ R₂ : Tm Empty Φ (n + 1)} (hR₁ : HasType Φ Γ₀ (Γ.snoc B) R₁ C) (hR₂ : HasType Φ Γ₀ (Γ.snoc B) R₂ C)
    (D₁ : Derivation Φ Γ₀ Γ (.case (.op f arg.term) (Shape.disp A Γ k₁) R₁) C)
    (D₂ : Derivation Φ Γ₀ Γ (.case (.op f arg.term) (Shape.disp A Γ k₂) R₂) C)
    (H : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → Inputs ρ →
      SCtx.compat pe ch c ρ → mrun (choiceModel pe ch) D₁ ρ = mrun (choiceModel pe ch) D₂ ρ)
    (e₁ : Derivation Φ Γ₀ (s.extend Γ).2 (k₁ s) C) (e₂ : Derivation Φ Γ₀ (s.extend Γ).2 (k₂ s) C) :
    ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) (s.extend Γ).2, Separated ρ → Inputs ρ →
      SCtx.compat pe ch (c.pinL f arg htrg s K dK R dR) ρ →
        mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ := by
  intro ch htot ρ sep inp hcp
  obtain ⟨hcp, hpin⟩ := hcp
  have sep' := MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep
  have inp' := MixedProofs.inputEnv_pull (s.weaken Γ) inp
  let dD₁ : Derivation Φ Γ₀ _ (Shape.disp A Γ k₁) C :=
    Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed A hk₁))
  let dD₂ : Derivation Φ Γ₀ _ (Shape.disp A Γ k₂) C :=
    Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed A hk₂))
  let dR₁ : Derivation Φ Γ₀ _ R₁ C := Classical.choice (Derivation.ofHasType hR₁)
  let dR₂ : Derivation Φ Γ₀ _ R₂ C := Classical.choice (Derivation.ofHasType hR₂)
  have run := (runs_eq (.case (opDerivation htrg arg.derivation) dD₁ dR₁) D₁ ch htot _ sep').trans
    ((H ch htot _ sep' inp' hcp).trans (runs_eq D₂ (.case (opDerivation htrg arg.derivation) dD₂ dR₂) ch htot _ sep'))
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot _ hpin
  rw [FreeReqProofs.mrun_query_inlF htrg arg _ dR₁ _ pinned,
    FreeReqProofs.mrun_query_inlF htrg arg _ dR₂ _ pinned] at run
  let o₁ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp A Γ k₁)) C :=
    Classical.choice (Derivation.ofHasType (s.open_typed dD₁.toHasType))
  let o₂ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp A Γ k₂)) C :=
    Classical.choice (Derivation.ofHasType (s.open_typed dD₂.toHasType))
  have p₁ := ShapeReplyProofs.mrun_open_pull htot s dD₁ o₁ ρ sep
  have p₂ := ShapeReplyProofs.mrun_open_pull htot s dD₂ o₂ ρ sep
  have r₁ := ShapeDispProofs.disp_reify (pe := pe) A hk₁ s
  have r₂ := ShapeDispProofs.disp_reify (pe := pe) A hk₂ s
  exact (ReplyQueryProofs.choiceRuns_of_abortEquiv e₁ o₁ (.equiv r₁.symm) ch htot ρ sep).trans
    (p₁.trans (run.trans (p₂.symm.trans
      (ReplyQueryProofs.choiceRuns_of_abortEquiv o₂ e₂ (.equiv r₂) ch htot ρ sep))))

/-- One-step descent through a right pin. -/
theorem step_pinR {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (f : Φ)
    (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f)) {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (hf : IsPure pe f) (L : Tm Empty Φ (n + 1)) (dL : HasType Φ Γ₀ (Γ.snoc A) L C) (s : Shape B)
    (K : (s' : Shape B) → Tm Empty Φ (s'.extend Γ).1) (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C)
    {k₁ k₂ : (s' : Shape B) → Tm Empty Φ (s'.extend Γ).1}
    (hk₁ : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (k₁ s') C) (hk₂ : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (k₂ s') C)
    {L₁ L₂ : Tm Empty Φ (n + 1)} (hL₁ : HasType Φ Γ₀ (Γ.snoc A) L₁ C) (hL₂ : HasType Φ Γ₀ (Γ.snoc A) L₂ C)
    (D₁ : Derivation Φ Γ₀ Γ (.case (.op f arg.term) L₁ (Shape.disp B Γ k₁)) C)
    (D₂ : Derivation Φ Γ₀ Γ (.case (.op f arg.term) L₂ (Shape.disp B Γ k₂)) C)
    (H : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → Inputs ρ →
      SCtx.compat pe ch c ρ → mrun (choiceModel pe ch) D₁ ρ = mrun (choiceModel pe ch) D₂ ρ)
    (e₁ : Derivation Φ Γ₀ (s.extend Γ).2 (k₁ s) C) (e₂ : Derivation Φ Γ₀ (s.extend Γ).2 (k₂ s) C) :
    ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) (s.extend Γ).2, Separated ρ → Inputs ρ →
      SCtx.compat pe ch (c.pinR f arg htrg L dL s K dK) ρ →
        mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ := by
  intro ch htot ρ sep inp hcp
  obtain ⟨hcp, hpin⟩ := hcp
  have sep' := MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep
  have inp' := MixedProofs.inputEnv_pull (s.weaken Γ) inp
  let dD₁ : Derivation Φ Γ₀ _ (Shape.disp B Γ k₁) C :=
    Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed B hk₁))
  let dD₂ : Derivation Φ Γ₀ _ (Shape.disp B Γ k₂) C :=
    Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed B hk₂))
  let dL₁ : Derivation Φ Γ₀ _ L₁ C := Classical.choice (Derivation.ofHasType hL₁)
  let dL₂ : Derivation Φ Γ₀ _ L₂ C := Classical.choice (Derivation.ofHasType hL₂)
  have run := (runs_eq (.case (opDerivation htrg arg.derivation) dL₁ dD₁) D₁ ch htot _ sep').trans
    ((H ch htot _ sep' inp' hcp).trans (runs_eq D₂ (.case (opDerivation htrg arg.derivation) dL₂ dD₂) ch htot _ sep'))
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot _ hpin
  rw [FreeReqProofs.mrun_query_inrF htrg arg dL₁ _ _ pinned,
    FreeReqProofs.mrun_query_inrF htrg arg dL₂ _ _ pinned] at run
  let o₁ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp B Γ k₁)) C :=
    Classical.choice (Derivation.ofHasType (s.open_typed dD₁.toHasType))
  let o₂ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp B Γ k₂)) C :=
    Classical.choice (Derivation.ofHasType (s.open_typed dD₂.toHasType))
  have p₁ := ShapeReplyProofs.mrun_open_pull htot s dD₁ o₁ ρ sep
  have p₂ := ShapeReplyProofs.mrun_open_pull htot s dD₂ o₂ ρ sep
  have r₁ := ShapeDispProofs.disp_reify (pe := pe) B hk₁ s
  have r₂ := ShapeDispProofs.disp_reify (pe := pe) B hk₂ s
  exact (ReplyQueryProofs.choiceRuns_of_abortEquiv e₁ o₁ (.equiv r₁.symm) ch htot ρ sep).trans
    (p₁.trans (run.trans (p₂.symm.trans
      (ReplyQueryProofs.choiceRuns_of_abortEquiv o₂ e₂ (.equiv r₂) ch htot ρ sep))))

/-- One-step descent through a whole-shape pin. -/
theorem step_pin {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (f : Φ)
    (arg : Free Φ pe Γ (instrSrc (τ := Ty α) f)) (hf : IsPure pe f) (hT : ¬ ProdTy (instrTrg (τ := Ty α) f))
    (s : Shape (instrTrg (τ := Ty α) f)) (K : (s' : Shape (instrTrg (τ := Ty α) f)) → Tm Empty Φ (s'.extend Γ).1)
    (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C)
    {k₁ k₂ : (s' : Shape (instrTrg (τ := Ty α) f)) → Tm Empty Φ (s'.extend Γ).1}
    (hk₁ : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (k₁ s') C) (hk₂ : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (k₂ s') C)
    (D₁ : Derivation Φ Γ₀ Γ (.let₁ (.op f arg.term) (Shape.disp _ Γ k₁)) C)
    (D₂ : Derivation Φ Γ₀ Γ (.let₁ (.op f arg.term) (Shape.disp _ Γ k₂)) C)
    (H : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → Inputs ρ →
      SCtx.compat pe ch c ρ → mrun (choiceModel pe ch) D₁ ρ = mrun (choiceModel pe ch) D₂ ρ)
    (e₁ : Derivation Φ Γ₀ (s.extend Γ).2 (k₁ s) C) (e₂ : Derivation Φ Γ₀ (s.extend Γ).2 (k₂ s) C) :
    ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) (s.extend Γ).2, Separated ρ → Inputs ρ →
      SCtx.compat pe ch (c.pin f arg s K dK) ρ →
        mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ := by
  intro ch htot ρ sep inp hcp
  obtain ⟨hcp, hpin⟩ := hcp
  have sep' := MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep
  have inp' := MixedProofs.inputEnv_pull (s.weaken Γ) inp
  let dD₁ : Derivation Φ Γ₀ _ (Shape.disp _ Γ k₁) C :=
    Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ hk₁))
  let dD₂ : Derivation Φ Γ₀ _ (Shape.disp _ Γ k₂) C :=
    Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ hk₂))
  have run := (runs_eq (.let₁ (.op (f := f) arg.derivation) dD₁) D₁ ch htot _ sep').trans
    ((H ch htot _ sep' inp' hcp).trans (runs_eq D₂ (.let₁ (.op (f := f) arg.derivation) dD₂) ch htot _ sep'))
  have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hT _ hpin
  rw [ShapeTreeProofs.mrun_let_pinned arg _ _ pinned, ShapeTreeProofs.mrun_let_pinned arg _ _ pinned] at run
  let o₁ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp _ Γ k₁)) C :=
    Classical.choice (Derivation.ofHasType (s.open_typed dD₁.toHasType))
  let o₂ : Derivation Φ Γ₀ _ (s.open Γ (Shape.disp _ Γ k₂)) C :=
    Classical.choice (Derivation.ofHasType (s.open_typed dD₂.toHasType))
  have p₁ := ShapeReplyProofs.mrun_open_pull htot s dD₁ o₁ ρ sep
  have p₂ := ShapeReplyProofs.mrun_open_pull htot s dD₂ o₂ ρ sep
  have r₁ := ShapeDispProofs.disp_reify (pe := pe) _ hk₁ s
  have r₂ := ShapeDispProofs.disp_reify (pe := pe) _ hk₂ s
  exact (ReplyQueryProofs.choiceRuns_of_abortEquiv e₁ o₁ (.equiv r₁.symm) ch htot ρ sep).trans
    (p₁.trans (run.trans (p₂.symm.trans
      (ReplyQueryProofs.choiceRuns_of_abortEquiv o₂ e₂ (.equiv r₂) ch htot ρ sep))))

/-- One-step descent through a request. -/
theorem step_req {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (g : Φ) (hg : ¬ IsPure pe g)
    {a : Tm Empty Φ n} (ha : HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) g)) (hp : Pure pe a)
    (hpc : ProdCalls (α := α) pe a) (s : Shape (instrTrg (τ := Ty α) g))
    (K : (s' : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s'.extend Γ).1)
    (dK : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C)
    {k₁ k₂ : (s' : Shape (instrTrg (τ := Ty α) g)) → Tm Empty Φ (s'.extend Γ).1}
    (hk₁ : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (k₁ s') C) (hk₂ : ∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (k₂ s') C)
    (D₁ : Derivation Φ Γ₀ Γ (.let₁ (.op g a) (Shape.disp _ Γ k₁)) C)
    (D₂ : Derivation Φ Γ₀ Γ (.let₁ (.op g a) (Shape.disp _ Γ k₂)) C)
    (H : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → Inputs ρ →
      SCtx.compat pe ch c ρ → mrun (choiceModel pe ch) D₁ ρ = mrun (choiceModel pe ch) D₂ ρ)
    (e₁ : Derivation Φ Γ₀ (s.extend Γ).2 (k₁ s) C) (e₂ : Derivation Φ Γ₀ (s.extend Γ).2 (k₂ s) C) :
    ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) (s.extend Γ).2, Separated ρ → Inputs ρ →
      SCtx.compat pe ch (c.req g a ha s K dK) ρ →
        mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ := by
  intro ch htot ρ sep inp hcp
  have sep' := MixedProofs.separated_pull _ (Shape.weaken_injective s Γ) sep
  have inp' := MixedProofs.inputEnv_pull (s.weaken Γ) inp
  let dD₁ : Derivation Φ Γ₀ _ (Shape.disp _ Γ k₁) C :=
    Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ hk₁))
  let dD₂ : Derivation Φ Γ₀ _ (Shape.disp _ Γ k₂) C :=
    Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ hk₂))
  let da : Derivation Φ Γ₀ Γ a _ := Classical.choice (Derivation.ofHasType ha)
  have run := (runs_eq (.let₁ (.op (f := g) da) dD₁) D₁ ch htot _ sep').trans
    ((H ch htot _ sep' inp' hcp).trans (runs_eq D₂ (.let₁ (.op (f := g) da) dD₂) ch htot _ sep'))
  exact FreeReqProofs.shape_runsT htot hg da hp hpc hk₁ hk₂ dD₁ dD₂ s e₁ e₂ rfl rfl ρ sep run

open Classical in
/-- **Shape by shape.** A family of branches is exchanged one shape at a
time, every other shape held at any typed term. -/
theorem chain {R : Ty α} {n : Nat} {Γ : BoundCtx (Ty α) n}
    (G : ((s : Shape R) → Tm Empty Φ (s.extend Γ).1) → Tm Empty Φ d)
    (hG : ∀ K : (s : Shape R) → Tm Empty Φ (s.extend Γ).1,
      (∀ s, HasType Φ Γ₀ (s.extend Γ).2 (K s) C) → HasType Φ Γ₀ Δ (G K) C)
    {k₁ k₂ : (s : Shape R) → Tm Empty Φ (s.extend Γ).1}
    (hk₁ : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k₁ s) C) (hk₂ : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (k₂ s) C)
    (h : ∀ (s : Shape R) (K : (s : Shape R) → Tm Empty Φ (s.extend Γ).1),
      (∀ s', HasType Φ Γ₀ (s'.extend Γ).2 (K s') C) →
        AbortEquiv pe Γ₀ Δ (G (upd K s (k₁ s))) (G (upd K s (k₂ s))) C) :
    AbortEquiv pe Γ₀ Δ (G k₁) (G k₂) C := by
  let M : List (Shape R) → (s : Shape R) → Tm Empty Φ (s.extend Γ).1 :=
    fun l s => if s ∈ l then k₂ s else k₁ s
  have hM : ∀ l s, HasType Φ Γ₀ (s.extend Γ).2 (M l s) C := fun l s => by
    by_cases hs : s ∈ l
    · simp only [M, hs, ↓reduceIte]; exact hk₂ s
    · simp only [M, hs, ↓reduceIte]; exact hk₁ s
  have key : ∀ l, AbortEquiv pe Γ₀ Δ (G k₁) (G (M l)) C := by
    intro l
    induction l with
    | nil =>
      have e : M [] = k₁ := funext fun s => by simp [M]
      rw [e]
      exact Refinement.refl (hG k₁ hk₁)
    | cons s l ih =>
      by_cases hs : s ∈ l
      · have e : M (s :: l) = M l := funext fun s' => by
          by_cases e : s' = s
          · subst e; simp [M, hs]
          · simp [M, e]
        rw [e]
        exact ih
      · have e₁ : M l = upd (M l) s (k₁ s) := funext fun s' => by
          by_cases e : s = s'
          · subst e; rw [upd_self]; simp [M, hs]
          · rw [upd_ne _ _ e]
        have e₂ : M (s :: l) = upd (M l) s (k₂ s) := funext fun s' => by
          by_cases e : s = s'
          · subst e; rw [upd_self]; simp [M]
          · rw [upd_ne _ _ e]; simp [M, Ne.symm e]
        have hh := h s (M l) (hM l)
        rw [← e₁, ← e₂] at hh
        exact ih.trans hh
  have e : M (shapes R) = k₂ := funext fun s => by simp [M, mem_shapes s]
  rw [← e]
  exact key _

end Steps

section Main

/-- Descent from a repaired equivalence of two fills. -/
theorem desc_abort {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (hc : c.OK pe)
    {t u : Tm Empty Φ n} (e₁ : Derivation Φ Γ₀ Γ t C) (e₂ : Derivation Φ Γ₀ Γ u C)
    (h : AbortEquiv pe Γ₀ Δ (c.fill t) (c.fill u) C) :
    ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      SCtx.compat pe ch c ρ → mrun (choiceModel pe ch) e₁ ρ = mrun (choiceModel pe ch) e₂ ρ :=
  let D₁ : Derivation Φ Γ₀ Δ (c.fill t) C :=
    Classical.choice (Derivation.ofHasType (SCtx.fill_typed c e₁.toHasType))
  let D₂ : Derivation Φ Γ₀ Δ (c.fill u) C :=
    Classical.choice (Derivation.ofHasType (SCtx.fill_typed c e₂.toHasType))
  SCtx.desc c hc e₁ e₂ D₁ D₂ (fun ch htot ρ sep => ReplyQueryProofs.choiceRuns_of_abortEquiv D₁ D₂ h ch htot ρ sep)

/-- The induction statement. -/
@[expose] def Stmt (pe : ε) (N : Nat) : Prop :=
  ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (S₁ : DispTree Φ Γ) (F₁ : S₁.Fill C)
    (S₂ : DispTree Φ Γ) (F₂ : S₂.Fill C), size S₁ + size S₂ = N → S₁.OpsOK pe → S₂.OpsOK pe →
      S₁.RetOK pe F₁ → S₂.RetOK pe F₂ → SGoal pe c (S₁.term F₁) (S₂.term F₂)

/-- A test first, against anything: pruned by its known symbol if its typed
key is known, inserted as a fresh pin otherwise. -/
theorem test_first {N : Nat} (ih : ∀ m < N, Stmt (Δ := Δ) (C := C) (Φ := Φ) pe m) {n : Nat}
    {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (f : Φ) (arg : Tm Empty Φ n)
    (harg : HasType Φ Γ₀ Γ arg (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (l : (s : Shape A) → DispTree Φ (s.extend Γ).2) (r : (s : Shape B) → DispTree Φ (s.extend Γ).2)
    (F₁ : (DispTree.test f arg harg htrg l r).Fill C) (S₂ : DispTree Φ Γ) (F₂ : S₂.Fill C)
    (hN : size (DispTree.test f arg harg htrg l r) + size S₂ = N)
    (h₁ : (DispTree.test f arg harg htrg l r).OpsOK pe) (h₂ : S₂.OpsOK pe)
    (r₁ : (DispTree.test f arg harg htrg l r).RetOK pe F₁) (r₂ : S₂.RetOK pe F₂) :
    SGoal pe c ((DispTree.test f arg harg htrg l r).term F₁) (S₂.term F₂) := by
  let Lt : (s : Shape A) → Tm Empty Φ (s.extend Γ).1 := fun s => (l s).term (F₁.1 s)
  let Rt : (s : Shape B) → Tm Empty Φ (s.extend Γ).1 := fun s => (r s).term (F₁.2 s)
  have hLt : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (Lt s) C := fun s => typed (l s) (F₁.1 s)
  have hRt : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (Rt s) C := fun s => typed (r s) (F₁.2 s)
  have hDA : HasType Φ Γ₀ (Γ.snoc A) (Shape.disp A Γ Lt) C := ShapeDispProofs.disp_typed A hLt
  have hDB : HasType Φ Γ₀ (Γ.snoc B) (Shape.disp B Γ Rt) C := ShapeDispProofs.disp_typed B hRt
  obtain ⟨v, rfl⟩ : ∃ w : Free Φ pe Γ (instrSrc (τ := Ty α) f), w.term = arg := h₁.2.1
  have te : HasType Φ Γ₀ Γ (.op f v.term) (.coprod A B) := (opDerivation htrg v.derivation).toHasType
  by_cases hpin : (⟨f, v⟩ : FQuery Φ pe Γ) ∈ c.kn.map Prod.fst
  · intro hc hd d₁ d₂ H
    obtain ⟨⟨q, v⟩, hp, hq⟩ := List.mem_map.mp hpin
    change q = _ at hq
    subst hq
    have hv₀ : SymOf Γ (.coprod A B) v := by
      have := kn_val c _ hp
      change SymOf Γ (instrTrg (τ := Ty α) f) v at this
      rwa [htrg] at this
    have hv := symOf_coprod hv₀
    let Z : Tm Empty Φ (n + 1) :=
      .case (.bv 0) (Tm.underBinder (Shape.disp A Γ Lt)) (Tm.underBinder (Shape.disp B Γ Rt))
    have hZ : HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) f)) Z C := by
      have h0 : HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) f)) (.bv 0) (.coprod A B) :=
        (congrArg (HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) f)) (.bv 0)) htrg).mp .bv
      exact .case h0 hDA.underBinder hDB.underBinder
    have hZi : ∀ e, Z.instantiate e = .case e (Shape.disp A Γ Lt) (Shape.disp B Γ Rt) := by
      intro e
      unfold Tm.instantiate
      change Tm.case e (Tm.bsubst _ (Tm.underBinder _)) (Tm.bsubst _ (Tm.underBinder _)) = _
      rw [ShapeTreeProofs.underBinder_inst, ShapeTreeProofs.underBinder_inst]
    have E := ShapeTreeProofs.known_subst c hc hp hZ
    rw [hZi, hZi] at E
    rcases hv with ⟨u, rfl, hu⟩ | ⟨u, rfl, hu⟩
    · obtain ⟨tu, pu, s₀, V, hE⟩ := disp_at (pe := pe) hu hLt
      have red : Equiv pe Γ₀ Γ (.case (.inl u) (Shape.disp A Γ Lt) (Shape.disp B Γ Rt))
          ((Lt s₀).rename V.toFun) C :=
        (Equiv.caseBetaL tu hDA hDB).trans ((Equiv.letBeta pu tu hDA).trans hE)
      have N₀ : AbortEquiv pe Γ₀ Δ (c.fill ((DispTree.test f v.term harg htrg l r).term F₁))
          (c.fill ((Lt s₀).rename V.toFun)) C := E.trans (SCtx.fill_abort c (.equiv red))
      have ih' := ih _ (by rw [size_rename]; have := size_l f _ harg htrg l r s₀; omega) c
        (rename (l s₀) V) (fillRename (l s₀) V (F₁.1 s₀)) S₂ F₂ rfl (opsOK_rename _ _ (h₁.2.2.1 s₀)) h₂
        (retOK_rename _ _ _ (r₁.1 s₀)) r₂
      rw [term_rename] at ih'
      let D : Derivation Φ Γ₀ Γ ((Lt s₀).rename V.toFun) C :=
        Classical.choice (Derivation.ofHasType ((hLt s₀).rename V))
      exact N₀.trans (ih' hc hd D d₂ (fun ch htot ρ sep inp hcp =>
        (desc_abort c hc D d₁ (AbortEquiv.symm N₀) ch htot ρ sep hcp).trans (H ch htot ρ sep inp hcp)))
    · obtain ⟨tu, pu, s₀, V, hE⟩ := disp_at (pe := pe) hu hRt
      have red : Equiv pe Γ₀ Γ (.case (.inr u) (Shape.disp A Γ Lt) (Shape.disp B Γ Rt))
          ((Rt s₀).rename V.toFun) C :=
        (Equiv.caseBetaR tu hDA hDB).trans ((Equiv.letBeta pu tu hDB).trans hE)
      have N₀ : AbortEquiv pe Γ₀ Δ (c.fill ((DispTree.test f v.term harg htrg l r).term F₁))
          (c.fill ((Rt s₀).rename V.toFun)) C := E.trans (SCtx.fill_abort c (.equiv red))
      have ih' := ih _ (by rw [size_rename]; have := size_r f _ harg htrg l r s₀; omega) c
        (rename (r s₀) V) (fillRename (r s₀) V (F₁.2 s₀)) S₂ F₂ rfl (opsOK_rename _ _ (h₁.2.2.2 s₀)) h₂
        (retOK_rename _ _ _ (r₁.2 s₀)) r₂
      rw [term_rename] at ih'
      let D : Derivation Φ Γ₀ Γ ((Rt s₀).rename V.toFun) C :=
        Classical.choice (Derivation.ofHasType ((hRt s₀).rename V))
      exact N₀.trans (ih' hc hd D d₂ (fun ch htot ρ sep inp hcp =>
        (desc_abort c hc D d₁ (AbortEquiv.symm N₀) ch htot ρ sep hcp).trans (H ch htot ρ sep inp hcp)))
  · intro hc hd d₁ d₂ H
    have hT := typed S₂ F₂
    let Tw : {R : Ty α} → (s : Shape R) → Tm Empty Φ (s.extend Γ).1 :=
      fun s => (S₂.term F₂).rename (s.weaken Γ).toFun
    have hTw : ∀ {R : Ty α} (s : Shape R), HasType Φ Γ₀ (s.extend Γ).2 (Tw s) C :=
      fun s => hT.rename (s.weaken Γ)
    have hDAw : HasType Φ Γ₀ (Γ.snoc A) (Shape.disp A Γ (fun s => Tw s)) C :=
      ShapeDispProofs.disp_typed A (fun s => hTw s)
    have hDBw : HasType Φ Γ₀ (Γ.snoc B) (Shape.disp B Γ (fun s => Tw s)) C :=
      ShapeDispProofs.disp_typed B (fun s => hTw s)
    have Eeta := eta_insert f v htrg h₁.1 hT
    let Deta : Derivation Φ Γ₀ Γ (.case (.op f v.term) (Shape.disp A Γ (fun s => Tw s))
        (Shape.disp B Γ (fun s => Tw s))) C := Classical.choice (Derivation.ofHasType (.case te hDAw hDBw))
    have H' : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → Inputs ρ →
        SCtx.compat pe ch c ρ → mrun (choiceModel pe ch) d₁ ρ = mrun (choiceModel pe ch) Deta ρ :=
      fun ch htot ρ sep inp hcp => (H ch htot ρ sep inp hcp).trans
        (ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ Deta Eeta ch htot ρ sep)
    have Lchain := chain (Δ := Δ) (pe := pe)
      (G := fun K => c.fill (.case (.op f v.term) (Shape.disp A Γ K) (Shape.disp B Γ Rt)))
      (fun K hK => SCtx.fill_typed c (.case te (ShapeDispProofs.disp_typed A hK) hDB)) hLt (fun s => hTw s)
      (fun s K hK => by
        have IH := ih _ (by rw [size_rename]; have := size_l f _ harg htrg l r s; omega)
          (c.pinL f v htrg s K hK (Shape.disp B Γ Rt) hDB) (l s) (F₁.1 s)
          (rename S₂ (s.weaken Γ)) (fillRename S₂ _ F₂) rfl (h₁.2.2.1 s) (opsOK_rename S₂ _ h₂)
          (r₁.1 s) (retOK_rename S₂ _ F₂ r₂)
        rw [term_rename] at IH
        let e₂ : Derivation Φ Γ₀ (s.extend Γ).2 (Tw s) C := Classical.choice (Derivation.ofHasType (hTw s))
        exact IH ⟨h₁.1, hc⟩ ⟨hpin, hd⟩ (der (l s) (F₁.1 s)) e₂
          (step_pinL c f v htrg h₁.1 s K hK _ hDB hLt (fun s => hTw s) hDB hDBw d₁ Deta H'
            (der (l s) (F₁.1 s)) e₂))
    have Rchain := chain (Δ := Δ) (pe := pe)
      (G := fun K => c.fill (.case (.op f v.term) (Shape.disp A Γ (fun s => Tw s)) (Shape.disp B Γ K)))
      (fun K hK => SCtx.fill_typed c (.case te hDAw (ShapeDispProofs.disp_typed B hK))) hRt (fun s => hTw s)
      (fun s K hK => by
        have IH := ih _ (by rw [size_rename]; have := size_r f _ harg htrg l r s; omega)
          (c.pinR f v htrg _ hDAw s K hK) (r s) (F₁.2 s)
          (rename S₂ (s.weaken Γ)) (fillRename S₂ _ F₂) rfl (h₁.2.2.2 s) (opsOK_rename S₂ _ h₂)
          (r₁.2 s) (retOK_rename S₂ _ F₂ r₂)
        rw [term_rename] at IH
        let e₂ : Derivation Φ Γ₀ (s.extend Γ).2 (Tw s) C := Classical.choice (Derivation.ofHasType (hTw s))
        exact IH ⟨h₁.1, hc⟩ ⟨hpin, hd⟩ (der (r s) (F₁.2 s)) e₂
          (step_pinR c f v htrg h₁.1 _ hDAw s K hK hRt (fun s => hTw s) hDA hDAw d₁ Deta H'
            (der (r s) (F₁.2 s)) e₂))
    exact Lchain.trans (Rchain.trans (SCtx.fill_abort c (AbortEquiv.symm Eeta)))

/-- A whole-shape pure dispatch first, against anything: pruned by its known
symbol if its typed key is known, inserted as a fresh whole-shape pin
otherwise. -/
theorem ptest_first {N : Nat} (ih : ∀ m < N, Stmt (Δ := Δ) (C := C) (Φ := Φ) pe m) {n : Nat}
    {Γ : BoundCtx (Ty α) n} (c : SCtx Φ pe Δ C Γ) (f : Φ) (arg : Tm Empty Φ n)
    (harg : HasType Φ Γ₀ Γ arg (instrSrc (τ := Ty α) f))
    (k : (s : Shape (instrTrg (τ := Ty α) f)) → DispTree Φ (s.extend Γ).2)
    (F₁ : (DispTree.ptest f arg harg k).Fill C) (S₂ : DispTree Φ Γ) (F₂ : S₂.Fill C)
    (hN : size (DispTree.ptest f arg harg k) + size S₂ = N)
    (h₁ : (DispTree.ptest f arg harg k).OpsOK pe) (h₂ : S₂.OpsOK pe)
    (r₁ : (DispTree.ptest f arg harg k).RetOK pe F₁) (r₂ : S₂.RetOK pe F₂) :
    SGoal pe c ((DispTree.ptest f arg harg k).term F₁) (S₂.term F₂) := by
  let T := instrTrg (τ := Ty α) f
  let Kt : (s : Shape T) → Tm Empty Φ (s.extend Γ).1 := fun s => (k s).term (F₁ s)
  have hKt : ∀ s, HasType Φ Γ₀ (s.extend Γ).2 (Kt s) C := fun s => typed (k s) (F₁ s)
  have hD : HasType Φ Γ₀ (Γ.snoc T) (Shape.disp T Γ Kt) C := ShapeDispProofs.disp_typed T hKt
  obtain ⟨v, rfl⟩ : ∃ w : Free Φ pe Γ (instrSrc (τ := Ty α) f), w.term = arg := h₁.2.2.1
  have te : HasType Φ Γ₀ Γ (.op f v.term) T := .op v.derivation.toHasType
  by_cases hpin : (⟨f, v⟩ : FQuery Φ pe Γ) ∈ c.kn.map Prod.fst
  · intro hc hd d₁ d₂ H
    obtain ⟨⟨q, u⟩, hp, hq⟩ := List.mem_map.mp hpin
    change q = _ at hq
    subst hq
    have hu : SymOf Γ T u := kn_val c _ hp
    let Z : Tm Empty Φ (n + 1) := .let₁ (.bv 0) (Tm.underBinder (Shape.disp T Γ Kt))
    have hZ : HasType Φ Γ₀ (Γ.snoc T) Z C := .let₁ .bv hD.underBinder
    have hZi : ∀ e, Z.instantiate e = .let₁ e (Shape.disp T Γ Kt) := by
      intro e
      unfold Tm.instantiate
      change Tm.let₁ e (Tm.bsubst _ (Tm.underBinder _)) = _
      rw [ShapeTreeProofs.underBinder_inst]
    have E := ShapeTreeProofs.known_subst c hc hp hZ
    rw [hZi, hZi] at E
    obtain ⟨tu, pu, s₀, V, hE⟩ := disp_at (pe := pe) hu hKt
    have red : Equiv pe Γ₀ Γ (.let₁ u (Shape.disp T Γ Kt)) ((Kt s₀).rename V.toFun) C :=
      (Equiv.letBeta pu tu hD).trans hE
    have N₀ : AbortEquiv pe Γ₀ Δ (c.fill ((DispTree.ptest f v.term harg k).term F₁))
        (c.fill ((Kt s₀).rename V.toFun)) C := E.trans (SCtx.fill_abort c (.equiv red))
    have ih' := ih _ (by rw [size_rename]; have := size_p f _ harg k s₀; omega) c
      (rename (k s₀) V) (fillRename (k s₀) V (F₁ s₀)) S₂ F₂ rfl (opsOK_rename _ _ (h₁.2.2.2 s₀)) h₂
      (retOK_rename _ _ _ (r₁ s₀)) r₂
    rw [term_rename] at ih'
    let D : Derivation Φ Γ₀ Γ ((Kt s₀).rename V.toFun) C :=
      Classical.choice (Derivation.ofHasType ((hKt s₀).rename V))
    exact N₀.trans (ih' hc hd D d₂ (fun ch htot ρ sep inp hcp =>
      (desc_abort c hc D d₁ (AbortEquiv.symm N₀) ch htot ρ sep hcp).trans (H ch htot ρ sep inp hcp)))
  · intro hc hd d₁ d₂ H
    have hT := typed S₂ F₂
    let Tw : {R : Ty α} → (s : Shape R) → Tm Empty Φ (s.extend Γ).1 :=
      fun s => (S₂.term F₂).rename (s.weaken Γ).toFun
    have hTw : ∀ {R : Ty α} (s : Shape R), HasType Φ Γ₀ (s.extend Γ).2 (Tw s) C :=
      fun s => hT.rename (s.weaken Γ)
    have hDw : HasType Φ Γ₀ (Γ.snoc T) (Shape.disp T Γ (fun s => Tw s)) C :=
      ShapeDispProofs.disp_typed T (fun s => hTw s)
    have Eeta := eta_let f v h₁.1 hT
    let Deta : Derivation Φ Γ₀ Γ (.let₁ (.op f v.term) (Shape.disp T Γ (fun s => Tw s))) C :=
      Classical.choice (Derivation.ofHasType (.let₁ te hDw))
    have H' : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ → Inputs ρ →
        SCtx.compat pe ch c ρ → mrun (choiceModel pe ch) d₁ ρ = mrun (choiceModel pe ch) Deta ρ :=
      fun ch htot ρ sep inp hcp => (H ch htot ρ sep inp hcp).trans
        (ReplyQueryProofs.choiceRuns_of_abortEquiv d₂ Deta Eeta ch htot ρ sep)
    have Pchain := chain (Δ := Δ) (pe := pe)
      (G := fun K => c.fill (.let₁ (.op f v.term) (Shape.disp T Γ K)))
      (fun K hK => SCtx.fill_typed c (.let₁ te (ShapeDispProofs.disp_typed T hK))) hKt (fun s => hTw s)
      (fun s K hK => by
        have IH := ih _ (by rw [size_rename]; have := size_p f _ harg k s; omega)
          (c.pin f v s K hK) (k s) (F₁ s)
          (rename S₂ (s.weaken Γ)) (fillRename S₂ _ F₂) rfl (h₁.2.2.2 s) (opsOK_rename S₂ _ h₂)
          (r₁ s) (retOK_rename S₂ _ F₂ r₂)
        rw [term_rename] at IH
        let e₂ : Derivation Φ Γ₀ (s.extend Γ).2 (Tw s) C := Classical.choice (Derivation.ofHasType (hTw s))
        exact IH ⟨h₁.1, h₁.2.1, hc⟩ ⟨hpin, hd⟩ (der (k s) (F₁ s)) e₂
          (step_pin c f v h₁.1 h₁.2.1 s K hK hKt (fun s => hTw s) d₁ Deta H' (der (k s) (F₁ s)) e₂))
    exact Pchain.trans (SCtx.fill_abort c (AbortEquiv.symm Eeta))

theorem main (hpi : PureInhabited (α := α) (Φ := Φ) pe) : ∀ N, Stmt (Δ := Δ) (C := C) (Φ := Φ) pe N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n Γ c S₁ F₁ S₂ F₂ hN h₁ h₂ r₁ r₂
  cases S₁ with
  | test f arg harg htrg l r => exact test_first ih c f arg harg htrg l r F₁ S₂ F₂ hN h₁ h₂ r₁ r₂
  | ptest f arg harg k => exact ptest_first ih c f arg harg k F₁ S₂ F₂ hN h₁ h₂ r₁ r₂
  | leaf =>
    cases S₂ with
    | ptest f arg harg k =>
      exact ShapeTreeProofs.sgoal_symm
        (ptest_first ih c f arg harg k F₂ .leaf F₁ (by rw [← hN]; omega) h₂ h₁ r₂ r₁)
    | test f arg harg htrg l r =>
      exact ShapeTreeProofs.sgoal_symm
        (test_first ih c f arg harg htrg l r F₂ .leaf F₁ (by rw [← hN]; omega) h₂ h₁ r₂ r₁)
    | leaf => exact ShapeTreeProofs.leaf_leaf hpi c F₁ F₂ r₁ r₂
    | req g a ha k =>
      obtain ⟨v, rfl⟩ := h₂.2.1
      exact ShapeTreeProofs.leaf_req hpi c F₁ r₁ h₂.1 v.derivation (PureAtomProofs.free_pure v)
        (FreeReqProofs.free_prodCalls v) (Classical.choice (Derivation.ofHasType
          (ShapeDispProofs.disp_typed _ fun s => typed (k s) (F₂ s))))
  | req g a ha k₁ =>
    cases S₂ with
    | ptest f arg harg k =>
      exact ShapeTreeProofs.sgoal_symm
        (ptest_first ih c f arg harg k F₂ (.req g a ha k₁) F₁ (by rw [← hN]; omega) h₂ h₁ r₂ r₁)
    | test f arg harg htrg l r =>
      exact ShapeTreeProofs.sgoal_symm
        (test_first ih c f arg harg htrg l r F₂ (.req g a ha k₁) F₁ (by rw [← hN]; omega) h₂ h₁ r₂ r₁)
    | leaf =>
      obtain ⟨v, rfl⟩ := h₁.2.1
      exact ShapeTreeProofs.sgoal_symm (ShapeTreeProofs.leaf_req hpi c F₂ r₂ h₁.1 v.derivation
        (PureAtomProofs.free_pure v) (FreeReqProofs.free_prodCalls v)
        (Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ fun s => typed (k₁ s) (F₁ s)))))
    | req g' a' ha' k₂ =>
      intro hc hd d₁ d₂ H
      obtain ⟨v₁, rfl⟩ := h₁.2.1
      obtain ⟨v₂, rfl⟩ := h₂.2.1
      let D₁ : Derivation Φ Γ₀ _ (Shape.disp _ Γ (fun s => (k₁ s).term (F₁ s))) C :=
        Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ fun s => typed (k₁ s) (F₁ s)))
      let D₂ : Derivation Φ Γ₀ _ (Shape.disp _ Γ (fun s => (k₂ s).term (F₂ s))) C :=
        Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ fun s => typed (k₂ s) (F₂ s)))
      rcases FreeReqProofs.input_env (Φ := Φ) Γ with ⟨ρ, sep, inp⟩ | hdead
      · obtain ⟨ch', htot', hcp⟩ := SCtx.realize hpi c hd ρ sep inp
        have run := (runs_eq (.let₁ (.op (f := g) v₁.derivation) D₁) d₁ ch' htot' ρ sep).trans
          ((H ch' htot' ρ sep inp hcp).trans (runs_eq d₂ (.let₁ (.op (f := g') v₂.derivation) D₂) ch' htot' ρ sep))
        rw [FreeReqProofs.mrun_req h₁.1 v₁.derivation D₁ ρ (FreeReqProofs.mrun_free ch' v₁ ρ),
          FreeReqProofs.mrun_req h₂.1 v₂.derivation D₂ ρ (FreeReqProofs.mrun_free ch' v₂ ρ)] at run
        obtain ⟨hgg, hx⟩ := ClosureProofs.heads run
        subst hgg
        have hv := FreeReqProofs.free_eval_injective sep inp (eq_of_heq hx)
        subst hv
        exact chain (Δ := Δ) (pe := pe) (G := fun K => c.fill (.let₁ (.op g v₁.term) (Shape.disp _ Γ K)))
          (fun K hK => SCtx.fill_typed c (.let₁ (.op ha)
            (ShapeDispProofs.disp_typed _ hK)))
          (fun s => typed (k₁ s) (F₁ s)) (fun s => typed (k₂ s) (F₂ s))
          (fun s K hK => ih _ (by
              have := size_k g _ ha k₁ s
              have := size_k g _ ha' k₂ s
              omega) (c.req g v₁.term ha s K hK) (k₁ s) (F₁ s) (k₂ s) (F₂ s) rfl (h₁.2.2 s) (h₂.2.2 s)
            (r₁ s) (r₂ s)
            ⟨h₁.1, hc, PureAtomProofs.free_pure v₁, FreeReqProofs.free_prodCalls v₁⟩ hd
            (der (k₁ s) (F₁ s)) (der (k₂ s) (F₂ s))
            (step_req c g h₁.1 ha (PureAtomProofs.free_pure v₁) (FreeReqProofs.free_prodCalls v₁) s K hK (fun s => typed (k₁ s) (F₁ s)) (fun s => typed (k₂ s) (F₂ s))
              d₁ d₂ H (der (k₁ s) (F₁ s)) (der (k₂ s) (F₂ s))))
      · exact SCtx.fill_abort c (DeadReplyProofs.dead_collapse hdead d₁ d₂)

/-- **Completeness for uniformly dispatched shape trees.** -/
theorem disp_iff (hpi : PureInhabited (α := α) (Φ := Φ) pe) (X Y : DispTree Φ Δ) (F : X.Fill C)
    (G : Y.Fill C) (hX : X.OpsOK pe) (hY : Y.OpsOK pe) (rX : X.RetOK pe F) (rY : Y.RetOK pe G)
    (d₁ : Derivation Φ Γ₀ Δ (X.term F) C) (d₂ : Derivation Φ Γ₀ Δ (Y.term G) C) :
    AbortEquiv pe Γ₀ Δ (X.term F) (Y.term G) C ↔ ValidAt pe d₁ d₂ :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h =>
    main hpi _ SCtx.root X F Y G rfl hX hY rX rY trivial trivial d₁ d₂
      (fun _ htot ρ _ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Main

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.DispTreeProofs
