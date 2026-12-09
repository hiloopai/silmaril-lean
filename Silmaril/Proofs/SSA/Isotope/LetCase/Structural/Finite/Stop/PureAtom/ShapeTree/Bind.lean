module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree

/-! # Sequencing shape computations, and source completeness

`graft` is a typed monadic bind on shape trees. For a returning computation
`m` (`ShapeComp`) and a continuation `k` whose opening at every shape of the
bound value is natively a shape tree, `let x = m in k` is natively a shape
tree: the continuation is placed only at the returning leaves of `m`. A
returned symbol `v` has an outer shape (`symShape v`) and reads that shape's
fresh atoms off its own atom slots (`symRen v W`), so at a leaf
`let x = v in k` is the shape's opening of `k`, renamed into the leaf's
context. On the way down:
- a test commutes with the `let` (`bindLetCase`) into both branches;
- a request commutes with the `let` (`bindLet`), and below it the `let` is
  carried into each reply shape by `disp_eta` and the opening of `let`
  (`open_let`); a reply type without shapes gets no continuation;
- nested sequencing re-associates (`bindLet`), the inner continuation's
  openings being grafted first;
- beta steps reduce under the `let`.
Evaluation order is kept: the computation's tests and requests come first.

`compile` turns a `ShapeSrc` witness into a shape tree, using `graft` for
`let x = m in k`, and `src_iff` is completeness for such source terms.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

section Symbols

/-- The outer shape of a symbol. -/
@[expose] def symShape {n : Nat} {Γ : BoundCtx (Ty α) n} : {A : Ty α} → Symbol Γ A → Shape A
  | _, .var _ a _ => .atom a
  | _, .unit => .unit
  | _, .pair a b => .pair (symShape a) (symShape b)
  | _, .inl a => .inl (symShape a)
  | _, .inr b => .inr (symShape b)

/-- A symbol's shape context read into the symbol's context: older slots
through `W`, fresh atoms to the symbol's atom slots. -/
@[expose] def symRen {n : Nat} {Γ' : BoundCtx (Ty α) n} : {A : Ty α} → (v : Symbol Γ' A) →
    {m : Nat} → {Γ : BoundCtx (Ty α) m} → BoundCtx.Renaming Γ Γ' →
      BoundCtx.Renaming ((symShape v).extend Γ).2 Γ'
  | _, .var i _ h, _, _, W => ⟨Fin.cases i W.toFun, fun x => by
      cases x using Fin.cases with
      | zero => exact h
      | succ x => exact W.typed x⟩
  | _, .unit, _, _, W => W
  | _, .pair a b, _, _, W => symRen a (symRen b W)
  | _, .inl a, _, _, W => symRen a W
  | _, .inr b, _, _, W => symRen b W

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem symRen_weaken {n : Nat} {Γ' : BoundCtx (Ty α) n} : {A : Ty α} → (v : Symbol Γ' A) →
    {m : Nat} → {Γ : BoundCtx (Ty α) m} → (W : BoundCtx.Renaming Γ Γ') → ∀ i,
      (symRen v W).toFun (((symShape v).weaken Γ).toFun i) = W.toFun i
  | _, .var _ _ _, _, _, _, _ => rfl
  | _, .unit, _, _, _, _ => rfl
  | _, .pair a b, _, Γ, W, i => by
    change (symRen a (symRen b W)).toFun
      (((symShape a).weaken _).toFun (((symShape b).weaken Γ).toFun i)) = _
    rw [symRen_weaken a, symRen_weaken b]
  | _, .inl a, _, _, W, i => symRen_weaken a W i
  | _, .inr b, _, _, W, i => symRen_weaken b W i

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem symRen_symbol {n : Nat} {Γ' : BoundCtx (Ty α) n} : {A : Ty α} → (v : Symbol Γ' A) →
    {m : Nat} → {Γ : BoundCtx (Ty α) m} → (W : BoundCtx.Renaming Γ Γ') →
      ((symShape v).symbol Γ).rename (symRen v W) = v
  | _, .var _ _ _, _, _, _ => rfl
  | _, .unit, _, _, _ => rfl
  | _, .pair a b, _, Γ, W => by
    change Symbol.pair (((symShape a).symbol _).rename (symRen a (symRen b W)))
      ((((symShape b).symbol Γ).rename ((symShape a).weaken _)).rename (symRen a (symRen b W))) = _
    rw [symRen_symbol a, TestBasisProofs.symbol_rename_comp,
      Symbol.rename_congr (σ := symRen b W) (fun i => symRen_weaken a (symRen b W) i), symRen_symbol b]
  | _, .inl a, _, _, W => congrArg Symbol.inl (symRen_symbol a W)
  | _, .inr b, _, _, W => congrArg Symbol.inr (symRen_symbol b W)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Binding a returned symbol is the opening at its shape, renamed. -/
theorem inst_symbol {n m : Nat} {Γ : BoundCtx (Ty α) m} {Γ' : BoundCtx (Ty α) n} {A : Ty α}
    (v : Symbol Γ' A) (W : BoundCtx.Renaming Γ Γ') (k : Tm Empty Φ (m + 1)) :
    (k.rename (W.up A).toFun).instantiate v.term = ((symShape v).open Γ k).rename (symRen v W).toFun := by
  unfold Tm.instantiate Shape.open
  rw [Tm.bsubst_rename, Tm.rename_bsubst]
  refine Tm.bsubst_congr (fun i => ?_) k
  cases i using Fin.cases with
  | zero =>
    change v.term = (((symShape v).symbol Γ).term : Tm Empty Φ _).rename (symRen v W).toFun
    rw [← Symbol.rename_term, symRen_symbol]
  | succ i =>
    change Tm.bv (W.toFun i) = Tm.bv ((symRen v W).toFun (((symShape v).weaken Γ).toFun i))
    rw [symRen_weaken]

end Symbols

section Graft

theorem comp_typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {A : Ty α} → {m : Tm Empty Φ n} →
    ShapeComp pe Γ A m → HasType Φ Γ₀ Γ m A := by
  intro n Γ A m h
  induction h with
  | ret v => exact v.derivation.toHasType
  | case f s htrg _ _ _ ihl ihr => exact .case (opDerivation htrg s.derivation).toHasType ihl ihr
  | req g s _ hk _ _ => exact .let₁ (ControlLeavesProofs.reqTyped g s) hk
  | beta _ ha hb _ _ => exact .let₁ ha hb
  | caseInl ha hl hr _ _ => exact .case (.inl ha) hl hr
  | caseInr hb hl hr _ _ => exact .case (.inr hb) hl hr
  | pairLet ha hb hk _ _ => exact .let₂ (.pair ha hb) hk
  | bind _ hk _ ih _ => exact .let₁ ih hk
  | op g s _ => exact ControlLeavesProofs.reqTyped g s
  | pureBind f s htrg _ _ _ hk _ _ => exact .let₁ (opDerivation htrg s.derivation).toHasType hk
  | pureReuse f s _ hK _ _ =>
    exact .let₁ (ControlLeavesProofs.reqTyped f s) (hK.instantiate (ControlLeavesProofs.reqTyped f s).lift)
  | abort _ ih => exact .abort ih
  | dead _ _ ht => exact ht

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Opening a request's continuation through a `let`: the bound value's
continuation is carried into the shape's context. -/
theorem open_let {R A : Ty α} (sh : Shape R) {n m : Nat} {Γ : BoundCtx (Ty α) m}
    {Γ' : BoundCtx (Ty α) n} (W : BoundCtx.Renaming Γ Γ') (km : Tm Empty Φ (n + 1))
    (k : Tm Empty Φ (m + 1)) :
    sh.open Γ' (.let₁ km (Tm.underBinder (k.rename (W.up A).toFun))) =
      .let₁ (sh.open Γ' km) (k.rename ((W.comp (sh.weaken Γ')).up A).toFun) := by
  unfold Shape.open
  change Tm.let₁ _ (Tm.bsubst _ (Tm.underBinder (k.rename (W.up A).toFun))) = _
  congr 1
  unfold Tm.underBinder
  rw [Tm.rename_comp, Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) k

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem rename_up_id {m : Nat} {Γ : BoundCtx (Ty α) m} (A : Ty α) (k : Tm Empty Φ (m + 1)) :
    k.rename ((BoundCtx.Renaming.id Γ).up A).toFun = k :=
  (Tm.rename_congr (fun i => Fin.cases rfl (fun _ => rfl) i) k).trans (Tm.rename_id k)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem rename_up_succ {m n : Nat} {Γ : BoundCtx (Ty α) m} {Γ' : BoundCtx (Ty α) n} {A X : Ty α}
    (W : BoundCtx.Renaming Γ Γ') (k : Tm Empty Φ (m + 1)) :
    Tm.underBinder (k.rename (W.up A).toFun) =
      k.rename ((W.comp (BoundCtx.Renaming.succ Γ' X)).up A).toFun := by
  unfold Tm.underBinder
  rw [Tm.rename_comp]
  exact Tm.rename_congr (fun i => Fin.cases rfl (fun _ => rfl) i) k

/-- Trees for every shape opening of a continuation. -/
@[expose] def Opens (pe : ε) {m : Nat} (Γ : BoundCtx (Ty α) m) (A C : Ty α) (k : Tm Empty Φ (m + 1)) : Prop :=
  ∀ sh : Shape A, ∃ T : ShapeTree Φ (sh.extend Γ).2, ∃ F : T.Fill C,
    AbortEquiv pe Γ₀ (sh.extend Γ).2 (sh.open Γ k) (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
/-- Opening a renamed continuation is renaming the opening. -/
theorem open_rename {R : Ty α} (sh : Shape R) {n m : Nat} {Γ : BoundCtx (Ty α) m}
    {Γ' : BoundCtx (Ty α) n} (W : BoundCtx.Renaming Γ Γ') (k : Tm Empty Φ (m + 1)) :
    sh.open Γ' (k.rename (W.up R).toFun) = (sh.open Γ k).rename (sh.extendRen W).toFun := by
  unfold Shape.open
  rw [Tm.bsubst_rename, Tm.rename_bsubst]
  refine Tm.bsubst_congr (fun i => ?_) k
  cases i using Fin.cases with
  | zero =>
    change ((sh.symbol Γ').term : Tm Empty Φ _) = ((sh.symbol Γ).term : Tm Empty Φ _).rename _
    rw [← Symbol.rename_term, Shape.symbol_natural]
  | succ i =>
    change Tm.bv ((sh.weaken Γ').toFun (W.toFun i)) = Tm.bv ((sh.extendRen W).toFun ((sh.weaken Γ).toFun i))
    rw [Shape.weaken_natural]

/-- Repaired empty sequencing: `abort m` is `let x = m in abort x`. -/
theorem abort_seq {n : Nat} {Γ : BoundCtx (Ty α) n} {m : Tm Empty Φ n}
    (hm : HasType Φ Γ₀ Γ m .empty) :
    AbortEquiv pe Γ₀ Γ (.abort m) (.let₁ m (.abort (.bv 0))) C :=
  .primitive (.sequence hm) (.abort hm) (.let₁ hm (.abort .bv))

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem dead_ctx {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n) (hi : Γ.get i = .empty) :
    ∀ _ : Isotope.Semantics.BoundEnv (CVal α Φ) Γ, False :=
  fun ρ => nomatch (cast (congrArg (CVal α Φ) hi) (ρ i))

/-- **A dead context.** With a slot of type `empty`, a typed term is natively
the return `abort x` of that slot. -/
theorem dead_tree {n : Nat} {Γ : BoundCtx (Ty α) n} (i : Fin n) (hi : Γ.get i = .empty)
    {t : Tm Empty Φ n} (ht : HasType Φ Γ₀ Γ t C) :
    ∃ T : ShapeTree Φ Γ, ∃ F : T.Fill C,
      AbortEquiv pe Γ₀ Γ t (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F := by
  have hx : HasType Φ Γ₀ Γ (.bv i) .empty := hi ▸ .bv
  let D : Derivation Φ Γ₀ Γ (.abort (.bv i)) C := Classical.choice (Derivation.ofHasType (.abort hx))
  refine ⟨.leaf, ⟨0, Fin.elim0, .abort (.bv i), D⟩, ?_, trivial, .abort .bv, trivial⟩
  exact DeadReplyProofs.dead_collapse (dead_ctx i hi) (Classical.choice (Derivation.ofHasType ht)) D

section PureReuse

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem reuse_subst {n : Nat} (e : Tm Empty Φ n) (K : Tm Empty Φ (n + 2)) :
    (K.instantiate e.lift).instantiate e = (K.instantiate (.bv 0)).instantiate e := by
  unfold Tm.instantiate
  rw [Tm.bsubst_comp, Tm.bsubst_comp]
  refine Tm.bsubst_congr (fun i => ?_) K
  cases i using Fin.cases with
  | zero =>
    change (Tm.lift e).bsubst _ = e
    unfold Tm.lift
    rw [Tm.bsubst_rename]
    exact Tm.bsubst_id e
  | succ i => rfl

/-- **A repeated pure call is the bound value.** For a declared-pure call
with a symbolic argument, `let b = f(s) in K[f(s)]` is natively
`let b = f(s) in K[b]`: both are `K` with `f(s)` for both holes
(`letBeta`). -/
theorem pure_reuse {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
    (hf : IsPure pe f) {K : Tm Empty Φ (n + 2)}
    (hK : HasType Φ Γ₀ ((Γ.snoc (instrTrg (τ := Ty α) f)).snoc (instrTrg (τ := Ty α) f)) K C) :
    Equiv pe Γ₀ Γ (.let₁ (.op f s.term) (K.instantiate (Tm.op f s.term).lift))
      (.let₁ (.op f s.term) (K.instantiate (.bv 0))) C := by
  have he := ControlLeavesProofs.reqTyped f s
  have hp : Pure pe (Tm.op f s.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure s)
  have E₁ := Equiv.letBeta hp he (hK.instantiate he.lift)
  have E₂ := Equiv.letBeta hp he (hK.instantiate (.bv : HasType Φ Γ₀ (Γ.snoc _) (.bv 0) _))
  rw [reuse_subst] at E₁
  exact E₁.trans E₂.symm

end PureReuse

section PureBind

/-- A shape tree over a simple slot, from the trees at its shapes: the atom
shape is the slot itself, and the unit shape is read past the slot. -/
theorem slot_tree {n : Nat} {Γ : BoundCtx (Ty α) n} : {A : Ty α} → Simple A →
    (T : (s : Shape A) → ShapeTree Φ (s.extend Γ).2) → (F : ∀ s, (T s).Fill C) →
    (∀ s, (T s).OpsOK pe) → (∀ s, (T s).RetOK pe (F s)) →
      ∃ T' : ShapeTree Φ (Γ.snoc A), ∃ F' : T'.Fill C,
        T'.term F' = Shape.disp A Γ (fun s => (T s).term (F s)) ∧ T'.OpsOK pe ∧ T'.RetOK pe F'
  | .base a, _, T, F, o, r => ⟨T (.atom a), F (.atom a), rfl, o _, r _⟩
  | .unit, _, T, F, o, r => ⟨rename (T .unit) (BoundCtx.Renaming.succ Γ .unit),
      fillRename (T .unit) _ (F .unit), term_rename _ _ _, opsOK_rename _ _ (o _), retOK_rename _ _ _ (r _)⟩
  | .product _ _, h, _, _, _, _ => h.elim
  | .coprod _ _, h, _, _, _, _ => h.elim
  | .empty, h, _, _, _, _ => h.elim

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_upSub {n : Nat} (σ : Fin (n + 1) → Tm Empty Φ (n + 1))
    (hσ : ∀ i : Fin n, σ i.succ = .bv i.succ)
    (L : Tm Empty Φ (n + 1)) : (Tm.underBinder L).bsubst (Tm.upSub σ) = Tm.underBinder L := by
  unfold Tm.underBinder
  rw [Tm.bsubst_rename, ← Tm.bsubst_bv_eq_rename]
  refine Tm.bsubst_congr (fun i => ?_) L
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change Tm.lift (σ i.succ) = _
    rw [hσ]
    rfl

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_inst_bv {n : Nat} (L : Tm Empty Φ (n + 1)) :
    (Tm.underBinder L).instantiate (.bv 0) = L := by
  unfold Tm.instantiate Tm.underBinder
  rw [Tm.bsubst_rename]
  exact (Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) L).trans (Tm.bsubst_id L)

/-- Reading a dispatch on a sum slot in its `inl` branch. -/
theorem case_slot_inl {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {L R : Tm Empty Φ (n + 1)}
    (hL : HasType Φ Γ₀ (Γ.snoc A) L C) (hR : HasType Φ Γ₀ (Γ.snoc B) R C) :
    Equiv pe Γ₀ (Γ.snoc A)
      ((Tm.case (.bv 0) (Tm.underBinder L) (Tm.underBinder R)).bsubst (ClosureProofs.inlSub n)) L C := by
  change Equiv pe Γ₀ (Γ.snoc A) (Tm.case (.inl (.bv 0))
    ((Tm.underBinder L).bsubst (Tm.upSub (ClosureProofs.inlSub n)))
    ((Tm.underBinder R).bsubst (Tm.upSub (ClosureProofs.inlSub n)))) L C
  rw [underBinder_upSub (ClosureProofs.inlSub n) (fun _ => rfl),
    underBinder_upSub (ClosureProofs.inlSub n) (fun _ => rfl)]
  have hb : HasType Φ Γ₀ (Γ.snoc A) (.bv 0) A := .bv
  have E := Equiv.letBeta (pureEff := pe) .bv hb (hL.underBinder (X := A))
  rw [underBinder_inst_bv] at E
  exact (Equiv.caseBetaL hb (hL.underBinder (X := A)) (hR.underBinder (X := A))).trans E

/-- Reading a dispatch on a sum slot in its `inr` branch. -/
theorem case_slot_inr {n : Nat} {Γ : BoundCtx (Ty α) n} {A B : Ty α} {L R : Tm Empty Φ (n + 1)}
    (hL : HasType Φ Γ₀ (Γ.snoc A) L C) (hR : HasType Φ Γ₀ (Γ.snoc B) R C) :
    Equiv pe Γ₀ (Γ.snoc B)
      ((Tm.case (.bv 0) (Tm.underBinder L) (Tm.underBinder R)).bsubst (ClosureProofs.inrSub n)) R C := by
  change Equiv pe Γ₀ (Γ.snoc B) (Tm.case (.inr (.bv 0))
    ((Tm.underBinder L).bsubst (Tm.upSub (ClosureProofs.inrSub n)))
    ((Tm.underBinder R).bsubst (Tm.upSub (ClosureProofs.inrSub n)))) R C
  rw [underBinder_upSub (ClosureProofs.inrSub n) (fun _ => rfl),
    underBinder_upSub (ClosureProofs.inrSub n) (fun _ => rfl)]
  have hb : HasType Φ Γ₀ (Γ.snoc B) (.bv 0) B := .bv
  have E := Equiv.letBeta (pureEff := pe) .bv hb (hR.underBinder (X := B))
  rw [underBinder_inst_bv] at E
  exact (Equiv.caseBetaR hb (hL.underBinder (X := B)) (hR.underBinder (X := B))).trans E

/-- **A bound pure sum result is a test.** `let b = f(s) in k`, for a
declared-pure `f` with a sum of simple summands, is natively the test node
on the key `f(s)` whose branches are `k` read at each shape of the result:
`k` is its dispatch (`disp_eta`), the dispatch on the bound slot is a `case`
on it, sum eta (`sum_eta`) moves the call into a `case` on the key, and the
inner `case` reduces on the known injection (`caseBeta`, `letBeta`). -/
theorem pure_node {n : Nat} {Γ : BoundCtx (Ty α) n} (f : Φ) (s : Symbol Γ (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) (hf : IsPure pe f) (hA : Simple A)
    (hB : Simple B) {k : Tm Empty Φ (n + 1)} (hk : HasType Φ Γ₀ (Γ.snoc (.coprod A B)) k C)
    (KT : Opens pe Γ (.coprod A B) C k) :
    ∃ T : ShapeTree Φ Γ, ∃ F : T.Fill C,
      AbortEquiv pe Γ₀ Γ (.let₁ (.op f s.term) k) (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F := by
  choose T F E o r using KT
  obtain ⟨TA, FA, eA, oA, rA⟩ := slot_tree hA (fun s => T (.inl s)) (fun s => F (.inl s))
    (fun _ => o _) (fun _ => r _)
  obtain ⟨TB, FB, eB, oB, rB⟩ := slot_tree hB (fun s => T (.inr s)) (fun s => F (.inr s))
    (fun _ => o _) (fun _ => r _)
  have ho : HasType Φ Γ₀ Γ (.op f s.term) (.coprod A B) := (opDerivation htrg s.derivation).toHasType
  have hTA := typed TA FA
  have hTB := typed TB FB
  have hD : Shape.disp (.coprod A B) Γ (fun sh => (T sh).term (F sh)) =
      .case (.bv 0) (Tm.underBinder (TA.term FA)) (Tm.underBinder (TB.term FB)) := by
    rw [eA, eB]
    rfl
  have hX : HasType Φ Γ₀ (Γ.snoc (.coprod A B))
      (.case (.bv 0) (Tm.underBinder (TA.term FA)) (Tm.underBinder (TB.term FB))) C :=
    .case .bv hTA.underBinder hTB.underBinder
  have N₁ : AbortEquiv pe Γ₀ Γ (.let₁ (.op f s.term) k)
      (.let₁ (.op f s.term) (Shape.disp (.coprod A B) Γ (fun sh => (T sh).term (F sh)))) C :=
    Refinement.let₁ (Refinement.refl ho) ((ShapeDispProofs.disp_eta _ hk).trans (ShapeDispProofs.disp_congr _ E))
  rw [hD] at N₁
  have N₂ := ClosureProofs.sum_eta (pe := pe) f s htrg (by rw [htrg]; exact hX)
  have N₃ : Equiv pe Γ₀ Γ _ (.case (.op f s.term) (TA.term FA) (TB.term FB)) C :=
    Equiv.case (.refl ho) (case_slot_inl hTA hTB) (case_slot_inr hTA hTB)
  have N : AbortEquiv pe Γ₀ Γ _ _ C := .equiv (N₂.trans N₃)
  exact ⟨.node f s htrg TA TB, (FA, FB), N₁.trans N, ⟨hf, oA, oB⟩, rA, rB⟩

end PureBind

/-- **Grafting a continuation onto a returning computation.** -/
theorem graft : {n : Nat} → {Γ' : BoundCtx (Ty α) n} → {A : Ty α} → {mt : Tm Empty Φ n} →
    ShapeComp pe Γ' A mt → ∀ {m : Nat} {Γ : BoundCtx (Ty α) m} (W : BoundCtx.Renaming Γ Γ')
      (k : Tm Empty Φ (m + 1)), HasType Φ Γ₀ (Γ.snoc A) k C → Opens pe Γ A C k →
        ∃ T : ShapeTree Φ Γ', ∃ F : T.Fill C,
          AbortEquiv pe Γ₀ Γ' (.let₁ mt (k.rename (W.up A).toFun)) (T.term F) C ∧ T.OpsOK pe ∧
            T.RetOK pe F := by
  intro n Γ' A mt h
  induction h with
  | @ret n Γ' A v =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    obtain ⟨T, F, E, o, r⟩ := KT (symShape v)
    have E' := MixedProofs.abortEquiv_rename_at E (symRen v W)
    rw [← inst_symbol, ← term_rename] at E'
    have N : AbortEquiv pe Γ₀ Γ' _ _ C :=
      .equiv (Equiv.letBeta (Bool.BoolProofs.symbol_pure v) v.derivation.toHasType hK)
    exact ⟨rename T (symRen v W), fillRename T _ F, N.trans E', opsOK_rename T _ o, retOK_rename T _ F r⟩
  | @case n Γ' A f s A₁ B₁ htrg l r hf hl hr ihl ihr =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    obtain ⟨Tl, Fl, El, ol, rl⟩ := ihl (W.comp (BoundCtx.Renaming.succ Γ' A₁)) k hk KT
    obtain ⟨Tr, Fr, Er, or_, rr⟩ := ihr (W.comp (BoundCtx.Renaming.succ Γ' B₁)) k hk KT
    rw [← rename_up_succ] at El Er
    have ho : HasType Φ Γ₀ Γ' (.op f s.term) (.coprod A₁ B₁) := (opDerivation htrg s.derivation).toHasType
    have N : AbortEquiv pe Γ₀ Γ' (.let₁ (.case (.op f s.term) l r) (k.rename (W.up A).toFun))
        (.case (.op f s.term) (.let₁ l (Tm.underBinder (k.rename (W.up A).toFun)))
          (.let₁ r (Tm.underBinder (k.rename (W.up A).toFun)))) C :=
      .equiv (Equiv.bindLetCase ho (comp_typed hl) (comp_typed hr) hK)
    exact ⟨.node f s htrg Tl Tr, (Fl, Fr), N.trans (Refinement.case (Refinement.refl ho) El Er),
      ⟨hf, ol, or_⟩, rl, rr⟩
  | @req n Γ' A g s km hg hkm hsh ih =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    have each := fun sh => ih sh (W.comp (sh.weaken Γ')) k hk KT
    choose T F E o r using each
    have hX : HasType Φ Γ₀ (Γ'.snoc (instrTrg (τ := Ty α) g))
        (.let₁ km (Tm.underBinder (k.rename (W.up A).toFun))) C := .let₁ hkm hK.underBinder
    have E' : ∀ sh, AbortEquiv pe Γ₀ (sh.extend Γ').2
        (sh.open Γ' (.let₁ km (Tm.underBinder (k.rename (W.up A).toFun)))) ((T sh).term (F sh)) C :=
      fun sh => by rw [open_let]; exact E sh
    have N : AbortEquiv pe Γ₀ Γ' _ _ C :=
      .equiv (Equiv.bindLet (ControlLeavesProofs.reqTyped g s) hkm hK)
    exact ⟨.req g s T, F, N.trans (ReplyQueryProofs.request_congr s
      ((ShapeDispProofs.disp_eta _ hX).trans (ShapeDispProofs.disp_congr _ E'))), ⟨hg, o⟩, r⟩
  | beta hp ha hb _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ _ _ _ C :=
      .equiv (Equiv.let₁ (Equiv.letBeta hp ha hb) (.refl (hk.rename (W.up _))))
    exact ⟨T, F, N.trans E, o, r⟩
  | caseInl ha hl hr _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ _ _ _ C :=
      .equiv (Equiv.let₁ (Equiv.caseBetaL ha hl hr) (.refl (hk.rename (W.up _))))
    exact ⟨T, F, N.trans E, o, r⟩
  | caseInr hb hl hr _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ _ _ _ C :=
      .equiv (Equiv.let₁ (Equiv.caseBetaR hb hl hr) (.refl (hk.rename (W.up _))))
    exact ⟨T, F, N.trans E, o, r⟩
  | pairLet ha hb hk' _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ _ _ _ C :=
      .equiv (Equiv.let₁ (Equiv.pairBeta ha hb hk') (.refl (hk.rename (W.up _))))
    exact ⟨T, F, N.trans E, o, r⟩
  | @bind n Γ' A A₁ m₁ k₁ h₁ hk₁ hsh ih₁ ihsh =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    let k' : Tm Empty Φ (n + 1) := .let₁ k₁ (Tm.underBinder (k.rename (W.up A).toFun))
    have hk' : HasType Φ Γ₀ (Γ'.snoc A₁) k' C := .let₁ hk₁ hK.underBinder
    have KT' : Opens pe Γ' A₁ C k' := fun sh => by
      obtain ⟨T, F, E, o, r⟩ := ihsh sh (W.comp (sh.weaken Γ')) k hk KT
      exact ⟨T, F, by rw [open_let]; exact E, o, r⟩
    obtain ⟨T, F, E, o, r⟩ := ih₁ (BoundCtx.Renaming.id Γ') k' hk' KT'
    rw [rename_up_id] at E
    have N : AbortEquiv pe Γ₀ Γ' _ _ C := .equiv (Equiv.bindLet (comp_typed h₁) hk₁ hK)
    exact ⟨T, F, N.trans E, o, r⟩
  | @op n Γ' g s hg =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc (instrTrg (τ := Ty α) g)) (k.rename (W.up _).toFun) C := hk.rename (W.up _)
    have each : ∀ sh : Shape (instrTrg (τ := Ty α) g), ∃ T : ShapeTree Φ (sh.extend Γ').2, ∃ F : T.Fill C,
        AbortEquiv pe Γ₀ (sh.extend Γ').2 (sh.open Γ' (k.rename (W.up _).toFun)) (T.term F) C ∧
          T.OpsOK pe ∧ T.RetOK pe F := fun sh => by
      obtain ⟨T, F, E, o, r⟩ := KT sh
      have E' := MixedProofs.abortEquiv_rename_at E (sh.extendRen W)
      rw [← open_rename, ← term_rename] at E'
      exact ⟨rename T (sh.extendRen W), fillRename T _ F, E', opsOK_rename T _ o, retOK_rename T _ F r⟩
    choose T F E o r using each
    exact ⟨.req g s T, F, ReplyQueryProofs.request_congr s
      ((ShapeDispProofs.disp_eta _ hK).trans (ShapeDispProofs.disp_congr _ E)), ⟨hg, o⟩, r⟩
  | @pureBind n Γ' A f s A₁ B₁ htrg km hf hA hB hkm hsh ihsh =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    let k' : Tm Empty Φ (n + 1) := .let₁ km (Tm.underBinder (k.rename (W.up A).toFun))
    have hk' : HasType Φ Γ₀ (Γ'.snoc (.coprod A₁ B₁)) k' C := .let₁ hkm hK.underBinder
    have KT' : Opens pe Γ' (.coprod A₁ B₁) C k' := fun sh => by
      obtain ⟨T, F, E, o, r⟩ := ihsh sh (W.comp (sh.weaken Γ')) k hk KT
      exact ⟨T, F, by rw [open_let]; exact E, o, r⟩
    obtain ⟨T, F, E, o, r⟩ := pure_node f s htrg hf hA hB hk' KT'
    have ho : HasType Φ Γ₀ Γ' (.op f s.term) (.coprod A₁ B₁) := (opDerivation htrg s.derivation).toHasType
    have N : AbortEquiv pe Γ₀ Γ' _ _ C := .equiv (Equiv.bindLet ho hkm hK)
    exact ⟨T, F, N.trans E, o, r⟩
  | @pureReuse n Γ' A f s K hf hK _ ih =>
    intro m Γ W k hk KT
    obtain ⟨T, F, E, o, r⟩ := ih W k hk KT
    have N : AbortEquiv pe Γ₀ Γ' _ _ C :=
      .equiv (Equiv.let₁ (pure_reuse f s hf hK) (.refl (hk.rename (W.up A))))
    exact ⟨T, F, N.trans E, o, r⟩
  | @abort n Γ' A m₁ h₁ ih₁ =>
    intro m Γ W k hk KT
    have hK : HasType Φ Γ₀ (Γ'.snoc A) (k.rename (W.up A).toFun) C := hk.rename (W.up A)
    have hm₁ := comp_typed h₁
    let k' : Tm Empty Φ (n + 1) := .let₁ (.abort (.bv 0)) (Tm.underBinder (k.rename (W.up A).toFun))
    have hk' : HasType Φ Γ₀ (Γ'.snoc .empty) k' C := .let₁ (.abort .bv) hK.underBinder
    obtain ⟨T, F, E, o, r⟩ := ih₁ (BoundCtx.Renaming.id Γ') k' hk' (fun sh => nomatch sh)
    rw [rename_up_id] at E
    have N₁ : AbortEquiv pe Γ₀ Γ' (.let₁ (.abort m₁) (k.rename (W.up A).toFun))
        (.let₁ (.let₁ m₁ (.abort (.bv 0))) (k.rename (W.up A).toFun)) C :=
      Refinement.let₁ (abort_seq hm₁) (Refinement.refl hK)
    have hab : HasType Φ Γ₀ (Γ'.snoc .empty) (.abort (.bv 0)) A :=
      .abort (.bv : HasType Φ Γ₀ (Γ'.snoc .empty) (.bv 0) _)
    have N₂ : AbortEquiv pe Γ₀ Γ' _ _ C := .equiv (Equiv.bindLet hm₁ hab hK)
    exact ⟨T, F, N₁.trans (N₂.trans E), o, r⟩
  | dead i hi ht =>
    intro m Γ W k hk KT
    exact dead_tree i hi (.let₁ ht (hk.rename (W.up _)))

end Graft

section Source

/-- **Compilation.** A `ShapeSrc` witness is natively, up to repair, a shape
tree with pure tests, effectful requests and returns. -/
theorem compile : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {C : Ty α} → {t : Tm Empty Φ n} →
    ShapeSrc pe Γ C t →
      ∃ T : ShapeTree Φ Γ, ∃ F : T.Fill C,
        AbortEquiv pe Γ₀ Γ t (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F := by
  intro n Γ C t h
  induction h with
  | ret ht hp hc =>
    exact ⟨.leaf, ⟨0, Fin.elim0, _, Classical.choice (Derivation.ofHasType ht)⟩, Refinement.refl ht,
      trivial, hp, hc⟩
  | case f s htrg hf _ _ ihl ihr =>
    obtain ⟨Tl, Fl, El, ol, rl⟩ := ihl
    obtain ⟨Tr, Fr, Er, or_, rr⟩ := ihr
    exact ⟨.node f s htrg Tl Tr, (Fl, Fr),
      Refinement.case (Refinement.refl (opDerivation htrg s.derivation).toHasType) El Er, ⟨hf, ol, or_⟩,
        rl, rr⟩
  | req g s hg hk _ ih =>
    choose T F E o r using ih
    exact ⟨.req g s T, F, ReplyQueryProofs.request_congr s
      ((ShapeDispProofs.disp_eta _ hk).trans (ShapeDispProofs.disp_congr _ E)), ⟨hg, o⟩, r⟩
  | beta hp ha hb _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.letBeta hp ha hb)
    exact ⟨T, F, N.trans E, o, r⟩
  | caseInl ha hl hr _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.caseBetaL ha hl hr)
    exact ⟨T, F, N.trans E, o, r⟩
  | caseInr hb hl hr _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.caseBetaR hb hl hr)
    exact ⟨T, F, N.trans E, o, r⟩
  | pairLet ha hb hk _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.pairBeta ha hb hk)
    exact ⟨T, F, N.trans E, o, r⟩
  | @bind n Γ C A m k hm hk _ ih =>
    obtain ⟨T, F, E, o, r⟩ := graft hm (BoundCtx.Renaming.id Γ) k hk ih
    rw [rename_up_id] at E
    exact ⟨T, F, E, o, r⟩
  | pureBind f s htrg hf hA hB hk _ ih => exact pure_node f s htrg hf hA hB hk ih
  | pureReuse f s hf hK _ ih =>
    obtain ⟨T, F, E, o, r⟩ := ih
    have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (pure_reuse f s hf hK)
    exact ⟨T, F, N.trans E, o, r⟩
  | @abort n Γ C m hm =>
    obtain ⟨T, F, E, o, r⟩ := graft hm (BoundCtx.Renaming.id Γ) (.abort (.bv 0)) (.abort .bv)
      (fun sh => nomatch sh)
    rw [rename_up_id] at E
    exact ⟨T, F, (abort_seq (comp_typed hm)).trans E, o, r⟩
  | dead i hi ht => exact dead_tree i hi ht

/-- **Completeness for source terms with shape requests and sequencing.** -/
theorem src_iff (hps : PureSum (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : ShapeSrc pe Δ C t) (hu : ShapeSrc pe Δ C u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨T, F, Et, oT, rT⟩ := compile ht
  obtain ⟨U, G, Eu, oU, rU⟩ := compile hu
  have valid : ValidAt pe (der T F) (der U G) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv (der T F) e₁ Et.symm) h)
      (validAt_of_abortEquiv e₂ (der U G) Eu)
  have core := (tree_iff hps T U F G oT oU rT rU (der T F) (der U G)).mpr valid
  exact Et.trans (core.trans Eu.symm)

end Source

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs
