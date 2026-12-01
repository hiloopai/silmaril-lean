module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Closure
public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTree.Defs

/-! # Rank-free completeness for shape trees

Two independently given shape trees are compared top-down under a typed
path closure `c`, by induction on the total number of tests and requests
(`size`, where a request counts one more than the sum over its finitely many
shapes). The statement (`TGoal`): equal runs at every separated environment
and admissible choice compatible with `c.path` give native equality of the
closed programs.

- **A test whose key is pinned** (`prune_node`): `known_subst` replaces the
  key by its known injection, `caseBeta`/`letBeta` select the branch, and
  the branch is read over the closure's context by a renaming of its payload
  slot to the pinned payload (`pinRen`). The tree shrinks.
- **A fresh test** (`node_case_t`): its key is inserted around the other
  program (`case_insert`) and both branches are compared under the extended
  closure, where the key is pinned.
- **A return against a request**: the pending request is observed, the
  return's run is pure.
- **Two requests**: the heads are aligned from the runs (same operator, same
  argument); the dispatches are exchanged one shape at a time under the
  closure step `PCtx.shapeS` (`shape_step_t`), whose descent and reading use
  `disp_reify` and `disp_bsubst`; each shape recurses.
- **Two returns**: `leaf_leaf`. An empty context collapses natively below
  the closure, keeping everything above it.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open ClosureProofs (PCtx shapes mem_shapes)
open SumTreeProofs (tail compat Distinct build separated_tail)
open TreeRepeatProofs (lookupK lookupK_mem keyTerm)
open TreePruneProofs (leafRename bind_rename)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

variable {d : Nat} {Δ : BoundCtx (Ty α) d} {C : Ty α}

section Tree

omit [HasEff Φ ε] in
theorem typed : {n : Nat} → {Γ : BoundCtx (Ty α) n} → (T : ShapeTree Φ Γ) → (F : T.Fill C) →
    HasType Φ Γ₀ Γ (T.term F) C
  | _, _, .leaf, F => (bindDerivation F.q F.deriv).toHasType
  | _, _, .node _ arg htrg l r, F =>
    .case (opDerivation htrg arg.derivation).toHasType (typed l F.1) (typed r F.2)
  | _, _, .req g a k, F =>
    .let₁ (ControlLeavesProofs.reqTyped g a) (ShapeDispProofs.disp_typed _ (fun s => typed (k s) (F s)))

/-- A typing derivation of a tree's program. -/
@[expose] noncomputable def der {n : Nat} {Γ : BoundCtx (Ty α) n} (T : ShapeTree Φ Γ) (F : T.Fill C) :
    Derivation Φ Γ₀ Γ (T.term F) C :=
  Classical.choice (Derivation.ofHasType (typed T F))

/-- A tree read over a renamed context. -/
@[expose] def rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    ShapeTree Φ Γ → BoundCtx.Renaming Γ Γ' → ShapeTree Φ Γ'
  | _, _, _, _, .leaf, _ => .leaf
  | _, _, _, _, .node f arg (A := A) (B := B) htrg l r, W =>
      .node f (arg.rename W) htrg (rename l (W.up A)) (rename r (W.up B))
  | _, _, _, _, .req g a k, W => .req g (a.rename W) (fun s => rename (k s) (s.extendRen W))

/-- A fill read over a renamed context. -/
@[expose] noncomputable def fillRename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Γ' : BoundCtx (Ty α) m} → (T : ShapeTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → {C : Ty α} →
    T.Fill C → (rename T W).Fill C
  | _, _, _, _, .leaf, W, _, F => leafRename W F
  | _, _, _, _, .node _ _ (A := A) (B := B) _ l r, W, _, F =>
      (fillRename l (W.up A) F.1, fillRename r (W.up B) F.2)
  | _, _, _, _, .req _ _ k, W, _, F => fun s => fillRename (k s) (s.extendRen W) (F s)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem extSub_ren : {R : Ty α} → (s : Shape R) → {n m : Nat} → {Γ : BoundCtx (Ty α) n} →
    {Γ' : BoundCtx (Ty α) m} → (W : BoundCtx.Renaming Γ Γ') → ∀ x,
      ShapeDispProofs.extSub (Φ := Φ) s Γ Γ' (fun i => Tm.bv (W.toFun i)) x = .bv ((s.extendRen W).toFun x)
  | _, .atom _, _, _, _, _, _, x => Fin.cases rfl (fun _ => rfl) x
  | _, .unit, _, _, _, _, _, _ => rfl
  | _, .pair s₁ s₂, _, _, Γ, Γ', W, x => by
    change ShapeDispProofs.extSub s₁ _ _ (ShapeDispProofs.extSub s₂ Γ Γ' _) x = _
    rw [show ShapeDispProofs.extSub (Φ := Φ) s₂ Γ Γ' (fun i => Tm.bv (W.toFun i)) =
      fun i => Tm.bv ((s₂.extendRen W).toFun i) from funext (extSub_ren s₂ W)]
    exact extSub_ren s₁ (s₂.extendRen W) x
  | _, .inl s, _, _, _, _, W, x => extSub_ren s W x
  | _, .inr s, _, _, _, _, W, x => extSub_ren s W x

omit [HasEff Φ ε] in
theorem term_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ShapeTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → {C : Ty α} → (F : T.Fill C) →
      (rename T W).term (fillRename T W F) = (T.term F).rename W.toFun
  | _, _, _, _, .leaf, W, _, F => (bind_rename W F.q F.body).symm
  | _, _, _, _, .node f arg (A := A) (B := B) _ l r, W, _, F => by
    change Tm.case (.op f ((arg.rename W).term)) ((rename l (W.up A)).term (fillRename l _ F.1))
      ((rename r (W.up B)).term (fillRename r _ F.2)) = Tm.case (.op f (arg.term.rename W.toFun))
        ((l.term F.1).rename (W.up A).toFun) ((r.term F.2).rename (W.up B).toFun)
    rw [Symbol.rename_term, term_rename l, term_rename r]
  | _, _, Γ, Γ', .req g a k, W, _, F => by
    change Tm.let₁ (.op g ((a.rename W).term))
        (Shape.disp _ Γ' (fun s => (rename (k s) (s.extendRen W)).term (fillRename (k s) _ (F s)))) =
      Tm.let₁ (.op g (a.term.rename W.toFun))
        ((Shape.disp _ Γ (fun s => (k s).term (F s))).rename (W.up (instrTrg (τ := Ty α) g)).toFun)
    rw [Symbol.rename_term, ← Tm.bsubst_bv_eq_rename (W.up _).toFun,
      show (fun i => Tm.bv ((W.up (instrTrg (τ := Ty α) g)).toFun i)) =
        Tm.upSub (fun i => (Tm.bv (W.toFun i) : Tm Empty Φ _)) from
          funext fun i => Fin.cases rfl (fun _ => rfl) i,
      ShapeDispProofs.disp_bsubst]
    congr 2
    funext s
    rw [term_rename (k s), ← Tm.bsubst_bv_eq_rename]
    exact Tm.bsubst_congr (fun x => (extSub_ren s W x).symm) _

theorem opsOK_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ShapeTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → T.OpsOK pe → (rename T W).OpsOK pe
  | _, _, _, _, .leaf, _, h => h
  | _, _, _, _, .node _ _ _ l r, _, h => ⟨h.1, opsOK_rename l _ h.2.1, opsOK_rename r _ h.2.2⟩
  | _, _, _, _, .req _ _ k, _, h => ⟨h.1, fun s => opsOK_rename (k s) _ (h.2 s)⟩

theorem retOK_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ShapeTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → (F : T.Fill C) → T.RetOK pe F →
      (rename T W).RetOK pe (fillRename T W F)
  | _, _, _, _, .leaf, W, F, h => ClosureProofs.retLeaf_rename W F h
  | _, _, _, _, .node _ _ _ l r, _, F, h => ⟨retOK_rename l _ F.1 h.1, retOK_rename r _ F.2 h.2⟩
  | _, _, _, _, .req _ _ k, _, F, h => fun s => retOK_rename (k s) _ (F s) (h s)

omit [HasEff Φ ε] in
/-- The number of tests and requests; a request counts one more than the
sum over its shapes. -/
@[expose] def size : {n : Nat} → {Γ : BoundCtx (Ty α) n} → ShapeTree Φ Γ → Nat
  | _, _, .leaf => 0
  | _, _, .node _ _ _ l r => size l + size r + 1
  | _, _, .req g _ k => ((shapes (instrTrg (τ := Ty α) g)).map fun s => size (k s)).sum + 1

theorem le_sum_mem {x : Nat} : ∀ {l : List Nat}, x ∈ l → x ≤ l.sum
  | [], h => by cases h
  | y :: l, h => by
    rw [List.sum_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact Nat.le_add_right _ _
    · have := le_sum_mem h
      omega

omit [HasEff Φ ε] in
theorem size_child {n : Nat} {Γ : BoundCtx (Ty α) n} (g : Φ) (a : Symbol Γ (instrSrc (τ := Ty α) g))
    (k : (s : Shape (instrTrg (τ := Ty α) g)) → ShapeTree Φ (s.extend Γ).2) (s : Shape (instrTrg (τ := Ty α) g)) :
    size (k s) < size (ShapeTree.req g a k) :=
  Nat.lt_succ_of_le (le_sum_mem (List.mem_map_of_mem (mem_shapes s)))

omit [HasEff Φ ε] in
theorem size_rename : {n m : Nat} → {Γ : BoundCtx (Ty α) n} → {Γ' : BoundCtx (Ty α) m} →
    (T : ShapeTree Φ Γ) → (W : BoundCtx.Renaming Γ Γ') → size (rename T W) = size T
  | _, _, _, _, .leaf, _ => rfl
  | _, _, _, _, .node _ _ _ l r, _ => by
    change size (rename l _) + size (rename r _) + 1 = _
    rw [size_rename l, size_rename r]
    rfl
  | _, _, _, _, .req g _ k, W => by
    change ((shapes (instrTrg (τ := Ty α) g)).map fun s => size (rename (k s) (s.extendRen W))).sum + 1 = _
    rw [show (fun s => size (rename (k s) (s.extendRen W))) = fun s => size (k s) from
      funext fun s => size_rename (k s) _]
    rfl

end Tree

section Steps

/-- The reflection goal on terms under a closure. -/
@[expose] def TGoal (pe : ε) {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ)
    (t₁ t₂ : Tm Empty Φ n) : Prop :=
  c.OK pe → Distinct c.path → ∀ (d₁ : Derivation Φ Γ₀ Γ t₁ C) (d₂ : Derivation Φ Γ₀ Γ t₂ C),
    (∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ → mrun (choiceModel pe ch) d₁ ρ = mrun (choiceModel pe ch) d₂ ρ) →
    AbortEquiv pe Γ₀ Δ (c.fill t₁) (c.fill t₂) C

theorem tgoal_symm {n : Nat} {Γ : BoundCtx (Ty α) n} {c : PCtx Φ Δ C Γ} {t₁ t₂ : Tm Empty Φ n}
    (h : TGoal pe c t₂ t₁) : TGoal pe c t₁ t₂ := fun hc hd d₁ d₂ H =>
  AbortEquiv.symm (h hc hd d₂ d₁ (fun ch htot ρ sep hcp => (H ch htot ρ sep hcp).symm))

/-- Runs at a separated environment do not depend on the derivation. -/
theorem runs_eq {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} (d e : Derivation Φ Γ₀ Γ t C)
    (ch : Choice α Φ) (htot : ChoiceTotal pe ch) (ρ : BoundEnv (CVal α Φ) Γ) (sep : Separated ρ) :
    mrun (choiceModel pe ch) d ρ = mrun (choiceModel pe ch) e ρ :=
  ReplyQueryProofs.choiceRuns_of_abortEquiv d e (Refinement.refl d.toHasType) ch htot ρ sep

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem env_snoc_eta {n : Nat} {Γ : BoundCtx (Ty α) n} {X : Ty α}
    (ρ : BoundEnv (CVal α Φ) (Γ.snoc X)) : ρ = BoundEnv.snoc (tail ρ) (ρ 0) :=
  funext (Fin.cases rfl (fun _ => rfl))

omit [HasEff Φ ε] in
theorem lookupK_some {n : Nat} {Γ : BoundCtx (Ty α) n} :
    (Kn : List (Query Φ Γ × Tm Empty Φ n)) → {k : Query Φ Γ} → k ∈ Kn.map Prod.fst →
      ∃ v, lookupK Kn k = some v
  | [], _, h => by cases h
  | p :: rest, k, h => by
    simp only [lookupK]
    split
    · exact ⟨_, rfl⟩
    · next hne =>
      rw [List.map_cons] at h
      rcases List.mem_cons.mp h with h | h
      · exact absurd h.symm hne
      · exact lookupK_some rest h

/-- Read the newest slot as an older slot of the same type. -/
@[expose] def pinRen {n : Nat} {Γ : BoundCtx (Ty α) n} {A : Ty α} (j : Fin n) (hj : Γ.get j = A) :
    BoundCtx.Renaming (Γ.snoc A) Γ :=
  ⟨Fin.cases j (fun i => i), fun i => by
    cases i using Fin.cases with
    | zero => exact hj
    | succ i => rfl⟩

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem underBinder_inst {n : Nat} (L : Tm Empty Φ (n + 1)) (e : Tm Empty Φ n) :
    (Tm.underBinder L).bsubst (Tm.upSub (Fin.cases e Tm.bv)) = L := by
  unfold Tm.underBinder
  rw [Tm.bsubst_rename]
  exact (Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) L).trans (Tm.bsubst_id L)

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
theorem inst_bv {n : Nat} (L : Tm Empty Φ (n + 1)) (j : Fin n) :
    L.instantiate (.bv j) = L.rename (Fin.cases j (fun i => i)) := by
  unfold Tm.instantiate
  rw [← Tm.bsubst_bv_eq_rename]
  exact Tm.bsubst_congr (fun i => Fin.cases rfl (fun _ => rfl) i) L

/-- **A test on a pinned key.** Under a closure whose known keys include the
test's key, the test is natively its known branch, read over the closure's
context through the pinned payload slot. -/
theorem prune_node {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (hc : c.OK pe)
    (hd : Distinct c.path) {f : Φ} (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α}
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) {L : Tm Empty Φ (n + 1)} {R : Tm Empty Φ (n + 1)}
    (hL : HasType Φ Γ₀ (Γ.snoc A) L C) (hR : HasType Φ Γ₀ (Γ.snoc B) R C) {v : Tm Empty Φ n}
    (hk : lookupK c.kn ⟨f, arg⟩ = some v) :
    (∃ (j : Fin n) (hj : Γ.get j = A), Equiv pe Γ₀ Δ (c.fill (.case (.op f arg.term) L R))
      (c.fill (L.rename (pinRen j hj).toFun)) C) ∨
    (∃ (j : Fin n) (hj : Γ.get j = B), Equiv pe Γ₀ Δ (c.fill (.case (.op f arg.term) L R))
      (c.fill (R.rename (pinRen j hj).toFun)) C) := by
  obtain ⟨A', B', j, htrg', hv⟩ := c.kn_shape _ (lookupK_mem hk)
  have hAB := htrg'.symm.trans htrg
  cases hAB
  have hpure : IsPure pe f := c.kn_pure hc _ (lookupK_mem hk)
  let Z : Tm Empty Φ (n + 1) := .case (.bv 0) (Tm.underBinder L) (Tm.underBinder R)
  have hZ : HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) f)) Z C := by
    have h0 : HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) f)) (.bv 0) (.coprod A B) :=
      (congrArg (HasType Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) f)) (.bv 0)) htrg).mp .bv
    exact .case h0 hL.underBinder hR.underBinder
  have hZi : ∀ e, Z.instantiate e = .case e L R := by
    intro e
    unfold Tm.instantiate
    change Tm.case e (Tm.bsubst _ (Tm.underBinder L)) (Tm.bsubst _ (Tm.underBinder R)) = _
    rw [underBinder_inst, underBinder_inst]
  have E := PCtx.known_subst c (PCtx.read c hc hd) hk hpure hZ
  rw [hZi, hZi] at E
  rcases hv with ⟨hv, hj⟩ | ⟨hv, hj⟩
  · subst hv
    have hb : HasType Φ Γ₀ Γ (.bv j : Tm Empty Φ n) A := hj ▸ .bv
    refine .inl ⟨j, hj, E.trans (PCtx.fill_equiv c ?_)⟩
    rw [show (pinRen (A := A) j hj).toFun = Fin.cases j (fun i => i) from rfl, ← inst_bv]
    exact (Equiv.caseBetaL hb hL hR).trans (Equiv.letBeta .bv hb hL)
  · subst hv
    have hb : HasType Φ Γ₀ Γ (.bv j : Tm Empty Φ n) B := hj ▸ .bv
    refine .inr ⟨j, hj, E.trans (PCtx.fill_equiv c ?_)⟩
    rw [show (pinRen (A := B) j hj).toFun = Fin.cases j (fun i => i) from rfl, ← inst_bv]
    exact (Equiv.caseBetaR hb hL hR).trans (Equiv.letBeta .bv hb hR)

/-- A derivation of a weakened term. -/
@[expose] noncomputable def liftD {n : Nat} {Γ : BoundCtx (Ty α) n} (X : Ty α) {S : Tm Empty Φ n}
    (dS : Derivation Φ Γ₀ Γ S C) : Derivation Φ Γ₀ (Γ.snoc X) (S.rename Fin.succ) C :=
  Classical.choice (Derivation.ofHasType (dS.toHasType.rename (BoundCtx.Renaming.succ Γ X)))

/-- **A fresh test against anything.** Its key is inserted around the other
program and both branches are compared under the extended closure. -/
theorem node_case_t {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (f : Φ)
    (arg : Symbol Γ (instrSrc (τ := Ty α) f)) {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    {L R : Tm Empty Φ (n + 1)} (dL : Derivation Φ Γ₀ (Γ.snoc A) L C)
    (dR : Derivation Φ Γ₀ (Γ.snoc B) R C) {S : Tm Empty Φ n} (dS : Derivation Φ Γ₀ Γ S C)
    (hk : (⟨f, arg⟩ : Query Φ Γ) ∉ c.path.keys) (hf : IsPure pe f)
    (IHl : TGoal pe (c.left f arg htrg R dR) L (S.rename Fin.succ))
    (IHr : TGoal pe (c.right f arg htrg (S.rename Fin.succ) (liftD A dS)) R (S.rename Fin.succ)) :
    TGoal pe c (.case (.op f arg.term) L R) S := by
  intro hc hd d₁ d₂ H
  have te : HasType Φ Γ₀ Γ (.op f arg.term) (.coprod A B) := (opDerivation htrg arg.derivation).toHasType
  let dSA := liftD A dS
  let dSB := liftD B dS
  have Eins : Equiv pe Γ₀ Γ S (.case (.op f arg.term) (S.rename Fin.succ) (S.rename Fin.succ)) C :=
    (TestTreeProofs.case_insert (.op hf (Bool.BoolProofs.symbol_pure arg)) te dS.toHasType).symm
  have E2 := PCtx.fill_equiv c Eins
  let D₁ : Derivation Φ Γ₀ Γ (.case (.op f arg.term) L R) C := .case (opDerivation htrg arg.derivation) dL dR
  let D₂ : Derivation Φ Γ₀ Γ (.case (.op f arg.term) (S.rename Fin.succ) (S.rename Fin.succ)) C :=
    .case (opDerivation htrg arg.derivation) dSA dSB
  have H' : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
      compat pe c.path ch ρ → mrun (choiceModel pe ch) D₁ ρ = mrun (choiceModel pe ch) D₂ ρ :=
    fun ch htot ρ sep hcp => (runs_eq D₁ d₁ ch htot ρ sep).trans ((H ch htot ρ sep hcp).trans
      (PCtx.desc_abort c hc d₂ D₂ (.equiv E2) ch htot ρ sep hcp))
  have hnot : ¬ ProdTy (instrTrg (τ := Ty α) f) := fun h => by rw [htrg] at h; exact h
  have left := IHl ⟨hf, hc⟩ ⟨hk, hd⟩ dL dSA (by
    intro ch htot ρ sep hcp
    obtain ⟨hcp, hpin⟩ := hcp
    have run := H' ch htot (tail ρ) (separated_tail sep) hcp
    have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
      ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
    rw [env_snoc_eta ρ]
    exact (SumPayloadProofs.mrun_query_inl htrg arg dL dR (tail ρ) pinned).symm.trans
      (run.trans (SumPayloadProofs.mrun_query_inl htrg arg dSA dSB (tail ρ) pinned)))
  have right := IHr ⟨hf, hc⟩ ⟨hk, hd⟩ dR dSB (by
    intro ch htot ρ sep hcp
    obtain ⟨hcp, hpin⟩ := hcp
    have run := H' ch htot (tail ρ) (separated_tail sep) hcp
    have pinned := SumPayloadProofs.eval_choice_sum (ch := ch) hf hnot
      ((Free.ofSymbol (Φ := Φ) (pe := pe) arg).eval (tail ρ)) hpin
    rw [env_snoc_eta ρ]
    exact (SumPayloadProofs.mrun_query_inr htrg arg dL dR (tail ρ) pinned).symm.trans
      (run.trans (SumPayloadProofs.mrun_query_inr htrg arg dSA dSB (tail ρ) pinned)))
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E2.symm
  exact (left.trans right).trans N

/-- **A return against a request.** The request is observed; the return's
run is pure. -/
theorem leaf_req_t (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : PCtx Φ Δ C Γ) (F : LeafFill Φ Γ C) (hF : RetLeaf pe F) {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Γ (instrSrc (τ := Ty α) g)) {u : Tm Empty Φ (n + 1)}
    (du : Derivation Φ Γ₀ (Γ.snoc (instrTrg (τ := Ty α) g)) u C) :
    TGoal pe c (bindQueries F.q F.body) (.let₁ (.op g a.term) u) := by
  intro _ hd d₁ d₂ H
  obtain ⟨k₁, q₁, b₁, e₁⟩ := F
  cases k₁ with
  | succ k => exact hF.elim
  | zero =>
    refine PCtx.fill_abort c ?_
    rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
    · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (ClosureProofs.left_total hps) ρ sep
      have run := H ch' htot' ρ sep hcp
      obtain ⟨v, hv⟩ := SpineAlignProofs.leaf_pure (ch := ch') e₁ hF.1 hF.2 ρ
      have r₂ := ReplyQueryProofs.mrun_request (ch := ch') hg a du ρ
      exact absurd (hv.symm.trans ((runs_eq e₁ d₁ ch' htot' ρ sep).trans (run.trans
        ((runs_eq d₂ (.let₁ (.op (f := g) a.derivation) du) ch' htot' ρ sep).trans r₂))))
        SpineAlignProofs.pure_ne_pending
    · exact DeadReplyProofs.dead_collapse hdead d₁ d₂

/-- **Two returns.** -/
theorem leaf_leaf_t (hps : PureSum (α := α) (Φ := Φ) pe) {n : Nat} {Γ : BoundCtx (Ty α) n}
    (c : PCtx Φ Δ C Γ) (F₁ F₂ : LeafFill Φ Γ C) (h₁ : RetLeaf pe F₁) (h₂ : RetLeaf pe F₂) :
    TGoal pe c (bindQueries F₁.q F₁.body) (bindQueries F₂.q F₂.body) := fun hc hd d₁ d₂ H =>
  ClosureProofs.leaf_leaf hps c F₁ F₂ hc hd trivial trivial h₁ h₂ (fun ch htot ρ sep hcp =>
    (runs_eq _ d₁ ch htot ρ sep).trans ((H ch htot ρ sep hcp).trans (runs_eq d₂ _ ch htot ρ sep)))

end Steps

section Main

/-- The induction statement. -/
@[expose] def Stmt (pe : ε) (N : Nat) : Prop :=
  ∀ {n : Nat} {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (S₁ : ShapeTree Φ Γ) (F₁ : S₁.Fill C)
    (S₂ : ShapeTree Φ Γ) (F₂ : S₂.Fill C), size S₁ + size S₂ = N → S₁.OpsOK pe → S₂.OpsOK pe →
      S₁.RetOK pe F₁ → S₂.RetOK pe F₂ → TGoal pe c (S₁.term F₁) (S₂.term F₂)

/-- A test first, against anything: pruned if its key is pinned, inserted
otherwise. -/
theorem node_first {N : Nat} (ih : ∀ m < N, Stmt (Δ := Δ) (C := C) (Φ := Φ) pe m) {n : Nat}
    {Γ : BoundCtx (Ty α) n} (c : PCtx Φ Δ C Γ) (f : Φ) (arg : Symbol Γ (instrSrc (τ := Ty α) f))
    {A B : Ty α} (htrg : instrTrg (τ := Ty α) f = .coprod A B) (l : ShapeTree Φ (Γ.snoc A))
    (r : ShapeTree Φ (Γ.snoc B)) (F₁ : (ShapeTree.node f arg htrg l r).Fill C) (S₂ : ShapeTree Φ Γ)
    (F₂ : S₂.Fill C) (hN : size (ShapeTree.node f arg htrg l r) + size S₂ = N)
    (h₁ : (ShapeTree.node f arg htrg l r).OpsOK pe) (h₂ : S₂.OpsOK pe)
    (r₁ : (ShapeTree.node f arg htrg l r).RetOK pe F₁) (r₂ : S₂.RetOK pe F₂) :
    TGoal pe c ((ShapeTree.node f arg htrg l r).term F₁) (S₂.term F₂) := by
  change size l + size r + 1 + size S₂ = N at hN
  by_cases hpin : (⟨f, arg⟩ : Query Φ Γ) ∈ c.kn.map Prod.fst
  · intro hc hd d₁ d₂ H
    obtain ⟨v, hv⟩ := lookupK_some c.kn hpin
    rcases prune_node c hc hd arg htrg (typed l F₁.1) (typed r F₁.2) hv with ⟨j, hj, E⟩ | ⟨j, hj, E⟩
    · have ih' := ih _ (by rw [size_rename]; omega) c (rename l (pinRen j hj)) (fillRename l _ F₁.1) S₂ F₂
        rfl (opsOK_rename l _ h₁.2.1) h₂ (retOK_rename l _ F₁.1 r₁.1) r₂
      rw [term_rename] at ih'
      let D := Classical.choice (Derivation.ofHasType ((typed l F₁.1).rename (pinRen j hj)))
      have N₀ : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
      exact N₀.trans (ih' hc hd D d₂ (fun ch htot ρ sep hcp =>
        (PCtx.desc_abort c hc D d₁ (.equiv E.symm) ch htot ρ sep hcp).trans (H ch htot ρ sep hcp)))
    · have ih' := ih _ (by rw [size_rename]; omega) c (rename r (pinRen j hj)) (fillRename r _ F₁.2) S₂ F₂
        rfl (opsOK_rename r _ h₁.2.2) h₂ (retOK_rename r _ F₁.2 r₁.2) r₂
      rw [term_rename] at ih'
      let D := Classical.choice (Derivation.ofHasType ((typed r F₁.2).rename (pinRen j hj)))
      have N₀ : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
      exact N₀.trans (ih' hc hd D d₂ (fun ch htot ρ sep hcp =>
        (PCtx.desc_abort c hc D d₁ (.equiv E.symm) ch htot ρ sep hcp).trans (H ch htot ρ sep hcp)))
  · have hk : (⟨f, arg⟩ : Query Φ Γ) ∉ c.path.keys := by rw [← c.kn_keys]; exact hpin
    let dS := der S₂ F₂
    have IHl := ih _ (by rw [size_rename]; omega) (c.left f arg htrg (r.term F₁.2) (der r F₁.2)) l F₁.1
      (rename S₂ (BoundCtx.Renaming.succ Γ A)) (fillRename S₂ _ F₂) rfl h₁.2.1 (opsOK_rename S₂ _ h₂)
      r₁.1 (retOK_rename S₂ _ F₂ r₂)
    have IHr := ih _ (by rw [size_rename]; omega)
      (c.right f arg htrg ((S₂.term F₂).rename Fin.succ) (liftD A dS)) r F₁.2
      (rename S₂ (BoundCtx.Renaming.succ Γ B)) (fillRename S₂ _ F₂) rfl h₁.2.2 (opsOK_rename S₂ _ h₂)
      r₁.2 (retOK_rename S₂ _ F₂ r₂)
    rw [term_rename] at IHl IHr
    exact node_case_t c f arg htrg (der l F₁.1) (der r F₁.2) dS hk h₁.1 IHl IHr

theorem main (hps : PureSum (α := α) (Φ := Φ) pe) : ∀ N, Stmt (Δ := Δ) (C := C) (Φ := Φ) pe N := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro n Γ c S₁ F₁ S₂ F₂ hN h₁ h₂ r₁ r₂
  cases S₁ with
  | node f arg htrg l r => exact node_first ih c f arg htrg l r F₁ S₂ F₂ hN h₁ h₂ r₁ r₂
  | leaf =>
    cases S₂ with
    | node f arg htrg l r =>
      exact tgoal_symm (node_first ih c f arg htrg l r F₂ .leaf F₁ (by rw [← hN]; omega) h₂ h₁ r₂ r₁)
    | leaf => exact leaf_leaf_t hps c F₁ F₂ r₁ r₂
    | req g a k => exact leaf_req_t hps c F₁ r₁ h₂.1 a (Classical.choice (Derivation.ofHasType
        (ShapeDispProofs.disp_typed _ fun s => typed (k s) (F₂ s))))
  | req g a k₁ =>
    cases S₂ with
    | node f arg htrg l r =>
      exact tgoal_symm (node_first ih c f arg htrg l r F₂ (.req g a k₁) F₁ (by rw [← hN]; omega)
        h₂ h₁ r₂ r₁)
    | leaf =>
      exact tgoal_symm (leaf_req_t hps c F₂ r₂ h₁.1 a (Classical.choice (Derivation.ofHasType
        (ShapeDispProofs.disp_typed _ fun s => typed (k₁ s) (F₁ s)))))
    | req g' a' k₂ =>
      intro hc hd d₁ d₂ H
      let D₁ : Derivation Φ Γ₀ _ (Shape.disp _ Γ (fun s => (k₁ s).term (F₁ s))) C :=
        Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ fun s => typed (k₁ s) (F₁ s)))
      let D₂ : Derivation Φ Γ₀ _ (Shape.disp _ Γ (fun s => (k₂ s).term (F₂ s))) C :=
        Classical.choice (Derivation.ofHasType (ShapeDispProofs.disp_typed _ fun s => typed (k₂ s) (F₂ s)))
      have H' : ∀ ch : Choice α Φ, ChoiceTotal pe ch → ∀ ρ : BoundEnv (CVal α Φ) Γ, Separated ρ →
          compat pe c.path ch ρ →
            mrun (choiceModel pe ch) (.let₁ (.op (f := g) a.derivation) D₁) ρ =
              mrun (choiceModel pe ch) (.let₁ (.op (f := g') a'.derivation) D₂) ρ :=
        fun ch htot ρ sep hcp => (runs_eq _ d₁ ch htot ρ sep).trans
          ((H ch htot ρ sep hcp).trans (runs_eq d₂ _ ch htot ρ sep))
      rcases DeadReplyProofs.separated_or_dead (Φ := Φ) Γ with ⟨ρ, sep⟩ | hdead
      · obtain ⟨ch', htot', hcp, -⟩ := build c.path hd _ (ClosureProofs.left_total hps) ρ sep
        have run := H' ch' htot' ρ sep hcp
        rw [ReplyQueryProofs.mrun_request h₁.1, ReplyQueryProofs.mrun_request h₂.1] at run
        obtain ⟨hgg, hx⟩ := ClosureProofs.heads run
        subst hgg
        have ha := MultiQueryProofs.symbol_eval_injective (pe := pe) sep (eq_of_heq hx)
        subst ha
        exact ClosureProofs.shape_step_t c g a _ _ (fun s => der (k₁ s) (F₁ s)) (fun s => der (k₂ s) (F₂ s))
          (fun s K dK runs => ih _ (by
              have := size_child g a k₁ s
              have := size_child g a k₂ s
              omega) (c.shapeS g a s K dK) (k₁ s) (F₁ s) (k₂ s) (F₂ s) rfl (h₁.2 s) (h₂.2 s) (r₁ s) (r₂ s)
            ⟨h₁.1, hc⟩ (ClosureProofs.shPath_distinct s c.path hd) _ _ runs)
          h₁.1 D₁ D₂ H'
      · exact PCtx.fill_abort c (DeadReplyProofs.dead_collapse hdead d₁ d₂)

/-- **Rank-free completeness for shape trees.** -/
theorem tree_iff (hps : PureSum (α := α) (Φ := Φ) pe) (X Y : ShapeTree Φ Δ) (F : X.Fill C)
    (G : Y.Fill C) (hX : X.OpsOK pe) (hY : Y.OpsOK pe) (rX : X.RetOK pe F) (rY : Y.RetOK pe G)
    (d₁ : Derivation Φ Γ₀ Δ (X.term F) C) (d₂ : Derivation Φ Γ₀ Δ (Y.term G) C) :
    AbortEquiv pe Γ₀ Δ (X.term F) (Y.term G) C ↔ ValidAt pe d₁ d₂ :=
  ⟨fun h => validAt_of_abortEquiv _ _ h, fun h =>
    main hps _ PCtx.root X F Y G rfl hX hY rX rY trivial trivial d₁ d₂
      (fun _ htot ρ _ _ => SumPayloadProofs.mrun_of_validAt (SumPayloadProofs.choice_pure htot) h ρ)⟩

end Main


section Source

omit [HasEff Φ ε] in
private theorem op_inv {n : Nat} {Γ : BoundCtx (Ty α) n} {t : Tm Empty Φ n} {X : Ty α}
    (h : HasType Φ Γ₀ Γ t X) {f : Φ} {a : Tm Empty Φ n} (ht : t = .op f a) :
    X = instrTrg (τ := Ty α) f ∧ HasType Φ Γ₀ Γ a (instrSrc (τ := Ty α) f) := by
  cases h <;> cases ht
  exact ⟨rfl, ‹_›⟩

/-- **Compilation.** A typed source term with a `ShapeSrc` witness is
repaired-equal to a shape tree with pure tests, effectful requests and
returns. At a request, the continuation is the dispatch of its shape
openings (`disp_eta`), each compiled. -/
theorem compile : {n : Nat} → {Γ : BoundCtx (Ty α) n} → {t : Tm Empty Φ n} → ShapeSrc pe Γ t →
    ∀ {C : Ty α}, HasType Φ Γ₀ Γ t C →
      ∃ T : ShapeTree Φ Γ, ∃ F : T.Fill C,
        AbortEquiv pe Γ₀ Γ t (T.term F) C ∧ T.OpsOK pe ∧ T.RetOK pe F := by
  intro n Γ t h
  induction h with
  | ret hp hc =>
    intro C ht
    exact ⟨.leaf, ⟨0, Fin.elim0, _, Classical.choice (Derivation.ofHasType ht)⟩, Refinement.refl ht,
      trivial, hp, hc⟩
  | @case n Γ f s A B htrg l r hf _ _ ihl ihr =>
    intro C ht
    cases ht with
    | case he hl hr =>
      obtain ⟨hX, _⟩ := op_inv he rfl
      have hAB := hX.trans htrg
      cases hAB
      obtain ⟨Tl, Fl, El, ol, rl⟩ := ihl hl
      obtain ⟨Tr, Fr, Er, or_, rr⟩ := ihr hr
      exact ⟨.node f s htrg Tl Tr, (Fl, Fr), Refinement.case (Refinement.refl he) El Er, ⟨hf, ol, or_⟩,
        rl, rr⟩
  | @req n Γ g s k hg _ ih =>
    intro C ht
    cases ht with
    | let₁ ha hk =>
      obtain ⟨hX, _⟩ := op_inv ha rfl
      subst hX
      have each := fun sh : Shape (instrTrg (τ := Ty α) g) => ih sh (sh.open_typed hk)
      choose T F E o r using each
      exact ⟨.req g s T, F, ReplyQueryProofs.request_congr s
        ((ShapeDispProofs.disp_eta _ hk).trans (ShapeDispProofs.disp_congr _ E)), ⟨hg, o⟩, r⟩
  | beta hp _ ih =>
    intro C ht
    cases ht with
    | let₁ ha hb =>
      obtain ⟨T, F, E, o, r⟩ := ih (hb.instantiate ha)
      have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.letBeta hp ha hb)
      exact ⟨T, F, N.trans E, o, r⟩
  | caseInl _ ih =>
    intro C ht
    cases ht with
    | case he hl hr =>
      cases he with
      | inl ha =>
        obtain ⟨T, F, E, o, r⟩ := ih (.let₁ ha hl)
        have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.caseBetaL ha hl hr)
        exact ⟨T, F, N.trans E, o, r⟩
  | caseInr _ ih =>
    intro C ht
    cases ht with
    | case he hl hr =>
      cases he with
      | inr hb =>
        obtain ⟨T, F, E, o, r⟩ := ih (.let₁ hb hr)
        have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.caseBetaR hb hl hr)
        exact ⟨T, F, N.trans E, o, r⟩
  | pairLet _ ih =>
    intro C ht
    cases ht with
    | let₂ he hk =>
      cases he with
      | pair ha hb =>
        obtain ⟨T, F, E, o, r⟩ := ih (.let₁ ha (.let₁ hb.lift hk))
        have N : AbortEquiv pe Γ₀ _ _ _ _ := .equiv (Equiv.pairBeta ha hb hk)
        exact ⟨T, F, N.trans E, o, r⟩

/-- **Completeness for source terms with shape requests.** -/
theorem src_iff (hps : PureSum (α := α) (Φ := Φ) pe) {t u : Tm Empty Φ d}
    (e₁ : Derivation Φ Γ₀ Δ t C) (e₂ : Derivation Φ Γ₀ Δ u C)
    (ht : ShapeSrc pe Δ t) (hu : ShapeSrc pe Δ u) :
    AbortEquiv pe Γ₀ Δ t u C ↔ ValidAt pe e₁ e₂ := by
  refine ⟨fun h => validAt_of_abortEquiv _ _ h, fun h => ?_⟩
  obtain ⟨T, F, Et, oT, rT⟩ := compile ht e₁.toHasType
  obtain ⟨U, G, Eu, oU, rU⟩ := compile hu e₂.toHasType
  have valid : ValidAt pe (der T F) (der U G) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv (der T F) e₁ Et.symm) h)
      (validAt_of_abortEquiv e₂ (der U G) Eu)
  have core := (tree_iff hps T U F G oT oU rT rU (der T F) (der U G)).mpr valid
  exact Et.trans (core.trans Eu.symm)

end Source

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.ShapeTreeProofs
