module

public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveAlias
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks

/-! # Mixed branch lists with exact prefix repeats

A branch list may repeat the weakened prefix key `branchKey f arg X` at any
positions. Binding the list is natively a substitution of its query terms
(`bind_beta`), in which every repeat is the prefix query itself. Inside the
branch that prefix query is the known injection of the payload
(`collapse_hole_left`/`_right`, from `case_known`). The substitution with
injections is in turn the substitution of a filtered list `K` without the
prefix key, read along `subSlots`. Every repeat goes to the injection of the
payload and every other entry to its own answer in `K`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixedProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm TypedSubst)
open Reply (Γ₀)
open Silmaril.Isotope.Semantics (BoundEnv)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open QueryReplayProofs (querySubst_slot querySubst_weaken querySubst_typed answerCtx_slot)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Subst

variable {N : Nat} {Γ : BoundCtx (Ty α) N}

open Classical in
/-- The query terms, with every exact `key` answer replaced by `z`. -/
@[expose] noncomputable def keySubst (key : Query Φ Γ) (z : Tm Empty Φ N) :
    {k : Nat} → (Fin k → Query Φ Γ) → Fin (N + k) → Tm Empty Φ N
  | 0, _ => Tm.bv
  | k + 1, q => Fin.cases
      (if q (Fin.last k) = key then z else .op (q (Fin.last k)).op (q (Fin.last k)).arg.term)
      (keySubst key z (fun i : Fin k => q i.castSucc))

open Classical in
/-- The same with a hole, slot `0`, for every `key` answer. -/
@[expose] noncomputable def keyHole (key : Query Φ Γ) :
    {k : Nat} → (Fin k → Query Φ Γ) → Fin (N + k) → Tm Empty Φ (N + 1)
  | 0, _ => fun j => .bv j.succ
  | k + 1, q => Fin.cases
      (if q (Fin.last k) = key then .bv 0
        else (Tm.op (q (Fin.last k)).op (q (Fin.last k)).arg.term).rename Fin.succ)
      (keyHole key (fun i : Fin k => q i.castSucc))

/-- Read a list into a list `K` without `key`: entries located by `μ` go to
their answers in `K`, and the others go to `inj`. -/
@[expose] def subSlots {m : Nat} (K : Fin m → Query Φ Γ) (inj : Tm Empty Φ (N + m)) :
    {k : Nat} → (Fin k → Option (Fin m)) → Fin (N + k) → Tm Empty Φ (N + m)
  | 0, _ => fun j => .bv ((answerWeaken Γ K).toFun j)
  | k + 1, μ => Fin.cases
      (match μ (Fin.last k) with
        | some j => .bv (answerSlot N j)
        | none => inj)
      (subSlots K inj (fun i : Fin k => μ i.castSucc))

open Classical in
omit [HasEff Φ ε] in
theorem keySubst_key (key : Query Φ Γ) : {k : Nat} → (q : Fin k → Query Φ Γ) →
    ∀ j, keySubst key (.op key.op key.arg.term) q j = querySubst q j
  | 0, _, _ => rfl
  | k + 1, q, j => by
    cases j using Fin.cases with
    | zero =>
      change (if q (Fin.last k) = key then _ else _) = _
      split
      · next h => subst h; rfl
      · rfl
    | succ j => exact keySubst_key key (fun i : Fin k => q i.castSucc) j

open Classical in
omit [HasEff Φ ε] in
theorem keyHole_instantiate (key : Query Φ Γ) (z : Tm Empty Φ N) : {k : Nat} →
    (q : Fin k → Query Φ Γ) → ∀ j, Tm.instantiate (keyHole key q j) z = keySubst key z q j
  | 0, _, _ => rfl
  | k + 1, q, j => by
    cases j using Fin.cases with
    | zero =>
      change Tm.instantiate (if q (Fin.last k) = key then _ else _) z =
        (if q (Fin.last k) = key then _ else _)
      split
      · rfl
      · unfold Tm.instantiate
        rw [Tm.bsubst_rename]
        exact Tm.bsubst_id _
    | succ j => exact keyHole_instantiate key z (fun i : Fin k => q i.castSucc) j

open Classical in
omit [HasEff Φ ε] in
theorem subSlots_subst {m : Nat} (key : Query Φ Γ) (K : Fin m → Query Φ Γ)
    (inj : Tm Empty Φ (N + m)) (z : Tm Empty Φ N) (hinj : inj.bsubst (querySubst K) = z) :
    {k : Nat} → (q : Fin k → Query Φ Γ) → (μ : Fin k → Option (Fin m)) →
    (∀ i j, μ i = some j → K j = q i ∧ q i ≠ key) → (∀ i, μ i = none → q i = key) →
      ∀ j, (subSlots K inj μ j).bsubst (querySubst K) = keySubst key z q j
  | 0, _, _, _, _, j => querySubst_weaken K j
  | k + 1, q, μ, hsome, hnone, j => by
    cases j using Fin.cases with
    | zero =>
      change (match μ (Fin.last k) with
          | some j => (Tm.bv (answerSlot N j) : Tm Empty Φ (N + m))
          | none => inj).bsubst (querySubst K) =
        (if q (Fin.last k) = key then z else _)
      rcases hμ : μ (Fin.last k) with _ | j
      · show inj.bsubst (querySubst K) = _
        split
        · exact hinj
        · next h => exact absurd (hnone _ hμ) h
      · obtain ⟨hK, hne⟩ := hsome _ _ hμ
        show querySubst K (answerSlot N j) = _
        split
        · next h => exact absurd h hne
        · rw [querySubst_slot, hK]
    | succ j =>
      exact subSlots_subst key K inj z hinj (fun i : Fin k => q i.castSucc)
        (fun i => μ i.castSucc) (fun i => hsome i.castSucc) (fun i => hnone i.castSucc) j

open Classical in
omit [HasEff Φ ε] in
theorem keyHole_typed (key : Query Φ Γ) {T : Ty α} (hT : instrTrg (τ := Ty α) key.op = T) :
    {k : Nat} → (q : Fin k → Query Φ Γ) →
      TypedSubst (Γ := Γ₀) (answerCtx Γ q) (Γ.snoc T) (keyHole key q)
  | 0, _ => fun _ => .bv
  | k + 1, q => by
    intro j
    cases j using Fin.cases with
    | zero =>
      change HasType Φ Γ₀ _ (if q (Fin.last k) = key then _ else _)
        (instrTrg (τ := Ty α) (q (Fin.last k)).op)
      split
      · next h =>
        rw [h, hT]
        exact .bv
      · exact (Derivation.op (f := (q (Fin.last k)).op) (q (Fin.last k)).arg.derivation :
          Derivation Φ Γ₀ Γ _ _).toHasType.rename (BoundCtx.Renaming.succ Γ T)
    | succ j => exact keyHole_typed key hT (fun i : Fin k => q i.castSucc) j

omit [HasEff Φ ε] in
theorem subSlots_typed {m : Nat} (key : Query Φ Γ) (K : Fin m → Query Φ Γ)
    (inj : Tm Empty Φ (N + m))
    (hinj : HasType Φ Γ₀ (answerCtx Γ K) inj (instrTrg (τ := Ty α) key.op)) :
    {k : Nat} → (q : Fin k → Query Φ Γ) → (μ : Fin k → Option (Fin m)) →
    (∀ i j, μ i = some j → K j = q i ∧ q i ≠ key) → (∀ i, μ i = none → q i = key) →
      TypedSubst (Γ := Γ₀) (answerCtx Γ q) (answerCtx Γ K) (subSlots K inj μ)
  | 0, _, _, _, _ => fun j => by
    have := (answerWeaken Γ K).typed j
    show HasType Φ Γ₀ _ (.bv _) (Γ.get j)
    rw [← this]
    exact .bv
  | k + 1, q, μ, hsome, hnone => by
    intro j
    cases j using Fin.cases with
    | zero =>
      change HasType Φ Γ₀ _ (match μ (Fin.last k) with
          | some j => (Tm.bv (answerSlot N j) : Tm Empty Φ (N + m))
          | none => inj) (instrTrg (τ := Ty α) (q (Fin.last k)).op)
      rcases hμ : μ (Fin.last k) with _ | j
      · rw [hnone _ hμ]
        exact hinj
      · obtain ⟨hK, _⟩ := hsome _ _ hμ
        have := answerCtx_slot K j
        rw [hK] at this
        rw [← this]
        exact .bv
    | succ j =>
      exact subSlots_typed key K inj hinj (fun i : Fin k => q i.castSucc) (fun i => μ i.castSucc)
        (fun i => hsome i.castSucc) (fun i => hnone i.castSucc) j

theorem prodCalls_bsubst {n m : Nat} {σ : Fin n → Tm Empty Φ m}
    (hσ : ∀ i, ProdCalls (α := α) pe (σ i)) {t : Tm Empty Φ n} (h : ProdCalls (α := α) pe t) :
    ProdCalls (α := α) pe (t.bsubst σ) := by
  have up : ∀ {n m : Nat} {σ : Fin n → Tm Empty Φ m}, (∀ i, ProdCalls (α := α) pe (σ i)) →
      ∀ i, ProdCalls (α := α) pe (Tm.upSub σ i) := fun hσ i =>
    Fin.cases trivial (fun j => QueryReplayProofs.prodCalls_rename _ (hσ j)) i
  induction t generalizing m with
  | fv | unit => trivial
  | bv i => exact hσ i
  | op _ _ ih => exact ⟨h.1, ih hσ h.2⟩
  | let₁ _ _ iha ihb => exact ⟨iha hσ h.1, ihb (σ := Tm.upSub σ) (up hσ) h.2⟩
  | pair _ _ iha ihb => exact ⟨iha hσ h.1, ihb hσ h.2⟩
  | let₂ _ _ iha ihb =>
    exact ⟨iha hσ h.1, ihb (σ := Tm.upSub (Tm.upSub σ)) (up (up hσ)) h.2⟩
  | inl _ ih | inr _ ih | abort _ ih => exact ih hσ h
  | case _ _ _ ihe ihl ihr =>
    exact ⟨ihe hσ h.1, ihl (σ := Tm.upSub σ) (up hσ) h.2.1, ihr (σ := Tm.upSub σ) (up hσ) h.2.2⟩

end Subst

section Collapse

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {A B C : Ty α}

/-- **Right companion of `alias_collapse`.** Repeating a pure sum query at
the head of its right branch is the right injection of the payload. -/
theorem alias_collapse_inr {e : Tm Empty Φ n} {k : Tm Empty Φ (n + 2)} {l : Tm Empty Φ (n + 1)}
    (pe' : Pure pe e) (te : HasType Φ Γ₀ Δ e (.coprod A B))
    (tl : HasType Φ Γ₀ (Δ.snoc A) l C)
    (tk : HasType Φ Γ₀ ((Δ.snoc B).snoc (.coprod A B)) k C) :
    Equiv pe Γ₀ Δ (.case e l (.let₁ (e.rename Fin.succ) k))
      (.case e l (Tm.instantiate k (.inr (.bv 0)))) C := by
  let S := Δ.snoc (.coprod A B)
  let W := BoundCtx.Renaming.succ Δ (.coprod A B)
  let kx : Tm Empty Φ (n + 3) := k.rename (Tm.up (Tm.up Fin.succ))
  let lx : Tm Empty Φ (n + 2) := l.rename (Tm.up Fin.succ)
  have tkx : HasType Φ Γ₀ ((S.snoc B).snoc (.coprod A B)) kx C := tk.rename ((W.up B).up _)
  have tlx : HasType Φ Γ₀ (S.snoc A) lx C := tl.rename (W.up A)
  have tbv1 : HasType Φ Γ₀ (S.snoc B) (.bv 1) (.coprod A B) := .bv
  have tm1 : HasType Φ Γ₀ (S.snoc B) (Tm.instantiate kx (.bv 1)) C := tkx.instantiate tbv1
  have tm0 : HasType Φ Γ₀ (S.snoc B) (.let₁ (.bv 1) kx) C := .let₁ tbv1 tkx
  have tslot : HasType Φ Γ₀ S (.bv 0) (.coprod A B) := .bv
  have betaX := Equiv.letBeta (pureEff := pe) pe' te (HasType.case tslot tlx tm0)
  have instX : Tm.instantiate (.case (.bv 0) lx (.let₁ (.bv 1) kx)) e =
      .case e l (.let₁ (e.rename Fin.succ) k) := by
    unfold Tm.instantiate
    change Tm.case e (lx.bsubst (Tm.upSub (Fin.cases e Tm.bv))) (Tm.let₁ (Tm.lift e)
        (kx.bsubst (Tm.upSub (Tm.upSub (Fin.cases e Tm.bv))))) = _
    rw [Tm.bsubst_rename, Tm.bsubst_rename]
    congr 1
    · refine (Tm.bsubst_congr (fun i => ?_) l).trans (Tm.bsubst_id l)
      cases i using Fin.cases <;> rfl
    · congr 1
      refine (Tm.bsubst_congr (fun i => ?_) k).trans (Tm.bsubst_id k)
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
  rw [instX] at betaX
  have stepB := Equiv.letBeta (pureEff := pe) (Γ := Γ₀) .bv tbv1 tkx
  have known := SumProofs.case_known (pe := pe) tlx tm1
  have tl2 := tlx.bsubst SumProofs.knownInl_typed
  have tm2 := tm1.bsubst SumProofs.knownInr_typed
  have betaY := Equiv.letBeta (pureEff := pe) pe' te (HasType.case tslot tl2 tm2)
  have instY : Tm.instantiate (.case (.bv 0) (lx.bsubst knownInl)
      ((Tm.instantiate kx (.bv 1)).bsubst knownInr)) e =
      .case e l (Tm.instantiate k (.inr (.bv 0))) := by
    unfold Tm.instantiate
    change Tm.case e ((lx.bsubst knownInl).bsubst (Tm.upSub (Fin.cases e Tm.bv)))
      (((kx.bsubst (Fin.cases (.bv 1) Tm.bv)).bsubst knownInr).bsubst
        (Tm.upSub (Fin.cases e Tm.bv))) = _
    rw [Tm.bsubst_comp, Tm.bsubst_rename, Tm.bsubst_comp, Tm.bsubst_comp, Tm.bsubst_rename]
    congr 1
    · refine (Tm.bsubst_congr (fun i => ?_) l).trans (Tm.bsubst_id l)
      cases i using Fin.cases <;> rfl
    · refine Tm.bsubst_congr (fun i => ?_) k
      cases i using Fin.cases with
      | zero => rfl
      | succ i => cases i using Fin.cases <;> rfl
  rw [instY] at betaY
  exact betaX.symm.trans ((Equiv.let₁ (.refl te)
    ((Equiv.case (.refl tslot) (.refl tlx) stepB).trans known)).trans betaY)

/-- Inside the left branch, every hole filled with the prefix query is the
left injection of the payload. -/
theorem collapse_hole_left {e : Tm Empty Φ n} {L : Tm Empty Φ (n + 2)} {r : Tm Empty Φ (n + 1)}
    (pe' : Pure pe e) (te : HasType Φ Γ₀ Δ e (.coprod A B))
    (tL : HasType Φ Γ₀ ((Δ.snoc A).snoc (.coprod A B)) L C) (tr : HasType Φ Γ₀ (Δ.snoc B) r C) :
    Equiv pe Γ₀ Δ (.case e (Tm.instantiate L (e.rename Fin.succ)) r)
      (.case e (Tm.instantiate L (.inl (.bv 0))) r) C :=
  (Equiv.case (.refl te) (Equiv.letBeta (pe'.rename Fin.succ)
    (te.rename (BoundCtx.Renaming.succ Δ A)) tL).symm (.refl tr)).trans
    (AdaptiveAliasProofs.alias_collapse pe' te tL tr)

theorem collapse_hole_right {e : Tm Empty Φ n} {l : Tm Empty Φ (n + 1)} {L : Tm Empty Φ (n + 2)}
    (pe' : Pure pe e) (te : HasType Φ Γ₀ Δ e (.coprod A B)) (tl : HasType Φ Γ₀ (Δ.snoc A) l C)
    (tL : HasType Φ Γ₀ ((Δ.snoc B).snoc (.coprod A B)) L C) :
    Equiv pe Γ₀ Δ (.case e l (Tm.instantiate L (e.rename Fin.succ)))
      (.case e l (Tm.instantiate L (.inr (.bv 0)))) C :=
  (Equiv.case (.refl te) (.refl tl) (Equiv.letBeta (pe'.rename Fin.succ)
    (te.rename (BoundCtx.Renaming.succ Δ B)) tL).symm).trans (alias_collapse_inr pe' te tl tL)

end Collapse

section Normalize

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

theorem subSlots_prodCalls {N m : Nat} {Γ : BoundCtx (Ty α) N} (K : Fin m → Query Φ Γ)
    {inj : Tm Empty Φ (N + m)} (hinj : ProdCalls (α := α) pe inj) :
    {k : Nat} → (μ : Fin k → Option (Fin m)) → ∀ j, ProdCalls (α := α) pe (subSlots K inj μ j)
  | 0, _, _ => trivial
  | k + 1, μ, j => by
    cases j using Fin.cases with
    | zero =>
      change ProdCalls pe (match μ (Fin.last k) with
        | some j => (Tm.bv (answerSlot N j) : Tm Empty Φ (N + m))
        | none => inj)
      rcases μ (Fin.last k) with _ | _
      · exact hinj
      · trivial
    | succ j => exact subSlots_prodCalls K hinj (fun i : Fin k => μ i.castSucc) j

omit [HasEff Φ ε] in
/-- Every list splits into the exact `key` entries and a duplicate-free list
`K` of the others. -/
theorem filter_exists {N : Nat} {Γ : BoundCtx (Ty α) N} (key : Query Φ Γ) {k : Nat}
    (q : Fin k → Query Φ Γ) :
    ∃ (m : Nat) (K : Fin m → Query Φ Γ) (μ : Fin k → Option (Fin m)),
      (∀ j, K j ≠ key ∧ ∃ i, q i = K j) ∧
      (∀ i j, μ i = some j → K j = q i ∧ q i ≠ key) ∧ (∀ i, μ i = none → q i = key) := by
  classical
  let L := (List.ofFn q).filter (fun x => decide (x ≠ key))
  obtain ⟨m, K, _, hcov, hmem⟩ := BlocksProofs.list_keys L
  have inL : ∀ i, q i ≠ key → q i ∈ L := fun i h => by
    simp only [L, List.mem_filter, List.mem_ofFn, decide_eq_true_eq]
    exact ⟨⟨i, rfl⟩, h⟩
  let μ : Fin k → Option (Fin m) := fun i =>
    if h : q i = key then none else some (hcov _ (inL i h)).choose
  refine ⟨m, K, μ, fun j => ?_, fun i j hij => ?_, fun i hi => ?_⟩
  · have := hmem j
    simp only [L, List.mem_filter, List.mem_ofFn, decide_eq_true_eq] at this
    exact ⟨this.2, this.1⟩
  · simp only [μ] at hij
    split at hij
    · cases hij
    · next h =>
      cases hij
      exact ⟨(hcov _ (inL i h)).choose_spec, h⟩
  · simp only [μ] at hi
    split at hi
    · assumption
    · cases hi

omit [HasEff Φ ε] in
private theorem bv_typed_of {N : Nat} {Γ : BoundCtx (Ty α) N} {i : Fin N} {T : Ty α}
    (h : Γ.get i = T) : HasType Φ Γ₀ Γ (.bv i) T := by
  subst h
  exact .bv

/-- The left injection of the payload, read in the answer context of `K`. -/
@[expose] def injL {m : Nat} (K : Fin m → Query Φ (Δ.snoc A)) : Tm Empty Φ (n + 1 + m) :=
  .inl (.bv ((answerWeaken (Δ.snoc A) K).toFun 0))

@[expose] def injR {m : Nat} (K : Fin m → Query Φ (Δ.snoc B)) : Tm Empty Φ (n + 1 + m) :=
  .inr (.bv ((answerWeaken (Δ.snoc B) K).toFun 0))

omit [HasEff Φ ε] in
private theorem key_term (arg : Symbol Δ (instrSrc (τ := Ty α) f)) (X : Ty α) :
    (Tm.op (branchKey f arg X).op (branchKey f arg X).arg.term : Tm Empty Φ (n + 1)) =
      (Tm.op f arg.term : Tm Empty Φ n).rename Fin.succ := by
  change Tm.op f ((arg.rename (BoundCtx.Renaming.succ Δ X)).term) = _
  rw [Symbol.rename_term]
  rfl

/-- **Left normalization.** A left branch list with exact prefix repeats at
any positions is natively the filtered list `K`, with every repeat read as
the left injection of the payload. -/
theorem normalize_left (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f)) {k m : Nat} (q : Fin k → Query Φ (Δ.snoc A))
    (hq : ∀ i, IsPure pe (q i).op) (K : Fin m → Query Φ (Δ.snoc A)) (hK : ∀ j, IsPure pe (K j).op)
    (μ : Fin k → Option (Fin m))
    (hsome : ∀ i j, μ i = some j → K j = q i ∧ q i ≠ branchKey f arg A)
    (hnone : ∀ i, μ i = none → q i = branchKey f arg A)
    {b : Tm Empty Φ (n + 1 + k)} (tb : HasType Φ Γ₀ (answerCtx _ q) b C)
    {r : Tm Empty Φ (n + 1)} (tr : HasType Φ Γ₀ (Δ.snoc B) r C) :
    Equiv pe Γ₀ Δ (.case (.op f arg.term) (bindQueries q b) r)
      (.case (.op f arg.term) (bindQueries K (b.bsubst (subSlots K (injL K) μ))) r) C := by
  let key := branchKey f arg A
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Δ (.op f arg.term) (.coprod A B) := by
    rw [← htrg]; exact (Derivation.op (f := f) arg.derivation : Derivation Φ Γ₀ Δ _ _).toHasType
  have hinjT : HasType Φ Γ₀ (answerCtx _ K) (injL K) (instrTrg (τ := Ty α) key.op) := by
    change HasType Φ Γ₀ _ _ (instrTrg (τ := Ty α) f)
    rw [htrg]
    have slot : HasType Φ Γ₀ (answerCtx _ K) (.bv ((answerWeaken (Δ.snoc A) K).toFun 0)) A := by
      exact bv_typed_of ((answerWeaken (Δ.snoc A) K).typed 0)
    exact .inl slot
  have hinj : (injL K).bsubst (querySubst K) = (.inl (.bv 0) : Tm Empty Φ (n + 1)) := by
    change Tm.inl (querySubst K ((answerWeaken (Δ.snoc A) K).toFun 0)) = _
    rw [querySubst_weaken]
  have tL := tb.bsubst (keyHole_typed key htrg q)
  have tB := tb.bsubst (subSlots_typed key K (injL K) hinjT q μ hsome hnone)
  have step1 := Equiv.case (.refl te) (QueryReplayProofs.bind_beta q hq tb) (.refl tr)
  have eq1 : b.bsubst (querySubst q) =
      Tm.instantiate (b.bsubst (keyHole key q)) ((Tm.op f arg.term : Tm Empty Φ n).rename Fin.succ) := by
    unfold Tm.instantiate
    rw [Tm.bsubst_comp]
    refine Tm.bsubst_congr (fun j => ?_) b
    rw [← key_term arg A]
    exact ((keyHole_instantiate key _ q j).trans (keySubst_key key q j)).symm
  have eq2 : Tm.instantiate (b.bsubst (keyHole key q)) (.inl (.bv 0)) =
      (b.bsubst (subSlots K (injL K) μ)).bsubst (querySubst K) := by
    unfold Tm.instantiate
    rw [Tm.bsubst_comp, Tm.bsubst_comp]
    refine Tm.bsubst_congr (fun j => ?_) b
    exact (keyHole_instantiate key _ q j).trans
      (subSlots_subst key K (injL K) _ hinj q μ hsome hnone j).symm
  rw [eq1] at step1
  have step2 := collapse_hole_left pe' te tL tr
  rw [eq2] at step2
  exact (step1.trans step2).trans
    (Equiv.case (.refl te) (QueryReplayProofs.bind_beta K hK tB).symm (.refl tr))

/-- **Right normalization.** -/
theorem normalize_right (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f)) {k m : Nat} (q : Fin k → Query Φ (Δ.snoc B))
    (hq : ∀ i, IsPure pe (q i).op) (K : Fin m → Query Φ (Δ.snoc B)) (hK : ∀ j, IsPure pe (K j).op)
    (μ : Fin k → Option (Fin m))
    (hsome : ∀ i j, μ i = some j → K j = q i ∧ q i ≠ branchKey f arg B)
    (hnone : ∀ i, μ i = none → q i = branchKey f arg B)
    {b : Tm Empty Φ (n + 1 + k)} (tb : HasType Φ Γ₀ (answerCtx _ q) b C)
    {l : Tm Empty Φ (n + 1)} (tl : HasType Φ Γ₀ (Δ.snoc A) l C) :
    Equiv pe Γ₀ Δ (.case (.op f arg.term) l (bindQueries q b))
      (.case (.op f arg.term) l (bindQueries K (b.bsubst (subSlots K (injR K) μ)))) C := by
  let key := branchKey f arg B
  have pe' : Pure pe (.op f arg.term : Tm Empty Φ n) := .op hf (Bool.BoolProofs.symbol_pure arg)
  have te : HasType Φ Γ₀ Δ (.op f arg.term) (.coprod A B) := by
    rw [← htrg]; exact (Derivation.op (f := f) arg.derivation : Derivation Φ Γ₀ Δ _ _).toHasType
  have hinjT : HasType Φ Γ₀ (answerCtx _ K) (injR K) (instrTrg (τ := Ty α) key.op) := by
    change HasType Φ Γ₀ _ _ (instrTrg (τ := Ty α) f)
    rw [htrg]
    have slot : HasType Φ Γ₀ (answerCtx _ K) (.bv ((answerWeaken (Δ.snoc B) K).toFun 0)) B := by
      exact bv_typed_of ((answerWeaken (Δ.snoc B) K).typed 0)
    exact .inr slot
  have hinj : (injR K).bsubst (querySubst K) = (.inr (.bv 0) : Tm Empty Φ (n + 1)) := by
    change Tm.inr (querySubst K ((answerWeaken (Δ.snoc B) K).toFun 0)) = _
    rw [querySubst_weaken]
  have tL := tb.bsubst (keyHole_typed key htrg q)
  have tB := tb.bsubst (subSlots_typed key K (injR K) hinjT q μ hsome hnone)
  have step1 := Equiv.case (.refl te) (.refl tl) (QueryReplayProofs.bind_beta q hq tb)
  have eq1 : b.bsubst (querySubst q) =
      Tm.instantiate (b.bsubst (keyHole key q)) ((Tm.op f arg.term : Tm Empty Φ n).rename Fin.succ) := by
    unfold Tm.instantiate
    rw [Tm.bsubst_comp]
    refine Tm.bsubst_congr (fun j => ?_) b
    rw [← key_term arg B]
    exact ((keyHole_instantiate key _ q j).trans (keySubst_key key q j)).symm
  have eq2 : Tm.instantiate (b.bsubst (keyHole key q)) (.inr (.bv 0)) =
      (b.bsubst (subSlots K (injR K) μ)).bsubst (querySubst K) := by
    unfold Tm.instantiate
    rw [Tm.bsubst_comp, Tm.bsubst_comp]
    refine Tm.bsubst_congr (fun j => ?_) b
    exact (keyHole_instantiate key _ q j).trans
      (subSlots_subst key K (injR K) _ hinj q μ hsome hnone j).symm
  rw [eq1] at step1
  have step2 := collapse_hole_right pe' te tl tL
  rw [eq2] at step2
  exact (step1.trans step2).trans
    (Equiv.case (.refl te) (.refl tl) (QueryReplayProofs.bind_beta K hK tB).symm)

end Normalize

section Reflect

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {f : Φ} {A B C : Ty α}

omit [HasEff Φ ε] in
theorem injL_typed (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f)) {m : Nat} (K : Fin m → Query Φ (Δ.snoc A)) :
    HasType Φ Γ₀ (answerCtx _ K) (injL K) (instrTrg (τ := Ty α) (branchKey f arg A).op) := by
  change HasType Φ Γ₀ _ _ (instrTrg (τ := Ty α) f)
  rw [htrg]
  exact .inl (bv_typed_of ((answerWeaken (Δ.snoc A) K).typed 0))

omit [HasEff Φ ε] in
theorem injR_typed (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f)) {m : Nat} (K : Fin m → Query Φ (Δ.snoc B)) :
    HasType Φ Γ₀ (answerCtx _ K) (injR K) (instrTrg (τ := Ty α) (branchKey f arg B).op) := by
  change HasType Φ Γ₀ _ _ (instrTrg (τ := Ty α) f)
  rw [htrg]
  exact .inr (bv_typed_of ((answerWeaken (Δ.snoc B) K).typed 0))

/-- One program normalized: both branch lists filtered, with repeats read as
injections. -/
theorem normalize_both (hf : IsPure pe f) (htrg : instrTrg (τ := Ty α) f = .coprod A B)
    (arg : Symbol Δ (instrSrc (τ := Ty α) f)) {kl kr : Nat}
    (ql : Fin kl → Query Φ (Δ.snoc A)) (qr : Fin kr → Query Φ (Δ.snoc B))
    (hql : ∀ i, IsPure pe (ql i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql i).op))
    (hqr : ∀ i, IsPure pe (qr i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr i).op))
    {bl : Tm Empty Φ (n + 1 + kl)} {br : Tm Empty Φ (n + 1 + kr)}
    (dl : Derivation Φ Γ₀ (answerCtx _ ql) bl C) (dr : Derivation Φ Γ₀ (answerCtx _ qr) br C)
    (hbl : ProdCalls (α := α) pe bl) (hbr : ProdCalls (α := α) pe br) :
    ∃ (ml mr : Nat) (Kl : Fin ml → Query Φ (Δ.snoc A)) (Kr : Fin mr → Query Φ (Δ.snoc B))
      (bl' : Tm Empty Φ (n + 1 + ml)) (br' : Tm Empty Φ (n + 1 + mr)),
      (∀ j, Kl j ≠ branchKey f arg A ∧ IsPure pe (Kl j).op ∧
        ¬ ProdTy (instrTrg (τ := Ty α) (Kl j).op)) ∧
      (∀ j, Kr j ≠ branchKey f arg B ∧ IsPure pe (Kr j).op ∧
        ¬ ProdTy (instrTrg (τ := Ty α) (Kr j).op)) ∧
      HasType Φ Γ₀ (answerCtx _ Kl) bl' C ∧ HasType Φ Γ₀ (answerCtx _ Kr) br' C ∧
      ProdCalls (α := α) pe bl' ∧ ProdCalls (α := α) pe br' ∧
      Equiv pe Γ₀ Δ (.case (.op f arg.term) (bindQueries ql bl) (bindQueries qr br))
        (.case (.op f arg.term) (bindQueries Kl bl') (bindQueries Kr br')) C := by
  obtain ⟨ml, Kl, μl, hKl, hsl, hnl⟩ := filter_exists (branchKey f arg A) ql
  obtain ⟨mr, Kr, μr, hKr, hsr, hnr⟩ := filter_exists (branchKey f arg B) qr
  have gl : ∀ j, Kl j ≠ branchKey f arg A ∧ IsPure pe (Kl j).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (Kl j).op) := fun j => by
    obtain ⟨hne, i, hi⟩ := hKl j
    exact ⟨hne, hi ▸ hql i⟩
  have gr : ∀ j, Kr j ≠ branchKey f arg B ∧ IsPure pe (Kr j).op ∧
      ¬ ProdTy (instrTrg (τ := Ty α) (Kr j).op) := fun j => by
    obtain ⟨hne, i, hi⟩ := hKr j
    exact ⟨hne, hi ▸ hqr i⟩
  have tbl' := dl.toHasType.bsubst
    (subSlots_typed _ Kl (injL Kl) (injL_typed htrg arg Kl) ql μl hsl hnl)
  have tbr' := dr.toHasType.bsubst
    (subSlots_typed _ Kr (injR Kr) (injR_typed htrg arg Kr) qr μr hsr hnr)
  have left := normalize_left hf htrg arg ql (fun i => (hql i).1) Kl (fun j => (gl j).2.1) μl
    hsl hnl dl.toHasType (bindDerivation qr dr).toHasType
  obtain ⟨dl'⟩ := Derivation.ofHasType tbl'
  have right := normalize_right hf htrg arg qr (fun i => (hqr i).1) Kr (fun j => (gr j).2.1) μr
    hsr hnr dr.toHasType (bindDerivation Kl dl').toHasType
  exact ⟨ml, mr, Kl, Kr, _, _, gl, gr, tbl', tbr',
    prodCalls_bsubst (subSlots_prodCalls Kl (inj := injL Kl) (pe := pe) trivial μl) hbl,
    prodCalls_bsubst (subSlots_prodCalls Kr (inj := injR Kr) (pe := pe) trivial μr) hbr, left.trans right⟩

/-- **Mixed branch lists.** Consider a case on a fixed declared-pure sum
query whose branches bind arbitrary lists of fixed pure non-product queries.
The lists may contain exact repeats of the prefix key at any positions, and
other keys may use the payload or reuse the prefix operator. With
product-calling bodies, such programs are valid-equal only if natively
equal. -/
theorem sumCase_mixed_reflect (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {kl kl' kr kr' : Nat} (ql : Fin kl → Query Φ (Δ.snoc A)) (ql' : Fin kl' → Query Φ (Δ.snoc A))
    (qr : Fin kr → Query Φ (Δ.snoc B)) (qr' : Fin kr' → Query Φ (Δ.snoc B))
    (hql : ∀ i, IsPure pe (ql i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql i).op))
    (hql' : ∀ i, IsPure pe (ql' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql' i).op))
    (hqr : ∀ i, IsPure pe (qr i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr i).op))
    (hqr' : ∀ i, IsPure pe (qr' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr' i).op))
    {bl : Tm Empty Φ (n + 1 + kl)} {bl' : Tm Empty Φ (n + 1 + kl')}
    {br : Tm Empty Φ (n + 1 + kr)} {br' : Tm Empty Φ (n + 1 + kr')}
    (dl : Derivation Φ Γ₀ (answerCtx _ ql) bl C) (dl' : Derivation Φ Γ₀ (answerCtx _ ql') bl' C)
    (dr : Derivation Φ Γ₀ (answerCtx _ qr) br C) (dr' : Derivation Φ Γ₀ (answerCtx _ qr') br' C)
    (hbl : ProdCalls (α := α) pe bl) (hbl' : ProdCalls (α := α) pe bl')
    (hbr : ProdCalls (α := α) pe br) (hbr' : ProdCalls (α := α) pe br')
    (h : ValidAt pe (.case (opDerivation htrg arg.derivation) (bindDerivation ql dl) (bindDerivation qr dr))
      (.case (opDerivation htrg arg.derivation) (bindDerivation ql' dl') (bindDerivation qr' dr'))) :
    AbortEquiv pe Γ₀ Δ (.case (.op f arg.term) (bindQueries ql bl) (bindQueries qr br))
      (.case (.op f arg.term) (bindQueries ql' bl') (bindQueries qr' br')) C := by
  obtain ⟨ml, mr, Kl, Kr, nl, nr, gl, gr, tnl, tnr, cnl, cnr, E⟩ :=
    normalize_both hf htrg arg ql qr hql hqr dl dr hbl hbr
  obtain ⟨ml', mr', Kl', Kr', nl', nr', gl', gr', tnl', tnr', cnl', cnr', E'⟩ :=
    normalize_both hf htrg arg ql' qr' hql' hqr' dl' dr' hbl' hbr'
  obtain ⟨dnl⟩ := Derivation.ofHasType tnl
  obtain ⟨dnr⟩ := Derivation.ofHasType tnr
  obtain ⟨dnl'⟩ := Derivation.ofHasType tnl'
  obtain ⟨dnr'⟩ := Derivation.ofHasType tnr'
  have valid : ValidAt pe
      (.case (opDerivation htrg arg.derivation) (bindDerivation Kl dnl) (bindDerivation Kr dnr))
      (.case (opDerivation htrg arg.derivation) (bindDerivation Kl' dnl') (bindDerivation Kr' dnr')) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv _
        (.case (opDerivation htrg arg.derivation) (bindDerivation ql dl) (bindDerivation qr dr))
        (.equiv E.symm)) h)
      (validAt_of_abortEquiv _ _ (.equiv E'))
  have core := AdaptiveAliasProofs.sumCase_keys_reflect hps hf htrg arg Kl Kl' Kr Kr' gl gl' gr gr'
    dnl dnl' dnr dnr' cnl cnl' cnr cnr' valid
  have N : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E
  have N' : AbortEquiv pe Γ₀ Δ _ _ C := .equiv E'.symm
  exact N.trans (core.trans N')

theorem sumCase_mixed_iff (hps : PureSum (α := α) (Φ := Φ) pe) (hf : IsPure pe f)
    (htrg : instrTrg (τ := Ty α) f = .coprod A B) (arg : Symbol Δ (instrSrc (τ := Ty α) f))
    {kl kl' kr kr' : Nat} (ql : Fin kl → Query Φ (Δ.snoc A)) (ql' : Fin kl' → Query Φ (Δ.snoc A))
    (qr : Fin kr → Query Φ (Δ.snoc B)) (qr' : Fin kr' → Query Φ (Δ.snoc B))
    (hql : ∀ i, IsPure pe (ql i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql i).op))
    (hql' : ∀ i, IsPure pe (ql' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (ql' i).op))
    (hqr : ∀ i, IsPure pe (qr i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr i).op))
    (hqr' : ∀ i, IsPure pe (qr' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (qr' i).op))
    {bl : Tm Empty Φ (n + 1 + kl)} {bl' : Tm Empty Φ (n + 1 + kl')}
    {br : Tm Empty Φ (n + 1 + kr)} {br' : Tm Empty Φ (n + 1 + kr')}
    (dl : Derivation Φ Γ₀ (answerCtx _ ql) bl C) (dl' : Derivation Φ Γ₀ (answerCtx _ ql') bl' C)
    (dr : Derivation Φ Γ₀ (answerCtx _ qr) br C) (dr' : Derivation Φ Γ₀ (answerCtx _ qr') br' C)
    (hbl : ProdCalls (α := α) pe bl) (hbl' : ProdCalls (α := α) pe bl')
    (hbr : ProdCalls (α := α) pe br) (hbr' : ProdCalls (α := α) pe br') :
    AbortEquiv pe Γ₀ Δ (.case (.op f arg.term) (bindQueries ql bl) (bindQueries qr br))
        (.case (.op f arg.term) (bindQueries ql' bl') (bindQueries qr' br')) C ↔
      ValidAt pe (.case (opDerivation htrg arg.derivation) (bindDerivation ql dl) (bindDerivation qr dr))
        (.case (opDerivation htrg arg.derivation) (bindDerivation ql' dl') (bindDerivation qr' dr')) :=
  ⟨fun h => validAt_of_abortEquiv _ _ h,
    sumCase_mixed_reflect hps hf htrg arg ql ql' qr qr' hql hql' hqr hqr' dl dl' dr dr'
      hbl hbl' hbr hbr'⟩

end Reflect

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.AdaptiveMixedProofs
