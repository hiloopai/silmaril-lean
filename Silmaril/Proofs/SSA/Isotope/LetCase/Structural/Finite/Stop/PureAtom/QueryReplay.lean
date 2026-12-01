module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplay.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.MultiQuery
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Bool.Adaptive

/-! # Native replay between lists of fixed pure queries

Binding a list of declared-pure queries is natively the substitution of
each answer by its query (`bind_beta`, by `letBeta` once per binding). Two
lists binding the same queries, in any order, with repetitions or unused
entries, therefore replay into each other along `selectSlots`
(`replay`). For any two lists, a common list of distinct keys exists, so
`MultiQueryProofs.queries_reflect` applies to the original programs.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplayProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

section Slots

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [HasEff Φ ε] in
theorem answerCtx_slot : {m : Nat} → (K : Fin m → Query Φ Δ) → (i : Fin m) →
    (answerCtx Δ K).get (answerSlot n i) = instrTrg (τ := Ty α) (K i).op
  | m + 1, K, i => by
    cases i using Fin.lastCases with
    | last => simp only [answerSlot, Fin.lastCases_last]; rfl
    | cast i =>
      simp only [answerSlot, Fin.lastCases_castSucc]
      exact answerCtx_slot (fun j : Fin m => K j.castSucc) i

omit [HasEff Φ ε] in
theorem querySubst_slot : {m : Nat} → (K : Fin m → Query Φ Δ) → (i : Fin m) →
    querySubst K (answerSlot n i) = .op (K i).op ((K i).arg.term)
  | m + 1, K, i => by
    cases i using Fin.lastCases with
    | last => simp only [answerSlot, Fin.lastCases_last]; rfl
    | cast i =>
      simp only [answerSlot, Fin.lastCases_castSucc]
      exact querySubst_slot (fun j : Fin m => K j.castSucc) i

omit [HasEff Φ ε] in
theorem querySubst_weaken : {m : Nat} → (K : Fin m → Query Φ Δ) → (j : Fin n) →
    querySubst K ((answerWeaken Δ K).toFun j) = .bv j
  | 0, _, _ => rfl
  | _ + 1, K, j => querySubst_weaken (fun i => K i.castSucc) j

omit [HasEff Φ ε] in
theorem selectSlots_typed {m : Nat} (K : Fin m → Query Φ Δ) : {k : Nat} →
    (q : Fin k → Query Φ Δ) → (σ : Fin k → Fin m) → (∀ i, K (σ i) = q i) →
      ∀ j, (answerCtx Δ K).get (selectSlots K σ j) = (answerCtx Δ q).get j
  | 0, _, _, _, j => (answerWeaken Δ K).typed j
  | k + 1, q, σ, hσ, j => by
    cases j using Fin.cases with
    | zero =>
      change (answerCtx Δ K).get (answerSlot n (σ (Fin.last k))) = _
      rw [answerCtx_slot, hσ]
      rfl
    | succ j =>
      exact selectSlots_typed K (fun i : Fin k => q i.castSucc) (fun i => σ i.castSucc)
        (fun i => hσ i.castSucc) j

/-- The typed selection renaming. -/
@[expose] def selectRen {m k : Nat} (K : Fin m → Query Φ Δ) (q : Fin k → Query Φ Δ) (σ : Fin k → Fin m)
    (hσ : ∀ i, K (σ i) = q i) : BoundCtx.Renaming (answerCtx Δ q) (answerCtx Δ K) :=
  ⟨selectSlots K σ, selectSlots_typed K q σ hσ⟩

omit [HasEff Φ ε] in
theorem querySubst_select {m : Nat} (K : Fin m → Query Φ Δ) : {k : Nat} →
    (q : Fin k → Query Φ Δ) → (σ : Fin k → Fin m) → (∀ i, K (σ i) = q i) →
      ∀ j, querySubst K (selectSlots K σ j) = querySubst q j
  | 0, _, _, _, j => querySubst_weaken K j
  | k + 1, q, σ, hσ, j => by
    cases j using Fin.cases with
    | zero =>
      change querySubst K (answerSlot n (σ (Fin.last k))) = _
      rw [querySubst_slot, hσ]
      rfl
    | succ j =>
      exact querySubst_select K (fun i : Fin k => q i.castSucc) (fun i => σ i.castSucc)
        (fun i => hσ i.castSucc) j

omit [HasEff Φ ε] in
theorem querySubst_typed : {k : Nat} → (q : Fin k → Query Φ Δ) →
    LocallyNameless.TypedSubst (Γ := Γ₀) (answerCtx Δ q) Δ (querySubst q)
  | 0, _ => fun _ => .bv
  | k + 1, q => Fin.cases ((Derivation.op (q (Fin.last k)).arg.derivation :
      Derivation Φ Γ₀ Δ _ _).toHasType) (querySubst_typed (fun i : Fin k => q i.castSucc))

end Slots

section Beta

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [HasTy Φ (Ty α)] [HasEff Φ ε] in
private theorem instantiate_upSub {m : Nat} (θ : Fin m → Tm Empty Φ n) (a : Tm Empty Φ n)
    (b : Tm Empty Φ (m + 1)) :
    Tm.instantiate (b.bsubst (Tm.upSub θ)) a = b.bsubst (Fin.cases a θ) := by
  unfold Tm.instantiate
  rw [Tm.bsubst_comp]
  refine Tm.bsubst_congr (fun i => ?_) b
  cases i using Fin.cases with
  | zero => rfl
  | succ i =>
    change Tm.bsubst (Fin.cases a Tm.bv) ((θ i).rename Fin.succ) = θ i
    rw [Tm.bsubst_rename]
    exact Tm.bsubst_id (θ i)

omit [HasEff Φ ε] in
private theorem arg_subst {k : Nat} (q : Fin k → Query Φ Δ) {A : Ty α} (a : Symbol Δ A) :
    ((a.rename (answerWeaken Δ q)).term : Tm Empty Φ (n + k)).bsubst (querySubst q) =
      a.term := by
  rw [Symbol.rename_term, Tm.bsubst_rename]
  exact (Tm.bsubst_congr (fun j => querySubst_weaken q j) _).trans (Tm.bsubst_id _)

/-- **Pure query replay.** Binding declared-pure queries is natively the
substitution of each answer by its query. -/
theorem bind_beta : {k : Nat} → (q : Fin k → Query Φ Δ) → (∀ i, IsPure pe (q i).op) →
    {body : Tm Empty Φ (n + k)} → {D : Ty α} → HasType Φ Γ₀ (answerCtx Δ q) body D →
      Equiv pe Γ₀ Δ (bindQueries q body) (body.bsubst (querySubst q)) D
  | 0, _, _, body, _, tb => by
    change Equiv pe Γ₀ Δ body (body.bsubst Tm.bv) _
    rw [Tm.bsubst_id]
    exact .refl tb
  | k + 1, q, hpure, body, _, tb => by
    let q' := fun i : Fin k => q i.castSucc
    let last := q (Fin.last k)
    have targ := (Derivation.op (last.arg.rename (answerWeaken Δ q')).derivation :
      Derivation Φ Γ₀ (answerCtx Δ q') _ _).toHasType
    have ih := bind_beta q' (fun i => hpure i.castSucc) (HasType.let₁ targ tb)
    change Equiv pe Γ₀ Δ (bindQueries q' _) _ _
    refine ih.trans ?_
    change Equiv pe Γ₀ Δ (.let₁ (.op last.op
      (((last.arg.rename (answerWeaken Δ q')).term : Tm Empty Φ _).bsubst (querySubst q')))
      (body.bsubst (Tm.upSub (querySubst q')))) _ _
    rw [arg_subst]
    have pa : Pure pe (.op last.op last.arg.term : Tm Empty Φ n) :=
      .op (hpure (Fin.last k)) (Bool.BoolProofs.symbol_pure last.arg)
    have ta := (Derivation.op last.arg.derivation : Derivation Φ Γ₀ Δ _ _).toHasType
    have beta : Equiv pe Γ₀ Δ (.let₁ (.op last.op last.arg.term)
        (body.bsubst (Tm.upSub (querySubst q'))))
        (Tm.instantiate (body.bsubst (Tm.upSub (querySubst q'))) (.op last.op last.arg.term)) _ :=
      Equiv.letBeta pa ta (tb.bsubst ((querySubst_typed q').up _))
    rw [instantiate_upSub] at beta
    exact beta

/-- **Replay between lists.** If every query of `q` occurs in `K` along
`σ`, binding `q` replays natively to binding `K` with the body read along
`selectSlots K σ`. `K` may contain unused or repeated queries, and `q` may
repeat queries or list them in another order. -/
theorem replay {k m : Nat} (q : Fin k → Query Φ Δ) (K : Fin m → Query Φ Δ) (σ : Fin k → Fin m)
    (hσ : ∀ i, K (σ i) = q i) (hpq : ∀ i, IsPure pe (q i).op) (hpK : ∀ j, IsPure pe (K j).op)
    {body : Tm Empty Φ (n + k)} {D : Ty α} (tb : HasType Φ Γ₀ (answerCtx Δ q) body D) :
    Equiv pe Γ₀ Δ (bindQueries q body) (bindQueries K (body.rename (selectSlots K σ))) D := by
  have left := bind_beta q hpq tb
  have right := bind_beta K hpK (tb.rename (selectRen K q σ hσ))
  have same : (body.rename (selectSlots K σ)).bsubst (querySubst K) = body.bsubst (querySubst q) := by
    rw [Tm.bsubst_rename]
    exact Tm.bsubst_congr (fun j => querySubst_select K q σ hσ j) body
  change Equiv pe Γ₀ Δ _ ((body.rename (selectSlots K σ)).bsubst (querySubst K)) D at right
  rw [same] at right
  exact left.trans right.symm

end Beta

section Keys

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [HasEff Φ ε] in
/-- Any two lists of queries are covered by one list of distinct queries,
each of which occurs in one of them. -/
theorem common_keys {k k' : Nat} (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ) :
    ∃ (m : Nat) (K : Fin m → Query Φ Δ) (σ : Fin k → Fin m) (σ' : Fin k' → Fin m),
      Function.Injective K ∧ (∀ i, K (σ i) = q i) ∧ (∀ i, K (σ' i) = q' i) ∧
        ∀ j, (∃ i, q i = K j) ∨ (∃ i, q' i = K j) := by
  classical
  let L := (List.ofFn q ++ List.ofFn q').dedup
  have memL : ∀ x, x ∈ L ↔ (∃ i, q i = x) ∨ (∃ i, q' i = x) := by
    intro x
    simp only [L, List.mem_dedup, List.mem_append, List.mem_ofFn]
  have inq : ∀ i, q i ∈ L := fun i => (memL _).mpr (.inl ⟨i, rfl⟩)
  have inq' : ∀ i, q' i ∈ L := fun i => (memL _).mpr (.inr ⟨i, rfl⟩)
  refine ⟨L.length, L.get, fun i => (List.mem_iff_get.mp (inq i)).choose,
    fun i => (List.mem_iff_get.mp (inq' i)).choose,
    List.nodup_iff_injective_get.mp (List.nodup_dedup _),
    fun i => (List.mem_iff_get.mp (inq i)).choose_spec,
    fun i => (List.mem_iff_get.mp (inq' i)).choose_spec,
    fun j => (memL _).mp (List.get_mem L j)⟩

end Keys

section Reflect

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

theorem prodCalls_rename {m : Nat} (f : Fin n → Fin m) {t : Tm Empty Φ n}
    (h : ProdCalls (α := α) pe t) : ProdCalls (α := α) pe (t.rename f) := by
  induction t generalizing m with
  | fv | bv | unit => trivial
  | op _ _ ih => exact ⟨h.1, ih f h.2⟩
  | let₁ _ _ iha ihb | pair _ _ iha ihb | let₂ _ _ iha ihb => exact ⟨iha f h.1, ihb _ h.2⟩
  | inl _ ih | inr _ ih | abort _ ih => exact ih f h
  | case _ _ _ ihe ihl ihr => exact ⟨ihe f h.1, ihl _ h.2.1, ihr _ h.2.2⟩

/-- **Reflection for two arbitrary lists.** Two programs, each binding its own
list of fixed declared-pure queries with non-product results and then running
a product-calling body, are valid-equal only if natively equal. The lists may
differ in order, repeat queries, or contain queries the other lacks. -/
theorem lists_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {k k' : Nat}
    (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ)
    (hpure : ∀ i, IsPure pe (q i).op) (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hpure' : ∀ i, IsPure pe (q' i).op) (hT' : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    {body : Tm Empty Φ (n + k)} {body' : Tm Empty Φ (n + k')} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) (d' : Derivation Φ Γ₀ (answerCtx Δ q') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (bindDerivation q d) (bindDerivation q' d')) :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q' body') D := by
  obtain ⟨m, K, σ, σ', hK, hσ, hσ', hcov⟩ := common_keys q q'
  have hpK : ∀ j, IsPure pe (K j).op := fun j => by
    rcases hcov j with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]; exact hpure i
    · rw [← hi]; exact hpure' i
  have hTK : ∀ j, ¬ ProdTy (instrTrg (τ := Ty α) (K j).op) := fun j => by
    rcases hcov j with ⟨i, hi⟩ | ⟨i, hi⟩
    · rw [← hi]; exact hT i
    · rw [← hi]; exact hT' i
  let dt := d.rename (selectRen K q σ hσ)
  let dt' := d'.rename (selectRen K q' σ' hσ')
  have R : AbortEquiv pe Γ₀ Δ (bindQueries q body)
      (bindQueries K (body.rename (selectSlots K σ))) D :=
    .equiv (replay q K σ hσ hpure hpK d.toHasType)
  have R' : AbortEquiv pe Γ₀ Δ (bindQueries q' body')
      (bindQueries K (body'.rename (selectSlots K σ'))) D :=
    .equiv (replay q' K σ' hσ' hpure' hpK d'.toHasType)
  have valid : ValidAt pe (bindDerivation K dt) (bindDerivation K dt') :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans (validAt_of_abortEquiv _ (bindDerivation q d) R.symm) h)
      (validAt_of_abortEquiv _ _ R')
  have core := MultiQueryProofs.queries_reflect hps K hpK hTK hK dt dt'
    (prodCalls_rename _ hb) (prodCalls_rename _ hb') valid
  exact R.trans (core.trans R'.symm)

theorem lists_iff (hps : PureSum (α := α) (Φ := Φ) pe) {k k' : Nat}
    (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ)
    (hpure : ∀ i, IsPure pe (q i).op) (hT : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hpure' : ∀ i, IsPure pe (q' i).op) (hT' : ∀ i, ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    {body : Tm Empty Φ (n + k)} {body' : Tm Empty Φ (n + k')} {D : Ty α}
    (d : Derivation Φ Γ₀ (answerCtx Δ q) body D) (d' : Derivation Φ Γ₀ (answerCtx Δ q') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (bindQueries q body) (bindQueries q' body') D ↔
      ValidAt pe (bindDerivation q d) (bindDerivation q' d') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h,
    lists_reflect hps q q' hpure hT hpure' hT' d d' hb hb'⟩

end Reflect

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.QueryReplayProofs
