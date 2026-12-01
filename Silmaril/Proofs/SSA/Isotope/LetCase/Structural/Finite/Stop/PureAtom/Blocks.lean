module

public import Silmaril.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Blocks.Defs
public import Silmaril.Proofs.SSA.Isotope.LetCase.Structural.Finite.Stop.PureAtom.Interleave

/-! # Block replay around a shared request

Both an interleaved program and its request-first form are natively the
request followed by one substitution of the body. On the interleaved side
this uses `bind_beta` for each block, pushing the early substitution through
the request and the late block (`bind_bsubst`). On the request-first side it
is `bind_beta` for `K`. The two substitutions agree slot by slot along
`blockSlots`.
-/

public section

namespace Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.BlocksProofs

open LocallyNameless (AbortEquiv Derivation Equiv HasType Pure Refinement Tm TypedSubst)
open Reply (Γ₀)
open Stop.Pure (ValidAt validAt_of_abortEquiv)
open QueryReplayProofs (querySubst_slot querySubst_weaken querySubst_typed answerCtx_slot)

variable {α Φ ε : Type} [HasTy Φ (Ty α)] [HasEff Φ ε] {pe : ε}
set_option backward.isDefEq.respectTransparency false

/-- Push a substitution under `l` binders. -/
@[expose] def upN {m m' : Nat} (τ : Fin m → Tm Empty Φ m') : (l : Nat) → Fin (m + l) → Tm Empty Φ (m' + l)
  | 0 => τ
  | l + 1 => Tm.upSub (upN τ l)

section Push

variable {m m' : Nat} {Γ : BoundCtx (Ty α) m'} {Γ' : BoundCtx (Ty α) m}

omit [HasEff Φ ε] in
theorem upN_weaken (τ : Fin m → Tm Empty Φ m') : {l : Nat} → (s : Fin l → Query Φ Γ) →
    (s' : Fin l → Query Φ Γ') → ∀ y,
      upN τ l ((answerWeaken Γ' s').toFun y) = (τ y).rename (answerWeaken Γ s).toFun
  | 0, _, _, y => (Tm.rename_id (τ y)).symm
  | l + 1, s, s', y => by
    change Tm.lift (upN τ l ((answerWeaken Γ' (fun i : Fin l => s' i.castSucc)).toFun y)) = _
    rw [upN_weaken τ (fun i : Fin l => s i.castSucc) (fun i => s' i.castSucc) y]
    unfold Tm.lift
    rw [Tm.rename_comp]
    rfl

omit [HasEff Φ ε] in
/-- A substitution that is the identity on the image of `W` passes through a
block renamed by `W`. -/
theorem bind_bsubst (W : BoundCtx.Renaming Γ Γ') (τ : Fin m → Tm Empty Φ m')
    (hτ : ∀ j, τ (W.toFun j) = .bv j) : {l : Nat} → (s : Fin l → Query Φ Γ) →
    (body : Tm Empty Φ (m + l)) →
      (bindQueries (fun i => (s i).rename W) body).bsubst τ = bindQueries s (body.bsubst (upN τ l))
  | 0, _, _ => rfl
  | l + 1, s, body => by
    have ih := bind_bsubst W τ hτ (fun i : Fin l => s i.castSucc)
    refine (ih _).trans ?_
    change bindQueries _ (.let₁ (Tm.bsubst (upN τ l) (.op (s (Fin.last l)).op
      ((((s (Fin.last l)).arg.rename W).rename
        (answerWeaken Γ' (fun i : Fin l => (s i.castSucc).rename W))).term)))
      (body.bsubst (upN τ (l + 1)))) = _
    congr 3
    show Tm.op _ (Tm.bsubst _ _) = _
    congr 1
    rw [Symbol.rename_term, Symbol.rename_term, Tm.rename_comp, Tm.bsubst_rename,
      Symbol.rename_term]
    rw [← Tm.bsubst_bv_eq_rename]
    refine Tm.bsubst_congr (fun j => ?_) _
    rw [upN_weaken τ (fun i : Fin l => s i.castSucc) (fun i => (s i.castSucc).rename W), hτ]
    rfl

omit [HasEff Φ ε] in
theorem upN_typed {τ : Fin m → Tm Empty Φ m'} (hτ : TypedSubst (Γ := Γ₀) Γ' Γ τ) :
    {l : Nat} → (s : Fin l → Query Φ Γ) → (s' : Fin l → Query Φ Γ') →
      (∀ i, (s' i).op = (s i).op) →
      TypedSubst (Γ := Γ₀) (answerCtx Γ' s') (answerCtx Γ s) (upN τ l)
  | 0, _, _, _ => hτ
  | l + 1, s, s', hs => by
    have := (upN_typed hτ (fun i : Fin l => s i.castSucc) (fun i => s' i.castSucc)
      (fun i => hs i.castSucc)).up (instrTrg (τ := Ty α) (s (Fin.last l)).op)
    change TypedSubst (Γ := Γ₀) ((answerCtx Γ' fun i : Fin l => s' i.castSucc).snoc
      (instrTrg (τ := Ty α) (s' (Fin.last l)).op)) _ _
    rw [hs]
    exact this

end Push

section Slots

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {R : Ty α} {m : Nat} (K : Fin m → Query Φ (Δ.snoc R))

omit [HasEff Φ ε] in
theorem earlySlots_typed : {k : Nat} → (q : Fin k → Query Φ Δ) → (σq : Fin k → Fin m) →
    (∀ i, K (σq i) = (q i).rename (BoundCtx.Renaming.succ Δ R)) →
      ∀ j, (answerCtx (Δ.snoc R) K).get (earlySlots K σq j) = (answerCtx Δ q).get j
  | 0, _, _, _, j => (answerWeaken (Δ.snoc R) K).typed j.succ
  | k + 1, q, σq, hq, j => by
    cases j using Fin.cases with
    | zero =>
      change (answerCtx (Δ.snoc R) K).get (answerSlot (n + 1) (σq (Fin.last k))) = _
      rw [answerCtx_slot, hq]
      rfl
    | succ j =>
      exact earlySlots_typed (fun i : Fin k => q i.castSucc) (fun i => σq i.castSucc)
        (fun i => hq i.castSucc) j

omit [HasEff Φ ε] in
theorem blockSlots_typed {k : Nat} (q : Fin k → Query Φ Δ) (σq : Fin k → Fin m)
    (hq : ∀ i, K (σq i) = (q i).rename (BoundCtx.Renaming.succ Δ R)) : {l : Nat} → (s : Fin l → Query Φ (Δ.snoc R)) →
      (σs : Fin l → Fin m) → (∀ i, K (σs i) = s i) →
      ∀ j, (answerCtx (Δ.snoc R) K).get (blockSlots K σq σs j) =
        (answerCtx _ (lateBlock q R s)).get j
  | 0, _, _, _, j => by
    cases j using Fin.cases with
    | zero => exact (answerWeaken (Δ.snoc R) K).typed 0
    | succ j => exact earlySlots_typed K q σq hq j
  | l + 1, s, σs, hs, j => by
    cases j using Fin.cases with
    | zero =>
      change (answerCtx (Δ.snoc R) K).get (answerSlot (n + 1) (σs (Fin.last l))) = _
      rw [answerCtx_slot, hs]
      rfl
    | succ j =>
      exact blockSlots_typed q σq hq (fun i : Fin l => s i.castSucc) (fun i => σs i.castSucc)
        (fun i => hs i.castSucc) j

/-- The typed slot map into request-first form. -/
@[expose] def blockRen {k l : Nat} (q : Fin k → Query Φ Δ) (σq : Fin k → Fin m)
    (hq : ∀ i, K (σq i) = (q i).rename (BoundCtx.Renaming.succ Δ R))
    (s : Fin l → Query Φ (Δ.snoc R)) (σs : Fin l → Fin m) (hs : ∀ i, K (σs i) = s i) :
    BoundCtx.Renaming (answerCtx _ (lateBlock q R s)) (answerCtx (Δ.snoc R) K) :=
  ⟨blockSlots K σq σs, blockSlots_typed K q σq hq s σs hs⟩

end Slots

section Agree

variable {n : Nat} {Δ : BoundCtx (Ty α) n} {R : Ty α} {m : Nat} (K : Fin m → Query Φ (Δ.snoc R))

omit [HasEff Φ ε] in
theorem earlySlots_subst : {k : Nat} → (q : Fin k → Query Φ Δ) → (σq : Fin k → Fin m) →
    (∀ i, K (σq i) = (q i).rename (BoundCtx.Renaming.succ Δ R)) →
      ∀ j, (querySubst q j).rename Fin.succ = querySubst K (earlySlots K σq j)
  | 0, _, _, _, j => (querySubst_weaken K j.succ).symm
  | k + 1, q, σq, hq, j => by
    cases j using Fin.cases with
    | zero =>
      change Tm.rename Fin.succ (.op (q (Fin.last k)).op (q (Fin.last k)).arg.term) =
        querySubst K (answerSlot (n + 1) (σq (Fin.last k)))
      rw [querySubst_slot, hq]
      change Tm.op _ (Tm.rename Fin.succ _) = Tm.op _ _
      rw [Query.rename, Symbol.rename_term]
      rfl
    | succ j =>
      exact earlySlots_subst (fun i : Fin k => q i.castSucc) (fun i => σq i.castSucc)
        (fun i => hq i.castSucc) j

omit [HasEff Φ ε] in
theorem blockSlots_subst {k : Nat} (q : Fin k → Query Φ Δ) (σq : Fin k → Fin m)
    (hq : ∀ i, K (σq i) = (q i).rename (BoundCtx.Renaming.succ Δ R)) : {l : Nat} →
    (s : Fin l → Query Φ (Δ.snoc R)) → (σs : Fin l → Fin m) → (∀ i, K (σs i) = s i) →
      ∀ j, (upN (Tm.upSub (querySubst q)) l j).bsubst (querySubst s) =
        querySubst K (blockSlots K σq σs j)
  | 0, _, _, _, j => by
    rw [show querySubst (Δ := Δ.snoc R) (fun i : Fin 0 => _) = Tm.bv from rfl, Tm.bsubst_id]
    cases j using Fin.cases with
    | zero => exact (querySubst_weaken K 0).symm
    | succ j => exact earlySlots_subst K q σq hq j
  | l + 1, s, σs, hs, j => by
    cases j using Fin.cases with
    | zero =>
      change querySubst s 0 = querySubst K (answerSlot (n + 1) (σs (Fin.last l)))
      rw [querySubst_slot, hs]
      rfl
    | succ j =>
      change Tm.bsubst (querySubst s) (Tm.rename Fin.succ _) = _
      rw [Tm.bsubst_rename]
      exact blockSlots_subst q σq hq (fun i : Fin l => s i.castSucc) (fun i => σs i.castSucc)
        (fun i => hs i.castSucc) j

end Agree

section Replay

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [HasEff Φ ε] in
private theorem arg_subst {k : Nat} (q : Fin k → Query Φ Δ) {A : Ty α} (a : Symbol Δ A) :
    ((a.rename (answerWeaken Δ q)).term : Tm Empty Φ (n + k)).bsubst (querySubst q) =
      a.term := by
  rw [Symbol.rename_term, Tm.bsubst_rename]
  exact (Tm.bsubst_congr (fun j => querySubst_weaken q j) _).trans (Tm.bsubst_id _)

/-- **Block replay.** An interleaved program with early block `q` and late
block `s` is natively its request-first form over any list `K` containing
the weakened early queries (along `σq`) and the late queries (along `σs`). -/
theorem blocks_normal {k l m : Nat} (q : Fin k → Query Φ Δ) (g : Φ)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) (s : Fin l → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (K : Fin m → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g))) (σq : Fin k → Fin m)
    (σs : Fin l → Fin m)
    (hq : ∀ i, K (σq i) = (q i).rename (BoundCtx.Renaming.succ Δ _)) (hs : ∀ i, K (σs i) = s i)
    (hpq : ∀ i, IsPure pe (q i).op) (hps : ∀ i, IsPure pe (s i).op) (hpK : ∀ j, IsPure pe (K j).op)
    {body : Tm Empty Φ (n + k + 1 + l)} {D : Ty α} (d : Derivation Φ Γ₀ (blocksCtx q g s) body D) :
    Equiv pe Γ₀ Δ (interleaveBlocks q g a s body)
      (.let₁ (.op g a.term) (bindQueries K (body.rename (blockSlots K σq σs)))) D := by
  let R := instrTrg (τ := Ty α) g
  let W := (answerWeaken Δ q).up R
  let τ := Tm.upSub (querySubst q)
  have hτ : ∀ j, τ (W.toFun j) = .bv j := by
    intro j
    cases j using Fin.cases with
    | zero => rfl
    | succ j =>
      change Tm.lift (querySubst q ((answerWeaken Δ q).toFun j)) = _
      rw [querySubst_weaken]
      rfl
  have te := (Derivation.op (f := g) a.derivation : Derivation Φ Γ₀ Δ _ _).toHasType
  have tX := (Derivation.let₁ (.op (f := g) (a.rename (answerWeaken Δ q)).derivation)
    (bindDerivation (lateBlock q R s) d)).toHasType
  have step1 := QueryReplayProofs.bind_beta q hpq tX
  have eqX : Tm.bsubst (querySubst q) (.let₁ (.op g ((a.rename (answerWeaken Δ q)).term))
      (bindQueries (lateBlock q R s) body)) =
      .let₁ (.op g a.term) (bindQueries s (body.bsubst (upN τ l))) := by
    change Tm.let₁ (.op g (((a.rename (answerWeaken Δ q)).term).bsubst (querySubst q)))
      ((bindQueries (fun i => (s i).rename W) body).bsubst τ) = _
    rw [arg_subst]
    exact congrArg (Tm.let₁ _) (bind_bsubst W τ hτ s body)
  have tB : HasType Φ Γ₀ (answerCtx (Δ.snoc R) s) (body.bsubst (upN τ l)) D :=
    d.toHasType.bsubst (upN_typed ((querySubst_typed q).up R) s (lateBlock q R s) (fun _ => rfl))
  have step2 := Equiv.let₁ (.refl te) (QueryReplayProofs.bind_beta s hps tB)
  have tR := d.toHasType.rename (blockRen K q σq hq s σs hs)
  have step3 := Equiv.let₁ (.refl te) (QueryReplayProofs.bind_beta K hpK tR)
  have same : (body.bsubst (upN τ l)).bsubst (querySubst s) =
      (body.rename (blockSlots K σq σs)).bsubst (querySubst K) := by
    rw [Tm.bsubst_comp, Tm.bsubst_rename]
    exact Tm.bsubst_congr (fun j => blockSlots_subst K q σq hq s σs hs j) body
  change Equiv pe Γ₀ Δ (bindQueries q _) _ D
  rw [eqX] at step1
  change Equiv pe Γ₀ Δ _ (.let₁ (.op g a.term)
    ((body.rename (blockSlots K σq σs)).bsubst (querySubst K))) D at step3
  rw [← same] at step3
  exact (step1.trans step2).trans step3.symm

end Replay

section Reflect

variable {n : Nat} {Δ : BoundCtx (Ty α) n}

omit [HasEff Φ ε] in
/-- A finite list of queries is covered by a list of distinct ones, each of
which occurs in it. -/
theorem list_keys {m₀ : Nat} {Γ : BoundCtx (Ty α) m₀} (L : List (Query Φ Γ)) :
    ∃ (m : Nat) (K : Fin m → Query Φ Γ), Function.Injective K ∧ (∀ x ∈ L, ∃ j, K j = x) ∧
      ∀ j, K j ∈ L := by
  classical
  refine ⟨L.dedup.length, L.dedup.get, List.nodup_iff_injective_get.mp (List.nodup_dedup _),
    fun x hx => List.mem_iff_get.mp (List.mem_dedup.mpr hx),
    fun j => List.mem_dedup.mp (List.get_mem _ j)⟩

/-- **Block reflection.** Two programs, each binding its own early block of
fixed queries, then the same request `g(a)`, then its own late block (whose
keys may use the reply but not the early answers), then a product-calling
body, are valid-equal only if natively equal. Blocks may be empty, have
different lengths, and repeat keys within or across the request. -/
theorem blocks_reflect (hps : PureSum (α := α) (Φ := Φ) pe) {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) {k k' l l' : Nat}
    (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ)
    (s : Fin l → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (s' : Fin l' → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (hq : ∀ i, IsPure pe (q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hq' : ∀ i, IsPure pe (q' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    (hs : ∀ i, IsPure pe (s i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (s i).op))
    (hs' : ∀ i, IsPure pe (s' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (s' i).op))
    {body : Tm Empty Φ (n + k + 1 + l)} {body' : Tm Empty Φ (n + k' + 1 + l')} {D : Ty α}
    (d : Derivation Φ Γ₀ (blocksCtx q g s) body D) (d' : Derivation Φ Γ₀ (blocksCtx q' g s') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body')
    (h : ValidAt pe (interleaveBlocksDerivation q g a s d) (interleaveBlocksDerivation q' g a s' d')) :
    AbortEquiv pe Γ₀ Δ (interleaveBlocks q g a s body) (interleaveBlocks q' g a s' body') D := by
  let R := instrTrg (τ := Ty α) g
  let up : Query Φ Δ → Query Φ (Δ.snoc R) := fun x => x.rename (BoundCtx.Renaming.succ Δ R)
  let L := List.ofFn (fun i => up (q i)) ++ List.ofFn s ++ List.ofFn (fun i => up (q' i)) ++
    List.ofFn s'
  obtain ⟨m, K, hK, hcov, hmem⟩ := list_keys L
  have inq : ∀ i, up (q i) ∈ L := fun i => by simp [L]
  have ins : ∀ i, s i ∈ L := fun i => by simp [L]
  have inq' : ∀ i, up (q' i) ∈ L := fun i => by simp [L]
  have ins' : ∀ i, s' i ∈ L := fun i => by simp [L]
  have good : ∀ x ∈ L, IsPure pe x.op ∧ ¬ ProdTy (instrTrg (τ := Ty α) x.op) := by
    intro x hx
    simp only [L, List.mem_append, List.mem_ofFn] at hx
    rcases hx with ((⟨i, rfl⟩ | ⟨i, rfl⟩) | ⟨i, rfl⟩) | ⟨i, rfl⟩
    · exact hq i
    · exact hs i
    · exact hq' i
    · exact hs' i
  let σq := fun i => (hcov _ (inq i)).choose
  let σs := fun i => (hcov _ (ins i)).choose
  let σq' := fun i => (hcov _ (inq' i)).choose
  let σs' := fun i => (hcov _ (ins' i)).choose
  have hσq : ∀ i, K (σq i) = up (q i) := fun i => (hcov _ (inq i)).choose_spec
  have hσs : ∀ i, K (σs i) = s i := fun i => (hcov _ (ins i)).choose_spec
  have hσq' : ∀ i, K (σq' i) = up (q' i) := fun i => (hcov _ (inq' i)).choose_spec
  have hσs' : ∀ i, K (σs' i) = s' i := fun i => (hcov _ (ins' i)).choose_spec
  have hpK : ∀ j, IsPure pe (K j).op := fun j => (good _ (hmem j)).1
  have hTK : ∀ j, ¬ ProdTy (instrTrg (τ := Ty α) (K j).op) := fun j => (good _ (hmem j)).2
  have E : AbortEquiv pe Γ₀ Δ (interleaveBlocks q g a s body) _ D :=
    .equiv (blocks_normal q g a s K σq σs hσq hσs (fun i => (hq i).1) (fun i => (hs i).1) hpK d)
  have E' : AbortEquiv pe Γ₀ Δ (interleaveBlocks q' g a s' body') _ D :=
    .equiv (blocks_normal q' g a s' K σq' σs' hσq' hσs' (fun i => (hq' i).1) (fun i => (hs' i).1)
      hpK d')
  let dn := d.rename (blockRen K q σq hσq s σs hσs)
  let dn' := d'.rename (blockRen K q' σq' hσq' s' σs' hσs')
  have valid : ValidAt pe (.let₁ (.op (f := g) a.derivation) (bindDerivation K dn))
      (.let₁ (.op (f := g) a.derivation) (bindDerivation K dn')) :=
    Bool.BoolProofs.validAt_trans
      (Bool.BoolProofs.validAt_trans
        (validAt_of_abortEquiv _ (interleaveBlocksDerivation q g a s d) E.symm) h)
      (validAt_of_abortEquiv _ _ E')
  have core := ReplyQueryProofs.request_lists_reflect hps hg a K K hpK hTK hpK hTK dn dn'
    (QueryReplayProofs.prodCalls_rename _ hb) (QueryReplayProofs.prodCalls_rename _ hb') valid
  exact E.trans (core.trans E'.symm)

theorem blocks_iff (hps : PureSum (α := α) (Φ := Φ) pe) {g : Φ} (hg : ¬ IsPure pe g)
    (a : Symbol Δ (instrSrc (τ := Ty α) g)) {k k' l l' : Nat}
    (q : Fin k → Query Φ Δ) (q' : Fin k' → Query Φ Δ)
    (s : Fin l → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (s' : Fin l' → Query Φ (Δ.snoc (instrTrg (τ := Ty α) g)))
    (hq : ∀ i, IsPure pe (q i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q i).op))
    (hq' : ∀ i, IsPure pe (q' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (q' i).op))
    (hs : ∀ i, IsPure pe (s i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (s i).op))
    (hs' : ∀ i, IsPure pe (s' i).op ∧ ¬ ProdTy (instrTrg (τ := Ty α) (s' i).op))
    {body : Tm Empty Φ (n + k + 1 + l)} {body' : Tm Empty Φ (n + k' + 1 + l')} {D : Ty α}
    (d : Derivation Φ Γ₀ (blocksCtx q g s) body D) (d' : Derivation Φ Γ₀ (blocksCtx q' g s') body' D)
    (hb : ProdCalls (α := α) pe body) (hb' : ProdCalls (α := α) pe body') :
    AbortEquiv pe Γ₀ Δ (interleaveBlocks q g a s body) (interleaveBlocks q' g a s' body') D ↔
      ValidAt pe (interleaveBlocksDerivation q g a s d) (interleaveBlocksDerivation q' g a s' d') :=
  ⟨fun h => validAt_of_abortEquiv _ _ h,
    blocks_reflect hps hg a q q' s s' hq hq' hs hs' d d' hb hb'⟩

end Reflect

end Silmaril.Isotope.LetCase.Structural.Finite.Stop.PureAtom.BlocksProofs
