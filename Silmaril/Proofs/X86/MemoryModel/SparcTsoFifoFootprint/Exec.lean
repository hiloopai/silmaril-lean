module

public import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint.Action
public import Silmaril.Semantics.SparcTso.Execution.Thms

/-!
# FIFO machine runs as §3.4 executions: proofs

A run of footprint steps composes into one footstep of the chain footprint
`chainFp`; its states only mention the locations of the run; restricted to a finite set
of locations, a single-thread machine run from and to an empty buffer of a chain
pomset's linearisation is an execution `Exec(P)` (via `Exec.of_chain`).
-/

@[expose] public section

namespace Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso BState Footstep
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.X86.MemoryModel.Tso (State Execution)

universe u

variable {Loc Val : Type u} [DecidableEq Loc]

/-! ## Composing footprint steps -/

omit [DecidableEq Loc] in
theorem union_apply (σ τ : BState Loc Val) (l : Locs Loc) : union σ τ l = (σ l).or (τ l) := rfl

omit [DecidableEq Loc] in
theorem sdiff_apply (σ τ : BState Loc Val) (l : Locs Loc) :
    sdiff σ τ l = if (τ l).isSome then none else σ l := rfl

omit [DecidableEq Loc] in
/-- Two footprint steps in sequence are one step of the sequenced footstep. -/
theorem seq_step {σ σ₁ σ₂ : BState Loc Val} {s₁ s₂ : Footstep Loc Val}
    (h₁ : BState.Sub s₁.1 σ) (e₁ : σ₁ = upd σ s₁.2) (h₂ : BState.Sub s₂.1 σ₁)
    (e₂ : σ₂ = upd σ₁ s₂.2) :
    SeqOk s₁ s₂ ∧ BState.Sub (s₁.seq s₂).1 σ ∧ σ₂ = upd σ (s₁.seq s₂).2 := by
  subst e₁ e₂
  refine ⟨fun l a b ha hb => ?_, fun l c hc => ?_, ?_⟩
  · have hb' := h₂ l b hb
    rw [BState.upd_apply] at ha hb'
    cases h : s₁.2 l with
    | some c => simp [h] at ha hb'; rw [← ha, hb']
    | none =>
        simp [h] at ha hb'
        rw [h₁ l a ha] at hb'
        exact Option.some.inj hb'
  · simp only [Footstep.seq, union_apply, sdiff_apply] at hc
    cases h : s₁.1 l with
    | some d => rw [h] at hc; simp at hc; subst hc; exact h₁ l _ h
    | none =>
        rw [h] at hc
        cases h' : s₁.2 l with
        | some _ => simp [h'] at hc
        | none =>
            simp [h'] at hc
            have := h₂ l c hc
            rwa [BState.upd_apply, h', Option.none_or] at this
  · funext l
    simp only [Footstep.seq, BState.upd_apply, Option.or_assoc]

/-- A run of footprint steps is one footstep of the chain footprint of its actions. -/
theorem chain_of_fpRun {σ σ' : BState Loc Val} {Λ : List (Act Loc Val)}
    (h : Execution FpStep σ Λ σ') :
    ∃ s ∈ chainFp (Λ.map (·, [])), BState.Sub s.1 σ ∧ σ' = upd σ s.2 := by
  induction h with
  | nil σ => exact ⟨(empty, empty), rfl, fun _ _ h => by simp [BState.empty] at h,
      (upd_empty σ).symm⟩
  | cons hs _ ih =>
      obtain ⟨s₁, hs₁, h₁, e₁⟩ := hs
      obtain ⟨s₂, hs₂, h₂, e₂⟩ := ih
      obtain ⟨ok, hsub, he⟩ := seq_step h₁ e₁ h₂ e₂
      refine ⟨s₁.seq s₂, ?_, hsub, he⟩
      simp only [List.map_cons, chainFp, envFp, seqFp_unitFp]
      exact ⟨s₁, hs₁, s₂, hs₂, ok, rfl⟩

/-! ## Domains -/

/-- Every cell defined in `σ` belongs to a location in `S`. -/
def DomIn (S : Set Loc) (σ : BState Loc Val) : Prop := ∀ l, (σ l).isSome → cellLoc l ∈ S

omit [DecidableEq Loc] in
theorem domIn_union {S : Set Loc} {σ τ : BState Loc Val} (h : DomIn S σ) (h' : DomIn S τ) :
    DomIn S (union σ τ) := fun l hl => by
  rw [union_apply] at hl
  cases hσ : σ l with
  | some _ => exact h l (by simp [hσ])
  | none => rw [hσ, Option.none_or] at hl; exact h' l hl

omit [DecidableEq Loc] in
theorem domIn_sdiff {S : Set Loc} {σ : BState Loc Val} (τ : BState Loc Val) (h : DomIn S σ) :
    DomIn S (sdiff σ τ) := fun l hl => by
  rw [sdiff_apply] at hl
  split at hl
  · simp at hl
  · exact h l hl

omit [DecidableEq Loc] in
theorem domIn_upd {S : Set Loc} {σ τ : BState Loc Val} (h : DomIn S σ) (h' : DomIn S τ) :
    DomIn S (upd σ τ) := domIn_union (domIn_sdiff τ h) h'

omit [DecidableEq Loc] in
theorem domIn_mono {S S' : Set Loc} (hS : S ⊆ S') {σ : BState Loc Val} (h : DomIn S σ) :
    DomIn S' σ := fun l hl => hS (h l hl)

omit [DecidableEq Loc] in
theorem domIn_empty (S : Set Loc) : DomIn S (empty : BState Loc Val) := fun l hl => by
  simp [BState.empty] at hl

theorem domIn_gl {S : Set Loc} {x : Loc} (hx : x ∈ S) (v : Val) : DomIn S (gl x v) := by
  intro l hl
  cases l with
  | glob y => by_cases h : y = x <;> simp_all [BState.gl, cellLoc]
  | buf y => simp [BState.gl] at hl

theorem domIn_bf {S : Set Loc} {x : Loc} (hx : x ∈ S) (e : BEntry Val) : DomIn S (bf x e) := by
  intro l hl
  cases l with
  | glob y => simp [BState.bf] at hl
  | buf y => by_cases h : y = x <;> simp_all [BState.bf, cellLoc]

/-- The footsteps of an action only mention its location. -/
theorem footprint_domIn {a : Act Loc Val} {s : Footstep Loc Val} (hs : s ∈ a.footprint) :
    DomIn {x | a.loc = some x} s.1 ∧ DomIn {x | a.loc = some x} s.2 := by
  cases a with
  | read x v =>
      have hx : x ∈ {y | (Act.read x v).loc = some y} := rfl
      rcases hs with rfl | ⟨n, rfl⟩
      · exact ⟨domIn_union (domIn_gl hx _) (domIn_bf hx _), domIn_empty _⟩
      · exact ⟨domIn_bf hx _, domIn_empty _⟩
  | bufWrite x v =>
      have hx : x ∈ {y | (Act.bufWrite x v).loc = some y} := rfl
      obtain ⟨v', n, rfl⟩ := hs
      exact ⟨domIn_bf hx _, domIn_bf hx _⟩
  | write x v =>
      have hx : x ∈ {y | (Act.write x v).loc = some y} := rfl
      obtain ⟨v', v'', n, rfl⟩ := hs
      exact ⟨domIn_union (domIn_gl hx _) (domIn_bf hx _),
        domIn_union (domIn_gl hx _) (domIn_bf hx _)⟩
  | skip =>
      rw [show s = (empty, empty) from hs]
      exact ⟨domIn_empty _, domIn_empty _⟩

/-- The footsteps of a chain only mention the locations of its actions. -/
theorem chainFp_domIn {Λ : List (Act Loc Val)} {s : Footstep Loc Val}
    (hs : s ∈ chainFp (Λ.map (·, []))) :
    DomIn {x | ∃ a ∈ Λ, a.loc = some x} s.1 ∧ DomIn {x | ∃ a ∈ Λ, a.loc = some x} s.2 := by
  induction Λ generalizing s with
  | nil =>
      rw [show s = (empty, empty) from hs]
      exact ⟨domIn_empty _, domIn_empty _⟩
  | cons a Λ ih =>
      simp only [List.map_cons, chainFp, envFp, seqFp_unitFp] at hs
      obtain ⟨s₁, hs₁, s₂, hs₂, -, rfl⟩ := hs
      have h₁ := footprint_domIn hs₁
      have h₂ := ih hs₂
      have m₁ : {x | a.loc = some x} ⊆ {x | ∃ b ∈ a :: Λ, b.loc = some x} :=
        fun x hx => ⟨a, by simp, hx⟩
      have m₂ : {x | ∃ b ∈ Λ, b.loc = some x} ⊆ {x | ∃ b ∈ a :: Λ, b.loc = some x} :=
        fun x ⟨b, hb, hx⟩ => ⟨b, by simp [hb], hx⟩
      exact ⟨domIn_union (domIn_mono m₁ h₁.1) (domIn_sdiff _ (domIn_mono m₂ h₂.1)),
        domIn_upd (domIn_mono m₁ h₁.2) (domIn_mono m₂ h₂.2)⟩

/-! ## Restriction to finitely many locations -/

theorem sub_restrictTo {D : Finset Loc} {σ τ : BState Loc Val} (h : BState.Sub τ σ)
    (hd : DomIn (↑D) τ) : BState.Sub τ (restrictTo D σ) := fun l c hc => by
  have := hd l (by simp [hc])
  simp only [restrictTo, Finset.mem_coe] at this ⊢
  simp [this, h l c hc]

theorem upd_restrictTo {D : Finset Loc} (σ τ : BState Loc Val) (hd : DomIn (↑D) τ) :
    upd (restrictTo D σ) τ = restrictTo D (upd σ τ) := by
  funext l
  simp only [BState.upd_apply, restrictTo]
  by_cases hl : cellLoc l ∈ D
  · simp [hl]
  · have : τ l = none := by
      cases h : τ l with
      | none => rfl
      | some _ => exact absurd (hd l (by simp [h])) hl
    simp [hl, this]

theorem restrictTo_finite (D : Finset Loc) (σ : BState Loc Val) : (restrictTo D σ).Finite := by
  classical
  refine Set.Finite.subset
    ((D.image Locs.glob ∪ D.image Locs.buf : Finset (Locs Loc)).finite_toSet) ?_
  intro l hl
  simp only [BState.dom, Set.mem_ofPred_eq, restrictTo] at hl
  split at hl
  · rename_i h
    cases l with
    | glob x => simp; exact h
    | buf x => simp; exact h
  · simp at hl

/-! ## Empty buffers -/

theorem bufEntry_nil (x : Loc) : bufEntry ([] : Buf Loc Val) x = .zero := by
  rw [bufEntry_eq_zero_iff]; rfl

theorem zeta_encode_nil (m : Loc → Val) : Zeta (encode m ([] : Buf Loc Val)) := fun x e h => by
  simpa [encode, bufEntry_nil, eq_comm] using h

theorem zeta_encodeOn (D : Finset Loc) (m : Loc → Val) :
    Zeta (encodeOn D m ([] : Buf Loc Val)) := fun x e h => by
  simp only [encodeOn, restrictTo] at h
  split at h
  · simpa [encode, bufEntry_nil, eq_comm] using h
  · simp at h

omit [DecidableEq Loc] in
theorem zeta_of_sub {σ τ : BState Loc Val} (hσ : Zeta σ) (h : BState.Sub τ σ) : Zeta τ :=
  fun x e he => hσ x e (h _ _ he)

omit [DecidableEq Loc] in
theorem zeta_effect {σ τ : BState Loc Val} (h : Zeta (upd σ τ)) : Zeta τ := fun x e he =>
  h x e (by rw [BState.upd_apply, he]; rfl)

/-! ## Executions -/

theorem threadRun_of_tagged {Tid : Type u} [DecidableEq Tid] {s s' : State Tid Loc Val} {t : Tid}
    {Λ : List (Act Loc Val)} (h : Execution TStep s (tag t Λ) s') :
    Execution ThreadStep (s.memory, s.buffer t) Λ (s'.memory, s'.buffer t) := by
  induction Λ generalizing s with
  | nil => cases h; exact .nil _
  | cons a Λ ih =>
      change Execution TStep s ((t, a) :: tag t Λ) s' at h
      cases h with
      | cons hp hr => exact .cons hp.1 (ih hr)

/-- A single-thread machine run, from and to an empty buffer, of the actions of a chain
pomset in order, restricted to a finite set `D` of locations containing those of `P`, is
an execution of `P`. -/
theorem mem_exec_of_threadRun {P : TPomset Loc Val} (es : List P.E) (hne : es ≠ [])
    (hpw : es.Pairwise P.lt) (hall : ∀ e, e ∈ es) {m m' : Loc → Val}
    (h : Execution ThreadStep (m, []) (es.map P.label) (m', [])) (D : Finset Loc)
    (hD : ∀ e x, (P.label e).loc = some x → x ∈ D) :
    (encodeOn D m [], encodeOn D m' []) ∈ Exec P := by
  obtain ⟨s, hs, hsub, he⟩ := chain_of_fpRun (fpRun_of_threadRun h)
  dsimp only at hsub he
  have hdom := chainFp_domIn hs
  have hDS : {x | ∃ a ∈ es.map P.label, a.loc = some x} ⊆ (↑D : Set Loc) := by
    rintro x ⟨a, ha, hx⟩
    obtain ⟨e, -, rfl⟩ := List.mem_map.mp ha
    exact hD e x hx
  have hfst : (es.map fun e => (e, ([] : List (Loc × Val)))).map Prod.fst = es := by
    simp [List.map_map, Function.comp_def]
  have hlbl : (es.map fun e => (e, ([] : List (Loc × Val)))).map
      (fun p => (P.label p.1, p.2)) = (es.map P.label).map (·, []) := by
    simp [List.map_map, Function.comp_def]
  have hz₁ : Zeta s.1 := zeta_of_sub (zeta_encode_nil m) hsub
  have hz₂ : Zeta s.2 := zeta_effect (he ▸ zeta_encode_nil m')
  have hx := Exec.of_chain (P := P) (es.map (·, [])) (by simpa using hne)
    (by rw [hfst]; exact hpw) (fun e => by rw [hfst]; exact hall e) (by simp)
    (by rw [hlbl]; exact hs) hz₁ hz₂ (restrictTo_finite D (encode m []))
    (sub_restrictTo hsub (domIn_mono hDS hdom.1))
  have hfin : upd (restrictTo D (encode m [])) s.2 = encodeOn D m' [] := by
    rw [upd_restrictTo _ _ (domIn_mono hDS hdom.2), ← he]
    rfl
  rw [← hfin]
  exact hx

omit [DecidableEq Loc] in
/-- A linearisation of a linear pomset lists its events in `<_P` order. -/
theorem chain_of_lin {P : TPomset Loc Val} (hlin : P.IsLinear) {Λ : List (Act Loc Val)}
    (hΛ : P.IsLinearization Λ) :
    ∃ es : List P.E, es.map P.label = Λ ∧ es.Pairwise P.lt ∧ ∀ e, e ∈ es := by
  obtain ⟨f, hl, ho⟩ := hΛ
  refine ⟨List.ofFn f, ?_, ?_, ?_⟩
  · apply List.ext_get (by simp)
    intro n h₁ h₂
    simpa using hl ⟨n, h₂⟩
  · rw [List.pairwise_ofFn]
    intro i j hij
    rcases hlin (f i) (f j) with (he | hlt) | hlt
    · exact absurd (f.injective he) (ne_of_lt hij)
    · exact hlt
    · exact absurd (ho j i hlt) (not_lt.mpr hij.le)
  · intro e
    rw [List.mem_ofFn]
    exact ⟨f.symm e, by simp⟩

/-- From the denotation to `Exec(P)`: a linear `P_TSO` pomset of a command without `∥`,
linearised by `Λ`, executes from the restricted state of memory `m` with empty buffers
to that of `applyWrites m Λ`, provided its reads that find nothing buffered see the
shared memory (`ReadsShared`). The FIFO discipline is not assumed: it is the buffer run
that `Cmd.pt_bufSound` derives from the denotation. -/
theorem mem_exec_of_ptso {c : Cmd Loc Val} (hc : SingleThread c) {P : TPomset Loc Val}
    (hP : P ∈ c.ptso) (hlin : P.IsLinear) {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ)
    (hne : Λ ≠ []) (m : Loc → Val)
    (hr : ReadsShared (⟨m, fun _ => []⟩ : State PUnit.{u + 1} Loc Val) (tag PUnit.unit Λ))
    (D : Finset Loc) (hD : ∀ e x, (P.label e).loc = some x → x ∈ D) :
    (encodeOn D m [], encodeOn D (applyWrites m Λ) []) ∈ Exec P := by
  have hx := exec_of_pt (Tid := PUnit.{u + 1}) hc (hP : (P, []) ∈ c.pt []) hΛ
    (s := ⟨m, fun _ => []⟩) (t := PUnit.unit) rfl hr
  have hrun := threadRun_of_tagged hx
  obtain ⟨es, rfl, hpw, hall⟩ := chain_of_lin hlin hΛ
  simp only [Function.update_self] at hrun
  exact mem_exec_of_threadRun es (by rintro rfl; exact hne rfl) hpw hall hrun D hD

/-! ## Example: `x := 1` -/

omit [DecidableEq Loc] in
theorem isLinear_seq {P Q : TPomset Loc Val} (hP : P.IsLinear) (hQ : Q.IsLinear) :
    (Pomset.seq P Q).IsLinear := by
  rintro ⟨a | a, ha⟩ ⟨b | b, hb⟩
  · rcases hP a b with (rfl | h) | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  · exact Or.inl (Or.inr trivial)
  · exact Or.inr trivial
  · rcases hQ a b with (rfl | h) | h
    · exact Or.inl (Or.inl rfl)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h

omit [DecidableEq Loc] in
theorem isLinear_single (a : Act Loc Val) : (Pomset.single a : TPomset Loc Val).IsLinear :=
  fun _ _ => Or.inl (Or.inl rfl)

theorem storePomset_isLinear : Examples.storePomset.IsLinear := by
  simp only [Examples.storePomset, Buf.pomset]
  exact isLinear_seq (isLinear_seq (Pomset.isLinear_ofList _) (isLinear_seq (isLinear_seq
    (isLinear_seq (Pomset.isLinear_ofList _) (isLinear_single _)) (Pomset.isLinear_ofList _))
    (isLinear_single _))) (Pomset.isLinear_ofList _)

/-- `δ → x̄:=1 → x:=1`, the `P_TSO` pomset of `x := 1`, executes from `x = 0` with an empty
buffer to `x = 1`. -/
theorem store_mem_exec :
    (encodeOn Finset.univ (fun _ => 0) [],
      encodeOn Finset.univ (Function.update (fun _ => (0 : ℤ)) false 1) []) ∈
      Exec Examples.storePomset := by
  have h := mem_exec_of_ptso (c := .assign false (.val 1)) (by simp [SingleThread])
    (Example33.store_ptso false) storePomset_isLinear
    Examples.store_lin (by simp [Examples.storeTrace])
    (fun _ => 0) (by simp [ReadsShared, tag, Examples.storeTrace, ReadOk]) Finset.univ
    (fun _ _ _ => Finset.mem_univ _)
  convert h using 3
  funext x
  by_cases hx : x = false <;> simp [applyWrites, Examples.storeTrace, nextMem, hx]

end Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint
