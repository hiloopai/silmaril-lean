module

public import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint.Exec
public import Silmaril.Semantics.SparcTso.PomsetFootprint.Thms

/-!
# Two-thread FIFO machine runs as executions of `P₁ ∥ P₂`: proofs

Each thread's view of a two-thread run is a run of `SlotStep`s over the `Par` projection
`Slot.parLeftProj`/`parRightProj` of the event order. Its own events are footprint steps;
the other thread's global writes are foreign writes on the shared memory; the other
thread's reads, buffer writes and `δ` change nothing it sees. Each view composes into one
chain footstep (`chain_of_slotRun`, for `FP.of_chain`), and the two combine by Prop. 3.8
(`pomsetFp_par_par`). Its side conditions are proved from the machine:

* `ζ` of all four states: both threads start and end with empty buffers;
* `σ₁ ⇑ σ₂`: both requirements lie in the common initial state (shared memory, empty
  buffers);
* `τ₁ ⇑ τ₂`: both effects lie in the common final state.
-/

@[expose] public section

namespace Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint

open Silmaril.Semantics Silmaril.Semantics.SparcTso BState Footstep
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.X86.MemoryModel.Tso (State Execution)

universe u

variable {Loc Val : Type u} [DecidableEq Loc]

/-! ## One thread's view, with foreign writes -/

/-- A step of one thread's view of `P`: its own event `e` is a footprint step of its
label, and a foreign write `x := v` is a footstep of `⟦x := v⟧*` on the shared memory. -/
def SlotStep (P : TPomset Loc Val) (σ : BState Loc Val) (x : Slot P) (σ' : BState Loc Val) :
    Prop :=
  match x with
  | .inl e => FpStep σ (P.label e) σ'
  | .inr (y, v) => ∃ s ∈ envStep y v, BState.Sub s.1 σ ∧ σ' = upd σ s.2

/-- The location of a slot, if any. -/
def slotLoc {P : TPomset Loc Val} : Slot P → Option Loc
  | .inl e => (P.label e).loc
  | .inr (y, _) => some y

/-- A run of one thread's view is one footstep of the chain footprint of
`E₀;{e₁};E₁;⋯;{eₙ};Eₙ`, which mentions only the locations of the slots. -/
theorem chain_of_slotRun {P : TPomset Loc Val} {σ σ' : BState Loc Val} {ls : List (Slot P)}
    (h : Execution (SlotStep P) σ ls σ') :
    ∃ (E₀ : List (Loc × Val)) (segs : List (P.E × List (Loc × Val))), ls = chainEnv E₀ segs ∧
      ∃ s ∈ seqFp (envFp E₀) (chainFp (segs.map fun p => (P.label p.1, p.2))),
        BState.Sub s.1 σ ∧ σ' = upd σ s.2 ∧
        DomIn {x | ∃ y ∈ ls, slotLoc y = some x} s.1 ∧
        DomIn {x | ∃ y ∈ ls, slotLoc y = some x} s.2 := by
  induction h with
  | nil σ =>
      refine ⟨[], [], by simp [chainEnv], (empty, empty), ?_, fun _ _ h => by
        simp [BState.empty] at h, (upd_empty σ).symm, domIn_empty _, domIn_empty _⟩
      simp only [envFp, List.map_nil, chainFp, unitFp_seqFp]
      rfl
  | @cons σ σ₁ σ₂ x ls hstep _ ih =>
      obtain ⟨E₀, segs, hls, s₂, hs₂, h₂, e₂, d₂, d₂'⟩ := ih
      have mono : {y | ∃ z ∈ ls, slotLoc z = some y} ⊆ {y | ∃ z ∈ x :: ls, slotLoc z = some y} :=
        fun y ⟨z, hz, h⟩ => ⟨z, by simp [hz], h⟩
      rcases x with e | ⟨y, v⟩
      · obtain ⟨s₁, hs₁, h₁, e₁⟩ := hstep
        obtain ⟨ok, hsub, he⟩ := seq_step h₁ e₁ h₂ e₂
        have hd := footprint_domIn hs₁
        have mono₁ : {y | (P.label e).loc = some y} ⊆
            {y | ∃ z ∈ Sum.inl e :: ls, slotLoc z = some y} := fun y hy => ⟨.inl e, by simp, hy⟩
        refine ⟨[], (e, E₀) :: segs, by simp [chainEnv, hls], s₁.seq s₂, ?_, hsub, he,
          domIn_union (domIn_mono mono₁ hd.1) (domIn_sdiff _ (domIn_mono mono d₂)),
          domIn_upd (domIn_mono mono₁ hd.2) (domIn_mono mono d₂')⟩
        simp only [envFp, unitFp_seqFp, List.map_cons, chainFp, seqFp_assoc]
        exact ⟨s₁, hs₁, s₂, hs₂, ok, rfl⟩
      · obtain ⟨s₁, hs₁, h₁, e₁⟩ := hstep
        obtain ⟨ok, hsub, he⟩ := seq_step h₁ e₁ h₂ e₂
        obtain ⟨v', rfl⟩ := hs₁
        have hy : y ∈ {y' | ∃ z ∈ Sum.inr (y, v) :: ls, slotLoc z = some y'} :=
          ⟨.inr (y, v), by simp, rfl⟩
        refine ⟨(y, v) :: E₀, segs, by simp [chainEnv, hls], _, ?_, hsub, he,
          domIn_union (domIn_gl hy _) (domIn_sdiff _ (domIn_mono mono d₂)),
          domIn_upd (domIn_gl hy _) (domIn_mono mono d₂')⟩
        simp only [envFp, seqFp_assoc]
        exact ⟨_, ⟨v', rfl⟩, s₂, hs₂, ok, rfl⟩

omit [DecidableEq Loc] in
theorem chainEnv_filterMap_getLeft {P : TPomset Loc Val} (E₀ : List (Loc × Val))
    (segs : List (P.E × List (Loc × Val))) :
    (chainEnv E₀ segs).filterMap Sum.getLeft? = segs.map Prod.fst := by
  simp only [chainEnv, List.filterMap_append]
  have h₀ : (E₀.map (Sum.inr : Loc × Val → Slot P)).filterMap Sum.getLeft? = [] := by
    induction E₀ <;> simp_all
  rw [h₀, List.nil_append]
  induction segs with
  | nil => rfl
  | cons p segs ih =>
      have : (p.2.map (Sum.inr : Loc × Val → Slot P)).filterMap Sum.getLeft? = [] := by
        induction p.2 <;> simp_all
      simp [List.flatMap_cons, List.filterMap_append, this, ih]

/-! ## Memory under a foreign write -/

theorem encode_write (m : Loc → Val) (L : Buf Loc Val) (y : Loc) (v : Val) :
    upd (encode m L) (gl y v) = encode (Function.update m y v) L := by
  funext l
  cases l with
  | glob z =>
      by_cases h : z = y
      · subst h; simp [BState.upd_apply, BState.gl, encode]
      · simp [BState.upd_apply, BState.gl, encode, h]
  | buf z => simp [BState.upd_apply, BState.gl, encode]

theorem envStep_of_write (m : Loc → Val) (L : Buf Loc Val) (y : Loc) (v : Val) :
    ∃ s ∈ envStep y v, BState.Sub s.1 (encode m L) ∧
      encode (Function.update m y v) L = upd (encode m L) s.2 :=
  ⟨(gl y (m y), gl y v), ⟨m y, rfl⟩, fun l c hc => by
    cases l with
    | glob z =>
        by_cases h : z = y
        · subst h; simp [BState.gl] at hc; simp [encode, hc]
        · simp [BState.gl, h] at hc
    | buf z => simp [BState.gl] at hc, (encode_write m L y v).symm⟩

theorem threadStep_mem {m m' : Loc → Val} {L L' : Buf Loc Val} {a : Act Loc Val}
    (h : ThreadStep (m, L) a (m', L')) : m' = nextMem m a := by
  cases h <;> rfl

/-! ## Projecting a two-thread run -/

/-- Thread 1's slots: its own events, and thread 2's global writes as foreign writes. -/
def leftSlots {P₁ P₂ : TPomset Loc Val} (τ : List (P₁.E ⊕ P₂.E)) : List (Slot P₁) :=
  τ.filterMap (Sum.elim (fun a => some (.inl a)) fun b => (globalWrite (P₂.label b)).map .inr)

/-- Thread 2's slots: its own events, and thread 1's global writes as foreign writes. -/
def rightSlots {P₁ P₂ : TPomset Loc Val} (τ : List (P₁.E ⊕ P₂.E)) : List (Slot P₂) :=
  τ.filterMap (Sum.elim (fun a => (globalWrite (P₁.label a)).map .inr) fun b => some (.inl b))

omit [DecidableEq Loc] in
theorem leftSlots_eq {P₁ P₂ : TPomset Loc Val} (τ : List (P₁.E ⊕ P₂.E)) :
    leftSlots τ =
      ((τ : List (Pomset.par P₁ P₂).E).map
        (Sum.inl : (Pomset.par P₁ P₂).E → Slot (Pomset.par P₁ P₂))).filterMap Slot.parLeftProj := by
  erw [List.filterMap_map]
  refine congrArg (List.filterMap · τ) (funext fun x => ?_)
  rcases x with a | b
  · rfl
  · change (globalWrite (P₂.label b)).map Sum.inr = (match P₂.label b with
      | .write y v => some (.inr (y, v)) | _ => none)
    cases P₂.label b <;> rfl

omit [DecidableEq Loc] in
theorem rightSlots_eq {P₁ P₂ : TPomset Loc Val} (τ : List (P₁.E ⊕ P₂.E)) :
    rightSlots τ =
      ((τ : List (Pomset.par P₁ P₂).E).map
        (Sum.inl : (Pomset.par P₁ P₂).E → Slot (Pomset.par P₁ P₂))).filterMap Slot.parRightProj := by
  erw [List.filterMap_map]
  refine congrArg (List.filterMap · τ) (funext fun x => ?_)
  rcases x with a | b
  · change (globalWrite (P₁.label a)).map Sum.inr = (match P₁.label a with
      | .write y v => some (.inr (y, v)) | _ => none)
    cases P₁.label a <;> rfl
  · rfl

variable {Tid : Type u}

/-- The other thread's action, seen by a thread whose buffer it does not touch: a global
write is a foreign write on the shared memory, anything else changes nothing it sees. -/
theorem other_step {P : TPomset Loc Val} {s s₁ : State Tid Loc Val} {t t' : Tid} (hne : t ≠ t') {a : Act Loc Val}
    (hp : TStep s (t', a) s₁) {σ' : BState Loc Val} {ls : List (Slot P)}
    (hr : Execution (SlotStep P) (encode s₁.memory (s₁.buffer t)) ls σ') :
    Execution (SlotStep P) (encode s.memory (s.buffer t))
      ((((globalWrite a).map Sum.inr).toList) ++ ls) σ' := by
  have hb := hp.2 t hne
  have hm := threadStep_mem hp.1
  rw [hb] at hr
  cases a with
  | write y v =>
      obtain ⟨st, hst, hsub, heq⟩ := envStep_of_write s.memory (s.buffer t) y v
      refine .cons (t := encode (Function.update s.memory y v) (s.buffer t))
        ⟨st, hst, hsub, heq⟩ ?_
      rw [← show _ = Function.update s.memory y v from hm]
      exact hr
  | read => rw [hm] at hr; exact hr
  | bufWrite => rw [hm] at hr; exact hr
  | skip => rw [hm] at hr; exact hr

/-- Thread `t₁`'s view of a two-thread run. -/
theorem slotRun_left {P₁ P₂ : TPomset Loc Val} {t₁ t₂ : Tid} (hne : t₁ ≠ t₂)
    {τ : List (P₁.E ⊕ P₂.E)} {s s' : State Tid Loc Val}
    (h : Execution TStep s (tagEvents t₁ t₂ τ) s') :
    Execution (SlotStep P₁) (encode s.memory (s.buffer t₁)) (leftSlots τ)
      (encode s'.memory (s'.buffer t₁)) := by
  induction τ generalizing s with
  | nil => cases h; exact .nil _
  | cons x τ ih =>
      change Execution TStep s (_ :: tagEvents t₁ t₂ τ) s' at h
      cases h with
      | cons hp hr =>
          rcases x with a | b
          · exact .cons (fpStep_of_threadStep hp.1) (ih hr)
          · have := other_step hne hp (ih hr)
            unfold leftSlots
            rw [List.filterMap_cons]
            unfold leftSlots at this
            cases hg : globalWrite (P₂.label b) <;> simp_all

/-- Thread `t₂`'s view of a two-thread run. -/
theorem slotRun_right {P₁ P₂ : TPomset Loc Val} {t₁ t₂ : Tid} (hne : t₁ ≠ t₂)
    {τ : List (P₁.E ⊕ P₂.E)} {s s' : State Tid Loc Val}
    (h : Execution TStep s (tagEvents t₁ t₂ τ) s') :
    Execution (SlotStep P₂) (encode s.memory (s.buffer t₂)) (rightSlots τ)
      (encode s'.memory (s'.buffer t₂)) := by
  induction τ generalizing s with
  | nil => cases h; exact .nil _
  | cons x τ ih =>
      change Execution TStep s (_ :: tagEvents t₁ t₂ τ) s' at h
      cases h with
      | cons hp hr =>
          rcases x with a | b
          · have := other_step (Ne.symm hne) hp (ih hr)
            unfold rightSlots
            rw [List.filterMap_cons]
            unfold rightSlots at this
            cases hg : globalWrite (P₁.label a) <;> simp_all
          · exact .cons (fpStep_of_threadStep hp.1) (ih hr)

/-! ## Executions of `P₁ ∥ P₂` -/

omit [DecidableEq Loc] in
theorem leftSlots_getLeft {P₁ P₂ : TPomset Loc Val} (τ : List (P₁.E ⊕ P₂.E)) :
    (leftSlots τ).filterMap Sum.getLeft? = τ.filterMap Sum.getLeft? := by
  rw [leftSlots, List.filterMap_filterMap]
  refine congrArg (List.filterMap · τ) (funext fun x => ?_)
  rcases x with a | b
  · rfl
  · simp only [Sum.elim_inr, Sum.getLeft?_inr]
    cases globalWrite (P₂.label b) <;> rfl

omit [DecidableEq Loc] in
theorem rightSlots_getLeft {P₁ P₂ : TPomset Loc Val} (τ : List (P₁.E ⊕ P₂.E)) :
    (rightSlots τ).filterMap Sum.getLeft? = τ.filterMap Sum.getRight? := by
  rw [rightSlots, List.filterMap_filterMap]
  refine congrArg (List.filterMap · τ) (funext fun x => ?_)
  rcases x with a | b
  · simp only [Sum.elim_inl, Sum.getRight?_inl]
    cases globalWrite (P₁.label a) <;> rfl
  · rfl

omit [DecidableEq Loc] in
/-- The events of one component of a linear `Pᵢ`, in an event order of `P₁ ∥ P₂`, form a
chain. -/
theorem side_chain {α β : Type} {R : α → α → Prop} {S : β → β → Prop}
    (hlin : ∀ a b, (a = b ∨ R a b) ∨ R b a) {τ : List (α ⊕ β)} (hnd : τ.Nodup)
    (hpw : τ.Pairwise fun x y => match x, y with
      | .inl a, .inl b => ¬ R b a
      | .inr a, .inr b => ¬ S b a
      | _, _ => True) :
    (τ.filterMap Sum.getLeft?).Pairwise R := by
  refine (List.Pairwise.and hnd hpw).filterMap _ fun x y hxy a ha b hb => ?_
  rw [Sum.getLeft?_eq_some_iff] at ha hb
  subst ha hb
  obtain ⟨hne, hn⟩ := hxy
  rcases hlin a b with (rfl | h) | h
  · exact absurd rfl hne
  · exact h
  · exact absurd h hn

omit [DecidableEq Loc] in
theorem filterMap_swap_getLeft {α β : Type} (τ : List (α ⊕ β)) :
    (τ.map Sum.swap).filterMap Sum.getLeft? = τ.filterMap Sum.getRight? := by
  rw [List.filterMap_map]
  exact congrArg (List.filterMap · τ) (funext fun x => by cases x <;> rfl)

omit [DecidableEq Loc] in
theorem mem_getLeft {α β : Type} {τ : List (α ⊕ β)} (hall : ∀ e, e ∈ τ) (a : α) :
    a ∈ τ.filterMap Sum.getLeft? :=
  List.mem_filterMap.mpr ⟨.inl a, hall _, rfl⟩

omit [DecidableEq Loc] in
theorem mem_getRight {α β : Type} {τ : List (α ⊕ β)} (hall : ∀ e, e ∈ τ) (b : β) :
    b ∈ τ.filterMap Sum.getRight? :=
  List.mem_filterMap.mpr ⟨.inr b, hall _, rfl⟩

theorem fp_of_slotRun {P : TPomset Loc Val} [Nonempty P.E] {σ σ' : BState Loc Val}
    {ls : List (Slot P)} (h : Execution (SlotStep P) σ ls σ')
    (hpw : (ls.filterMap Sum.getLeft?).Pairwise P.lt) (hall : ∀ e, e ∈ ls.filterMap Sum.getLeft?) :
    ∃ s, FP P ls s ∧ BState.Sub s.1 σ ∧ σ' = upd σ s.2 ∧
      DomIn {x | ∃ y ∈ ls, slotLoc y = some x} s.1 ∧
      DomIn {x | ∃ y ∈ ls, slotLoc y = some x} s.2 := by
  obtain ⟨E₀, segs, rfl, s, hs, hsub, he, d, d'⟩ := chain_of_slotRun h
  rw [chainEnv_filterMap_getLeft] at hpw hall
  have hne : segs ≠ [] := by
    rintro rfl
    exact absurd (hall (Classical.arbitrary _)) (by simp)
  exact ⟨s, FP.of_chain segs hne hpw hall E₀ s hs, hsub, he, d, d'⟩

/-- **Two-thread runs are executions of `P₁ ∥ P₂`.** Let `τ` list the events of
`P₁ ∥ P₂` (linear, nonempty components) once, never before a predecessor, and let the
machine run `τ` with `P₁`'s events on thread `t₁` and `P₂`'s on `t₂ ≠ t₁`, both buffers
empty at the start and at the end. On any finite `D` containing the locations of
`P₁ ∥ P₂`, the restricted states are an execution of `P₁ ∥ P₂`. -/
theorem mem_exec_par_of_run {P₁ P₂ : TPomset Loc Val} [Nonempty P₁.E] [Nonempty P₂.E]
    (h₁ : P₁.IsLinear) (h₂ : P₂.IsLinear) (τ : List (P₁.E ⊕ P₂.E)) (hnd : τ.Nodup)
    (hall : ∀ e, e ∈ τ) (hpw : τ.Pairwise fun a b => ¬ (Pomset.par P₁ P₂).lt b a)
    {t₁ t₂ : Tid} (hne : t₁ ≠ t₂) {s s' : State Tid Loc Val} (hs₁ : s.buffer t₁ = [])
    (hs₂ : s.buffer t₂ = []) (hs₁' : s'.buffer t₁ = []) (hs₂' : s'.buffer t₂ = [])
    (h : Execution TStep s (tagEvents t₁ t₂ τ) s') (D : Finset Loc)
    (hD : ∀ e x, ((Pomset.par P₁ P₂).label e).loc = some x → x ∈ D) :
    (encodeOn D s.memory [], encodeOn D s'.memory []) ∈ Exec (Pomset.par P₁ P₂) := by
  -- each thread's view is a footstep of its component under the `Par` projection
  have r₁ := slotRun_left hne h
  have r₂ := slotRun_right hne h
  rw [hs₁, hs₁'] at r₁
  rw [hs₂, hs₂'] at r₂
  have pw₁ := side_chain (R := P₁.lt) (S := P₂.lt) h₁ (τ := τ) hnd
    (hpw.imp fun {x y} h => by
      rcases x with a | a <;> rcases y with b | b
      · exact h
      · trivial
      · trivial
      · exact h)
  have pw₂ := side_chain (R := P₂.lt) (S := P₁.lt) h₂
    (τ := τ.map Sum.swap)
    ((List.nodup_map_iff fun x y h => by simpa using congrArg Sum.swap h).mpr hnd)
    (List.pairwise_map.mpr (hpw.imp fun {x y} h => by
      rcases x with a | a <;> rcases y with b | b
      · exact h
      · trivial
      · trivial
      · exact h))
  replace pw₂ : (τ.filterMap Sum.getRight?).Pairwise P₂.lt := by
    rw [← filterMap_swap_getLeft]; exact pw₂
  obtain ⟨s₁, fp₁, sub₁, e₁, d₁, d₁'⟩ := fp_of_slotRun r₁
    (by rw [leftSlots_getLeft]; exact pw₁) (by rw [leftSlots_getLeft]; exact mem_getLeft hall)
  obtain ⟨s₂, fp₂, sub₂, e₂, d₂, d₂'⟩ := fp_of_slotRun r₂
    (by rw [rightSlots_getLeft]; exact pw₂) (by rw [rightSlots_getLeft]; exact mem_getRight hall)
  rw [leftSlots_eq] at fp₁
  rw [rightSlots_eq] at fp₂
  -- the side conditions of Prop. 3.8, from the machine
  set σ := encode s.memory ([] : Buf Loc Val)
  set σ' := encode s'.memory ([] : Buf Loc Val)
  have z₁ := zeta_of_sub (zeta_encode_nil s.memory) sub₁
  have z₂ := zeta_of_sub (zeta_encode_nil s.memory) sub₂
  have z₁' : Zeta s₁.2 := zeta_effect (by rw [← e₁]; exact zeta_encode_nil s'.memory)
  have z₂' : Zeta s₂.2 := zeta_effect (by rw [← e₂]; exact zeta_encode_nil s'.memory)
  have eff : ∀ {t : BState Loc Val}, σ' = upd σ t → BState.Sub t σ' := fun he l c hc => by
    rw [he, BState.upd_apply, hc]; rfl
  have c₁ : Compat s₁.1 s₂.1 := fun l a b ha hb =>
    Option.some.inj ((sub₁ l a ha).symm.trans (sub₂ l b hb))
  have c₂ : Compat s₁.2 s₂.2 := fun l a b ha hb =>
    Option.some.inj ((eff e₁ l a ha).symm.trans (eff e₂ l b hb))
  let Λ : List (Slot (Pomset.par P₁ P₂)) := (τ : List (Pomset.par P₁ P₂).E).map Sum.inl
  have hpar : FP (Pomset.par P₁ P₂) Λ (union s₁.1 s₂.1, union s₁.2 s₂.2) := by
    change (union s₁.1 s₂.1, union s₁.2 s₂.2) ∈ pomsetFp (Pomset.par P₁ P₂) Λ
    rw [pomsetFp_par_par]
    exact ⟨s₁, fp₁, s₂, fp₂, z₁, z₁', z₂, z₂', c₁, c₂, rfl⟩
  -- locations
  have hloc₁ : {x | ∃ y ∈ leftSlots τ, slotLoc y = some x} ⊆ (↑D : Set Loc) := by
    rintro x ⟨y, hy, hx⟩
    obtain ⟨e, he, hey⟩ := List.mem_filterMap.mp hy
    rcases e with a | b
    · cases hey; exact hD (.inl a) x hx
    · simp only [Sum.elim_inr] at hey
      generalize hl : P₂.label b = act at hey
      cases act <;> simp [globalWrite] at hey
      subst hey
      exact hD (.inr b) x (by simp [Pomset.par, hl, Act.loc, slotLoc] at hx ⊢; exact hx)
  have hloc₂ : {x | ∃ y ∈ rightSlots τ, slotLoc y = some x} ⊆ (↑D : Set Loc) := by
    rintro x ⟨y, hy, hx⟩
    obtain ⟨e, he, hey⟩ := List.mem_filterMap.mp hy
    rcases e with a | b
    · simp only [Sum.elim_inl] at hey
      generalize hl : P₁.label a = act at hey
      cases act <;> simp [globalWrite] at hey
      subst hey
      exact hD (.inl a) x (by simp [Pomset.par, hl, Act.loc, slotLoc] at hx ⊢; exact hx)
    · cases hey; exact hD (.inr b) x hx
  rw [leftSlots_eq] at d₁ d₁' hloc₁
  rw [rightSlots_eq] at d₂ d₂' hloc₂
  have dom₁ : DomIn (↑D) (union s₁.1 s₂.1) :=
    domIn_union (domIn_mono hloc₁ d₁) (domIn_mono hloc₂ d₂)
  have dom₂ : DomIn (↑D) (union s₁.2 s₂.2) :=
    domIn_union (domIn_mono hloc₁ d₁') (domIn_mono hloc₂ d₂')
  have hsub : BState.Sub (union s₁.1 s₂.1) σ := fun l c hc => by
    rw [union_apply] at hc
    cases h : s₁.1 l with
    | some d => rw [h] at hc; cases hc; exact sub₁ l _ h
    | none => rw [h, Option.none_or] at hc; exact sub₂ l c hc
  have hfin : upd σ (union s₁.2 s₂.2) = σ' := by
    funext l
    rw [BState.upd_apply, union_apply]
    cases h : s₁.2 l with
    | some a => exact (eff e₁ l a h).symm
    | none =>
        cases h' : s₂.2 l with
        | some b => exact (eff e₂ l b h').symm
        | none =>
            simp only [Option.none_or]
            rw [e₁, BState.upd_apply, h, Option.none_or]
  refine ⟨restrictTo_finite D σ, Λ,
    lin_of_pairwise (P := Pomset.par P₁ P₂) τ hnd hall hpw, _,
    ⟨hpar, zeta_union z₁ z₂, zeta_union z₁' z₂'⟩, sub_restrictTo hsub dom₁, ?_⟩
  change restrictTo D σ' = upd (restrictTo D σ) (union s₁.2 s₂.2)
  rw [upd_restrictTo _ _ dom₂, hfin]

/-! ## Example: a read between a buffered store and its flush -/

namespace ParExample

/-- Thread 1: `x̄:=1 → x:=1` (location `x = false`). -/
abbrev P₁ : TPomset Bool ℕ := Pomset.ofList [.bufWrite false 1, .write false 1]
/-- Thread 2: `x=0`. -/
abbrev P₂ : TPomset Bool ℕ := Pomset.ofList [.read false 0]

instance : Nonempty P₁.E := ⟨(0 : Fin 2)⟩
instance : Nonempty P₂.E := ⟨(0 : Fin 1)⟩

/-- Buffer `x := 1`, read `x = 0` on the other thread, then flush. -/
def τ : List (P₁.E ⊕ P₂.E) := [.inl (0 : Fin 2), .inr (0 : Fin 1), .inl (1 : Fin 2)]

def s₀ : State Bool Bool ℕ := ⟨fun _ => 0, fun _ => []⟩
def s₁ : State Bool Bool ℕ := ⟨Function.update (fun _ => 0) false 1, fun _ => []⟩

theorem tagEvents_τ : tagEvents false true τ =
    [(false, .bufWrite false 1), (true, .read false 0), (false, .write false 1)] := rfl

theorem run : Execution TStep s₀ (tagEvents false true τ) s₁ := by
  rw [tagEvents_τ]
  refine exec_iff.mpr ⟨fun u => ?_, ?_, ?_⟩
  · cases u
    · exact .cons (.bufWrite _ _ _) (.cons (.write _ _ _) (.nil _))
    · exact .cons (.read _ _ _ (Or.inr rfl)) (.nil _)
  · simp [ReadsShared, ReadOk, tnext, nextMem, nextBuf, s₀, Buf.lookup]
  · funext y
    cases y <;> simp [applyWrites, nextMem, s₀, s₁]

/-- The two-thread run is an execution of `P₁ ∥ P₂` from `x = 0` to `x = 1`. -/
theorem mem_exec :
    (encodeOn Finset.univ (fun _ => 0) [],
      encodeOn Finset.univ (Function.update (fun _ => (0 : ℕ)) false 1) []) ∈
      Exec (Pomset.par P₁ P₂) := by
  have hall : ∀ e : Fin 2 ⊕ Fin 1, e ∈ ([.inl 0, .inr 0, .inl 1] : List (Fin 2 ⊕ Fin 1))
    | .inl ⟨0, _⟩ => by simp
    | .inl ⟨1, _⟩ => by simp
    | .inr ⟨0, _⟩ => by simp
  have hpw : τ.Pairwise fun a b => ¬ (Pomset.par P₁ P₂).lt b a := by
    refine .cons ?_ (.cons ?_ (.cons ?_ .nil))
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fun h => h
      · rcases List.mem_cons.mp hx with rfl | hx
        · exact fun h => absurd h (show ¬ ((1 : Fin 2) < 0) by decide)
        · exact absurd hx List.not_mem_nil
    · intro x hx
      rcases List.mem_cons.mp hx with rfl | hx
      · exact fun h => h
      · exact absurd hx List.not_mem_nil
    · intro x hx
      exact absurd hx List.not_mem_nil
  exact mem_exec_par_of_run (Pomset.isLinear_ofList _) (Pomset.isLinear_ofList _) τ
    (show List.Nodup ([.inl 0, .inr 0, .inl 1] : List (Fin 2 ⊕ Fin 1)) by decide)
    (fun e => hall e) hpw Bool.false_ne_true
    rfl rfl rfl rfl run Finset.univ (fun _ _ _ => Finset.mem_univ _)

end ParExample

end Silmaril.Proofs.X86.MemoryModel.SparcTsoFifoFootprint
