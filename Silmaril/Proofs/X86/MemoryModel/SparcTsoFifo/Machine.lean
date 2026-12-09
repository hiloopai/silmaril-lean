module

public import Silmaril.X86.MemoryModel.SparcTsoFifo.Defs
public import Silmaril.X86.MemoryModel.SparcTso.Thms

/-!
# SPARC TSO actions on the FIFO machine: proofs

Proofs behind the machine half of `Silmaril.X86.MemoryModel.SparcTsoFifo.Thms`.
-/

@[expose] public section

namespace Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo

open Silmaril.Semantics Silmaril.Semantics.SparcTso
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.X86.MemoryModel.Tso (State Event Execution Step Flush WeakStep Concurrent)
open Silmaril.Memory (shuffles)

universe u

variable {Tid Loc Val : Type u}

/-! ## One thread -/

section Thread

variable [DecidableEq Loc]

theorem bufStep_eq {L L' : Buf Loc Val} {a : Act Loc Val} (h : BufStep L a L') :
    L' = nextBuf L a := by
  cases h <;> rfl

theorem bufRun_deterministic {L L₁ L₂ : Buf Loc Val} {Λ : List (Act Loc Val)}
    (h₁ : BufRun L Λ L₁) (h₂ : BufRun L Λ L₂) : L₁ = L₂ := by
  induction h₁ generalizing L₂ with
  | nil => cases h₂; rfl
  | cons hs _ ih =>
      cases h₂ with
      | cons hs' r' =>
          rw [bufStep_eq hs] at *
          rw [bufStep_eq hs'] at r'
          exact ih r'

theorem bufRun_nil_iff {L L' : Buf Loc Val} : BufRun L [] L' ↔ L = L' :=
  ⟨fun h => by cases h; rfl, fun h => h ▸ .nil _⟩

theorem readOk_of_not_read {m : Loc → Val} {L : Buf Loc Val} {a : Act Loc Val}
    (h : ∀ x v, a ≠ .read x v) : ReadOk m L a :=
  fun x v ha => absurd ha (h x v)

/-- A read step: the buffer is unchanged and the value is `β(L)(x)`, else memory. -/
theorem bufStep_read_iff {m : Loc → Val} {L L' : Buf Loc Val} {x : Loc} {v : Val} :
    (BufStep L (.read x v) L' ∧ ReadOk m L (.read x v)) ↔
      L' = L ∧ v = (Buf.lookup L x).getD (m x) := by
  constructor
  · rintro ⟨h, hr⟩
    cases h with
    | read _ _ _ hl =>
        refine ⟨rfl, ?_⟩
        rcases hl with hl | hl
        · simp [hl]
        · simp [hl, hr x v rfl hl]
  · rintro ⟨h₁, h₂⟩
    rw [h₁, h₂]
    refine ⟨.read _ _ _ ?_, fun y w h hl => ?_⟩
    · cases Buf.lookup L x <;> simp
    · cases h; simp [hl]

theorem threadStep_iff {m m' : Loc → Val} {L L' : Buf Loc Val} {a : Act Loc Val} :
    ThreadStep (m, L) a (m', L') ↔ BufStep L a L' ∧ ReadOk m L a ∧ m' = nextMem m a := by
  constructor
  · intro h
    cases h with
    | write =>
        exact ⟨.write _ _ _, readOk_of_not_read (by simp), rfl⟩
    | read _ _ x =>
        obtain ⟨hb, hr⟩ := (bufStep_read_iff (m := m)).mpr ⟨rfl, rfl⟩
        exact ⟨hb, hr, rfl⟩
    | skip => exact ⟨.skip _, readOk_of_not_read (by simp), rfl⟩
    | bufWrite _ _ x v => exact ⟨.bufWrite _ _ _, readOk_of_not_read (by simp), rfl⟩
  · rintro ⟨h, hr, rfl⟩
    cases h with
    | write => exact .write _ _ _ _
    | read L x v hl =>
        obtain ⟨-, rfl⟩ := bufStep_read_iff.mp ⟨BufStep.read L x v hl, hr⟩
        exact .read m L x
    | skip => exact .skip m L
    | bufWrite L x v => exact .bufWrite m L x v

/-- The FIFO discipline: what was buffered or appended is what was flushed, in order,
followed by what is still buffered. -/
theorem bufRun_fifo {L L' : Buf Loc Val} {Λ : List (Act Loc Val)} (h : BufRun L Λ L') :
    L ++ bufferedWrites Λ = globalWrites Λ ++ L' := by
  induction h with
  | nil => simp [bufferedWrites, globalWrites]
  | cons hs _ ih =>
      cases hs with
      | write x v rest =>
          simpa [bufferedWrites, globalWrites, List.filterMap_cons, bufferedWrite,
            globalWrite] using ih
      | read =>
          simpa [bufferedWrites, globalWrites, List.filterMap_cons, bufferedWrite,
            globalWrite] using ih
      | skip =>
          simpa [bufferedWrites, globalWrites, List.filterMap_cons, bufferedWrite,
            globalWrite] using ih
      | bufWrite L x v =>
          simpa [bufferedWrites, globalWrites, List.filterMap_cons, bufferedWrite,
            globalWrite] using ih

/-- Flushing a whole buffer prefix, oldest first. -/
theorem bufRun_flush (L₁ L₂ : Buf Loc Val) :
    BufRun (L₁ ++ L₂) (L₁.map fun p => .write p.1 p.2) L₂ := by
  induction L₁ with
  | nil => exact .nil _
  | cons p L₁ ih => exact .cons (.write p.1 p.2 _) ih

/-- Reads and `δ` from the empty buffer. -/
theorem bufRun_readOrSkip {Λ : List (Act Loc Val)} (h : ∀ a ∈ Λ, IsReadOrSkip a) :
    BufRun [] Λ [] := by
  induction Λ with
  | nil => exact .nil _
  | cons a Λ ih =>
      have ha := h a (by simp)
      refine .cons ?_ (ih fun b hb => h b (by simp [hb]))
      cases a with
      | read x v => exact .read _ _ _ (Or.inr rfl)
      | skip => exact .skip _
      | write => exact ha.elim
      | bufWrite => exact ha.elim

end Thread

/-! ## Tagged actions on the machine -/

section Machine

variable [DecidableEq Tid] [DecidableEq Loc]

omit [DecidableEq Tid] [DecidableEq Loc] in
theorem state_ext {s s' : State Tid Loc Val} (hm : s.memory = s'.memory)
    (hb : ∀ t, s.buffer t = s'.buffer t) : s = s' := by
  cases s; cases s'
  simp only at hm
  subst hm
  congr
  funext t
  exact hb t

theorem tstep_iff {s s' : State Tid Loc Val} {p : Tid × Act Loc Val} :
    TStep s p s' ↔ BufStep (s.buffer p.1) p.2 (nextBuf (s.buffer p.1) p.2) ∧
      ReadOk s.memory (s.buffer p.1) p.2 ∧ s' = tnext s p := by
  obtain ⟨t, a⟩ := p
  simp only [TStep, ActStep, threadStep_iff]
  constructor
  · rintro ⟨⟨hb, hr, hm⟩, ho⟩
    have hb' := bufStep_eq hb
    refine ⟨hb' ▸ hb, hr, state_ext hm fun t' => ?_⟩
    by_cases h : t' = t
    · subst h; simp [tnext, hb']
    · simp [tnext, h, ho t' h]
  · rintro ⟨hb, hr, rfl⟩
    refine ⟨⟨by simpa [tnext] using hb, hr, rfl⟩, fun t' h => by simp [tnext, h]⟩

theorem tstep_eq {s s' : State Tid Loc Val} {p : Tid × Act Loc Val} (h : TStep s p s') :
    s' = tnext s p := (tstep_iff.mp h).2.2

omit [DecidableEq Tid] in
theorem readValue_eq (s : State Tid Loc Val) (t : Tid) (x : Loc) :
    Silmaril.Memory.TSO.readValue s t x = (Buf.lookup (s.buffer t) x).getD (s.memory x) := by
  simp [Silmaril.Memory.TSO.readValue, Silmaril.X86.MemoryModel.SparcTso.lookup_eq_readBuffer]

theorem tnext_read (s : State Tid Loc Val) (t : Tid) (x : Loc) (v : Val) :
    tnext s (t, .read x v) = s :=
  state_ext rfl fun t' => by by_cases h : t' = t <;> simp [tnext, nextBuf, h, nextMem]

/-- An `x = v` of thread `t` is the machine's load. -/
theorem tstep_read_iff {s s' : State Tid Loc Val} {t : Tid} {x : Loc} {v : Val} :
    TStep s (t, .read x v) s' ↔ Step s (.load t x v) s' := by
  rw [tstep_iff, tnext_read]
  constructor
  · rintro ⟨hb, hr, hs⟩
    rw [hs]
    dsimp only at hb hr
    obtain ⟨-, hv⟩ := bufStep_read_iff.mp ⟨hb, hr⟩
    have := Silmaril.Memory.TSO.Step.load s t x
    rw [readValue_eq, ← hv] at this
    exact this
  · intro h
    cases h with
    | load =>
        obtain ⟨hb, hr⟩ := bufStep_read_iff (m := s.memory) (L := s.buffer t) (L' := s.buffer t)
          (x := x) (v := Silmaril.Memory.TSO.readValue s t x) |>.mpr ⟨rfl, readValue_eq s t x⟩
        exact ⟨by simpa [nextBuf] using hb, hr, rfl⟩

/-- An `x̄ := v` of thread `t` is the machine's store, which enqueues. -/
theorem tstep_bufWrite_iff {s s' : State Tid Loc Val} {t : Tid} {x : Loc} {v : Val} :
    TStep s (t, .bufWrite x v) s' ↔ Step s (.store t x v) s' := by
  rw [tstep_iff]
  constructor
  · rintro ⟨-, -, rfl⟩
    have := Silmaril.Memory.TSO.Step.store s t x v
    simpa [tnext, nextMem, nextBuf, Silmaril.Memory.TSO.enqueue] using this
  · intro h
    cases h
    refine ⟨.bufWrite _ _ _, (fun _ _ h => by cases h), ?_⟩
    simp [tnext, nextMem, nextBuf, Silmaril.Memory.TSO.enqueue]

/-- `δ` is no transition. -/
theorem tstep_skip_iff {s s' : State Tid Loc Val} {t : Tid} :
    TStep s (t, .skip) s' ↔ s' = s := by
  rw [tstep_iff]
  constructor
  · rintro ⟨-, -, rfl⟩
    exact state_ext rfl fun t' => by by_cases h : t' = t <;> simp [tnext, nextBuf, h, nextMem]
  · rintro rfl
    exact ⟨.skip _, (fun _ _ h => by cases h), state_ext rfl fun t' => by
      by_cases h : t' = t <;> simp [tnext, nextBuf, h, nextMem]⟩

/-- An `x := v` of thread `t` is a machine flush of `t`'s oldest entry `(x, v)`. -/
theorem tstep_write_iff {s s' : State Tid Loc Val} {t : Tid} {x : Loc} {v : Val} :
    TStep s (t, .write x v) s' ↔ ∃ rest, s.buffer t = (x, v) :: rest ∧
      s' = ⟨Function.update s.memory x v, Function.update s.buffer t rest⟩ := by
  rw [tstep_iff]
  constructor
  · rintro ⟨hb, -, rfl⟩
    generalize hL : s.buffer t = L at hb
    cases hb with
    | write _ _ rest => exact ⟨rest, rfl, by simp [tnext, nextMem, nextBuf, hL]⟩
  · rintro ⟨rest, hL, rfl⟩
    refine ⟨by rw [hL]; exact .write x v rest, (fun _ _ h => by cases h), ?_⟩
    simp [tnext, nextMem, nextBuf, hL]

/-- Every machine flush is a global write of some thread. -/
theorem flush_iff {s s' : State Tid Loc Val} :
    Flush s s' ↔ ∃ t x v, TStep s (t, .write x v) s' := by
  constructor
  · intro h
    cases h with
    | head t x v rest hL => exact ⟨t, x, v, tstep_write_iff.mpr ⟨rest, hL, rfl⟩⟩
  · rintro ⟨t, x, v, h⟩
    obtain ⟨rest, hL, rfl⟩ := tstep_write_iff.mp h
    exact .head s t x v rest hL

/-- A machine step that is not a fence is a tagged action with that event. -/
theorem tstep_of_step {s s' : State Tid Loc Val} {e : Event Tid Loc Val} (h : Step s e s')
    (hf : ∀ t, e ≠ .fence t) : ∃ p, TStep s p s' ∧ toEvent p.1 p.2 = some e := by
  cases h with
  | load t x => exact ⟨(t, .read x _), tstep_read_iff.mpr (.load s t x), rfl⟩
  | store t x v => exact ⟨(t, .bufWrite x v), tstep_bufWrite_iff.mpr (.store s t x v), rfl⟩
  | fence t => exact absurd rfl (hf t)

theorem step_of_tstep {s s' : State Tid Loc Val} {p : Tid × Act Loc Val}
    {e : Event Tid Loc Val} (h : TStep s p s') (he : toEvent p.1 p.2 = some e) : Step s e s' := by
  obtain ⟨t, a⟩ := p
  cases a with
  | read x v => cases he; exact tstep_read_iff.mp h
  | bufWrite x v => cases he; exact tstep_bufWrite_iff.mp h
  | write => cases he
  | skip => cases he

theorem flushes_of_tstep {s s' : State Tid Loc Val} {p : Tid × Act Loc Val} (h : TStep s p s')
    (he : toEvent p.1 p.2 = none) : Silmaril.Memory.TSO.Flushes s s' := by
  obtain ⟨t, a⟩ := p
  cases a with
  | write x v => exact .single (flush_iff.mpr ⟨t, x, v, h⟩)
  | skip => rw [tstep_skip_iff.mp h]
  | read => cases he
  | bufWrite => cases he

omit [DecidableEq Tid] [DecidableEq Loc] in
theorem observe_cons (p : Tid × Act Loc Val) (tr : List (Tid × Act Loc Val)) :
    observe (p :: tr) = (toEvent p.1 p.2).toList ++ observe tr := by
  cases h : toEvent p.1 p.2 <;> simp [observe, h]

omit [DecidableEq Tid] [DecidableEq Loc] in
theorem observe_append (tr tr' : List (Tid × Act Loc Val)) :
    observe (tr ++ tr') = observe tr ++ observe tr' := by
  simp [observe, List.filterMap_append]

/-- Flushes before a run of observable steps fold into its first step. -/
theorem weak_prepend {s s₁ s₂ : State Tid Loc Val} {es : List (Event Tid Loc Val)}
    (hf : Silmaril.Memory.TSO.Flushes s s₁) (h : Execution WeakStep s₁ es s₂) :
    ∃ s₃, Execution WeakStep s es s₃ ∧ Silmaril.Memory.TSO.Flushes s₃ s₂ := by
  cases h with
  | nil => exact ⟨s, .nil _, hf⟩
  | cons hw rest =>
      obtain ⟨b, a, h₁, hs, h₂⟩ := hw
      exact ⟨_, .cons ⟨b, a, hf.trans h₁, hs, h₂⟩ rest, .refl⟩

/-- **Projection.** A run of tagged actions is a run of the machine's weak steps on
its observable events, followed by the flushes after the last of them. -/
theorem weak_of_tagged {s s' : State Tid Loc Val} {tr : List (Tid × Act Loc Val)}
    (h : Execution TStep s tr s') :
    ∃ s'', Execution WeakStep s (observe tr) s'' ∧ Silmaril.Memory.TSO.Flushes s'' s' := by
  induction h with
  | nil s => exact ⟨s, .nil _, .refl⟩
  | @cons s₀ s₁ s₂ p tr hp _ ih =>
      obtain ⟨s'', hw, hf⟩ := ih
      rw [observe_cons]
      cases he : toEvent p.1 p.2 with
      | none =>
          obtain ⟨s₃, hw', hf'⟩ := weak_prepend (flushes_of_tstep hp he) hw
          exact ⟨s₃, by simpa using hw', hf'.trans hf⟩
      | some e =>
          exact ⟨s'', .cons (Silmaril.Memory.TSO.Step.weak (step_of_tstep hp he)) hw, hf⟩

/-- Flushes are silent tagged runs. -/
theorem tagged_of_flushes {s s' : State Tid Loc Val} (h : Silmaril.Memory.TSO.Flushes s s') :
    ∃ tr, Execution TStep s tr s' ∧ observe tr = [] := by
  induction h with
  | refl => exact ⟨[], .nil _, rfl⟩
  | tail _ hf ih =>
      obtain ⟨tr, he, ho⟩ := ih
      obtain ⟨t, x, v, hs⟩ := flush_iff.mp hf
      exact ⟨tr ++ [(t, .write x v)], he.append (.cons hs (.nil _)),
        by rw [observe_append, ho]; rfl⟩

/-- **Lifting.** A fence-free run of the machine's weak steps is a run of tagged
actions with the same observable events. -/
theorem tagged_of_weak {s s' : State Tid Loc Val} {es : List (Event Tid Loc Val)}
    (h : Execution WeakStep s es s') (hf : ∀ t, Silmaril.Memory.Event.fence t ∉ es) :
    ∃ tr, Execution TStep s tr s' ∧ observe tr = es := by
  induction h with
  | nil s => exact ⟨[], .nil _, rfl⟩
  | @cons s₀ s₁ s₂ e es hw _ ih =>
      obtain ⟨tr, hx, ho⟩ := ih fun t ht => hf t (by simp [ht])
      obtain ⟨b, a, h₁, hs, h₂⟩ := hw
      obtain ⟨tr₁, hx₁, ho₁⟩ := tagged_of_flushes h₁
      obtain ⟨tr₂, hx₂, ho₂⟩ := tagged_of_flushes h₂
      obtain ⟨p, hp, hpe⟩ := tstep_of_step hs fun t he => hf t (by simp [he])
      refine ⟨tr₁ ++ p :: (tr₂ ++ tr), hx₁.append (.cons hp (hx₂.append hx)), ?_⟩
      simp [observe_append, observe_cons, ho₁, ho₂, ho, hpe]

/-! ## Per-thread buffers and shared reads -/

omit [DecidableEq Loc] in
theorem proj_cons_self (t : Tid) (a : Act Loc Val) (tr : List (Tid × Act Loc Val)) :
    proj t ((t, a) :: tr) = a :: proj t tr := by
  simp [proj]

omit [DecidableEq Loc] in
theorem proj_cons_ne {t t' : Tid} (h : t' ≠ t) (a : Act Loc Val) (tr : List (Tid × Act Loc Val)) :
    proj t' ((t, a) :: tr) = proj t' tr := by
  simp [proj, Ne.symm h]

theorem applyWrites_cons (m : Loc → Val) (a : Act Loc Val) (Λ : List (Act Loc Val)) :
    applyWrites m (a :: Λ) = applyWrites (nextMem m a) Λ := rfl

/-- **Characterisation of machine runs.** A tagged trace runs on the FIFO machine
exactly when each thread's actions are a run of its own buffer, every read that finds
nothing buffered returns the shared memory, and the final memory applies the global
writes in trace order. -/
theorem exec_iff {s s' : State Tid Loc Val} {tr : List (Tid × Act Loc Val)} :
    Execution TStep s tr s' ↔ (∀ t, BufRun (s.buffer t) (proj t tr) (s'.buffer t)) ∧
      ReadsShared s tr ∧ s'.memory = applyWrites s.memory (tr.map Prod.snd) := by
  induction tr generalizing s with
  | nil =>
      constructor
      · intro h; cases h; exact ⟨fun t => .nil _, trivial, rfl⟩
      · rintro ⟨hb, -, hm⟩
        have : s' = s := state_ext hm fun t => (bufRun_nil_iff.mp (hb t)).symm
        subst this
        exact .nil _
  | cons p tr ih =>
      obtain ⟨t, a⟩ := p
      constructor
      · intro h
        cases h with
        | cons hp hr =>
            obtain ⟨hb, hro, rfl⟩ := tstep_iff.mp hp
            obtain ⟨hbs, hrs, hm⟩ := ih.mp hr
            refine ⟨fun t' => ?_, ⟨hro, hrs⟩, by simpa [applyWrites_cons, tnext] using hm⟩
            by_cases h : t' = t
            · subst h
              rw [proj_cons_self]
              exact .cons hb (by simpa [tnext] using hbs t')
            · rw [proj_cons_ne h]
              simpa [tnext, h] using hbs t'
      · rintro ⟨hb, ⟨hro, hrs⟩, hm⟩
        have hbt := hb t
        rw [proj_cons_self] at hbt
        cases hbt with
        | cons hs hrest =>
            have hs' := bufStep_eq hs
            subst hs'
            have hp : TStep s (t, a) (tnext s (t, a)) := tstep_iff.mpr ⟨hs, hro, rfl⟩
            refine .cons hp (ih.mpr ⟨fun t' => ?_, hrs, by simpa [applyWrites_cons, tnext] using hm⟩)
            by_cases h : t' = t
            · subst h; simpa [tnext] using hrest
            · have := hb t'
              rw [proj_cons_ne h] at this
              simpa [tnext, h] using this

omit [DecidableEq Loc] in
theorem proj_tag_self (t : Tid) (Λ : List (Act Loc Val)) : proj t (tag t Λ) = Λ := by
  induction Λ with
  | nil => rfl
  | cons a Λ ih => simp only [tag, List.map_cons] at ih ⊢; rw [proj_cons_self, ih]

omit [DecidableEq Loc] in
theorem proj_tag_ne {t t' : Tid} (h : t' ≠ t) (Λ : List (Act Loc Val)) : proj t' (tag t Λ) = [] := by
  induction Λ with
  | nil => rfl
  | cons a Λ ih => simp only [tag, List.map_cons] at ih ⊢; rw [proj_cons_ne h, ih]

omit [DecidableEq Tid] [DecidableEq Loc] in
theorem map_snd_tag (t : Tid) (Λ : List (Act Loc Val)) : (tag t Λ).map Prod.snd = Λ := by
  simp [tag, Function.comp_def]

/-- One thread on the machine: its buffer runs, the other buffers stay, reads that find
nothing buffered see the memory, and the memory applies the thread's global writes. -/
theorem exec_tag_iff {s s' : State Tid Loc Val} {t : Tid} {Λ : List (Act Loc Val)} :
    Execution TStep s (tag t Λ) s' ↔ BufRun (s.buffer t) Λ (s'.buffer t) ∧
      (∀ t', t' ≠ t → s'.buffer t' = s.buffer t') ∧ ReadsShared s (tag t Λ) ∧
      s'.memory = applyWrites s.memory Λ := by
  rw [exec_iff, map_snd_tag]
  constructor
  · rintro ⟨hb, hr, hm⟩
    refine ⟨by simpa [proj_tag_self] using hb t, fun t' h => ?_, hr, hm⟩
    have := hb t'
    rw [proj_tag_ne h] at this
    exact (bufRun_nil_iff.mp this).symm
  · rintro ⟨hb, ho, hr, hm⟩
    refine ⟨fun t' => ?_, hr, hm⟩
    by_cases h : t' = t
    · subst h; simpa [proj_tag_self] using hb
    · rw [proj_tag_ne h, ho t' h]; exact .nil _

/-! ## Two threads and `Concurrent` -/

theorem mem_shuffles_cons_left {α : Type*} (a : α) {l xs ys : List α} (h : l ∈ shuffles xs ys) :
    a :: l ∈ shuffles (a :: xs) ys := by
  cases ys with
  | nil =>
      cases xs <;> simp_all [shuffles]
  | cons y ys =>
      rw [shuffles]
      exact List.mem_append_left _ (List.mem_map_of_mem h)

theorem mem_shuffles_cons_right {α : Type*} (a : α) {l xs ys : List α} (h : l ∈ shuffles xs ys) :
    a :: l ∈ shuffles xs (a :: ys) := by
  cases xs with
  | nil => simp_all [shuffles]
  | cons x xs =>
      rw [shuffles]
      exact List.mem_append_right _ (List.mem_map_of_mem h)

omit [DecidableEq Loc] in
theorem observe_tag_proj_cons_ne {t t' : Tid} (h : t' ≠ t) (a : Act Loc Val)
    (tr : List (Tid × Act Loc Val)) :
    observe (tag t' (proj t' ((t, a) :: tr))) = observe (tag t' (proj t' tr)) := by
  rw [proj_cons_ne h]

omit [DecidableEq Loc] in
/-- A two-thread trace interleaves the observable events of its two threads. -/
theorem observe_mem_shuffles {t₁ t₂ : Tid} (hne : t₁ ≠ t₂) {tr : List (Tid × Act Loc Val)}
    (ht : ∀ p ∈ tr, p.1 = t₁ ∨ p.1 = t₂) :
    observe tr ∈ shuffles (observe (tag t₁ (proj t₁ tr))) (observe (tag t₂ (proj t₂ tr))) := by
  induction tr with
  | nil => simp [observe, proj, tag, shuffles]
  | cons p tr ih =>
      obtain ⟨t, a⟩ := p
      have ih := ih fun q hq => ht q (by simp [hq])
      rcases ht (t, a) (by simp) with h | h <;> simp only at h <;> subst h
      · rw [proj_cons_self, proj_cons_ne (Ne.symm hne)]
        simp only [tag, List.map_cons] at ih ⊢
        rw [observe_cons, observe_cons]
        cases toEvent t a with
        | none => simpa using ih
        | some e => simpa using mem_shuffles_cons_left e ih
      · rw [proj_cons_self, proj_cons_ne hne]
        simp only [tag, List.map_cons] at ih ⊢
        rw [observe_cons, observe_cons]
        cases toEvent t a with
        | none => simpa using ih
        | some e => simpa using mem_shuffles_cons_right e ih

/-- A run of two threads' tagged actions is a `Concurrent` outcome of the machine. -/
theorem concurrent_of_tagged {t₁ t₂ : Tid} (hne : t₁ ≠ t₂) {s s' : State Tid Loc Val}
    {tr : List (Tid × Act Loc Val)} (h : Execution TStep s tr s')
    (ht : ∀ p ∈ tr, p.1 = t₁ ∨ p.1 = t₂) :
    Concurrent WeakStep s (observe (tag t₁ (proj t₁ tr))) (observe (tag t₂ (proj t₂ tr))) := by
  obtain ⟨s'', hw, -⟩ := weak_of_tagged h
  exact ⟨_, observe_mem_shuffles hne ht, s'', hw⟩

end Machine

end Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo
