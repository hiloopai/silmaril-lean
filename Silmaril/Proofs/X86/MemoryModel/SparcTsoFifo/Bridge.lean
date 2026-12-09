module

public import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Denotation

/-!
# Buffered denotations on the FIFO machine: proofs

The single-thread and fork/join execution theorems of
`Silmaril.X86.MemoryModel.SparcTsoFifo.Thms`.
-/

@[expose] public section

namespace Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.X86.MemoryModel.Tso (State Execution WeakStep)
open Silmaril.Memory (shuffles)

universe u

variable {Tid Loc Val : Type u} [DecidableEq Tid] [DecidableEq Loc]

theorem exec_of_bufRun {L L' : Buf Loc Val} {Λ : List (Act Loc Val)} (hb : BufRun L Λ L')
    {s : State Tid Loc Val} {t : Tid} (hs : s.buffer t = L) (hr : ReadsShared s (tag t Λ)) :
    Execution TStep s (tag t Λ) ⟨applyWrites s.memory Λ, Function.update s.buffer t L'⟩ :=
  exec_tag_iff.mpr ⟨by simpa [hs] using hb, fun t' h => by simp [h], hr, rfl⟩

theorem exists_exec_iff_of_bufRun {L L' : Buf Loc Val} {Λ : List (Act Loc Val)}
    (hb : BufRun L Λ L') {s : State Tid Loc Val} {t : Tid} (hs : s.buffer t = L) :
    (∃ s', Execution TStep s (tag t Λ) s') ↔ ReadsShared s (tag t Λ) :=
  ⟨fun ⟨_, h⟩ => (exec_tag_iff.mp h).2.2.1, fun hr => ⟨_, exec_of_bufRun hb hs hr⟩⟩

theorem exec_of_vexp_pt (e : VExp Loc Val) {L L' : Buf Loc Val} {P : TPomset Loc Val} {v : Val}
    (hP : (P, v, L') ∈ e.pt L) {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ)
    {s : State Tid Loc Val} {t : Tid} (hs : s.buffer t = L) (hr : ReadsShared s (tag t Λ)) :
    Execution TStep s (tag t Λ) ⟨applyWrites s.memory Λ, Function.update s.buffer t L'⟩ :=
  exec_of_bufRun (vexp_pt_sound e L P v L' Λ hP hΛ) hs hr

theorem exec_of_pt {c : Cmd Loc Val} (hc : SingleThread c) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (hP : (P, L') ∈ c.pt L) {Λ : List (Act Loc Val)}
    (hΛ : P.IsLinearization Λ) {s : State Tid Loc Val} {t : Tid} (hs : s.buffer t = L)
    (hr : ReadsShared s (tag t Λ)) :
    Execution TStep s (tag t Λ) ⟨applyWrites s.memory Λ, Function.update s.buffer t L'⟩ :=
  exec_of_bufRun (cmd_pt_sound c hc L P L' Λ hP hΛ) hs hr

theorem exists_exec_of_pt_iff {c : Cmd Loc Val} (hc : SingleThread c) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (hP : (P, L') ∈ c.pt L) {Λ : List (Act Loc Val)}
    (hΛ : P.IsLinearization Λ) {s : State Tid Loc Val} {t : Tid} (hs : s.buffer t = L) :
    (∃ s', Execution TStep s (tag t Λ) s') ↔ ReadsShared s (tag t Λ) :=
  exists_exec_iff_of_bufRun (cmd_pt_sound c hc L P L' Λ hP hΛ) hs

theorem weak_of_pt {c : Cmd Loc Val} (hc : SingleThread c) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (hP : (P, L') ∈ c.pt L) {Λ : List (Act Loc Val)}
    (hΛ : P.IsLinearization Λ) {s : State Tid Loc Val} {t : Tid} (hs : s.buffer t = L)
    (hr : ReadsShared s (tag t Λ)) :
    ∃ s'', Execution WeakStep s (observe (tag t Λ)) s'' ∧
      Silmaril.Memory.TSO.Flushes s'' ⟨applyWrites s.memory Λ, Function.update s.buffer t L'⟩ :=
  weak_of_tagged (exec_of_pt hc hP hΛ hs hr)

theorem ptso_fifo {c : Cmd Loc Val} (hc : SingleThread c) {P : TPomset Loc Val}
    (hP : P ∈ c.ptso) {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ) :
    BufRun [] Λ [] ∧ bufferedWrites Λ = globalWrites Λ := by
  have h := cmd_pt_sound c hc [] P [] Λ hP hΛ
  exact ⟨h, by simpa using bufRun_fifo h⟩

omit [DecidableEq Loc] in
theorem proj_append (u : Tid) (xs ys : List (Tid × Act Loc Val)) :
    proj u (xs ++ ys) = proj u xs ++ proj u ys := by
  simp [proj, List.filterMap_append]

omit [DecidableEq Loc] in
theorem proj_shuffle_left {t₁ t₂ u : Tid} (hu : u ≠ t₂) {Λ₁ Λ₂ : List (Act Loc Val)}
    {tr : List (Tid × Act Loc Val)} (htr : tr ∈ shuffles (tag t₁ Λ₁) (tag t₂ Λ₂)) :
    proj u tr = proj u (tag t₁ Λ₁) :=
  filterMap_of_mem_shuffles _ htr fun y hy => by
    obtain ⟨a, -, rfl⟩ := List.mem_map.mp hy
    simp [Ne.symm hu]

omit [DecidableEq Loc] in
theorem proj_shuffle_right {t₁ t₂ u : Tid} (hu : u ≠ t₁) {Λ₁ Λ₂ : List (Act Loc Val)}
    {tr : List (Tid × Act Loc Val)} (htr : tr ∈ shuffles (tag t₁ Λ₁) (tag t₂ Λ₂)) :
    proj u tr = proj u (tag t₂ Λ₂) :=
  proj_shuffle_left hu (mem_shuffles_comm htr)

theorem exec_forkJoin {c₁ c₂ : Cmd Loc Val} (h₁ : SingleThread c₁) (h₂ : SingleThread c₂)
    {P₁ P₂ : TPomset Loc Val} (hP₁ : (P₁, []) ∈ c₁.pt []) (hP₂ : (P₂, []) ∈ c₂.pt [])
    {Λ₁ Λ₂ : List (Act Loc Val)} (hΛ₁ : P₁.IsLinearization Λ₁) (hΛ₂ : P₂.IsLinearization Λ₂)
    {t t₁ t₂ : Tid} (h₁₀ : t₁ ≠ t) (h₂₀ : t₂ ≠ t) (h₁₂ : t₁ ≠ t₂) {s : State Tid Loc Val}
    (hs₁ : s.buffer t₁ = []) (hs₂ : s.buffer t₂ = []) {tr : List (Tid × Act Loc Val)}
    (htr : tr ∈ shuffles (tag t₁ Λ₁) (tag t₂ Λ₂))
    (hr : ReadsShared s (tag t (flushActs (s.buffer t)) ++ tr)) :
    Execution TStep s (tag t (flushActs (s.buffer t)) ++ tr)
      ⟨applyWrites s.memory (flushActs (s.buffer t) ++ tr.map Prod.snd),
        Function.update s.buffer t []⟩ := by
  refine exec_iff.mpr ⟨fun u => ?_, hr, by simp [map_snd_tag]⟩
  rw [proj_append]
  by_cases hu : u = t
  · subst hu
    rw [proj_tag_self, proj_shuffle_left (Ne.symm h₂₀) htr, proj_tag_ne (Ne.symm h₁₀)]
    simpa using bufRun_flush (s.buffer u) []
  · rw [proj_tag_ne hu]
    simp only [List.nil_append, Function.update_of_ne hu]
    by_cases hu₁ : u = t₁
    · subst hu₁
      rw [proj_shuffle_left h₁₂ htr, proj_tag_self, hs₁]
      exact cmd_pt_sound c₁ h₁ [] P₁ [] Λ₁ hP₁ hΛ₁
    · rw [proj_shuffle_right hu₁ htr]
      by_cases hu₂ : u = t₂
      · subst hu₂
        rw [proj_tag_self, hs₂]
        exact cmd_pt_sound c₂ h₂ [] P₂ [] Λ₂ hP₂ hΛ₂
      · rw [proj_tag_ne hu₂]
        exact .nil _

end Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo
