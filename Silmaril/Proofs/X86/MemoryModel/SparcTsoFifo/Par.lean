module

public import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Bridge

/-!
# The fork/join clause on the FIFO machine: proofs

Every linearisation of a pomset of `P_T_L(c₁ ∥ c₂)` is the parent's flush of `L`
followed by an interleaving of linearisations of the two sides (`par_pt_lin`), so
`exec_forkJoin` applies to the `∥` denotation itself (`exec_par_pt`).
-/

@[expose] public section

namespace Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.X86.MemoryModel.Tso (State Execution)
open Silmaril.Memory (shuffles)

universe u

variable {Tid Loc Val : Type u}

/-- The thread-tagged form of a side-tagged interleaving. -/
def tagSides (t₁ t₂ : Tid) (τ : List (Act Loc Val ⊕ Act Loc Val)) : List (Tid × Act Loc Val) :=
  τ.map (Sum.elim (t₁, ·) (t₂, ·))

theorem tagSides_mem_shuffles (t₁ t₂ : Tid) (τ : List (Act Loc Val ⊕ Act Loc Val)) :
    tagSides t₁ t₂ τ ∈
      shuffles (tag t₁ (τ.filterMap Sum.getLeft?)) (tag t₂ (τ.filterMap Sum.getRight?)) := by
  induction τ with
  | nil => simp [tagSides, tag, shuffles]
  | cons x τ ih =>
      cases x with
      | inl a =>
          change (t₁, a) :: tagSides t₁ t₂ τ ∈ shuffles ((t₁, a) :: tag t₁
            (τ.filterMap Sum.getLeft?)) (tag t₂ (τ.filterMap Sum.getRight?))
          exact mem_shuffles_cons_left (t₁, a) ih
      | inr a =>
          change (t₂, a) :: tagSides t₁ t₂ τ ∈ shuffles (tag t₁ (τ.filterMap Sum.getLeft?))
            ((t₂, a) :: tag t₂ (τ.filterMap Sum.getRight?))
          exact mem_shuffles_cons_right (t₂, a) ih

theorem map_snd_tagSides (t₁ t₂ : Tid) (τ : List (Act Loc Val ⊕ Act Loc Val)) :
    (tagSides t₁ t₂ τ).map Prod.snd = τ.map (Sum.elim id id) := by
  induction τ with
  | nil => rfl
  | cons x τ ih => cases x <;> simp_all [tagSides]

variable [DecidableEq Loc]

/-- The shape of the linearisations of `P_T_L(c₁ ∥ c₂)`: the result buffer is empty, and a
linearisation is the flush of `L` followed by an interleaving of linearisations of
pomsets of the two sides, each run from and to the empty buffer. -/
theorem par_pt_lin {c₁ c₂ : Cmd Loc Val} {L L' : Buf Loc Val} {P : TPomset Loc Val}
    (hP : (P, L') ∈ (Cmd.par c₁ c₂).pt L) {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ) :
    L' = [] ∧ ∃ (P₁ P₂ : TPomset Loc Val) (τ : List (Act Loc Val ⊕ Act Loc Val)),
      (P₁, []) ∈ c₁.pt [] ∧ (P₂, []) ∈ c₂.pt [] ∧
      Λ = flushActs L ++ τ.map (Sum.elim id id) ∧
      P₁.IsLinearization (τ.filterMap Sum.getLeft?) ∧
      P₂.IsLinearization (τ.filterMap Sum.getRight?) := by
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, h₃, rfl⟩ := mem_flushAroundCmd.mp hP
  obtain ⟨P₁, P₂, h₁, h₂, he⟩ := hQ
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h₃.symm
  obtain ⟨Λ', rfl, hΛ'⟩ := lin_flush3 hΛ
  obtain ⟨Λ₂, Λ'', rfl, hΛ₂, hΛ''⟩ := hΛ'.split_seq
  obtain ⟨τ, rfl, hl, hr⟩ := hΛ''.split_par
  refine ⟨rfl, P₁, P₂, τ, h₁, h₂, ?_, hl, hr⟩
  rw [lin_bufPomset hΛ₂]
  simp [flushActs]

/-- Conversely to `par_pt_lin`: for pomsets of the two sides run from and to the empty
buffer, the flush of `L` followed by any interleaving of their linearisations linearises a
pomset of `P_T_L(c₁ ∥ c₂)` (with result buffer `[]`). -/
theorem par_pt_of_interleave {c₁ c₂ : Cmd Loc Val} {P₁ P₂ : TPomset Loc Val}
    (h₁ : (P₁, []) ∈ c₁.pt []) (h₂ : (P₂, []) ∈ c₂.pt []) (L : Buf Loc Val)
    (τ : List (Act Loc Val ⊕ Act Loc Val)) (hl : P₁.IsLinearization (τ.filterMap Sum.getLeft?))
    (hr : P₂.IsLinearization (τ.filterMap Sum.getRight?)) :
    ∃ P : TPomset Loc Val, (P, []) ∈ (Cmd.par c₁ c₂).pt L ∧
      P.IsLinearization (flushActs L ++ τ.map (Sum.elim id id)) := by
  refine ⟨seq (seq (Buf.pomset []) (seq (Buf.pomset L) (par P₁ P₂))) (Buf.pomset []),
    mem_flushAroundCmd.mpr ⟨[], L, _, [], [], rfl, ⟨P₁, P₂, h₁, h₂, rfl⟩, rfl, rfl⟩, ?_⟩
  have := (((lin_bufPomset_self ([] : Buf Loc Val)).seq_append ((lin_bufPomset_self L).seq_append
    (IsLinearization.par_of_split τ hl hr))).seq_append (lin_bufPomset_self ([] : Buf Loc Val)))
  simpa using this

variable [DecidableEq Tid]

/-- **Fork/join on the machine, for the `∥` denotation.** For a pomset of
`P_T_L(c₁ ∥ c₂)` with sides without `∥`, every linearisation `Λ` is, with the parent's
flush on thread `t` and the sides on fresh threads `t₁ ≠ t₂`, a machine run from any state
whose `t` buffer is `L` and whose `t₁`, `t₂` buffers are empty, under the shared-read
hypothesis; it ends with all three buffers empty and the memory after `Λ`'s global
writes. -/
theorem exec_par_pt {c₁ c₂ : Cmd Loc Val} (h₁ : SingleThread c₁) (h₂ : SingleThread c₂)
    {L L' : Buf Loc Val} {P : TPomset Loc Val} (hP : (P, L') ∈ (Cmd.par c₁ c₂).pt L)
    {Λ : List (Act Loc Val)} (hΛ : P.IsLinearization Λ) {t t₁ t₂ : Tid} (h₁₀ : t₁ ≠ t)
    (h₂₀ : t₂ ≠ t) (h₁₂ : t₁ ≠ t₂) {s : State Tid Loc Val} (hs : s.buffer t = L)
    (hs₁ : s.buffer t₁ = []) (hs₂ : s.buffer t₂ = []) :
    L' = [] ∧ ∃ tr : List (Tid × Act Loc Val), tr.map Prod.snd = Λ ∧
      (∀ p ∈ tr, p.1 = t ∨ p.1 = t₁ ∨ p.1 = t₂) ∧
      (ReadsShared s tr →
        Execution TStep s tr ⟨applyWrites s.memory Λ, Function.update s.buffer t []⟩) := by
  obtain ⟨hL', P₁, P₂, τ, hP₁, hP₂, rfl, hl, hr⟩ := par_pt_lin hP hΛ
  subst hs
  refine ⟨hL', tag t (flushActs (s.buffer t)) ++ tagSides t₁ t₂ τ, ?_, ?_, fun hrs => ?_⟩
  · simp [map_snd_tag, map_snd_tagSides]
  · intro p hp
    rcases List.mem_append.mp hp with hp | hp
    · obtain ⟨a, -, rfl⟩ := List.mem_map.mp hp
      exact Or.inl rfl
    · obtain ⟨x, -, rfl⟩ := List.mem_map.mp hp
      cases x
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
  · have h := exec_forkJoin h₁ h₂ hP₁ hP₂ hl hr h₁₀ h₂₀ h₁₂ hs₁ hs₂
      (tagSides_mem_shuffles t₁ t₂ τ) hrs
    rwa [map_snd_tagSides] at h

end Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo
