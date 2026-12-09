module

public import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Machine
public import Silmaril.Semantics.SparcTso.Buffered.Thms
public import Mathlib.Data.Fintype.Card
public import Mathlib.Order.Interval.Finset.Fin

/-!
# Buffered denotations as buffer runs: proofs

Every linearisation of every pomset of `P_T` (`Cmd.pt`) of a command without `∥` is a
run of one FIFO buffer (`BufSound`). Expressions are handled in full, including the
fork/join clause of binary operators: both sides run from an empty buffer and contain
only reads and `δ`, so every interleaving is a run of the empty buffer. The infinite
unrolling of `while` has no linearisation.
-/

@[expose] public section

namespace Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.X86.MemoryModel.SparcTsoFifo
open Silmaril.X86.MemoryModel.Tso (State Execution)
open Silmaril.Memory (shuffles)

universe u

variable {Loc Val : Type u}

theorem lin_bufPomset {L : Buf Loc Val} {Λ : List (Act Loc Val)}
    (h : (Buf.pomset L).IsLinearization Λ) : Λ = flushActs L :=
  IsLinearization.eq_of_ofList h

theorem lin_bufPomset_self (L : Buf Loc Val) : (Buf.pomset L).IsLinearization (flushActs L) :=
  isLinearization_ofList _

theorem lin_flush3 {L₁ L₄ : Buf Loc Val} {Q : TPomset Loc Val} {Λ : List (Act Loc Val)}
    (h : (seq (seq (Buf.pomset L₁) Q) (Buf.pomset L₄)).IsLinearization Λ) :
    ∃ Λ', Λ = flushActs L₁ ++ Λ' ++ flushActs L₄ ∧ Q.IsLinearization Λ' := by
  obtain ⟨Λ₁, Λ₄, rfl, h₁, h₄⟩ := IsLinearization.split_seq h
  obtain ⟨Λ₀, Λ', rfl, h₀, h'⟩ := IsLinearization.split_seq h₁
  rw [lin_bufPomset h₀, lin_bufPomset h₄]
  exact ⟨Λ', rfl, h'⟩

/-! ## Events of expressions evaluated from the empty buffer -/

/-- Every event is a read or `δ`. -/
def AllReadOrSkip (P : TPomset Loc Val) : Prop := ∀ e, IsReadOrSkip (P.label e)

theorem allReadOrSkip_seq {P Q : TPomset Loc Val} (hP : AllReadOrSkip P)
    (hQ : AllReadOrSkip Q) : AllReadOrSkip (seq P Q) := fun e => by
  rcases seq_label_cases e with ⟨a, h⟩ | ⟨b, h⟩ <;> rw [h]
  · exact hP a
  · exact hQ b

theorem allReadOrSkip_par {P Q : TPomset Loc Val} (hP : AllReadOrSkip P)
    (hQ : AllReadOrSkip Q) : AllReadOrSkip (par P Q) := fun e => by
  rcases par_label_cases e with ⟨a, h⟩ | ⟨b, h⟩ <;> rw [h]
  · exact hP a
  · exact hQ b

theorem allReadOrSkip_pomset_nil : AllReadOrSkip (Buf.pomset ([] : Buf Loc Val)) :=
  fun e => e.elim0

theorem bufRun_of_allReadOrSkip [DecidableEq Loc] {P : TPomset Loc Val}
    {Λ : List (Act Loc Val)} (hP : AllReadOrSkip P) (hΛ : P.IsLinearization Λ) :
    BufRun [] Λ [] :=
  bufRun_readOrSkip fun a ha => by
    obtain ⟨e, rfl⟩ := IsLinearization.exists_label hΛ ha
    exact hP e

variable [DecidableEq Loc]

omit [DecidableEq Loc] in
theorem flushAround_nil {A : Type*} {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)}
    (h : ∀ P a L', (P, a, L') ∈ pb [] → L' = [] ∧ AllReadOrSkip P) :
    ∀ P a L', (P, a, L') ∈ flushAround pb [] → L' = [] ∧ AllReadOrSkip P := by
  intro P a L' hP
  obtain ⟨L₁, L₂, Q, L₃, L₄, hL, hQ, h₃, rfl⟩ := mem_flushAround.mp hP
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hL.symm
  obtain ⟨rfl, hQ'⟩ := h _ _ _ hQ
  obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp h₃.symm
  exact ⟨rfl, allReadOrSkip_seq (allReadOrSkip_seq allReadOrSkip_pomset_nil hQ')
    allReadOrSkip_pomset_nil⟩

omit [DecidableEq Loc] in
theorem forkJoin_nil {A B C : Type*} {op : A → B → C}
    {S₁ : Set (TPomset Loc Val × A × Buf Loc Val)} {S₂ : Set (TPomset Loc Val × B × Buf Loc Val)}
    (h₁ : ∀ P a, (P, a, []) ∈ S₁ → AllReadOrSkip P)
    (h₂ : ∀ P b, (P, b, []) ∈ S₂ → AllReadOrSkip P) :
    ∀ P c L', (P, c, L') ∈ forkJoin op S₁ S₂ [] → L' = [] ∧ AllReadOrSkip P := by
  rintro P c L' ⟨P₁, a, P₂, b, hP₁, hP₂, he⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  exact ⟨rfl, allReadOrSkip_seq allReadOrSkip_pomset_nil
    (allReadOrSkip_par (h₁ _ _ hP₁) (h₂ _ _ hP₂))⟩

theorem vexp_pb_nil (e : VExp Loc Val) :
    ∀ P v L', (P, v, L') ∈ e.pb [] → L' = [] ∧ AllReadOrSkip P := by
  induction e with
  | val v =>
      rintro P w L' h
      simp only [VExp.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨rfl, fun _ => trivial⟩
  | var x =>
      rintro P w L' ⟨u, -, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨rfl, fun _ => trivial⟩
  | bin op e₁ e₂ ih₁ ih₂ =>
      exact forkJoin_nil (fun P a h => (flushAround_nil ih₁ P a [] h).2)
        (fun P a h => (flushAround_nil ih₂ P a [] h).2)

theorem bexp_pb_nil (b : BExp Loc Val) :
    ∀ P t L', (P, t, L') ∈ b.pb [] → L' = [] ∧ AllReadOrSkip P := by
  induction b with
  | lit t =>
      rintro P w L' h
      simp only [BExp.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      exact ⟨rfl, fun _ => trivial⟩
  | not b ih =>
      rintro P w L' ⟨P', t', L'', h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact ih _ _ _ h
  | rel r e₁ e₂ =>
      exact forkJoin_nil (fun P a h => (flushAround_nil (vexp_pb_nil e₁) P a [] h).2)
        (fun P a h => (flushAround_nil (vexp_pb_nil e₂) P a [] h).2)
  | conn op b₁ b₂ ih₁ ih₂ =>
      exact forkJoin_nil (fun P a h => (flushAround_nil ih₁ P a [] h).2)
        (fun P a h => (flushAround_nil ih₂ P a [] h).2)

/-! ## Soundness of the clauses -/

theorem bufSoundE_flushAround {A : Type*} {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)}
    (h : BufSoundE pb) : BufSoundE (flushAround pb) := by
  intro L P a L' Λ hP hΛ
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAround.mp hP
  obtain ⟨Λ', rfl, hΛ'⟩ := lin_flush3 hΛ
  exact ((bufRun_flush L₁ L₂).append (h _ _ _ _ _ hQ hΛ')).append (bufRun_flush L₄ L')

theorem bufSound_flushAroundCmd {pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (h : BufSound pb) : BufSound (flushAroundCmd pb) := by
  intro L P L' Λ hP hΛ
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAroundCmd.mp hP
  obtain ⟨Λ', rfl, hΛ'⟩ := lin_flush3 hΛ
  exact ((bufRun_flush L₁ L₂).append (h _ _ _ _ hQ hΛ')).append (bufRun_flush L₄ L')

theorem bufSound_bind {L : Buf Loc Val} {S : Set (TPomset Loc Val × Buf Loc Val)}
    {T : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (hS : ∀ P L' Λ, (P, L') ∈ S → P.IsLinearization Λ → BufRun L Λ L') (hT : BufSound T) :
    ∀ P L' Λ, (P, L') ∈ bind S T → P.IsLinearization Λ → BufRun L Λ L' := by
  rintro P L' Λ ⟨P₁, a, P₂, b, h₁, h₂, he⟩ hΛ
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨Λ₁, Λ₂, rfl, hΛ₁, hΛ₂⟩ := IsLinearization.split_seq hΛ
  exact (hS _ _ _ h₁ hΛ₁).append (hT _ _ _ _ h₂ hΛ₂)

theorem bufSoundE_forkJoin {A B C : Type*} {op : A → B → C}
    {S₁ : Set (TPomset Loc Val × A × Buf Loc Val)} {S₂ : Set (TPomset Loc Val × B × Buf Loc Val)}
    (h₁ : ∀ P a, (P, a, []) ∈ S₁ → AllReadOrSkip P)
    (h₂ : ∀ P b, (P, b, []) ∈ S₂ → AllReadOrSkip P) :
    BufSoundE (forkJoin op S₁ S₂) := by
  rintro L P c L' Λ ⟨P₁, a, P₂, b, hP₁, hP₂, he⟩ hΛ
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  obtain ⟨Λ₁, Λ₂, rfl, hΛ₁, hΛ₂⟩ := IsLinearization.split_seq hΛ
  rw [lin_bufPomset hΛ₁]
  exact (by simpa using bufRun_flush L [] : BufRun L (flushActs L) []).append
    (bufRun_of_allReadOrSkip (allReadOrSkip_par (h₁ _ _ hP₁) (h₂ _ _ hP₂)) hΛ₂)

theorem vexp_pb_sound (e : VExp Loc Val) : BufSoundE e.pb := by
  cases e with
  | val v =>
      rintro L P w L' Λ h hΛ
      simp only [VExp.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rw [IsLinearization.eq_of_single hΛ]
      exact .cons (.skip _) (.nil _)
  | var x =>
      rintro L P w L' Λ ⟨u, hu, h⟩ hΛ
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      rw [IsLinearization.eq_of_single hΛ]
      exact .cons (.read _ _ _ hu) (.nil _)
  | bin op e₁ e₂ =>
      exact bufSoundE_forkJoin (fun P a h => (flushAround_nil (vexp_pb_nil e₁) P a [] h).2)
        (fun P a h => (flushAround_nil (vexp_pb_nil e₂) P a [] h).2)

theorem vexp_pt_sound (e : VExp Loc Val) : BufSoundE e.pt :=
  bufSoundE_flushAround (vexp_pb_sound e)

theorem bexp_pb_sound (b : BExp Loc Val) : BufSoundE b.pb := by
  induction b with
  | lit t =>
      rintro L P w L' Λ h hΛ
      simp only [BExp.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -, rfl⟩ := h
      rw [IsLinearization.eq_of_single hΛ]
      exact .cons (.skip _) (.nil _)
  | not b ih =>
      rintro L P w L' Λ ⟨P', t', L'', h, he⟩ hΛ
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, rfl⟩ := he
      exact ih _ _ _ _ _ h hΛ
  | rel r e₁ e₂ =>
      exact bufSoundE_forkJoin (fun P a h => (flushAround_nil (vexp_pb_nil e₁) P a [] h).2)
        (fun P a h => (flushAround_nil (vexp_pb_nil e₂) P a [] h).2)
  | conn op b₁ b₂ =>
      exact bufSoundE_forkJoin (fun P a h => (flushAround_nil (bexp_pb_nil b₁) P a [] h).2)
        (fun P a h => (flushAround_nil (bexp_pb_nil b₂) P a [] h).2)

theorem bexp_ptAt_sound (b : BExp Loc Val) (t : Bool) : BufSound (b.ptAt t) :=
  fun L P L' Λ h hΛ => bufSoundE_flushAround (bexp_pb_sound b) L P t L' Λ h hΛ

/-! ## Nonempty conditions and the infinite unrolling -/

omit [DecidableEq Loc] in
theorem seq_nonempty_left {P Q : TPomset Loc Val} (h : Nonempty P.E) : Nonempty (seq P Q).E :=
  let ⟨a⟩ := h; ⟨⟨.inl a, Or.inl rfl⟩⟩

omit [DecidableEq Loc] in
theorem seq_nonempty_right {P Q : TPomset Loc Val} (hP : Finite P.E) (h : Nonempty Q.E) :
    Nonempty (seq P Q).E :=
  let ⟨b⟩ := h; ⟨⟨.inr b, Or.inr hP⟩⟩

omit [DecidableEq Loc] in
theorem flushAround_nonempty {A : Type*}
    {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)}
    (h : ∀ L P a L', (P, a, L') ∈ pb L → Nonempty P.E) :
    ∀ L P a L', (P, a, L') ∈ flushAround pb L → Nonempty P.E := by
  intro L P a L' hP
  obtain ⟨L₁, L₂, Q, L₃, L₄, rfl, hQ, rfl, rfl⟩ := mem_flushAround.mp hP
  exact seq_nonempty_left (seq_nonempty_right (inferInstanceAs (Finite (Fin _))) (h _ _ _ _ hQ))

omit [DecidableEq Loc] in
theorem forkJoin_nonempty {A B C : Type*} {op : A → B → C}
    {S₁ : Set (TPomset Loc Val × A × Buf Loc Val)} {S₂ : Set (TPomset Loc Val × B × Buf Loc Val)}
    (h₁ : ∀ P a, (P, a, []) ∈ S₁ → Nonempty P.E) :
    ∀ L P c L', (P, c, L') ∈ forkJoin op S₁ S₂ L → Nonempty P.E := by
  rintro L P c L' ⟨P₁, a, P₂, b, hP₁, -, he⟩
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -, rfl⟩ := he
  obtain ⟨x⟩ := h₁ _ _ hP₁
  exact seq_nonempty_right (inferInstanceAs (Finite (Fin _))) ⟨.inl x⟩

theorem vexp_pb_nonempty (e : VExp Loc Val) :
    ∀ L P v L', (P, v, L') ∈ e.pb L → Nonempty P.E := by
  induction e with
  | val v =>
      rintro L P w L' h
      simp only [VExp.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨PUnit.unit⟩
  | var x =>
      rintro L P w L' ⟨u, -, h⟩
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨PUnit.unit⟩
  | bin op e₁ e₂ ih₁ _ =>
      exact forkJoin_nonempty fun P a h => flushAround_nonempty ih₁ [] P a [] h

theorem bexp_pb_nonempty (b : BExp Loc Val) :
    ∀ L P t L', (P, t, L') ∈ b.pb L → Nonempty P.E := by
  induction b with
  | lit t =>
      rintro L P w L' h
      simp only [BExp.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, -, -⟩ := h
      exact ⟨PUnit.unit⟩
  | not b ih =>
      rintro L P w L' ⟨P', t', L'', h, he⟩
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, -, -⟩ := he
      exact ih _ _ _ _ h
  | rel r e₁ e₂ =>
      exact forkJoin_nonempty fun P a h => flushAround_nonempty (vexp_pb_nonempty e₁) [] P a [] h
  | conn op b₁ b₂ ih₁ _ =>
      exact forkJoin_nonempty fun P a h => flushAround_nonempty ih₁ [] P a [] h

omit [DecidableEq Loc] in
/-- An ω-fold sequential composition of nonempty pomsets is infinite. -/
theorem omegaSeq_infinite {Q : ℕ → TPomset Loc Val} (hQ : ∀ n, Nonempty (Q n).E) :
    ¬ Finite (omegaSeq Q).E := by
  intro hfin
  have hall : ∀ n, Finite (Q n).E := by
    intro n
    induction n using Nat.strong_induction_on with
    | _ n ih =>
        exact @Finite.of_injective _ _ hfin
          (fun a : (Q n).E => (⟨⟨n, a⟩, fun m hm => ih m hm⟩ : (omegaSeq Q).E))
          fun a b h => eq_of_heq (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).2
  have pick : ∀ n, (Q n).E := fun n => Classical.choice (hQ n)
  have : Finite ℕ := @Finite.of_injective _ _ hfin
    (fun n => (⟨⟨n, pick n⟩, fun m _ => hall m⟩ : (omegaSeq Q).E))
    fun a b h => (Sigma.mk.inj_iff.mp (congrArg Subtype.val h)).1
  exact not_finite ℕ

/-- The infinite unrolling `I^ω` of a loop has no linearisation. -/
theorem unrollOmegaTso_not_lin (b : BExp Loc Val)
    (C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)) {L L' : Buf Loc Val}
    {P : TPomset Loc Val} (h : (P, L') ∈ unrollOmegaTso b C L) (Λ : List (Act Loc Val)) :
    ¬ P.IsLinearization Λ := by
  obtain ⟨Ls, Ls', B, K, -, hB, -, he⟩ := h
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, -⟩ := he
  refine not_isLinearization_of_infinite (omegaSeq_infinite fun n => seq_nonempty_left ?_) Λ
  exact flushAround_nonempty (bexp_pb_nonempty b) _ _ true _ (hB n)

/-! ## Commands without fork/join -/

theorem unrollTso_sound (b : BExp Loc Val) {C : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    (hC : BufSound C) (n : ℕ) : BufSound (unrollTso b C n) := by
  induction n with
  | zero => exact bexp_ptAt_sound b false
  | succ n ih =>
      intro L P L' Λ h hΛ
      exact bufSound_bind (bufSound_bind (fun P L' Λ h hΛ => bexp_ptAt_sound b true L P L' Λ h hΛ)
        hC) ih P L' Λ h hΛ

theorem cmd_pb_sound (c : Cmd Loc Val) (hc : SingleThread c) : BufSound c.pb := by
  induction c with
  | skip =>
      intro L P L' Λ h hΛ
      simp only [Cmd.pb, Set.mem_singleton_iff, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      rw [IsLinearization.eq_of_single hΛ]
      exact .cons (.skip _) (.nil _)
  | assign x e =>
      rintro L P L' Λ ⟨P₀, v, L₀, h₀, he⟩ hΛ
      simp only [Prod.mk.injEq] at he
      obtain ⟨rfl, rfl⟩ := he
      obtain ⟨Λ₁, Λ₂, rfl, hΛ₁, hΛ₂⟩ := IsLinearization.split_seq hΛ
      rw [IsLinearization.eq_of_single hΛ₂]
      exact (vexp_pt_sound e _ _ _ _ _ h₀ hΛ₁).append (.cons (.bufWrite _ _ _) (.nil _))
  | seq c₁ c₂ ih₁ ih₂ =>
      intro L P L' Λ h hΛ
      exact bufSound_bind (fun P L' Λ h hΛ =>
        bufSound_flushAroundCmd (ih₁ hc.1) L P L' Λ h hΛ)
        (bufSound_flushAroundCmd (ih₂ hc.2)) P L' Λ h hΛ
  | par c₁ c₂ => exact hc.elim
  | ite b c₁ c₂ ih₁ ih₂ =>
      intro L P L' Λ h hΛ
      rcases h with h | h
      · exact bufSound_bind (fun P L' Λ h hΛ => bexp_ptAt_sound b true L P L' Λ h hΛ)
          (bufSound_flushAroundCmd (ih₁ hc.1)) P L' Λ h hΛ
      · exact bufSound_bind (fun P L' Λ h hΛ => bexp_ptAt_sound b false L P L' Λ h hΛ)
          (bufSound_flushAroundCmd (ih₂ hc.2)) P L' Λ h hΛ
  | whileDo b c ih =>
      intro L P L' Λ h hΛ
      rcases h with h | h
      · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp h
        exact unrollTso_sound b (bufSound_flushAroundCmd (ih hc)) n L P L' Λ hn hΛ
      · exact (unrollOmegaTso_not_lin b _ h Λ hΛ).elim

theorem cmd_pt_sound (c : Cmd Loc Val) (hc : SingleThread c) : BufSound c.pt :=
  bufSound_flushAroundCmd (cmd_pb_sound c hc)

/-! ## Fork and join -/

theorem filterMap_of_mem_shuffles {α β : Type*} (g : α → Option β) :
    ∀ {xs ys tr : List α}, tr ∈ shuffles xs ys → (∀ y ∈ ys, g y = none) →
      tr.filterMap g = xs.filterMap g
  | [], ys, tr, h, hy => by
      have : tr = ys := by simpa [shuffles] using h
      subst this
      simp [List.filterMap_eq_nil_iff.mpr hy]
  | x :: xs, [], tr, h, _ => by
      have : tr = x :: xs := by simpa [shuffles] using h
      rw [this]
  | x :: xs, y :: ys, tr, h, hy => by
      rw [shuffles] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨tr', h', rfl⟩ := List.mem_map.mp h
        rw [List.filterMap_cons, List.filterMap_cons,
          filterMap_of_mem_shuffles g h' hy]
      · obtain ⟨tr', h', rfl⟩ := List.mem_map.mp h
        rw [List.filterMap_cons, hy y (by simp)]
        exact filterMap_of_mem_shuffles g h' fun z hz => hy z (by simp [hz])
  termination_by xs ys => xs.length + ys.length

theorem mem_shuffles_comm {α : Type*} :
    ∀ {xs ys tr : List α}, tr ∈ shuffles xs ys → tr ∈ shuffles ys xs
  | [], ys, tr, h => by
      cases ys <;> simp_all [shuffles]
  | x :: xs, [], tr, h => by simp_all [shuffles]
  | x :: xs, y :: ys, tr, h => by
      rw [shuffles] at h
      rw [shuffles]
      rcases List.mem_append.mp h with h | h
      · obtain ⟨tr', h', rfl⟩ := List.mem_map.mp h
        exact List.mem_append_right _ (List.mem_map_of_mem (mem_shuffles_comm h'))
      · obtain ⟨tr', h', rfl⟩ := List.mem_map.mp h
        exact List.mem_append_left _ (List.mem_map_of_mem (mem_shuffles_comm h'))
  termination_by xs ys => xs.length + ys.length

theorem mem_of_mem_shuffles {α : Type*} :
    ∀ {xs ys tr : List α}, tr ∈ shuffles xs ys → ∀ a ∈ tr, a ∈ xs ∨ a ∈ ys
  | [], ys, tr, h, a, ha => by
      have : tr = ys := by simpa [shuffles] using h
      subst this; exact Or.inr ha
  | x :: xs, [], tr, h, a, ha => by
      have : tr = x :: xs := by simpa [shuffles] using h
      subst this; exact Or.inl ha
  | x :: xs, y :: ys, tr, h, a, ha => by
      rw [shuffles] at h
      rcases List.mem_append.mp h with h | h
      · obtain ⟨tr', h', rfl⟩ := List.mem_map.mp h
        rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · rcases mem_of_mem_shuffles h' a ha with h | h <;> simp [h]
      · obtain ⟨tr', h', rfl⟩ := List.mem_map.mp h
        rcases List.mem_cons.mp ha with rfl | ha
        · simp
        · rcases mem_of_mem_shuffles h' a ha with h | h <;> simp [h]
  termination_by xs ys => xs.length + ys.length

end Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo
