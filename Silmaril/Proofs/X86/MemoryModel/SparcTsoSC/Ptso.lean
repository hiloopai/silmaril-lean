module

public import Silmaril.X86.MemoryModel.SparcTsoSC.Ptso.Defs
public import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.ProgramOrder
public import Silmaril.Proofs.X86.MemoryModel.SparcTsoSC.Fifo
public import Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo.Denotation
public import Silmaril.Semantics.SparcTso.Buffered.Thms
public import Silmaril.Semantics.Pomset.Thms

/-!
# SC runs as immediately flushed `P_TSO` linearisations: proofs

For every command `c`, every SC linearisation `es` of a program order in `P_PO(c)`
yields a pomset `P ∈ P_TSO(c)` of which `immActs es` is a linearisation. A `while`
contributes its finite unrollings; its infinite unrolling `I^ω` has no SC linearisation,
because SC linearisations are finite.
-/

@[expose] public section

namespace Silmaril.X86.MemoryModel.SparcTsoSC.Proofs

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.X86.MemoryModel.SparcTsoSC
open Silmaril.Memory (shuffles)
open Silmaril.Proofs.X86.MemoryModel.SparcTsoFifo
  (lin_bufPomset_self omegaSeq_infinite seq_nonempty_left)

universe u v w

/-! ## Linearisations of a parallel composition (any labels) -/

section Generic

variable {α : Type v}

theorem lin_nil {P : Pomset.{w} α} (h : IsEmpty P.E) : P.IsLinearization [] :=
  ⟨@Equiv.equivOfIsEmpty _ _ Fin.isEmpty' h, fun i => i.elim0, fun i => i.elim0⟩

theorem isEmpty_of_lin_nil {P : Pomset.{w} α} (h : P.IsLinearization []) : IsEmpty P.E := by
  obtain ⟨f, -, -⟩ := h
  exact ⟨fun a => (f.symm a).elim0⟩

theorem lin_uncons {P : Pomset.{w} α} {a : α} {Λ : List α} (h : P.IsLinearization (a :: Λ)) :
    ∃ m, P.label m = a ∧ (∀ b, ¬ P.lt b m) ∧ (P.induced (· ≠ m)).IsLinearization Λ := by
  obtain ⟨f, hl, ho⟩ := h
  refine ⟨f 0, hl 0, fun b hb => ?_, ?_⟩
  · have := ho (f.symm b) 0 (by simpa using hb)
    exact Fin.not_lt_zero _ this
  · have hne : ∀ b : (P.induced (· ≠ f 0)).E, f.symm b.1 ≠ 0 := fun b e => b.2 (by
      have := congrArg f e; simpa using this)
    let g : Fin Λ.length ≃ (P.induced (· ≠ f 0)).E :=
      ⟨fun i => ⟨f i.succ, fun e => Fin.succ_ne_zero i (f.injective e)⟩,
       fun b => (f.symm b.1).pred (hne b), fun i => by simp, fun b => Subtype.ext (by simp)⟩
    refine ⟨g, fun i => ?_, fun i j hij => ?_⟩
    · show P.label (f i.succ) = Λ.get i
      simpa using hl i.succ
    · exact Fin.succ_lt_succ_iff.mp (ho _ _ hij)

theorem lin_cons {P : Pomset.{w} α} {a : α} {Λ : List α} (m : P.E) (hmin : ∀ b, ¬ P.lt b m)
    (hl : P.label m = a) (h : (P.induced (· ≠ m)).IsLinearization Λ) :
    P.IsLinearization (a :: Λ) := by
  classical
  obtain ⟨g, gl, go⟩ := h
  refine ⟨{ toFun := Fin.cases m fun i => (g i).1
            invFun := fun b => if hb : b = m then 0 else (g.symm ⟨b, hb⟩).succ
            left_inv := fun i => ?_
            right_inv := fun b => ?_ }, fun i => ?_, fun i j hij => ?_⟩
  · cases i using Fin.cases with
    | zero => simp
    | succ i =>
      simp only [Fin.cases_succ, (g i).2, ↓reduceDIte]
      exact congrArg Fin.succ (g.symm_apply_apply i)
  · by_cases hb : b = m
    · subst hb; simp
    · simp only [hb, ↓reduceDIte, Fin.cases_succ]
      exact congrArg Subtype.val (g.apply_symm_apply (⟨b, hb⟩ : (P.induced (· ≠ m)).E))
  · cases i using Fin.cases with
    | zero => exact hl
    | succ i => exact (gl i).trans (by simp)
  · cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact absurd hij (P.lt_irrefl _)
      | succ j => exact Fin.succ_pos j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact absurd hij (hmin _)
      | succ j => exact Fin.succ_lt_succ_iff.mpr (go i j hij)

/-- Shuffling linearisations of `P` and `Q` linearises `P ∥ Q`. -/
theorem lin_par_of_mem_shuffles {t : List α} :
    ∀ {P Q : Pomset.{w} α} {l r : List α}, P.IsLinearization l → Q.IsLinearization r →
      t ∈ shuffles l r → (Pomset.par P Q).IsLinearization t := by
  induction t with
  | nil =>
    intro P Q l r hP hQ h
    rcases mem_shuffles_cases h with ⟨-, rfl, rfl⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩
    · have := isEmpty_of_lin_nil hP
      have := isEmpty_of_lin_nil hQ
      exact lin_nil (show IsEmpty (P.E ⊕ Q.E) from inferInstance)
    · cases h
    · cases h
  | cons a t ih =>
    intro P Q l r hP hQ h
    rcases mem_shuffles_cases h with ⟨h, -⟩ | ⟨x, xs, t', rfl, h, ht⟩ | ⟨y, ys, t', rfl, h, ht⟩
    · cases h
    · cases h
      obtain ⟨m, hl, hmin, h'⟩ := lin_uncons hP
      refine lin_cons (.inl m) ?_ hl (Pomset.IsLinearization.of_iso (ih h' hQ ht) (eraseLeft m).symm)
      rintro (b | b) hb
      · exact hmin b hb
      · exact hb
    · cases h
      obtain ⟨m, hl, hmin, h'⟩ := lin_uncons hQ
      refine lin_cons (.inr m) ?_ hl (Pomset.IsLinearization.of_iso (ih hP h' ht) (eraseRight m).symm)
      rintro (b | b) hb
      · exact hb
      · exact hmin b hb

theorem append_mem_shuffles_left {x xs ys t : List α} (h : t ∈ shuffles xs ys) :
    x ++ t ∈ shuffles (x ++ xs) ys := by
  induction x with
  | nil => exact h
  | cons a x ih => exact cons_mem_shuffles_left ih

theorem append_mem_shuffles_right {y xs ys t : List α} (h : t ∈ shuffles xs ys) :
    y ++ t ∈ shuffles xs (y ++ ys) := by
  induction y with
  | nil => exact h
  | cons a y ih => exact cons_mem_shuffles_right ih

theorem flatMap_mem_shuffles {β : Type*} (g : α → List β) {t : List α} :
    ∀ {l r : List α}, t ∈ shuffles l r → t.flatMap g ∈ shuffles (l.flatMap g) (r.flatMap g) := by
  induction t with
  | nil =>
    intro l r h
    rcases mem_shuffles_cases h with ⟨-, rfl, rfl⟩ | ⟨_, _, _, -, h, -⟩ | ⟨_, _, _, -, h, -⟩
    · simp [shuffles]
    · cases h
    · cases h
  | cons a t ih =>
    intro l r h
    rcases mem_shuffles_cases h with ⟨h, -⟩ | ⟨x, xs, t', rfl, h, ht⟩ | ⟨y, ys, t', rfl, h, ht⟩
    · cases h
    · cases h; simpa using append_mem_shuffles_left (x := g a) (ih ht)
    · cases h; simpa using append_mem_shuffles_right (y := g a) (ih ht)

end Generic

/-! ## The construction -/

variable {Tid Addr Val : Type u}

local notation "Ev" => Silmaril.Memory.Event Tid Addr Val

theorem immActs_append (l r : List Ev) : immActs (l ++ r) = immActs l ++ immActs r := by
  simp [immActs]

theorem immActs_eq (es : List Ev) : immActs es = (es.flatMap flushImm).map Prod.snd := by
  simp [immActs, List.map_flatMap]

theorem immActs_mem_shuffles {l r es : List Ev} (h : es ∈ shuffles l r) :
    immActs es ∈ shuffles (immActs l) (immActs r) :=
  flatMap_mem_shuffles _ h

/-- Split an SC linearisation of `Q₁;Q₂`. -/
theorem split_seq {Q₁ Q₂ : TPomset Addr Val} {es : List Ev}
    (L : SCLinearization (Pomset.seq Q₁ Q₂) es) :
    ∃ l r, es = l ++ r ∧ Nonempty (SCLinearization Q₁ l) ∧ Nonempty (SCLinearization Q₂ r) :=
  append_of_concat (ofIso L (Pomset.seqOfFinite Q₁ Q₂ (finite_left_of_seq L)))

/-- The one-event traces of `{a}`. -/
theorem single_trace {a : Act Addr Val} {es : List Ev}
    (L : SCLinearization (Pomset.single a : TPomset Addr Val) es) :
    ∃ e, es = [e] ∧ eventAct e = a :=
  mem_scTraces_single.mp ⟨_, rfl, ⟨L⟩⟩

/-- `[];P;[]`, `[];P` and the like have the linearisations of `P`. -/
theorem lin_empty_seq {P : TPomset Addr Val} {Λ : List (Act Addr Val)}
    (h : P.IsLinearization Λ) : (Pomset.seq (Buf.pomset []) P).IsLinearization Λ :=
  Pomset.IsLinearization.seq_append (lin_bufPomset_self []) h

variable [DecidableEq Addr]

/-- Integer expressions: `P_B_[](e)` contains a pomset linearised by the trace. -/
theorem vexp_pb : ∀ (e : VExp Addr Val) {Q : TPomset Addr Val} {v : Val} {es : List Ev},
    (Q, v) ∈ e.ppo → SCLinearization Q es →
      ∃ P, (P, v, []) ∈ e.pb [] ∧ P.IsLinearization (immActs es)
  | .val u, Q, v, es, hQ, L => by
    simp only [VExp.ppo, Set.mem_singleton_iff, Prod.mk.injEq] at hQ
    obtain ⟨rfl, rfl⟩ := hQ
    obtain ⟨e, rfl, he⟩ := single_trace L
    obtain ⟨t, rfl⟩ := eventAct_eq_skip.mp he
    exact ⟨_, rfl, Pomset.isLinearization_single _⟩
  | .var x, Q, v, es, hQ, L => by
    obtain ⟨u, hu⟩ := hQ
    simp only [Prod.mk.injEq] at hu
    obtain ⟨rfl, rfl⟩ := hu
    obtain ⟨e, rfl, he⟩ := single_trace L
    obtain ⟨t, rfl⟩ := (eventAct_eq_read (e := e)).mp he
    exact ⟨_, ⟨_, .inr (Buf.lookup_nil x), rfl⟩, Pomset.isLinearization_single _⟩
  | .bin op e₁ e₂, Q, v, es, hQ, L => by
    obtain ⟨Q₁, v₁, Q₂, v₂, h₁, h₂, he⟩ := hQ
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨l, r, ht, ⟨L₁⟩, ⟨L₂⟩⟩ := mem_shuffles_of_par L
    obtain ⟨R₁, hR₁, hl₁⟩ := vexp_pb e₁ h₁ L₁
    obtain ⟨R₂, hR₂, hl₂⟩ := vexp_pb e₂ h₂ L₂
    obtain ⟨S₁, hS₁, ⟨i₁⟩⟩ := exists_flushAround_of_pb e₁.pb hR₁
    obtain ⟨S₂, hS₂, ⟨i₂⟩⟩ := exists_flushAround_of_pb e₂.pb hR₂
    exact ⟨_, ⟨S₁, v₁, S₂, v₂, hS₁, hS₂, rfl⟩, lin_empty_seq (lin_par_of_mem_shuffles
      (Pomset.IsLinearization.of_iso hl₁ i₁.symm) (Pomset.IsLinearization.of_iso hl₂ i₂.symm) (immActs_mem_shuffles ht))⟩

theorem vexp_pt (e : VExp Addr Val) {Q : TPomset Addr Val} {v : Val} {es : List Ev}
    (hQ : (Q, v) ∈ e.ppo) (L : SCLinearization Q es) :
    ∃ P, (P, v, []) ∈ e.pt [] ∧ P.IsLinearization (immActs es) := by
  obtain ⟨R, hR, hl⟩ := vexp_pb e hQ L
  obtain ⟨S, hS, ⟨i⟩⟩ := exists_flushAround_of_pb e.pb hR
  exact ⟨S, hS, Pomset.IsLinearization.of_iso hl i.symm⟩

/-- Boolean expressions. -/
theorem bexp_pb : ∀ (b : BExp Addr Val) {Q : TPomset Addr Val} {t : Bool} {es : List Ev},
    (Q, t) ∈ b.ppo → SCLinearization Q es →
      ∃ P, (P, t, []) ∈ b.pb [] ∧ P.IsLinearization (immActs es)
  | .lit u, Q, t, es, hQ, L => by
    simp only [BExp.ppo, Set.mem_singleton_iff, Prod.mk.injEq] at hQ
    obtain ⟨rfl, rfl⟩ := hQ
    obtain ⟨e, rfl, he⟩ := single_trace L
    obtain ⟨t, rfl⟩ := eventAct_eq_skip.mp he
    exact ⟨_, rfl, Pomset.isLinearization_single _⟩
  | .not b, Q, t, es, hQ, L => by
    obtain ⟨Q', t', h, he⟩ := hQ
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨R, hR, hl⟩ := bexp_pb b h L
    exact ⟨R, ⟨R, t', [], hR, rfl⟩, hl⟩
  | .rel r e₁ e₂, Q, t, es, hQ, L => by
    obtain ⟨Q₁, v₁, Q₂, v₂, h₁, h₂, he⟩ := hQ
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨l, r', ht, ⟨L₁⟩, ⟨L₂⟩⟩ := mem_shuffles_of_par L
    obtain ⟨S₁, hS₁, hl₁⟩ := vexp_pt e₁ h₁ L₁
    obtain ⟨S₂, hS₂, hl₂⟩ := vexp_pt e₂ h₂ L₂
    exact ⟨_, ⟨S₁, v₁, S₂, v₂, hS₁, hS₂, rfl⟩,
      lin_empty_seq (lin_par_of_mem_shuffles hl₁ hl₂ (immActs_mem_shuffles ht))⟩
  | .conn op b₁ b₂, Q, t, es, hQ, L => by
    obtain ⟨Q₁, v₁, Q₂, v₂, h₁, h₂, he⟩ := hQ
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, rfl⟩ := he
    obtain ⟨l, r, ht, ⟨L₁⟩, ⟨L₂⟩⟩ := mem_shuffles_of_par L
    obtain ⟨R₁, hR₁, hl₁⟩ := bexp_pb b₁ h₁ L₁
    obtain ⟨R₂, hR₂, hl₂⟩ := bexp_pb b₂ h₂ L₂
    obtain ⟨S₁, hS₁, ⟨i₁⟩⟩ := exists_flushAround_of_pb b₁.pb hR₁
    obtain ⟨S₂, hS₂, ⟨i₂⟩⟩ := exists_flushAround_of_pb b₂.pb hR₂
    exact ⟨_, ⟨S₁, v₁, S₂, v₂, hS₁, hS₂, rfl⟩, lin_empty_seq (lin_par_of_mem_shuffles
      (Pomset.IsLinearization.of_iso hl₁ i₁.symm) (Pomset.IsLinearization.of_iso hl₂ i₂.symm) (immActs_mem_shuffles ht))⟩

theorem bexp_ptAt (b : BExp Addr Val) {Q : TPomset Addr Val} {t : Bool} {es : List Ev}
    (hQ : (Q, t) ∈ b.ppo) (L : SCLinearization Q es) :
    ∃ P, (P, []) ∈ b.ptAt t [] ∧ P.IsLinearization (immActs es) := by
  obtain ⟨R, hR, hl⟩ := bexp_pb b hQ L
  obtain ⟨S, hS, ⟨i⟩⟩ := exists_flushAround_of_pb b.pb hR
  exact ⟨S, hS, Pomset.IsLinearization.of_iso hl i.symm⟩

/-- Wrap a `P_B` result from and to the empty buffer as a `P_T` result. -/
theorem pt_of_pb {c : Cmd Addr Val} {R : TPomset Addr Val} {Λ : List (Act Addr Val)}
    (hR : (R, []) ∈ c.pb []) (hl : R.IsLinearization Λ) :
    ∃ P, (P, []) ∈ c.pt [] ∧ P.IsLinearization Λ := by
  obtain ⟨S, hS, ⟨i⟩⟩ := exists_flushAroundCmd_of_pb c.pb hR
  exact ⟨S, hS, Pomset.IsLinearization.of_iso hl i.symm⟩

omit [DecidableEq Addr] in
theorem vexp_ppo_nonempty : ∀ {e : VExp Addr Val} {Q : TPomset Addr Val} {v : Val},
    (Q, v) ∈ e.ppo → Nonempty Q.E
  | .val _, Q, v, h => by
    simp only [VExp.ppo, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact inferInstanceAs (Nonempty PUnit)
  | .var _, Q, v, ⟨u, hu⟩ => by
    simp only [Prod.mk.injEq] at hu
    obtain ⟨rfl, -⟩ := hu
    exact inferInstanceAs (Nonempty PUnit)
  | .bin _ _ _, Q, v, ⟨Q₁, v₁, Q₂, v₂, h₁, _, he⟩ => by
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨a⟩ := vexp_ppo_nonempty h₁
    exact ⟨.inl a⟩

omit [DecidableEq Addr] in
theorem bexp_ppo_nonempty : ∀ {b : BExp Addr Val} {Q : TPomset Addr Val} {t : Bool},
    (Q, t) ∈ b.ppo → Nonempty Q.E
  | .lit _, Q, t, h => by
    simp only [BExp.ppo, Set.mem_singleton_iff, Prod.mk.injEq] at h
    obtain ⟨rfl, -⟩ := h
    exact inferInstanceAs (Nonempty PUnit)
  | .not _, Q, t, ⟨Q', t', h, he⟩ => by
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    exact bexp_ppo_nonempty h
  | .rel _ _ _, Q, t, ⟨Q₁, v₁, Q₂, v₂, h₁, _, he⟩ => by
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨a⟩ := vexp_ppo_nonempty h₁
    exact ⟨.inl a⟩
  | .conn _ _ _, Q, t, ⟨Q₁, v₁, Q₂, v₂, h₁, _, he⟩ => by
    simp only [Prod.mk.injEq] at he
    obtain ⟨rfl, -⟩ := he
    obtain ⟨a⟩ := bexp_ppo_nonempty h₁
    exact ⟨.inl a⟩

/-- Every command: finite `while` unrollings included; `I^ω` has no SC linearisation. -/
theorem cmd_pt : ∀ (c : Cmd Addr Val) {Q : TPomset Addr Val} {es : List Ev},
    Q ∈ c.ppo → SCLinearization Q es → ∃ P, (P, []) ∈ c.pt [] ∧ P.IsLinearization (immActs es)
  | .skip, Q, es, hQ, L => by
    rw [Cmd.ppo, Set.mem_singleton_iff] at hQ
    subst hQ
    obtain ⟨e, rfl, he⟩ := single_trace L
    obtain ⟨t, rfl⟩ := eventAct_eq_skip.mp he
    exact pt_of_pb rfl (Pomset.isLinearization_single _)
  | .assign x e, Q, es, hQ, L => by
    obtain ⟨Qe, v, hQe, rfl⟩ := hQ
    obtain ⟨l, r, rfl, ⟨Le⟩, ⟨Lw⟩⟩ := split_seq L
    obtain ⟨w, rfl, hw⟩ := single_trace Lw
    obtain ⟨t, rfl⟩ := (eventAct_eq_write (e := w)).mp hw
    obtain ⟨Pe, hPe, hle⟩ := vexp_pt e hQe Le
    have hpb : (Pomset.seq Pe (Pomset.single (.bufWrite x v)), ([] : Buf Addr Val) ++ [(x, v)]) ∈
        (Cmd.assign x e).pb [] := ⟨Pe, v, [], hPe, rfl⟩
    refine ⟨_, mem_flushAroundCmd.mpr ⟨[], [], _, _, [(x, v)], rfl, hpb, by simp, rfl⟩, ?_⟩
    have hl := Pomset.IsLinearization.seq_append (lin_empty_seq (Pomset.IsLinearization.seq_append hle (Pomset.isLinearization_single
      (Act.bufWrite x v)))) (lin_bufPomset_self [(x, v)])
    have : immActs (l ++ [Silmaril.Memory.Event.store t x v]) =
        immActs l ++ [Act.bufWrite x v] ++
          Silmaril.X86.MemoryModel.SparcTsoFifo.flushActs [(x, v)] := by
      simp [immActs, flushImm]
    rw [this]; exact hl
  | .seq c₁ c₂, Q, es, hQ, L => by
    obtain ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := hQ
    obtain ⟨l, r, rfl, ⟨L₁⟩, ⟨L₂⟩⟩ := split_seq L
    obtain ⟨P₁, hP₁, hl₁⟩ := cmd_pt c₁ hQ₁ L₁
    obtain ⟨P₂, hP₂, hl₂⟩ := cmd_pt c₂ hQ₂ L₂
    rw [immActs_append]
    exact pt_of_pb ⟨P₁, [], P₂, [], hP₁, hP₂, rfl⟩ (Pomset.IsLinearization.seq_append hl₁ hl₂)
  | .par c₁ c₂, Q, es, hQ, L => by
    obtain ⟨Q₁, hQ₁, Q₂, hQ₂, rfl⟩ := hQ
    obtain ⟨l, r, ht, ⟨L₁⟩, ⟨L₂⟩⟩ := mem_shuffles_of_par L
    obtain ⟨P₁, hP₁, hl₁⟩ := cmd_pt c₁ hQ₁ L₁
    obtain ⟨P₂, hP₂, hl₂⟩ := cmd_pt c₂ hQ₂ L₂
    exact pt_of_pb ⟨P₁, P₂, hP₁, hP₂, rfl⟩
      (lin_empty_seq (lin_par_of_mem_shuffles hl₁ hl₂ (immActs_mem_shuffles ht)))
  | .ite b c₁ c₂, Q, es, hQ, L => by
    rcases hQ with ⟨Qb, hQb, Q₁, hQ₁, rfl⟩ | ⟨Qb, hQb, Q₂, hQ₂, rfl⟩
    · obtain ⟨l, r, rfl, ⟨Lb⟩, ⟨L₁⟩⟩ := split_seq L
      obtain ⟨Pb, hPb, hlb⟩ := bexp_ptAt b hQb Lb
      obtain ⟨P₁, hP₁, hl₁⟩ := cmd_pt c₁ hQ₁ L₁
      rw [immActs_append]
      exact pt_of_pb (.inl ⟨Pb, [], P₁, [], hPb, hP₁, rfl⟩) (Pomset.IsLinearization.seq_append hlb hl₁)
    · obtain ⟨l, r, rfl, ⟨Lb⟩, ⟨L₂⟩⟩ := split_seq L
      obtain ⟨Pb, hPb, hlb⟩ := bexp_ptAt b hQb Lb
      obtain ⟨P₂, hP₂, hl₂⟩ := cmd_pt c₂ hQ₂ L₂
      rw [immActs_append]
      exact pt_of_pb (.inr ⟨Pb, [], P₂, [], hPb, hP₂, rfl⟩) (Pomset.IsLinearization.seq_append hlb hl₂)
  | .whileDo b c, Q, es, hQ, L => by
    rcases hQ with hQ | hQ
    · obtain ⟨n, hn⟩ := Set.mem_iUnion.mp hQ
      have key : ∀ n {Q : TPomset Addr Val} {es : List Ev}, Q ∈ unrollPo b c.ppo n →
          SCLinearization Q es →
            ∃ P, (P, []) ∈ unrollTso b c.pt n [] ∧ P.IsLinearization (immActs es) := by
        intro n
        induction n with
        | zero => intro Q es hQ L; exact bexp_ptAt b hQ L
        | succ n ih =>
          intro Q es hQ L
          obtain ⟨Qb, hQb, Q', ⟨Q₁, hQ₁, Qr, hQr, rfl⟩, rfl⟩ := hQ
          obtain ⟨lb, l', rfl, ⟨Lb⟩, ⟨L'⟩⟩ := split_seq L
          obtain ⟨l₁, lr, rfl, ⟨L₁⟩, ⟨Lr⟩⟩ := split_seq L'
          obtain ⟨Pb, hPb, hlb⟩ := bexp_ptAt b hQb Lb
          obtain ⟨P₁, hP₁, hl₁⟩ := cmd_pt c hQ₁ L₁
          obtain ⟨Pr, hPr, hlr⟩ := ih hQr Lr
          refine ⟨_, ⟨Pomset.seq Pb P₁, [], Pr, [], ⟨Pb, [], P₁, [], hPb, hP₁, rfl⟩, hPr, rfl⟩, ?_⟩
          rw [immActs_append, immActs_append, ← List.append_assoc]
          exact (hlb.seq_append hl₁).seq_append hlr
      obtain ⟨P, hP, hl⟩ := key n hn L
      exact pt_of_pb (.inl (Set.mem_iUnion.mpr ⟨n, hP⟩)) hl
    · exfalso
      obtain ⟨B, K, hB, -, rfl⟩ := hQ
      exact omegaSeq_infinite (fun n => seq_nonempty_left (bexp_ppo_nonempty (hB n)))
        (finite_of_scLinearization L)

/-- The construction theorem on SC runs, with the machine run and the erasure. -/
theorem scRun_ptso [DecidableEq Tid] {c : Cmd Addr Val} {h : Addr → Val}
    {es : List Ev} (hes : es ∈ scRuns c h) :
    ∃ P ∈ c.ptso, P.IsLinearization (immActs es) ∧ eraseBuf (immActs es) = es.map eventAct ∧
      ∃ h', Silmaril.Memory.Execution SparcTsoFifo.TStep (Silmaril.Memory.TSO.embed h)
        (es.flatMap flushImm) (Silmaril.Memory.TSO.embed h') ∧
        (es.flatMap flushImm).map Prod.snd = immActs es := by
  obtain ⟨⟨Q, hQ, ⟨L⟩⟩, h', hx⟩ := hes
  obtain ⟨P, hP, hl⟩ := cmd_pt c hQ L
  refine ⟨P, hP, hl, by rw [immActs_eq]; exact eraseBuf_flatMap_flushImm es, h', ?_,
    (immActs_eq es).symm⟩
  exact exec_flatMap_flushImm_iff.mpr ⟨h', hx, rfl⟩

/-- Example: `x := v` has a `P_TSO` pomset linearised as `δ, x̄ := v, x := v`. -/
theorem assign_val_ptso (x : Addr) (v : Val) :
    ∃ P ∈ (Cmd.assign x (.val v)).ptso, P.IsLinearization [.skip, .bufWrite x v, .write x v] := by
  obtain ⟨⟨Q, hQ, ⟨L⟩⟩, -⟩ := (mem_scRuns_assign_val (Tid := PUnit.{u + 1}) (x := x) (v := v)
    (h := fun _ => v)).mpr ⟨⟨⟩, ⟨⟩, rfl⟩
  have := cmd_pt (Cmd.assign x (.val v)) hQ L
  simp only [immActs, flushImm, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, List.append_nil] at this
  exact this

/-- Example through the `while` clause: `while false do skip` is linearised as `δ`. -/
theorem whileFalse_ptso :
    ∃ P ∈ (Cmd.whileDo (.lit false) .skip : Cmd Addr Val).ptso, P.IsLinearization [.skip] := by
  obtain ⟨Q, hQ, ⟨L⟩⟩ := (mem_scTraces_single (Tid := PUnit.{u + 1}) (a := (.skip : Act Addr Val))
    (es := [.fence PUnit.unit])).mpr ⟨_, rfl, rfl⟩
  have hQ' : Q ∈ (Cmd.whileDo (.lit false) .skip : Cmd Addr Val).ppo := by
    rw [Set.mem_singleton_iff] at hQ
    subst hQ
    exact .inl (Set.mem_iUnion.mpr ⟨0, rfl⟩)
  exact cmd_pt _ hQ' L

end Silmaril.X86.MemoryModel.SparcTsoSC.Proofs
