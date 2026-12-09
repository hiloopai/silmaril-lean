module

public import Silmaril.Proofs.Semantics.SparcTso.Unbuffer.Pomset
public import Silmaril.Semantics.SparcTso.Buffered.Thms

/-!
# Lemma 4.1 fails for an infinite `P_TSO` pomset

`x := v; while true do skip` has a TSO pomset that buffers `x̄ := v` and then
unrolls the loop forever without flushing. `I^ω_L` returns the empty buffer
whatever is pending, so the pomset belongs to `P_TSO`, yet it has a buffer write
and no global write: no `ω` exists.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Unbuffer

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset

universe v w

variable {Loc : Type v} {Val : Type w}

/-! ## Label bookkeeping -/

/-- Every label of `P` satisfies `p`. -/
def AllLabels (p : Act Loc Val → Prop) (P : TPomset Loc Val) : Prop := ∀ a, p (P.label a)

theorem allLabels_single {p : Act Loc Val → Prop} {a : Act Loc Val} (h : p a) :
    AllLabels p (single a) := fun _ => h

theorem allLabels_bufNil (p : Act Loc Val → Prop) : AllLabels p (Buf.pomset []) :=
  fun e => (Nat.not_lt_zero _ e.2).elim

theorem allLabels_seq {p : Act Loc Val → Prop} {P Q : TPomset Loc Val} (hP : AllLabels p P)
    (hQ : AllLabels p Q) : AllLabels p (seq P Q) := by
  rintro ⟨a | a, _⟩
  exacts [hP a, hQ a]

theorem allLabels_omegaSeq {p : Act Loc Val → Prop} {Q : ℕ → TPomset Loc Val}
    (h : ∀ n, AllLabels p (Q n)) : AllLabels p (omegaSeq Q) := fun e => h e.1.1 e.1.2

/-- Some event of `P` is labelled `a`. -/
def HasLabel (a : Act Loc Val) (P : TPomset Loc Val) : Prop := ∃ e, P.label e = a

theorem hasLabel_seq_left {a : Act Loc Val} {P Q : TPomset Loc Val} (h : HasLabel a P) :
    HasLabel a (seq P Q) :=
  let ⟨e, he⟩ := h; ⟨⟨.inl e, Or.inl rfl⟩, he⟩

theorem hasLabel_seq_right {a : Act Loc Val} {P Q : TPomset Loc Val} (hP : Finite P.E)
    (h : HasLabel a Q) : HasLabel a (seq P Q) :=
  let ⟨e, he⟩ := h; ⟨⟨.inr e, Or.inr hP⟩, he⟩

theorem finite_seq {P Q : TPomset Loc Val} (hP : Finite P.E) (hQ : Finite Q.E) :
    Finite (seq P Q).E :=
  have : Finite (P.E ⊕ Q.E) := inferInstance
  @Finite.of_injective _ (P.E ⊕ Q.E) this (Subtype.val : (seq P Q).E → P.E ⊕ Q.E)
    Subtype.val_injective

theorem finite_bufNil : Finite (Buf.pomset ([] : Buf Loc Val)).E :=
  inferInstanceAs (Finite (Fin _))

theorem finite_single (a : Act Loc Val) : Finite (single a).E := inferInstanceAs (Finite PUnit)

/-! ## The witness -/

/-- `[];Q;[]`: the shape of `P_T` with nothing flushed. -/
def flush0 (Q : TPomset Loc Val) : TPomset Loc Val := seq (seq (Buf.pomset []) Q) (Buf.pomset [])

/-- `[];δ;[]`. -/
def skipT : TPomset Loc Val := flush0 (single .skip)

/-- `x := v` leaving `x̄ := v` in the buffer. -/
def storeT (x : Loc) (v : Val) : TPomset Loc Val := flush0 (seq skipT (single (.bufWrite x v)))

/-- `while true do skip`, unrolled forever with nothing flushed. -/
def loopT : TPomset Loc Val := flush0 (omegaSeq fun _ => seq skipT skipT)

/-- The witness pomset of `x := v; while true do skip`. -/
def witness (x : Loc) (v : Val) : TPomset Loc Val := flush0 (seq (storeT x v) loopT)

/-- The witness program. -/
def witnessProg (x : Loc) (v : Val) : Cmd Loc Val :=
  .seq (.assign x (.val v)) (.whileDo (.lit true) .skip)

variable [DecidableEq Loc]

theorem skipT_mem_val (v : Val) (L : Buf Loc Val) :
    (skipT, v, L) ∈ (VExp.val v : VExp Loc Val).pt L :=
  mem_flushAround.2 ⟨[], L, single .skip, L, [], rfl, rfl, rfl, rfl⟩

theorem skipT_mem_true (L : Buf Loc Val) :
    (skipT, L) ∈ (BExp.lit true : BExp Loc Val).ptAt true L :=
  mem_flushAround.2 ⟨[], L, single .skip, L, [], rfl, rfl, rfl, rfl⟩

theorem skipT_mem_skip (L : Buf Loc Val) : (skipT, L) ∈ (Cmd.skip : Cmd Loc Val).pt L :=
  mem_flushAroundCmd.2 ⟨[], L, single .skip, L, [], rfl, rfl, rfl, rfl⟩

theorem storeT_mem (x : Loc) (v : Val) :
    (storeT x v, [(x, v)]) ∈ (Cmd.assign x (.val v) : Cmd Loc Val).pt [] :=
  mem_flushAroundCmd.2 ⟨[], [], _, [(x, v)], [], rfl, ⟨skipT, v, [], skipT_mem_val v [], rfl⟩,
    rfl, rfl⟩

theorem loopT_mem (L : Buf Loc Val) :
    (loopT, []) ∈ (Cmd.whileDo (.lit true) .skip : Cmd Loc Val).pt L :=
  mem_flushAroundCmd.2 ⟨[], L, _, [], [], rfl,
    Or.inr ⟨fun _ => L, fun _ => L, fun _ => skipT, fun _ => skipT, rfl,
      fun _ => skipT_mem_true L, fun _ => skipT_mem_skip L, rfl⟩, rfl, rfl⟩

theorem witness_mem (x : Loc) (v : Val) : witness x v ∈ (witnessProg x v).ptso :=
  mem_flushAroundCmd.2 ⟨[], [], _, [], [], rfl,
    ⟨storeT x v, [(x, v)], loopT, [], storeT_mem x v, loopT_mem _, rfl⟩, rfl, rfl⟩

omit [DecidableEq Loc] in
theorem witness_noWrite (x : Loc) (v : Val) :
    AllLabels (fun a => ¬ a.IsWrite) (witness x v) := by
  have hnil := allLabels_bufNil (Loc := Loc) (Val := Val) fun a => ¬ a.IsWrite
  have hskip : AllLabels (fun a : Act Loc Val => ¬ a.IsWrite) skipT :=
    allLabels_seq (allLabels_seq hnil (allLabels_single fun h => h)) hnil
  refine allLabels_seq (allLabels_seq hnil (allLabels_seq ?_ ?_)) hnil
  · exact allLabels_seq (allLabels_seq hnil
      (allLabels_seq hskip (allLabels_single fun h => h))) hnil
  · exact allLabels_seq (allLabels_seq hnil (allLabels_omegaSeq fun _ =>
      allLabels_seq hskip hskip)) hnil

omit [DecidableEq Loc] in
theorem witness_hasBufWrite (x : Loc) (v : Val) : HasLabel (.bufWrite x v) (witness x v) := by
  have hskip : Finite (skipT : TPomset Loc Val).E :=
    finite_seq (finite_seq finite_bufNil (finite_single _)) finite_bufNil
  refine hasLabel_seq_left (hasLabel_seq_right finite_bufNil (hasLabel_seq_left ?_))
  exact hasLabel_seq_left (hasLabel_seq_right finite_bufNil
    (hasLabel_seq_right hskip ⟨PUnit.unit, rfl⟩))

omit [DecidableEq Loc] in
/-- A pomset with a buffer write and no global write has no `ω`. -/
theorem not_wellBalanced_of {P : TPomset Loc Val} {x : Loc} {v : Val}
    (hb : HasLabel (.bufWrite x v) P) (hw : AllLabels (fun a => ¬ a.IsWrite) P) :
    ¬ WellBalanced P := by
  rintro ⟨ω⟩
  obtain ⟨e, he⟩ := hb
  let b : (relabel Act.unbuffer (P.restrict {a | a.IsBufWrite})).E :=
    ⟨e, by change (P.label e).IsBufWrite; rw [he]; trivial⟩
  exact hw _ (ω.toIso.toEquiv b).2

omit [DecidableEq Loc] in
theorem witness_not_wellBalanced (x : Loc) (v : Val) : ¬ WellBalanced (witness x v) :=
  not_wellBalanced_of (witness_hasBufWrite x v) (witness_noWrite x v)

end Silmaril.Proofs.Semantics.SparcTso.Unbuffer
