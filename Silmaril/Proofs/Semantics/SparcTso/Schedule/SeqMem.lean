module

public import Silmaril.Proofs.Semantics.SparcTso.Schedule.Seq
public import Silmaril.Proofs.Semantics.SparcTso.Schedule.Guard
public import Silmaril.Semantics.SparcTso.Buffered.Thms
public import Silmaril.Semantics.Pomset.Thms

/-!
# The sequential clause of Lemma 4.6

Proofs for `Silmaril.Semantics.SparcTso.Schedule.Thms`.

* `ptIn_seq`: if `Q₁` is in `P_T_β(c₁)` ending in `β₁`, `Q₂` is in `P_T_{β₁}(c₂)` ending in
  `β₂`, and `Q₁` is finite, then `Q₁ · Q₂` is in `P_T_β(c₁;c₂)` ending in `β₂`, all up
  to isomorphism. The `P_B` clause of `;` threads the buffer, and flushing nothing
  around it is allowed.
* `sched_ptIn_seq`: for `P = P₁;P₂` with `P₂ ∈ P_PO(c₂)`, the cut `P₁ | P₂` is guarded.
  `s(P,L)` is the concatenation of its parts, so membership of the two parts gives
  membership of `s(P,L)` in `P_T_β(c₁;c₂)`.
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Schedule

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.SparcTso.Schedule
open Pomset

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem ptIn_iso {c : Cmd Loc Val} {β β' : Buf Loc Val} {Q Q' : TPomset Loc Val}
    (h : PtIn c β β' Q) (e : Iso Q Q') : PtIn c β β' Q' :=
  let ⟨P', hP', ⟨e'⟩⟩ := h
  ⟨P', hP', ⟨e'.trans e⟩⟩

omit [DecidableEq Loc] in
theorem finite_of_iso {Q Q' : TPomset Loc Val} (e : Iso Q Q') (h : Finite Q'.E) : Finite Q.E :=
  Finite.of_injective e.toEquiv e.toEquiv.injective

theorem ptIn_seq {c₁ c₂ : Cmd Loc Val} {β β₁ β₂ : Buf Loc Val} {Q₁ Q₂ : TPomset Loc Val}
    (h₁ : PtIn c₁ β β₁ Q₁) (h₂ : PtIn c₂ β₁ β₂ Q₂) (hf : Finite Q₁.E) :
    PtIn (.seq c₁ c₂) β β₂ (concat Q₁ Q₂) := by
  obtain ⟨P₁, hP₁, ⟨e₁⟩⟩ := h₁
  obtain ⟨P₂, hP₂, ⟨e₂⟩⟩ := h₂
  have hpb : (seq P₁ P₂, β₂) ∈ (Cmd.seq c₁ c₂).pb β := ⟨P₁, β₁, P₂, β₂, hP₁, hP₂, rfl⟩
  obtain ⟨Q, hQ, ⟨e⟩⟩ := exists_flushAroundCmd_of_pb _ hpb
  exact ⟨Q, hQ, ⟨(e.trans (seqOfFinite P₁ P₂ (finite_of_iso e₁ hf))).trans
    (concatCongr e₁ e₂)⟩⟩

theorem sched_ptIn_seq {c₁ c₂ : Cmd Loc Val} {P₁ P₂ : TPomset Loc Val} (hP₂ : P₂ ∈ c₂.ppo)
    {T : (seq P₁ P₂).E → (seq P₁ P₂).E → Prop} {σ : Loc → Option Val} [Finite (seq P₁ P₂).E]
    (hT : TsoConsistent (seq P₁ P₂) T σ) (htot : StrictOrderExtension.Total T)
    (hsirr : ∀ a, ¬ SchedLt (seq P₁ P₂) T a a) {β β₁ β₂ : Buf Loc Val}
    (h₁ : PtIn c₁ β β₁ ((sched _ T hsirr).induced (First _ T leftCut)))
    (h₂ : PtIn c₂ β₁ β₂ ((sched _ T hsirr).induced fun e => ¬ First _ T leftCut e)) :
    PtIn (.seq c₁ c₂) β β₂ (sched _ T hsirr) :=
  ptIn_iso (ptIn_seq h₁ h₂ (Subtype.finite (α := Ev (seq P₁ P₂))))
    (isoConcat _ _ fun _ _ ha hb =>
      first_lt (T := T) hT.trans hT.irrefl htot hT.storeStore hT.join seq_cut
        (seq_cutGuarded (cmd_guarded c₂ P₂ hP₂)) ha hb).symm

end Silmaril.Proofs.Semantics.SparcTso.Schedule
