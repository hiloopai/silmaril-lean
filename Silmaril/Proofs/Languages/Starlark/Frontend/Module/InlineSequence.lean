module

public import Silmaril.Languages.Starlark.Frontend.Module.Defs
public import Silmaril.Languages.Starlark.Functions.Thms

public section

namespace Silmaril.Proofs.Languages.Starlark.Frontend.Module

open Silmaril.Languages.Starlark
open Silmaril.Languages.Starlark.Frontend.Module
open Functions Lists Iteration

theorem loweredBody_sequence_cons (first second : LoweredBody) (rest : List LoweredBody) :
    LoweredBody.sequence (first :: second :: rest) =
      .seq first.statement (LoweredBody.sequence (second :: rest)) := by
  rw [LoweredBody.sequence, List.reverse_cons]
  cases h : (second :: rest).reverse with
  | nil => simp at h
  | cons last preceding => simp [LoweredBody.sequence, h, List.foldl_append]

theorem denoteSeq_iff (program : Program) (available : List DeclarationId) (first rest : Body)
    (state : State) (out : Outcome Flow) :
    denoteBody program available (.seq first rest) state = out ↔
      (∃ reached, Exec program available state first (.ok .next reached) ∧ Exec program available reached rest out) ∨
      (∃ signal reached, signal ≠ .next ∧ Exec program available state first (.ok signal reached) ∧
        out = .ok signal reached) ∨
      (∃ error reached, Exec program available state first (.error error reached) ∧ out = .error error reached) := by
  rw [← exec_iff_denoteBody]
  constructor
  · intro ran
    cases ran with
    | seq firstExec restExec => exact .inl ⟨_, firstExec, restExec⟩
    | seqStop firstExec stop => exact .inr (.inl ⟨_, _, stop, firstExec, rfl⟩)
    | seqError firstExec => exact .inr (.inr ⟨_, _, firstExec, rfl⟩)
  · rintro (⟨_, firstExec, restExec⟩ | ⟨_, _, stop, firstExec, rfl⟩ | ⟨_, _, firstExec, rfl⟩)
    · exact .seq firstExec restExec
    · exact .seqStop firstExec stop
    · exact .seqError firstExec

end Silmaril.Proofs.Languages.Starlark.Frontend.Module
