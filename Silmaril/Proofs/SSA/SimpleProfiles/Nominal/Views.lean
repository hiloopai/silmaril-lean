module

public import Silmaril.SSA.SimpleProfiles.Nominal.Erasure

/-! # Commutation of data-pointee erasure and storage lowering -/

public section
namespace Silmaril.Proofs.SSA.SimpleProfiles.Nominal

open Silmaril.SSA.SimpleProfiles
open Silmaril.SSA.SimpleProfiles.Nominal
open Silmaril.SSA.SQLite.CallsABI.Nominal (View eraseType)

variable {s : Schema} {k : Kind} {ε : _root_.SSA.Eff}

private theorem lower_voidVar {Γ : _root_.SSA.Ctx (s.typed k)} {a : (s.typed k).Ty}
    (x : _root_.SSA.Var (S := s.typed k) Γ a) :
    HEq (lowerVar .voidPtr (voidVar x)) (lowerVar (s := s) (k := k) .typed x) := by
  induction x <;> simp only [lowerVar, voidVar]
  all_goals congr 1 <;> first | assumption | apply erase_voidContext | apply erase_voidType

theorem lower_void {Γ : _root_.SSA.Ctx (s.typed k)} {a : (s.typed k).Ty}
    (t : _root_.SSA.Tm (s.typed k) ε Γ a) :
    HEq (lower .voidPtr (voidTerm t)) (eraseTerm t) := by
  induction t <;> simp only [voidTerm, eraseTerm, lower]
  all_goals repeat' first
    | assumption
    | apply erase_voidContext
    | apply erase_voidType
    | apply lower_voidVar
    | apply proof_irrel_heq
    | congr 1

end Silmaril.Proofs.SSA.SimpleProfiles.Nominal
