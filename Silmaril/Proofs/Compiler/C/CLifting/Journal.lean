module

public import Silmaril.Compiler.C.CLifting.Copy
public import Silmaril.Compiler.C.CLifting.Signatures

public section
namespace Silmaril.Proofs.Compiler.C.CLifting
open Silmaril.Cerberus Silmaril.Compile.C Silmaril.Compile.C.Sem
open Silmaril.Compiler.C.CLifting

private def formal (i : Nat) :=
  (sizeAil.2.functionDefinitions.head?.bind fun f => f.2.params[i]?).getD sizeSym

set_option maxRecDepth 6000 in
theorem sizeTypedCertificate : sizeSym.description = .id "memjrnlFileSize" ∧
    ∃ c : Copy sizeProg sizeSym, Signatures.sizeTypes c := by
  refine' ⟨rfl, ⟨_, formal 0, formal 1, _, _, _, _, _, _, _, ?lookup,
    ⟨?_, ?_, ?rx, ?ry, ?rz, ?tz, ?xy, ?yz, ?xz⟩, ?_, ?cast, ?read, ?write, ?block⟩, ?tags⟩
  case lookup => simp [sizeProg, C2.prepare, sizeSym, entry, sizeAil]; rfl
  case block =>
    refine' ⟨_, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_, ⟨⟨_, ?_⟩, ?_⟩⟩
    all_goals try rfl
  all_goals try rfl
  case rx | ry | rz =>
    change ((((∅ : Std.HashMap Nat CType).insert 15 _).insert 16 _).insert 19 _).contains _ &&
      !(∅ : Std.HashSet Nat).contains _
    simp [formal, sizeAil]
  case tz =>
    change ((_ : Std.HashMap Nat CType).insert 19 _)[19]? = _
    simp only [Std.HashMap.getElem?_insert]
    rfl
  case xy | yz | xz => decide +kernel
  case cast =>
    refine' ⟨_, _, _, _, ?_, ⟨?_, _, ?_, ?_⟩, ?_⟩
    all_goals try rfl
  case write =>
    refine' ⟨_, ?_, ⟨?_, _, ?_, ?_⟩, ?_⟩
    all_goals try rfl
  case read =>
    refine' ⟨_, _, _, _, _, _, _, _, ?_, ?_, ?_, ?_, ?_, ?_,
      ⟨_, _, ?_, ⟨?_, _, ?_, ?_⟩, ?endpoint⟩, ?_, ?offset, ?_⟩
    all_goals try rfl
    case endpoint | offset =>
      repeat' first | rfl |
       (change (match ((_ : Std.HashMap (Nat × String) (Nat × Ctype)).insert
         _ _)[(_ : Nat × String)]? with | some v => Except.ok v | none => Except.error (C0.Stop.unsupported _)) = _
        simp only [Std.HashMap.getElem?_insert])
    rfl

  case tags => exact ⟨rfl, rfl, rfl, _, rfl, rfl⟩

end Silmaril.Proofs.Compiler.C.CLifting
