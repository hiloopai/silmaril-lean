module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.TemplateJumpClient.Defs
public import Silmaril.Semantics.Rust.RustBelt.CPS.Typing.Derivation.Owned.Thms
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivationTemplateJumpClient

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.TemplateJumpClient

open Iris.ProgramLogic

theorem derived : MainDerivation "return" body :=
  Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.TemplateJumpClient.derived

/-- The first jump passes false, so the body jumps to itself with true
before restoring and freeing the original allocation and its frame. -/
theorem adequate_template_jump :
    adequate .NotStuck (entry (mainValue derived)) Heap.empty (fun _ _ => True) :=
  main_adequate derived

end Silmaril.Semantics.Rust.RustBelt.CPS.Typing.OwnedDerivation.TemplateJumpClient
