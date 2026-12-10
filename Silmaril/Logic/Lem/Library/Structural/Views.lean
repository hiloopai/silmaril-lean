module

public import Silmaril.Logic.Lem.Library.Structural.Defs
import Silmaril.Proofs.Logic.Lem.Library.Structural.Views

/-! # Exhaustive option and sum views of the allocated nominal carriers -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Structural
open Core

variable {old : List TypeCtor} {D : TypeModel}

namespace Maybe
variable (h : (group old).Realizes D) (δ : TyEnv 1)

@[simp] theorem unpack_pack (x : Option (δ 0).carrier) : unpack h δ (pack h δ x) = x :=
  Proofs.unpack_pack h δ x

@[simp] theorem pack_unpack (x : Value D δ) : pack h δ (unpack h δ x) = x :=
  Proofs.pack_unpack h δ x

def view : Value D δ ≃ Option (δ 0).carrier :=
  ⟨unpack h δ, pack h δ, pack_unpack h δ, unpack_pack h δ⟩

/-- Supply the actual source-defined option to generated relation modes. -/
def results (unit : Unit ≃ (D.interpret (Indreln.Source.Adapter.nullary [] "unit") Fin.elim0 Fin.elim0).carrier) :
    Indreln.Source.Adapter.Results D :=
  ⟨unit, fun a => (view h (fun _ => a)).symm⟩

end Maybe

namespace Either
variable (h : (group old).Realizes D) (δ : TyEnv 2)

@[simp] theorem unpack_pack (x : (δ 0).carrier ⊕ (δ 1).carrier) : unpack h δ (pack h δ x) = x :=
  Proofs.unpack_pack h δ x

@[simp] theorem pack_unpack (x : Value D δ) : pack h δ (unpack h δ x) = x :=
  Proofs.pack_unpack h δ x

def view : Value D δ ≃ (δ 0).carrier ⊕ (δ 1).carrier :=
  ⟨unpack h δ, pack h δ, pack_unpack h δ, unpack_pack h δ⟩

end Either
end Silmaril.Logic.Lem.Library.Structural
