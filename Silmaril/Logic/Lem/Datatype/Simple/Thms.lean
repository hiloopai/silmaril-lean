module

public import Silmaril.Logic.Lem.Datatype.Simple.Defs
import Silmaril.Proofs.Logic.Lem.Datatype.Simple

/-! # Agreement with the original W-type semantics -/

public section
namespace Silmaril.Logic.Lem.Datatype.Simple
open Core
open Core.Datatype (Decl)

variable (D : Decl) {I : TypeModel} (δ : TyEnv D.params) (h : (group D).Realizes I)

theorem ctor_type (i : D.Index) :
    (group D).ctorTy Fin.elim0 (root D) (tag D i) = (D.ctorScheme i).body :=
  Proofs.arrows D (D.ctor i).children (D.ctor i).fields.get _

theorem encode_node (i : D.Index) (p : D.Payload δ i) (xs : D.Child i → D.Tree δ) :
    encode D δ h (D.node i p xs) =
      h.make Fin.elim0 δ (root D) (tag D i) (join D δ (encode D δ h ∘ xs) _ p) := rfl

/-- Every generated value has a unique representative in the original carrier. -/
theorem encode_bijective : Function.Bijective (encode D δ h) :=
  ⟨Proofs.encode_injective D δ h, Proofs.encode_surjective D δ h⟩

theorem realizes_preserved {H : Header} {G : Group H} (ok : G.Checked)
    (old : D.Realizes I) (fresh : ∀ i, H.head i ≠ D.head) : D.Realizes (ok.install I) := by
  intro δ
  rw [ok.install_other I D.head fresh]
  exact old δ

end Silmaril.Logic.Lem.Datatype.Simple
