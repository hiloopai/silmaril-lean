module

public import Silmaril.SSA.MLIRSSA.CF.Signature.Defs
import Silmaril.Proofs.SSA.MLIRSSA.CF.Signature.Maps

/-! The full category of fixed-sort maps between packed word signatures. -/

@[expose] public section

namespace Silmaril.MLIRSSA.CF

open MLIR.Pure (OpSignature Eval)
open CategoryTheory SSA.CalculusInstitution

variable {O P : OpSignature}

theorem layout_injective : Function.Injective layout :=
  Proofs.MLIRSSA.CF.layout_injective

/-- The distinguished test is forced by its sum-valued result. Every other opcode's
list of argument widths is recovered from the atomic leaves of its product. -/
theorem toWordMap_bijective : Function.Bijective (toWordMap (O := O) (P := P)) :=
  Proofs.MLIRSSA.CF.toWordMap_bijective

noncomputable def wordMaps (O P : OpSignature) : (O ⟶ P) ≃ WordMap O P :=
  Equiv.ofBijective toWordMap toWordMap_bijective

theorem restrict_interp (f : O ⟶ P) (ev : Eval P) :
    Freyd.restrict (sigMap f) (interp ev) =
      interp (fun {args w} p => ev (f args w p)) :=
  Proofs.MLIRSSA.CF.restrict_interp f ev

/-- Objects retain their alphabet. Arrows are actual SSA signature maps. -/
structure WordSignature where
  ops : OpSignature

namespace WordSignature

instance : Category.{0} WordSignature where
  Hom A B := WordMap A.ops B.ops
  id A := ⟨SigMap.identity _, rfl⟩
  comp f g := ⟨f.val.comp g.val, by simp only [SigMap.comp, f.property, g.property]⟩
  id_comp f := Subtype.ext (Category.id_comp (obj := SSA.Sig) f.val)
  comp_id f := Subtype.ext (Category.comp_id (obj := SSA.Sig) f.val)
  assoc f g h := Subtype.ext (Category.assoc (obj := SSA.Sig) f.val g.val h.val)

def pack : OpSignature ⥤ WordSignature where
  obj := mk
  map := toWordMap
  map_id O := Subtype.ext (signatures.map_id O)
  map_comp f g := Subtype.ext (signatures.map_comp f g)

instance : pack.Faithful := ⟨fun h => toWordMap_bijective.1 h⟩
instance : pack.Full := ⟨fun f => toWordMap_bijective.2 f⟩

noncomputable def unpack : WordSignature ⥤ OpSignature where
  obj := ops
  map f := pack.preimage f
  map_id _ := pack.preimage_id
  map_comp f g := pack.preimage_comp f g

noncomputable def equivalence : OpSignature ≌ WordSignature where
  functor := pack
  inverse := unpack
  unitIso := NatIso.ofComponents (fun O => Iso.refl O) (fun f => by
    change f ≫ 𝟙 _ = 𝟙 _ ≫ pack.preimage (pack.map f)
    simp)
  counitIso := NatIso.ofComponents (fun O => Iso.refl O) (fun f => by
    change pack.map (pack.preimage f) ≫ 𝟙 _ = 𝟙 _ ≫ f
    simpa only [Category.comp_id, Category.id_comp] using pack.map_preimage f)
  functor_unitIso_comp O := by change pack.map (𝟙 O) ≫ 𝟙 _ = _; simp

end WordSignature
end Silmaril.MLIRSSA.CF
