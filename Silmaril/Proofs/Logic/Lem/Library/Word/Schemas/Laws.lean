module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Coordinates

/-! # Equations in sequence coordinates -/

public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas
open Elaboration Core CrossTarget
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {w : World} {n m : Nat} {Γ : Ctx n m} (e : Exports w)

namespace Proofs

theorem coordinates_iff {base} (s : Representation.Shapes (Scalar.types base)) (f : At (Scalar.types base)) (a : Law) :
    (coordinates s f).law a ↔ f.law a := by
  cases a
  case length =>
    exact ⟨fun h k x => by obtain ⟨y,rfl⟩ := s.iso.surjective x; exact h k y, fun h k x => h k _⟩
  case integer | trim => rfl
  all_goals dsimp only [Functions.law, coordinates]; refine forall_congr' fun x => ?_
  case nothing => erw [Equiv.apply_symm_apply]
  case unbounded => erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl

theorem compiled_eq {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) :
    compiled s t = native := by
  dsimp only [compiled, native]
  congr 1
  · funext k x
    exact Bodies.toList_eq s t x k
  · funext xs
    let o := (Bodies.iso s).optionCongr.trans (Bodies.option s Bodies.seq)
    exact (o.symm_apply_eq).2 (Bodies.from_eq s t xs)
  · funext p
    exact Bodies.readBits_eq s t p.1 p.2
  · funext i
    exact Bodies.writeBits_eq s t i
  · funext x
    exact Bodies.readSeq_eq s t x
  · funext n i
    exact (Bodies.iso s).symm_apply_eq.mpr (Bodies.writeSeq_eq s t i n)

theorem native_law (a : Law) : native.law a := by
  cases a
  case length => exact fun n x => BitSeq.length_boolList x n
  case nothing =>
    intro xs
    apply Bool.eq_iff_iff.mpr
    simpa only [native, Option.isNone_iff_eq_none, List.isEmpty_iff] using BitSeq.fromBoolList_none xs
  case integer => exact BitSeq.integer_infinite
  case trim =>
    intro s xs
    exact congrArg (fun x : BitSeq => (x.sign, x.low)) (BitSeq.infinite_integer s xs)
  case unbounded => exact BitSeq.fromInteger_unbounded

end Proofs

end Silmaril.Logic.Lem.Library.Word.Schemas
