module

public import Silmaril.Logic.Lem.Library.Word.Schemas.Check
public import Silmaril.Logic.Lem.Library.Word.Bodies.Conversions
public import Silmaril.Logic.Lem.Library.Word.Bodies.Thms

/-! # Raw sequence coordinates for the linked and compiled operations -/

@[expose] public section
namespace Silmaril.Logic.Lem.Library.Word.Schemas
open Elaboration Core CrossTarget
variable {ss : Sources} {t : Surface.Target} (d : Standard.Linked t ss)
variable {w : World} {n m : Nat} {Γ : Ctx n m} (e : Exports w)

/-- The coordinates are taken from the actual allocated constructors.
Their inverses retain every unclean raw sequence and the optional tag. -/
def coordinates {base} (s : Representation.Shapes (Scalar.types base)) (f : At (Scalar.types base)) : Native :=
  let b := s.iso
  let δ : TyEnv 1 := fun _ => @Ty.denote _ (Scalar.types base) Fin.elim0 seq
  let o := b.optionCongr.trans (Bodies.optionAt s Datatype.Adapter.anchor δ)
  let n := Bodies.option s .nat
  ⟨fun k x => f.pad k (b x), fun xs => o.symm (f.pack xs), f.read, f.write,
   fun x => f.decode (b x), fun tag i => b.symm (f.encode (n tag) i), f.length, f.null,
   f.rev, f.skip, fun m => f.empty (o m), n.symm f.nothing⟩

def readback {base} (e : Exports w) (h : w.types = Scalar.types base)
    (s : Representation.Shapes (Scalar.types base)) : Native :=
  coordinates s (project e (w.runtimeAt h))

/-- Independent reading of the six checked source bodies with native list
and option operators. No primitive or declaration is inserted in a link. -/
def compiled {base} (s : Representation.Shapes (Scalar.types base)) (t : Surface.Target) : Native :=
  let b := Bodies.iso s
  let o := b.optionCongr.trans (Bodies.option s Bodies.seq)
  ⟨fun k x => Bodies.toList s t k (b x), fun xs => o.symm (Bodies.Compiled.bitSeqFromBoolList s t xs),
    Bodies.readBits s t, Bodies.writeBits s t, fun x => Bodies.readSeq s t (b x),
    fun n i => b.symm (Bodies.writeSeq s t (Bodies.option s .nat n) i),
    List.length, List.isEmpty, List.reverse, List.dropWhile, Option.isNone, none⟩

def native : Native :=
  ⟨BitSeq.boolList, BitSeq.fromBoolList, fun p => BitSeq.integer p.1 p.2,
    fun i => ((BitSeq.infinite i).sign, (BitSeq.infinite i).low),
    BitSeq.toInteger, BitSeq.fromInteger,
    List.length, List.isEmpty, List.reverse, List.dropWhile, Option.isNone, none⟩

end Silmaril.Logic.Lem.Library.Word.Schemas
