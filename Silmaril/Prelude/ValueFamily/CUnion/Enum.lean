module

public import Silmaril.Prelude.ValueFamily.CUnion.Thms
public import Silmaril.Prelude.CEnum.Finite.Family
public import Silmaril.Prelude.CEnum.Finite.Thms

/-! # Reuse the discriminant assignment of a finite C enum -/

@[expose] public section
namespace Silmaril.ValueFamily.StoredTags

variable (T : Type) [CEnum T] [CEnum.Ordinal T] [CEnum.IntegerCode (CEnum.Code T)] [CEnum.Finite T]

/-- Only the enum family gets this table. No payload geometry is assigned. -/
instance (priority := low) ofEnum (F : Descriptor T "enum") : StoredTags F (no_index (CEnum.Code T)) :=
  ⟨⟨CEnum.codeAt T, CEnum.codeAt_injective⟩⟩

theorem encode_enum (t : CEnum.Tag T) :
    encode (CEnum.Variants T) (CEnum.Code T) t = CEnum.encode (T := T) t :=
  congrArg (CEnum.encode (T := T)) (CEnum.Ordinal.tagAt_index t)

theorem decode_enum [DecidableEq (CEnum.Code T)] (c : CEnum.Code T) :
    decode? (CEnum.Variants T) (CEnum.Code T) c = CEnum.decode (T := T) c := by
  apply Option.ext; intro t
  rw [decode_iff, encode_enum]
  exact ⟨fun h => h ▸ CEnum.decode_encode t, CEnum.encode_decode⟩

end Silmaril.ValueFamily.StoredTags
