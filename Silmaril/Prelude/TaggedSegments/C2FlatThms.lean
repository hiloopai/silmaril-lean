module

public import Silmaril.Prelude.TaggedSegments.C2Flat

@[expose] public section

namespace Silmaril.TaggedSegments

theorem sizedAppendEquiv_bytes {m k : Nat} (left : Sized m) (right : Sized k) :
    (sizedAppendEquiv m k (left, right)).1 = left.1 ++ right.1 := rfl

end Silmaril.TaggedSegments

