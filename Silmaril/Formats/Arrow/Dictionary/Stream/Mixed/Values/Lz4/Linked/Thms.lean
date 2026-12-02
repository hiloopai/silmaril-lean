module

public import Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked.Defs

public section

namespace Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked

open BodyCompression.Lz4Frame.Multi (Quota)

theorem Internal.advance_quota (state : Internal.State) (size body work expanded : Nat)
    (charge : Quota) :
    (Internal.advance state size body work expanded charge).quota = state.quota.remaining charge := rfl

end Silmaril.Formats.Arrow.Dictionary.Stream.Mixed.Values.Lz4.Linked
