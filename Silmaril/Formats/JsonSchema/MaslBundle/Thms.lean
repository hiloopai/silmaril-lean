module

public import Silmaril.Formats.JsonSchema.MaslBundle.Defs
import Silmaril.Proofs.Formats.JsonSchema.MaslBundle

/-! `cidLink_jsonLink_disjoint`: no instance is both a DRISL link (`cid-link`, CBOR tag 42) and an
AT JSON link (`{"$link": …}`), under any document and fuel. -/

@[expose] public section

namespace Silmaril.Formats.JsonSchema.MaslBundle

open Silmaril.Formats.JsonSchema Silmaril.Formats.JsonSchema.Dasl

theorem cidLink_jsonLink_disjoint {Link : Type} [DecidableEq Link] (doc : Document)
    (v : Value Link) :
    ¬ (Decides (dialect Link) doc cidLink v true ∧ Decides (dialect Link) doc jsonLink v true) :=
  Proofs.Formats.JsonSchema.MaslBundle.cidLink_jsonLink_disjoint doc v

end Silmaril.Formats.JsonSchema.MaslBundle
