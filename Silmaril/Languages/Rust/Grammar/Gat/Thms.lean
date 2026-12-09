module

public import Silmaril.Languages.Rust.Grammar.Gat.Defs
import Silmaril.Proofs.Languages.Rust.Grammar.Gat

namespace Silmaril.Languages.Rust.Grammar

public theorem parseGatMemberPrefix_iff {mode eof attrs ts rest} {value : Decorated (GatMember mode)} :
    parseGatMemberPrefix mode eof attrs ts = .ok (value, rest) ↔ GatMemberPrefix mode eof attrs ts value rest :=
  Proofs.parseGatMemberPrefix_iff

public theorem parseGatBodyPrefix_iff {mode eof ts rest} {body : GatBody mode} :
    parseGatBodyPrefix mode eof ts = .ok (body, rest) ↔ GatBodyPrefix mode ts body rest :=
  Proofs.parseGatBodyPrefix_iff

end Silmaril.Languages.Rust.Grammar
