module

public import Silmaril.Formats.Url.Defs
import Silmaril.Formats.Parser.Thms

@[expose] public section

namespace Silmaril.Formats.Url

theorem outcome_map_ok {F U α β : Type} (f : α → β) (value : α) :
    Outcome.map f (.ok value : Outcome F U α) = .ok (f value) := by rfl

theorem outcome_map_failure {F U α β : Type} (f : α → β) (reason : F) :
    Outcome.map f (.failure reason : Outcome F U α) = .failure reason := by rfl

theorem outcome_map_unsupported {F U α β : Type} (f : α → β) (reason : U) :
    Outcome.map f (.unsupported reason : Outcome F U α) = .unsupported reason := by rfl

theorem parseBytesRel_functional : Silmaril.Formats.Parser.Functional parseBytesRel :=
  Silmaril.Formats.Parser.partial_functional parse?

theorem authority_host_query_projection (record : Record) :
    (authorityHost record, authorityQuery record) =
      (record.authority.map Authority.host, record.query) := by
  rfl

end Silmaril.Formats.Url

end
