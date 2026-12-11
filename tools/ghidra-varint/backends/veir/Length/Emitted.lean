module

public import Length.Fixture
import Length.Reify
import all Veir.IR.Attribute

namespace GhidraReplay.Length

/-- Literal field values reified from the verified parser output at elaboration. -/
@[expose] public def emitted : Image := parse_length% "length.mlir"

set_option maxRecDepth 8192 in
/-- Closed equality of the two typed graphs, checked by kernel conversion. -/
public theorem emitted_exact : emitted = expected := by rfl

end GhidraReplay.Length
