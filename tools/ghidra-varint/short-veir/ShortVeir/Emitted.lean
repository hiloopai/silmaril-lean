module

public import ShortVeir.Shape
import ShortVeir.Reify

@[expose] public section

namespace ShortVeir

set_option maxRecDepth 200000 in
def emitted : Graph := parse_codec% "program.mlir"

end ShortVeir
