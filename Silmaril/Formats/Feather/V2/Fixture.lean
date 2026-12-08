module

public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Data.IncludeBytes

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Fixture

def flatUncompressed : ByteArray :=
  include_bytes "../../../../tests/formats/feather-v2/flat-uncompressed.feather"

def flatLz4 : ByteArray :=
  include_bytes "../../../../tests/formats/feather-v2/flat-lz4.feather"

end Silmaril.Formats.Feather.V2.Fixture
