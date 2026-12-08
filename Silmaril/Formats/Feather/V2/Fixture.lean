module

public import Silmaril.Prelude.Bytes.Defs
public import Silmaril.Data.IncludeBytes

@[expose] public section

namespace Silmaril.Formats.Feather.V2.Fixture

def flatUncompressed : ByteArray :=
  include_bytes "../../../../tests/formats/feather-v2/flat-uncompressed.feather"

def flatLz4 : ByteArray :=
  include_bytes "../../../../tests/formats/feather-v2/flat-lz4.feather"

def flatZstd : ByteArray :=
  include_bytes "../../../../tests/formats/feather-v2/flat-zstd.feather"

def mixedLz4Uncompressed : ByteArray :=
  include_bytes "../../../../tests/formats/feather-v2/mixed-lz4-uncompressed.feather"

def flatLz4Passthrough : ByteArray :=
  include_bytes "../../../../tests/formats/feather-v2/flat-lz4-passthrough.feather"

end Silmaril.Formats.Feather.V2.Fixture
