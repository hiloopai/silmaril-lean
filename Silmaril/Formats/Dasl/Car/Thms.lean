module

public import Silmaril.Formats.Dasl.Car.Defs
import Silmaril.Formats.Car.Thms

@[expose] public section

namespace Silmaril.Formats.Dasl.Car

theorem checkedIndex_verified (file : File) :
    Silmaril.Formats.Car.IndexVerified sha256Verify (checkedIndex file) :=
  Silmaril.Formats.Car.checkedIndex_verified sha256Verify file

end Silmaril.Formats.Dasl.Car

end
