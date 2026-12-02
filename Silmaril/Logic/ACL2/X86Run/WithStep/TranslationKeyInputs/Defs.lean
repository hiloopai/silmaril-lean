module

public import Silmaril.Logic.ACL2.X86Run.WithStep.CacheKeyBinder.Defs
public import Silmaril.Logic.ACL2.X86Run.WithStep.OperationMode.Defs

@[expose] public section

namespace Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs

open Standard Object Status

def rflagsField : Object :=
  .symbol ((Symbol.ofName? ⟨"KEYWORD", "RFLAGS"⟩).get (by decide))

def rflags (state : Object) : Object := persistentRead rflagsField nil state

def acBit (value : Object) : Object := fixedWidthProjection 32 1 18 value

def nxeBit (value : Object) : Object := fixedWidthProjection 12 1 11 value

def efer (state : Object) : Object := OperationMode.n12 (OperationMode.msr (integer 0) state)

def fixAddress (linear : Object) : Object := Rip.logext (integer 48) (loghead (integer 48) linear)

def vpn (localAddress : Object) : Object := logtail (integer 12) (loghead (integer 48) localAddress)

/-- WP, SMEP, SMAP, implicit supervisor access, local R-W-X, and selected CPL remain
supplied in that order. The state and incoming address determine AC, NXE, and VPN. -/
def selectResult (linear : Object) (remaining : Fin 6 → Object) (state miss : Object) : Object :=
  let localAddress := fixAddress linear
  CacheKeyBinder.selectResult localAddress
    ![remaining 0, remaining 1, remaining 2, acBit (rflags state), nxeBit (efer state),
      remaining 3, remaining 4, remaining 5, vpn localAddress] state miss

end Silmaril.Logic.ACL2.X86Run.WithStep.TranslationKeyInputs
