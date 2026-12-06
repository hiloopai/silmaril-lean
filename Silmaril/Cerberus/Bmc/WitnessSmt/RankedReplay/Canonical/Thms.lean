module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Defs
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.RankedCanonical

public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

variable {n : Nat} {c : Carrier n} {x : Fixed (n+1)}

theorem Serial.canonicalBase (h : Serial c x) : (x.witness (canonical c x)).check x.active x.initial = true :=
  canonicalBaseProof h

theorem Serial.canonicalCat (h : Serial c x) :
    Cat.RC11.program.evalChecks (x.env (canonical c x)) = .ok [true,true,true,true,true] := canonicalCatProof h

theorem Serial.canonicalPasses (h : Serial c x) : Passes x (canonical c x) := canonicalPassesProof h

theorem Serial.canonicalHolds (h : Serial c x) : (script x).Holds (encode (canonical c x)) := canonicalHoldsProof h

theorem Serial.canonicalSat (h : Serial c x) : (script x).Sat := canonicalSatProof h

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay
