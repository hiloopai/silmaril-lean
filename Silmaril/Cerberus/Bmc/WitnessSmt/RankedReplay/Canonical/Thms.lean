module

public import Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay.Canonical.Defs
import Silmaril.Proofs.Cerberus.Bmc.WitnessSmt.RankedCanonical
import Silmaril.Cerberus.Bmc.WitnessSmt.Thms

public section

namespace Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay

variable {n : Nat} {c : Carrier n} {x : Fixed (n+1)}

theorem Serial.canonicalBase (h : Serial c x) : (x.witness (canonical c x)).check x.active x.initial = true :=
  canonicalBaseProof h

theorem SerialStructure.canonicalCat (h : SerialStructure c x) :
    Cat.RC11.program.evalChecks (x.env (canonical c x)) = .ok [true,true,true,true,true] := canonicalCatProof h

theorem Serial.canonicalPasses (h : Serial c x) : Passes x (canonical c x) := canonicalPassesProof h

theorem Serial.canonicalHolds (h : Serial c x) : (script x).Holds (encode (canonical c x)) := canonicalHoldsProof h

theorem Serial.canonicalSat (h : Serial c x) : (script x).Sat := canonicalSatProof h

theorem SerialStructure.readsOfPasses (h : SerialStructure c x) {w : Choices (n+1)}
    (pass : Passes x w) : h.ReadsAgree := readsOfPassesProof h pass

theorem SerialStructure.existsPasses_iff (h : SerialStructure c x) :
    (∃ w, Passes x w) ↔ h.ReadsAgree := existsPassesIffProof h

theorem SerialStructure.scriptSat_iff (h : SerialStructure c x) : (script x).Sat ↔ h.ReadsAgree :=
  (script_sat_iff x).trans h.existsPasses_iff

def synthesized (c : Carrier n) (active : Rank n → Bool) (tid : Nat) (init : active 0 = true) :
    Serial c (synthesize c active tid) := synthesizedProof c active tid init

theorem synthesized_readValue (c : Carrier n) (active : Rank n → Bool) (tid : Nat) (init : active 0 = true)
    (r : Rank n) : (synthesized c active tid init).readValue r = prefixValue c (synthesize c active tid) r :=
  synthesisReadProof c active tid init r

theorem synthesized_writeValue (c : Carrier n) (active : Rank n → Bool) (tid : Nat) (init : active 0 = true)
    (r : Rank n) : (synthesized c active tid init).writeValue r = c.payload r :=
  synthesisWriteProof c active tid init r

end Silmaril.Cerberus.Bmc.WitnessSmt.RankedReplay
