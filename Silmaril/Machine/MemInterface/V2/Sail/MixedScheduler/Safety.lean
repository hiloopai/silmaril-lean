module

public import Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler.Defs

import Silmaril.Proofs.Machine.MemInterface.V2.Sail.MixedScheduler.Safety

/-! # Ownership orders all overlapping accesses
New proofs for Neel Krishnaswami’s *ssa-v2*. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler

open Silmaril.X86.MemoryModel.Tso RaceUB

variable {X : Type} [SSA.Nom.Nominal Nat X] {root : Nat} {q r : State X}
  {es : List (Action Nat)}

/-- A successful protocol request follows the actual pool and routes the permissions. -/
theorem effect {a : Action Nat} {t : Nat}
    (h : (Protocol.schedule (program root)).Tr q (.effect t a) r) :
    Issue root q.1.1 a r.1.1 ∧ Transfer q.1.2 a r.1.2 :=
  Proofs.effect h

/-- A scheduled word carries a byte permission path, even on tentative replies. -/
theorem permissions (h : Scheduled root q es r) : Execution Transfer q.1.2 es r.1.2 :=
  Proofs.permissions h

/-- An ownership path alone excludes both forms of race on a mixed word. -/
theorem transfer_clean {o n : Rights} (run : Execution Transfer o es n) (p : Policy) :
    clean p [] es = true :=
  Proofs.transfer_clean run p

/-- Every schedule passes both online race monitors. -/
theorem clean_word (h : Scheduled root q es r) (p : Policy) : clean p [] es = true :=
  Proofs.clean_word h p

/-- A clean control word includes the tentative final offer in its check. -/
theorem clean_offer {hist : History Nat} {p : Policy} {a : Action Nat}
    (h : clean p hist (es ++ [a]) = true) : detects p (es.foldl record hist) a = false :=
  Proofs.clean_offer h

/-- No reachable first racing offer, independently of the memory model. -/
theorem no_fault {S : Type} (step : S → Action Nat → S → Prop) (p : Policy) (s : S) :
    ¬ Fault (Protocol.schedule (program root)) id p step q s :=
  Proofs.no_fault step p s

end Silmaril.Machine.MemInterface.V2.Sail.MixedScheduler
