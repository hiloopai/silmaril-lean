module

public import Silmaril.Servers.Redis.Cluster.Defs
import Silmaril.Proofs.Servers.Redis.Cluster.Basic

public section

namespace Silmaril.Servers.Redis.Cluster

theorem keySlot_lt (key : Key) : (keySlot key).val < 16384 :=
  (keySlot key).isLt

/-- A nonempty sequence between the first opening brace and first subsequent closing brace. -/
theorem hashTag_first_braces {pre tag post : Bytes}
    (hopen : (0x7b : UInt8) ∉ pre) (hclose : (0x7d : UInt8) ∉ tag) (hne : tag ≠ []) :
    hashTag? (pre ++ 0x7b :: (tag ++ 0x7d :: post)) = some tag :=
  Proofs.Servers.Redis.Cluster.hashTag_first_braces hopen hclose hne

theorem hashInput_no_open {key : Key} (h : (0x7b : UInt8) ∉ key) :
    hashInput key = key :=
  Proofs.Servers.Redis.Cluster.hashInput_no_open h

theorem hashInput_no_close {pre rest : Bytes}
    (hopen : (0x7b : UInt8) ∉ pre) (hclose : (0x7d : UInt8) ∉ rest) :
    hashInput (pre ++ 0x7b :: rest) = pre ++ 0x7b :: rest :=
  Proofs.Servers.Redis.Cluster.hashInput_no_close hopen hclose

theorem hashInput_empty_tag {pre post : Bytes} (h : (0x7b : UInt8) ∉ pre) :
    hashInput (pre ++ 0x7b :: 0x7d :: post) = pre ++ 0x7b :: 0x7d :: post :=
  Proofs.Servers.Redis.Cluster.hashInput_empty_tag h

theorem commonSlot_eq_some_iff {command : Command} {slot : Slot} :
    commonSlot command = some slot ↔
      keySlot (commandKeys command).1 = slot ∧
        ∀ key ∈ (commandKeys command).2, keySlot key = slot :=
  Proofs.Servers.Redis.Cluster.commonSlot_eq_some_iff

theorem commonSlot_eq_none_iff {command : Command} :
    commonSlot command = none ↔
      ∃ key ∈ (commandKeys command).2, keySlot key ≠ keySlot (commandKeys command).1 :=
  Proofs.Servers.Redis.Cluster.commonSlot_eq_none_iff

variable {Node : Type} [DecidableEq Node]

/-- Mixed slots take precedence at every addressed node. -/
theorem dispatch_crossSlot {owners : Owners Node} {addressed : Node} {stores : Stores Node}
    {command : Command} (h : commonSlot command = none) :
    dispatch owners addressed stores command = (.rejected .crossSlot, stores) := by
  simp [dispatch, route, h]

theorem dispatch_moved {owners : Owners Node} {addressed : Node} {stores : Stores Node}
    {command : Command} {slot : Slot} (hs : commonSlot command = some slot)
    (hn : addressed ≠ owners slot) :
    dispatch owners addressed stores command = (.rejected (.moved slot (owners slot)), stores) := by
  simp [dispatch, route, hs, hn]

theorem dispatch_rejected_preserves_stores {owners : Owners Node} {addressed : Node}
    {stores : Stores Node} {command : Command} {reason : RoutingError Node}
    (h : (dispatch owners addressed stores command).1 = .rejected reason) :
    (dispatch owners addressed stores command).2 = stores :=
  Proofs.Servers.Redis.Cluster.dispatch_rejected_preserves_stores h

/-- At the slot's owner, recover the standalone reply and entire next store for that node. -/
theorem dispatch_local {owners : Owners Node} {stores : Stores Node} {command : Command}
    {slot : Slot} (h : commonSlot command = some slot) :
    let node := owners slot
    let result := dispatch owners node stores command
    (result.1, result.2 node) =
      (.executed (Redis.step (stores node) command).1, (Redis.step (stores node) command).2) :=
  Proofs.Servers.Redis.Cluster.dispatch_local h

theorem dispatch_core_error_preserves_stores {owners : Owners Node} {addressed : Node}
    {stores : Stores Node} {command : Command} {reason : ExecutionError}
    (h : (dispatch owners addressed stores command).1 = .executed (.error reason)) :
    (dispatch owners addressed stores command).2 = stores :=
  Proofs.Servers.Redis.Cluster.dispatch_core_error_preserves_stores h

theorem dispatch_other_store {owners : Owners Node} {addressed other : Node}
    (h : other ≠ addressed) (stores : Stores Node) (command : Command) :
    (dispatch owners addressed stores command).2 other = stores other :=
  Proofs.Servers.Redis.Cluster.dispatch_other_store h stores command

/-- A command addressed to a different node leaves this command's reply unchanged. -/
theorem dispatch_other_reply (owners : Owners Node) {addressed other : Node}
    (h : other ≠ addressed) (stores : Stores Node) (first second : Command) :
    (dispatch owners other (dispatch owners addressed stores first).2 second).1 =
      (dispatch owners other stores second).1 :=
  Proofs.Servers.Redis.Cluster.dispatch_other_reply owners h stores first second

/-- Swapping two commands addressed to different nodes produces the same entire final store map. -/
theorem dispatch_commutes (owners : Owners Node) {first second : Node} (h : first ≠ second)
    (stores : Stores Node) (a b : Command) :
    (dispatch owners second (dispatch owners first stores a).2 b).2 =
      (dispatch owners first (dispatch owners second stores b).2 a).2 :=
  Proofs.Servers.Redis.Cluster.dispatch_commutes owners h stores a b

end Silmaril.Servers.Redis.Cluster

end
