module

public import Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes.Defs
import Silmaril.Proofs.Cerberus.Bmc.Preexec.ActionMapWrites

public section

namespace Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes

/-- First writes shadow only the emitted keys. -/
theorem install_outside (m : Map) (xs : List Entry) (i : Nat)
    (h : i ∉ xs.map (fun a => a.role.id)) : roles (install m xs) i = roles m i :=
  installOutsideProof m xs i h

/-- In a distinct emission scope every emitted role remains at its own key. -/
theorem install_mem (m : Map) (xs : List Entry) (a : Entry) (h : a ∈ xs)
    (nd : (xs.map (fun a => a.role.id)).Nodup) : roles (install m xs) a.role.id = some a.role :=
  installMemProof m xs a h nd

theorem install_congr (m m' : Map) (xs : List Entry) (h : roles m = roles m') :
    roles (install m xs) = roles (install m' xs) :=
  installCongrProof m m' xs h

/-- The replacement phase preserves every role when the resolved keys
are present under their own IDs. -/
theorem step_ids_roles (m : Map) (strong : Bool) (ls rs : List Nat)
    (h : ∀ i ∈ ls ++ rs, ∃ a, roles m i = some a ∧ a.id = i) :
    ∃ m', stepIds m strong ls rs = some m' ∧ roles m' = roles m :=
  stepIdsProof m strong ls rs h

/-- The complete scheduled reads succeed if the two UID lists resolve and
each queried entry is present under its own ID. Every ensuing replacement
preserves the entire ID/thread view, even when the same action is promoted
many times. Key/ID consistency is local to the queried footprint. -/
theorem run_roles (c : Cache) (m : Map) (reads : List Read)
    (h : ∀ r ∈ reads, ∃ ls rs, c r.leftUid = some ls ∧ c r.rightUid = some rs ∧
      ∀ i ∈ ls ++ rs, ∃ a, roles m i = some a ∧ a.id = i) :
    ∃ m', run c m reads = some m' ∧ roles m' = roles m :=
  runRolesProof c m reads h

end Silmaril.Cerberus.Bmc.Preexec.ActionMap.Writes
