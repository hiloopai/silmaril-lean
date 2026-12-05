module

import Silmaril.Cerberus.Bmc.ConcreteSelection.Thms
meta import Silmaril.Cerberus.Bmc.ScopedBody.Defs
meta import Silmaril.Cerberus.Codec.Mem.Defs

namespace Silmaril.Tests.Cerberus.BmcConcreteSelection

open Silmaril.Cerberus
open Core.Dynamics
open Bmc.ConcreteSelection Bmc.Preexec

private def s : Sym := ⟨⟨[]⟩, 3, .id "b"⟩
private def sRef : Sym := ⟨⟨[]⟩, 3, .id "use of b"⟩
private def outer : Bmc.CoreGuard.Bindings Sym Unit := fun _ => none
private def fence : TypedBody := .mk [] (.action (.mk .pos (.mk .unknown () (.fence .seqCst))))
private def expr : TypedBody := .mk [] (.let_ (.mk [] (.base (some s, .boolean)))
  (.mk [] .boolean (.val .true)) (.mk [] (.if_ (.mk [] .boolean (.sym sRef)) fence fence)))
private def leaf : Leaves := fun p _ => match p with
  | [0, 0] => some ⟨10, "selected"⟩
  | [0, 1] => some ⟨20, "inactive"⟩
  | _ => none
private def deps : DependencyCandidates := ⟨[], [], []⟩

-- Independently evaluate the actual let RHS and subsequent predicate. The
-- program is irrelevant to this fixture (no calls or implementation constants).
private theorem concrete (file : Program) (fuel : Nat) : Collects leaf file (fuel + 1) ∅ [] expr [10] := by
  apply Collects.let_ (val := true) (bs := [(s, .true)])
  · exact ⟨_, .true_ [], rfl⟩
  · rfl
  · apply Collects.branch (takeThen := true)
    · refine ⟨_, .sym [] sRef, ?_⟩
      have h : (extendEnv [(s, .true)] ∅).lookup sRef = some .true :=
        Map.lookup_insert s (.true : Val) ∅
      simp [evalUpdate, h, boolean]
      rfl
    · exact .action (a := ⟨10, "selected"⟩) rfl rfl

#guard match Bmc.ScopedBody.lowerPreexec outer leaf expr deps with
  | .ok p => ids p == [10, 20] && (ids p).filter (activeB p ()) == [10]
  | .error _ => false

-- Compare the independent concrete derivation with successful generation via
-- the general theorem, not just via the executable activity test above.
example (file : Program) (out : Preexecution Unit)
    (h : Bmc.ScopedBody.lowerPreexec outer leaf expr deps = .ok out) (id : ActionId) :
    id ∈ (ids out).filter (activeB out ()) ↔ id = 10 := by
  obtain ⟨_, n, hn⟩ := active_ids outer leaf expr deps out h
  obtain ⟨xs, hx, hm⟩ := hn file ∅ () (n + 1) (by omega) (by simp [outer])
  rw [collects_unique hx (concrete file n)] at hm
  simpa using (hm id).symm

end Silmaril.Tests.Cerberus.BmcConcreteSelection
