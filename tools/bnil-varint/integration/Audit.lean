module

import Lean
import integration.Bridge

open Lean Silmaril.Machine.BNIL Silmaril.Machine.BNIL.Integration BnilVarint.Integration

run_cmd do
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for decl in [``BnilVarint.Integration.check, ``length_pair, ``put_pair, ``linked_emit, ``execs_iff,
      ``checked_length, ``checked_put, ``checked_execs, ``Agreement.measured_eq_ten_iff] do
    let used ← collectAxioms decl
    logInfo m!"{decl} depends on {used}"
    for name in used do
      unless allowed.contains name do
        throwError "{decl} depends on disallowed axiom {name}"

-- Exercise both directions of every source equivalence with the actual
-- certificate type, including existence, uniqueness and the top-bit case.
example {root : Json} (cert : Certificate root) {l : MemoryLayout} (valid : l.valid = true)
    (tag x sp : UInt64) (s : State) (top : 0x8000000000000000 ≤ x) :
    let c := Invocation.mk tag 3 [x, sp]
    ∀ r, (Ninja.Exec cert.ll l c s r ↔ r = .ok (10, s)) ∧
      (Ninja.Exec cert.ml l c s r ↔ r = .ok (10, s)) ∧
      (Ninja.Exec cert.hl l c s r ↔ r = .ok (10, s)) := by
  have h := checked_length cert.checked cert.len valid tag x sp s
  rw [(Agreement.measured_eq_ten_iff x).mpr top] at h
  exact fun r => ⟨(h.1 r).1, (h.2.1 r).1, (h.2.2 r).1⟩
