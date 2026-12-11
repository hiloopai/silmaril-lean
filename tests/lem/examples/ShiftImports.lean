module

import Silmaril.Logic.Lem.Library.Word.Compatibility.Thms
import tests.lem.standard.Supplements
meta import Lean.Util.CollectAxioms
meta import Silmaril.Logic.Lem.Library.Word.Compatibility.Thms
meta import tests.lem.standard.Supplements

/-! # PPC client equations with every import and the checkpoint's exact supplies -/

namespace Silmaril.Logic.Lem.Tests.Shifts
open Library.Word.Compatibility Elaboration
open Library.Lists Tests.Supplements

private theorem delegates (p : Lem.Standard.Prepared .isabelle) (add : List String)
    (u : Unfoldr.Supply outside) :
    let cfg := setup add u .isabelle p
    Delegates cfg.prepared cfg.rules := by
  simp only [setup]
  split
  next h =>
    rintro w s l x a pub v _ ((h | h) | ⟨cs, h | h⟩)
    · have bad := h.2.1
      cases bad
    · exact Or.inl h
    · exact h.elim
    · exact Or.inr ⟨cs, h⟩
  next h => exact fun _ _ _ _ _ _ _ _ e => e

private def name (n : String) : Key := ["ShiftClient", n]

private def Recovered (ss : Sources) (profile : Standard.Profile .isabelle)
    (u : Unfoldr.Supply outside) : Prop :=
  ∃ fs, parseSources ss = .ok fs ∧
    ∃ p, Standard.prepare .isabelle fs (profile := profile) = .ok p ∧
      let cfg := setup (extras .isabelle (ss.map Prod.fst)) u .isabelle p
      ∃ b, linkSourcesWith cfg.rules cfg.prepared.types cfg.hooks ss = .ok b ∧
        ∃ (a : Client cfg.prepared b.development .arithmetic (name "signed"))
          (l : Client cfg.prepared b.development .right (name "unsigned")),
          ∀ count x, read cfg.prepared b.development a.binding count x =
            read cfg.prepared b.development l.binding count x ↔ count.toNat = 0 ∨ x.msb = false

private def recover (ss : Sources) (profile : Standard.Profile .isabelle)
    (u : Unfoldr.Supply outside) : Check (PLift (Recovered ss profile u)) :=
  match parsed : parseSources ss with
  | .error e => .error e
  | .ok fs =>
    match ready : Standard.prepare .isabelle fs (profile := profile) with
    | .error e => .error e
    | .ok p =>
      let cfg := setup (extras .isabelle (ss.map Prod.fst)) u .isabelle p
      match linked : linkSourcesWith cfg.rules cfg.prepared.types cfg.hooks ss with
      | .error e => .error e
      | .ok b =>
        let get := client? cfg.prepared b.development (delegates p _ u)
        if (Shallow.value? b.development (name "reversed") ⟨0, ty⟩).isNone then
          reject default "missing negative control"
        else if (get .arithmetic (name "unsigned")).isSome || (get .arithmetic (name "reversed")).isSome then
          reject default "accepted a different operator or operand order"
        else
          match get .arithmetic (name "signed"), get .right (name "unsigned") with
          | some a, some l =>
            .ok ⟨fs, parsed, p, ready, b, linked, a, l, agree_iff cfg.prepared b.development a l⟩
          | _, _ => reject default "did not recover both named client equations"

private def verify (ss : Sources) : Check (PLift (Recovered ss
    (options (extras .isabelle (ss.map Prod.fst)) (Lem.Standard.mathematical .isabelle)
      Library.Word.Configuration.release)
    ⟨Unfoldr.table outside, rfl⟩)) :=
  (recover ss (profile .isabelle (ss.map Prod.fst)) guarded).map
    fun ⟨h⟩ => ⟨by rw [profile_eq] at h; exact h⟩

private def hol (ss : Sources) : Check Unit :=
  match parseSources ss with
  | .error e => .error e
  | .ok fs =>
    let paths := ss.map Prod.fst
    match Standard.prepare .hol fs (profile := profile .hol paths) with
    | .error e => .error e
    | .ok p =>
      let cfg := setup (extras .hol paths) guarded .hol p
      (linkSourcesWith cfg.rules cfg.prepared.types cfg.hooks ss).map fun _ => ()

run_elab do
  for n in [``verify, ``Client.targets, ``agree_iff, ``Library.Word.Shift.right_eq_iff] do
    for a in ← Lean.collectAxioms n do
      unless [``propext, ``Classical.choice, ``Quot.sound].contains a do
        throwError "{n} uses unexpected axiom {a}"

end Silmaril.Logic.Lem.Tests.Shifts

open Silmaril.Logic.Lem.Tests.Shifts in
public def main (args : List String) : IO Unit := do
  let root :: paths := args | throw (IO.userError "expected directory and paths")
  let ss ← paths.mapM fun (path : String) => do pure (path, ← IO.FS.readFile (System.FilePath.mk root / path))
  let other := Task.spawn fun _ => hol ss
  match verify ss with
  | .error e => throw (IO.userError (toString e))
  | .ok _ => IO.println s!"Verified Isabelle shift clients with {ss.length} complete files"
  match other.get with
  | .ok _ => throw (IO.userError "unexpected HOL4 shift")
  | .error e =>
    unless some e.span.start.file == paths.head? && e.span.start.line == 3 &&
        e.message == "unavailable on the selected target: [\"BitwiseCompatibility\", \"asr\"]" do
      throw (IO.userError (toString e))
    IO.println s!"HOL4 rejected the client at {e}"
