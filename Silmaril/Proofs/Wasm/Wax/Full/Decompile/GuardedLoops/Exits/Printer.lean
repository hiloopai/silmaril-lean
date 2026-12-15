module

public import Silmaril.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Syntax
public import Silmaril.Wasm.Wax.Full.Render.Guarded
import Silmaril.Wasm.Wax.Full.Render.Thms
import Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Targets

@[expose] public section

namespace Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Printer

open Silmaril.Wasm.Wax.Full Silmaril.Wasm.Wax.Full.Decompile GuardedLoops GuardedLoops.Exits
open Render.Guarded Fragment.ParseProfile
open GuardedLoops.Source (readLocal update assignment binding)

def expected (n : Nat) (t : Trail) (p : Tree) : Text :=
  ⟨(armWords n p).map PTok.text, bindings p.layout, largestAt t p⟩

theorem readsHere (x l) : reads x (readLocal x l) = true := by
  simp [reads, readLocal, Parse.mkI, Instr.ofDesc]

theorem bareFrame (bs l) : frame? (loop bs l) = some (none, bs) := by
  simp [frame?, loop, update, Parse.mkI, Instr.ofDesc, readsHere, updates]

theorem namedFrame (x z l bs) : frame? (namedBlock x z l bs) = some (some x, bs) := by
  simp [frame?, namedBlock, loop, update, Parse.mkI, Instr.ofDesc, readsHere, updates]

theorem shifted (t : Trail) (x : String) :
    shift t.distance (some x) = (Trail.wrapped t).distance := by
  funext i; cases i <;> rfl

theorem complete {ns p bs} (a : Arm ns p bs) (t : Trail) :
    body? ns t.distance bs = some (expected ns.length t p) := by
  induction a generalizing t with
  | step => rw [body_nil]; rfl
  | exit z v =>
    simp [body_cons, body_nil, frame?, atom?, branchTo, Parse.mkI, Instr.ofDesc, readsHere, (firstBinding ..).mp v,
      Text.then_, expected, armWords, branchWords, largestAt, Tree.layout, bindings, PTok.text, label, canonicalName]
  | before z v _ _ ih =>
    simp [body_cons, frame?, atom?, branchTo, Parse.mkI, Instr.ofDesc, readsHere, (firstBinding ..).mp v, ih,
      Text.then_, expected, armWords, branchWords, largestAt, Tree.layout, PTok.text, label, canonicalName]
  | op a z _ ih =>
    cases a <;> simp [body_cons, frame?, atom?, GuardedLoops.Slots.stmt, assignment, binding,
      Source.dest, Source.rhs, Parse.mkI, Instr.ofDesc, readsHere, ih, Text.then_, expected, armWords,
      largestAt, Tree.layout, bindings, GuardedLoops.Slots.words, Source.piece, Source.introWords, PTok.text, copyK, Nat.add_comm]
  | nest x z l _ _ iq ip =>
    rw [body_cons, namedFrame]
    simp [shifted, iq, ip, expected, Text.then_, Render.Guarded.enclose, delimiters, armWords,
      openWords, intro, Source.head, Tree.layout, largestAt, bindings, PTok.text, label, canonicalName]
  | bare l _ _ iq ip =>
    rw [body_cons, bareFrame]
    simp [show shift t.distance none = (Trail.bare t).distance from rfl, iq, ip, expected,
      Text.then_, Render.Guarded.enclose, delimiters, armWords, intro, Source.head, Tree.layout, largestAt, bindings, PTok.text]

end Silmaril.Proofs.Wasm.Wax.Full.Decompile.GuardedLoops.Exits.Printer
