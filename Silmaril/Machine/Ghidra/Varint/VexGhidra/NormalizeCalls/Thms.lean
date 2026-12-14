module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls.Defs

import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls.Core

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.NormalizeCalls
open Calls

theorem projection (n : Nat) (bs : List Block) :
    raw (rounds n bs) = Normalize.rounds n (raw bs) :=
  Proofs.projection n bs

theorem raw_normalize (bs : List Block) :
    (normalize bs).map raw = Normalize.normalize (raw bs) :=
  Proofs.raw_normalize bs

theorem simulate {l : Codec.Layout} {src dst : List Block} (h : Compatible l src dst)
    (f : Nat) (s : Machine) :
    ∃ k, f ≤ k ∧ k ≤ 2*f ∧ execute l dst k s = execute l src f s :=
  Proofs.simulate h f s

theorem round_iff {l : Codec.Layout} {src dst : List Block} (h : Compatible l src dst)
    (s : Machine) (r : Except Error Machine) (hr : r ≠ .error (.vex .exhausted)) :
    (∃ f, execute l src f s = r) ↔ (∃ k, execute l dst k s = r) :=
  Proofs.round_iff h s r hr

theorem result_iff {l : Codec.Layout} {bs out : List Block}
    (ok : normalize bs = some out) (h : Certified l bs.length bs)
    (s : Machine) (r : Except Error Machine) (hr : r ≠ .error (.vex .exhausted)) :
    (∃ f, execute l bs f s = r) ↔ (∃ k, execute l out k s = r) :=
  Proofs.result_iff ok h s r hr

theorem splitStep {l : Codec.Layout} {tail : Block} {xs : List Vex.Raw.Stmt}
    {s t : Machine} (valid : l.valid) (ip : tail.raw.ipOffset = Vex.offRIP)
    (lo : s.guest.rip < Vex.bitMod 64) (hi : tail.raw.address < Vex.bitMod 64)
    (ready : Ready l tail xs s t) :
    step l (prefixBlock s.guest.rip xs tail) s = .ok t ∧
    step l tail t = step l (joined s.guest.rip xs tail) s :=
  Proofs.splitStep valid ip lo hi ready
