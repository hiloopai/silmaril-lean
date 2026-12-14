module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Defs

import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Normalize.Core

public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize
open Vex
open Codec (Layout State)
open Raw (Block)

theorem addresses (n : Nat) (bs : List Block) :
    (rounds n bs).map Block.address = bs.map Block.address :=
  Proofs.addresses n bs

theorem shape {bs out : List Block} (h : normalize bs = some out) :
    admissible bs ∧ admissible out ∧ separated out ∧
    out.map Block.address = bs.map Block.address :=
  Proofs.shape h

theorem simulate {m : Mode} {l : Layout} {src dst : List Block}
    (h : Compatible m l src dst) (f pc : Nat) (g : Guest) (s : State) :
    ∃ k, f ≤ k ∧ k ≤ 2*f ∧ execute m dst l k pc g s = execute m src l f pc g s :=
  Proofs.simulate h f pc g s

theorem preservation {m : Mode} {l : Layout} {bs out : List Block}
    (ok : normalize bs = some out) (h : Certified m l bs.length bs)
    (f pc : Nat) (g : Guest) (s : State) :
    ∃ k, f ≤ k ∧ k ≤ 2^bs.length*f ∧ execute m out l k pc g s = execute m bs l f pc g s :=
  Proofs.preservation ok h f pc g s

theorem idempotent {bs out : List Block} (h : normalize bs = some out) :
    normalize out = some out :=
  Proofs.idempotent h

theorem disjoint {bs out : List Block} (ok : normalize bs = some out)
    {b c : Block} (hb : b ∈ out) (hc : c ∈ out) (lt : b.address < c.address) :
    ∃ e, stop b = some e ∧ e ≤ c.address :=
  Proofs.disjoint ok hb hc lt
