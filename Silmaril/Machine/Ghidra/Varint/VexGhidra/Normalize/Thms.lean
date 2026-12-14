module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Normalize.Syntax

import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Normalize.Core
import Silmaril.Proofs.Machine.Ghidra.Varint.VexGhidra.Normalize.Syntax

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

theorem result_iff {m : Mode} {l : Layout} {bs out : List Block}
    (ok : normalize bs = some out) (h : Certified m l bs.length bs)
    (pc : Nat) (g : Guest) (s : State) (r : Except Fault (Guest × State))
    (hr : r ≠ .error .exhausted) :
    (∃ f, execute m bs l f pc g s = r) ↔ (∃ k, execute m out l k pc g s = r) :=
  Proofs.result_iff ok h pc g s r hr

theorem checkedRound (m : Mode) (l : Layout) {src dst : List Block}
    (ok : checkRound src dst) : Compatible m l src dst :=
  Proofs.checkedRound m l ok

theorem checked (m : Mode) (l : Layout) {n : Nat} {bs : List Block}
    (ok : checkRounds n bs) : Certified m l n bs :=
  Proofs.checked m l ok

theorem checked_result_iff (m : Mode) (l : Layout) {bs out : List Block}
    (ok : normalize bs = some out) (safe : checkRounds bs.length bs)
    (pc : Nat) (g : Guest) (s : State) (r : Except Fault (Guest × State))
    (hr : r ≠ .error .exhausted) :
    (∃ f, execute m bs l f pc g s = r) ↔ (∃ k, execute m out l k pc g s = r) :=
  result_iff ok (checked m l safe) pc g s r hr

theorem acceptsRound (tys : List Nat) (pc a z : Nat) (xs ys : List Raw.Stmt) (rest : List Block)
    (ne : pc ≠ a) (ok : xs.all straight) (ha : a < bitMod 64) (hz : z < bitMod 64) :
    let tail := boring a tys ys z :: rest
    checkRound (boring pc tys (xs ++ sync a :: ys) z :: tail)
      (boring pc tys (xs ++ [sync a]) a :: tail) :=
  Proofs.acceptsRound tys pc a z xs ys rest ne ok ha hz
