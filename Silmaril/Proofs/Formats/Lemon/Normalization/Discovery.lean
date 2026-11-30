module
public import Silmaril.Formats.Lemon.Table.Runtime.Normalize.Certificate.Discovery.Defs

namespace Silmaril.Proofs.Formats.Lemon.Normalization.Discovery

open Silmaril.Formats.Lemon.Table (Grammar)
open Silmaril.Formats.Lemon.Table.Construction (Witness)
open Silmaril.Formats.Lemon.Table.Runtime.Normalization (StateOrder)
open Silmaril.Formats.Lemon.Table.Runtime.Normalization.Discovery

public theorem run_append (grammar : Grammar) (lr : Witness) (order original : StateOrder)
    (left right : Nat) (cursor : Cursor) :
    run grammar lr order original (left + right) cursor =
      (run grammar lr order original left cursor).bind (run grammar lr order original right) := by
  induction left generalizing cursor with
  | zero => simp [Nat.zero_add, run]
  | succ left ih =>
    rw [Nat.succ_add]
    simp only [run, Option.bind_assoc]
    exact congrArg (fun f => (step grammar lr order original cursor).bind f) (funext ih)

public theorem reach_run {grammar : Grammar} {lr : Witness} {order original : StateOrder}
    {first last : Cursor} (path : Reach grammar lr order original first last) :
    ∃ steps, run grammar lr order original steps first = some last := by
  induction path with
  | segment checked => exact ⟨_, checked⟩
  | trans _ _ left right =>
    obtain ⟨n, hn⟩ := left
    obtain ⟨m, hm⟩ := right
    exact ⟨n + m, (run_append grammar lr order original n m _).trans
      ((congrArg (fun out => out.bind (run grammar lr order original m)) hn).trans hm)⟩

end Silmaril.Proofs.Formats.Lemon.Normalization.Discovery
