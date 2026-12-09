module

public import Silmaril.Machine.SQLite.Limits.Adapter.Compile.Defs

public section

namespace Silmaril.SQLite.Limits.Adapter.Compile.Proofs

open Silmaril.Machine.SQLite.VirtualMachine.Writable.Compile (Stmt)

private theorem foldl_within :
    ∀ (acc : FragmentMetrics) (stmts : List Stmt) (p : LimitProfile),
    WithinLimits acc p →
    (∀ (s : Stmt), s ∈ stmts → WithinLimits (measureStmt s) p) →
    WithinLimits (stmts.foldl (fun (a : FragmentMetrics) (s : Stmt) => a.merge (measureStmt s)) acc) p
  | _acc, [], _, hacc, _ => hacc
  | acc, s :: rest, p, hacc, hall =>
    foldl_within (FragmentMetrics.merge acc (measureStmt s)) rest p
      (Silmaril.SQLite.Limits.WithinLimits.merge hacc (hall s List.mem_cons_self))
      (fun s' hs' => hall s' (List.mem_cons_of_mem s hs'))

theorem scriptWithinLimits_of_all {stmts : List Stmt} {p : LimitProfile}
    (hall : ∀ (s : Stmt), s ∈ stmts → WithinLimits (measureStmt s) p) :
    WithinLimits (measureScript stmts) p :=
  foldl_within FragmentMetrics.empty stmts p (WithinLimits.empty p) hall

end Silmaril.SQLite.Limits.Adapter.Compile.Proofs
