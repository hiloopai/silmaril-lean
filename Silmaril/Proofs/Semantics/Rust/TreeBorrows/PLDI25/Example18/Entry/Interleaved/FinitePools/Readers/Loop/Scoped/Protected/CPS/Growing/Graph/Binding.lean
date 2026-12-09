module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall (ScalarRel seq)
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph

theorem capturedStores_template (names : Helpers) (name : String) (sites : List Sparse.Place) :
    Template names (capturedStores name sites) := by
  induction sites with
  | nil => exact .var name
  | cons p _ ih => exact .letE (.write (.place p) (.var name)) ih

theorem capturedStores_bind (name : String) (sites : List Sparse.Place) (v : Sparse.Scalar) :
    (capturedStores name sites).bindResult (some name) (.val [v]) =
      sites.foldr (fun p rest => seq (Callee.store p v) rest) (.val [v]) := by
  induction sites with
  | nil => simp [capturedStores, Expr.bindResult, Expr.subst.eq_1, Result.toExpr]
  | cons p rest ih =>
    simpa only [capturedStores, Expr.bindResult, Option.elim, seq, Callee.store, List.foldr_cons,
      Expr.subst.eq_13, Expr.subst.eq_10, Expr.subst.eq_18, Expr.subst.eq_1, Result.toExpr,
      eq_self, ite_true, reduceCtorEq, ite_false] using
        congrArg (fun k => seq (Callee.store p v) k) ih

theorem capturedStores_body {names : Helpers} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    (name : String) {sites : List Sparse.Place} {v w : Sparse.Scalar} (values : rel v w)
    (allowed : ∀ p ∈ sites, writes p) :
    Body names reads writes rel
      ((capturedStores name sites).bindResult (some name) (.val [v]))
      ((capturedStores name sites).bindResult (some name) (.val [w])) := by
  rw [capturedStores_bind, capturedStores_bind]
  induction sites with
  | nil => exact .flat (.ret values)
  | cons p rest ih =>
    exact .store (allowed p (by simp)) values (ih (fun q found => allowed q (List.mem_cons_of_mem p found)))

theorem bind_captured_stores {names : Helpers} {reads writes : Sparse.Place → Prop} {rel : ScalarRel}
    {a b : Source.Expr} (head : Body names reads writes rel a b) (name : String)
    {sites : List Sparse.Place} (allowed : ∀ p ∈ sites, writes p) :
    Body names reads writes rel (.letE (some name) a (capturedStores name sites))
      (.letE (some name) b (capturedStores name sites)) :=
  .letResult head (capturedStores_template names name sites) (capturedStores_template names name sites)
    (fun values => capturedStores_body name values allowed)

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.Entry.Interleaved.FinitePools.Readers.Loop.Scoped.Protected.CPS.Growing.Graph
