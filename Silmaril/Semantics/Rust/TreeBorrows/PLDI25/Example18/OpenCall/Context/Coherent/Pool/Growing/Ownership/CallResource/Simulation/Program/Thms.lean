module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Iris Iris.BI

variable {GF : BundledGFunctors} [Resource GF]
local bi (IProp GF)

theorem init (target source : Table) :
    ⊢ |==> ∃ names : Names, TablesAt (GF := GF) names target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.init target source

theorem table_agree {name : GName} {left right : Table} :
    ⊢ HasTable (GF := GF) name left -∗ HasTable name right -∗ ⌜left = right⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.table_agree

theorem function_token {name : GName} {table : Table} {f : String} {fn : OpenCall.Function}
    (found : denote table f = some fn) :
    HasTable (GF := GF) name table ⊢ HasFunction name f fn :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.function_token found

theorem lookup {name : GName} {table : Table} {f : String} {fn : OpenCall.Function} :
    ⊢ HasTable (GF := GF) name table -∗ HasFunction name f fn -∗ ⌜denote table f = some fn⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.lookup

theorem dispatch {name : GName} {table : Table} {f : String} {fn : OpenCall.Function}
    {pool : Example18.Pool} {slot : Nat} {frames : List Source.Frame} {arg : Source.Result}
    (selected : pool.threads[slot]? = some (.inl (Source.fill frames (OpenCall.callExpr f arg)))) :
    ⊢ HasTable (GF := GF) name table -∗ HasFunction name f fn -∗
      ⌜Concurrent.PoolStep (Entry.Scheduled.Step (denote table)) pool slot
        (pool.replace slot (asThread (Source.fill frames (fn.apply arg))) pool.state)⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.dispatch selected

theorem resolve {names : Names} {target source : Table} {f : String} {fnS : OpenCall.Function}
    {body : OpenCall.Function → OpenCall.Function → IProp GF} :
    ⊢ TablesAt names target source -∗ RelatedTables target source body -∗
      HasFunction names.source f fnS -∗
      ∃ fnT : OpenCall.Function, HasFunction names.target f fnT ∗ body fnT fnS :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.resolve

/-- Dispatch both selected call redexes using source-indexed body ownership.
The body assertion is available at the two physical destinations. -/
theorem dispatch_related {names : Names} {target source : Table} {f : String} {fnS : OpenCall.Function}
    {body : OpenCall.Function → OpenCall.Function → IProp GF} {t s : Example18.Pool} {slot : Nat}
    {kt ks : List Source.Frame} {vt vs : Source.Result}
    (atT : t.threads[slot]? = some (.inl (Source.fill kt (OpenCall.callExpr f vt))))
    (atS : s.threads[slot]? = some (.inl (Source.fill ks (OpenCall.callExpr f vs)))) :
    ⊢ TablesAt names target source -∗ RelatedTables target source body -∗
      HasFunction names.source f fnS -∗
      ∃ fnT : OpenCall.Function, ⌜
        Concurrent.PoolStep (Entry.Scheduled.Step (denote target)) t slot
          (t.replace slot (asThread (Source.fill kt (fnT.apply vt))) t.state) ∧
        Concurrent.PoolStep (Entry.Scheduled.Step (denote source)) s slot
          (s.replace slot (asThread (Source.fill ks (fnS.apply vs))) s.state)⌝ ∗
        body fnT fnS ∗ TablesAt names target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.dispatch_related atT atS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program
