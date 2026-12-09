module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program.Defs

public section
namespace Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program
open Example18
open OpenCall (Function callExpr)
open Iris Iris.BI

variable {GF : BundledGFunctors} [Resource GF]
local bi (IProp GF)

theorem init (target source : Table) :
    ⊢ |==> ∃ names : Names, TablesAt (GF := GF) names target source := by
  imod (iOwn_alloc (GF := GF) (F := constOF (Agree (DiscreteO Table)))
    (toAgree ⟨target⟩) Agree.toAgree_valid) with ⟨%nt, ht⟩
  imod (iOwn_alloc (GF := GF) (F := constOF (Agree (DiscreteO Table)))
    (toAgree ⟨source⟩) Agree.toAgree_valid) with ⟨%ns, hs⟩
  imodintro
  iexists ⟨nt, ns⟩
  iunfold TablesAt
  iunfold HasTable
  iframe ht hs

theorem table_agree {name : GName} {left right : Table} :
    ⊢ HasTable (GF := GF) name left -∗ HasTable name right -∗ ⌜left = right⌝ := by
  iunfold HasTable
  iintro hleft hright
  icombine hleft hright gives %valid
  exact pure_intro (congrArg DiscreteO.car (toAgree_op_valid_iff_eq.mp valid))

theorem function_token {name : GName} {table : Table} {f : String} {fn : Function}
    (found : denote table f = some fn) :
    HasTable (GF := GF) name table ⊢ HasFunction name f fn := by
  iintro h
  iunfold HasFunction
  iexists table
  iframe h %found

theorem lookup {name : GName} {table : Table} {f : String} {fn : Function} :
    ⊢ HasTable (GF := GF) name table -∗ HasFunction name f fn -∗ ⌜denote table f = some fn⌝ := by
  iintro tableOwn fnOwn
  iunfold HasFunction at fnOwn
  icases fnOwn with ⟨%other, %found, otherOwn⟩
  ihave %equal := table_agree $$ tableOwn otherOwn
  exact pure_intro (equal.symm ▸ found)

theorem dispatch {name : GName} {table : Table} {f : String} {fn : Function}
    {pool : Example18.Pool} {slot : Nat} {frames : List Source.Frame} {arg : Source.Result}
    (selected : pool.threads[slot]? = some (.inl (Source.fill frames (callExpr f arg)))) :
    ⊢ HasTable (GF := GF) name table -∗ HasFunction name f fn -∗
      ⌜Concurrent.PoolStep (Entry.Scheduled.Step (denote table)) pool slot
        (pool.replace slot (asThread (Source.fill frames (fn.apply arg))) pool.state)⌝ := by
  iintro tableOwn fnOwn
  ihave %found := lookup $$ tableOwn fnOwn
  exact pure_intro (.run selected ⟨_, ⟨frames, _, _, rfl, rfl,
    .inl (.entry (.openCall (.pure (.callPS found))))⟩, rfl⟩)

theorem resolve {names : Names} {target source : Table} {f : String} {fnS : Function}
    {body : Function → Function → IProp GF} :
    ⊢ TablesAt names target source -∗ RelatedTables target source body -∗
      HasFunction names.source f fnS -∗
      ∃ fnT : Function, HasFunction names.target f fnT ∗ body fnT fnS := by
  iintro ⟨#targetOwn, #sourceOwn⟩ related fnSOwn
  ihave %foundS := lookup $$ sourceOwn fnSOwn
  iunfold RelatedTables at related
  icases related with #related
  icases related $$ %f %fnS %foundS with ⟨%fnT, %foundT, contract⟩
  iexists fnT
  iframe contract
  iapply (function_token foundT) $$ targetOwn

/-- Dispatch both selected call redexes using source-indexed body ownership.
The body assertion is available at the two physical destinations. -/
theorem dispatch_related {names : Names} {target source : Table} {f : String} {fnS : Function}
    {body : Function → Function → IProp GF} {t s : Example18.Pool} {slot : Nat}
    {kt ks : List Source.Frame} {vt vs : Source.Result}
    (atT : t.threads[slot]? = some (.inl (Source.fill kt (callExpr f vt))))
    (atS : s.threads[slot]? = some (.inl (Source.fill ks (callExpr f vs)))) :
    ⊢ TablesAt names target source -∗ RelatedTables target source body -∗
      HasFunction names.source f fnS -∗
      ∃ fnT : Function, ⌜
        Concurrent.PoolStep (Entry.Scheduled.Step (denote target)) t slot
          (t.replace slot (asThread (Source.fill kt (fnT.apply vt))) t.state) ∧
        Concurrent.PoolStep (Entry.Scheduled.Step (denote source)) s slot
          (s.replace slot (asThread (Source.fill ks (fnS.apply vs))) s.state)⌝ ∗
        body fnT fnS ∗ TablesAt names target source := by
  iintro ⟨#targetOwn, #sourceOwn⟩ related #fnSOwn
  ihave #pair : TablesAt names target source $$ []
  · iunfold TablesAt
    iframe targetOwn sourceOwn
  icases resolve $$ pair related fnSOwn with ⟨%fnT, fnTOwn, contract⟩
  ihave %stepT := dispatch atT $$ targetOwn fnTOwn
  ihave %stepS := dispatch atS $$ sourceOwn fnSOwn
  iexists fnT
  iunfold TablesAt
  iframe contract targetOwn sourceOwn
  exact pure_intro ⟨stepT, stepS⟩

end Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Simulation.Program
