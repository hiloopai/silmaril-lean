module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.Resource

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public

open Silmaril.Semantics.Rust.TreeBorrows.PLDI25
open Example18
open Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership
open Iris Iris.BI Iris.Std.PartialMap
open Iris.Std.LawfulPartialMap
open Iris.BI.BigSepM

attribute [local instance] lexOrd

variable {GF : BundledGFunctors} [Resource GF] [CallResource.Resource GF]
variable {name calls : GName} {table : Table} {c : CallId}
variable {t s t' s' : Sparse.State}
local bi (IProp GF)

/-- The initializer works at any physical states, in particular the empty entry. -/
theorem init (calls : GName) (t s : Sparse.State) :
    ⊢ |==> ∃ name : GName, InterpAt (GF := GF) name calls ∅ t s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.init calls t s

omit [CallResource.Resource GF] in
/-- The persistent token agrees with the registry at its physical call ID. -/
theorem lookup :
    ⊢ Authority (GF := GF) name table -∗ Token name c -∗ ⌜get? table c = some ()⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.lookup

/-- Register a live full empty call fragment and retain arbitrary framed resources. -/
theorem register (fresh : get? table c = none) (frame : IProp GF) :
    ⊢ InterpAt name calls table t s ∗ CallResource.Fragment calls c ∅ ∗ frame ==∗
      InterpAt name calls (Iris.Std.insert table c ()) t s ∗ Token name c ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.register fresh frame

/-- The physical call world and full fragment prove freshness for a live registration.
The call authority entry is retained. -/
theorem register_live {active : CallResource.Table} (frame : IProp GF) :
    ⊢ CallResource.World calls active t s ∗ InterpAt name calls table t s ∗
      CallResource.Fragment calls c ∅ ∗ frame ==∗
      CallResource.World calls active t s ∗ InterpAt name calls (Iris.Std.insert table c ()) t s ∗
      Token name c ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.register_live frame

/-- Transport all registry entries across a physical effect that preserves issued IDs. -/
theorem preserve (target : Preserves t t') (source : Preserves s s') :
    InterpAt (GF := GF) name calls table t s ⊢ InterpAt name calls table t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.preserve target source

/-- Physical InitCall makes only the previously unissued counter live. -/
theorem init_call {pt ps : OpenCall.Program} {et es : Source.Expr}
    (target : Entry.Head pt .initCall t et t' []) (source : Entry.Head ps .initCall s es s' []) :
    InterpAt (GF := GF) name calls table t s ⊢ InterpAt name calls table t' s' :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.init_call target source

/-- Extract the registered linear fragment after physical close and put exact dead/issued
evidence in its place. The caller must use the fragment to delete the call-authority entry. -/
theorem take_closed (target : SuffixStep t (exit c) (.inl afterExit) t')
    (source : SuffixStep s (exit c) (.inl afterExit) s')
    (issuedT : c < t.nextCall) (issuedS : c < s.nextCall) :
    ⊢ InterpAt (GF := GF) name calls table t s -∗ Token name c -∗
      CallResource.Fragment calls c ∅ ∗ InterpAt name calls table t' s' ∗ ⌜Dead t' s' c⌝ :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.take_closed target source issuedT issuedS

/-- EndCall deletes exactly the call entry held by the public registry and
leaves a persistent token backed by the dead/issued interpretation. -/
theorem end_call {active : CallResource.Table}
    (target : SuffixStep t (exit c) (.inl afterExit) t')
    (source : SuffixStep s (exit c) (.inl afterExit) s')
    (issuedT : c < t.nextCall) (issuedS : c < s.nextCall) (frame : IProp GF) :
    ⊢ CallResource.Authority calls active ∗ InterpAt name calls table t s ∗ Token name c ∗ frame ==∗
      CallResource.Authority calls (Iris.Std.delete active c) ∗ InterpAt name calls table t' s' ∗
      Token name c ∗ ⌜Dead t' s' c⌝ ∗ frame :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public.end_call target source issuedT issuedS frame

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Coherent.Pool.Growing.Ownership.CallResource.Public
