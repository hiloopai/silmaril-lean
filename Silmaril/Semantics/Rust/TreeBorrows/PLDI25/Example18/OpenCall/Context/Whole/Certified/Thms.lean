module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Plans
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Adequacy

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified

open OpenCall (Program ResultRel)

/-- A finite code certificate gives a physical matcher in any supplied world. -/
theorem pure_closed {target source : Program} {results : ResultRel} {a b : Source.Expr}
    (plan : PurePlan target source results a b) (world : World) :
    Closed target source world results a b :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.pure_closed plan world

/-- Derive the actual lookup contract under any argument-indexed ownership world. -/
theorem installed_lookup {target source : Program} {results : ResultRel} {name : String}
    (installed : Installed target source results name) (world : Source.Result → Source.Result → World) :
    LookupRelAt target source name results results world :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.installed_lookup installed world

/-- Instantiate the Reserved and Active call contracts without changing the caller state. -/
theorem pure_calls {m : PhaseScheduler.Model} (calls : PureCalls m.targetProgram m.sourceProgram m.resultRel) :
    LocalCalls m :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.pure_calls calls

/-- Fill the hole with certified physical evaluation frames, preserving rank. -/
theorem fill {target source : Program} {results : ResultRel} {world : World}
    {a b : Source.Expr} {k l : List Source.Frame} {t s : Sparse.State}
    (wrappers : List.Forall₂ (Wrapper target source results) k l)
    (hole : AtAll target source world results a t b s) :
    AtAll target source world results (Source.fill k a) t (Source.fill l b) s :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.fill wrappers hole

/-- Main dispatches the actual installed wrapper around the allocation and caller. -/
theorem main_match_with {target source : Program} {k l : List Source.Frame}
    (calls : CallsAtEntry target source) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    AtAll target source (EmptyMain.BootWorld target source) Eq
      EmptyMain.startExpr Sparse.empty EmptyMain.startExpr Sparse.empty :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.main_match_with calls wrappers mainT mainS

/-- Local f/g ownership contracts and certified wrappers imply finite pool adequacy. -/
theorem adequacy_with {target source : Program} {k l : List Source.Frame}
    (calls : CallsAtEntry target source) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Adequacy target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.adequacy_with calls wrappers mainT mainS

/-- Finite empty-main adequacy for arbitrary tables with certified nested pure callees and wrappers. -/
theorem adequacy {target source : Program} {k l : List Source.Frame}
    (calls : PureCalls target source Eq) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Adequacy target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.adequacy calls wrappers mainT mainS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified
