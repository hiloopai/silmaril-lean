module

public import Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Defs
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Plans
import Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.Caller

public section
namespace Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent

open OpenCall (Program ResultRel)
open Context.Coherent (Relates Lookup Config)

/-- Finite PurePlan certificates have successor-closed physical witnesses in any supplied world. -/
theorem pure_closed {target source : Program} {rel : ResultRel} {a b : Source.Expr}
    (plan : PurePlan target source rel a b) (world : World) :
    Context.Coherent.Closed target source world rel a b :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.pure_closed plan world

/-- Interpret a certified installed callee under its argument-indexed ownership world. -/
theorem installed_lookup {target source : Program} {rel : ResultRel} {name : String}
    (installed : Installed target source rel name) (world : Source.Result → Source.Result → World) :
    Lookup target source name rel rel world :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.installed_lookup installed world

/-- Derive the Reserved and Active coherent contracts from the finite pure certificates. -/
theorem pure_calls {m : PhaseScheduler.Model} (calls : PureCalls m.targetProgram m.sourceProgram m.resultRel) :
    LocalCalls m :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.pure_calls calls

/-- The original body certificates also give pure plans when the empty harness permits no external writes. -/
theorem pure_of_tables {target source : Program} {rel : ResultRel}
    (tables : CallTables target source EmptyMain.noWrites Eq rel) : PureCalls target source rel :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.pure_of_tables tables

/-- Certified stacks of wrappers preserve coherence of the filled physical program. -/
theorem fill {target source : Program} {world : World} {rel : ResultRel} {k l : List Source.Frame}
    {t s : Config} (wrappers : List.Forall₂ (Wrapper target source rel) k l)
    (hole : Relates target source world rel t s) :
    Relates target source world rel (Source.fill k t.1, t.2) (Source.fill l s.1, s.2) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.fill wrappers hole

/-- Compose the Reserved and Active call witnesses across activation and the checked cleanup. -/
theorem caller_tail {m : PhaseScheduler.Model} (calls : LocalCalls m)
    (argsF : m.resultRel m.argFT m.argFS) (argsG : m.resultRel m.argGT m.argGS)
    (outside : ∀ p, m.allowed p → p.location.1 ≠ m.loc.1)
    (zero : m.scalarRel (.integer 0) (.integer 0)) (empty : m.resultRel (.val []) (.val []))
    {t s : Sparse.State} (beforeF : Reserved m t s) :
    Relates m.targetProgram m.sourceProgram (CallerWorld m.targetProgram m.sourceProgram m.scalarRel) m.resultRel
      (Entry.beforeF m.cell m.call m.argFT m.argGT true, t)
      (Entry.beforeF m.cell m.call m.argFS m.argGS false, s) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.caller_tail calls argsF argsG outside zero empty beforeF

/-- Build a coherent witness from the actual empty-main dispatch and the local ownership contracts. -/
theorem main_match_with {target source : Program} {k l : List Source.Frame}
    (calls : CallsAtEntry target source) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Relates target source (EmptyMain.BootWorld target source) Eq
      (EmptyMain.startExpr, Sparse.empty) (EmptyMain.startExpr, Sparse.empty) :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.main_match_with calls wrappers mainT mainS

/-- Coherent call ownership gives finite observations and fair divergence transfer from empty main. -/
theorem adequacy_with {target source : Program} {k l : List Source.Frame}
    (calls : CallsAtEntry target source) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Adequacy target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.adequacy_with calls wrappers mainT mainS

/-- The original certified pure interface supplies the coherent singleton adequacy theorem. -/
theorem adequacy {target source : Program} {k l : List Source.Frame}
    (calls : PureCalls target source Eq) (wrappers : List.Forall₂ (Wrapper target source Eq) k l)
    (mainT : MainLookup target k true) (mainS : MainLookup source l false) :
    Adequacy target source :=
  Silmaril.Proofs.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent.adequacy calls wrappers mainT mainS

end Silmaril.Semantics.Rust.TreeBorrows.PLDI25.Example18.OpenCall.Context.Whole.Certified.Coherent
