module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Suffix.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.SuffixExecution

public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed

open Core Core.Dynamics
open Silmaril.Compile.Core.Verified.ConvInt

variable {p : TypedProfile.FileProjection}

theorem Selected.suffixEntry_eq (q : Selected p) (base : Env) (id addr : Int) (m : Mem.Concrete.State) :
    q.suffixEntry (slotEnv p base id addr) m = q.erasedSuffix.entry base m id addr :=
  suffixEntryProof q base id addr m

theorem CheckedReader.terminalLinks {c : ReaderContext} {e : Erased c} (s : CheckedReader e)
    {file : Program} {labels : Labels} {base : Env} {id addr old : Int} {m : Mem.Concrete.State}
    (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (integerRuntime : isConvInt file c.reader.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file c.projection.converter c.reader.integerConverter = true) :
    ∃ final, TerminalLinks s file labels base id addr old m final := terminalLinksProof s init integerRuntime loadedRuntime

theorem CheckedSuffix.readerLinks {q : Selected p} (s : CheckedSuffix q) {file : Program} {labels : Labels}
    {base : Env} {id addr old : Int} {m : Mem.Concrete.State}
    (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true) :
    ∃ final, ReaderLinks s file labels base id addr old m final := linksProof s init integerRuntime loadedRuntime

/-- The suffix consumes the value stored by the checked prefix, not the
initializer. The hypotheses check the two linked runtime converters only. -/
theorem CheckedSuffix.complete {q : Selected p} (s : CheckedSuffix q) {file : Program} {labels : Labels} {base : Env}
    {id addr old : Int} {m : Mem.Concrete.State} (init : Mem.Concrete.InitializedInt.Holds m id addr old)
    (integerRuntime : isConvInt file q.suffix.integerConverter = true)
    (loadedRuntime : isConvLoadedIntUsing file p.converter q.suffix.integerConverter = true) :
    ∃ final, Completed q file labels base id addr old m final := completeProof s init integerRuntime loadedRuntime

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed
