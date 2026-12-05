module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.Defs
public import Silmaril.Compiler.Core.Verified.ConvInt.Thms
import Silmaril.Proofs.Compiler.Core.GlobalReader

@[expose] public section
namespace Silmaril.Compiler.Core.Verified.GlobalReader
open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit Bmc.GlobalScalarInit.BodyRead
open Silmaril.Compile.Core.Verified
open Silmaril.Logic.Smt (Model)

/-- From the selected wrapper's resolved load application to the caller.
The saved Core label is installed from the wrapper itself. -/
theorem loadToReturn (s : Wrapper.Shape) (file : Program) (labels : Labels) (env : Env)
    (caller : List Frame) (m m' : Mem.Concrete.State) (ptr : Mem.Concrete.Pointer)
    (allocation addr size z lo hi : Int) (converter : Sym) (links : s.Links converter)
    (read : Mem.Concrete.loadTyped (PureEval.tagsOf file m) m (intType s.load.objectAnn) ptr =
      .ok (.integer (.signed .int) z, m'))
    (access : Mem.Concrete.accessTyped (PureEval.tagsOf file m) m (intType s.load.objectAnn) ptr =
      .ok (allocation, addr, size))
    (locations : s.returnLocations m' = true)
    (checked : ConvInt.isConvLoadedInt file s.control.converter = true)
    (bounds : Mem.Concrete.registeredIntegerBounds (PureEval.tagsOf file m') (.signed .int) = some (lo, hi))
    (fits : lo ≤ z ∧ z ≤ hi) :
    PureEval.Reaches file labels (s.loadState env caller m ptr)
      ⟨.value (.loaded (.specified (.integer z))), caller, m'⟩ :=
  Proofs.loadToReturn s file labels env caller m m' ptr allocation addr size z lo hi converter
    links read access locations checked bounds fits

/-- The staged and concrete read agree only under the explicit same-value
concrete load premise. SMT does not establish the contents of memory. -/
theorem stagedLoadToReturn {typed : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Wrapper.Prepared typed converter fn o env) {thread : Nat}
    (g : Smt.Profile p.inner thread) (c : Smt.Staged.Compiled g) {ρ : Model}
    (satisfied : (Smt.Staged.script g c).Holds ρ)
    (file : Program) (labels : Labels) (caller : List Frame) (m m' : Mem.Concrete.State)
    (allocation addr size lo hi : Int)
    (read : Mem.Concrete.loadTyped (PureEval.tagsOf file m) m (intType p.shape.load.objectAnn) p.pointer =
      .ok (.integer (.signed .int) (Bmc.WitnessSmt.readInt ρ Smt.readName), m'))
    (access : Mem.Concrete.accessTyped (PureEval.tagsOf file m) m (intType p.shape.load.objectAnn) p.pointer =
      .ok (allocation, addr, size))
    (locations : p.shape.returnLocations m' = true)
    (checked : ConvInt.isConvLoadedInt file p.shape.control.converter = true)
    (bounds : Mem.Concrete.registeredIntegerBounds (PureEval.tagsOf file m') (.signed .int) = some (lo, hi))
    (fits : lo ≤ Bmc.WitnessSmt.readInt ρ Smt.readName ∧ Bmc.WitnessSmt.readInt ρ Smt.readName ≤ hi) :
    let z := Bmc.WitnessSmt.readInt ρ Smt.readName
    z = p.inner.global.sourceDecl.shape.literal ∧
      PureEval.Reaches file labels (p.shape.loadState (entryEnv p.inner.global env) caller m p.pointer)
        ⟨.value (.loaded (.specified (.integer z))), caller, m'⟩ :=
  Proofs.stagedLoadToReturn p g c satisfied file labels caller m m' allocation addr size lo hi
    read access locations checked bounds fits

/-- Enter the selected wrapper with its installed labels and reach the caller.
The explicit read/access premises are on the memory *after* entry's two
location focuses. The post-load transfer and return retain their location test. -/
theorem stagedEntryToReturn {typed : TypedFile} {converter fn : Sym} {o : Observations} {env : Env}
    (p : Wrapper.Prepared typed converter fn o env) {thread : Nat}
    (g : Smt.Profile p.inner thread) (c : Smt.Staged.Compiled g) {ρ : Model}
    (satisfied : (Smt.Staged.script g c).Holds ρ)
    (file : Program) (labels : Labels) (caller : List Frame) (m m' : Mem.Concrete.State)
    (allocation addr size lo hi : Int)
    (read : Mem.Concrete.loadTyped (PureEval.tagsOf file (p.shape.loadMemory m)) (p.shape.loadMemory m)
      (intType p.shape.load.objectAnn) p.pointer =
        .ok (.integer (.signed .int) (Bmc.WitnessSmt.readInt ρ Smt.readName), m'))
    (access : Mem.Concrete.accessTyped (PureEval.tagsOf file (p.shape.loadMemory m)) (p.shape.loadMemory m)
      (intType p.shape.load.objectAnn) p.pointer = .ok (allocation, addr, size))
    (locations : p.shape.returnLocations m' = true)
    (checked : ConvInt.isConvLoadedInt file p.shape.control.converter = true)
    (bounds : Mem.Concrete.registeredIntegerBounds (PureEval.tagsOf file m') (.signed .int) = some (lo, hi))
    (fits : lo ≤ Bmc.WitnessSmt.readInt ρ Smt.readName ∧ Bmc.WitnessSmt.readInt ρ Smt.readName ≤ hi) :
    let z := Bmc.WitnessSmt.readInt ρ Smt.readName
    z = p.inner.global.sourceDecl.shape.literal ∧
      PureEval.Reaches file labels (p.shape.entryState (entryEnv p.inner.global env) caller m)
        ⟨.value (.loaded (.specified (.integer z))), caller, m'⟩ :=
  Proofs.stagedEntryToReturn p g c satisfied file labels caller m m' allocation addr size lo hi
    read access locations checked bounds fits

end Silmaril.Compiler.Core.Verified.GlobalReader
