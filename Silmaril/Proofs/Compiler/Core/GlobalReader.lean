module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.Defs
public import Silmaril.Compiler.Core.Verified.ConvInt.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Dynamics.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Entry.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Wrapper.Thms
import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Smt.Staged.Thms
import Silmaril.Cerberus.Core.BoundSequence.Thms

@[expose] public section
namespace Silmaril.Compiler.Core.Verified.GlobalReader.Proofs
open Silmaril.Cerberus Core Core.Dynamics Bmc.GlobalScalarInit Bmc.GlobalScalarInit.BodyRead
open Silmaril.Compile.Core.Verified
open Silmaril.Logic.Smt (Model)

local macro "advance " h:term : tactic =>
  `(tactic| refine (PureEval.next_reaches (by intro o eq; cases eq) $h).trans ?_)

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
      ⟨.value (.loaded (.specified (.integer z))), caller, m'⟩ := by
  let c := s.control
  let v : Val := .loaded (.specified (.integer z))
  let k := s.returnFrames env caller
  let stack := BoundSequence.frames c.resultPattern (c.transfer () ()) env k
  let accesses : List Access := [⟨k.findSome? (fun | .excluded n => some n | _ => none), [], false, addr, size⟩]
  let current := extendEnv [(c.result, v)] env
  have load : Step file labels (s.loadState env caller m ptr) (.memory "Load")
      ⟨.value v, .annotations accesses :: stack, m'⟩ := by
    apply Step.respond (by intro o eq; cases eq)
    change Respond m (request file labels ⟨_, stack, m⟩) _ _
    rw [BoundSequence.load file labels m m' (intType s.load.objectAnn) ptr _ c.resultPattern
      (c.transfer () ()) env k allocation addr size read access]
    exact .memory
  refine Relation.ReflTransGen.trans (Relation.ReflTransGen.single ⟨.memory "Load", load⟩) ?_
  advance (BoundSequence.finishBound file labels m' v accesses (.strongBind c.resultPattern (c.transfer () ()) env :: k))
  advance (BoundSequence.finishStrong file labels m' v c.resultPattern (c.transfer () ()) env k [(c.result, v)] rfl)
  obtain ⟨runLoc, savedLoc⟩ := Bool.and_eq_true_iff.mp locations
  advance (Wrapper.start_transfer s file labels m' env current caller runLoc)
  refine (ConvInt.specifiedInt_reaches (tyAnn := c.ann.destinationType) _ m' checked bounds fits ?_).trans ?_
  · exact .cons .val (.cons (.sym (ConvInt.lookup_one links.1.symm)) .nil)
  advance (Wrapper.jump_saved s file labels m' env current caller v links.2.1)
  obtain ⟨a, b, d, e⟩ := Wrapper.saved_value s file labels m' current caller v savedLoc links.2.2.1
  advance a
  advance b
  advance d
  exact PureEval.next_reaches (by intro o eq; cases eq) e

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
        ⟨.value (.loaded (.specified (.integer z))), caller, m'⟩ := by
  obtain ⟨_, _, literal, _⟩ := Smt.Staged.readout g c satisfied
  exact ⟨literal, loadToReturn p.shape file labels _ caller m m' p.pointer allocation addr size _ lo hi converter
    ((Wrapper.select_iff _ _ _ _).mp p.selected).2.2.2.2 read access locations checked bounds fits⟩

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
        ⟨.value (.loaded (.specified (.integer z))), caller, m'⟩ := by
  obtain ⟨literal, suffix⟩ := stagedLoadToReturn p g c satisfied file labels caller (p.shape.loadMemory m) m'
    allocation addr size lo hi read access locations checked bounds fits
  exact ⟨literal, (p.entryToLoad file labels caller m).trans suffix⟩

end Silmaril.Compiler.Core.Verified.GlobalReader.Proofs
