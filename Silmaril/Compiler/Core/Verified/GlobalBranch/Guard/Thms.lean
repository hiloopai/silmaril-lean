module

public import Silmaril.Compiler.Core.Verified.GlobalBranch.Guard.Defs
public import Silmaril.Cerberus.Core.SeqReach.Defs
public import Silmaril.Cerberus.Core.MemoryTrace.Defs
public import Silmaril.Cerberus.Mem.InitializedInt.Defs
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard.Entry
import Silmaril.Proofs.Compiler.Core.GlobalBranch.Guard.Arena
import Silmaril.Cerberus.Core.MemoryTrace.Thms

@[expose] public section
namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard

open Core Core.Dynamics
open Silmaril.Compile.Core.Verified.ConvInt (IsInt isConvInt)

/-- Each arm entry contains its corresponding checked store occurrence. This locates
syntax, not a store transition (neither arm has run at the entry endpoint). -/
theorem SelectedPrefix.armSite {c : Capture} {e : Erased c} (s : SelectedPrefix e) (taken : Bool) :
    s.spine.armSites taken = some [(if taken then c.reader.yesPath else c.reader.noPath, .neg, .store .na)] := by
  cases taken
  · exact s.noSite
  · exact s.yesSite

/-- Run an effect-pure operand without memory labels, retaining its diagnostic focus. -/
theorem effectPureLocal (file : Program) (labels : Labels) (ann : List Annot)
    {p : PE} {env : Env} {m : Mem.Concrete.State} {k : List Frame} {v : Val}
    (eval : ∀ mem, Evals file (Core.PureEval.tagsOf file mem) env p v) :
    MemoryTrace.Local file labels false ⟨.effectExpr (.mk ann (.pure p)) env,k,m⟩ []
      ⟨.value v,k,SeqReach.focusMemory ann m⟩ :=
  Proofs.Compiler.Core.GlobalBranch.Guard.effectPureLocal file labels ann eval

/-- From the actual erased entry, there is a Raw derivation to the selected
arm whose entire memory-label subsequence is the single guard load. -/
theorem SelectedPrefix.tracesArm {c : Capture} {e : Erased c} (s : SelectedPrefix e)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr value : Int}
    (initialized : Mem.Concrete.InitializedInt.Holds m id addr value)
    (literalFits : IsInt c.reader.compare) (runtime : isConvInt file c.reader.integerConverter = true) :
    ∃ m', MemoryTrace.Run file labels (e.entry base m id addr) ["Load"] (s.armEntry base m' id addr value) ∧
      Mem.Concrete.InitializedInt.Holds m' id addr value :=
  Proofs.Compiler.Core.GlobalBranch.Guard.tracesArm s file labels base initialized literalFits runtime

/-- From the actual erased procedure entry to the entry of the selected arm,
using the real arenas, weak binders, bound frame, and truth-case continuation.
The arm itself has not run at this endpoint. -/
theorem SelectedPrefix.reachesArm {c : Capture} {e : Erased c} (s : SelectedPrefix e)
    (file : Program) (labels : Labels) (base : Env) {m : Mem.Concrete.State} {id addr value : Int}
    (initialized : Mem.Concrete.InitializedInt.Holds m id addr value)
    (literalFits : IsInt c.reader.compare) (runtime : isConvInt file c.reader.integerConverter = true) :
    let p := s.spine
    let env := extendEnv [(c.projection.global.name, .object (.pointer (.allocated id addr)))] base
    let taken := value == c.reader.compare
    let some₀ := specified (if taken then 0 else 1)
    let env₁ := extendEnv [(p.condition,some₀)] env
    let env₂ := extendEnv [(p.guardSym,Dynamics.boolean taken)] env₁
    let k := [.strongBind p.afterBranchPat p.ret env, .strongBind p.procedurePat p.save env,
      .procedureReturn (Map.ofList (saves e.body).reverse)]
    ∃ m', SeqReach.Reaches file labels (e.entry base m id addr)
        ⟨.effectExpr (if taken then p.yes else p.no) env₂,k,m'⟩ ∧
      Mem.Concrete.InitializedInt.Holds m' id addr value := by
  obtain ⟨m', trace, footprint⟩ := s.tracesArm file labels base initialized literalFits runtime
  exact ⟨m', trace.reaches, footprint⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Guard
