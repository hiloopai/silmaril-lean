module

public import Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead.Defs
import Silmaril.Cerberus.Bmc.GlobalScalarInit.Thms
import Silmaril.Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead

open Core Core.Dynamics Preexec InitializedPointers

variable {file : TypedFile} {conversion fn : Sym} {o : Observations} {ambient : Env}

/-- Selection preserves the actual typed declaration, including annotations and action location. -/
theorem loadBody_iff (loc : Loc) (marker : Option Nat) (body : Body) (l : Load) :
    loadBody loc marker body = some l ↔
      l.procedureLoc = loc ∧ l.marker = marker ∧ body = l.body :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.loadBody_iff loc marker body l

theorem select_iff (file : TypedFile) (fn : Sym) (l : Load) :
    select file fn = some l ↔ Matches file fn l :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.select_iff file fn l

/-- Bind the global key, shadowing aliases, and preserve other incoming bindings. -/
theorem entry_lookup (g : Projected) (ambient : Env) (s : Sym) :
    (entryEnv g ambient).lookup s =
      if s.key = g.sourceDecl.name.key then some (value g) else ambient.lookup s :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.entry_lookup g ambient s

/-- The checked initializer's pure return resolves to the value installed
for the global. This does not execute `create`, the converter, or `store`. -/
theorem bind_globs (p : Prepared file conversion fn o ambient) (program : Program) (fuel : Nat) :
    ∃ ptrBinds intBinds,
      matchPattern (pointerPattern p.global) (value p.global) = some ptrBinds ∧
      matchPattern (literalPattern p.global) (DirectScalarCandidate.specifiedInt p.global.sourceDecl.shape.literal) =
        some intBinds ∧
      evalUpdate ∅ (fuel + 1) program (returned p.global) (extendEnv intBinds (extendEnv ptrBinds ambient)) =
        .ok (value p.global) ∧
      (entryEnv p.global ambient).lookup p.global.sourceDecl.name = some (value p.global) :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.bind_globs p.global
    ((GlobalScalarInit.project_iff _ _ _ _).mp p.globalChecked).1 ambient program fuel

/-- The checked operand needs matching lexical keys and the full observed pointer. -/
theorem read_pointer_iff (g : Projected) (l : Load) (env : Env) (f : ObjectFields) :
    readPointer g l env = some f ↔
      l.Keys g ∧ env.lookup l.globalRef = some (value g) ∧ f = fields g :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.read_pointer_iff g l env f

/-- Recover the actual load occurrence and metadata, including what its
address operand evaluates to after matching the weak-sequence pattern. -/
theorem actual_load (p : Prepared file conversion fn o ambient) (program : Program) (fuel : Nat) :
    file.funs.lookup fn = some p.load.declaration ∧
    Bmc.CoreVariadic.occurrences [] p.load.body = [([1], p.load.action)] ∧
    CoreActionMetadata.Classifies p.id p.load.action (p.load.entry p.id) ∧ p.load.Keys p.global ∧
    (∃ binds,
      evalUpdate ∅ (fuel + 1) program (.mk p.load.globalAnn () (.sym p.load.globalRef)) (entryEnv p.global ambient) =
        .ok (value p.global) ∧ matchPattern p.load.pattern (value p.global) = some binds ∧
      evalUpdate ∅ (fuel + 1) program (.mk p.load.pointerAnn () (.sym p.load.pointer))
        (extendEnv binds (entryEnv p.global ambient)) = .ok (value p.global)) ∧
    p.span = p.global.span ∧ p.site = some ⟨.int, p.global.pointer.2.index,
      p.global.observed.lo, p.global.observed.hi⟩ :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.actual_load p program fuel

/-- Keep both prefix rows. Only the ordinary prefix store has same-thread `po` to the body load. -/
theorem carrier (p : Prepared file conversion fn o ambient) (thread : Nat) :
    (p.preexec thread).initialActions = [p.global.action .create] ∧
    (p.preexec thread).actions = [p.global.action .store, p.bodyAction] ∧
    (p.preexec thread).po = [(p.global.aid .store, p.id)] :=
  Proofs.Cerberus.Bmc.GlobalScalarInit.BodyRead.carrier p thread

end Silmaril.Cerberus.Bmc.GlobalScalarInit.BodyRead
