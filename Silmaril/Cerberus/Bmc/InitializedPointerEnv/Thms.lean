module

public import Silmaril.Cerberus.Bmc.InitializedPointerEnv.Defs
import Silmaril.Proofs.Cerberus.Bmc.InitializedPointerEnv.Correctness

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedPointerEnv

open Core Core.Dynamics PreexecCat CoreVariadic InitializedPointers
open DirectScalarCandidate (sequenceSites)

variable {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
  {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
  {p : InitializedCandidate.Profile σ param input keys e} {env : Env} {t : TargetInt}

/-- The snapshot is a read of the same runtime binding, keyed by `Sym.key`. -/
theorem snapshot_iff (env : Env) (s : Sym) (f : ObjectFields) :
    snapshot env s.key = some (.objectPointer f) ↔
      env.lookup s = some (.object (.pointer (.allocated f.provenance f.address.index))) :=
  Proofs.Cerberus.Bmc.InitializedPointerEnv.snapshot_iff env s f

/-- The successful projection checks the entire incoming parameter pointer. -/
theorem parameter_lookup (c : Projection p (snapshot env) t) :
    env.lookup param.binder = some (.object (.pointer (.allocated (p.row.pointer.1 : Int) p.row.pointer.2.index))) :=
  (snapshot_iff env param.binder (initializerFields p.row)).mp c.parameter_eq

/-- This is the existing Core symbol evaluator, not an evaluation of the
surrounding action or its memory effects. -/
theorem eval_symbol_iff (env : Env) (ptr : Sym) (file : Program) (fuel : Nat) (f : ObjectFields) :
    evalUpdate ∅ (fuel + 1) file (symbolOperand ptr) env = .ok (.object (.pointer (.allocated f.provenance f.address.index))) ↔
      snapshot env ptr.key = some (.objectPointer f) :=
  Proofs.Cerberus.Bmc.InitializedPointerEnv.eval_symbol_iff env ptr file fuel f

/-- An actual base-pattern match extends only its own key, including when
the supplied bound value is Boolean or a loaded integer. This does not
admit Boolean let syntax to the strict initialized generator. -/
theorem named_scope_frame (env : Env) (ptr binder : Sym) (ann : List Annot) (ty : BaseType) (value : Val)
    (binds : Bindings) (h : matchPattern (.mk ann (.base (some binder, ty))) value = some binds)
    (hne : ptr.key ≠ binder.key) : (extendEnv binds env).lookup ptr = env.lookup ptr :=
  Proofs.Cerberus.Bmc.InitializedPointerEnv.named_scope_frame env ptr binder ann ty value binds h hne

/-- A match at a retained sequence site contributes bindings only in its right child. -/
theorem LocalBindings.matched {o : Occurrence M a} {q : CoreAdapter.Path} {pat : Pattern Sym} {x y : E M a}
    {value : Val} {binds : Bindings} (hs : (q, pat, x, y) ∈ sequenceSites [] e)
    (ho : o ∈ occurrences (CoreAdapter.child q 1) y) (hm : matchPattern pat value = some binds) :
    LocalBindings e o binds :=
  fun _ hb => ⟨q, pat, x, y, value, binds, hs, ho, hm, hb⟩

/-- A retained signed-int memory operand evaluates to the projected runtime
pointer in an incoming environment extended by matched bindings belonging
to its lexical scope. Strict `Link` proves that neither the local integer
binder nor any other retained named sequence can write a marked pointer key.
This is static, even for a false-guard occurrence; no load result is inferred. -/
theorem retained_resolves (c : Projection p (snapshot env) t) (i : Vertex p.body.metadata.preexec)
    (o : Occurrence M a) (ptr : Sym) (ho : (occurrences [] e)[i.val]? = some o)
    (hp : operand o.2 = some (.load ptr) ∨ operand o.2 = some (.store ptr))
    (binds : Bindings) (hb : LocalBindings e o binds) :
    ∃ fields, c.cells i = .memory fields ∧ keys ptr.key = true ∧
      env.lookup ptr = some (.object (.pointer (.allocated fields.provenance fields.address.index))) ∧
      ∀ fuel file, evalUpdate ∅ (fuel + 1) file (symbolOperand ptr) (extendEnv binds env) =
        .ok (.object (.pointer (.allocated fields.provenance fields.address.index))) :=
  Proofs.Cerberus.Bmc.InitializedPointerEnv.retained_resolves c i o ptr ho hp binds hb

end Silmaril.Cerberus.Bmc.InitializedPointerEnv
