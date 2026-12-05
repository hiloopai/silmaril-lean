module

public import Silmaril.Cerberus.Bmc.InitializedPointers.Defs
public import Silmaril.Cerberus.Core.Dynamics.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.InitializedPointerEnv

open Core Core.Dynamics PreexecCat CoreVariadic InitializedPointers

/-- An observation of an existing runtime pointer, not a wire decode or a
check against a memory state's allocation map. -/
def binding : Val → EvaluatedBinding
  | .object (.pointer (.allocated provenance addr)) => .objectPointer ⟨provenance, ⟨addr⟩⟩
  | _ => .other

def snapshot (env : Env) : Snapshot := fun k => (env.lookup ⟨k.1, k.2, .none⟩).map binding

/-- The existing checked projection, with its snapshot derived from Core
lookups. The initializer equality, target size and all body lookups are
still checked, even on paths whose guards will be false. -/
def project {σ : Type} {M : MemoryModel} {a : Type} {param : ScalarParamInit.Parameter}
    {input : ScalarParamInit.ScalarInputs param} {keys : CoreDirectData.InputKeys} {e : E M a}
    (p : InitializedCandidate.Profile σ param input keys e) (env : Env) (t : TargetInt) :
    Option (Projection p (snapshot env) t) := InitializedPointers.project p (snapshot env) t

/-- Only erase the symbol node, as `Dynamics.evalUpdate` accepts a wire pure
operand. The looked-up value itself is a `Dynamics.Val`, not a wire value. -/
def symbolOperand (s : Sym) : PE := .mk [] () (.sym s)

def Marked (keys : CoreDirectData.InputKeys) : AddressOperand → Prop
  | .load s | .store s => keys s.key = true
  | .fence => True

def Framed (keys : CoreDirectData.InputKeys) (binds : Bindings) : Prop :=
  ∀ b ∈ binds, keys b.1.key = false

open DirectScalarCandidate in
/-- A possible lexical extension at an occurrence, using only matched
bindings from named sequence RHS scopes. Values are supplied; this relation
runs neither a sequence nor a load. Both branch arms are checked statically. -/
def LocalBindings {M : MemoryModel} {a : Type} (e : E M a) (o : Occurrence M a) (binds : Bindings) : Prop :=
  ∀ b ∈ binds, ∃ q pat x y value bs,
    (q, pat, x, y) ∈ sequenceSites [] e ∧ o ∈ occurrences (CoreAdapter.child q 1) y ∧
      matchPattern pat value = some bs ∧ b ∈ bs

end Silmaril.Cerberus.Bmc.InitializedPointerEnv
