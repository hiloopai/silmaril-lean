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

abbrev LetSite (M : MemoryModel) (a : Type) := CoreAdapter.Path × Pattern Sym × E M a

mutual
/-- Actual expression-body let sites, including those under inactive branches. -/
def letSites {M : MemoryModel} {a : Type} (p : CoreAdapter.Path) (e : E M a) : List (LetSite M a) :=
  match e with
  | .mk _ (.let_ pat _ x) => (p, pat, x) :: letSites (CoreAdapter.child p 0) x
  | .mk _ (.bound x) => letSites (CoreAdapter.child p 0) x
  | .mk _ (.wseq _ x y) | .mk _ (.sseq _ x y) | .mk _ (.if_ _ x y) =>
      letSites (CoreAdapter.child p 0) x ++ letSites (CoreAdapter.child p 1) y
  | .mk _ (.par xs) => armLetSites p 0 xs
  | _ => []
termination_by sizeOf e

def armLetSites {M : MemoryModel} {a : Type} (p : CoreAdapter.Path) (i : Nat)
    (xs : List (E M a)) : List (LetSite M a) :=
  match xs with
  | [] => []
  | x :: xs => letSites (CoreAdapter.child p i) x ++ armLetSites p (i + 1) xs
termination_by sizeOf xs
end

open DirectScalarCandidate in
/-- A possible lexical extension at an occurrence, using only matched
bindings from sequence RHS scopes and expression-let bodies. Values are
supplied; this relation evaluates neither the let RHS nor a load. -/
def LocalBindings {M : MemoryModel} {a : Type} (e : E M a) (o : Occurrence M a) (binds : Bindings) : Prop :=
  ∀ b ∈ binds, ∃ pat value bs,
    ((∃ q x y, (q, pat, x, y) ∈ sequenceSites [] e ∧ o ∈ occurrences (CoreAdapter.child q 1) y) ∨
     (∃ q x, (q, pat, x) ∈ letSites [] e ∧ o ∈ occurrences (CoreAdapter.child q 0) x)) ∧
      matchPattern pat value = some bs ∧ b ∈ bs

end Silmaril.Cerberus.Bmc.InitializedPointerEnv
