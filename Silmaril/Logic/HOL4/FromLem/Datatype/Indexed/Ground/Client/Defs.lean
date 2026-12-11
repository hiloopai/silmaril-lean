module

public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Client
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Chain.Thms
public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.HOL4
public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator.Defs

/-! # Proposed definitions for a ground HOL4 client

Check Core syntax and resolved symbol identities before choosing any
HOL4 interpretation. The target link and its erasure also cover
primitive slots that have no public Lem name. -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client

open Lem
open Lem.Directives.Linker (insertBody eval_insertBody compareBodiesWith)

section
open Lem.Standard.VerifiedTargets.Emitted (Branch Closed)
variable {F : Core.Fragment}

/-- Observe the proposed interpretation through a closed function. The
result may itself be a function of arbitrarily many pattern variables. -/
structure Probe (r : Core.Ref F 0) where
  result : Core.Ty 0
  test : Closed F (.arr r.type result)
  expected : Closed F result

namespace Probe
variable {r : Core.Ref F 0}

def branch (p : Probe r) : Branch F := ⟨p.result, .app p.test (.global r), p.expected⟩

def uses (p : Probe r) := Lem.ToHOL.refs p.test ++ Lem.ToHOL.refs p.expected

/-- The linked instance satisfies the branches. Taken together, the
tests distinguish all possible interpretations of that instance. -/
structure Determines {D : Core.TypeModel} (M : @Core.Model D F) (ps : List (Probe r)) : Prop where
  solves : ∀ p ∈ ps, p.branch.Holds M
  separates : ∀ x y, (∀ p ∈ ps, p.test.value M Fin.elim0 x = p.test.value M Fin.elim0 y) → x = y

end Probe
end

variable (w : Elaboration.World) (r : Core.Ref w.frag 0)

/-- The equation at one instance of a saved definition. -/
def Defines (t : Core.Term w.frag Fin.elim0 r.type) : Prop :=
  letI := w.types
  t.value w.runtime Fin.elim0 = r.eval w.runtime Fin.elim0

/-- Read the original defining body, keeping every type argument.
Preferred inline replacements do not count as defining equations. -/
def body? (k : Elaboration.Key) : Option {t // Defines w r t} := do
  let ⟨s, c, _, t, ok⟩ ← w.bodyAt k
  (if e : s = r.scheme then by
    subst s
    exact (w.symbolEq _ c r.sym).map fun h =>
      ⟨insertBody r t, @eval_insertBody _ w.types _ _ _ w.runtime r t
        (funext fun δ => (ok δ).symm.trans (congrArg (fun x => w.runtime _ x δ) h.down)) _ _⟩
  else none)

/-- Compare after the shared beta pass. Unsupportable identities fail
closed. No test of equality between semantic values is performed. -/
def matches? (k : Elaboration.Key) (t : Core.Term w.frag Fin.elim0 r.type) :
    Option (PLift (Defines w r t)) := do
  let u ← body? w r k
  let h ← compareBodiesWith (s := ⟨0, r.type⟩) w.symbolEq t u.val
  return ⟨(congrFun (h.down w.types w.runtime) Fin.elim0).trans u.property⟩

variable {O : TypeOps} {B : Library O} {S : Signature O} {F : Core.Fragment}
  {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
  (L : Link B F S) (f : Core.Hom F d.development.world.frag)

/-- A generated name and a closed proposed body at exactly its
instantiated result type. The equation will be judged in the same
signature as every subsequent use. -/
structure Row where
  ref : Core.Ref F 0
  key : Elaboration.Key
  generated : Basic.Lowering.Comparator.generated? d key = some (L.key _ ref.sym)
  rhs : Core.Term F Fin.elim0 ref.type
  checked : (matches? d.development.world (ref.map f) key (rhs.map f)).isSome

def check? (r : Core.Ref F 0) (key : Elaboration.Key) (proposed : Core.Linked F 0 0) :
    Option (Row d L f) := do
  let rhs ← proposed.check Fin.elim0 r.type
  if h : Basic.Lowering.Comparator.generated? d key = some (L.key _ r.sym) ∧
      (matches? d.development.world (r.map f) key (rhs.map f)).isSome then
    return ⟨r, key, h.1, rhs, h.2⟩
  else none

variable {d L f}

/-- A sorted equation in the common target signature. Function-valued
results use HOL equality of functions. -/
def Row.equation (u : Row d L f) : Sentence S :=
  (L.globals [] u.ref).eq (closed L u.rhs)

variable (d L f)

/-- An actual occurrence in the same kernel model at the translated
arguments. This is also the contract for an imported primitive. -/
def Required (K : KernelModel O) (r : Core.Ref F 0) : Prop :=
  letI := d.development.world.types
  AgreesAt L (d.development.world.runtime.reduct f) (K.restrict S) Fin.elim0 r

/-- Close over every input and compare the two named operands directly,
without introducing an equality slot. -/
def comparison {m} {Γ : Core.Ctx 0 m} {a : Core.Ty 0} (x y : Core.Term F Γ a) : Sentence S :=
  closeGround Fin.elim0 Γ fun _ v =>
    ((translate L x v).subst Fin.elim0).eq ((translate L y v).subst Fin.elim0)

/-- Identify an entire monomorphic declaration in a second signature.
Only here does one ground instance determine all uses of a name. -/
def Binds (T : Signature O) (r : Core.Ref F 0) (u : Mapping.Route) : Prop :=
  r.scheme.arity = 0 ∧ L.key _ r.sym = u.target ∧
    d.development.world.lookup u.source = some ⟨r.scheme, f _ r.sym⟩ ∧
    T.lookup u.target = some (scheme B _ (L.covers _ r.sym))

end Silmaril.Logic.HOL4.FromLem.Datatype.Indexed.Ground.Client
