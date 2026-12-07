module

public import Mathlib.Data.Nat.Pairing
public import Silmaril.Compiler.Core.Verified.GlobalBranch.Prefixed.Chain.Generic.GuardJoin.Structural.Defs
public import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Taint.Inline.Defs

@[expose] public section

namespace Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence

open Core CoreAdapter Core.Dynamics Producer Preexec WitnessSmt
open Silmaril.Compiler.Core.Verified.GlobalReader

/-- Normalized local UID, shared by actual effect children and their registered
virtual children. It is not the pin's numeric UID. -/
def pathCode : Path → Nat
  | [] => 0
  | x :: xs => Nat.pair x (pathCode xs) + 1

def uid (p : Path) : Option Nat := some (pathCode p)

/-- A local alpha-name determined by the enclosing effect occurrence, the pure
occurrence within it and the callee binder occurrence. The digest must be
reserved by the caller if freshness relative to original symbols is needed. -/
def binder (digest : Digest) (effect purePath binderPath : Path) (x : Sym) : Sym :=
  ⟨digest, Nat.pair (pathCode effect) (Nat.pair (pathCode purePath) (pathCode binderPath)), x.description⟩

/-- Rebuild the pure registration from the accepted typed file and the
runtime document's standard-library/implementation bodies. Effect `Erun`
and `Esave` registration is still performed by the scoped producer on the
reader itself. Depth and substitution fuel remain explicit. A matching
commit field is a format check, not authentication of the document. -/
def supplies (p : TypedProfile.FileProjection) (runtime : Codec.Document) (digest : Digest)
    (underRunLimit : Bool) (underPureLimit : Path → Path → Bool) (inlineFuel : Nat) : Option Inputs :=
  if runtime.commit = TypedProfile.commit then
    some ⟨uid, underRunLimit, Taint.Inline.expand p.file runtime.file
      (fun e o b x => some (binder digest e o b x)) underPureLimit inlineFuel⟩
  else none

variable {p : TypedProfile.FileProjection} {fuel : Nat} {q : Selected p fuel}
  {file : Program} {seed : Mem.Concrete.State} {base : Env} {slot : Initializer.SlotRun p.global file seed base}
  {a : Ranked.Projection q slot} {l : LocationInput p} {tid : Nat}

/-- Successful structural production using normalized occurrence UIDs. -/
def Origin (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length) (n : Nat)
    (o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source) : Prop :=
  ∃ u, u.uid = uid ∧ StructuralOrigin g z u n o

/-- The source-derived structural path, retaining the evidence of the actual
producer call for use in pointwise registration. -/
def runWithOrigin (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length)
    (runtime : Codec.Document) (digest : Digest) (underRunLimit : Bool)
    (underPureLimit : Path → Path → Bool) (inlineFuel n : Nat) :
    Option {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source // Origin g z n o} := do
  let ⟨u,hu⟩ ← (supplies p runtime digest underRunLimit underPureLimit inlineFuel).attach
  let ⟨o,h⟩ ← structuralRunWithOrigin g z u n
  return ⟨o,u,by
    unfold supplies at hu
    split at hu <;> simp only [Option.some.injEq, reduceCtorEq] at hu
    exact (congrArg Inputs.uid hu).symm,h⟩

/-- The structural path with source-derived registration and normalized names;
no caller-supplied UID map, rename table, or pure expansion callback. -/
def run (g : Checked a l tid) (z : Choices (ids (preexec a l tid)).length)
    (runtime : Codec.Document) (digest : Digest) (underRunLimit : Bool)
    (underPureLimit : Path → Path → Bool) (inlineFuel n : Nat) :
    Option {o : Scoped.Result p (n+6+q.body.spine.stores.length) q.source // Dependencies a l tid n o} := do
  let ⟨o,h⟩ ← runWithOrigin g z runtime digest underRunLimit underPureLimit inlineFuel n
  return ⟨o,by obtain ⟨_,_,h⟩ := h; exact h.dependencies⟩

end Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Prefixed.Chain.Generic.GuardJoin.Occurrence
