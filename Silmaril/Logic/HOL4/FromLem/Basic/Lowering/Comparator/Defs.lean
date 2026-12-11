module

public import Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Readback
public import Silmaril.Logic.Lem.ToIsabelle.Basic.Standard
public import Mathlib.Logic.Equiv.Defs

@[expose] public section

/-! # Ordinary HOL4 comparison definitions in a Standard development -/

namespace Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator

open Lem
open Lem.Library.Basic (Op)
open scoped Lem.Core
open Lem.Standard.VerifiedTargets
open Lem.Directives.Linker (compareFunctionsWith)
open Lem.Directives.Linker.Output (identifier ofBuild)

variable {ss : Elaboration.Sources} (d : Lem.Standard.Linked .hol ss)
  {n : Nat} (a : Core.Ty n)

def scheme : Core.Scheme := ⟨n, Lem.Library.Basic.cmpTy a⟩

/-- The two methods of the selected Eq dictionary, in declaration order. -/
def method (w : Elaboration.World) (c : w.frag.Const Op.structural.scheme) (neg : Bool) :
    Elaboration.Body w.frag (scheme a) :=
  if neg then
    .lam (.lam (lem_app% ((Core.Data.cond .bool).map w.data) [
      lem_app% (Basic.structural (w := w.frame) c a) [.var 1, .var 0], .bool false, .bool true]))
  else Basic.structural (w := w.frame) c a

/-- Class dispatch can leave a projection even after beta contraction. -/
def candidate (w : Elaboration.World) (c : w.frag.Const Op.structural.scheme) (neg dict : Bool) :
    Elaboration.Body w.frag (scheme a) :=
  if dict then
    let methods := fun i : Fin 2 => method a w c (i == 1)
    Classes.Dictionary.project w.data (ts := fun _ : Fin 2 => (scheme a).body)
      (Classes.Dictionary.pack w.data methods) (if neg then 1 else 0)
  else method a w c neg

/-- Check the flat non-ASCII name after module and value renames.
A term representation for the wrapper itself is outside this profile. -/
def generated? (key : Elaboration.Key) : Option QName := do
  let b := d.development
  guard (key ∈ b.files.jobs.filterMap Emitted.definitionKey)
  guard (!retainSites b.files.jobs key)
  let h ← (ofBuild b).toOption
  let id ← identifier h.val .hol ⟨.function, key⟩ false
  let [thy, name] := id.path | none
  return ⟨thy, name⟩

/-- Neither side retains the wrapper as a primitive. The equation is
over the fully unfolded bodies for *all* interpretations. -/
structure Checked (key : Elaboration.Key) (name : QName) (neg : Bool) where
  exported : Shallow.Value d.development key (scheme a)
  canonical : exported.key = key
  generated : generated? d key = some name
  eq : d.development.world.frag.Const Op.structural.scheme
  found : d.development.world.lookup Op.structural.key = some ⟨_, eq⟩
  realized : Op.structural.Realized d.development.world.frame
  dict : Bool
  agrees : ∀ (T : Core.TypeModel) (M : @Core.Model T d.development.world.frag),
    let e := d.development.files.extension
    (unfoldTerm e primitivesOnly (Indreln.Binders.global exported.symbol)).value M =
      (unfoldTerm e primitivesOnly (candidate a d.development.world eq neg dict)).value M

/-- Only inspect scopes, schemes and typed bodies. The test for a Basic
installation is shared with the Isabelle profile and has no target parameter. -/
def check (key : Elaboration.Key) (name : QName) (neg dict : Bool) : Option (Checked d a key name neg) := do
  let b := d.development
  let f ← Shallow.value? b key (scheme a)
  let c ← Shallow.value? b Op.structural.key Op.structural.scheme
  if h : f.key = key ∧ generated? d key = some name ∧ c.key = Op.structural.key ∧
      b.files.jobs.any Lem.ToIsabelle.Basic.structuralJob then
    let e := b.files.extension
    let ⟨agrees⟩ ← compareFunctionsWith (s := scheme a) b.world.symbolEq
      (unfoldTerm e primitivesOnly (Indreln.Binders.global f.symbol))
      (unfoldTerm e primitivesOnly (candidate a b.world c.symbol neg dict))
    have realized : Op.structural.Realized b.world.frame := by
      obtain ⟨_, _, _, _, _, job, scope⟩ := Lem.ToIsabelle.Basic.structural_job h.2.2.2
      exact (d.structural job scope).2
    return ⟨f, h.1, h.2.1, c.symbol, (congrArg _ h.2.2.1.symm).trans c.found, realized, dict, agrees⟩
  else none

/-- Definition on a native operand type, including saturated type abbreviations. -/
def atType {O : TypeOps} {S : Signature O} (A : Ty O n) (fresh : FreshName S) (neg : Bool)
    (covers : ∀ i, i ∈ (cmpTy A).vars) : Definition S where
  key := fresh.key
  external := fresh.external
  fresh := fresh.fresh
  scheme := ⟨n, cmpTy A, covers⟩
  rhs := if neg then neT A else eqT A

/-- Add a named comparison only at a fresh kernel name and with a
scheme whose parameters all occur. The RHS uses kernel equality. -/
def declaration {O : TypeOps} {S : Signature O} (L : Library O)
    (fresh : FreshName S) (neg : Bool) (covers : ∀ i, i ∈ (ty L (scheme a).body).vars) : Definition S :=
  atType (ty L a) fresh neg covers

/-- An independent definition over the product signature. Different
exports in one family may have different schemes and polarities. -/
structure Export {O : TypeOps} (L : Library O) where
  params : Nat
  operand : Core.Ty params
  source : Elaboration.Key
  name : FreshName (Product.sig L)
  neg : Bool
  covers : ∀ i, i ∈ (ty L (scheme operand).body).vars
  checked : Checked d operand source name.key neg

variable {d} {O : TypeOps} {L : Library O}

variable {a}

/-- Evaluate on the inverse images of the two target arguments. -/
noncomputable def Checked.via {key : Elaboration.Key} {name : QName} {neg : Bool}
    (c : Checked d a key name neg) (δ : Core.TyEnv n)
    {X : Type} (e : @Core.Val _ d.development.world.types δ a ≃ X) (x y : X) : Bool :=
  d.development.world.runtime _ c.exported.symbol δ (e.symm x) (e.symm y)

def Export.decl (x : Export d L) :=
  declaration x.operand L x.name x.neg x.covers

def Export.route (x : Export d L) : Mapping.Route :=
  ⟨x.source, x.name.key, .generated⟩

/-- At every ground type substitution the named kernel constant evaluates
to the whole function exported by the checked source development. -/
def Export.Realizes (x : Export d L) (K : KernelModel O) : Prop :=
  letI := K.families.toHOL
  letI := K.terms
  ∀ (σ : Fin x.params → Ty O 0) (ν : HOL.FreeEnv (Symbol O)),
    ∃ v, HOL.Eval HOL.emptyBound ν HOL.emptyBoundEnv (x.decl.ref (Γ := []) σ).lower.tm
      (x.decl.scheme.type.subst σ).lower v ∧ HEq v (x.checked.exported.apply (FromLem.params K.families σ))

end Silmaril.Logic.HOL4.FromLem.Basic.Lowering.Comparator
