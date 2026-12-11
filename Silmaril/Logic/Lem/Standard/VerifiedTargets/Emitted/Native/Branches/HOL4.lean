module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Defs

/-! # Native equations and their consumers in a single HOL4 kernel model -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
open Core HOL4.FromLem

variable {F : Fragment} {D : TypeModel}
  {O : HOL4.TypeOps} {B : HOL4.FromLem.Library O} {S : HOL4.Signature O}

/-- A ground instance of a possibly polymorphic target declaration. -/
structure ImportsTable.Declared (I : ImportsTable F) (B : HOL4.FromLem.Library O)
    (S : HOL4.Signature O) (r : Ref F 0) where
  const : HOL4.Instance O 0
  name : I.name r = [const.key.thy, const.key.name]
  visible : const.visible S
  result : const.type = ty B r.type

def ImportsTable.declared? (I : ImportsTable F) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
    (r : Ref F 0) (args : (s : HOL4.Scheme O) → Fin s.params → HOL4.Ty O 0) :
    Option (I.Declared B S r) := do
  match h : I.name r with
  | [thy, id] =>
    let k := HOL4.QName.mk thy id
    match e : S.lookup k with
    | some s =>
      let x := HOL4.Instance.mk k s (args s)
      if t : x.type = ty B r.type then return ⟨x, h, e, t⟩ else none
    | none => none
  | _ => none

variable {I : ImportsTable F} {r : Ref F 0}

def ImportsTable.Declared.term (x : I.Declared B S r) (Δ : List (HOL4.Ty O 0)) :
    HOL4.Term S Δ (ty B r.type) := x.result ▸ .const x.const x.visible

section

variable (g : Globals B F S 0) (N : HOL4.Model S) (std : @HOL4.FromLem.Standard _ D B N.families)

noncomputable def Instances.closedHOL4 : Instances D F :=
  Instances.hol4 g N std [] (@HOL.emptyBoundEnv _ N.families.toHOL)

variable (K : HOL4.KernelModel O) (h : @HOL4.FromLem.Standard _ D B K.families)

def Branch.hol4 (b : Branch F) : HOL4.Sentence S :=
  .eq (translateWith g b.left (fun i => i.elim0)) (translateWith g b.right (fun i => i.elim0))

namespace Ground
variable {α : Type} {A : α → Ty 0} (g : Globals B (fragment A) S 0)

/-- Pull back the denotations of the target terms at the empty context.
Agreement at a defined operation is a conclusion, never an input. -/
noncomputable def fromHOL4 := ofRead (Instances.closedHOL4 g (K.restrict S) h)

/-- Every non-primitive occurrence must refer to a visible declaration
at the qualified name and ground type recorded by the reader. -/
def Named (I : ImportsTable (fragment A)) (primitive : List (Ref (fragment A) 0)) : Prop :=
  ∀ r ∈ I.instances, r ∉ primitive → ∃ x : I.Declared B S r, ∀ Δ, g Δ r = x.term Δ

/-- A proposal for the type arguments of each native declaration. -/
abbrev Substitutions (O : HOL4.TypeOps) (F : Fragment) :=
  Ref F 0 → (s : HOL4.Scheme O) → Fin s.params → HOL4.Ty O 0

def declared [DecidableEq α] (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)
    (I : ImportsTable (fragment A)) (prim : List α) (args : Substitutions O (fragment A)) : Bool :=
  I.instances.all (fun r => prim.contains (op r.sym) || (I.declared? B S r (args r)).isSome)

/-- Build the globals from visible declarations and designated primitives.
A missing declaration is detected by the separate coverage check. -/
def link [DecidableEq α] (I : ImportsTable (fragment A)) (prim : List α)
    (args : Substitutions O (fragment A)) :
    Globals B (fragment A) S 0 := fun Δ r =>
  if op r.sym ∈ prim then g Δ r
  else match I.declared? B S r (args r) with
    | some x => x.term Δ
    | none => g Δ r

def externalNames [DecidableEq α] (I : ImportsTable (fragment A)) (primitive : List α) : List Elaboration.Key :=
  (I.instances.filter fun r => !(primitive.contains (op r.sym))).map I.name

end Ground
end

/-- A separately checked batch. Primitives have fixed translations and
every other occurrence is a visible constant at its recorded type. -/
structure HOL4Batch (D : TypeModel) (B : HOL4.FromLem.Library O) (S : HOL4.Signature O) where
  frag : Fragment
  imports : ImportsTable frag
  model : @Model D frag
  globals : Globals B frag S 0
  primitives : List (Ref frag 0)
  named : ∀ r ∈ imports.instances, r ∉ primitives →
    ∃ x : imports.Declared B S r, ∀ Δ, globals Δ r = x.term Δ
  builtin : ∀ N : HOL4.Model S, @HOL4.FromLem.Standard _ D B N.families →
    ∀ r ∈ primitives, Globals.AgreesAt globals model N Fin.elim0 r

namespace HOL4Batch
variable {D' : TypeModel} {B' : HOL4.FromLem.Library O} {S' : HOL4.Signature O}
  (b : HOL4Batch D B S) (c : HOL4Batch D' B' S')

def external : Set (Ref b.frag 0) := {r | r ∈ b.imports.instances ∧ r ∉ b.primitives}
def key (r : Ref b.frag 0) := (b.imports.name r, ty B r.type)

/-- Compare values only on the intersection of the specialized declarations. -/
def Compatible : Prop := ∀ x ∈ b.external, ∀ y ∈ c.external, b.key x = c.key y →
  HEq (@Ref.eval _ D _ b.model Fin.elim0 x) (@Ref.eval _ D' _ c.model Fin.elim0 y)

def Aligned (K : HOL4.KernelModel O) :=
  ∀ r ∈ b.imports.instances, Globals.AgreesAt b.globals b.model (K.restrict S) Fin.elim0 r

theorem Compatible.symm {b : HOL4Batch D B S} {c : HOL4Batch D' B' S'} (h : b.Compatible c) : c.Compatible b :=
  fun _ hx _ hy e => (h _ hy _ hx e.symm).symm

theorem compatible_self (inj : Set.InjOn b.key b.external) : b.Compatible b :=
  fun _ hx _ hy e => congr_arg_heq (fun r => r.eval b.model Fin.elim0) (inj hx hy e)

end HOL4Batch

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted
