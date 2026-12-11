module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Native.Branches.Thms

/-! # Recovering Lem scheme interpretations from shared ground slots -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Shared
open Core Lem.ToHOL
open Standard.VerifiedTargets.Emitted (Instances)

variable {F : Fragment} {D : TypeModel} {l : Layout 0}

/-- The arguments to a Lem scheme include the points, even for phantom parameters. -/
abbrev Address (F : Fragment) := Σ s : Scheme, F.Const s × TyEnv s.arity

def address (D : TypeModel) (r : Ref F 0) : Address F :=
  ⟨r.scheme, r.sym, fun i => (r.args i).denote Fin.elim0⟩

def Separated (D : TypeModel) (rs : List (Ref F 0)) : Prop :=
  Set.InjOn (address D) {r | r ∈ rs}

def Value (D : TypeModel) (k : Address F) := Val k.2.2 k.1.body

def atAddress (v : Instances D F) (r : Ref F 0) : Value D (address D r) :=
  cast (congrArg HOL.Pointed.carrier (r.scheme.body.denote_subst r.args Fin.elim0)) (v r)

/-- Finite updates on the original identities. Only equality of addresses
requires classical decisions. The values need no decision procedure. -/
noncomputable def fill (M : @Model D F) (v : Instances D F) (rs : List (Ref F 0)) :
    (k : Address F) → Value D k := by
  classical
  exact rs.foldr (fun r f => Function.update f (address D r) (atAddress v r))
    (fun k => M k.1 k.2.1 k.2.2)

universe u
variable (b : Binding F l) (M : @Model D F) {N : HOLLight.Model.{u} l.sig}

/-- Decode a whole native signature into one original Lem interpretation. -/
noncomputable def decode (A : AtomEquiv D l Fin.elim0 N) : @Model D F :=
  fun s c δ => fill M (Instances.ofSlots b A) b.refs ⟨s, c, δ⟩

end Silmaril.Logic.Lem.ToIsabelle.Shared
