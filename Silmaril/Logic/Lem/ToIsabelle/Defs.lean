module

public import Silmaril.Logic.Isabelle.HOL.Shallow.Thms
public import Silmaril.Logic.Lem.ToHOL.Thms

@[expose] public section

/-! # Finite specialization from Lem to the Isabelle/HOL fragment -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core
open Institution.Metatheory (HolSig)

variable {n d : Nat} {F G : Fragment} {Γ : Ctx n d} {a : Ty n}

abbrev atoms := @Lem.ToHOL.atoms
abbrev ty := @Lem.ToHOL.ty
abbrev typeModel := @Lem.ToHOL.typeModel

def ctx (X : List (Ty n)) (Γ : Ctx n d) : List HOLLight.Ty :=
  List.ofFn fun i => ty X (Γ i)

/-- A linked instance of the common HOL layout. Its signature is independent
of the identities and phantom arguments retained by the binding. -/
structure Frame (F : Fragment) (n : Nat) where
  layout : Lem.ToHOL.Layout n
  binding : Lem.ToHOL.Binding F layout

namespace Frame

abbrev types (L : Frame F n) := L.layout.types
abbrev count (L : Frame F n) := L.binding.refs.length
abbrev ref (L : Frame F n) := L.binding.refs.get
abbrev sig (L : Frame F n) : HolSig := L.layout.sign

def map (f : Hom F G) (L : Frame F n) : Frame G n :=
  ⟨L.layout, L.binding.map f⟩

def scheme (L : Frame F n) (i : Fin L.count) : HOLLight.Scheme :=
  Lem.ToHOL.scheme L.types (L.ref i).type

theorem covers (L : Frame F n) (i : Fin L.count) : atoms (L.ref i).type ⊆ L.types :=
  L.binding.covers (List.get_mem _ i)

end Frame

variable (T : Core.TypeModel)

/-- The native table API retains small naturals. The deep HOL individual
carrier is a lifted natural. Booleans in both APIs are lifted. -/
def Native (δ : TyEnv n) : Ty n → Type
  | .bool => ULift.{0} Bool
  | .arr a b => Native δ a → Native δ b
  | a => Val δ a

def nativeEquiv (δ : TyEnv n) : (a : Ty n) → Val δ a ≃ Native T δ a
  | .bool => Equiv.ulift.symm
  | .arr a b => (nativeEquiv δ a).arrowCongr (nativeEquiv δ b)
  | .param _ | .nat | .list _ | .prod _ _ | .named _ _ _ => Equiv.refl _

/-- Change from the table convention to the standard HOL carriers.
At arrow types the input travels through the inverse equivalence. -/
def representation (δ : TyEnv n) (a : Ty n) : Native T δ a ≃ Lem.ToHOL.Rep T δ a :=
  (nativeEquiv T δ a).symm.trans (Lem.ToHOL.repr T δ a)

/-- Use the common occurrence allocator, binding all context entries.
The HOL sequent compiler starts at depth zero and instead uses free names. -/
def term (X : List (Ty n)) (k : Nat) (t : Term F Γ a) : HOLLight.Tm :=
  Lem.ToHOL.emit X (fun i _ => i) d k t

def frame (t : Term F Γ a) : Frame F n :=
  ⟨Lem.ToHOL.layout t, Lem.ToHOL.binding t⟩

def Frame.links (L : Frame F n) (k : Nat) (rs : List (Ref F n)) : Prop :=
  ∀ j r, rs[j]? = some r → L.binding.refs[k + j]? = some r

/-- Several terms may share a signature. For a custom allocator use
the common compiler's structural validator directly. -/
structure Frame.Fits (L : Frame F n) (k : Nat) (t : Term F Γ a) : Prop where
  locals : ∀ i, atoms (Γ i) ⊆ L.types
  body : ∀ b ∈ Lem.ToHOL.domains t, atoms b ⊆ L.types
  globals : L.links k (Lem.ToHOL.refs t)

end Silmaril.Logic.Lem.ToIsabelle
