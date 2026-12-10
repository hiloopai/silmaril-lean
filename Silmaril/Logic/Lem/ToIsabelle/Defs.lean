module

public import Silmaril.Logic.Isabelle.HOL.Shallow.Thms
public import Silmaril.Logic.Lem.Core.Institution.Thms

@[expose] public section

/-! # Finite specialization from Lem to the Isabelle/HOL fragment -/

namespace Silmaril.Logic.Lem.ToIsabelle

open Core
open Institution.Metatheory (HolSig)

variable {n d : Nat} {F G : Fragment} {Γ : Ctx n d} {a : Ty n}

/-- Keep functions and Booleans structural. All other source types get
nullary type declarations, indexed by their full syntax. -/
def atoms : Ty n → List (Ty n)
  | .bool => []
  | .arr a b => atoms a ++ atoms b
  | a => [a]

def ty (X : List (Ty n)) : Ty n → HOLLight.Ty
  | .bool => .bool
  | .arr a b => .arr (ty X a) (ty X b)
  | a => .app (X.idxOf a) []

def ctx (X : List (Ty n)) (Γ : Ctx n d) : List HOLLight.Ty :=
  List.ofFn fun i => ty X (Γ i)

/-- Each slot retains the resolved symbol and all type arguments. Distinct
slots may refer to the same instance. No enumeration of the fragment is needed. -/
structure Frame (F : Fragment) (n : Nat) where
  types : List (Ty n)
  count : Nat
  ref : Fin count → Ref F n
  covers : ∀ i, atoms (ref i).type ⊆ types

def Frame.map (f : Hom F G) (L : Frame F n) : Frame G n :=
  ⟨L.types, L.count, fun i => (L.ref i).map f, L.covers⟩

def Frame.scheme (L : Frame F n) (i : Fin L.count) : HOLLight.Scheme :=
  ⟨0, ty L.types (L.ref i).type⟩

def Frame.sig (L : Frame F n) : HolSig :=
  ⟨⟨List.replicate L.types.length 0, List.ofFn L.scheme⟩⟩

variable (T : Core.TypeModel)

/-- The only carriers interpreted by lookup are the nullary type declarations. -/
def typeModel (X : List (Ty n)) (δ : TyEnv n) : HOLLight.TypeModel.{0} where
  typeOp i _ :=
    match X[i]? with
    | some a => ⟨Val δ a, ⟨(a.denote δ).point⟩⟩
    | none => HOLLight.Carrier.unit

/-- HOL Light represents Boolean results by lifted Booleans. Opaque data
types retain the exact Lem carrier, including data containing Booleans. -/
def Native (δ : TyEnv n) : Ty n → Type
  | .bool => ULift.{0} Bool
  | .arr a b => Native δ a → Native δ b
  | a => Val δ a

def nativeEquiv (δ : TyEnv n) : (a : Ty n) → Val δ a ≃ Native T δ a
  | .bool => Equiv.ulift.symm
  | .arr a b => (nativeEquiv δ a).arrowCongr (nativeEquiv δ b)
  | .param _ | .nat | .list _ | .prod _ _ | .named _ _ _ => Equiv.refl _

/-- The atoms needed for the local context and for all binder and global types. -/
def contextAtoms (Γ : Ctx n d) : List (Ty n) := (List.ofFn Γ).flatMap atoms

def termAtoms {d : Nat} : Linked F n d → List (Ty n)
  | .var _ | .bool _ => []
  | .global r => atoms r.type
  | .lam a t => atoms a ++ termAtoms t
  | .app t u => termAtoms t ++ termAtoms u

def refs {d : Nat} : Linked F n d → List (Ref F n)
  | .var _ | .bool _ => []
  | .global r => [r]
  | .lam _ t => refs t
  | .app t u => refs t ++ refs u

/-- The occurrences occupy consecutive slots starting at `k`. -/
def Frame.links (L : Frame F n) (k : Nat) (rs : List (Ref F n)) : Prop :=
  ∀ j (h : j < rs.length), ∃ i, i.val = k + j ∧ L.ref i = rs[j]

/-- Compile into the existing deep object language. Only globals consume slots.
Local indices survive both lambdas and let-as-application. -/
def term (X : List (Ty n)) {d : Nat} (k : Nat) : Linked F n d → HOLLight.Tm
  | .var i => .bvar i.val
  | .global _ => .const (.user k [])
  | .bool b => if b then HOLLight.Tm.truth else HOLLight.Tm.falsity
  | .lam a t => .lam (ty X a) (term X k t)
  | .app t u => .app (term X k t) (term X (k + (refs t).length) u)

/-- Several terms can use one signature, with their occurrence ranges
recorded separately. In particular a proof and its premises can share slots. -/
structure Frame.Fits (L : Frame F n) (k : Nat) (t : Term F Γ a) : Prop where
  locals : ∀ i, atoms (Γ i) ⊆ L.types
  body : termAtoms t.erase ⊆ L.types
  globals : L.links k (refs t.erase)

end Silmaril.Logic.Lem.ToIsabelle
