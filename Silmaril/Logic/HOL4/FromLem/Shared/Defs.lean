module

public import Silmaril.Logic.HOL4.FromLem.Mapping.Thms
public import Silmaril.Logic.Lem.ToHOL.Shared.Thms

/-! # Qualified HOL4 declarations for a joint Lem history -/

@[expose] public section
namespace Silmaril.Logic.HOL4.FromLem.Shared
open Lem
open Lem.ToHOL.Shared (entries)
open Lem.Elaboration (Build)

variable {O : TypeOps} {B : Library O} {S : Signature O} {F : Core.Fragment} {n : Nat}

/-- Preserve every resolved declaration, including anonymous tests and projections. -/
abbrev Decl (F : Core.Fragment) := Elaboration.Entry F

def declaration (r : Core.Ref F n) : Decl F := ⟨r.scheme, r.sym⟩

/-- A type mentioning every formal parameter. Used only when the source
scheme would hide a parameter from HOL4's type matcher. -/
def witness (O : TypeOps) (n : Nat) : Ty O n :=
  (List.finRange n).foldr (fun i b => .arr (.var i) b) .bool

theorem witness_vars : (witness O n).vars = List.finRange n := by
  unfold witness; generalize List.finRange n = xs
  induction xs <;> simp [Fam.vars, *]

/-- Ordinary schemes are unchanged. Otherwise the generated constant
takes one additional argument, the identity on the witness type. -/
inductive Shape (B : Library O) (s : Core.Scheme) where
  | direct (h : ∀ i, i ∈ (ty B s.body).vars)
  | tagged

variable {s : Core.Scheme}

def shape (B : Library O) (s : Core.Scheme) : Shape B s :=
  if h : ∀ i, i ∈ (ty B s.body).vars then .direct h else .tagged

def Shape.type : Shape B s → Ty O s.arity
  | .direct _ => ty B s.body
  | .tagged => .arr (.arr (witness O _) (witness O _)) (ty B s.body)

theorem Shape.covers (z : Shape B s) (i : Fin s.arity) : i ∈ z.type.vars := by
  cases z with
  | direct h => exact h i
  | tagged => simp [Shape.type, Fam.vars, witness_vars]

def Shape.scheme (z : Shape B s) : Scheme O := ⟨s.arity, z.type, z.covers⟩

/-- A resolved name with evidence of its entire scheme in one signature. -/
structure Port (B : Library O) (S : Signature O) (s : Core.Scheme) where
  key : QName
  form : Shape B s
  declared : S.lookup key = some form.scheme

/-- An individually checked external or local route can keep its actual
name and scheme. Its interpretation remains a separate obligation. -/
def Port.ofVisible {w p} (v : Mapping.Visible p w B S s) : Port B S s :=
  ⟨v.route.target, .direct v.covers, v.declared⟩

def Port.term (p : Port B S s) {Δ} (τ : Fin s.arity → Ty O n) :
    Term S Δ ((ty B s.body).subst τ) :=
  match p with
  | ⟨q, .direct h, ok⟩ => .const ⟨q, (Shape.direct h).scheme, τ⟩ ok
  | ⟨q, .tagged, ok⟩ => .app (.const ⟨q, Shape.tagged.scheme, τ⟩ ok)
      (.lam ((witness O _).subst τ) (.var .here))

noncomputable def Port.read (p : Port B S s) (N : Model S) (τ : Fin s.arity → Ty O 0) :
    Value N.families ((ty B s.body).subst τ) := (p.term τ).closed N

variable {t reg w fs} (b : Build t reg w fs)

/-- Only identities occurring in the collected syntax require declarations. -/
def used : List (Decl b.world.frag) :=
  (entries b).flatMap fun e => e.2.refs.map declaration

abbrev Scope (B : Library O) (S : Signature O) :=
  ∀ k : {k // k ∈ used b}, Port B S k.val.1

/-- Restrict an already resolved link to the finite support. -/
def ofLink (L : Link B b.world.frag S) : Scope b B S := fun k =>
  ⟨L.key _ k.val.2, .direct (L.covers _ k.val.2), L.declared _ k.val.2⟩

end Silmaril.Logic.HOL4.FromLem.Shared
