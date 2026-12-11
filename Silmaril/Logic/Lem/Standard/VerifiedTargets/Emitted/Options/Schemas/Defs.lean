module

public import Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Source
public import Silmaril.Logic.Lem.Shallow.MaybeClaims

/-! # Polymorphic types and kernel terms of the four emitted Maybe lemmas -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas
open Core
open scoped Core
open Library.Structural.Maybe (ty)
open Shallow.MaybeClaims (Input allT)

/-- Each qualified operation has one scheme. HOL4's option_CASE
takes the result type first and the payload type second. -/
inductive Sym : Scheme → Type
  | both : Sym ⟨0, .arr .bool (.arr .bool .bool)⟩
  | neg : Sym ⟨0, .arr .bool .bool⟩
  | eq : Sym ⟨1, .arr (.param 0) (.arr (.param 0) .bool)⟩
  | every : Sym ⟨1, .arr (.arr (.param 0) .bool) .bool⟩
  | identity : Sym ⟨1, .arr (.param 0) (.param 0)⟩
  | absent : Sym ⟨1, ty (.param 0)⟩
  | present : Sym ⟨1, .arr (.param 0) (ty (.param 0))⟩
  | test (positive : Bool) : Sym ⟨1, .arr (ty (.param 0)) .bool⟩
  | first : Sym ⟨2, .arr (ty (.param 1)) (.arr (.param 0) (.arr (.arr (.param 1) (.param 0)) (.param 0)))⟩
  | last : Sym ⟨2, .arr (.param 1) (.arr (.arr (.param 0) (.param 1)) (.arr (ty (.param 0)) (.param 1)))⟩
  | map : Sym ⟨2, .arr (.arr (.param 0) (.param 1)) (.arr (ty (.param 0)) (ty (.param 1)))⟩
  | bind : Sym ⟨2, .arr (ty (.param 0)) (.arr (.arr (.param 0) (ty (.param 1))) (ty (.param 1)))⟩

abbrev fragment : Fragment := ⟨Sym⟩

def key (isa : Bool) : {s : Scheme} → Sym s → Elaboration.Key
  | _, .every => if isa then ["HOL", "All"] else ["bool", "!"]
  | _, .both => Boolean.name isa (.bin .conj)
  | _, .neg => name isa .neg
  | _, .eq => name isa .eq
  | _, .identity => name isa .id
  | _, .absent => name isa .absent
  | _, .present => name isa .present
  | _, .test b => name isa (if b then .isJust else .isNothing)
  | _, .first => name isa .first
  | _, .last => name isa .cases
  | _, .map => name isa .map
  | _, .bind => name isa .bind

abbrev Coordinates (D : TypeModel) := ∀ A : HOL.Pointed, Option A.carrier ≃ Input D A

open Classical in
noncomputable def equal (A : HOL.Pointed) (v w : A.carrier) : Bool := decide (v = w)

/-- Standard option operations, quantification over the whole
carrier, and actual equality at every specialization. -/
noncomputable def model {D : TypeModel} (r : Coordinates D) : @Model D fragment
  | _, .both, _ => Bool.and
  | _, .neg, _ => Bool.not
  | _, .eq, δ => equal (δ 0)
  | _, .every, _ => allT
  | _, .identity, _ => id
  | _, .absent, δ => r (δ 0) none
  | _, .present, δ => fun v => r (δ 0) (some v)
  | _, .test b, δ => fun o => if b then ((r (δ 0)).symm o).isSome else ((r (δ 0)).symm o).isNone
  | _, .first, δ => fun o d f => ((r (δ 1)).symm o).elim d f
  | _, .last, δ => fun d f o => ((r (δ 0)).symm o).elim d f
  | _, .map, δ => fun f o => r (δ 1) (((r (δ 0)).symm o).map f)
  | _, .bind, δ => fun o f => r (δ 1) (((r (δ 0)).symm o).bind ((r (δ 1)).symm ∘ f))

/-- Embed a ground kernel import at its actual type arguments. Inequality
is a source abbreviation and has no imported declaration. -/
def specialize : (o : Options.Op) → o ≠ .ne → Ref fragment 0
  | .neg, _ => ⟨_, .neg, Fin.elim0⟩
  | .id, _ => ⟨_, .identity, fun _ => .bool⟩
  | .equiv, _ => ⟨_, .eq, fun _ => .bool⟩
  | .eq, _ => ⟨_, .eq, fun _ => Options.opt⟩
  | .ne, h => False.elim (h rfl)
  | .absent, _ => ⟨_, .absent, fun _ => .bool⟩
  | .present, _ => ⟨_, .present, fun _ => .bool⟩
  | .isJust, _ => ⟨_, .test true, fun _ => .bool⟩
  | .isNothing, _ => ⟨_, .test false, fun _ => .bool⟩
  | .cases, _ => ⟨_, .last, fun _ => .bool⟩
  | .first, _ => ⟨_, .first, fun _ => .bool⟩
  | .map, _ => ⟨_, .map, fun _ => .bool⟩
  | .bind, _ => ⟨_, .bind, fun _ => .bool⟩

variable {n d : Nat} {Γ : Ctx n d} {A : Ty n}
abbrev Expr (Γ : Ctx n d) := Term fragment Γ

def call {s : Scheme} (c : Sym s) (σ : Fin s.arity → Ty n) : Expr Γ (s.body.subst σ) :=
  .global ⟨_, c, σ⟩

def both (u v : Expr Γ .bool) : Expr Γ .bool := lem_app% (call .both Fin.elim0) [u, v]
def neg (u : Expr Γ .bool) : Expr Γ .bool := .app (call .neg Fin.elim0) u
def eq (u v : Expr Γ A) : Expr Γ .bool := lem_app% (call .eq (fun _ => A)) [u, v]
def every (A : Ty n) (u : Expr (Γ.push A) .bool) : Expr Γ .bool :=
  .app (call .every (fun _ => A)) (.lam u)
def absent (A : Ty n) : Expr Γ (ty A) := call .absent (fun _ => A)
def present (u : Expr Γ A) : Expr Γ (ty A) := .app (call .present (fun _ => A)) u

def test (isa positive : Bool) (u : Expr Γ (ty A)) : Expr Γ .bool :=
  if isa then (if positive then neg (eq u (absent A)) else eq u (absent A))
  else .app (call (.test positive) (fun _ => A)) u

def fromOpt (isa : Bool) (d : Expr Γ A) (u : Expr Γ (ty A)) : Expr Γ A :=
  let i := call .identity (fun _ => A)
  if isa then lem_app% (call .last (fun _ => A)) [d, i, u]
  else lem_app% (call .first (fun _ => A)) [u, d, i]

abbrev Claim (k : Nat) := Expr (Fin.elim0 : Ctx k 0) .bool

def tag (isa : Bool) : Claim 3 :=
  both (every (ty (.param 0)) (eq (test isa false (.var 0)) (neg (test isa true (.var 0)))))
    (both (every (.param 1) (test isa true (present (.var 0)))) (test isa false (absent (.param 2))))

def fromMaybe (isa : Bool) : Claim 2 :=
  both (every (.param 0) (every (.param 0) (eq (fromOpt isa (.var 1) (present (.var 0))) (.var 0))))
    (every (.param 1) (eq (fromOpt isa (.var 0) (absent (.param 1))) (.var 0)))

def map : Claim 4 :=
  both (every (.arr (.param 0) (.param 1))
    (eq (lem_app% (call .map (args₂ (.param 0) (.param 1))) [.var 0, absent (.param 0)]) (absent (.param 1))))
    (every (.arr (.param 2) (.param 3)) (every (.param 2)
      (eq (lem_app% (call .map (args₂ (.param 2) (.param 3))) [.var 1, present (.var 0)])
        (present (.app (.var 1) (.var 0))))))

def bind : Claim 4 :=
  both (every (.arr (.param 0) (ty (.param 1)))
    (eq (lem_app% (call .bind (args₂ (.param 0) (.param 1))) [absent (.param 0), .var 0]) (absent (.param 1))))
    (every (.arr (.param 2) (ty (.param 3))) (every (.param 2)
      (eq (lem_app% (call .bind (args₂ (.param 2) (.param 3))) [present (.var 0), .var 1])
        (.app (.var 1) (.var 0)))))

/-- The independent type variables of each conjunct are retained. -/
inductive Law where
  | tag | default | map | bind
  deriving DecidableEq

def Law.label : Law → String
  | .tag => "isJustNothing"
  | .default => "fromMaybe"
  | .map => "maybe_map"
  | .bind => "maybe_bind"

def Law.sentence (isa : Bool) : Law → Sentence fragment
  | .tag => (Schemas.tag isa).close
  | .default => (fromMaybe isa).close
  | .map => Schemas.map.close
  | .bind => Schemas.bind.close

def Law.all : List Law := [.tag, .default, .map, .bind]

def Law.fields (isa : Bool) (l : Law) : Fields :=
  [if isa then "isabelle" else "hol", "claim",
    if isa then "Lem_maybeAuxiliary" else "lem_maybeAuxiliary", l.label, "bool"] ++
    bodyFieldsAt (fun r => key isa r.sym) (l.sentence isa).body.erase

open Library.Structural
variable {D : TypeModel} {old : List TypeCtor}
  {G : Datatype.Group (Maybe.header old)} (e : G = Maybe.group old) (h : G.Realizes D)

def coordinates : Coordinates D :=
  fun A => (ToIsabelle.Maybe.atSize (old := old) (e ▸ h) Source.sizes (fun _ => A)
    (A := ⟨A.carrier, ⟨A.point⟩⟩) (Equiv.refl _)).symm

noncomputable def interpretation : Interpretation fragment := ⟨D, model (coordinates e h)⟩

theorem interpretation_eq {w} (L : Options.Inputs w) (same : old = L.old) (types : D = w.types) :
    interpretation e h = interpretation rfl L.valid := by subst G; subst old; subst D; rfl

noncomputable def Law.source : Law → Prop
  | .tag => Shallow.MaybeClaims.tagNative e h
  | .default => Shallow.MaybeClaims.fromNative e h
  | .map => Shallow.MaybeClaims.mapNative e h
  | .bind => Shallow.MaybeClaims.bindNative e h

end Silmaril.Logic.Lem.Standard.VerifiedTargets.Emitted.Options.Schemas
