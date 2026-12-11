module

public import Silmaril.Logic.Consequence.HOL.Defs
public import Silmaril.Logic.Consequence.Soundness.Defs
public import Silmaril.Logic.HOLLight.Check.Thms
public import Silmaril.Logic.HOLLight.SExp.Defs
public import Silmaril.Logic.HOLLight.Consistency
public import Silmaril.Logic.HOLLight.Shallow.Defs

/-!
# HOL's standard interpretation in Lean, over the abstract syntax and over S-expressions

**Models.** HOL Light interprets `bool` as `ULift Bool`, `ind` as `ULift Nat`
and arrows as full function spaces. Equality is Lean equality. Selection uses
Hilbert choice. The model supplies the meaning of each user constant scheme.

Carriers live in `Type u`, models in `Type (u+1)`. A *point* is a model with a
type valuation and an assignment of the free variables. `points S` packages
the semantics of `HOL.seq` as a `Satisfaction` over `S`.

**Denotation.** `denote M ρ ν h` specializes `Checked.denote` to the empty bound
context. Free variables are allowed. `HOLProp.ofQuote` embeds a quoted shallow
formula into this proposition system. `HOLProp.meaning` reads it at a point.

**The standard point** `standardPoint` is the standard model of the initial signature
(`Model.standard`, universe 0), with type variables read as `ind` and an arbitrary assignment.

**S-expressions.** `propCodec S` presents HOL propositions as the S-expressions
of their terms. Decoding reads the term with `HOLLight.SExp.decodeTm`,
type-checks it with `Tm.typeOf?` and requires `bool`.
-/

@[expose] public section

namespace Silmaril.Consequence.HOL

open Silmaril.Logic.HOLLight Silmaril.Logic.Concrete
open Silmaril.Logic.Institution.Metatheory (HolSig)

universe u

/-- Standard HOL satisfaction at a single model, type valuation and free assignment. -/
def points (S : HolSig) : Satisfaction.{0, 0, u + 1} (List (HOLProp S)) (HOLProp S) where
  Model := Σ M : Model.{u} S.sig, Σ ρ : TypeValuation.{u}, FreeEnv M ρ
  satAx x Γ := ∀ q ∈ Γ, satAt x.1 x.2 q
  satC x p := satAt x.1 x.2 p

/-- Interpret a locally closed term under the supplied free-variable assignment. -/
noncomputable def denote {S : HolSig} (M : Model.{u} S.sig) (ρ : TypeValuation.{u}) (ν : FreeEnv M ρ)
    {t : Tm} {A : Ty} (h : HasType S.sig [] t A) : Value M ρ A :=
  (Checked.mk t h).denote M ρ ν BoundEnv.empty

/-- Use a certified quotation as a proposition in the existing consequence systems. -/
def HOLProp.ofQuote {S : HolSig} {p : Shallow.Term.{u} S.sig [] .bool}
    (q : Shallow.Quote S.sig [] .bool p) : HOLProp S :=
  ⟨q.term, q.typing⟩

/-- **The Lean proposition a HOL proposition means** at a point. -/
def HOLProp.meaning {S : HolSig} (x : (points.{u} S).Model) (p : HOLProp S) : Prop :=
  (points.{u} S).satC x p

/-- An arbitrary assignment of the free variables (carriers are nonempty). -/
noncomputable def anyEnv {sig : Signature} (M : Model.{u} sig) (ρ : TypeValuation.{u}) : FreeEnv M ρ :=
  fun _ A => Classical.choice (A.denote M.toTypeModel ρ).property

/-- HOL's initial signature. -/
def initialSig : HolSig := ⟨initialSignature⟩

/-- A full-function model of any bare signature. Added type operators return
the unit carrier and added constant instances are arbitrary inhabitants. -/
noncomputable def defaultModel (S : HolSig) : Model.{u} S.sig :=
  Silmaril.Logic.Institution.Metatheory.HOL.Model.expand
    (show initialSig ≤ S from ⟨List.nil_prefix, List.nil_prefix⟩) Model.standard

/-- **The standard point**: the standard model of the initial signature, type variables read as
`ind`, an arbitrary assignment. -/
noncomputable def standardPoint : (points.{0} initialSig).Model :=
  ⟨Model.standard.{0}, fun _ => Carrier.ind, anyEnv _ _⟩

/-- `⊥` as a proposition of any signature. -/
def falsityProp (S : HolSig) : HOLProp S := HOLProp.falsity

/-- Decode an S-expression as a proposition: read the term, type-check it, require `bool`. -/
def decodeProp (S : HolSig) (e : Silmaril.Logic.Smt.SE) : Option (HOLProp S) :=
  match h : (SExp.decodeTm e).bind (fun t => if t.typeOf? S.sig [] = some .bool then some t else none) with
  | some t => some ⟨t, by
      simp only [Option.bind_eq_some_iff] at h
      obtain ⟨t', -, h⟩ := h
      split at h
      · cases h; exact (Tm.typeOf?_eq_some_iff _ _ _ _).1 (by assumption)
      · cases h⟩
  | none => none

end Silmaril.Consequence.HOL
