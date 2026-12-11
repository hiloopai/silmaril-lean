module

public import Silmaril.Logic.Lem.Directives.Readback.Provenance.Thms

/-! # Matching a queried polymorphic constant to a visible target instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Directives.Readback.Provenance
open Core Standard.VerifiedTargets.Emitted
open HOL4.FromLem (ty scheme)
variable {F G : Fragment} (p : Profile .hol G)
  {O : HOL4.TypeOps} (B : HOL4.FromLem.Library O) (S : HOL4.Signature O)

/-- A visible declaration of the entire reported scheme, in the
profile's internal parameter order. A monomorphic lookalike is insufficient. -/
structure Visible (x : Ref G 0) where
  key : HOL4.QName
  name : p.name x = [key.thy, key.name]
  covers : ∀ i, i ∈ (ty B x.scheme.body).vars
  lookup : S.lookup key = some (scheme B x.scheme covers)

def Profile.visible? (x : Ref G 0) : Option (Visible p B S x) :=
  match h : p.name x with
  | [thy, id] =>
    if c : ∀ i, i ∈ (ty B x.scheme.body).vars then
      if e : S.lookup ⟨thy, id⟩ = some (scheme B x.scheme c) then
        some ⟨⟨thy, id⟩, h, c, e⟩
      else none
    else none
  | _ => none

/-- The nominal head is checked against the same type-operator map
used to translate the constant schemes. -/
def Carrier.nominal (a : Carrier) : Option (Elaboration.Key × Nat) :=
  match a.type with
  | .named c ν _ =>
    let q := B.name ⟨c, ν⟩
    some ([q.thy, q.name], c.arity)
  | _ => none

def Carrier.hol4 (a : Carrier) := a.nominal B = some (a.key, a.arity)

theorem Carrier.visible {a : Carrier} {c ν args} (e : a.type = .named c ν args) (h : a.hol4 B) :
    let q := B.name ⟨c, ν⟩
    a.key = [q.thy, q.name] ∧ O q = some a.arity := by
  rw [Carrier.hol4, Carrier.nominal, e] at h
  obtain ⟨key, arity⟩ := Prod.mk.inj (Option.some.inj h)
  exact ⟨key.symm, (B.arity _).trans (congrArg some arity)⟩

instance (a : Carrier) : Decidable (a.hol4 B) := by unfold Carrier.hol4; infer_instance

/-- Built-ins are lowered separately. Their interpretation still needs
a law. The exception list is keyed by qualified name AND ground type. -/
def Profile.declared (logic : Uses) : Prop :=
  (∀ a ∈ p.types, a.hol4 B) ∧
    ∀ u ∈ p.terms, p.identity u.2 ∉ logic → (p.visible? B S u.2).isSome

instance (logic) : Decidable (p.declared B S logic) := by unfold Profile.declared; infer_instance

/-- A finite candidate for the visible signature, with primitive
symbols withheld. Use `declared` with this or an independent signature.
The candidate by itself is no evidence that a declaration is visible. -/
def Profile.signature (logic : Uses) : HOL4.Signature O where
  lookup k := if k.external then p.terms.findSome? (fun u =>
    if p.name u.2 = [k.thy, k.name] ∧ p.identity u.2 ∉ logic then
      if c : ∀ i, i ∈ (ty B u.2.scheme.body).vars then some (scheme B u.2.scheme c) else none
    else none) else none
  external k _ h := by by_contra e; simp [e] at h

variable {p B S} {x : Ref G 0} (v : Visible p B S x)

def Visible.const : HOL4.Instance O 0 :=
  ⟨v.key, scheme B x.scheme v.covers, fun i => ty B (x.args i)⟩

theorem Visible.instantiated : v.const.type = ty B x.type := (HOL4.FromLem.ty_subst B _ _).symm

/-- Recover the very same instance as the ground lowering, including
its substitution. HOL4 declarations have no hidden parameters. -/
theorem Visible.identify {I : ImportsTable F} {r : Ref F 0} (y : I.Declared B S r)
    (same : p.identity x = I.key r) : v.const = y.const := by
  have k := v.name.symm.trans ((Prod.mk.inj same).1.trans y.name)
  have e := congrArg₂ HOL4.QName.mk (List.cons.inj k).1 (List.cons.inj (List.cons.inj k).2).1
  exact HOL4.Instance.eq_of_key_type v.lookup y.visible e
    (v.instantiated.trans ((congrArg (ty B) (Prod.mk.inj same).2).trans y.result.symm))

/-- Recover the *exact* specialized constant used by the lowerer
from the observed signature and the ground declaration check. -/
theorem Batch.instance_eq {ss} {d : Standard.Linked .hol ss} {T : ClaimTable d.development.world F}
    {rows fields} (b : Batch T p rows fields) {logic r} (ok : p.declared B S logic)
    (hr : b.origin r) (ext : T.names.key r ∉ logic) (y : T.names.Declared B S r) :
    ∃ text x, (text, x) ∈ p.terms ∧ p.termFields text x ∈ rows ∧
      ∃ z : Visible p B S x, z.const = y.const := by
  obtain ⟨text, x, hx, same, row, _⟩ := hr
  let z := (p.visible? B S x).get (ok.2 _ hx (same.symm ▸ ext))
  exact ⟨text, x, hx, row, z, z.identify y same⟩

end Silmaril.Logic.Lem.Directives.Readback.Provenance
