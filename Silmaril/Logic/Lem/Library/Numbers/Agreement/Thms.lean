module

public import Silmaril.Logic.Lem.Library.Numbers.Agreement.Defs
public import Silmaril.Logic.Lem.CrossTarget.Thms
import Silmaril.Proofs.Logic.Lem.Library.Numbers.Agreement

/-! # Consequence on the commonly installed Num primitives -/

public section
namespace Silmaril.Logic.Lem.Library.Numbers.Agreement
open Core Elaboration CrossTarget

theorem scalar {t ss} (d : Standard.Linked t ss) (o : Scalar.External) (h : provided d o.key) :
    (Adapter.Symbol.scalar o).Realized d.prepared.types (world d).frame := Proofs.scalar d o h

theorem installed {t ss} (d : Standard.Linked t ss) {k e}
    (h : provided d k) (found : d.prepared.numbers.lookup k = some e) : e.Realized (world d).frame := by
  obtain ⟨_, hit, _, law⟩ := Proofs.installed d h (by simp [found])
  cases Option.some.inj (hit.symm.trans found); exact law

/-- A successful one-sided check gives the actual HOL4 equation and
the corresponding type-only signature in the Isabelle export registry. -/
theorem holOnly_spec {ss manual} (d : Linked ss manual) {k} (h : holOnly d k) :
    ∃ e, d.hol.prepared.numbers.lookup k = some e ∧ e.key = k ∧ e.Realized (world d.hol).frame ∧
      Sites.unavailable .isabelle k = some e.ty ∧
      (k, ⟨[], e.ty⟩) ∈ d.isa.development.exports.unavailable :=
  Proofs.holOnly_spec d h

/-- No world in the Isabelle chain has a value or a family at the key. -/
theorem holOnly_absent {ss manual} (d : Linked ss manual) {k} (h : holOnly d k)
    {v : World} (prior : Extension v (world d.isa)) :
    v.lookup k = none ∧ v.familyAt k = none := by
  obtain ⟨_, _, _, _, _, mem⟩ := holOnly_spec d h
  exact d.isa.development.noImplementation d.consistent.availability.right mem prior

/-- This includes any public alias or re-export resolving to the key. -/
theorem holOnly_refuse {ss manual} (d : Linked ss manual) {k} (h : holOnly d k)
    {name} (res : (exports d.hol).Resolves name k) (sp : Surface.Span) :
    (d.require name sp).isOk = false := by
  obtain ⟨_, _, _, _, _, mem⟩ := holOnly_spec d h
  exact d.refuse (List.mem_append_right _ mem) res sp

/-- Standard chooses zero quotient, dividend remainder and zero
rational inverse at zero. These choices make the retained tables equal. -/
theorem shared (D : TypeModel) :
    retained (Rational.catalogue Standard.holNumbers (0 : Rat) D).operations =
      retained (Rational.catalogue .isabelle () D).operations := Proofs.shared D

theorem real (D : TypeModel) :
    retained (Standard.realOperations .hol D) = retained (Standard.realOperations .isabelle D) :=
  Proofs.real D

theorem prepared (a : Standard.Prepared .hol) (b : Standard.Prepared .isabelle)
    (eq : a.types = b.types) (on : a.reals?.isSome = b.reals?.isSome) :
    HEq (retained a.numbers.operations) (retained b.numbers.operations) :=
  Proofs.prepared a b eq on

variable {ss tt : Sources} (hol : Standard.Linked .hol ss) (isa : Standard.Linked .isabelle tt)
  (eq : hol.prepared.types = isa.prepared.types)
  (on : hol.prepared.reals?.isSome = isa.prepared.reals?.isSome)

include eq on

/-- Both designated worlds realize the same canonical equation. -/
theorem both {k} (h : admitted hol isa k) :
    ∃ e : Op (Rational.types hol.prepared.types), e.key = k ∧
      e.Realized (world hol).frame ∧ e.Realized (world isa).frame :=
  Proofs.both hol isa eq on h

theorem binding {k} (hk : admitted hol isa k) :
    ∃ s, ∃ c : (fragment hol isa).Const s, c.key = k := Proofs.binding hol isa eq on hk

/-- The two installations may have different symbol indices. -/
theorem value (s) (x : (fragment hol isa).Const s) (δ : TyEnv s.arity) :
    (world hol).runtimeAt (hol.development.files.extension.types_eq.trans hol.prepared.rationals.eq_types.symm)
        s x.hol δ =
    (world isa).runtimeAt (isa.development.files.extension.types_eq.trans
        (eq.symm.trans hol.prepared.rationals.eq_types.symm)) s x.isa δ :=
  Proofs.value hol isa eq on s x δ

/-- Restriction to the common fragment identifies the two runtime
interpretations, even for independent source batches. -/
theorem reduct :
    (Development.runtime (world hol)).reduct (toHOL : Hom (fragment hol isa) _) =
      (Development.runtime (world isa)).reduct toIsa :=
  Proofs.reduct hol isa eq on

/-- Agreement of satisfaction needs no joint audit outside this fragment. -/
theorem satisfaction (q : Sentence (fragment hol isa)) (V : HOL4.FromLem.Family.Supply) :
    HOL4.FromLem.Family.family.holds (Development.runtime (world hol))
        (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
      (ToIsabelle.translate (q.map toIsa)).holds (ToIsabelle.expand (Development.runtime (world isa))) := by
  rw [HOL4.FromLem.Family.sat_iff, ToIsabelle.satisfaction, ToIsabelle.restrict_expand,
    q.holds_map, q.holds_map, reduct hol isa eq on]

/-- Agreement for arbitrary translated premises and conclusions in
two independently linked target institutions. -/
theorem entails (ps : Set (Sentence (fragment hol isa))) (q : Sentence (fragment hol isa))
    (V : HOL4.FromLem.Family.Supply) :
    ((Development.hol4 V).I.obj hol.signature).Entails
        (HOL4.FromLem.Family.sentence V '' (Sentence.map toHOL '' ps)) (HOL4.FromLem.Family.sentence V (q.map toHOL)) ↔
      (Development.isabelle.I.obj isa.signature).Entails
        (ToIsabelle.translate '' (Sentence.map toIsa '' ps)) (ToIsabelle.translate (q.map toIsa)) :=
  Proofs.entails hol isa eq on ps q V

end Silmaril.Logic.Lem.Library.Numbers.Agreement
