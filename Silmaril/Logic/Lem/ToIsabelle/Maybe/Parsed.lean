module

public import Silmaril.Logic.Lem.Library.Structural.Maybe.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Maybe
import Silmaril.Logic.Lem.ToIsabelle.Boolean.Primitives
import all Silmaril.Logic.Lem.Library.Structural.Source.Thms

/-! # The shared parsed case function, with Isabelle selected -/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Maybe.Parsed

open Core Library.Structural.Maybe
open scoped Shallow
open Isabelle.HOL.Native
open HOLLight (Carrier Eval)

variable {D : TypeModel} (h : (group Library.Structural.Source.old).Realizes D)

set_option maxRecDepth 40000

/-- The same source slice and checked datatype allocation as in the
structural library. Run the pattern linker for Isabelle. -/
def linked := Source.files.link _ D ((Source.check.plan h).withPatterns .isabelle).hooks (by lem_rfl)

def casesRef := (Shallow.value? (linked h).development ["Maybe", "maybe"]
  ⟨2, .arr (.param 1) (.arr (.arr (.param 0) (.param 1)) (.arr (Source.nominal 1) (.param 1)))⟩).get (by lem_rfl)

theorem cases_eq (δ : TyEnv 2) : (casesRef h).apply δ = (Source.casesRef h).apply δ := by lem_rfl

universe u
variable {sig : HOLLight.Signature} {Γ : List HOLLight.Ty} {N : HOLLight.Model.{u} sig}
  {ρ : HOLLight.TypeValuation.{u}} {ν : HOLLight.FreeEnv N ρ} {η : HOLLight.BoundEnv N ρ Γ}
  {a b : HOLLight.Ty} (ha : a.WellFormed sig.tyOps) (hb : b.WellFormed sig.tyOps)
  (δ : TyEnv 2) (i : (δ 0).carrier ↪ (HOLLight.Value N ρ a).val) (j : (δ 1).carrier → HOLLight.Value N ρ b)

theorem cases_eval {s t r : HOLLight.Tm} {d : (δ 1).carrier} {f : (δ 0).carrier → (δ 1).carrier}
    {g : HOLLight.Value N ρ (.arr a b)} (hf : ∀ x, g (i x) = j (f x)) {o : Option (δ 0).carrier}
    (hs : Eval N ρ ν η s b (j d)) (ht : Eval N ρ ν η t (.arr a b) g)
    (hr : Eval N ρ ν η r (Optional.predTy a) (Optional.rep _ (o.map i))) :
    Eval N ρ ν η (.app (.app (.app (Optional.caseQuote.{u} (Γ := Γ) ha hb).term s) t) r)
      b (j ((casesRef h).apply δ d f (Source.rep h (k := 1) δ o))) := by
  rw [cases_eq, Source.cases_rep]
  have e := case_eval h (fun _ => δ 0) ha hb i j hf hs ht ((embed_pack h (fun _ => δ 0) i o).symm ▸ hr)
  rwa [unpack_pack] at e

def isJustRef := (Shallow.value? (linked h).development ["Maybe", "isJust"]
  ⟨1, .arr (Source.nominal 0) .bool⟩).get (by lem_rfl)

def isNothingRef := (Shallow.value? (linked h).development ["Maybe", "isNothing"]
  ⟨1, .arr (Source.nominal 0) .bool⟩).get (by lem_rfl)

theorem isJust_eq (δ : TyEnv 1) : (isJustRef h).apply δ = (Source.justRef h).apply δ := by lem_rfl

theorem isNothing_eq (δ : TyEnv 1) : (isNothingRef h).apply δ = (Source.nothingRef h).apply δ := by lem_rfl

variable (θ : TyEnv 1) (e : (θ 0).carrier ↪ (HOLLight.Value N ρ a).val) (o : Option (θ 0).carrier)

theorem none_iff :
    Optional.rep _ (o.map e) = Optional.rep (HOLLight.Value N ρ a) none ↔ o = none :=
  (Optional.rep_injective _).eq_iff.trans Option.map_eq_none_iff

/-- The Isabelle replacements compare against Nothing. -/
theorem isNothing_eval {t : HOLLight.Tm} (ht : Eval N ρ ν η t (Optional.predTy a) (Optional.rep _ (o.map e))) :
    Eval N ρ ν η (.equal (Optional.predTy a) t (Optional.noneQuote.{u} (Γ := Γ) ha).term)
      .bool (.up ((isNothingRef h).apply θ (Source.rep h (k := 0) θ o))) := by
  rw [isNothing_eq, Source.nothing_rep]
  exact Carrier.bool_ext (q := .up o.isNone) ((Carrier.truth_eq (A := HOLLight.Value N ρ (Optional.predTy a)) _ _).trans
    ((none_iff θ e o).trans Option.isNone_iff_eq_none.symm)) ▸
    ht.equal ((Optional.noneQuote ha).eval N ρ ν η)

theorem isJust_eval {t : HOLLight.Tm} (ht : Eval N ρ ν η t (Optional.predTy a) (Optional.rep _ (o.map e))) :
    Eval N ρ ν η (.neg (.equal (Optional.predTy a) t (Optional.noneQuote.{u} (Γ := Γ) ha).term))
      .bool (.up ((isJustRef h).apply θ (Source.rep h (k := 0) θ o))) := by
  have he := Boolean.evalNeg (isNothing_eval h ha θ e o ht)
  rw [isNothing_eq, Source.nothing_rep] at he
  rw [isJust_eq, Source.just_rep]; cases o <;> exact he

end Silmaril.Logic.Lem.ToIsabelle.Maybe.Parsed
