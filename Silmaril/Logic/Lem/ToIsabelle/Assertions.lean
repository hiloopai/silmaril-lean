module

public import Silmaril.Logic.Lem.ToIsabelle.Terms
import Silmaril.Proofs.Logic.Lem.ToIsabelle.Assertions

@[expose] public section

/-! # Trueprop, object equality and universal closure -/

namespace Silmaril.Logic.Lem.ToIsabelle.Frame.Fits

open Core Isabelle Isabelle.HOL.Shallow

variable {T : Core.TypeModel} {n d i j : Nat} {F : Fragment} {Γ : Ctx n d} {L : Frame F n}
  {p : Term F Γ .bool} {a : Ty n} {s t : Term F Γ a}

def quote (h : L.Fits i t) := HOLLight.Shallow.Quote.ofChecked.{0} h.checked

/-- Apply the judgment constant and bind all displayed locals in Pure. -/
def sentence (h : L.Fits i p) : Pure.Sentence L.sig :=
  ⟨close (ctx L.types Γ) (.trueprop h.checked.term), close_wf h.context h.typed⟩

/-- Compare two translated values using HOL's primitive equality, independently
of the interpretation of any source constant named equality. -/
def equation (hs : L.Fits i s) (ht : L.Fits j t) : Pure.Sentence L.sig :=
  ⟨close (ctx L.types Γ) (.trueprop (HOLLight.Tm.equal (ty L.types a) hs.checked.term ht.checked.term)),
    close_wf hs.context (HOLLight.HasType.equal hs.typed.wf hs.typed ht.typed)⟩

variable {M : Model F} {δ : TyEnv n} {ρ : HOLLight.TypeValuation.{0}}
  (ν : HOLLight.FreeEnv (L.model M δ) ρ) (π : Nat → Prop)
  {η : HOLLight.BoundEnv (L.model M δ) ρ (ctx L.types Γ)} {xs : Env δ Γ}

theorem trueprop_iff (h : L.Fits i p) (he : L.Related M δ ρ η xs) :
    Pure.Holds (Isabelle.HOL.expand (L.model M δ)) ρ ν π η (.trueprop h.checked.term) ↔
      p.eval M δ xs = true :=
  ((Quote.trueprop (S := L.sig) h.quote).holds _ ρ ν π η).trans
    (iff_of_eq (congrArg HOLLight.Carrier.Truth (h.denote ν he)))

theorem equal_iff (hs : L.Fits i s) (ht : L.Fits j t) (he : L.Related M δ ρ η xs) :
    Pure.Holds (Isabelle.HOL.expand (L.model M δ)) ρ ν π η
      (.trueprop (HOLLight.Tm.equal (ty L.types a) hs.checked.term ht.checked.term)) ↔
      s.eval M δ xs = t.eval M δ xs := by
  refine ((Quote.trueprop (S := L.sig) (hs.quote.equal ht.quote)).holds _ ρ ν π η).trans ?_
  refine (HOLLight.Carrier.truth_eq _ _).trans ?_
  exact (iff_of_eq (congrArg₂ Eq (hs.denote ν he) (ht.denote ν he))).trans
    (encode T δ ρ hs.result).apply_eq_iff_eq

/-- The upstream backend inlines equality. This replacement is justified at
an instance when the resolved comparator recognizes mathematical equality. -/
theorem equal_application_iff (hs : L.Fits i s) (ht : L.Fits j t) (he : L.Related M δ ρ η xs)
    (e : Term F Γ (.arr a (.arr a .bool)))
    (standard : ∀ x y, e.eval M δ xs x y = true ↔ x = y) :
    Pure.Holds (Isabelle.HOL.expand (L.model M δ)) ρ ν π η
      (.trueprop (HOLLight.Tm.equal (ty L.types a) hs.checked.term ht.checked.term)) ↔
      ((e.app s).app t).eval M δ xs = true :=
  (hs.equal_iff ν π ht he).trans (standard _ _).symm

variable (M δ)

theorem valid_iff (h : L.Fits i p) :
    Pure.Valid (Isabelle.HOL.expand (L.model M δ)) h.sentence ↔ ∀ xs, p.eval M δ xs = true :=
  Proofs.valid_close M δ h.locals (fun _ ν π _ _ he => h.trueprop_iff ν π he)

theorem valid_equation_iff (hs : L.Fits i s) (ht : L.Fits j t) :
    Pure.Valid (Isabelle.HOL.expand (L.model M δ)) (hs.equation ht) ↔
      ∀ xs, s.eval M δ xs = t.eval M δ xs :=
  Proofs.valid_close M δ hs.locals (fun _ ν π _ _ he => hs.equal_iff ν π ht he)

end Silmaril.Logic.Lem.ToIsabelle.Frame.Fits
