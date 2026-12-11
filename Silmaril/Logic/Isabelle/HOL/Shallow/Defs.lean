module

public import Silmaril.Logic.Isabelle.Institution.Thms
public import Silmaril.Logic.HOLLight.Shallow.Thms

@[expose] public section

/-! # Shallow Isabelle/HOL judgments over certified object quotations -/

namespace Silmaril.Logic.Isabelle.HOL.Shallow

open HOLLight
open Institution.Metatheory (HolSig)

universe u

/-- The Lean meaning of an open Pure proposition, at a single valuation. -/
abbrev Proposition (S : HolSig) (Γ : List Ty) :=
  (M : Model.{u} S.sig) → (ρ : TypeValuation.{u}) → FreeEnv M ρ →
  (Nat → Prop) → BoundEnv M ρ Γ → Prop

/-- A well-formed Pure representative of a shallow proposition in standard HOL models. -/
structure Quote (S : HolSig) (Γ : List Ty) (p : Proposition.{u} S Γ) where
  formula : Pure.Formula
  wf : formula.WellFormed S Γ
  holds : ∀ M ρ ν π η, Pure.Holds (expand M) ρ ν π η formula ↔ p M ρ ν π η

variable {S : HolSig} {Γ : List Ty} {A : Ty}

/-- Interpret the judgment constant on a Boolean object expression. -/
abbrev Trueprop (b : HOLLight.Shallow.Term.{u} S.sig Γ .bool) : Proposition.{u} S Γ :=
  fun M ρ ν _ η => Carrier.Truth (b M ρ ν η)

/-- Close the nearest de Bruijn variable first. The last context entry
is therefore the outermost Pure quantifier. -/
def close (Γ : List Ty) (p : Pure.Formula) : Pure.Formula :=
  Γ.foldl (fun q A => .all A q) p

namespace Quote

def param (n : Nat) : Quote.{u} S Γ (fun _ _ _ π _ => π n) :=
  ⟨.param n, trivial, fun _ _ _ _ _ => Iff.rfl⟩

def trueprop {b : HOLLight.Shallow.Term.{u} S.sig Γ .bool} (q : HOLLight.Shallow.Quote _ _ _ b) :
    Quote S Γ (Trueprop b) :=
  ⟨.trueprop q.term, q.typing, fun M ρ ν _ η =>
    ⟨fun ⟨_, hb, ht⟩ => (congrArg Carrier.Truth (hb.unique (q.eval M ρ ν η))).mp ht,
     fun h => ⟨_, q.eval M ρ ν η, h⟩⟩⟩

def eq {x y : HOLLight.Shallow.Term.{u} S.sig Γ A}
    (s : HOLLight.Shallow.Quote _ _ _ x) (t : HOLLight.Shallow.Quote _ _ _ y) :
    Quote S Γ (fun M ρ ν _ η => x M ρ ν η = y M ρ ν η) :=
  ⟨.eq A s.term t.term, ⟨s.typing, t.typing⟩, fun M ρ ν _ η =>
    ⟨fun ⟨_, hs, ht⟩ => ((s.eval M ρ ν η).unique hs).trans (ht.unique (t.eval M ρ ν η)),
     fun h => ⟨_, h ▸ s.eval M ρ ν η, t.eval M ρ ν η⟩⟩⟩

variable {p q : Proposition.{u} S Γ}

def propEq (P : Quote S Γ p) (Q : Quote S Γ q) :
    Quote S Γ (fun M ρ ν π η => p M ρ ν π η ↔ q M ρ ν π η) :=
  ⟨.propEq P.formula Q.formula, ⟨P.wf, Q.wf⟩, fun M ρ ν π η =>
    iff_congr (P.holds M ρ ν π η) (Q.holds M ρ ν π η)⟩

def imp (P : Quote S Γ p) (Q : Quote S Γ q) :
    Quote S Γ (fun M ρ ν π η => p M ρ ν π η → q M ρ ν π η) :=
  ⟨.imp P.formula Q.formula, ⟨P.wf, Q.wf⟩, fun M ρ ν π η =>
    imp_congr (P.holds M ρ ν π η) (Q.holds M ρ ν π η)⟩

def all (wf : A.WellFormed S.sig.tyOps) {p : Proposition.{u} S (A :: Γ)}
    (body : Quote S (A :: Γ) p) : Quote S Γ (fun M ρ ν π η => ∀ x, p M ρ ν π (η.extend x)) :=
  ⟨.all A body.formula, ⟨wf, body.wf⟩, fun M ρ ν π η =>
    forall_congr' fun x => body.holds M ρ ν π (η.extend x)⟩

def sentence {p : Proposition.{u} S []} (q : Quote S [] p) : Pure.Sentence S :=
  ⟨q.formula, q.wf⟩

end Quote

scoped macro "isa_prop% " q:term:max : term => `(Quote.trueprop $q)
scoped macro "isa_all% " wf:term:max q:term:max : term => `(Quote.all $wf $q)
scoped infixr:25 " ⟹ᵢ " => Quote.imp

/-- Curried application of certified object expressions. -/
scoped macro "isa_app% " f:term:max "[" xs:term,+ "]" : term => do
  let mut t := f
  for x in xs.getElems do
    t ← `(HOLLight.Shallow.Quote.app $t $x)
  return t

end Silmaril.Logic.Isabelle.HOL.Shallow
