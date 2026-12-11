module

public import Silmaril.Logic.Isabelle.HOL.Native.Thms
public import Silmaril.Logic.Isabelle.Derivation.Thms

@[expose] public section

/-! # Derived proof constructors in the presented object logic -/

namespace Silmaril.Logic.Isabelle.HOL.Native

open HOLLight
open Isabelle.Pure (Formula Sentence)
open Isabelle.Derivation (Proof)
open Institution.Metatheory (HolSig)

variable {B : Axioms} (i : Isabelle.HOL.axioms ≤ B)
variable {S : HolSig} {E : Set (Sentence S)} {H : List Formula} {p q : Tm}

/-- Discharge a local Trueprop hypothesis to introduce object implication.
Rule instances admit free variables but no ambient loose indices. -/
def impIntro (hp : HasType S.sig [] p .bool) (hq : HasType S.sig [] q .bool)
    (d : Proof (B.obj S) E [] (.trueprop p :: H) (.trueprop q)) :
    Proof (B.obj S) E [] H (.trueprop (.imp p q)) :=
  let law : Sentence S :=
    ⟨.imp (.imp (.trueprop p) (.trueprop q)) (.trueprop (.imp p q)), ⟨hp, hq⟩, hp.imp hq⟩
  .impE (.reuse (.extra law (i S (.impI p q)))) (.impI hp d)

/-- Reflection followed by Pure substitution derives object substitution
for any well-formed judgment context, including one under binders. -/
def subst {A : Ty} {s t : Tm} {c : Formula}
    (hs : HasType S.sig [] s A) (ht : HasType S.sig [] t A) (hc : c.WellFormed S [A])
    (eq : Proof (B.obj S) E [] H (.trueprop (.equal A s t)))
    (d : Proof (B.obj S) E [] H (c.instantiate s)) :
    Proof (B.obj S) E [] H (c.instantiate t) :=
  let law : Sentence S :=
    ⟨.imp (.trueprop (.equal A s t)) (.eq A s t), HasType.equal hs.wf hs ht, hs, ht⟩
  .substEq hc (.impE (.reuse (.extra law (i S (.eqReflection A s t)))) eq) d

/-- The object rule `arg_cong`. A local equality premise suffices, including
when the result of the application is itself a function. -/
def argCong {A C : Ty} {f x y : Tm}
    (hf : HasType S.sig [] f (.arr A C)) (hx : HasType S.sig [] x A) (hy : HasType S.sig [] y A)
    (eq : Proof (B.obj S) E [] H (.trueprop (.equal A x y))) :
    Proof (B.obj S) E [] H (.trueprop (.equal C (.app f x) (.app f y))) :=
  let ax : Sentence S := ⟨.trueprop (.equal C (.app f x) (.app f x)),
    HasType.equal hf.wf.2 (hf.app hx) (hf.app hx)⟩
  let hole := Formula.trueprop (.equal C (Tm.app f x).weaken (.app f.weaken (.bvar 0)))
  have opens (t : Tm) : hole.instantiate t = .trueprop (.equal C (.app f x) (.app f t)) :=
    congrArg₂ (fun s g => Formula.trueprop (.equal C s (.app g t)))
      (Tm.open_weaken (.app f x) t) (Tm.open_weaken f t)
  let d := subst i (c := hole) hx hy
    (HasType.equal hf.wf.2 ((hf.app hx).weaken _) ((hf.weaken _).app (.bvar rfl hx.wf))) eq
    ((opens x).symm ▸ Proof.reuse (.extra ax (i S (.refl _ _))))
  opens y ▸ d

/-- Boolean equivalence and the left-hand judgment imply the right-hand one.
Both premises are local, hence refer to the same valuation. -/
def transport (hp : HasType S.sig [] p .bool) (hq : HasType S.sig [] q .bool) :
    Proof (B.obj S) ∅ [] [] (.trueprop (.imp (.equal .bool p q) (.imp p q))) :=
  let he := HasType.equal hp.wf hp hq
  impIntro i he (hp.imp hq) <| impIntro i hp hq <|
    subst i (c := .trueprop (.bvar 0)) hp hq (.bvar rfl trivial)
      (.hyp he (.tail _ (.head _))) (.hyp hp (.head _))

/-- Instantiate someI twice, then introduce object implication. -/
def selection {A : Ty} (wf : A.WellFormed S.sig.tyOps) (f x : Nat) :
    Proof (theory.obj S) ∅ [] []
      (.trueprop (.selection A (.fvar f (.arr A .bool)) (.fvar x A))) :=
  let hf := HasType.fvar (sig := S.sig) (Γ := []) (A := .arr A .bool) f ⟨wf, trivial⟩
  let hx := HasType.fvar (Γ := []) x wf
  let ax : Sentence S := ⟨someI A, (someQuote.{0} wf).wf⟩
  let leaf : Proof (theory.obj S) ∅ [] [] (someI A) := .extra ax (.inr (.someI A))
  let h := Proof.allE hx (Proof.allE hf leaf)
  impIntro includes (hf.app hx) (hf.app (.select wf hf))
    (.impE (.reuse h) (.hyp (hf.app hx) (.head _)))

end Silmaril.Logic.Isabelle.HOL.Native
