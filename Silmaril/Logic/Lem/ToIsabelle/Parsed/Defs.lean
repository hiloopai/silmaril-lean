module

public import Silmaril.Logic.Lem.ToIsabelle.Source
public import Silmaril.Logic.Isabelle.Derivation.Thms

@[expose] public section

/-! # Specializing the defining equation of an imported Lem function -/

namespace Silmaril.Logic.Lem.ToIsabelle.Parsed

open Core Isabelle Elaboration

def sources : Sources :=
  [("use.lem", "import A\nlemma yes : A.echo true"),
   ("a.lem", "let echo (x : bool) = x")]

abbrev scheme : Scheme := ⟨0, .arr .bool .bool⟩

variable {F : Fragment} (c : F.Const scheme)

def echo {d : Nat} {Γ : Ctx 0 d} : Term F Γ (.arr .bool .bool) :=
  .global ⟨scheme, c, Fin.elim0⟩

def result : ClosedBool F := .app (echo c) (.bool true)

def x : Term F (fun _ : Fin 1 => Ty.bool (n := 0)) .bool := .var 0

def applyX := (echo c).app x

theorem xFits : (frame (applyX c)).Fits 0 x :=
  ⟨(fits (applyX c)).locals, by simp [x, Lem.ToHOL.domains], by simp [Frame.links, x, Lem.ToHOL.refs]⟩

theorem resultFits : (frame (applyX c)).Fits 0 (result c) := fits (result c)

/-- The sole premise is the pointwise equation, with a Pure binder. -/
def law := (xFits c).equation (fits (applyX c))

/-- Instantiate at true, reflect HOL equality and substitute in Trueprop. -/
def certificate : Derivation.Proof (Isabelle.HOL.axioms.obj (frame (applyX c)).sig)
    {law c} [] [] (resultFits c).sentence.val :=
  let t := (resultFits c).checked.term
  let ref : Pure.Sentence (frame (applyX c)).sig :=
    ⟨.imp (.trueprop (HOLLight.Tm.equal .bool HOLLight.Tm.truth t)) (.eq .bool HOLLight.Tm.truth t),
      HOLLight.HasType.equal trivial .truth (resultFits c).typed, .truth, (resultFits c).typed⟩
  let inst := Derivation.Proof.allE
    (p := .trueprop (HOLLight.Tm.equal .bool (.bvar 0) (.app (.const (.user 0 [])) (.bvar 0))))
    HOLLight.HasType.truth (.premise (law c) rfl)
  Derivation.Proof.substEq (p := .trueprop (.bvar 0)) (HOLLight.HasType.bvar rfl trivial)
    (.impE (.extra ref (.eqReflection ..)) inst)
    (.extra (Isabelle.HOL.truthTest _) (.refl ..))

/-- The exact qualified constant, linked claim, premise and transferred
conclusion. Type interpretations are arbitrary. -/
def Verified (d : SourceDevelopment .isabelle sources) : Prop :=
  let b := d.development
  ∃ (f : b.world.frag.Const scheme) (p : Claim b.world),
    b.world.lookup ["A", "echo"] = some ⟨scheme, f⟩ ∧ b.claim? ["Use", "yes"] = some p ∧
    p.kind = .lemma ∧ p.term = result f ∧ ∀ T : TypeModel,
      (∀ δ, Pure.Valid (Isabelle.HOL.expand ((frame (applyX f)).model (@b.world.model T) δ)) (law f)) ∧
      @Claim.value _ T p = true ∧ (translate p.term.close).holds (expand ⟨T, @b.world.model T⟩)

end Silmaril.Logic.Lem.ToIsabelle.Parsed
