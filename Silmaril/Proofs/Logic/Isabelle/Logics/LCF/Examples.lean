module

public import Silmaril.Logic.Isabelle.Logics.LCF.Thms

public section
namespace Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Examples

open Silmaril.Logic.Isabelle.Logics Silmaril.Logic.Isabelle.Logics.LCF Computational

/-- Discharge the source guard by local FOL implication introduction.
The contradiction uses eq_def and the negative order axiom. -/
theorem defined_bit (b : Bool) (g : Ty) :
    system.derives [] (judgment (.neg (.eq (.bit b : Tm g .tr) .uu))) := by
  let x : FOL.Term 1 := .var 0
  let t : Tm g .tr := .bit b
  let E := lower (.eq t .uu) x
  let L := lower (.less t .uu) x
  let R := lower (.less .uu t) x
  let J := fun p => FOL.Seq.mk 1 [E] p
  have eqd : system.derives [] (J (E.iff (.conj L R))) :=
    fact (Extra.law (Law.eq_def t .uu) x)
  have toLe : system.derives [] (J (.imp E (.conj L R))) :=
    infer (.fol (.conjunct1 (Q := .imp (.conj L R) E))) (by simpa using eqd)
  have hyp : system.derives [] (J E) := infer (.fol (.hyp (by simp))) (by simp)
  have both : system.derives [] (J (.conj L R)) :=
    infer (.fol (.mp (P := E))) (by simpa using And.intro toLe hyp)
  have le : system.derives [] (J L) :=
    infer (.fol (.conjunct1 (Q := R))) (by simpa using both)
  have no : system.derives [] (J L.neg) := fact (Extra.law (Law.not_less_uu (g := g) b) x)
  have absurd : system.derives [] (J .bot) :=
    infer (.fol (.mp (P := L))) (by simpa using And.intro no le)
  exact infer (.fol (.impI (P := E) (Q := .bot))) (by simpa using absurd)

/-- The unguarded WHEN equation is false for a non-strict constant handler. -/
theorem guard_needed :
    ¬ system.derives [] (judgment (.eq
      (.when (.lam (.bit true)) (.lam (.bit false)) (.inl .uu : Tm .void (.sum .tr .tr)))
      (.app (.lam (.bit true)) (.uu : Tm .void .tr)))) := by
  intro h
  have valid := Consequence.DerivationSystem.derives_soundFor locallySound _ _ h standard
    (by simp [Consequence.listSat])
  have e := (valid_iff standard _).mp valid ⊥
  have z := law_sound standard ⊥ (Law.when_uu
    (.lam (.bit true) : Tm .void (.arr .tr .tr)) (.lam (.bit false) : Tm .void (.arr .tr .tr)))
  exact Part.some_ne_none true (e.symm.trans z)

end Silmaril.Proofs.Logic.Isabelle.Logics.LCF.Examples
