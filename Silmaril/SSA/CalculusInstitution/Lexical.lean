module

public import Silmaril.SSA.CalculusInstitution.Freyd
public import Silmaril.SSA.Krishnaswami.Lex.Syntax.Thms

/-! # Lexical SSA and inheritance of equations through a typed translation -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution

open CategoryTheory _root_.SSA Silmaril.Logic.Institution

universe w v u d i

/-- A typed translation within the same vocabulary. -/
structure Lowering (L K : Language.{1, 0, 0} Sig) where
  judgment : ∀ {S}, L.Judgment S → K.Judgment S
  term : ∀ {S} {j : L.Judgment S}, L.Term j → K.Term (judgment j)

namespace Lowering

variable {L K : Language.{1, 0, 0} Sig} (a : Lowering L K)
  (F : Freyd.Fragment.{w, v, u, d} K) {H : Type i} (b : H → World.{w, v, u})

def equation (S : Sig) (e : Equation L S) : Equation K S :=
  ⟨a.judgment e.judgment, a.term e.lhs, a.term e.rhs⟩

def inherited : Freyd.Fragment.{w, v, u, d} L where
  Den W _ I j := F.Den W I (a.judgment j)
  eval W _ I _ t := F.eval W I (a.term t)

def comorphism : Inst.CoHom ((a.inherited F).inFamily b).inst (F.inFamily b).inst :=
  Semantics.comorphism _ _ a.equation (𝟙 _) (fun _ _ _ => Iff.rfl)

theorem entails_iff (S : Sig) (Γ : Set (Sentence L S)) (p : Sentence L S) :
    (((a.inherited F).inFamily b).room S).Entails Γ p ↔
      ((F.inFamily b).room S).Entails
        (Sentence.translate a.equation '' Γ) (p.translate a.equation) :=
  Corridor.entails_map_iff ((a.comorphism F b).ρ.app S) (fun M => ⟨M, rfl⟩) Γ p

end Lowering

abbrev regions : Language Sig where
  Judgment S := Ctx S × Ctx S
  Term {S} j := Rgn S j.1 j.2

/-- Compile each lexical region using Krishnaswami's record of exits. -/
def regionToLabel : Lowering regions labels where
  judgment j := (j.1, lty j.2, .reg)
  term r := r.tr

def Freyd.lexical : Freyd.Fragment.{w, v, u, w} regions :=
  regionToLabel.inherited Freyd.lab

end Silmaril.SSA.CalculusInstitution
