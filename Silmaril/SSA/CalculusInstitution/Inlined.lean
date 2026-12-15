module

public import Silmaril.SSA.CalculusInstitution.Action
public import Silmaril.SSA.CalculusInstitution.EquationAction
public import Silmaril.SSA.CalculusInstitution.Provability

/-! # Equations in Neel Krishnaswami's direct and label calculi without explicit links -/

@[expose] public section

namespace Silmaril.SSA.CalculusInstitution.Inlined

open CategoryTheory _root_.SSA Silmaril.Logic.Institution

universe u v w i

def iterAction (ε : Eff) : Action (direct ε) :=
  ⟨fun f e => SigMap.equation f e, SigMap.equation_id, fun f g e => SigMap.equation_comp f g e⟩

def labAction : Action labels :=
  ⟨SigMap.labelEquation, SigMap.labelEquation_id, SigMap.labelEquation_comp⟩

variable {H : Type i} (b : H → World.{w, v, u})

/-- Use `id` for all categorical backgrounds or `MonadWorld.world` for all
strong Elgot monads. Sentences of the classic institutions are small. -/
def iterClassic (ε : Eff) : ClassicInstitution Sig :=
  (iterAction ε).classic ((Freyd.iter ε).inFamily b) (fun _ => Freyd.sat_inlineIter b)

def pureClassic : ClassicInstitution Sig :=
  (iterAction .pure).classic (Freyd.pure.inFamily b) (fun _ => Freyd.sat_inlinePure b)

def labClassic : ClassicInstitution Sig :=
  labAction.classic (Freyd.lab.inFamily b) (fun _ => Freyd.sat_inlineLab b)

/-- The bundled versions lift sentences to the universe of linked equations. -/
def iter (ε : Eff) : Inst :=
  (iterAction ε).inst ((Freyd.iter ε).inFamily b) (fun _ => Freyd.sat_inlineIter b)

def pure : Inst :=
  (iterAction .pure).inst (Freyd.pure.inFamily b) (fun _ => Freyd.sat_inlinePure b)

def lab : Inst :=
  labAction.inst (Freyd.lab.inFamily b) (fun _ => Freyd.sat_inlineLab b)

def inlineIter (ε : Eff) : Inst.CoHom ((Freyd.iter ε).inFamily b).inst (iter b ε) :=
  (iterAction ε).comorphism _ (fun _ => Freyd.sat_inlineIter b)

def inlinePure : Inst.CoHom (Freyd.pure.inFamily b).inst (pure b) :=
  (iterAction .pure).comorphism _ (fun _ => Freyd.sat_inlinePure b)

def inlineLab : Inst.CoHom (Freyd.lab.inFamily b).inst (lab b) :=
  labAction.comorphism _ (fun _ => Freyd.sat_inlineLab b)

/-- Compile each equation locally, then inline the imported vocabulary. -/
def inlineRegion : Inst.CoHom (Freyd.lexical.inFamily b).inst (lab b) :=
  (regionToLabel.comorphism Freyd.lab b).comp (inlineLab b)

def inlineProgram : Inst.CoHom (Freyd.program.inFamily b).inst (lab b) :=
  (programToRegion.comorphism Freyd.lexical b).comp (inlineRegion b)

theorem sat_program {S : Sig} (M : ((labClassic b).room S).Mod) (p : Sentence ordinary S) :
    ((labClassic b).room S).Sat M (Freyd.inlineProgram p) ↔
      ((Freyd.program.inFamily b).room S).Sat M p :=
  (inlineProgram b).satisfaction S M p

/-- Ordinary SSA consequence with premises is exactly consequence between the
compiled label equations. The two sides range over the same interpretations. -/
theorem entails_program {S : Sig} (Γ : Set (Sentence ordinary S)) (p : Sentence ordinary S) :
    ((Freyd.program.inFamily b).room S).Entails Γ p ↔
      ((labClassic b).room S).Entails (Freyd.inlineProgram '' Γ) (Freyd.inlineProgram p) := by
  refine forall_congr' fun M => imp_congr ?_ (sat_program b M p).symm
  exact ⟨fun h _ ⟨q, hq, he⟩ => he ▸ (sat_program b M q).mpr (h q hq),
    fun h q hq => (sat_program b M q).mp (h _ ⟨q, hq, rfl⟩)⟩

end Silmaril.SSA.CalculusInstitution.Inlined
