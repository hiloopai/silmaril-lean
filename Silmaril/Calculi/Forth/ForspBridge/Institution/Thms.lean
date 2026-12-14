module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Defs
public import Silmaril.Calculi.Forth.ForspBridge.Relational.Thms
import Silmaril.Proofs.Calculi.Forth.ForspBridge.Institution

/-! # A span of institutions through the Forsp calling convention -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge
open CategoryTheory Silmaril.Logic.Institution

variable {A N P W : Type} [DecidableEq N]

theorem observe_iff (T : Embedding.Target A N P) (spec : Effects.PrimSpec A P W)
    (ws : Code A N P) (s : Effects.Store A W) (r : Effects.Reply A W) :
    (view T).observe (ForspCategory.denote rules (liftSpec T spec) (program ws)) s r ↔
      Effects.Exec (source T) spec (.start ws s.stack s.world) r :=
  Proofs.observe T spec ws s r

variable {X Y : Vocabulary}

theorem Model.behavior_eq (M : Model X) (ws : List X.alphabet.Word) :
    M.host.behavior (program ws) = M.guest.behavior Institution.finite ws :=
  Proofs.behavior M ws

/-- Satisfaction is preserved and reflected for both equations and refinements. -/
theorem Model.satisfaction (M : Model X) (φ : Institution.Sentence X.alphabet) :
    M.host.Sat (sentence φ) ↔ M.guest.Sat Institution.finite φ := by
  cases φ <;> simp only [ForspCategory.Model.Sat, sentence, Observational.Sentence.map,
    Observational.Sentence.Holds] <;> erw [M.behavior_eq, M.behavior_eq] <;> rfl

theorem Model.host_reduct (σ : X ⟶ Y) (M : Model Y) :
    (M.reduct σ).host = M.host.reduct (signatures.map σ) := Proofs.hostReduct σ M

theorem sentence_natural (σ : X ⟶ Y) :
    sentence ∘ Institution.translate σ.val =
      ForspCategory.translate (signatures.map σ) ∘ sentence :=
  Proofs.sentenceNatural σ

/-- All balanced Forsp sentences, tested on the paired models. -/
def room (X : Vocabulary) : Room.{0, 1, 1} :=
  ⟨ForspCategory.Sentence (signatures.obj X), Cat.of (Discrete (Model X)), fun M => M.as.host.Sat⟩

def corridor (σ : X ⟶ Y) : room X ⟶ room Y :=
  ⟨ForspCategory.translate (signatures.map σ),
    Discrete.functor (fun M => Discrete.mk (Model.reduct σ M)), fun M φ => by
      change M.as.host.Sat _ ↔ (M.as.reduct σ).host.Sat φ
      rw [Model.host_reduct]
      exact ForspCategory.Model.satisfaction _ _ _⟩

def rooms : Vocabulary ⥤ Room.{0, 1, 1} where
  obj := room
  map := corridor
  map_id X := Corridor.ext (by
    change ForspCategory.translate (signatures.map (𝟙 X)) = id
    rw [signatures.map_id, ForspCategory.translate_id]) (Discrete.functor_ext fun _ => rfl)
  map_comp σ τ := Corridor.ext (by
    change ForspCategory.translate (signatures.map (σ ≫ τ)) =
      ForspCategory.translate (signatures.map τ) ∘ ForspCategory.translate (signatures.map σ)
    rw [signatures.map_comp, ForspCategory.translate_comp]) (Discrete.functor_ext fun _ => rfl)

def institution : Inst.{1, 0, 0, 1, 1} where
  Sign := Vocabulary
  I := rooms

/-- Compile sentences and recover the independent Forth execution model. -/
def toForth : Inst.Hom institution Institution.finiteInstitution where
  Φ := alphabets
  η.app _ := ⟨sentence, Discrete.functor (fun M => Discrete.mk M.guest),
    fun M φ => M.as.satisfaction φ⟩
  η.naturality _ _ σ := Corridor.ext (sentence_natural σ) (Discrete.functor_ext fun _ => rfl)

/-- Keep Forsp sentences and interpret them in the concrete host model. -/
def toForsp : Inst.Hom institution ForspCategory.institution where
  Φ := signatures
  η.app _ := ⟨id, Discrete.functor (fun M => Discrete.mk M.host), fun _ _ => Iff.rfl⟩
  η.naturality _ _ σ := Corridor.ext rfl
    (Discrete.functor_ext fun M => congrArg Discrete.mk (Model.host_reduct σ M).symm)

end Silmaril.Calculi.Forth.ForspBridge
