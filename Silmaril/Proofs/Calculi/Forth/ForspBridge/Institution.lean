module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Defs
public import Silmaril.Calculi.Forth.ForspBridge.Relational.Thms

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open CategoryTheory
open Silmaril.Logic.Institution.Observational (Sentence)

variable {A N P W : Type} [DecidableEq N]
variable (T : Embedding.Target A N P) (spec : Effects.PrimSpec A P W)

theorem observe (ws : Code A N P) (s : Effects.Store A W) (r : Effects.Reply A W) :
    (view T).observe (ForspCategory.denote rules (liftSpec T spec) (program ws)) s r ↔
      Effects.Exec (source T) spec (.start ws s.stack s.world) r := by
  erw [ForspCategory.View.observe_iff_runs, exec_iff]
  simp only [view, ForspCategory.Program.start]
  erw [program_body]
  constructor
  · rintro ⟨_, o, rfl, h, hr⟩; exact ⟨o, h, hr⟩
  · rintro ⟨o, h, hr⟩; exact ⟨_, o, rfl, h, hr⟩

variable {X Y : Vocabulary}

theorem behavior (M : Model X) (ws : List X.alphabet.Word) :
    M.host.behavior (program ws) = M.guest.behavior Institution.finite ws := by
  ext ⟨s, r⟩
  change (view M.target).observe (ForspCategory.denote rules (liftSpec M.target M.guest.target.spec)
    (ForspCategory.rename (liftNames M.guest.names M.injective) (program ws))) s r ↔
      Effects.Exec M.guest.target.rules M.guest.target.spec
        (.start (Alphabet.mapCode M.guest.names ws) s.stack s.world) r
  erw [rename_program, observe, M.implements]

theorem hostReduct (σ : X ⟶ Y) (M : Model Y) :
    (M.reduct σ).host = M.host.reduct (signatures.map σ) := by
  unfold Model.host Model.reduct ForspCategory.Model.reduct Institution.Model.reduct
  dsimp only
  rw [liftNames_comp σ.val M.guest.names σ.property M.injective]
  rfl

theorem sentenceNatural (σ : X ⟶ Y) :
    sentence ∘ Institution.translate σ.val =
      ForspCategory.translate (signatures.map σ) ∘ sentence := by
  unfold sentence Institution.translate ForspCategory.translate
  erw [Sentence.map_comp, Sentence.map_comp]
  exact congrArg Sentence.map (funext fun ws => (rename_program σ.val σ.property ws).symm)

end Silmaril.Calculi.Forth.ForspBridge.Proofs
