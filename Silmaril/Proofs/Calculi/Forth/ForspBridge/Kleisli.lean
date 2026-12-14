module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Thms
public import Silmaril.Calculi.Forth.Institution.Semantics.Defs
public import Silmaril.Calculi.ForspCategory.TreeInstitution.Defs

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Proofs
open CategoryTheory Elgot

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
variable {X : Vocabulary} (M : Model X) (h : M.guest.Handler m) (ws : List X.alphabet.Word)

theorem arrow (r : M.guest.target.Reply) {o} (hr : Represents M.target r o) :
    decode <$> (M.host.elgotFunctor (forward M.target h)).map
      ((compiler X.alphabet).map (Institution.arrow ws)) o =
    some <$> (M.guest.elgotFunctor h).map (Institution.arrow ws) r := by
  change decode <$> ForspElgot.after (ForspElgot.code rules (forward M.target h)
    (ForspCategory.rename (liftNames M.guest.names M.injective) (program ws)).body) o =
      some <$> Denotation.after (Denotation.code M.guest.target.rules h
        (Alphabet.mapCode M.guest.names ws)) r
  rw [rename_program, program_body, M.implements]
  have he := hr.decode_eq
  cases hr with
  | ok s =>
    exact denote_decode M.target h (.start (Alphabet.mapCode M.guest.names ws) s.stack s.world)
  | error | unbound | branch =>
    simp only [ForspElgot.after, Denotation.after, map_pure, he]

private theorem mapHEq {C D : Type*} [Category* C] [Category* D] {F G : C ⥤ D}
    (he : F = G) {x y : C} (f : x ⟶ y) : HEq (F.map f) (G.map f) := by
  cases he; rfl

theorem openArrow (r : M.guest.target.Reply) {o} (hr : Represents M.target r o) :
    hide M.target (M.host.openArrow (program ws) o) =
      some <$> M.guest.treeFunctor.map (Institution.arrow ws) r := by
  unfold hide Institution.Model.treeFunctor
  erw [← arrow M Denotation.request ws r hr]
  congr 1
  let p := ForspCategory.rename (liftNames M.guest.names M.injective) (program ws)
  let handle := forward M.target (Denotation.request (W := M.guest.target.World))
  exact congrFun (eq_of_heq (mapHEq (ForspElgot.Interpretation.fold_semantics rules handle) p.arrow)) o

end Silmaril.Calculi.Forth.ForspBridge.Proofs
