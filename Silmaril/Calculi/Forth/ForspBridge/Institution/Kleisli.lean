module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Thms
public import Silmaril.Calculi.Forth.Institution.Semantics.Defs
public import Silmaril.Calculi.ForspCategory.TreeInstitution.Defs
import Silmaril.Proofs.Calculi.Forth.ForspBridge.Kleisli

/-! # The semantic arrows agree on represented inputs -/

public section
namespace Silmaril.Calculi.Forth.ForspBridge.Model
open CategoryTheory Elgot

universe v
variable {X : Vocabulary} (M : Model X)

/-- Run the syntax functor followed by the host semantics or run the
guest semantics directly. This also covers exceptional inputs. -/
theorem elgot_arrow {m : Type → Type v} [Monad m] [LawfulMonad m] [Iterate m] [LawfulElgotMonad m]
    (h : M.guest.Handler m) (ws : List X.alphabet.Word)
    (r : M.guest.target.Reply) {o} (hr : Represents M.target r o) :
    decode <$> (M.host.elgotFunctor (forward M.target h)).map
      ((compiler X.alphabet).map (Institution.arrow ws)) o =
    some <$> (M.guest.elgotFunctor h).map (Institution.arrow ws) r :=
  Proofs.arrow M h ws r hr

/-- The raw Forsp arrow first exposes its own helpers and store.
Folding those requests and decoding the exit recovers the Forth arrow. -/
theorem open_arrow (ws : List X.alphabet.Word)
    (r : M.guest.target.Reply) {o} (hr : Represents M.target r o) :
    hide M.target (M.host.openArrow (program ws) o) =
      some <$> M.guest.treeFunctor.map (Institution.arrow ws) r :=
  Proofs.openArrow M ws r hr

end Silmaril.Calculi.Forth.ForspBridge.Model
