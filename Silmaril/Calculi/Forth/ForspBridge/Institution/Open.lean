module

public import Silmaril.Calculi.Forth.ForspBridge.Institution.Kleisli
public import Silmaril.Calculi.Forth.Institution.Open.Thms

/-! # Open equations and trace inclusion at the Forsp calling convention -/

@[expose] public section
namespace Silmaril.Calculi.Forth.ForspBridge.Model
open Elgot

variable {X : Vocabulary} (M : Model X)

/-- A canonical representative for each input, including incoming faults. -/
def input (r : M.guest.target.Reply) :
    Exit M.guest.target.sig.Atom M.guest.target.sig.Name M.guest.target.sig.Op M.guest.target.World :=
  match r with
  | .ok s => .ok (store M.target s)
  | .error e s => .error (Embedding.fault e, store M.target s)

theorem represents_input (r : M.guest.target.Reply) : Represents M.target r (M.input r) := by
  cases r <;> constructor

/-- An open Forsp arrow at the Forth interface. On compiler output
the fallback is unreachable by `open_arrow`. -/
noncomputable def compiledArrow (p : List X.alphabet.Word) (r : M.guest.target.Reply) :
    Institution.Open M.guest.target.sig M.guest.target.World M.guest.target.Reply :=
  hide M.target (M.host.openArrow (program p) (M.input r)) >>= fun o => o.elim ITree.diverge pure

variable (p q : List X.alphabet.Word)

theorem compiledArrow_eq : M.compiledArrow p = M.guest.treeFunctor.map (Institution.arrow p) := by
  funext r
  erw [compiledArrow, M.open_arrow p r (M.represents_input r), bind_map_left]
  exact bind_pure _

theorem open_eq_iff :
    M.guest.Sat Institution.openTraces (.eq p q) ↔ M.compiledArrow p = M.compiledArrow q := by
  rw [compiledArrow_eq, compiledArrow_eq]
  exact M.guest.open_eq_iff p q

theorem open_le_iff :
    M.guest.Sat Institution.openTraces (.le p q) ↔
      ∀ r, ITree.TraceLE (M.compiledArrow p r) (M.compiledArrow q r) := by
  rw [compiledArrow_eq, compiledArrow_eq]
  exact M.guest.open_le_iff p q

theorem paths_iff (s : M.guest.target.Store) (e : Institution.Exit M.guest.target) :
    (s, e) ∈ M.guest.behavior Institution.paths p ↔
      Institution.Exit.observed M.guest.target (M.compiledArrow p (.ok s)) e := by
  rw [M.guest.paths_eq_treePaths, compiledArrow_eq]
  rfl

end Silmaril.Calculi.Forth.ForspBridge.Model
