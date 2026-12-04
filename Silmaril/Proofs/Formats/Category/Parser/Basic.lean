module

public import Silmaril.Formats.Category.Parser.Defs
public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

public section

namespace Silmaril.Proofs.Formats.Category.Parser
open CategoryTheory CategoryTheory.Limits Silmaril.Formats

theorem ofEncCat₂_obj_bijective : Function.Bijective RelParser.ofEncCat₂.obj := by
  let inverse (X : RelParser) : EncCat₂ := ⟨X.Input, X.Output, X.rel⟩
  exact ⟨Function.LeftInverse.injective (g := inverse) fun _ => rfl,
    Function.RightInverse.surjective (g := inverse) fun _ => rfl⟩

theorem no_terminal (T : RelParser) : IsEmpty (IsTerminal T) := ⟨fun terminal => by
  let live : RelParser := ⟨Unit, Unit, fun _ _ => True⟩
  let dead : RelParser := ⟨Unit, Unit, fun _ _ => False⟩
  let f : live ⟶ T := terminal.from live
  obtain ⟨input, _, _⟩ := f.preserves (x := ()) (y := ()) trivial
  let reject : dead ⟶ T := ⟨fun _ => none, f.project, False.elim⟩
  let accept : dead ⟶ T := ⟨fun _ => some input, f.project, False.elim⟩
  have h := congrArg (fun g : dead ⟶ T => g.transport ()) (terminal.hom_ext reject accept)
  exact Option.some_ne_none input h.symm⟩

end Silmaril.Proofs.Formats.Category.Parser
