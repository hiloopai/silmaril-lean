module

public import Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed.Defs

public section
namespace Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed.Proofs
open Core
variable {H : Header} {G : Group H} {L : Labels G indexed} {V : H.Atom → Type}
  {q : H.Index → At H} {E : Contexts G} (h : Stable V q E)

theorem left {s : Field H} {a : Code s} (x : Branching.Tree (forget L) V a) :
    ∀ {u} (m : Match V q s u), decode h (encode h x m) m = x := by
  induction x with
  | atom d x => rintro _ ⟨_,e⟩; exact congrArg (Branching.Tree.atom d) (e.symm_apply_apply x)
  | node i c _ ih => rintro _ ⟨_⟩; exact congrArg (Branching.Tree.node i c) (funext fun j => ih j _)
  | pair _ _ l r => intro _ m; cases m; rename_i a _ b; exact congrArg₂ Branching.Tree.pair (l a) (r b)
  | many n _ ih => intro _ m; cases m; rename_i a; exact congrArg (Branching.Tree.many n) (funext fun j => ih j a)
  | power d xs ih =>
    intro _ m; cases m; rename_i l _ r; cases l; rename_i e
    exact congrArg (Branching.Tree.power d) (funext fun j => (ih _ r).trans (congrArg xs (e.symm_apply_apply j)))

theorem right {s : Field H} {a : Code s} {u : Context s} (y : Tree L E a u) :
    ∀ m : Match V q s u, encode h (decode h y m) m = y := by
  induction y with
  | atom d x => rintro ⟨_,e⟩; exact congrArg (Tree.atom d) (e.apply_symm_apply x)
  | node i c _ ih => rintro ⟨_⟩; exact congrArg (Tree.node i c) (funext fun j => ih j _)
  | pair _ _ l r => intro m; cases m; rename_i a b; exact congrArg₂ Tree.pair (l a) (r b)
  | many n _ ih => intro m; cases m; rename_i a; exact congrArg (Tree.many n) (funext fun j => ih j a)
  | power d xs ih =>
    intro m; cases m; rename_i l r; cases l; rename_i e
    exact congrArg (Tree.power d) (funext fun j => (ih _ r).trans (congrArg xs (e.apply_symm_apply j)))

end Silmaril.Logic.Lem.Datatype.Positive.Branching.Changing.Fixed.Proofs
