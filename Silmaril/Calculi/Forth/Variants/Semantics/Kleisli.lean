module

public import Silmaril.Calculi.Forth.Variants.Semantics.Elgot
public import Silmaril.Calculi.Forth.Variants.Semantics.Thms
public import Silmaril.Calculi.Forth.Institution.Semantics.Thms

/-! # Interpreter changes as natural transformations of program semantics -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Variants.Dialect

open CategoryTheory Institution Elgot Transport

universe v
variable {m : Type → Type v} [Monad m] [LawfulMonad m]
variable (O : Effects.Support m) {X : Alphabet} (M : Model X (sig (m := m)))

/-- Indexed outcomes with both stores are exactly the finite tree paths. -/
theorem mem_iff_returns (ws : List X.Word) (s : M.target.Store) (o : M.target.Reply) :
    (s, o) ∈ M.behavior (indexed O) ws ↔
      Denotation.Returns (O.spec M.target.handler)
        ((model O M).treeFunctor.map (arrow ws) (.ok s)) o :=
  (Set.ext_iff.mp (behavior_model O M ws) (s, o)).trans ((model O M).finite_iff_returns ws s o)

theorem eq_iff_rel (p q : List X.Word) :
    M.Sat (indexed O) (.eq p q) ↔
      (model O M).finiteFunctor.map (arrow p) = (model O M).finiteFunctor.map (arrow q) :=
  (sat_model O M _).trans ((model O M).finite_eq_iff p q)

theorem le_iff_rel (p q : List X.Word) :
    M.Sat (indexed O) (.le p q) ↔
      ((model O M).finiteFunctor.map (arrow p)).rel ⊆ ((model O M).finiteFunctor.map (arrow q)).rel :=
  (sat_model O M _).trans ((model O M).finite_le_iff p q)

variable [Iterate m] [LawfulElgotMonad m] {D E : Dialect m} (f : D ⟶ E)

def semantics (D : Dialect m) := elgotSemantics D.sig D.rules D.handler

theorem after_map (ws : List D.sig.Word) (r : D.Reply) :
    Denotation.after (Denotation.code E.rules E.handler (Alphabet.mapCode f.map ws))
        (reply f.map.atom f.world r) =
      reply f.map.atom f.world <$> Denotation.after (Denotation.code D.rules D.handler ws) r := by
  cases r with
  | ok s => exact code_map f ws s
  | error _ _ => simp [Denotation.after, reply]

/-- The component maps a terminal reply by pure reindexing, including a
fault already present on input. Naturality compares arbitrary program blocks. -/
def transformation : D.semantics ⟶ rename f.map ⋙ E.semantics where
  app _ := fun r => Pure.pure (reply f.map.atom f.world r)
  naturality _ _ ws := funext fun r =>
    (map_eq_pure_bind _ _).symm.trans ((after_map f ws r).symm.trans (pure_bind _ _).symm)

end Silmaril.Calculi.Forth.Variants.Dialect
