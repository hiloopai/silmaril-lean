module

public import Silmaril.Calculi.Forth.Effects.Success.Defs
public import Silmaril.Calculi.Forth.Effects.Thms

public section

namespace Silmaril.Calculi.Forth.Effects.Proofs

variable {A N P W : Type} {rules : Rules A N P} {rel : PrimSpec A P W}
variable {n : Nat} {ws : Code A N P} {s t : Store A W}

private def finish (t : Store A W) : List (Code A N P) → Result A N P W
  | [] => .inl (.ok t)
  | k :: ks => .inr ⟨⟨k, t.stack, ks⟩, t.world⟩

/-- With saved frames, the final transition is a return instead of a halt. -/
private theorem framed (h : Derives rules rel n ws s t) (ks : List (Code A N P)) :
    Runs rules rel n ⟨⟨ws, s.stack, ks⟩, s.world⟩ (finish t ks) := by
  induction h generalizing ks with
  | nil s =>
    cases ks with
    | nil => exact .halt .done
    | cons _ _ => exact Step.ret.single
  | lit _ ih => exact .step .lit (ih ks)
  | prim hp _ ih => exact .step (.primOk hp) (ih ks)
  | @call i j x body rest _ _ _ hd _ _ ih it =>
    rw [show 1 + i + j = (i + j) + 1 by omega]
    exact .step (.call hd) ((ih (rest :: ks)).append (it ks))
  | @branch i j y z a stack rest _ _ _ pop _ _ ih it =>
    rw [pop, show 1 + i + j = (i + j) + 1 by omega]
    exact .step .branch ((ih (rest :: ks)).append (it ks))

/-- Split a stack of pending blocks into one structural derivation per block. -/
private inductive Blocks (rules : Rules A N P) (rel : PrimSpec A P W) :
    Nat → List (Code A N P) → Store A W → Store A W → Prop where
  | nil (s : Store A W) : Blocks rules rel 0 [] s s
  | cons {i j} {ws : Code A N P} {ks} {s u t : Store A W} :
      Derives rules rel i ws s u → Blocks rules rel j ks u t →
      Blocks rules rel (i + j) (ws :: ks) s t

private theorem splitFrames {c : Config A N P W} (h : Runs rules rel n c (.inl (.ok t))) :
    Blocks rules rel n (c.state.code :: c.state.kont) c.store t := by
  induction n generalizing c with
  | zero => cases h
  | succ n ih =>
    cases h with
    | halt hs =>
      cases hs
      exact .cons (i := 1) (j := 0) (.nil _) (.nil _)
    | step hs hr =>
      have b := ih hr
      cases hs with
      | ret =>
        rw [Nat.add_comm]
        exact .cons (.nil _) b
      | lit =>
        cases b with
        | @cons i j _ _ _ _ _ h g =>
          rw [show i + j + 1 = (i + 1) + j by omega]
          exact .cons (.lit h) g
      | primOk hp =>
        cases b with
        | @cons i j _ _ _ _ _ h g =>
          rw [show i + j + 1 = (i + 1) + j by omega]
          exact .cons (.prim hp h) g
      | call hd =>
        cases b with
        | @cons i _ _ _ _ _ _ h g =>
          cases g with
          | @cons j k _ _ _ _ _ h' g' =>
            rw [show i + (j + k) + 1 = (1 + i + j) + k by omega]
            exact .cons (.call hd h h') g'
      | branch =>
        cases b with
        | @cons i _ _ _ _ _ _ h g =>
          cases g with
          | @cons j k _ _ _ _ _ h' g' =>
            rw [show i + (j + k) + 1 = (1 + i + j) + k by omega]
            exact .cons (.branch rfl h h') g'

theorem succeedsIff : Succeeds rules rel n ws s t ↔ Derives rules rel n ws s t := by
  constructor
  · intro h
    cases splitFrames h with
    | cons d tail => cases tail; exact d
  · intro d; exact framed d []

end Silmaril.Calculi.Forth.Effects.Proofs
