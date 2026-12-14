module

public import Silmaril.Calculi.Forth.Typed.Framing
public import Silmaril.Calculi.Forth.Typed.Model

/-! # Stack types for live control and saved continuations -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed

variable {A N P T : Type} (S : Spec A P T) (sig : Signatures N T)

/-- Each saved suffix accepts the result of the preceding block. -/
inductive Frames : List (Code A N P) → Shape T → Shape T → Prop where
  | nil {i} : Frames [] i i
  | cons {k ks i j o} (head : HasType S sig k i j) (tail : Frames ks j o) : Frames (k :: ks) i o

/-- The target shape of the entire continuation is invariant under steps. -/
inductive Ready : State A N P → Shape T → Prop where
  | mk {ws xs ks i j o} (data : Fits S i xs) (code : HasType S sig ws i j)
      (kont : Frames S sig ks j o) : Ready ⟨ws, xs, ks⟩ o

def Returns (o : Shape T) : Outcome A → Prop
  | .ok xs => Fits S o xs
  | .error _ => False

def Progress (o : Shape T) : Move A N P → Prop
  | .more c => Ready S sig c o
  | .halt r => Returns S o r

end Silmaril.Calculi.Forth.Typed
