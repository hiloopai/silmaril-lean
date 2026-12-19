module

public import Silmaril.SSA.FeedbackMeet.Defs

/-! # Cut two exits of an unguarded loop

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

@[expose] public section
namespace SSA.FeedbackMeet.Cycles

open Ref BaseRuleRepair
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}

/-- Two exits to the whole loop. A third copy of the loop is the local back edge. -/
def ports : RTm I Γ (.prod j k) (.lab (.prod j (.prod k k))) :=
  .pair (.fst .stoup) (.pair (.snd .stoup) (.snd .stoup))

/-- Use the same handler for all three references to the loop. -/
def tie (b : RTm I Γ (.prod (.prod j (.prod k k)) k) (.lab k)) :
    RTm I Γ (.prod j k) (.lab k) :=
  .slet (.pair ports (.snd .stoup)) b

/-- Open the two exits, retaining the last parameter as a genuine fixed point. -/
def inner (s : RTm I Γ l (.lab j)) (x y : RTm I Γ l (.lab k))
    (b : RTm I Γ (.prod (.prod j (.prod k k)) k) (.lab k)) : RTm I Γ l (.lab k) :=
  .fix (.pair s (.pair x y)) b

/-- No entry is admitted. -/
def empty (I : Model N S W) (Γ : Ctx S) : (k : S.LTy) → LTyR I Γ k
  | .top => .top
  | .arr A => .arr A .bot .none
  | .prod k z => .prod (empty I Γ k) (empty I Γ z)

/-- The seed, the handlers at the two premise contracts, and the local recursion. -/
def inputs (K : LTyR I Γ j) (M V D : LTyR I Γ k) : LTyR I Γ (.prod (.prod j (.prod k k)) k) :=
  (K.prod ((M.set .none).prod (V.set .none))).prod (D.set .none)

/-- Type all three possible transfers using the whole invariant. -/
abbrev full (K : LTyR I Γ j) (B : LTyR I Γ k) := inputs K B B B

variable {d z : S.LTy}

/-- Exits available inside a separated round on the record `d × z`. -/
abbrev exits (j d z : S.LTy) : S.LTy :=
  let k := LTy.prod d z
  .prod (.prod j (.prod k k)) k

/-- Only the first group of entries can make a local recursive call. -/
def focus (P : LTyR I Γ d) (z : S.LTy) : LTyR I Γ (.prod d z) :=
  P.prod (empty I Γ z)

/-- One common component b and a possibly different component u. -/
def program (s : RTm I Γ l (.lab j)) (b : RTm I Γ (exits j d z) (.lab d))
    (u : RTm I Γ (exits j d z) (.lab z)) : RTm I Γ l (.lab (.prod d z)) :=
  .fix s (tie (.pair b u))

end SSA.FeedbackMeet.Cycles
