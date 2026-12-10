module

public import Silmaril.Calculi.Forsp.Defs

/-! # Small-step semantics on persistent lists -/

@[expose] public section
namespace Silmaril.Calculi.Forsp

variable {S D P E K W : Type}

/-- Starts a list. The tail is checked lazily as computation proceeds. -/
def Obj.isSpine : Obj S D P → Bool
  | .nil | .pair .. => true
  | _ => false

/-- Self-evaluating in instruction position. -/
def Obj.isLiteral : Obj S D P → Bool
  | .data _ | .prim _ | .closure .. => true
  | _ => false

/-- Forcing these values pushes them unchanged, even symbols and lists. -/
def Obj.isPassive : Obj S D P → Bool
  | .prim _ | .closure .. => false
  | _ => true

/-- Save an outer continuation. Frames are ordered innermost first. -/
def Config.save (c : Config S D P E K W) (frames : List (Obj S D P × E)) :=
  { c with kont := c.kont ++ frames }

/-- Finishing an inner computation returns to the caller in the same step. -/
def Result.save (r : Result S D P E K W) (frames : List (Obj S D P × E)) :
    Result S D P E K W :=
  match r with
  | .more c => .more (c.save frames)
  | .error e st => .error e st
  | .done st => match frames with
    | [] => .done st
    | (body, env) :: k => .more ⟨.code body, { st with env }, k⟩

def Result.terminal : Result S D P E K W → Prop
  | .more _ => False
  | .done _ | .error .. => True

variable [DecidableEq S] (rules : Rules S W) (rel : PrimSpec S D P W)

/-- One transition. No premise refers to an evaluator or a fuel bound. -/
inductive Step : ListConfig S D P W → ListResult S D P W → Prop where
  | done {st} : Step ⟨.code .nil, st, []⟩ (.done st)
  | ret {st rest env k} :
      Step ⟨.code .nil, st, (rest, env) :: k⟩ (.more ⟨.code rest, { st with env }, k⟩)
  | improper {body st k} (h : body.isSpine = false) :
      Step ⟨.code body, st, k⟩ (.error .improperCode st)
  | quote {v rest i j st k} :
      Step ⟨.code (.pair (.sym rules.quote) (.pair v rest j) i), st, k⟩
        (.more ⟨.code rest, { st with stack := v :: st.stack }, k⟩)
  | missingQuote {i st k} :
      Step ⟨.code (.pair (.sym rules.quote) .nil i), st, k⟩ (.error .missingQuote st)
  | improperQuote {tail i st k} (h : tail.isSpine = false) :
      Step ⟨.code (.pair (.sym rules.quote) tail i), st, k⟩ (.error .improperCode st)
  | resolve {x v rest i st k} (hx : x ≠ rules.quote) (hv : lookup x st.env = some v) :
      Step ⟨.code (.pair (.sym x) rest i), st, k⟩ (.more ⟨.force v rest, st, k⟩)
  | unbound {x rest i st k} (hx : x ≠ rules.quote) (hv : lookup x st.env = none) :
      Step ⟨.code (.pair (.sym x) rest i), st, k⟩ (.error (.unbound x) st)
  | thunk {body rest i st k} (h : body.isSpine = true) :
      Step ⟨.code (.pair body rest i), st, k⟩
        (.more ⟨.code rest, ⟨st.env, .closure body st.env (rules.alloc st.world).1 :: st.stack,
          (rules.alloc st.world).2⟩, k⟩)
  | literal {v rest i st k} (h : v.isLiteral = true) :
      Step ⟨.code (.pair v rest i), st, k⟩
        (.more ⟨.code rest, { st with stack := v :: st.stack }, k⟩)
  | call {body env i rest st k} :
      Step ⟨.force (.closure body env i) rest, st, k⟩
        (.more ⟨.code body, { st with env }, (rest, st.env) :: k⟩)
  | passive {v rest st k} (h : v.isPassive = true) :
      Step ⟨.force v rest, st, k⟩
        (.more ⟨.code rest, { st with stack := v :: st.stack }, k⟩)
  | next {p rest st st' k} (h : rel p st (.next, st')) :
      Step ⟨.force (.prim p) rest, st, k⟩ (.more ⟨.code rest, st', k⟩)
  | force {p v rest st st' k} (h : rel p st (.force v, st')) :
      Step ⟨.force (.prim p) rest, st, k⟩ (.more ⟨.force v rest, st', k⟩)
  | compute {p body rest st st' k} (h : rel p st (.compute body, st')) :
      Step ⟨.force (.prim p) rest, st, k⟩
        (.more ⟨.code body, st', (rest, st'.env) :: k⟩)
  | fail {p e rest st st' k} (h : rel p st (.fail e, st')) :
      Step ⟨.force (.prim p) rest, st, k⟩ (.error e st')

/-- Exact transition count. Only a live prefix can be extended. -/
inductive Runs : Nat → ListConfig S D P W → ListResult S D P W → Prop where
  | zero {c} : Runs 0 c (.more c)
  | done {c st} (h : Step rules rel c (.done st)) : Runs 1 c (.done st)
  | error {c e st} (h : Step rules rel c (.error e st)) : Runs 1 c (.error e st)
  | step {n c c' r} (h : Step rules rel c (.more c')) (hs : Runs n c' r) :
      Runs (n + 1) c r

/-- A run bounded by fuel may stop early only at a final observation. -/
def Within (fuel : Nat) (c : ListConfig S D P W) (r : ListResult S D P W) : Prop :=
  ∃ n, n ≤ fuel ∧ Runs rules rel n c r ∧ (n = fuel ∨ r.terminal)

/-- A partial primitive relation may offer no reply. Machine errors instead
have an explicit final transition and are observable results. -/
def Stuck (c : ListConfig S D P W) : Prop :=
  ¬ ∃ r, Step rules rel c r

/-- An infinite execution on one consistent path, also for branching relations. -/
def Diverges (c : ListConfig S D P W) : Prop :=
  ∃ path : Nat → ListConfig S D P W, path 0 = c ∧
    ∀ n, Step rules rel (path n) (.more (path (n + 1)))

end Silmaril.Calculi.Forsp
