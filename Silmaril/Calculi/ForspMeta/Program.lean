module

public import Silmaril.Calculi.ForspMeta.Defs

/-! # A fixed Forsp program for the list machine -/

@[expose] public section
namespace Silmaril.Calculi.ForspMeta
open Forsp

variable {S D P W : Type}

/-- Abbreviations for writing the interpreter. Each leaf either returns or
binds and calls the top value. Tests expand to ordinary lexical thunks. -/
inductive Block where
  | ret | call
  | word (w : Word) (rest : Block)
  | branch (yes no : Block)
  deriving Repr

/-- `$fn fn` in expanded Forsp syntax. -/
def call : Val S D P W :=
  Obj.list [.sym .quote, .sym .fn, .sym (.op .pop), .sym .fn]

def Block.object : Block → Val S D P W
  | .ret => .nil
  | .call => ForspMeta.call
  | .word w b => .pair (.sym (.op (.word w))) b.object
  | .branch y n => .pair y.object (.pair n.object (.pair (.sym (.op .select)) ForspMeta.call))

/-- Upper bound in core transitions, excluding the body called at a `call`
leaf. Includes the final return at each level. -/
def Block.cost : Block → Nat
  | .ret => 1
  | .call => 6
  | .word _ b => 2 + b.cost
  | .branch y n => 10 + max y.cost n.cost

namespace Program

def seq (ws : List Word) (tail : Block) : Block := ws.foldr Block.word tail

def test (w : Word) (yes no : Block) : Block := .word w (.branch yes no)

-- Throughout the dispatch tree, the remaining budget and loop thunk
-- lie underneath the fields named in the stack comments (top first).

/-- ctrl, store, frames → budget, live result, self. Call a copy of self. -/
def again : Block := seq [.more, .swap, .third] .call

def finish : Block := seq [.nip, .nip] .ret

/-- fault, store, frames. Discard the frames as well as the budget and self. -/
def fail : Block := seq [.error, .nip] finish

/-- value, rest, store, frames. -/
def push : Block := seq [.rot, .swap, .put, .swap, .code] again

/-- frames, store. A return restores only the caller's environment. -/
def returnOrStop : Block :=
  test .isEmpty (seq [.drop, .done] finish)
    (seq [.unframe, .roll4, .rot, .setEnv, .swap, .code] again)

/-- quote tail, store, frames. Skip one object without inspecting it. -/
def quoted : Block :=
  test .isPair (.word .unpair push)
    (test .isNil (seq [.drop, .missing] fail) (seq [.drop, .improper] fail))

def resolve : Block :=
  seq [.rot, .swap, .find] (.branch
    (seq [.rot, .swap, .force] again)
    (seq [.rot, .drop, .unbound] fail))

def thunk : Block :=
  seq [.rot, .alloc, .over, .getEnv, .roll4, .close, .put, .swap, .code] again

/-- command, rest, store, frames. -/
def instruction : Block :=
  test .isSymbol (test .isQuote (.word .drop quoted) resolve)
    (test .isList thunk push)

def compute : Block :=
  test .isNil (seq [.drop, .swap] returnOrStop)
    (test .isPair (.word .unpair instruction) (seq [.drop, .improper] fail))

/-- value, rest, store, frames → value, store, (rest, store.env) :: frames. -/
def save (tail : Block) : Block :=
  seq [.sink4, .over, .getEnv, .roll4, .rot, .frame, .swap, .rot] tail

/-- reply, updated store, rest, frames. Dynamic computation saves the
*updated* environment. Primitive failure also retains the updated store. -/
def reply : Block :=
  test .isNext (seq [.drop, .swap, .code] again)
    (test .isForce (seq [.payload, .rot, .swap, .force] again)
      (test .isCompute (seq [.payload, .rot, .swap] (save (.word .code again)))
        (seq [.reason, .rot, .drop] fail)))

def applyValue : Block :=
  test .isClosure (save (seq [.unclose, .bury, .setEnv, .swap, .code] again))
    (test .isPrim (seq [.rot, .swap, .invoke] reply) push)

def tick : Block :=
  .word .unmore (test .isCode (.word .uncode compute) (.word .unforce applyValue))

/-- budget, live result, self. Budget zero returns the live result unchanged. -/
def loop : Block :=
  test .zero (seq [.drop, .nip] .ret) (seq [.pred, .swap] tick)

def entry : Block := seq [.bury, .third] .call

end Program

/-- The executable interpreter. Neither the guest program, handler nor
fuel is an argument to this definition. -/
def interpreter : Val S D P W := .pair Program.loop.object Program.entry.object

/-- Data-only input prefix. The quoted object contains the whole guest
configuration, so the same interface accepts suspended computations. -/
def start (n : Nat) (c : ListConfig S D P W) : ListConfig Name (Cell S D P W) Op Unit :=
  .start (.pair (.sym .quote) (.pair (.data (.result (.more c)))
    (.pair (.data (.num n)) interpreter))) bindings [] ()

/-- Allow two input instructions, thunk creation, entry, and at most
`n + 1` trips through the loop. -/
def budget (n : Nat) : Nat := 3 + Program.entry.cost + (n + 1) * Program.loop.cost

/-- Only a completed host run with a singleton result stack is an answer. -/
def decode : ListResult Name (Cell S D P W) Op Unit → Option (ListResult S D P W)
  | .done ⟨_, [.data (.result r)], _⟩ => some r
  | _ => none

def interpret [DecidableEq S] (g : Rules S W) (h : ListHandler S D P W)
    (n : Nat) (c : ListConfig S D P W) : Option (ListResult S D P W) :=
  decode (run rules (handler g h) (budget n) (start n c))

end Silmaril.Calculi.ForspMeta
