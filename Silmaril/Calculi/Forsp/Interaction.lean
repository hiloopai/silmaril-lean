module

public import Silmaril.Calculi.Forsp.Machine

/-!
# Execution by primitive requests

The direct machine takes a handler before it starts. Here we first run
local transitions and suspend at each primitive. The continuation accepts
an arbitrary reply, including control and changes to the explicit world.
The same request can be explored with different replies.
-/

@[expose] public section
namespace Silmaril.Calculi.Forsp

inductive Interaction (S D P E K W : Type) where
  | stop (out : Result S D P E K W)
  | ask (op : P) (st : Store E K W)
      (reply : Action S D P × Store E K W → Interaction S D P E K W)

variable {S D P E K W : Type} {m : Type → Type}

/-- Interpret a request tree in any monad. Silent transitions never bind. -/
def Interaction.handle [Monad m] (h : HandlerM m S D P E K W) :
    Interaction S D P E K W → m (Result S D P E K W)
  | .stop r => pure r
  | .ask p st k => h p st >>= fun reply => handle h (k reply)

variable [DecidableEq S] [EnvOps S (Obj S D P) E] [StackOps (Obj S D P) K]

/-- Fuel counts exactly the same transitions as in `runM`, including
the request itself. The next request is built only after a reply. -/
def interact (rules : Rules S W) : Nat → Result S D P E K W → Interaction S D P E K W
  | 0, r => .stop r
  | n + 1, .more c =>
    match dispatch rules c with
    | .transition r => interact rules n r
    | .request p rest => .ask p c.store fun a => interact rules n (resume rest c.kont a)
  | _ + 1, r => .stop r

def runInteraction [Monad m] (rules : Rules S W) (h : HandlerM m S D P E K W)
    (fuel : Nat) (cfg : Config S D P E K W) : m (Result S D P E K W) :=
  (interact rules fuel (.more cfg)).handle h

end Silmaril.Calculi.Forsp
