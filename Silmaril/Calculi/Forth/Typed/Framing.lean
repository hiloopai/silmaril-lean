module

public import Silmaril.Calculi.Forth.Typed.Defs

/-! # Composition and right framing of typed instructions -/

@[expose] public section
namespace Silmaril.Calculi.Forth.Typed

variable {A N P T : Type} {S : Spec A P T} {sig : Signatures N T}
variable {d : Dictionary A N P} {i j o : Shape T}

def Profile.frame {R : Effect T → Prop} (h : Profile R i o) (u : Shape T) :
    Profile R (i ++ u) (o ++ u) :=
  ⟨h.effect, h.valid, h.tail ++ u, (congrArg (· ++ u) h.input).trans (List.append_assoc ..),
    (congrArg (· ++ u) h.output).trans (List.append_assoc ..)⟩

def Instruction.frame {w : Word A N P} (h : Instruction S sig w i o) (u : Shape T) :
    Instruction S sig w (i ++ u) (o ++ u) :=
  match h with
  | .lit a => .lit a
  | .prim hp => .prim (hp.frame u)
  | .call hn => .call (hn.frame u)
  | .branch ok yes no => .branch ok (yes.frame u) (no.frame u)

def HasType.frame {ws : Code A N P} {i o : Shape T} (h : HasType S sig ws i o) (u : Shape T) :
    HasType S sig ws (i ++ u) (o ++ u) :=
  match h with
  | .nil => .nil
  | .cons f g => .cons (f.frame u) (g.frame u)

def HasType.seq {xs ys : Code A N P} {i j o : Shape T}
    (f : HasType S sig xs i j) (g : HasType S sig ys j o) : HasType S sig (xs ++ ys) i o :=
  match f with
  | .nil => g
  | .cons w ws => .cons w (ws.seq g)

def Finite.cons {w : Word A N P} {ws : Code A N P}
    (f : Finite S d [w] i j) (g : Finite S d ws j o) : Finite S d (w :: ws) i o :=
  f.seq g

def Finite.frame {ws : Code A N P} {i o : Shape T} (h : Finite S d ws i o) (u : Shape T) :
    Finite S d ws (i ++ u) (o ++ u) :=
  match h with
  | .skip => .skip
  | .seq f g => .seq (f.frame u) (g.frame u)
  | .lit a => .lit a
  | .prim hp => .prim (hp.frame u)
  | .call found f => .call found (f.frame u)
  | .branch ok f g => .branch ok (f.frame u) (g.frame u)

end Silmaril.Calculi.Forth.Typed
