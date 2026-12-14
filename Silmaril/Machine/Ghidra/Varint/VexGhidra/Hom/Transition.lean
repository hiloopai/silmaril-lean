module

public import Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom.Relation

@[expose] public section
namespace Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
open Vex

/-- Left continues at the returned configuration. Right is terminal. -/
abbrev Transition (X Y : Type) := X → Sum X Y

def seq (f g : Transition X Y) : Transition X Y :=
  fun x => match f x with
    | .inl q => g q
    | .inr y => .inr y

def walk (f : Transition X Y) : Nat → Transition X Y
  | 0 => Sum.inl
  | n+1 => seq f (walk f n)

def Related (A : X → W → Prop) (T : Y → Z → Prop) : Sum X Y → Sum W Z → Prop
  | .inl x, .inl w => A x w
  | .inr y, .inr z => T y z
  | _, _ => False

def Commutes (A : X → W → Prop) (T : Y → Z → Prop)
    (f : Transition X Y) (g : Transition W Z) : Prop :=
  ∀ x w, A x w → Related A T (f x) (g w)

/-- Both budgets may depend on the current related inputs. -/
def Chunks (A : X → W → Prop) (T : Y → Z → Prop) (a b : Nat)
    (f : Transition X Y) (g : Transition W Z) : Prop :=
  ∀ x w, A x w → ∃ i j, 0 < i ∧ i ≤ a ∧ 0 < j ∧ j ≤ b ∧
    Related A T (walk f i x) (walk g j w)

def Outcomes (f : Transition X Y) (obs : Y → O) (x : X) (o : O) : Prop :=
  ∃ n y, walk f n x = .inr y ∧ obs y = o

abbrev Config (G : Type) := Nat × G × Codec.State
abbrev Exit (E G : Type) := Except E (G × Codec.State)

def vOut : Except Fault Flow → Sum (Config Guest) (Exit Fault Guest)
  | .ok (.next p g s) => .inl (p,g,s)
  | .ok (.done g s) => .inr (.ok (g,s))
  | .error e => .inr (.error e)

def cOut : Except Codec.Fault Codec.Flow → Sum (Config Codec.Regs) (Exit Codec.Fault Codec.Regs)
  | .ok (.next p r s) => .inl (p,r,s)
  | .ok (.done r s) => .inr (.ok (r,s))
  | .error e => .inr (.error e)

def vMove (bs : List Raw.Block) (l : Codec.Layout) (x : Config Guest) :=
  vOut (vstep bs l x.1 x.2.1 x.2.2)

def cMove (is : List Codec.Instr) (l : Codec.Layout) (x : Config Codec.Regs) :=
  cOut (cstep is l x.1 x.2.1 x.2.2)

def At (B : Nat → Prop) (R : Rel) (x : Config Guest) (w : Config Codec.Regs) : Prop :=
  B x.1 ∧ x.1 = w.1 ∧ R x.2.1 w.2.1 ∧ x.2.2 = w.2.2

def Blocks (B : Nat → Prop) (R : Rel) (a b : Nat)
    (bs : List Raw.Block) (is : List Codec.Instr) (l : Codec.Layout) :=
  Chunks (At B R) (Result R) a b (vMove bs l) (cMove is l)

def finish (timeout : Y) : Sum X Y → Y
  | .inl _ => timeout
  | .inr y => y

end Silmaril.Machine.Ghidra.Varint.VexGhidra.Hom
