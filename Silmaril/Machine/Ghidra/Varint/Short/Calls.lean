module

public import Silmaril.Machine.Ghidra.Varint.Defs
public import Silmaril.Machine.Ghidra.Varint.Codec.Defs
public import Silmaril.Machine.Ghidra.Varint.Short.Defs

@[expose] public section

namespace Silmaril.Machine.Ghidra.Varint.Short

inductive Call where
  | length (x : UInt64)
  | put (x : UInt64)
  | get
  deriving DecidableEq, Repr

def callSpec (c : Call) (s : Codec.State) (l : Codec.Layout) :
    Except Codec.Fault (UInt64 × Codec.State) :=
  match c with
  | .length x => .ok (measured x, s)
  | .put x => putSpec x s l
  | .get => getSpec s l

/-- Return the values in call order and the entire final state, or just the first fault. -/
def callsSpec (cs : List Call) (s : Codec.State) (l : Codec.Layout) :
    Except Codec.Fault (List UInt64 × Codec.State) :=
  match cs with
  | [] => .ok ([], s)
  | c :: rest => do
    let (n, t) ← callSpec c s l
    let (ns, u) ← callsSpec rest t l
    return (n :: ns, u)

def Call.allowed (c : Call) (s : Codec.State) (l : Codec.Layout) : Prop :=
  match c with
  | .length _ => True
  | .put x => x.toNat < 16384
  | .get => shortInput s l

/-- Check only reached calls, using the state computed by the specification. -/
def InDomain (cs : List Call) (s : Codec.State) (l : Codec.Layout) : Prop :=
  match cs with
  | [] => True
  | c :: rest => c.allowed s l ∧ ∀ n t, callSpec c s l = .ok (n, t) → InDomain rest t l

/-- A completed checked codec invocation or a successful register-only length call. -/
def Exec (c : Call) (s : Codec.State) (l : Codec.Layout)
    (y : Except Codec.Fault (UInt64 × Codec.State)) : Prop :=
  match c with
  | .length x => ∃ n t, runLength x s = .ok (n, t) ∧ y = .ok (n, t)
  | .put x => ∃ fuel, Codec.invokeChecked Codec.code .put l x s fuel = y ∧ y ≠ .error .exhausted
  | .get => ∃ fuel, Codec.invokeChecked Codec.code .get l 0 s fuel = y ∧ y ≠ .error .exhausted

/-- Each reached codec call has its own fuel witness. A fault ends the sequence. -/
def Execs (cs : List Call) (s : Codec.State) (l : Codec.Layout)
    (y : Except Codec.Fault (List UInt64 × Codec.State)) : Prop :=
  match cs with
  | [] => y = .ok ([], s)
  | c :: rest => ∃ head, Exec c s l head ∧
    match head with
    | .error e => y = .error e
    | .ok (n, t) => ∃ tail, Execs rest t l tail ∧ y = tail.map fun (ns, u) => (n :: ns, u)

end Silmaril.Machine.Ghidra.Varint.Short
