module

public import Silmaril.Dwarf.Frame.Range.Defs

/-! # Derive unwind observations from a straight-line leaf execution -/

@[expose] public section
namespace Silmaril.Dwarf.Frame.Leaf

/-- The client fetches an instruction and supplies its consumed length and
successor only on a successful machine step. -/
inductive Step (σ : Type) where
  | call (size : Nat) (next : σ)
  | advance (size : Nat) (next : σ)
  | ret (size : Nat) (next : σ)

/-- SysV AMD64 projection. The leaf model is independent of frame data. -/
structure Model (σ : Type) where
  step : σ → Option (Step σ)
  pc : σ → Nat
  rsp : σ → Nat
  preserved : σ → List (Nat × Nat)
  observe : σ → Machine

variable {σ : Type} (m : Model σ)

def Model.site (caller : σ) (size : Nat) (entry : σ) : CallSite :=
  ⟨m.pc caller, size, m.pc entry, 16, m.rsp caller, m.preserved caller⟩

def Model.interval (s : σ) (n : Nat) : Interval :=
  ⟨m.pc s, m.pc s + n, m.observe s⟩

/-- The return step must actually restore the three caller projections. -/
def Model.restored (site : CallSite) (s : σ) : Prop :=
  m.pc s = site.address + site.size ∧ m.rsp s = site.cfa ∧ m.preserved s = site.registers

instance (site : CallSite) (s : σ) : Decidable (m.restored site s) :=
  inferInstanceAs (Decidable (m.pc s = site.address + site.size ∧
    m.rsp s = site.cfa ∧ m.preserved s = site.registers))

inductive Fault where
  | expectedCall | wrongEntry | budget | unexpectedStep (pc : Nat) | badReturn
  | section (cause : Eh.Fault)
  | unwind (cause : RangeError)
  deriving DecidableEq, Repr

/-- Include the state just before RET. The consuming range checker rejects
any non-sequential successor, missing address or zero-length step. -/
def walk (site : CallSite) : Nat → σ → Except Fault (List Interval)
  | 0, _ => .error .budget
  | fuel + 1, s =>
    match m.step s with
    | some (.ret n final) =>
      if m.restored site final then .ok [m.interval s n] else .error .badReturn
    | some (.advance n t) => (walk site fuel t).map (m.interval s n :: ·)
    | _ => .error (.unexpectedStep (m.pc s))

/-- Start before the actual call. The function boundaries come from the
client (for example, a linked symbol). No expected snapshot is an input. -/
def validate (src : Eh.Source) (caller : σ) (start stop fuel : Nat) : Except Fault Unit :=
  match m.step caller with
  | some (.call n entry) =>
    if m.pc entry = start then
      let site := m.site caller n entry
      (walk m site fuel entry).bind fun states =>
        match Eh.validateRange src site stop states with
        | .error why => .error (.section why)
        | .ok (.error why) => .error (.unwind why)
        | .ok (.ok ()) => .ok ()
    else .error .wrongEntry
  | _ => .error .expectedCall

/-- A chain of actual model steps through a successful return. -/
inductive Execution (site : CallSite) : σ → List Interval → Prop where
  | ret {s n final} (step : m.step s = some (.ret n final)) (ok : m.restored site final) :
      Execution site s [m.interval s n]
  | advance {s n t states} (step : m.step s = some (.advance n t))
      (tail : Execution site t states) : Execution site s (m.interval s n :: states)

def Correct (src : Eh.Source) (caller : σ) (start stop : Nat) : Prop :=
  ∃ n entry states frames, m.step caller = some (.call n entry) ∧ m.pc entry = start ∧
    Execution m (m.site caller n entry) entry states ∧ src.Describes frames ∧
    frames.CorrectRange (m.site caller n entry) stop states (scalarEvaluator .little)

/-- Reached by zero or more model retirements after the call. -/
inductive Reached : σ → σ → Prop where
  | here (s) : Reached s s
  | next {s t u n} (step : m.step s = some (.advance n t)) (tail : Reached t u) :
      Reached s u

/-- Recovery at a byte of an instruction whose pre-state is reachable
from the actual callee entry. An interior byte is never treated as a new RIP. -/
def Recovers (frames : DebugFrame) (site : CallSite) (entry : σ) (pc : Nat) : Prop :=
  ∃ s len t, Reached m entry s ∧
    (m.step s = some (.advance len t) ∨ m.step s = some (.ret len t)) ∧
    m.pc s ≤ pc ∧ pc < m.pc s + len ∧
    frames.CorrectCall site pc (m.observe s) (scalarEvaluator .little)

end Silmaril.Dwarf.Frame.Leaf
