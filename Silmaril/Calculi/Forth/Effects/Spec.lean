module

public import Silmaril.Calculi.Forth.Effects.Defs

/-! # Operational semantics for arbitrary primitive relations -/

@[expose] public section

namespace Silmaril.Calculi.Forth.Effects

variable {A N P W : Type} (rules : Rules A N P) (rel : PrimSpec A P W)

/-- Independent transition rules. A primitive may have zero, one or many replies. -/
inductive Step : Config A N P W → Result A N P W → Prop where
  | done {s w} : Step ⟨⟨[], s, []⟩, w⟩ (.inl (.ok ⟨s, w⟩))
  | ret {s w k ks} : Step ⟨⟨[], s, k :: ks⟩, w⟩ (.inr ⟨⟨k, s, ks⟩, w⟩)
  | lit {a ws s ks w} :
      Step ⟨⟨.lit a :: ws, s, ks⟩, w⟩ (.inr ⟨⟨ws, a :: s, ks⟩, w⟩)
  | call {n ws s ks w body} (h : rules.dict n = some body) :
      Step ⟨⟨.call n :: ws, s, ks⟩, w⟩ (.inr ⟨⟨body, s, ws :: ks⟩, w⟩)
  | unknown {n ws s ks w} (h : rules.dict n = none) :
      Step ⟨⟨.call n :: ws, s, ks⟩, w⟩ (.inl (.error .unknown ⟨s, w⟩))
  | primOk {p ws s ks w t v} (h : rel p ⟨s, w⟩ (.ok ⟨t, v⟩)) :
      Step ⟨⟨.prim p :: ws, s, ks⟩, w⟩ (.inr ⟨⟨ws, t, ks⟩, v⟩)
  | primError {p ws s ks w e st} (h : rel p ⟨s, w⟩ (.error e st)) :
      Step ⟨⟨.prim p :: ws, s, ks⟩, w⟩ (.inl (.error e st))
  | branch {y n ws a s ks w} :
      Step ⟨⟨.branch y n :: ws, a :: s, ks⟩, w⟩
        (.inr ⟨⟨[.call (if rules.test a then y else n)], s, ws :: ks⟩, w⟩)
  | underflow {y n ws ks w} :
      Step ⟨⟨.branch y n :: ws, [], ks⟩, w⟩ (.inl (.error .underflow ⟨[], w⟩))

/-- Interpret the open step with a possibly partial, nondeterministic handler. -/
def Dispatch.Allows (d : Dispatch A N P W) (r : Result A N P W) : Prop :=
  match d with
  | .step t => t = r
  | .request p rest => ∃ o, rel p rest.store o ∧ resume rest o = r

/-- Exactly n transitions. Only a continuing result admits another step. -/
inductive Runs : Nat → Config A N P W → Result A N P W → Prop where
  | zero {c} : Runs 0 c (.inr c)
  | halt {c o} : Step rules rel c (.inl o) → Runs 1 c (.inl o)
  | step {n c d r} : Step rules rel c (.inr d) → Runs n d r → Runs (n + 1) c r

/-- A live prefix uses the entire budget. A terminal result can arrive early. -/
def Within (n : Nat) (c : Config A N P W) : Result A N P W → Prop
  | .inl o => ∃ k, k ≤ n ∧ Runs rules rel k c (.inl o)
  | .inr d => Runs rules rel n c (.inr d)

def Exec (c : Config A N P W) (o : Reply A W) : Prop :=
  ∃ n, Runs rules rel n c (.inl o)

def Succeeds (n : Nat) (code : Code A N P) (s t : Store A W) : Prop :=
  Runs rules rel n (Config.start code s.stack s.world) (.inl (.ok t))

/-- A stuck state has no transition, including no error transition. -/
def Stuck (c : Config A N P W) : Prop := ¬ ∃ r, Step rules rel c r

/-- One infinite path. With nondeterminism there can also be finite paths. -/
def Diverges (c : Config A N P W) : Prop :=
  ∃ path : Nat → Config A N P W, path 0 = c ∧
    ∀ n, Step rules rel (path n) (.inr (path (n + 1)))

end Silmaril.Calculi.Forth.Effects
