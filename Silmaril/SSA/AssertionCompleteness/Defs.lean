module

public import Mathlib.Computability.Halting
public import Mathlib.Computability.Reduce
public import Silmaril.SSA.Krishnaswami.Ref.Judge.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms

/-!
# Neel Krishnaswami's assertion calculus, C0

New Silmaril constructions for *ssa-v2*, `notes/lab-assertions.md` §6.4
and `notes/lab-assertions-ideas.md` §6.3. See the [source guide](README.md).
The heap machine is unchanged. One total pure operation, with a program
literal, checks a bounded computation and advances its fuel.
-/

@[expose] public section

namespace Silmaril.SSA.AssertionCompleteness

open _root_.SSA
open Nat.Partrec (Code)

/-- A common numeric interpretation. Names are treated as zero by the test. -/
def number : Val ℕ → ℕ
  | .num n => n
  | .name _ => 0

/-- The only added pure operation. Each application does finite work. -/
def probe (c : Code) (v fuel : Val ℕ) : PUnit ⊕ Val ℕ :=
  if (c.evaln (number fuel) (number v)).isSome then .inl .unit
  else .inr (.num (number fuel + 1))

abbrev V : Ty Std.SBase := .base .val

/-- Retain all standard action arities and pure instructions. -/
abbrev sig : Sig :=
  { Std.sig with
    POp := Std.SPOp ⊕ Code
    psrc := fun p => match p with | .inl q => Std.sig.psrc q | .inr _ => .prod V V
    ptrg := fun p => match p with | .inl q => Std.sig.ptrg q | .inr _ => .sum .unit V }

def pop : (p : sig.POp) → Ref.TyDen (Std.base ℕ) (sig.psrc p) →
    Ref.TyDen (Std.base ℕ) (sig.ptrg p)
  | .inl p, x => Std.pop p x
  | .inr c, x => probe c x.1 x.2

theorem probe_smul (π : Nom.FinPerm ℕ) (c : Code) (v k : Val ℕ) :
    probe c (π • v) (π • k) = π • probe c v k := by
  have fixed (y : Val ℕ) : number (π • y) = number y := by cases y <;> rfl
  simp only [probe, fixed]
  split <;> rfl

/-- The port's standard model on natural-number names, with the pure test. -/
noncomputable abbrev model : Ref.Model ℕ sig (Heap ℕ) where
  base := Std.base ℕ
  pop := pop
  pop_smul p π v := by
    cases p with
    | inl f => exact Std.pop_smul f π v
    | inr c => exact probe_smul π c v.1 v.2
  mach := Std.mach ℕ
  sched := Std.sched
  loc := .loc
  ofName := id
  ofName_smul := fun _ _ => rfl

abbrev Exit : sig.LTy := .arr .unit
abbrev Region (Γ : Ctx sig) := Ref.RTm model Γ Exit .reg

section UnitExit

variable {S : Sig} {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
    {I : Ref.Model N S W} {Γ : Ctx S}

def stop : Ref.RTm I Γ (.arr .unit) .reg := .app .stoup .unit

/-- An unguarded recursive jump. -/
def spin : Ref.RTm I Γ (.arr .unit) .reg := .app (.fix .stoup (.snd .stoup)) .unit

/-- Unrestricted postcondition. Both sides must be safe in every frame. -/
def Equivalent (r s : Ref.RTm I Γ (.arr .unit) .reg) (P : Ref.Assn I Γ := .top) : Prop :=
  Ref.EqReg (.arr .unit .top .none) r s P

end UnitExit

/-- The input stays in the environment. The recursive label carries the fuel. -/
def body (c : Code) : Ref.RTm model [V] (.prod Exit (.arr V)) (.lab (.arr V)) :=
  .lam (.case (Tm.pop (S := sig) (.inr c) (.pair (.var (.s .z)) (.var .z)))
    (.app (.fst .stoup) .unit) (.app (.snd .stoup) (.var .z)))

def search (c : Code) : Region [V] :=
  .app (.fix .stoup (body c)) (Tm.pop (S := sig) (.inl (.num 0)) .unit)

def closed (c : Code) : Region [] := .let_ (Tm.pop (S := sig) (.inl (.num 0)) .unit) (search c)

/-- Inspect one program literal in each of two fixed equation templates. -/
def Never (c : Code) : Prop := Equivalent (closed c) spin
def Always (c : Code) : Prop := Equivalent (search c) stop

namespace Standard

abbrev Bit : Std.sig.Ty := .sum .unit .unit
abbrev Inputs : Ctx Std.sig := [Bit, V]

/-- Allow a left tag unconditionally, a right tag only with a finite witness. -/
noncomputable def allowed (c : Code) : Ref.Assn (Std.model ℕ) Inputs :=
  .pure (fun γ => γ.2 = .inl .unit ∨ (c.evaln (number γ.1.2) 0).isSome)
    (by rintro π ⟨⟨_, v⟩, b⟩ h; cases v <;> cases b <;> exact h)

/-- Only the precondition varies. There are no new operations or loops. -/
def LeftOnly (c : Code) : Prop :=
  Ref.EqReg (.arr Bit .top .none) (.app .stoup (.var .z)) (.app .stoup (.inl .unit)) (allowed c)

end Standard

end Silmaril.SSA.AssertionCompleteness
