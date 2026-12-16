module

public import Silmaril.SSA.AssertionIdeas.Defs
public import Silmaril.SSA.AssertionPowerset.HeapTheory.Thms
public import Silmaril.SSA.AssertionCompleteness.Thms

/-!
# Integer loops in Neel Krishnaswami's powerset model

New proofs for `notes/lab-assertions-ideas.md` §6.3 (K3) and
`notes/lab-assertions-powerset.md` §7.4 (C0). See NOTICES/KrishnaswamiSSA.
The pure signature is fixed and finite. Only the length of a numeral
varies with the machine index. The test uses Mathlib's bounded evaluator.
-/

@[expose] public section

namespace Silmaril.SSA.PowersetLaws

open _root_.SSA AssertionPowerset CategoryTheory
open Nat.Partrec (Code)

inductive Symbol
  | zero | succ | probe

abbrev intTy : Ty Unit := .base ()

/-- Exit once the coded computation has halted within the given budget. -/
def probe (index input fuel : ℤ) : PUnit ⊕ ℤ :=
  if ((Denumerable.ofNat Code index.toNat).evaln fuel.toNat input.toNat).isSome
    then .inl .unit else .inr (fuel + 1)

/-- Both addresses and payloads are integers. None of the four
ordinary heap primitives occurs in the two programs. -/
abbrev integers : HeapTheory.Data where
  Base := Unit
  loc := ()
  val := ()
  base _ := ℤ
  POp := Symbol
  src
    | .zero => .unit
    | .succ => intTy
    | .probe => .prod intTy (.prod intTy intTy)
  trg
    | .zero | .succ => intTy
    | .probe => .sum .unit intTy
  pop
    | .zero => ↾(fun _ => (0 : ℤ))
    | .succ => ↾(fun (n : ℤ) => n + 1)
    | .probe => ↾(fun (p : ℤ × ℤ × ℤ) => probe p.1 p.2.1 p.2.2)

def numeral {Γ : Ctx integers.sig} : ℕ → Tm integers.sig .pure Γ intTy
  | 0 => Tm.pop (S := integers.sig) .zero .unit
  | n + 1 => Tm.pop (S := integers.sig) .succ (numeral n)

abbrev Exit : integers.sig.LTy := .arr .unit

/-- Keep the input in the environment and carry the fuel on the back edge. -/
def round (n : ℕ) : Lbl integers.sig [intTy] (.prod Exit (.arr intTy)) (.arr intTy) :=
  .lam (.case (Tm.pop (S := integers.sig) .probe (.pair (numeral n) (.pair (.var (.s .z)) (.var .z))))
    (.app (.fst .stoup) .unit) (.app (.snd .stoup) (.var .z)))

def search (n : ℕ) : Reg integers.sig [intTy] Exit :=
  .app (.fix .stoup (round n)) (numeral 0)

def jump : Reg integers.sig [intTy] Exit := .app .stoup .unit

/-- Unconditional validity in one fixed interpretation, with unrestricted exits. -/
def Valid (n : ℕ) : Prop :=
  integers.spec.Equivalent (search n) jump (fun _ _ => Set.univ) (fun _ _ => Set.univ)

/-- The earlier relative equation uses the bare heaps satisfying the precondition. -/
def BareValid (n : ℕ) : Prop :=
  AssertionIdeas.Relative integers.spec (search n) jump (fun _ _ => Set.univ) (fun _ _ => Set.univ)

end Silmaril.SSA.PowersetLaws
