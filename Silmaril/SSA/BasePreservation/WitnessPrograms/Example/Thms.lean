module

public import Silmaril.SSA.BasePreservation.WitnessPrograms.Example.Defs
import Silmaril.Proofs.SSA.BasePreservation.WitnessPrograms.Example.Trial
import Silmaril.Proofs.SSA.BasePreservation.WitnessPrograms.Example.Probe

/-! # Protect the caller while allowing the witness in the typed reply

New proofs for **Neel Krishnaswami**'s base *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.BasePreservation.WitnessPrograms.Example
open Nom Ref SSA.Std Escape SepAlg
variable (N : Type) [DecidableEq N] [Infinite N] {m : Mode} {ε : Fx}

theorem inputs (x b : N) (w : Heap N) : w ∈ (input N).sat (((), x), b) ↔ w = emp ∧ b ≠ x :=
  Proofs.inputs x b w

theorem test_iff (x b y a : N) (w : Heap N) :
    w ∈ (test N).sat (((((), x), b), y), a) ↔ a = (if y = x then b else y) ∧ w = emp :=
  Proofs.test_iff x b y a w

/-- Every trial input admits a witness. -/
theorem covered : ((code N).P.wk.and .fresh).Entails (input N).ex := Proofs.covered

/-- No equivariant function of the caller's address chooses a valid witness. -/
theorem no_selector (f : N → N) (h : ∀ (π : FinPerm N) x, f (π • x) = π • f x) (x : N) :
    emp ∉ (input N).sat (((), x), f x) :=
  Proofs.no_selector f h x

theorem trial : Proven (ProtectedNames.trial (code N)) := Proofs.trial

/-- The original program cannot be typed at the caller's stronger exit. -/
theorem no_direct {P : Assn (model N) [Addr]} (h : ∃ γ, (P.sat γ).Nonempty) :
    ¬ Proven (.reg m (Visibility.Example.restricted N) (code N).c.wk P ε) :=
  Proofs.no_direct h

/-- The alternate program can be typed at that exit, ignoring the logical witness in the exit. -/
theorem restricted : Proven (.reg .tot (Visibility.Example.restricted N).wk (alternate N) (input N) Fx.none) :=
  Proofs.restricted

/-- Its exit must allow the witness itself as reply, even in partial mode.
This is necessary for typing. It makes no assertion about aliasing in a fresh run. -/
theorem forced (x b : N) {L : LTyR (model N) [Addr, Addr] (.arr Addr)}
    {P : Assn (model N) [Addr, Addr]} (d : Proven (.reg m L (alternate N) P ε)) :
    P.sat (((), x), b) ⊆ L.at (((), x), b) b :=
  Proofs.forced x b d

theorem no_full {P : Assn (model N) [Addr, Addr]} (h : ∃ γ, (P.sat γ).Nonempty) :
    ¬ Proven (.reg m (full N) (alternate N) P ε) :=
  Proofs.no_full h

theorem equivalent : Proven (.eqReg (.arr Addr .top .one) (code N).c.wk.wk (alternate N) (input N)) :=
  Proofs.equivalent

/-- Solve the comparison by binding the address in the alternate code. -/
theorem comparison : Proven (ProducerTest.fresh (code N)) :=
  fresh (p := code N) (fun γ _ => Visibility.Example.visible N γ) (trial N)
    (covered N) (restricted N).forgetReg (equivalent N)

end SSA.BasePreservation.WitnessPrograms.Example
