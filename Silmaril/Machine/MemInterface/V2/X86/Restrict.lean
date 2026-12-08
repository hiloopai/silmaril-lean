module

public import Silmaril.Machine.MemInterface.V2.X86.Defs
public import Silmaril.Machine.MemInterface.V2.Restrict.Defs

/-!
# Restriction along `PEmpty ⟶ X86FenceKind`

The unique injection `PEmpty ⟶ X86FenceKind` from `noFenceToX86FenceKind`
(defined in `X86/Defs`) induces restriction functors:

1. **Step-model restriction**: every x86 step model restricts to a no-fence
   step model; barrier commands cannot be issued (the barrier type `PEmpty`
   is uninhabited).

2. **Monadic-implementation restriction**: every x86 monadic implementation
   restricts to a no-fence implementation.

We verify that these are well-formed functors and that the no-fence interface
indeed has no barrier commands.
-/

@[expose] public section

namespace Silmaril.Machine.MemInterface.V2.X86

open CategoryTheory MemInterface V2.StepCat V2.MonadImpl

/-! ## The restriction functors -/

/-- Restriction of x86 step models to no-fence step models. -/
def noFenceStepRestrict : StepModel x86Interface ⥤ StepModel noFenceInterface :=
  StepCat.restrictFunctor noFenceToX86

/-- Restriction of x86 monadic implementations to no-fence implementations. -/
def noFenceImplRestrict : MonadImpl x86Interface ⥤ MonadImpl noFenceInterface :=
  MonadImpl.restrictFunctor noFenceToX86

/-! ## No barrier commands in the no-fence interface -/

/-- The no-fence interface has no barrier commands: any barrier command requires
a value of type `PEmpty`, which is uninhabited. -/
theorem noFenceInterface_no_barrier (c : noFenceInterface.Cmd) :
    (∃ n nt req, c = V2.Cmd.read n nt req) ∨
    (∃ n nt req d t, c = V2.Cmd.write n nt req d t) := by
  match c with
  | V2.Cmd.read n nt req    => exact Or.inl ⟨n, nt, req, rfl⟩
  | V2.Cmd.write n nt req d t => exact Or.inr ⟨n, nt, req, d, t, rfl⟩
  | V2.Cmd.barrier k          => exact k.elim

/-! ## Step of a restricted model -/

/-- The step function of a restricted model: command is translated via
`noFenceToX86.cmdMap`, and the reply is adapted back via `noFenceToX86.replyMap`.

For read and write commands, the translation is the identity (they don't
mention the barrier type); barrier commands cannot arise in `noFenceInterface`. -/
theorem noFenceStep_step (M : StepModel x86Interface)
    (s : M.State) (c : noFenceInterface.Cmd) :
    (noFenceStepRestrict.obj M).step s c =
      let (r, s') := M.step s (noFenceToX86.cmdMap c)
      (noFenceToX86.replyMap c r, s') := rfl

/-- For read and write commands, the reply translation is the identity, so the
restricted model's step equals the original model's step on those commands. -/
theorem noFenceStep_read (M : StepModel x86Interface) (s : M.State)
    (n nt : ℕ) (req : V2.MemRequest n nt 64 Unit X86AccessDescriptor) :
    (noFenceStepRestrict.obj M).step s (.read n nt req) =
      M.step s (.read n nt req) := rfl

theorem noFenceStep_write (M : StepModel x86Interface) (s : M.State)
    (n nt : ℕ) (req : V2.MemRequest n nt 64 Unit X86AccessDescriptor)
    (d : Fin n → UInt8) (t : Fin nt → Bool) :
    (noFenceStepRestrict.obj M).step s (.write n nt req d t) =
      M.step s (.write n nt req d t) := rfl

end Silmaril.Machine.MemInterface.V2.X86
