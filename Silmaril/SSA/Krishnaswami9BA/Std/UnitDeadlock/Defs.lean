module

public import Silmaril.SSA.Krishnaswami9BA.Std.UnitPred.Thms
public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitDeadlock.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Std/UnitDeadlock.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# (N3) at the standard model: `nb` does not follow from locality
(notes/concurrent/hiding.md (N3))

The program, with the formulas of `newlock` and of `fork` in brackets:

    let ℓ = newlock[emp];
    acquire ℓ;
    let a = fork[lock_½(ℓ, emp), lock_½(ℓ, emp)] (acquire ℓ; release ℓ; exit ());
    join a;
    release ℓ;
    destroy ℓ;
    exit ()

It makes its lock and its child, no token of them leaves, and its text consumes both.  It has a
type in the partial mode.  Every run of it is stuck: the child waits for `ℓ`, and the parent, which
holds `ℓ`, waits for the child.

* `Std.heldA_split`, `Std.heldA_half`: the law of `held` (syntax.md 1.6):
  `held_(q + q')(ℓ, R) = held_q(ℓ, R) ∗ lock_q'(ℓ, R)`, and at `1`:
  `held_1(ℓ, R) = held_½(ℓ, R) ∗ lock_½(ℓ, R)`.
* `Std.dlProg`, `Std.dlChild`: the program, a closed term of `CTm`.
* `Std.dlProg_der`: its derivation in the partial mode, without `eq-effect`: from `obs(⊤, ∅)` it
  exits with `obs(⊤, ∅) ∗ emp`.  After the `acquire` the parent has `held_1(ℓ, emp)`, and the law
  of `held` gives the child a half of the lock.
* `Std.dlProg_deadlock`: its tree has the shape of `Thread/UnitDeadlock.lean`.
* `Std.n3_not_nb`, `Std.n3_not_ro`, `Std.n3`: **(N3)**: the unit of the program has neither `nb`
  nor `ro`, at its precondition.
-/

@[expose] public section

namespace SSA

open Nom SepAlg Ref

open scoped Pointwise ProdAlg

namespace Std

noncomputable section

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

variable {Ax : Ref.CAx9BA (thrD16 𝔸)}

/-! ## The program -/

/-- The formula of the lock: `emp`, with the level `0`. -/
def empR : FmlInD16 (thrD16 𝔸) [] := (BodyInD16.emp).fml 0

/-- `lock_½(ℓ, emp)`, over `ℓ`, with the level `1`: what the child has at its start and at its
end. -/
def halfE : FmlInD16 (thrD16 𝔸) [Ty.base SBase.lck] :=
  ((BodyInD16.emp (Γ := [])).wk.lock (1 / 2) half_pos' half_le_one (.var .z) 0).fml 1

/-- The child, over `ℓ`: `acquire ℓ; release ℓ; exit ()`. -/
def dlChild : CTm9BA (thrD16 𝔸) [Ty.base SBase.lck] (Comp.all9BA _) (.arr .unit) .reg :=
  .acquire (.var .z) (.release (.var .z) (.app .stoup .unit))

/-- The program. -/
def dlProg : CTm9BA (thrD16 𝔸) [] .nil (.arr .unit) .reg :=
  .newlock empR
    (.acquire (.var .z)
      (.fork halfE halfE dlChild
        (.join (.var .z)
          (.release (.var (.s .z))
            (.destroy (.var (.s .z)) (.app .stoup .unit))))))

/-- The effect of the child: `acquire · release · 1`. -/
def dlEffC : Fx := Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one)

/-- The effect of the program:
`newlock · acquire · fork · (child ∥ join · release · destroy · 1)`.  It has no predicate. -/
def dlEff : Fx := Fx.both Fx.nbOnly (Fx.both Fx.none (Fx.both Fx.nbOnly (Fx.both dlEffC
  (Fx.both Fx.none (Fx.both Fx.nbOnly (Fx.both Fx.nbOnly Fx.one))))))

end

end Std

end SSA
