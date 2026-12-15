module

public import Silmaril.SSA.Krishnaswami.Model.RAStep.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RAMachine.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Release/acquire memory: the machine (lab-assertions-par.md 9.1 to 9.3)

The actions are `read`, `write`, `cas`, `alloc`, `fork`, `join` and the choice of a scheduler.  The
view of the thread that acts is an argument of the action: `τ` is the name of its view cell.

* `raMachine 𝔸 𝕍`: the machine.  `read`, `write`, `cas` and `join` are steps on two cells
  (`readF`, `writeF`, `casF`, `joinF`); `alloc` and `fork` add a cell (`allocF`, `forkF`).
* `ra_equivariant`, `ra_noInvent` (I8), `RA.Store.w1` (W1), `raSched`.
* `ra_localAct`: every action is local, which is (I9).
* `ra_not_blocked`: no action is blocked, (I0); `RA.read_ne_none_iff`, `RA.write_ne_none_iff`,
  `RA.cas_ne_none_iff`, `RA.join_ne_none_iff`, `RA.alloc_ne_none_iff`, `RA.fork_ne_none_iff` say
  where an action faults.
* `ra_par`, `ra_par_ghost`: the rule of `par` for this machine and its ghost steps, with no
  hypothesis left on the machine.
* `RA.read_not_det`, `RA.read_not_ro`: a `read` has two outcomes from one state, and it changes the
  state.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace RA

instance instNominalUnit (𝔸 : Type) : Nominal 𝔸 Unit := Nominal.discrete 𝔸 Unit

instance instNominalBool (𝔸 : Type) : Nominal 𝔸 Bool := Nominal.discrete 𝔸 Bool

/-- The kinds of action. -/
inductive RKind
  | read
  | write
  | cas
  | alloc
  | fork
  | join
  | ch

/-- The argument of each kind.  The first name is the view of the thread. -/
abbrev RArg (𝔸 𝕍 : Type) : RKind → Type
  | .read => 𝔸 × 𝔸
  | .write => 𝔸 × 𝔸 × 𝕍
  | .cas => 𝔸 × 𝔸 × 𝕍 × 𝕍
  | .alloc => 𝔸 × 𝕍
  | .fork => 𝔸
  | .join => 𝔸 × 𝔸
  | .ch => Unit

/-- The result of each kind. -/
abbrev RRet (𝔸 𝕍 : Type) : RKind → Type
  | .read => 𝕍
  | .write => Unit
  | .cas => Bool
  | .alloc => 𝔸
  | .fork => 𝔸
  | .join => Unit
  | .ch => Bool

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

@[reducible] instance RArg.inst (k : RKind) : Nominal 𝔸 (RArg 𝔸 𝕍 k) :=
  match k with
  | .read => inferInstanceAs (Nominal 𝔸 (𝔸 × 𝔸))
  | .write => inferInstanceAs (Nominal 𝔸 (𝔸 × 𝔸 × 𝕍))
  | .cas => inferInstanceAs (Nominal 𝔸 (𝔸 × 𝔸 × 𝕍 × 𝕍))
  | .alloc => inferInstanceAs (Nominal 𝔸 (𝔸 × 𝕍))
  | .fork => inferInstanceAs (Nominal 𝔸 𝔸)
  | .join => inferInstanceAs (Nominal 𝔸 (𝔸 × 𝔸))
  | .ch => inferInstanceAs (Nominal 𝔸 Unit)

@[reducible] instance RRet.inst (k : RKind) : Nominal 𝔸 (RRet 𝔸 𝕍 k) :=
  match k with
  | .read => inferInstanceAs (Nominal 𝔸 𝕍)
  | .write => inferInstanceAs (Nominal 𝔸 Unit)
  | .cas => inferInstanceAs (Nominal 𝔸 Bool)
  | .alloc => inferInstanceAs (Nominal 𝔸 𝔸)
  | .fork => inferInstanceAs (Nominal 𝔸 𝔸)
  | .join => inferInstanceAs (Nominal 𝔸 Unit)
  | .ch => inferInstanceAs (Nominal 𝔸 Bool)

end RA

open RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

variable (𝔸 𝕍) in
/-- The signature of the release/acquire machine. -/
abbrev raSig : ActSig.{0} where
  Kind := RKind
  Arg := RArg 𝔸 𝕍
  Ret := RRet 𝔸 𝕍

@[reducible] instance raSig.instArg (k : (raSig 𝔸 𝕍).Kind) : Nominal 𝔸 ((raSig 𝔸 𝕍).Arg k) :=
  RArg.inst k

@[reducible] instance raSig.instRet (k : (raSig 𝔸 𝕍).Kind) : Nominal 𝔸 ((raSig 𝔸 𝕍).Ret k) :=
  RRet.inst k

namespace RA

/-! ## What each action does to its cells -/

/-- `read(τ, x)`: a message of `x` that the view has not passed; the view takes its view. -/
def readF (x : 𝔸) : Upd 𝔸 𝕍 𝕍 := fun c₁ c₂ b c₁' o₂ =>
  ∃ (V : View 𝔸) (H : Hist 𝔸 𝕍) (t : ℕ) (Vm : View 𝔸), c₁ = .view V ∧ c₂ = .hist H ∧
    V.ts x ≤ t ∧ H.msg t = some (b, Vm) ∧ c₁' = .view (V ⊔ Vm) ∧ o₂ = some c₂

/-- `write(τ, x, v)`: a timestamp after the view that no message of `x` has. -/
def writeF (x : 𝔸) (v : 𝕍) : Upd 𝔸 𝕍 Unit := fun c₁ c₂ _ c₁' o₂ =>
  ∃ (V : View 𝔸) (H : Hist 𝔸 𝕍) (t : ℕ), c₁ = .view V ∧ c₂ = .hist H ∧ V.ts x < t ∧
    H.msg t = none ∧ c₁' = .view (V.set x t) ∧ o₂ = some (.hist (H.add t (v, V.set x t)))

/-- `cas(τ, x, v, v')`: read a message; if its value is `v`, write `v'` at the next timestamp,
which must be free. -/
def casF (x : 𝔸) (v v' : 𝕍) : Upd 𝔸 𝕍 Bool := fun c₁ c₂ b c₁' o₂ =>
  ∃ (V : View 𝔸) (H : Hist 𝔸 𝕍) (t : ℕ) (u : 𝕍) (Vm : View 𝔸), c₁ = .view V ∧ c₂ = .hist H ∧
    V.ts x ≤ t ∧ H.msg t = some (u, Vm) ∧
    ((u ≠ v ∧ b = false ∧ c₁' = .view (V ⊔ Vm) ∧ o₂ = some c₂) ∨
      (u = v ∧ H.msg (t + 1) = none ∧ b = true ∧ c₁' = .view ((V ⊔ Vm).set x (t + 1)) ∧
        o₂ = some (.hist (H.add (t + 1) (v', (V ⊔ Vm).set x (t + 1))))))

/-- `join(τ, τ')`: the view of `τ` becomes the join, and the cell of `τ'` is dropped. -/
def joinF : Upd 𝔸 𝕍 Unit := fun c₁ c₂ _ c₁' o₂ =>
  ∃ V V' : View 𝔸, c₁ = .view V ∧ c₂ = .view V' ∧ c₁' = .view (V ⊔ V') ∧ o₂ = none

/-- `alloc(τ, v)`: a history with one message, at the timestamp `0`, with the view of `τ`. -/
def allocF (v : 𝕍) : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)
  | .view V => some (.hist (Hist.empty.add 0 (v, V)))
  | .hist _ => none

/-- `fork(τ)`: a view cell with the view of `τ`. -/
def forkF : Cell 𝔸 𝕍 → Option (Cell 𝔸 𝕍)
  | .view V => some (.view V)
  | .hist _ => none

end RA

/-! ## The machine -/

variable [Infinite 𝔸]

/-- The step of each kind of action. -/
noncomputable def rstep : (k : RKind) → RArg 𝔸 𝕍 k → Store 𝔸 𝕍 →
    Option (Set (Res 𝔸 (RRet 𝔸 𝕍 k × Store 𝔸 𝕍)))
  | .read, (τ, x), w => relStep (B := 𝕍) (Out τ x (readF x)) w
  | .write, (τ, x, v), w => relStep (B := Unit) (Out τ x (writeF x v)) w
  | .cas, (τ, x, v, v'), w => relStep (B := Bool) (Out τ x (casF x v v')) w
  | .alloc, (τ, v), w => newStep τ (supp v) (allocF v) w
  | .fork, τ, w => newStep τ ∅ forkF w
  | .join, (τ, τ'), w => relStep (B := Unit) (Out τ τ' joinF) w
  | .ch, _, w => some {o | o = Res.mk ∅ (true, w) ∨ o = Res.mk ∅ (false, w)}

variable (𝔸 𝕍) in
/-- The release/acquire machine. -/
noncomputable def raMachine : Machine 𝔸 (raSig 𝔸 𝕍) (Store 𝔸 𝕍) where
  step a w := rstep a.kind a.arg w

/-- The release/acquire machine has a scheduler. -/
noncomputable def raSched : (raMachine 𝔸 𝕍).Sched where
  ch := ⟨RKind.ch, ()⟩
  l := true
  r := false
  ne := by intro h; cases h
  fix_ch := fun _ => rfl
  fix_res := fun _ _ => rfl
  step_eq := fun _ => rfl

/-! ## A `read` is not deterministic and not read-only: (I6), (I7) -/

/-- A store in which the location `x` has two messages, and the thread `τ` has the view `0`. -/
def RA.twoMsg (τ x : 𝔸) (v : 𝕍) : Store 𝔸 𝕍 :=
  (Store.empty.put x (some (.hist
    ((Hist.empty.add 0 (v, View.zero)).add 1 (v, View.zero.set x 1))))).put τ
      (some (.view View.zero))

end SSA
