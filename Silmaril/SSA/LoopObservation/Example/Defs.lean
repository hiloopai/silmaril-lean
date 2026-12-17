module

public import Silmaril.SSA.LoopObservation.Defs
public import Silmaril.SSA.KrishnaswamiDesignations.Std.Eff.Thms

/-! # A closed unit loop over the standard heap
Neel Krishnaswami's *ssa-v2*, `notes/concurrent/ghost.md`, case (b).
These terms and the obstruction are Silmaril's. -/

@[expose] public section

noncomputable section

namespace SSA.LoopRetraction.Observation.Example

open Designated Designated.Ref Designated.SC.Std SepAlg
open SSA.Std (sigD16)
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A] {Γ : Ctx sigD16}

/-- Exactly one cell, at any address, containing a number in `V`. -/
def cell (V : Set ℕ) : Assn (model A).toInterpretation Γ where
  sat _ := {w | ∃ a n, n ∈ V ∧ w = Heap.single a (.num n)}
  smul_mem π _ _ hx := by
    obtain ⟨a, n, hn, rfl⟩ := hx
    exact ⟨π a, n, hn, Heap.smul_single π a (.num n)⟩

def pre : CAssn (thr A) Γ := liftA _ (cell A {0})

abbrev U : sigD16.LTy := .arr .unit

/-- Both invariants accept exactly a singleton zero with no thread resources. -/
def M : LTyR (thr A).parts [] U := .arr .unit (pre A) Fx.one

def L : LTyR (thr A).parts [] U := .arr .unit .top Fx.one

/-- Observe unit on any numeric cell, then pass the original argument on. -/
def h : CTm (thr A) [] .nil U (.lab U) :=
  .lam (.observe .unit (cell A Set.univ) (.app .stoup (.var .z)))

/-- Both bodies observe unit on a zero cell and exit immediately. -/
def t : CTm (thr A) [] .nil (.prod U U) (.lab U) :=
  .lam (.observe .unit (cell A {0}) (.app (.fst .stoup) (.var .z)))

/-- The exit and the pure projection are both the identity. -/
def π : CTm (thr A) [] .nil U (.lab U) := .stoup

def loop : CTm (thr A) [] .nil U (.lab U) := .fix .stoup (t A)

/-- A second instance with the same entering map and an immediate exit. -/
def immediate : CTm (thr A) [] .nil U (.lab U) := .fix .stoup (.fst .stoup)

/-- A sufficient rule selection for the premises. Neither uniformity
rule, effect transfer nor any thread constructor is used. -/
def Rules (_ : Bool) : SSA.Ref.CRuleD16 → Prop
  | .stoup | .app | .lam | .observe | .conseq | .subEffectReg | .roInv
  | .narrowReg | .forgetReg | .forgetLab | .law | .congLam | .arrEta
  | .transLab | .fst | .snd | .pair | .andBeta1 | .congApp | .congObserve
  | .eqConseq | .fix => True
  | _ => False

/-- The two loops share the exit, body and invariant. The four
distinct terms admit total typings. The final two fields check the
two harmless composite typings in the earlier rule. -/
structure Premises (D : CJudg (thr A) (eff A) → Prop) (b : Bool) : Prop where
  exit : D (.lab .tot (L A) (π A) (L A))
  body : D (.lab .tot (.prod (L A) (M A)) (t A) (M A))
  enter : D (.lab .tot (M A) (h A) (M A))
  project : D (.lab .tot (M A) (π A) (M A))
  pure : (π A).Pure
  names : (π A).KeepsNames (M A)
  back : D (.eqLab b (M A) ((h A).ssubst (π A)) .stoup (M A))
  roundTyped : D (.lab .tot (.prod (L A) (M A))
    ((t A).ssubst (.pair (.fst .stoup) ((π A).ssubst (.snd .stoup)))) (M A))
  round : D (.eqLab b (.prod (L A) (M A))
    ((t A).ssubst (.pair (.fst .stoup) ((π A).ssubst (.snd .stoup))))
    ((π A).ssubst (t A)) (M A))
  backTyped : D (.lab .part (M A) ((h A).ssubst (π A)) (M A))
  projected : D (.lab .part (L A) ((π A).ssubst (loop A)) (M A))

end SSA.LoopRetraction.Observation.Example
