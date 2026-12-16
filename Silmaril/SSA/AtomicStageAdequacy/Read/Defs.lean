module

public import Silmaril.SSA.KrishnaswamiStageClauses.RA.Atomic.StageSafety.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.ObserveInst.Thms

/-! A typed client of Neel Krishnaswami's guarded atomic stage.
The ghost action reads a heap entry. Only the computational
argument is returned. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.AtomicStageAdequacy.Read
open _root_.SSA SSA.Nom SSA.RAV.Atomic SSA.Designated.Ref
open SSA.Designated.RAV.Atomic (interp)
open scoped ProdAlg

abbrev value : sig.Ty := .base .val
abbrev ctx : Ctx sig := [value, .base .loc]
abbrev inputs : Comp ctx := .c (.c .nil)

variable {𝔸 Fam : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  {N : sig.ThrDes} (T : ThrModel (interp 𝔸 Fam) N)

/-- Read the points-to family through the heap projection. -/
def entry : Assn (interp 𝔸 Fam) (value :: ctx) where
  sat γ := (liftW Fam (ptsFam γ.1.1.2)).sat γ.2
  smul_mem π γ w h := by
    change π • w.1 = Heap.single (π γ.1.1.2) (π • γ.2)
    rw [show w.1 = Heap.single γ.1.1.2 γ.2 from h, Heap.smul_single]

def target : LTyR T.parts ctx (.arr value) := .arr value (liftA T entry) Fx.one

def pre : CAssn T ctx := (liftA T (entry.subst (.var .z))).star .emp

def program : CTm T ctx inputs (.arr value) .reg :=
  .observe value entry (.app .stoup (.var .z))

def rules (_ : Bool) (r : SSA.Ref.CRuleD16) : Prop :=
  r = .observe ∨ r = .conseq ∨ r = .app ∨ r = .stoup

end Silmaril.SSA.AtomicStageAdequacy.Read
