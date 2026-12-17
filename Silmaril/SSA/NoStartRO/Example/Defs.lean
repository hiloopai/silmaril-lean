module

public import Silmaril.SSA.KrishnaswamiDesignations.Std.Thr.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.TermNode.Thms

/-! A two-branch standard-heap region for Neel Krishnaswami's decision 78.
The formulas, terms and machine are his. This program is a Silmaril example. -/

@[expose] public section
namespace SSA.NoStartRO.Example

open Designated Designated.Ref Designated.SC.Std Nom SepAlg
open scoped ProdAlg

noncomputable section

variable {A : Type} [DecidableEq A] [Infinite A]

abbrev Γ : Ctx SSA.Std.sigD16 := [.sum .unit .unit, .base .lck]
abbrev K : SSA.Std.sigD16.LTy := .arr .unit

/-- The inner whole lock protects the empty part. -/
def inner (a : A) : SSA.Std.Fml A := ⟨.lock 1 zero_lt_one le_rfl a .emp 0, 0⟩

/-- The outer lock protects the inner lock at its own name. The formula
is finite and precise. The two whole cells cannot coexist. -/
def outer (a : A) : SSA.Std.Fml A := ⟨.lock 1 zero_lt_one le_rfl a (inner a).body 0, 0⟩

def entry : FmlIn (thr A) Γ where
  «at» γ := Sum.elim (fun _ => outer γ.1.2) (fun _ => inner γ.1.2) γ.2
  at_smul π γ := by rcases γ with ⟨g, t | t⟩ <;> rfl
  lv := 0
  lvl_at γ := by rcases γ with ⟨g, t | t⟩ <;> rfl

def result : FmlIn (thr A) Γ where
  «at» γ := inner γ.1.2
  at_smul _ _ := rfl
  lv := 0
  lvl_at _ := rfl

def pre : CAssn (thr A) Γ := entry.assn
def out : LTyR (thr A).parts Γ K := .arr .unit result.assn.wk Fx.one

/-- Destroy in the left branch, then return unit. The right branch returns immediately. -/
def program : CTm (thr A) Γ (Comp.all Γ) K .reg :=
  .case (.var .z) (.destroy (.var (.s (.s .z))) (.app .stoup .unit)) (.app .stoup .unit)

/-- Use the entry itself as the invariant and the empty separating frame. -/
def strengthened : LTyR (thr A).parts Γ K := ((out.and pre).star .emp).seq Fx.one
def inputs : CAssn (thr A) Γ := (pre.and pre).star .emp

def left (a : A) : (model A).env Γ := (((), a), .inl ())
def right (a : A) : (model A).env Γ := (((), a), .inr ())

def before (a : A) : LPart A (Heap A) (thr A).Fml :=
  (cell (Heap A) a (LCell.full false (inner a)), .none)
def after (a : A) : LPart A (Heap A) (thr A).Fml :=
  (cell (Heap A) a (LCell.full false ⟨.emp, 0⟩), .none)

end
end SSA.NoStartRO.Example
