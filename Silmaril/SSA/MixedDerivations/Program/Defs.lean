module

public import Silmaril.SSA.MixedDerivations.Allocation.Defs
public import Silmaril.SSA.MixedDerivations.Typing.Defs

/-! An SSA region over Neel Krishnaswami's atomic signature. Its
computational inputs are an address and an initial value. The ghost
binder is absent from the computational context of the jump. -/

noncomputable section
@[expose] public section
namespace Silmaril.SSA.MixedDerivations.Allocation
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg SSA.Guarded.Ref Silmaril.SSA.MixedSafety
open scoped ProdAlg

abbrev loc : Atomic.sig.Ty := .base .loc
abbrev valTy : Atomic.sig.Ty := .base .val
abbrev ctx : Ctx Atomic.sig := [valTy, loc]
abbrev mark : Comp ctx := .c (.c .nil)

/-- The points-to family uses just one heap entry. -/
def entry {Γ : Ctx Atomic.sig} (x : Tm Atomic.sig .pure Γ loc) (y : Tm Atomic.sig .pure Γ valTy) :
    Assn interp Γ where
  sat γ := (liftHeap (Cells ℕ Unit) (Std.ptValF (interp.val x γ))).sat (interp.val y γ)
  smul_mem π γ w h := by
    change π • w.1 = Heap.single (interp.val x (π • γ)) (interp.val y (π • γ)) ∧ π • w.2 = emp
    rw [interp.val_smul, interp.val_smul, Set.mem_singleton_iff.mp h.1, Heap.smul_single, h.2,
      NomSepAlg.smul_emp]
    exact ⟨rfl, rfl⟩

def original : CAssn threads ctx := liftA threads (entry (.var (.s .z)) (.var .z))

def token : CAssn threads (loc :: ctx) :=
  liftA threads (allocSpec.postAt (.var .z) .unit)

def probe : Assn interp (valTy :: loc :: ctx) := entry (.var (.s (.s (.s .z)))) (.var .z)

def pre : CAssn threads ctx := (liftA threads (allocSpec.preAt (.var .z) .unit)).star original

def target : LTyR threads.parts ctx (.arr loc) := .arr loc (token.star original.wk) Fx.one

def program : CTm threads ctx mark (.arr loc) .reg :=
  .op (.inr .allocAt) (.var .z) (.observe valTy probe (.app .stoup (.var .z)))

def grade (E : CEffAlg threads) : E.E ctx :=
  E.seq (E.act (.inr .allocAt) (.var .z)) (E.seq E.observe E.one)

def rules (_ : Bool) (r : SSA.Ref.CRuleD16) : Prop := r ≠ .roInv

def laws : CAx threads := fun _ _ _ _ => False

/-- Concrete input: one owned heap entry and no protocol cell yet. -/
def inputs (d : ℕ) (v : Val ℕ) : interp.env ctx := (((), d), v)

def owned (d : ℕ) (v : Val ℕ) : Atomic.APart ℕ Unit threads.Fml :=
  ((ofHeap (Heap.single d v), FMap.empty), FMap.empty, FMap.empty, FMap.empty)

def view (d : ℕ) (v : Val ℕ) : RA.View ℕ := vofHeap (Heap.single d v)

def names (d : ℕ) (v : Val ℕ) : Finset ℕ :=
  supp (inputs d v) ∪ supp (view d v) ∪ supp (owned d v)

end Silmaril.SSA.MixedDerivations.Allocation
