module

public import Silmaril.SSA.MixedWholeCAS.Thms

/-! Clients for strong SC from whole CAS in Neel Krishnaswami's atomic stage. -/

public section

namespace SSA.MixedWholeCAS.Client

open Nom SepAlg RAV RAV.Atomic Designated.RAV.Atomic
open Silmaril.SSA.MixedSCBounds
open scoped ProdAlg

local notation "F" => Counting.IFam ℕ
local notation "El" => SSA.Ref.TyDen (Std.base ℕ)
local notation "X" => ℕ × (Val ℕ ⊕ PUnit)

/-- The typing derives agreement at the actual CAS, before taking its step. -/
theorem replies (V : RA.View ℕ) (m : Mem ℕ)
    {d : St ℕ (gsigW ℕ F) X × Views ℕ} {n : Mem ℕ}
    (path : RPoolReaches (machW ℕ F) (Example.start ℕ, Views.init V) m d n)
    {i : Thr ℕ} {l : ℕ} {x y : Val ℕ}
    {κ : Val ℕ ⊕ PUnit → Tree (thrSig ℕ (gsigW ℕ F)).R X}
    (node : d.1.tree i = some (Tree.node ⟨.inl (.inl (.inr .cas)), (l, x, y)⟩ κ))
    (B : Finset ℕ) (b : Val ℕ ⊕ PUnit) (z : Heap ℕ) :
    (strong ℕ).ActStep ⟨.inr .cas, (l, x, y)⟩ (erase n) B b z ↔
      ∃ U n', (Atomic.mach ℕ).ActStep ⟨.inr .cas, ((l, x, y), d.2.view i)⟩ n B (b, U) n' ∧ erase n' = z := by
  have h := Example.typed (A := ℕ) (fun _ _ _ _ => False) .emp
  have hv := reg_valid (fun h => h.1 rfl) (fun h => h.2.1 rfl) (fun h => h.2.2 rfl) h ()
  obtain ⟨_, mem, vis⟩ := valid_visible (o := .none) hv (by rw [erase_emp]; rfl)
    (cur_emp V) (join_comm (join_emp m)) path node
  exact covered_cas mem vis.last.1 x y B b z

/-- Witness success on both schedulers with identical private names. -/
theorem bothFinish (V : RA.View ℕ) (m : Mem ℕ) :
    ∃ (B : Finset ℕ) (l : ℕ) (U : RA.View ℕ) (h : Hist ℕ),
      l ∉ supp (𝔸 := ℕ) m ∧ h.lastTs = 3 ∧ h.lastVal = .num 2 ∧
      RPoolExitsV (machW ℕ F) (Example.start ℕ, Views.init V) m B (l, Sum.inr PUnit.unit) U (m.insert l ⟨h⟩) ∧
      (sc ℕ F El).PoolExits (Example.start ℕ) (erase m) B (l, Sum.inr PUnit.unit) (erase (m.insert l ⟨h⟩)) := by
  obtain ⟨B, l, U, h, fresh, run, _, ts, val⟩ := Example.completes V m
  exact ⟨B, l, U, h, fresh, ts, val, run, (Example.compares V m).projects.exits (.refl ..) run.exits⟩

#print axioms replies
#print axioms bothFinish

end SSA.MixedWholeCAS.Client
