module

public import Silmaril.SSA.HeapLocal.Frame.Thms
public import Silmaril.SSA.HeapSlice.Parameters

/-! # One-cell programs, Neel Krishnaswami's heap note §§4.1 and 5.1 -/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable (A : Type) [DecidableEq A]

abbrev Values := pure A (Heap A) (Val A)

def view : Hom (pts A) (tensor (Values A) (pts A)) where
  toFun p := ⟨p.2, p, (pts A).fp p, SepAlg.join_comm (SepAlg.join_emp _)⟩
  map_smul _ _ := Split.Pair.ext rfl rfl
  map_fp _ := rfl

variable [Infinite A] (b : Bool)

def read : Hom (pts A) (T b (tensor (Values A) (pts A))) :=
  (view A).comp (HeapLocal.unit b _)

def write : Hom (tensor (Values A) (pts A)) (T b (pts A)) where
  toFun p := ⟨p.fp, Out.ok ∅ (p.snd.1, p.fst), .success ∅ _ (by
    rw [Heap.join_dom p.join]
    exact Finset.sdiff_subset.trans (by simp [pts]))⟩
  map_smul π p := Local.ext rfl (by
    change _ = π • Out.ok ∅ (p.snd.1, p.fst)
    rw [Out.smul_ok, Finset.map_empty]; rfl)
  map_fp _ := rfl

def free : Hom (pts A) (T b (HeapSlice.unit A (Heap A))) where
  toFun x := ⟨(pts A).fp x, Out.ok ∅ (), .success ∅ _ (Finset.sdiff_subset.trans (Finset.empty_subset _))⟩
  map_smul π x := Local.ext ((pts A).fp_smul π x) (by
    change _ = π • Out.ok (X := (HeapSlice.unit A (Heap A)).carrier) ∅ ()
    rw [Out.smul_ok, Finset.map_empty]; rfl)
  map_fp _ := rfl

/-- Private cell with a chosen representative. Only the orbit for fresh names is used. -/
def cell (v : Val A) (l : A) : T b (pts A) :=
  ⟨Heap.empty, Out.ok {l} (l, v), .success {l} _ (by simp [pts])⟩

noncomputable def newCell (v : Val A) : T b (pts A) :=
  cell A b v (Infinite.exists_notMem_finset (supp (𝔸 := A) v)).choose

end Silmaril.SSA.HeapLocal
