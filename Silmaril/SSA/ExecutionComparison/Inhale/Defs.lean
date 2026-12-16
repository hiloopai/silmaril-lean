module

public import Silmaril.SSA.ExecutionComparison.Thms
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Thms
public import Silmaril.SSA.Krishnaswami.Ghost.Machine.Thms

/-! The pre-correction inhale from Neel Krishnaswami's theory §3.5.
Only inhale differs from the current ghost machine. See NOTICES/KrishnaswamiSSA. -/

@[expose] public section

namespace SSA.ExecutionComparison.Inhale

open Nom SepAlg
open scoped Pointwise

noncomputable section

abbrev W := Heap ℕ
abbrev El (_ : Unit) := ℕ
abbrev S := ghostSig ℕ (heapSig ℕ) El W
abbrev current := (heapMachine ℕ).withGhost El

/-- No name is made private and there is no freshness test. -/
def unrestricted (q : Fam ℕ ℕ W) (w : W) : Set (Res ℕ (ℕ × W)) :=
  {o | ∃ x p v, p ∈ q.sat x ∧ Join w p v ∧ o = Res.mk ∅ (x,v)}

def oldStep (k : S.Kind) (arg : S.Arg k) (w : W) : Option (Set (Res ℕ (S.Ret k × W))) :=
  match k, arg with
  | .inr (.inhale _), q => some (unrestricted q w)
  | k, a => current.step ⟨k,a⟩ w

def old : Machine ℕ S W where
  step a w := oldStep a.kind a.arg w

def anyName : Fam ℕ ℕ W :=
  ⟨fun _ => {emp}, ∅, fun π _ _ => by rw [Set.smul_set_singleton, NomSepAlg.smul_emp]⟩

abbrev takeName : S.Act := ⟨.inr (.inhale ()), anyName⟩
abbrev alloc : S.Act := ⟨.inl .alloc, Val.num 0⟩
abbrev free (l : ℕ) : S.Act := ⟨.inl .free, l⟩

def temp : Tree S.R Tick := Tree.bind (Tree.op alloc) fun l => Tree.op (free l)
def reveal (_ : Tick) : Tree S.R ℕ := Tree.op takeName

end
end SSA.ExecutionComparison.Inhale
