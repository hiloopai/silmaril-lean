module

public import Silmaril.SSA.ClosedPoolSafety.Thms
public import Silmaril.SSA.Krishnaswami.Std.AxAgree.Thms

/-!
# Availability of ghost resources in Neel Krishnaswami's heap model

The only base step with an empty outcome set is an inhale. A family
is available when every heap is compatible with some member.
-/

@[expose] public section

namespace SSA.ClosedPoolSafety

open SepAlg Ref SSA.Std

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Does an inhale offer any resource compatible with the current heap?
Other actions pass this test, even if they can fault. -/
def hasResources (w : Heap 𝔸) : (model 𝔸).sig.Act → Prop
  | ⟨.inr (.inhale A), v⟩ =>
    ∃ a p wp, p ∈ (show Fam 𝔸 ((model 𝔸).ty A) (Heap 𝔸) from v).sat a ∧ Join w p wp
  | _ => True

/-- Some thread is at an inhale that cannot supply resources in this heap. -/
def unavailableInhale {X : Type} [Nom.Nominal 𝔸 X] (σ : St 𝔸 (model 𝔸).sig X) (w : Heap 𝔸) : Prop :=
  ∃ (i : Thr 𝔸) (k : (model 𝔸).sig.Kind) (v : (model 𝔸).sig.Arg k)
    (κ : (model 𝔸).sig.Ret k → Tree (thrSig 𝔸 (model 𝔸).sig).R X),
    σ.tree i = some (Tree.node ⟨.inl k, v⟩ κ) ∧ ¬ hasResources w ⟨k, v⟩

/-- A uniform check on an annotated action, independent of reachability. -/
def availableAction : (thrSigF 𝔸 (thr 𝔸).Fml (model 𝔸).sig).Act → Prop
  | ⟨.inl k, v⟩ => ∀ w : Heap 𝔸, hasResources w ⟨k, v⟩
  | _ => True

end SSA.ClosedPoolSafety
