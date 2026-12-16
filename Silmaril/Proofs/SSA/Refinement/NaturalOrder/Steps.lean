module

public import Silmaril.SSA.Refinement.NaturalOrder.TransferDefs
import Silmaril.SSA.Krishnaswami.Thread.PoolHoles.Thms

/-! Standard-model calculations for Neel Krishnaswami's *ssa-v2* §§N6–N8.
The singleton and handle arguments adapt Silmaril's `Refinement.Outbox.N5`. -/

public section

namespace SSA.Refinement.NaturalOrder

open Nom SepAlg Machine Outbox.N5
open scoped ProdAlg

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {D : Finset A} {l : A} {P : Finset A → Set (X × Resources A)}
  {Sp : Finset A → Set (Resources A)}

local notation "M" => Ref.ModelD16.Mt (Std.modelD16 A)
local notation "sem" => Std.Fml.sem
local notation "Tsig" => thrSigF A (Std.Fml A) (Ref.ModelD16.sig (Std.modelD16 A))

namespace Proofs

theorem actStep {a : (Std.modelD16 A).sig.Act} {h h' : Heap A} {y}
    (st : (M).Step (Tree.op a) h ∅ (Tree.ret y) h') : (M).ActStep a h ∅ y h' := by
  obtain ⟨o, b, hs, hb, hsub, _, hd, he⟩ := step_op_iff.mp st
  cases Tree.ret_inj he
  exact ⟨o, hs, hb, hsub, hd⟩

theorem after_base {a : (Std.modelD16 A).sig.Kind} {x : (Std.modelD16 A).sig.Arg a}
    {k : (Tsig).R ⟨.inl a, x⟩ → Program A X} {h h' : Heap A} {t : Tok A (Std.Fml A)} {y}
    (hs : (M).SafeDRev sem P Sp D (Tree.node ⟨.inl a, x⟩ k) (h, t))
    (st : (M).ActStep ⟨a, x⟩ h ∅ y h') :
    ∃ K, (M).SafeDRev sem P Sp K (k y) (h', t) := by
  obtain ⟨_, step⟩ := hs.unfold.base a x k rfl _ _ (join_emp h)
  obtain ⟨z, hz, last⟩ := step _ _ _ st (Finset.disjoint_empty_left _)
  have eq := join_cancel hz (join_emp h')
  subst z
  exact ⟨_, last⟩

theorem after_read {k : Val A → Program A X} {v : Val A} {t : Tok A (Std.Fml A)}
    (hs : (M).SafeDRev sem P Sp D (read l k) (Heap.single l v, t)) :
    ∃ K, (M).SafeDRev sem P Sp K (k v) (Heap.single l v, t) :=
  after_base hs (actStep (Std.step_read_iffD16.mpr ⟨Std.single_val_self l v, rfl, rfl⟩))

theorem safe_read {k : Val A → Program A X} {v : Val A} {t : Tok A (Std.Fml A)}
    (hs : Supports (↑D : Set A) (read l k))
    (hk : ∀ K, D ⊆ K → supp (𝔸 := A) v ⊆ K →
      (M).SafeDRev sem P Sp K (k v) (Heap.single l v, t)) :
    (M).SafeDRev sem P Sp D (read l k) (Heap.single l v, t) := by
  refine safeD_baseRev hs fun g w hj => ?_
  have e := Heap.join_val hj (Std.single_val_self l v)
  refine ⟨fun bad => Std.read_ne_none_ofD16 e ((Std.mt_stepD16 ..).symm.trans bad), ?_⟩
  rintro B b w' ⟨_, hs, hm, hb, _⟩ _
  obtain ⟨_, rfl, rfl⟩ := Std.read_memD16 e ((Std.mt_stepD16 ..).symm.trans hs) hm hb
  refine ⟨_, hj, hk _ (Finset.subset_union_left.trans Finset.subset_union_left) ?_⟩
  rw [supp_prod]
  exact Finset.subset_union_left.trans Finset.subset_union_right

theorem after_join {a : A} {F : Std.Fml A} {r : Program A X} {p u v w : Resources A}
    (hs : (M).SafeDRev sem P Sp D (Pool.joinN a r) p)
    (hj : Join u (hdl (Heap A) a F) p) (hm : v ∈ sem F) (hw : Join u v w) :
    (M).SafeDRev sem P Sp (D ∪ supp v) r w := by
  obtain ⟨Q, p', hj', cont⟩ := hs.unfold.join a _ rfl
  have eq := (hdl_sub ⟨_, hj⟩).symm.trans (hdl_sub ⟨_, hj'⟩)
  have eqf : F = Q := congrArg (fun c => c.val) (Option.some.inj eq)
  subst Q
  have he := join_cancel hj' hj
  subst p'
  exact cont v hm w hw

end Proofs
end SSA.Refinement.NaturalOrder
