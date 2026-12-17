module

public import Silmaril.SSA.MixedWholeCAS.Rules.Thms
public import Silmaril.SSA.AtomicStageAdequacy.Pool.Defs

public section

namespace SSA.MixedWholeCAS.Proofs

open Nom SepAlg RAV RAV.Atomic Designated.RAV.Atomic Designated.Ref
open AtomicVisibility (Visible)
open AtomicVisibility.Accounting (Assignment)
open AtomicVisibility.Mixed (Fits)
open Silmaril.SSA.AtomicStageAdequacy (bare)
open scoped ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {N : sig.ThrDes} {T : ThrModel (interp A F) N} [Nonempty T.Fml] {app : F → Val A → T.Fml}
  {l : sig.LTy} {V : RA.View A} {p g m : Mem A} {o : Obs}
  {P : PostL T l} {s : Finset A} {c : T.Tr ((interp A F).lab l)}
  {pre : Set (LPart A (StW A F) T.Fml)}

theorem valid_initial (hv : (relation T app).ValidAt P s c pre)
    (hp : (((erase p, emp), emp), o) ∈ pre) (cur : Cur V p) (j : Join p g m) :
    ∃ w : Assignment A F T.Fml ((interp A F).lab l) (gsigW A F),
      Fits (restricts (sem := (erasure A F).semUp T.sem) (app := app))
        ((erasure A F).upQ (fun _ => poolPost P o)) (fun _ => ∅) (bare F T.Fml g) w ∧
      w.cfg = (St.init (Tree.forget c), Views.init V) ∧ w.mem = m := by
  let q := bare F T.Fml p
  let z := bare F T.Fml m
  let D := (s ∪ supp V) ∪ (supp q ∪ supp z)
  have lft : s ∪ supp V ⊆ D := Finset.subset_union_left
  have rgt : supp (𝔸 := A) q ∪ supp z ⊆ D := Finset.subset_union_right
  have h := hv (V, q, o) hp D (Finset.subset_union_left.trans lft)
    ⟨curC_mem cur, Finset.subset_union_right.trans lft, Finset.subset_union_left.trans rgt⟩
  have hs : Safe ((erasure A F).semUp T.sem) app (SSA.Ref.TyDen (Std.base A))
      ((erasure A F).upQ (fun _ => poolPost P o)) (fun _ => ∅) D V c q :=
    RSafeX.conseq h (fun _ => subset_rfl) (fun _ _ hh => hh.1)
  have hj : Join q (bare F T.Fml g) z := ⟨⟨j, join_emp _⟩, join_emp _⟩
  exact initial hs hj rfl rfl rfl (Finset.subset_union_right.trans rgt)

theorem valid_visible (hv : (relation T app).ValidAt P s c pre)
    (hp : (((erase p, emp), emp), o) ∈ pre) (cur : Cur V p) (j : Join p g m)
    {d : St A (gsigW A F) ((interp A F).lab l) × Views A} {n : Mem A}
    (path : RPoolReaches (machW A F) (St.init (Tree.forget c), Views.init V) m d n)
    {i : Thr A} {v : A × Val A × Val A}
    {κ : Val A ⊕ PUnit → Tree (thrSig A (gsigW A F)).R ((interp A F).lab l)}
    (node : d.1.tree i = some (Tree.node ⟨.inl (.inl (.inr .cas)), v⟩ κ)) :
    ∃ h, n.val v.1 = some ⟨h⟩ ∧ Visible v.1 h (d.2.view i) := by
  obtain ⟨w, fit, ec, em⟩ := valid_initial hv hp cur j
  rw [← ec, ← em] at path
  exact reaches_visible (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) fit path node

theorem valid (hv : (relation T app).ValidAt P s c pre)
    (hp : (((erase p, emp), emp), o) ∈ pre) (cur : Cur V p) (j : Join p g m) (hc : Atomic.Chain m) :
    Exact (St.init (Tree.forget c), Views.init V) m := by
  obtain ⟨w, fit, ec, em⟩ := valid_initial hv hp cur j
  rw [← ec, ← em]
  exact exact_of_world (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl) fit (em.symm ▸ hc)

end SSA.MixedWholeCAS.Proofs
