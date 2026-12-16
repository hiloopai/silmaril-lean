module

public import Silmaril.SSA.TraceComparison.Precision.Defs
import Silmaril.SSA.Krishnaswami.Thread.PiSafeTEq.Thms
import Silmaril.SSA.Krishnaswami.Thread.Held.Thms

/-! Invert typed equality at a node by testing the zero-move exit of
its first segment in Neel Krishnaswami's trivial environment. -/

public section

universe u

namespace SSA

open Nom SepAlg
open scoped ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u} [Nominal 𝔸 X]

namespace Machine.TraceProofs

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)} {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)}
  {D : Finset 𝔸} {p : Part 𝔸 W Fml} {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
  {κ κ' : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X}

theorem nodeRel
    (h : M.TEq sem Q Sp D (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ)
      (Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ') p)
    (G : Finset 𝔸) (hg : D ⊆ G) : NodeRel sem (M.TEq sem) Q Sp G k v κ κ' p := by
  have hr := h.unfold.seg.left
  rw [Tree.cut_thr, Tree.cut_thr] at hr
  obtain ⟨B, z, hz, _, he⟩ := hr.exits (Env.triv 𝔸 W) G PUnit.unit hg
    (Env.triv_named G) (Env.triv_supports _ _) (Env.triv_fits _ _) ∅ ∅ _ p.1 PUnit.unit
    (.ret _ _ _ _) ∅
  obtain ⟨rfl, rfl, _⟩ := hz.of_ret
  simp only [Finset.union_empty] at he
  obtain ⟨t, κ₁, ht, ht', hκ⟩ := EndRel.of_node he (Tree.fs_val h.unfold.safe.supports)
  rw [← Sum.inr.inj ht, Tree.fs_val h.unfold.safe'.supports] at ht'
  cases Tree.node_inj ht'
  exact hκ

end Machine.TraceProofs

namespace ReleaseTest.Proofs

private theorem parts (i ℓ : 𝔸) (φ : Fml) (b : Bool) :
    Join (hdl W i φ) (cell W ℓ (LCell.full b φ)) (owns W i ℓ φ b) :=
  ⟨join_emp _, join_emp _, join_comm (join_emp _), join_emp _⟩

theorem imprecise (i ℓ : 𝔸) (φ : Fml) : ¬ LocksPrecise sem (owns W i ℓ φ true) := by
  intro h
  have hp := h ℓ _ (FMap.val_single_self ℓ (LCell.full true φ))
  let r := hdl W i φ
  have e := hp r r emp rfl rfl (Sub.of_join_left (join_emp r)) (Sub.of_join_right (join_emp r))
  have he := congrArg (fun p => p.2.1.val i) e
  rw [show r.2.1.val i = some ⟨φ⟩ from FMap.val_single_self _ _] at he
  cases he

theorem not_reflexive (M : Machine 𝔸 S W) (x : X) (i ℓ : 𝔸) (φ : Fml) (lvl : Fml → ℕ) :
    let p := owns W i ℓ φ true
    let D : Finset 𝔸 := insert ℓ (supp x ∪ supp p)
    let c := releaseRet Fml S ℓ x
    M.SafeD sem post (fun _ => ∅) D c p ∧
      M.SafeDTot True sem lvl (fun O D => {y | O = ∅ ∧ y ∈ post D}) (fun _ _ => ∅)
        D c p ⊤ {lvl φ} ∧ ¬ M.TEq sem post (fun _ => ∅) D c c p := by
  let p := owns W i ℓ φ true
  let D : Finset 𝔸 := insert ℓ (supp x ∪ supp p)
  let cl := LCell.full true φ
  have hx : Supports (↑D : Set 𝔸) (Tree.ret x : Tree (thrSigF 𝔸 Fml S).R X) :=
    Machine.supports_ret_of_supp (Finset.subset_union_left.trans (Finset.subset_insert _ _))
  have hc : Supports (↑D : Set 𝔸) (releaseRet Fml S ℓ x) := by
    apply Tree.supports_node_const _ hx
    intro π hπ
    exact ActSig.Act.ext rfl (heq_of_eq (hπ ℓ (Finset.mem_insert_self _ _)))
  -- Hand over the handle. The only remaining resource is the free cell.
  have ht : M.SafeDTot True sem lvl (fun O D => {y | O = ∅ ∧ y ∈ post D})
      (fun _ _ => ∅) D (releaseRet Fml S ℓ x) p ⊤ {lvl φ} := by
    refine Machine.safeDTot_release hc (cl := cl) rfl (parts i ℓ φ true)
      (pR := hdl W i φ) rfl (join_emp _) (fun _ => noHeld_hdl) ?_
    intro p' hj
    rw [join_func hj (join_comm (join_emp _))]
    exact Machine.safeDTot_ret hx ⟨Finset.erase_singleton _, rfl⟩
  refine ⟨ht.safeD.conseq ?_ ?_, ht, ?_⟩
  · rintro _ _ ⟨_, _, hy⟩
    exact hy
  · rintro _ _ ⟨_, hy⟩
    exact hy
  · -- Typed equality also tests the release which hands over the empty part.
    intro h
    have hr := Machine.TraceProofs.nodeRel h D Finset.Subset.rfl
    have hg : Gives sem D p .release ℓ PUnit.unit .main D (owns W i ℓ φ false) :=
      ⟨cl, hdl W i φ, emp, hdl W i φ, rfl, parts i ℓ φ true, rfl,
        join_comm (join_emp _), parts i ℓ φ false, rfl, rfl⟩
    have hs := (hr _ _ _ _ hg).unfold.safe.unfold.ret x rfl
    have he := congrArg (fun f => f.val i) (show (owns W i ℓ φ false).2.1 = FMap.empty from hs)
    rw [show (owns W i ℓ φ false).2.1.val i = some ⟨φ⟩ from FMap.val_single_self _ _] at he
    cases he

end ReleaseTest.Proofs
end SSA
