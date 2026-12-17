module

public import Silmaril.Proofs.SSA.HavocResponse.Peak
public import Silmaril.SSA.Krishnaswami.Thread.PsiAgree.Thms

/-! # A free enables a refill that could not run at entry -/

@[expose] public section

namespace SSA.HavocResponse.Free.Proofs

open Nom Ref SepAlg SSA.Std Machine
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
local notation "I" => model 𝔸
local notation "M" => Model.Mt (model 𝔸)
local notation "U" => Fam 𝔸 Unit (Heap 𝔸)

noncomputable def later (l : 𝔸) (Q J : U) : (I).T Unit :=
  (freeT l).bind fun _ => ((I).exhale .unit Q).bind fun _ => (I).inhale .unit J

noncomputable def twice (l : 𝔸) (Q J : U) : (I).T Unit :=
  ((I).exhale .unit Q).bind fun _ => ((I).inhale .unit J).bind fun _ => later l Q J

variable {Q J : Fam 𝔸 Unit (Heap 𝔸)} {l : 𝔸} {p w : Heap 𝔸} {v : Val 𝔸}

private theorem step_of_exit {a : (I).sig.Act} {x : (I).sig.R a} {B : Finset 𝔸}
    (e : (M).Exits (Tree.op a) w B x p) : (M).Step (Tree.op a) w B (Tree.ret x) p := by
  obtain ⟨O, hs, ho, hb, ha, hw⟩ := exits_op_iff.mp e
  exact step_op_iff.mpr ⟨O, x, hs, ho, hb, ha, hw, rfl⟩

-- An exit would require two disjoint owners of the address before it is freed.
theorem twice_no_exit (hd : Q.Determinate) (hp : p ∈ Q.sat ()) (j : Join p (Heap.single l v) w)
    (need : ∀ q ∈ J.sat (), l ∈ q.dom) {o : Res 𝔸 (Unit × Heap 𝔸)} :
    ¬ (M).ExitsTo (twice l Q J) w o := by
  rintro ⟨_, _, _, e, _⟩
  have sq : Supports (↑(supp (𝔸 := 𝔸) Q) : Set 𝔸) ((I).exhale .unit Q) :=
    supports_exhaleT (Finset.Subset.refl _)
  have sj : Supports (↑(supp (𝔸 := 𝔸) J) : Set 𝔸) ((I).inhale .unit J) :=
    supports_inhaleT (Finset.Subset.refl _)
  obtain ⟨_, _, g, _, _, _, rem, e', _⟩ := e.of_bind mt_equivariant sq ∅
  obtain ⟨_, hq, j', _⟩ := exhale_step_part Heap.w1 hd (join_emp w) (step_of_exit rem) (join_emp g)
  have eq := (hd j' (join_comm j) hq hp).2
  obtain ⟨_, _, w', _, _, _, add, _⟩ := e'.of_bind mt_equivariant sj ∅
  obtain ⟨q, hq, jq, _⟩ := inhale_step_part Heap.w1 (join_emp g) (step_of_exit add) (join_emp w')
  rw [eq] at jq
  exact Finset.disjoint_left.mp jq.1 (Finset.mem_singleton_self l) (need q hq)

-- With no cell left in the frame, every nonempty refill family can run.
theorem later_exits (hd : Q.Determinate) (hp : p ∈ Q.sat ()) (j : Join p (Heap.single l v) w)
    (has : (J.sat ()).Nonempty) : ∃ o, (M).ExitsTo (later l Q J) w o := by
  obtain ⟨z, hz⟩ := has
  obtain ⟨o, ho⟩ := inhaleSet_nonempty w2 J hz ⟨_, join_comm (join_emp z)⟩
  have e : (M).ExitsTo ((I).inhale .unit J) emp o :=
    exitsTo_op_iff.mpr ⟨_, withGhostT_step_inhale (M₀ := mach 𝔸) (El := (I).ty) (s := .unit) J emp, ho⟩
  obtain ⟨_, _, _, exit, _⟩ := e
  have rem : (M).Step ((I).exhale .unit Q) p ∅ (Tree.ret ()) emp :=
    step_exhale_of Heap.w1 hd (join_comm (join_emp p)) hp
  obtain ⟨hv, _, _, eq⟩ := of_join_single j
  have free : (M).Step (freeT l) w ∅ (Tree.ret ()) p :=
    step_free_iff.mpr ⟨Heap.mem_dom_of_eq_some hv, rfl, eq⟩
  let D := supp (𝔸 := 𝔸) Q ∪ supp J
  have sq : Supports (↑D : Set 𝔸) ((I).exhale .unit Q) := supports_exhaleT Finset.subset_union_left
  have sj : Supports (↑D : Set 𝔸) ((I).inhale .unit J) := supports_inhaleT Finset.subset_union_right
  have hr := rem.op_bind (fun π hπ _ => sj π hπ) (Finset.disjoint_empty_left D)
  have hf := free.op_bind (fun π hπ _ => HavocResponse.Proofs.seq_support sq sj π hπ)
    (Finset.disjoint_empty_left D)
  exact ⟨_, _, _, _, Exits.step hf (Exits.step hr exit), rfl⟩

end SSA.HavocResponse.Free.Proofs
