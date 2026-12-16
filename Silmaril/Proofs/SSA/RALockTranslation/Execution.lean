module

public import Silmaril.SSA.RALockTranslation.Alias.Thms
public import Silmaril.SSA.RALockTranslation.Partition.Thms

/-! Guarded reads in Neel Krishnaswami's local RA machine, §§8.8, 9.4(d).
See NOTICES/KrishnaswamiSSA and the topic guide. -/

public section

namespace SSA.RALockTranslation.Proofs

open Nom RA SepAlg Machine LockNames Silmaril.SSA.RARawTriples
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
  {x l τ n : A} {v : Val A} {F : Fam A Unit (Heap A)}
  {w p q : WStore A (Val A)} {B s : Finset A}

omit [Infinite A] in
private theorem read_body (l x : A) :
    body One l (headRead x) = memOp One (⟨.read, (l, x)⟩ : (raSig A (Val A)).Act) := by
  erw [body, embed, lower, headRead, Tree.mapSig_op, Tree.mapSig_node]
  refine Tree.node_congr rfl fun _ _ he => ?_
  cases he
  erw [Tree.mapSig_ret]
  rfl

/-- Replay an atomic memory step at the head of a supported RA thread. -/
theorem mem_head (a : (raSig A (Val A)).Act)
    {κ : (raSig A (Val A)).Ret a.kind → Tree (raLockSig A (Val A) One).R X}
    {b : (raSig A (Val A)).Ret a.kind}
    (hs : Supports (↑s : Set A) (Tree.node (R := (raLockSig A (Val A) One).R) (baseAct A _ One a) κ))
    (st : (raW A (Val A)).Step (Tree.op a) p B (Tree.ret b) q) (hd : Disjoint B s) :
    (raLockM A (Val A) One).Step (Tree.node (R := (raLockSig A (Val A) One).R) (baseAct A _ One a) κ) p B (κ b) q := by
  obtain ⟨O, r, ho, hm, hb, _, hw, he⟩ := step_op_iff.mp st
  obtain rfl := Tree.ret_inj he
  exact ⟨baseAct A _ One a, κ, O, _, rfl, ho, hm, hb, ⟨s, hs, hd⟩, hw, rfl⟩

/-- Take an actual fork step with its bound key outside a prescribed finite set. -/
theorem fork_avoiding (D : Finset A) {U : View A} (hu : w.val.val l = some (.view U)) :
    ∃ n z, Disjoint {n} D ∧ (raW A (Val A)).Step (Tree.op ⟨.fork, l⟩) w {n} (Tree.ret n) z := by
  let a : (raSig A (Val A)).Act := ⟨.fork, l⟩
  obtain ⟨C, b, z, st⟩ := operation_exists a (sub_step_ne_none.mpr (fork_ne_none_iff.mpr ⟨U, hu⟩))
  obtain ⟨s, hs, hd⟩ := st.avoids
  obtain ⟨π, fix, fresh⟩ := exists_fresh_perm C (s ∪ supp w) D
    (Finset.disjoint_union_right.mpr ⟨hd, st.disjoint⟩)
  have st' := st.smul raW_equivariant π
  rw [hs π (fun a ha => fix a (Finset.mem_union_left _ ha)), Tree.smul_ret,
    supp_supports w π (fun a ha => fix a (Finset.mem_union_right _ ha))] at st'
  rw [(fork_copy hu st').1] at fresh st'
  exact ⟨_, _, fresh, st'⟩

private theorem read_cases {h k : Heap A} (hf : F.Determinate) (hk : k ∈ F.sat ())
    (hp : p ∈ scA τ h.val) (hq : q ∈ scA l k.val) (hj : Join p q w) :
    let c := locked (El := One) (i := ()) (resource l F) l (headRead x) τ
    ((h.union k).val x = none → (raLockM A (Val A) One).Faults c p) ∧
    (∀ v, (h.union k).val x = some v → ∀ D : Finset A,
      ∃ n z, Disjoint {n} D ∧ z ∈ scA n h.val ∧ (raLockM A (Val A) One).Exits c p {n} (v, n) z) := by
  let f := resource l F
  let a : (raSig A (Val A)).Act := ⟨.read, (l, x)⟩
  have hs := supports_withLock (El := One) (s := ()) f l τ
    (Tree.supports_op (supp_supports (baseAct A (WStore A (Val A)) One a)))
  unfold locked
  rw [read_body]
  simp only [withLock, takeOp, memOp, exhaleOp] at hs ⊢
  erw [← Tree.node_eq_bind] at hs ⊢
  have htake := Step.node_empty (M := raLockM A (Val A) One) (a := ⟨.inr (), f⟩) (b := ()) (w := p) hs rfl
    (show Res.mk ∅ ((), w) ∈ takeSet f p from ⟨(), q, w, ⟨k, hk, hq⟩, hj, rfl⟩)
  have h₁ := Tree.supports_node_sub hs ()
  erw [← Tree.node_eq_bind] at h₁
  obtain ⟨T, ht, _⟩ := id hp
  obtain ⟨U, hu, _⟩ := id hq
  obtain ⟨hne, hj'⟩ := separate hp hq hj
  have hw : Join p.val q.val w.val := hj
  have hw₁ := Store.join_val (join_comm hw) hu
  have hw₂ := Store.join_val hw ht
  obtain ⟨C, ⟨⟩, y, join⟩ := operation_exists ⟨.join, (l, τ)⟩
    (sub_step_ne_none.mpr (join_ne_none_iff.mpr ⟨hne.symm, _, _, hw₁, hw₂⟩))
  obtain ⟨rfl, _⟩ := join_views hw₁ hw₂ join
  have hjoin := mem_head _ h₁ join (Finset.disjoint_empty_left _)
  obtain ⟨_, hy, he⟩ := join_owned hp hq hj (join_emp w) join
  rw [join_func (join_emp _) he] at hy
  have h₂ := Tree.supports_node_sub h₁ ()
  erw [← Tree.node_eq_bind] at h₂
  erw [Tree.node_eq_bind] at hjoin
  constructor
  · intro hx
    have hn : (raW A (Val A)).step a y = none := by
      by_contra hn
      obtain ⟨_, H, _, _, _, hH, _⟩ := read_ne_none_iff.mp (sub_step_ne_none.mp hn)
      obtain ⟨V, hV, _, hsc⟩ := hy
      by_cases he : x = l
      · rw [he, hV] at hH
        cases hH
      rcases hsc x he with ⟨_, he'⟩ | ⟨_, _, _, he', _⟩
      · rw [he'] at hH
        cases hH
      · exact Option.some_ne_none _ (he'.symm.trans hx)
    refine Halts.step htake (Halts.step hjoin ?_)
    erw [← Tree.node_eq_bind]
    exact ⟨_, _, _, _, .refl _ _, rfl, hn⟩
  intro v hx D
  obtain ⟨H, hv⟩ := visible_in_frame hy hx (join_emp _)
  obtain ⟨V, M, hV, hH, _⟩ := id hv
  obtain ⟨C, b, z, read⟩ := operation_exists a (raW_read_ne_none hV hH)
  obtain ⟨rfl, he, _⟩ := latest_read hv read
  subst b
  have hread := mem_head a h₂ read (Finset.disjoint_empty_left _)
  obtain ⟨O, _, ho, hm, hb, _⟩ := (Step.of_sub read).node_inv
  rw [RA.step_read] at ho
  have hz := (SC.read y.property hy (relStep_mem ho hm hb).2).2
  obtain ⟨U', hu', _⟩ := id hz
  have h₃ := Tree.supports_node_sub h₂ v
  erw [← Tree.node_eq_bind] at h₃
  erw [supp_unit, Finset.union_empty, Finset.union_empty] at h₃
  let d : Finset A := insert l (insert τ (supp f ∪ supp (baseAct A (WStore A (Val A)) One a))) ∪ supp v
  obtain ⟨n, u, hd, fork⟩ := fork_avoiding (d ∪ D) hu'
  have hfork := mem_head _ h₃ fork (hd.mono_right Finset.subset_union_left)
  have sep : ∀ a, h.val a = none ∨ k.val a = none := by
    intro a
    by_cases ha : h.val a = none
    · exact .inl ha
    exact .inr (not_ne_iff.mp fun e => Finset.disjoint_left.mp
      (Heap.join_iff.mp hj').1 ((h.hdom a).mpr ha) ((k.hdom a).mpr e))
  obtain ⟨_, ⟨p', q', hp', hq', hj''⟩, he⟩ := fork_owned hz sep (join_emp _) fork
  rw [join_func (join_emp _) he] at hj''
  have hg : q' ∈ f.sat () := ⟨k, hk, hq'⟩
  have h₄ := Tree.supports_node_sub h₃ n
  erw [← Tree.node_eq_bind] at h₄
  have hout : orFault (exhaleSet f u) = some {Res.mk ∅ ((), p')} := by
    rw [exhaleSet_eq (resource_determinate l hf) hj'' hg WStore.w1, orFault_singleton]
  have hgive := Step.node_empty (M := raLockM A (Val A) One) (a := ⟨.inl (.inr (.exhale ())), f⟩) (b := ())
    (w := u) h₄ hout (Set.mem_singleton _)
  refine ⟨n, p', hd.mono_right Finset.subset_union_right, hp', ?_⟩
  erw [Tree.node_eq_bind] at hread hfork hgive
  have ex := Exits.step htake (Exits.step hjoin (Exits.step hread
    (Exits.step hfork (Exits.step hgive (.ret _ _)))))
  simp only [Finset.empty_union, Finset.union_empty] at ex
  exact ex

/-- Every particular compatible invariant heap with the addressed
cell can supply the reply. The fresh reply key avoids any finite D. -/
theorem guarded_read_exit {h k : Heap A} (hf : F.Determinate) (hk : k ∈ F.sat ())
    (hp : p ∈ scA τ h.val) (hq : q ∈ scA l k.val) (hj : Join p q w)
    (hx : (h.union k).val x = some v) (D : Finset A) :
    ∃ n z, Disjoint {n} D ∧ z ∈ scA n h.val ∧
      (raLockM A (Val A) One).Exits
        (locked (El := One) (i := ()) (resource l F) l (headRead x) τ) p {n} (v, n) z := by
  exact (read_cases hf hk hp hq hj).2 v hx D

/-- A missing cell in one compatible acquisition suffices for a
reachable fault, even if other acquisitions would succeed. -/
theorem guarded_read_fault {h k : Heap A} (hf : F.Determinate) (hk : k ∈ F.sat ())
    (hp : p ∈ scA τ h.val) (hq : q ∈ scA l k.val) (hj : Join p q w)
    (hx : (h.union k).val x = none) :
    (raLockM A (Val A) One).Faults (locked (El := One) (i := ()) (resource l F) l (headRead x) τ) p := by
  exact (read_cases hf hk hp hq hj).1 hx

end SSA.RALockTranslation.Proofs
