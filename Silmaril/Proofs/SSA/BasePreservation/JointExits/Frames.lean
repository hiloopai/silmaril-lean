module

public import Silmaril.Proofs.SSA.BasePreservation.JointExits.Runs

/-! Compare two ownership splits of a single terminating run. -/

public section

namespace SSA.BasePreservation.JointExits.Proofs
open Nom Ref SepAlg SSA.Std BaseStructure.Standard
open scoped Pointwise ProdAlg
variable {N : Type} [DecidableEq N] [Infinite N] {X Y : Type}
local notation "I" => model N

variable {z : N} {s : Heap N} {P Q : Set (X × Heap N)}

omit [Infinite N] in
theorem Cross.mono {P' Q' : Set (X × Heap N)} (e : Cross z s P Q)
    (p : P ⊆ P') (q : Q ⊆ Q') : Cross z s P' Q' := by
  obtain ⟨x, h, k, f, g, w, u, v, hj, kj, hf, hg, hz⟩ := e
  exact ⟨x, h, k, f, g, w, p u, q v, hj, kj, hf, hg, hz⟩

omit [Infinite N] in
theorem Cross.varies (e : Cross z s P Q) :
    ∃ x h k, (x, h) ∈ P ∧ (x, k) ∈ Q ∧ z ∉ h.dom ∧ z ∈ k.dom := by
  obtain ⟨x, h, k, f, g, w, u, v, hj, kj, _, _, hf, hg⟩ := e
  have hw : z ∈ w.dom := by rw [Heap.join_dom hj]; exact Finset.mem_union_right _ hf
  rw [Heap.join_dom kj, Finset.mem_union] at hw
  exact ⟨x, h, k, u, v, Heap.not_mem_right (join_comm hj) hf, hw.resolve_right hg⟩

/-- Common returns propagate even when the two interfaces were proved independently.
Only the first continuation typing needs to be total. -/
theorem Cross.bind [Nominal N Y] {P' Q' : Set (Y × Heap N)}
    {t : X → (I).T Y} (e : Cross z s P Q)
    (ft : ∀ x, ∃ D : Finset N, Supports (↑D : Set N) (t x))
    {A B : Finset N} (fp : Supports (↑A : Set N) P') (fq : Supports (↑B : Set N) Q')
    (a : ∀ x, (I).M.TripleTotal (t x) {h | (x, h) ∈ P} P')
    (b : ∀ x, (I).M.Triple (t x) {h | (x, h) ∈ Q} Q') : Cross z s P' Q' := by
  obtain ⟨x, h, k, f, g, w, u, v, hj, kj, hf, hg, hz⟩ := e
  obtain ⟨_, hs⟩ := ft x
  have nf := ((a x).1 h u f w hj).1
  obtain ⟨nd, nb⟩ := (a x).2 h u f w hj
  obtain ⟨_, _, _, run⟩ := Machine.exists_exit (Machine.withGhost_noInvent Std.noInvent Heap.w1) hs nf nb nd
  obtain ⟨_, y, w', run', _, hd⟩ := run.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
    ((supp f ∪ A) ∪ (supp g ∪ B))
  rw [Finset.disjoint_union_right] at hd
  obtain ⟨h', j, hp⟩ := (a x).1.exits fp u hj run' hd.1
  obtain ⟨k', l, hq⟩ := (b x).exits fq v kj run' hd.2
  exact ⟨y, h', k', f, g, w', hp, hq, j, l, hf, hg, hz⟩

/-- Even if other runs acquire key z, one run of a total program must leave it
absent when it starts absent. -/
theorem avoids_key [Nominal N X] {c : (I).T X} {K : Finset N} (hc : Supports (↑K : Set N) c)
    {R : Set (Heap N)} (ht : (I).M.TripleTotal c R Q)
    {h g w : Heap N} (hh : h ∈ R) (j : Join h g w) (hz : z ∉ w.dom) (D : Finset N) :
    ∃ B x w', (I).M.Exits c w B x w' ∧ Disjoint B D ∧ z ∉ w'.dom := by
  have hj := Heap.join_single hz (.num 0)
  obtain ⟨f, _, hf⟩ := join_assoc j hj
  have running {a b} (k : Join h a b) : Running I c b :=
    ⟨(ht.1 h hh _ _ k).1, (ht.2 h hh _ _ k).2⟩
  obtain ⟨B, x, u, v, hu, _, k, hd⟩ :=
    exits Heap.w1 Std.localAct hc hj (running j) (running hf) (ht.2 h hh _ _ j).1 D
  exact ⟨B, x, u, hu, hd, Heap.not_mem_right (join_comm k) (by simp)⟩

variable {Γ : Ctx sig} {A : sig.Ty} {γ : (model N).env Γ}

/-- No replacement exit can have a crossing at a parameter. -/
theorem no_cross {U : Assn I (A :: .base .loc :: Γ)} (φ : Fx) :
    NoChoice U → z ∈ supp γ →
    ¬ Cross z s ((LTyR.arr A (freshExit U) φ).post γ)
      ((LTyR.arr A (freshExit U) φ).post γ) := by
  intro hU haZ e
  obtain ⟨x, h, k, u, v, hn, hk⟩ := Cross.varies e
  obtain ⟨a, ha, u⟩ := (freshExit_iff (Q := U) γ x h).mp u
  obtain ⟨b, hb, v⟩ := (freshExit_iff (Q := U) γ x k).mp v
  let π := FinPerm.swap b a
  have fixed : ∀ y ∈ supp (𝔸 := N) γ, π y = y :=
    fun _ hy => FinPerm.swap_apply_of_ne_of_ne (fun e => hb (e ▸ hy)) (fun e => ha (e ▸ hy))
  have he := U.smul_mem π _ k v
  change π • k ∈ U.sat ((π • γ, π b), π • x) at he
  rw [smul_eq_of_fixes_supp fixed, FinPerm.swap_apply_left] at he
  have eq := hU.heap _ _ _ _ _ he u
  have key : π z ∈ (π • k).dom := by rw [Heap.smul_dom]; exact Finset.mem_map.mpr ⟨z, hk, rfl⟩
  rw [fixed z haZ, eq] at key
  exact hn key

omit [Infinite N] in
theorem Cross.frame {X : Type} {A B : Set (X × Heap N)} {f g s : Heap N}
    {F : Set (Heap N)} (e : Cross z s A B) (j : Join f g s) (h : f ∈ F) :
    Cross z g (starPost A F) (starPost B F) := by
  obtain ⟨x, a, b, u, v, w, ha, hb, au, bv, ⟨_, su⟩, ⟨_, sv⟩, hz, hv⟩ := e
  obtain ⟨r, gr, fr⟩ := join_assoc j su
  obtain ⟨t, gt, ft⟩ := join_assoc j sv
  obtain ⟨a', af, ar⟩ := join_assoc' au fr
  obtain ⟨b', bf, bt⟩ := join_assoc' bv ft
  rw [Heap.join_dom fr, Finset.mem_union] at hz
  rw [Heap.join_dom ft, Finset.mem_union, not_or] at hv
  exact ⟨x, a', b', r, t, w, ⟨a, f, ha, h, af⟩, ⟨b, f, hb, h, bf⟩,
    ar, bt, ⟨_, gr⟩, ⟨_, gt⟩, hz.resolve_left hv.1, hv.2⟩

variable {w : Heap N}

omit [Infinite N] in
theorem Offers.cross {U F : Set (Heap N)} (e : Offers z U) {p g : Heap N}
    (hp : p ∈ star U F) (j : Join p g w) (hz : z ∉ w.dom) :
    let T : Set (Unit × Heap N) := {b | b.2 ∈ star U F}
    Cross z g T T := by
  obtain ⟨u, f, hu, hf, h⟩ := hp
  obtain ⟨s, a, b⟩ := join_assoc h j
  rw [Heap.join_dom b, Finset.mem_union, not_or] at hz
  obtain ⟨v, k, r, kr, hk, hr⟩ := e u hu hz.1
  have h' := Heap.join_set b hz.2 v
  obtain ⟨s₀, h₀, g₀⟩ := join_assoc (Heap.join_single hz.1 v) h'
  obtain ⟨s₁, h₁, g₁⟩ := join_assoc kr h'
  let T : Set (Unit × Heap N) := {b | b.2 ∈ U}
  have k' : Cross z s T T :=
    ⟨(), u, k, s₀, s₁, _, hu, hk, g₀, g₁, ⟨_, join_comm h₀⟩, ⟨_, join_comm h₁⟩,
      by rw [Heap.join_dom h₀]; simp, by rw [Heap.join_dom h₁]; simp [hr, hz.2]⟩
  exact Cross.frame k' a hf

end SSA.BasePreservation.JointExits.Proofs
