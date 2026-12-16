module

public import Silmaril.SSA.LocalPoolUniformity.Defs
public import Silmaril.Proofs.SSA.LocalPoolUniformity.Representatives

/-! Both rounds are equivariant and preserve the counter assertion. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Proofs

open Nom SepAlg Pool Pool.PoolTraces.Uniformity
open scoped Pointwise ProdAlg

variable {X Y : Type} {m : Mode}

theorem equivSem (π : FinPerm ℤ) (f : Formula) (p : Share) (h : p ∈ sem f) :
    π • p ∈ sem (π • f) := by
  cases f with
  | inl _ => exact h.elim
  | inr k =>
    obtain ⟨v, rfl⟩ := h
    exact ⟨_, Prod.ext (renameTicket π k v none) (NomSepAlg.smul_emp π)⟩

theorem precise (f : Formula) : Precise sem f := by
  cases f with
  | inl _ => exact fun _ _ _ h => h.elim
  | inr k =>
    rintro _ _ _ ⟨v, rfl⟩ ⟨u, rfl⟩ ⟨_, hj⟩ ⟨_, hh⟩
    have he := (ticketIn (join_comm hj).1).symm.trans (ticketIn (join_comm hh).1)
    rw [Excl.mk.inj (Option.some.inj he)]

theorem bindIssue (f : ℤ → Code X) (d : X → Code Y) (a) :
    Tree.bind (issue a f) d = issue a (fun k => Tree.bind (f k) d) := by
  unfold issue
  rw [Tree.bind_node]
  congr 1
  funext k
  unfold park
  erw [Tree.bind_node]
  congr 1
  funext b
  cases b with
  | inl _ => rfl
  | inr _ =>
    change Tree.bind waiting d = waiting
    unfold waiting
    erw [Tree.bind_node]
    congr 1
    exact funext fun e : PEmpty => e.elim

theorem projection (l : ℤ) :
    projected l = issue (.inr l) (fun _ => Tree.ret (.inr ())) := by
  unfold projected linked
  rw [bindIssue]
  simp only [Tree.ret_bind, Tree.rmap, Sum.elim_inr, forget]

variable [Nominal ℤ X] {π : FinPerm ℤ} {D : Finset ℤ} {p : Share}

theorem renWait : π • (waiting : Code X) = waiting := by
  unfold waiting
  erw [Tree.smul_node_mk (S := thrSigF ℤ Formula sig) π (.inl (.inl Op.wait)) ()]
  congr 1
  exact funext fun e : PEmpty => e.elim

theorem renPark (k : ℤ) (c : Code X) :
    π • park k c = park (π k) (π • c) := by
  unfold park
  erw [Tree.smul_node_mk (S := thrSigF ℤ Formula sig) π (.inr .fork) (.inr k, done)]
  congr 1
  funext b
  cases b with
  | inl _ => rfl
  | inr _ => exact renWait

theorem renIssue (a) {f f' : ℤ → Code X}
    (hf : ∀ k, π • f k = f' (π k)) : π • issue a f = issue (π • a) f' := by
  unfold issue
  erw [Tree.smul_node_mk (S := thrSigF ℤ Formula sig) π (.inl (.inl Op.issue)) a]
  congr 1
  funext k
  change π • park (π⁻¹ k) (f (π⁻¹ k)) = _
  rw [renPark, hf, show π (π⁻¹ k) = k from π.toPerm.apply_symm_apply k]

theorem linkedSupp : FunSupports (↑(∅ : Finset ℤ) : Set ℤ) linked :=
  fun π _ _ => renIssue _ (fun _ => Tree.smul_ret π _)

theorem rankedSupp : FunSupports (↑(∅ : Finset ℤ) : Set ℤ) ranked :=
  fun π _ _ => renIssue _ (fun _ => Tree.smul_ret π _)

theorem waitSafe {Q Sp} : (engine m).SafeD sem Q Sp D (waiting : Code X) p := by
  apply Machine.safeD_base (fun _ _ => renWait)
  intro _ w _
  exact ⟨(realStep m ⟨Op.wait, ()⟩ w).symm ▸ Option.some_ne_none _, fun _ (e : PEmpty) => e.elim⟩

theorem actStepIff {a : Arg} {w w' : World} {B : Finset ℤ} {k : ℤ} :
    (engine m).ActStep (liftOp (ask a)) w B k w' ↔ machine.ActStep (ask a) w B k w' := by
  unfold Machine.ActStep
  rw [realStep]
  rfl

theorem suppOwner (n : Reg) : supp (𝔸 := ℤ) (owner emp n) = ∅ := by
  rw [suppLedger]
  exact supp_emp

theorem suppDone : supp (𝔸 := ℤ) done = ∅ :=
  Finset.subset_empty.1 (supp_subset fun _ _ => rfl)

theorem suppParent (n : Reg) (p : Share) : supp (𝔸 := ℤ) (owner emp n, p.2) ⊆ supp p := by
  obtain ⟨w, s⟩ := p
  rw [supp_prod w s, supp_prod (owner emp n) s, suppOwner, Finset.empty_union]
  exact Finset.subset_union_right (s₁ := supp (𝔸 := ℤ) w)

variable {Q : Finset ℤ → Set (Unit × Share)}

theorem safeIssue (a : Arg) (f : ℤ → X) (hf : ∀ (π : FinPerm ℤ) k, π • f k = f (π k))
    (ha : Supports (↑D : Set ℤ) a) {i} (he : p.1 = clock i) (hp : supp p ⊆ D) :
    (engine m).SafeD sem (fun D => sumPost (Q D)
      (Machine.namesPost (entries X) D)) (fun _ => ∅) D
      (issue a fun k => Tree.ret (.inr (f k))) p := by
  let r := fun k => (Tree.ret (.inr (f k)) : Code (Unit ⊕ X))
  have hr (π : FinPerm ℤ) k : π • r k = r (π k) := by
    simp only [r, Tree.smul_ret, Sum.smul_inr, hf]
  apply Machine.safeD_base (show Supports (↑D : Set ℤ) (issue a r) from fun π hπ => by
    rw [renIssue a (hr π), ha π hπ])
  intro g w hj
  rw [he] at hj
  have hstep := (realStep m (ask a) w).trans (issueEq ⟨i, g, hj⟩)
  refine ⟨hstep.symm ▸ Option.some_ne_none _, ?_⟩
  intro B k w' hs _
  change ℤ at k
  obtain ⟨_, j, v, _, _, hc, hJ⟩ := actInv (actStepIff.1 hs)
  obtain ⟨rfl, rfl⟩ := clockUnique hj hc
  let U := D ∪ supp (𝔸 := ℤ) w ∪ supp (𝔸 := ℤ) (k, w')
  have hD : D ⊆ U := Finset.subset_union_left.trans Finset.subset_union_left
  have hk : k ∈ U := Finset.mem_union_right _ (by simp [supp_prod, supp_name])
  have hpark : Supports (↑U : Set ℤ) (park k (r k)) := by
    intro π hπ
    rw [renPark, hr, hπ k hk]
  have jpart : Join (ticket k (i, v) none, emp) (clock (i + 1), p.2) (issued k (i, v), p.2) :=
    ⟨splitIssue k _, join_comm (join_emp _)⟩
  refine ⟨_, hJ, Machine.safeD_fork hpark (precise (.inr k)) ⟨_, rfl⟩ jpart ?_⟩
  intro b _
  refine ⟨waitSafe, fun pp hj => Machine.safeD_ret ?_ ?_⟩
  · intro π hπ
    exact (hr π k).trans (congrArg r (hπ k (Finset.mem_insert_of_mem hk)))
  · refine ⟨⟨i + 1, join_func hj.1 (join_emp _)⟩, ?_⟩
    rw [part_W1 w1 _ _ _ hj, supp_hdl, suppDone]
    exact Finset.union_subset (((suppParent _ p).trans (hp.trans hD)).trans (Finset.subset_insert _ _))
      (Finset.insert_subset_insert _ (Finset.empty_subset _))

theorem linkedSafe (l : ℤ) (hx : l ∈ D) (hm : (l, p) ∈ Machine.namesPost (entries _) D) :
    (engine m).SafeD sem (fun D => sumPost (Q D) (Machine.namesPost (entries _) D))
      (fun _ => ∅) D (linked l) p := by
  obtain ⟨⟨_, hi⟩, hp⟩ := hm
  exact safeIssue _ _ (fun _ _ => rfl) (fun _ hπ => congrArg Sum.inr (hπ _ hx)) hi hp

theorem projectedSafe (l : ℤ) (hx : l ∈ D) (hm : (l, p) ∈ Machine.namesPost (entries _) D) :
    (engine m).SafeD sem (fun D => sumPost (Q D) (Machine.namesPost (entries _) D))
      (fun _ => ∅) D (projected l) p := by
  rw [projection]
  obtain ⟨⟨_, hi⟩, hp⟩ := hm
  exact safeIssue _ _ (fun _ _ => rfl) (fun _ hπ => congrArg Sum.inr (hπ _ hx)) hi hp

theorem rankedSafe (x : Unit) (hm : (x, p) ∈ Machine.namesPost (entries _) D) :
    (engine m).SafeD sem (fun D => sumPost (Q D) (Machine.namesPost (entries _) D))
      (fun _ => ∅) D (ranked x) p := by
  obtain ⟨⟨_, hi⟩, hp⟩ := hm
  exact safeIssue _ _ (fun _ _ => rfl) (fun _ _ => rfl) hi hp

end SSA.LocalPoolUniformity.Proofs
