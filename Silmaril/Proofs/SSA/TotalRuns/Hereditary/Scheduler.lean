module

public import Silmaril.Proofs.SSA.TotalRuns.Hereditary.Initial

/-! Obtain the framed scheduler triple from the idle pool.
For **Neel Krishnaswami**’s SC semantics, *ssa-v2*, concurrent total runs §10.4. -/

@[expose] public section
universe u
namespace SSA.TotalRuns.Hereditary.Proofs

open Pool SC.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F X : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {lvl : F → ℕ}

variable {cl : Prop} {D U : Finset A} {σ τ : Cfg A S W F X} {i : A}
  {p g : Part A W F} {o : Option F} {c : Tree (thrSigF A F S).R X} {rk : A → Ordinal.{u}}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant) (hi : M.NoInvent)
  (hs : ∀ (π : FinPerm A) f, ∀ p ∈ sem f, π • p ∈ sem (π • f))

variable {Q : Set (X × Part A W F)} {s : Finset A} {P : Set W}

omit [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A X] in
/-- Take the external frame and then the result out of the final product.
Other slots can retain resources. -/
private theorem splitOut {x : X} {z : Part A W F} (fit : FitsAt sem σ g z)
    (hit : σ.out.val i = some (x, p)) : ∃ h, Join h g.1 z.1 ∧ Sub p.1 h := by
  obtain ⟨r, tail, hj⟩ := fit.prod.take Cfg.env_mem_slots
  obtain ⟨_, _, post⟩ := tail.take (Finset.mem_erase.mpr
    ⟨(by cases ·), Cfg.out_mem_slots.mpr (FMap.mem_dom_of_eq_some hit)⟩)
  rw [Cfg.part_out_of hit] at post
  exact ⟨r.1, join_comm hj.1, Sub.of_join_left post.1⟩

include hw he hi in
theorem partial_triple (supported : Supports (↑s : Set A) Q)
    (h : ∀ w ∈ P, ∃ D, ValidRuns M sem (fun _ => Q) (fun _ => ∅) D c (w, emp)) :
    M.withSched.Triple (run (St.init (Tree.forget c))) P (Machine.plus Q) := by
  intro x hx y z join
  obtain ⟨D, init⟩ := h x hx
  let t := Classical.choice (inferInstance : Nonempty A)
  let a : Part A W F := (x, emp)
  let b : Part A W F := (y, emp)
  let V := insert t (D ∪ s ∪ supp a ∪ supp b ∪ supp z)
  have sub : D ⊆ V := by intro _ h; simp only [V, Finset.mem_insert, Finset.mem_union]; tauto
  have post : s ⊆ V := by intro _ h; simp only [V, Finset.mem_insert, Finset.mem_union]; tauto
  have pa : supp a ⊆ V := by intro _ h; simp only [V, Finset.mem_insert, Finset.mem_union]; tauto
  have pb : supp b ⊆ V := by intro _ h; simp only [V, Finset.mem_insert, Finset.mem_union]; tauto
  have pz : supp z ⊆ V := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have id : t ∈ V := Finset.mem_insert_self ..
  have fit : FitsAt sem (Cfg.one Tbl.nil t c a none) b (z, emp) := fitsAt_one join
  have val := init.mono sub
  refine ⟨not_faults_closed_runs hw he val fit (Finset.empty_subset _) id pb pa, ?_⟩
  intro B u w ex
  obtain ⟨τ, d, r, e, tok, ⟨_, _, path⟩, out, fits, eq⟩ :=
    (exitsTo_closed_iff_ends_runs hw he hi val fit (Finset.empty_subset _) id pz pb pa).mp ⟨B, u, w, ex, rfl⟩
  have st := start_still (X := X) pb id pa
  have ok := (val.valid hw subset_rfl st (stopOk_empty _) ⟨_, fit⟩).reach path
  obtain ⟨_, mem⟩ := ok.here.2.out t d r out
  obtain ⟨v, hj, part⟩ := splitOut fits out
  have dis : Disjoint (supp (d, e) \ V) V := Finset.sdiff_disjoint
  have py : supp y ⊆ V := by
    rw [show supp b = supp y ∪ supp (emp : Tok A F) from supp_prod ..] at pb
    exact Finset.subset_union_left.trans pb
  exact ⟨_, d, v, e, eq, dis.mono_right py, ⟨s, Machine.supports_plus supported, dis.mono_right post⟩,
    hj, r.1, r.2, mem, part⟩

include hw hp he hi hs in
theorem total_triple (nb : ∀ a w, M.step a w ≠ some ∅) (supported : Supports (↑s : Set A) Q)
    (h : ∀ w ∈ P, ∃ D R, TotCl M sem lvl R (fun _ _ => ∅) D c (w, emp) ⊤ ∅ ∧
      ∀ O V y, y ∈ R O V → y ∈ Q ∧ O = ∅) :
    M.withSched.TripleTotal (run (St.init (Tree.forget c))) P (Machine.plus Q) := by
  refine ⟨partial_triple (sem := sem) hw he hi supported ?_, ?_⟩
  · intro w m
    obtain ⟨D, R, valid, post⟩ := h w m
    exact ⟨D, valid.validRuns.conseq (fun V y ⟨O, e⟩ => (post O V y e).1) (fun _ _ ⟨_, e⟩ => e)⟩
  intro x hx y z join
  obtain ⟨D, R, valid, post⟩ := h x hx
  let t := Classical.choice (inferInstance : Nonempty A)
  let a : Part A W F := (x, emp)
  let b : Part A W F := (y, emp)
  let V := insert t (D ∪ supp a ∪ supp b)
  have sub : D ⊆ V := Finset.subset_union_left.trans (Finset.subset_union_left.trans (Finset.subset_insert ..))
  have pa : supp a ⊆ V := Finset.subset_union_right.trans (Finset.subset_union_left.trans (Finset.subset_insert ..))
  have pb : supp b ⊆ V := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have id : t ∈ V := Finset.mem_insert_self ..
  have fit : FitsAt sem (Cfg.one Tbl.nil t c a none) b (z, emp) := fitsAt_one join
  have v : ValidRuns M sem (fun _ => Q) (fun _ => ∅) V c a :=
    (valid.validRuns.mono sub).conseq (fun U r ⟨O, e⟩ => (post O U r e).1) (fun _ _ ⟨_, e⟩ => e)
  have ok := idle (g := b) hw hp he hi hs nb valid sub (fun O U r e => (post O U r e).2)
    (fun _ _ h => nomatch h) (fun _ _ h => nomatch h) (start_still pb id pa) ⟨_, fit⟩
  constructor
  · exact fun bad => ok ⟨_, .inl ((diverges_closed_iff_divAt_runs hw he v fit (Finset.empty_subset _) id pb pa).mp bad)⟩
  intro bad
  exact ok ⟨_, .inr ⟨trivial, stuckAt_of_blocked_closed_runs hw he nb v fit (Finset.empty_subset _) id pb pa bad⟩⟩

end SSA.TotalRuns.Hereditary.Proofs
