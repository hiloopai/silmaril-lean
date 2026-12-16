module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.Krishnaswami.Std.HeapAlong.Thms
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PsiOp.Thms

/-!
# Standard heap allocation is a rigid upper bound

An independent application to **Neel Krishnaswami**'s standard
machine, *ssa-v2*, `lean/SSA/SC/Std/{Model,Specs}.lean`.
-/

public section

namespace SSA.Refinement.DeterministicPools.Proofs

open Nom Pool SSA.Std
open scoped ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {Sp : Finset A → Set (Part A (Heap A) F)}
  {s D : Finset A} {p : Part A (Heap A) F} {v : Val A}
  {c : Tree (thrSigF A F (asig A)).R A}

local notation "alloc" => Tree.op (ActSig.Act.mk SEOp.alloc v : ActSig.Act (asig A))

private theorem persistent : Machine.Acts (mach A).PersAct alloc :=
  Machine.Acts.mono (fun a _ => (localAct a).persAct) (Machine.acts_true _)

theorem allocation (hv : supp v ⊆ s) :
    (mach A).psiDet A s alloc p.1 ∧ NoFault.Domain (mach A) sem Sp s (Tree.thrF alloc) p ∧
      NoFault.RunTotal (mach A) sem Set.univ Sp s (Tree.thrF alloc) p := by
  have hs : Supports (↑s : Set A) alloc := Tree.supports_op (supports_iff_supp.mpr (by rwa [SSA.Std.supp_alloc]))
  have det : (mach A).psiDet A s alloc p.1 := by
    apply Machine.psiDet_op (a := ⟨SEOp.alloc, v⟩) (M := mach A)
    intro _ w _
    have eq := step_alloc v w
    obtain ⟨out, mem⟩ := alloc_nonempty eq
    have sub := deterministic_alloc v w _ eq
    exact ⟨out, eq.trans (congrArg some (Set.Subsingleton.eq_singleton_of_mem sub mem))⟩
  have nf := Machine.psiDet_safe det
  have hM := persistent (v := v)
  exact ⟨det, DeterministicPools.domain Heap.w1 hM hs nf, DeterministicPools.total_of_progress Heap.w1 hM
    (fun a _ e => Set.not_nonempty_empty (step_nonempty a e)) hs nf Machine.not_diverges_op⟩

variable (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A (Heap A) F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hsem in
theorem allocation_rigid (hv : supp v ⊆ s)
    (le : NoFault.LeS (mach A) sem Sp s c (Tree.thrF alloc) p) :
    NoFault.EquivS (mach A) sem Sp s c (Tree.thrF alloc) p := by
  obtain ⟨det, _, total⟩ := allocation (sem := sem) (Sp := Sp) (p := p) hv
  exact ⟨le, rigid Heap.w1 persistent equivariant noInvent hsem det total le⟩

include hsem in
theorem allocation_finish (hv : supp v ⊆ s)
    (le : NoFault.LeS (mach A) sem Sp s c (Tree.thrF alloc) p)
    {E : Pool.Env A (Heap A) F A} [MulAction (FinPerm A) E.Q]
    {t : A} {q : E.Q} {T : Tbl A (Heap A) F} {o : Option F}
    (sub : s ⊆ D) (st : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ∃ x K, x ∉ D ∧ (sys (mach A) sem E).SReach (D, Cfg.one T t c p o, q)
      (K, Cfg.oneRet T t x (p.1.set x v, p.2) o, q) := by
  obtain ⟨det, dom, total⟩ := allocation (sem := sem) (Sp := Sp) (p := p) hv
  obtain ⟨B, x, h, K, _, exit, fresh, run, _⟩ := DeterministicPools.finish Heap.w1
    persistent noInvent hsem (DeterministicPools.supports_base dom.supports)
    (Machine.psiDet_safe det) total le sub st stop fit
  obtain ⟨_, eq, mem, names, _, dis⟩ := Machine.exits_op_iff.mp exit
  obtain ⟨rfl, _, _, rfl⟩ := alloc_mem eq mem names (fresh.mono_right (hv.trans sub)) dis
  exact ⟨x, K, Finset.disjoint_singleton_left.mp fresh, run⟩

/-- The comparison and fit premises are inhabited. Even the idle
observer can reserve any finite set of addresses. -/
theorem fresh_run (v : Val A) (t : A) (avoid : Finset A) :
    let D := insert t (avoid ∪ supp v)
    let p : Part A (Heap A) PUnit := (SepAlg.emp, SepAlg.emp)
    let E := (SSA.Env.triv A (Heap A)).pool PUnit A
    let b := Tree.op (⟨SEOp.alloc, v⟩ : (asig A).Act)
    ∃ x K, x ∉ D ∧ (sys (mach A) (fun _ => Set.univ) E).SReach
      (D, Cfg.one Tbl.nil t (Tree.thrF b) p none, PUnit.unit)
      (K, Cfg.oneRet Tbl.nil t x (p.1.set x v, p.2) none, PUnit.unit) := by
  intro D p E b
  let q : (SSA.Env.triv A (Heap A)).Q := PUnit.unit
  have hv : supp v ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert ..)
  have dom := (allocation (p := p) (sem := fun _ => Set.univ) (Sp := fun _ => ∅) hv).2.1
  have st : Start E D Tbl.nil t p none q :=
    start_pool (SSA.Env.triv_named D) (Finset.mem_insert_self ..)
      (by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _) (fun _ h => nomatch h)
      (SSA.Env.triv_supports _ q)
  exact allocation_finish (fun _ _ _ _ => Set.mem_univ _) hv (NoFault.On.refl dom)
    (Finset.Subset.refl _) st (stopOk_empty none) (fits_pool _ (SSA.Env.triv_fits _ q))

end SSA.Refinement.DeterministicPools.Proofs
