module

public import Silmaril.SSA.Refinement.DeterministicPools.Thms
public import Silmaril.SSA.Krishnaswami.Std.Model.Thms
import Silmaril.Proofs.SSA.Refinement.DeterministicPools.Allocation

/-!
# Standard heap allocation is a rigid upper bound

An independent application to **Neel Krishnaswami**'s standard
machine, *ssa-v2*, `lean/SSA/SC/Std/{Model,Specs}.lean` at
`1df3cb17934d33043540b19d20eeca6dc938c1b3`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Refinement.DeterministicPools

open Nom Pool SSA.Std
open scoped ProdAlg

variable {A F : Type} [DecidableEq A] [Infinite A] [Nominal A F]
  {sem : F → Set (Part A (Heap A) F)} {Sp : Finset A → Set (Part A (Heap A) F)}
  {s D : Finset A} {p : Part A (Heap A) F} {v : Val A}
  {c : Tree (thrSigF A F (asig A)).R A}

local notation "alloc" => Tree.op (ActSig.Act.mk SEOp.alloc v : ActSig.Act (asig A))

/-- Allocation is deterministic up to binding, fault-free and total on runs. -/
theorem allocation (hv : supp v ⊆ s) :
    (mach A).psiDet A s alloc p.1 ∧ NoFault.Domain (mach A) sem Sp s (Tree.thrF alloc) p ∧
      NoFault.RunTotal (mach A) sem Set.univ Sp s (Tree.thrF alloc) p :=
  Proofs.allocation hv

variable (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A (Heap A) F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hsem in
/-- Any program below a standard allocation is equivalent to that allocation. -/
theorem allocation_rigid (hv : supp v ⊆ s)
    (le : NoFault.LeS (mach A) sem Sp s c (Tree.thrF alloc) p) :
    NoFault.EquivS (mach A) sem Sp s c (Tree.thrF alloc) p :=
  Proofs.allocation_rigid hsem hv le

include hsem in
/-- The lower program can return a genuinely fresh address and the updated
heap before any observer move, without changing the original table or tokens. -/
theorem allocation_finish (hv : supp v ⊆ s)
    (le : NoFault.LeS (mach A) sem Sp s c (Tree.thrF alloc) p)
    {E : Pool.Env A (Heap A) F A} [MulAction (FinPerm A) E.Q]
    {t : A} {q : E.Q} {T : Tbl A (Heap A) F} {o : Option F}
    (sub : s ⊆ D) (st : Start E D T t p o q) (stop : StopOk sem Sp o)
    (fit : Fits sem (Cfg.one T t c p o) (E.part q)) :
    ∃ x K, x ∉ D ∧ (sys (mach A) sem E).SReach (D, Cfg.one T t c p o, q)
      (K, Cfg.oneRet T t x (p.1.set x v, p.2) o, q) :=
  Proofs.allocation_finish hsem hv le sub st stop fit

/-- The comparison and fit premises are inhabited. Even the idle
observer can reserve any finite set of addresses. -/
theorem fresh_run (v : Val A) (t : A) (avoid : Finset A) :
    let D := insert t (avoid ∪ supp v)
    let p : Part A (Heap A) PUnit := (SepAlg.emp, SepAlg.emp)
    let E := (SSA.Env.triv A (Heap A)).pool PUnit A
    let b := Tree.op (⟨SEOp.alloc, v⟩ : (asig A).Act)
    ∃ x K, x ∉ D ∧ (sys (mach A) (fun _ => Set.univ) E).SReach
      (D, Cfg.one Tbl.nil t (Tree.thrF b) p none, PUnit.unit)
      (K, Cfg.oneRet Tbl.nil t x (p.1.set x v, p.2) none, PUnit.unit) :=
  Proofs.fresh_run v t avoid

end SSA.Refinement.DeterministicPools
