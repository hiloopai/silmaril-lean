module

public import Silmaril.SSA.KrishnaswamiCAS.RA.Atomic.Rules.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.Compatibility.Allocation.Thms
public import Silmaril.SSA.KrishnaswamiProtocols.RA.Atomic.ClausesNames.Thms

/-! An instance of the name-forgetting obstruction in Neel Krishnaswami's
*ssa-v2*, concurrent/ra/cas.md §3.4. See `NOTICES/KrishnaswamiSSA`. -/

@[expose] public section
namespace SSA.AtomicMigration

open Nom SepAlg RAV Atomic
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A]

/-- Each family is named by an address. At every value it uses that
address as its formula. -/
def family (a : A) (_ : Val A) : A := a

/-- Each formula requires just the empty resource. No address is privileged. -/
noncomputable def meaning : RSem A (CMem A A) A := fun _ _ => {emp}

/-- Allocate a shared zero and return its address. The tree mentions no name. -/
noncomputable def allocate (A : Type) [DecidableEq A] [Infinite A] :
    Tree (thrSigF A A (Atomic.asig A)).R A :=
  opA A (.inr .allocAt) (.num 0)

omit [Infinite A] in
/-- The choice of formula respects renaming. -/
theorem family_smul (π : FinPerm A) (a : A) (v : Val A) :
    family (π • a) (π • v) = π • family a v := rfl

theorem monotone : (meaning (A := A)).Mono := fun _ _ _ _ _ h => h

theorem precise (a : A) : RPrecise meaning a :=
  fun _ _ _ _ hp hq _ _ => (Set.mem_singleton_iff.mp hp).trans (Set.mem_singleton_iff.mp hq).symm

end SSA.AtomicMigration
