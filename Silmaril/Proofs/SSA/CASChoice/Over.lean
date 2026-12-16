module

public import Silmaril.SSA.CASChoice.Defs

public section
namespace SSA.CASChoice.Proofs

open Nom RAV SepAlg
open scoped ProdAlg
variable {A Fam : Type} [DecidableEq A] [Infinite A] [Nominal A Fam]
    {S : ActSig.{0}} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

-- A state containing a half token can be joined with itself. This
-- can happen only for the empty physical history memory.
theorem no_over (Q : Fam) (M : Machine A S (Atomic.StW A Fam)) : ¬ Nonempty (Over M (Mem A)) := by
  rintro ⟨R⟩
  obtain ⟨l, _⟩ := Infinite.exists_notMem_finset (∅ : Finset A)
  let half : ACell Fam := ⟨1/2, Q, 1, by norm_num, by norm_num⟩
  let z : Atomic.StW A Fam := (emp, FMap.single l half)
  let w : Atomic.StW A Fam := (emp, FMap.single l (ACell.full Q 1))
  have h : Join z z w := by
    refine ⟨join_emp _, ?_⟩
    intro a
    by_cases eq : a = l
    · subst a
      simp only [z, w, FMap.val_single_self]
      exact ⟨rfl, rfl, rfl, rfl, by norm_num [half]⟩
    · simp only [z, w, FMap.val_single_of_ne eq]
      rfl
  have join : Join (R.erase (R.lift z)) (R.erase (R.lift z)) w := by rwa [R.erase_lift]
  obtain ⟨_, hz, _⟩ := R.join_of_erase join
  have dj := (FMap.excl_join_iff.1 hz).1
  have empty : R.lift z = emp := by
    apply FMap.ext_val
    funext a
    exact FMap.val_eq_none fun ha => Finset.disjoint_left.1 dj ha ha
  have bottom := R.erase_lift z
  rw [empty, R.erase_emp] at bottom
  have bad := congrArg (fun v : Atomic.StW A Fam => v.2.val l) bottom
  rw [show z.2.val l = some half from FMap.val_single_self ..] at bad
  cases bad

end SSA.CASChoice.Proofs
