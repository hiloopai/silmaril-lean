module

public import Silmaril.SSA.AtomicStageAdequacy.SC.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.ObserveInst.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.SepAlg
open SSA.RAV.Atomic (APart machW obsLock)
open SSA.RAV.Atomic.Counting (IFam IFml flipSem)
open Silmaril.SSA.MixedSCBounds (sc)
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-- Krishnaswami's atomic lock and ghost read. Preserve the entire
input memory as a frame, even at a stale initial view. -/
theorem lock_ra :
    RPoolTripleV (machW 𝔸 (IFam 𝔸)) (St.init (Tree.forget (obsLock (IFam 𝔸) (IFml 𝔸))))
      ((over 𝔸).upPre {emp}) {y | y.1 = Val.num 0 ∨ y.1 = Val.num 1} := by
  let Q : Set (Val 𝔸 × RA.View 𝔸 × APart 𝔸 (IFam 𝔸) (IFml 𝔸)) :=
    {y | y.1 = Val.num 0 ∨ y.1 = Val.num 1}
  have he : postRA Q = {y | y.1 = Val.num 0 ∨ y.1 = Val.num 1} := by
    ext ⟨x, V, p⟩
    rw [postRA_iff]
    exact ⟨fun ⟨_, h, _⟩ => h, fun h => ⟨emp, h, p, join_emp p⟩⟩
  rw [← he]
  refine safe_triple (sem := Atomic.Counting.isem) (app := Atomic.Counting.iapp) ?_
  rintro V p ⟨hp, _⟩
  have e : p = emp := (over 𝔸).eq_emp_of_erase hp
  subst p
  exact ⟨supp V, fun _ h => (flipSem (𝔸 := 𝔸)).obsLock_safe h⟩

/-- The same lock program on the strong SC scheduler with a
heap frame of arbitrary size. -/
theorem lock_sc :
    (sc 𝔸 (IFam 𝔸) (SSA.Ref.TyDen (Std.base 𝔸))).withSched.Triple
      (run (St.init (Tree.forget (obsLock (IFam 𝔸) (IFml 𝔸)))))
      {emp} {y | y.1 = Val.num 0 ∨ y.1 = Val.num 1} := by
  refine sc_triple lock_ra ⟨∅, supports_set ?_⟩ (fun _ _ _ h => h)
  rintro π _ ⟨x, p⟩ (hx | hx)
  · exact Or.inl (congrArg (π • ·) hx)
  · exact Or.inr (congrArg (π • ·) hx)

end Silmaril.Proofs.SSA.AtomicStageAdequacy
