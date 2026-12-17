module

public import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms

/-! An independent proof of token uniqueness for Neel Krishnaswami's standard formulas. -/

public section

namespace SSA.Pool.RoundSides.Proofs

open _root_.SSA.Std Nom SepAlg
open scoped Pointwise ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

theorem tokens_equal (φ : Body A) {p q : Part A (Heap A) (Fml A)}
    (hp : p ∈ φ.sem) (hq : q ∈ φ.sem) : p.2 = q.2 := by
  induction φ generalizing p q with
  | emp => rw [Body.mem_sem_emp.mp hp, Body.mem_sem_emp.mp hq]
  | pt => rw [Body.mem_sem_pt.mp hp, Body.mem_sem_pt.mp hq]
  | ptAny =>
    obtain ⟨_, rfl⟩ := hp
    obtain ⟨_, rfl⟩ := hq
    rfl
  | star _ _ ih ik =>
    obtain ⟨p₁, p₂, hp₁, hp₂, hj⟩ := hp
    obtain ⟨q₁, q₂, hq₁, hq₂, hk⟩ := hq
    have jt : Join p₁.2 p₂.2 p.2 := hj.2
    rw [ih hp₁ hq₁, ik hp₂ hq₂] at jt
    exact join_func jt hk.2
  | lock => rw [Body.mem_sem_lock.mp hp, Body.mem_sem_lock.mp hq]
  | hdl => rw [Body.mem_sem_hdl.mp hp, Body.mem_sem_hdl.mp hq]

end SSA.Pool.RoundSides.Proofs
