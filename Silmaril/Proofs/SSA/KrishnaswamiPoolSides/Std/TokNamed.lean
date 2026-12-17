module

public import Silmaril.SSA.KrishnaswamiTokNamed.Std.TokNamed.Thms
public import Silmaril.SSA.KrishnaswamiPoolSides.Thread.PoolSides.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Std/TokNamed.lean
   Revision efc4d371f26243b144b542219110dfae3b6fc4c4. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.SC.Std.Proofs

open _root_.SSA.Std
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem tk_statePart (h : Heap 𝔸) : Pool.tk (statePart h) = ∅ := by
  simp [Pool.tk, statePart]

theorem Body.tk_eq : (φ : Body 𝔸) → ∀ p p' : Part 𝔸 (Heap 𝔸) (Fml 𝔸), p ∈ φ.sem → p' ∈ φ.sem →
    Pool.tk p = Pool.tk p'
  | .emp, p, p', hp, hp' => by rw [Body.mem_sem_emp.1 hp, Body.mem_sem_emp.1 hp']
  | .pt l v, p, p', hp, hp' => by rw [Body.mem_sem_pt.1 hp, Body.mem_sem_pt.1 hp']
  | .ptAny l, p, p', hp, hp' => by
      obtain ⟨v, rfl⟩ := hp
      obtain ⟨v', rfl⟩ := hp'
      rw [tk_statePart, tk_statePart]
  | .star φ ψ, p, p', ⟨p₁, p₂, h₁, h₂, hj⟩, ⟨p₁', p₂', h₁', h₂', hj'⟩ => by
      rw [Pool.tk_join hj, Pool.tk_join hj', Body.tk_eq φ p₁ p₁' h₁ h₁',
        Body.tk_eq ψ p₂ p₂' h₂ h₂']
  | .lock q hq hq' ℓ R n, p, p', hp, hp' => by
      rw [Body.mem_sem_lock.1 hp, Body.mem_sem_lock.1 hp']
  | .hdl a Q n, p, p', hp, hp' => by rw [Body.mem_sem_hdl.1 hp, Body.mem_sem_hdl.1 hp']

end SSA.SC.Std.Proofs
