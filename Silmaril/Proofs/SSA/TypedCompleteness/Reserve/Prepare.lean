module

public import Silmaril.Proofs.SSA.TypedCompleteness.Reserve.Pull

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Reserve.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)
variable {P : Assn (model N) Γ} {d n : ℕ} {r : R N Γ A}

theorem block (h : Prepared A n r) : ∃ d, Block A d n r := by
  induction h with
  | done h => exact ⟨_, h⟩
  | @more Γ n _ _ ih =>
    obtain ⟨d, hd⟩ := ih
    rw [Nat.add_comm n]
    exact ⟨d + 1, .op .alloc _ alloc_ok hd⟩

theorem rename (h : Prepared A n r) (ρ : Ren Γ Δ) : Prepared A n (r.ren ρ) := by
  induction h generalizing Δ with
  | done h => exact .done (Direct.rename h ρ)
  | more _ ih => simpa only [RTm.ren, zero, Tm.ren] using Prepared.more (ih ρ.lift)

theorem prepare (hr : Block A d n r) (hp : Exact P) (ok : Safe P r) :
    ∃ t, Prepared A n t ∧ Eql P r t := by
  induction n generalizing Γ d with
  | zero => exact ⟨r, .done hr, (typed hr ok).reflReg⟩
  | succ n ih =>
    obtain ⟨e, s, hs, he⟩ := pull hr hp ok rfl
    have h := safe_l he.symmReg
    obtain ⟨t, ht, eq⟩ := ih hs (exact_next alloc_ok hp) (safe_next h)
    exact ⟨_, .more ht, he.transReg (cong_op hs (block ht).choose_spec alloc_ok hp h eq)⟩

-- Restore the requested post, including freshness-sensitive ones.
theorem normalize (hr : Block A d n r) {k : ℕ} (hn : n ≤ k) (hp : Exact P)
    {L : LTyR (model N) Γ (.arr A)} (ok : TypReg L r P) :
    ∃ t, Prepared A k t ∧ Der (specs N) (effects N) (.eqReg L r t P) := by
  obtain ⟨t, ht, he⟩ := prepare (Direct.grow hr le_rfl hn) hp
    (fun γ w hw => (ok γ w hw _ _ (join_emp w)).1)
  cases L
  exact ⟨t, ht, .effEq (post hr (block ht).choose_spec hp ((local_iff_typ hr hp.named).mpr ok) he) rfl⟩

end SSA.TypedCompleteness.Reserve.Proofs
