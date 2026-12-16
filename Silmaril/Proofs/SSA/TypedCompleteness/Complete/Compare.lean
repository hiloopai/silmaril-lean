module

public import Silmaril.Proofs.SSA.TypedCompleteness.Complete.Select
public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Compare

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Complete.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Core.Proofs (R)
open Reserve (Prepared zero)
open Reserve.Proofs (X Eql Safe safe_l next exact_next alloc_ok cong_op)
open ChainEquations.Proofs (move_fresh combine)

variable {n : ℕ} {r s : R N Γ A} {P : Assn (model N) Γ}

-- One successful matching of the first name on this input. The test
-- is equivariant and hence an assertion of the original calculus.
private noncomputable def fits (n : ℕ) (P : Assn (model N) Γ) (r s : R N (X :: Γ) A) : Assn (model N) Γ where
  sat γ := {w | w ∈ P.sat γ ∧ ∃ x : N, x ∉ supp γ ∧ x ∉ supp w ∧ Together n r s (γ, x) (w.set x (.num 0))}
  smul_mem π γ w h := by
    obtain ⟨hw, x, hx, hy, ht⟩ := h
    refine ⟨P.smul_mem π γ w hw, π x, ?_, ?_, ?_⟩
    · rw [supp_smul, FinPerm.mem_map]
      simpa using hx
    · rw [supp_smul, FinPerm.mem_map]
      simpa using hy
    have e := together_perm π ht
    rw [set_perm] at e
    exact e

-- Equivariance extends one matching to every fresh outcome of
-- the initial reservation. The swap fixes the input heap as well.
private theorem extend {r s : R N (X :: Γ) A} {δ : (model N).env (X :: Γ)} {q : Heap N}
    (h : q ∈ (next (fits n P r s) .alloc zero).sat δ) : Together n r s δ q := by
  obtain ⟨γ, y⟩ := δ
  obtain ⟨w, ⟨_, x, hx, hw, ht⟩, _, hd, he⟩ := h
  obtain ⟨hy, hyw, rfl⟩ := Reserve.Proofs.alloc_inv hd he
  have sw : FinPerm.swap x y • w = w := smul_eq_of_fixes_supp fun z hz =>
    FinPerm.swap_apply_of_ne_of_ne (fun e => hw (e ▸ hz)) (fun e => hyw (e ▸ hz))
  have e := together_perm (FinPerm.swap x y) ht
  rw [move_fresh hx hy, set_perm, sw, FinPerm.swap_apply_left] at e
  rwa [Reserve.Proofs.zero_val]

theorem compare (hr : Prepared A n r) (hs : Prepared A n s) (hp : Exact P)
    (h : ∀ γ w, w ∈ P.sat γ → Together n r s γ w) : Eql P r s := by
  induction n generalizing Γ with
  | zero =>
    exact Core.one hr.block.choose_spec hs.block.choose_spec (Nat.zero_le _)
      fun γ w hw => (together_iff hr hs).mp (h γ w hw)
  | succ n ih =>
    have ok : Safe P r := fun γ w hw => ((together_iff hr hs).mp (h γ w hw)).1
    have sk : Safe P s := by
      intro γ w hw
      obtain ⟨_, _, _, _, hx⟩ := h γ w hw
      exact (run hx).1
    obtain ⟨bs, spec, cover⟩ := select hs hp sk
    cases hr with
    | @more _ _ t ht =>
      refine combine (fits n P t) bs ?_ ?_
      · intro b hb
        obtain ⟨hb, eq⟩ := spec b hb
        have hq : Exact (fits n P t b) := fun γ _ hw _ hw' => hp γ hw.1 hw'.1
        have he := ih ht hb (exact_next (v := zero) alloc_ok hq) (fun _ _ hw => extend hw)
        exact (cong_op ht.block.choose_spec hb.block.choose_spec alloc_ok hq
          (fun γ w hw => ok γ w hw.1) he).transReg (eq.symmReg.conseqEq (fun _ _ hw => hw.1))
      intro γ w hw
      obtain ⟨B, a, u, hx, hy⟩ := h γ w hw
      obtain ⟨x, C, rfl, hg, hf, ht⟩ := pop hx
      obtain ⟨b, hb, D, eq, hb'⟩ := cover γ w _ a u hy x (Finset.mem_insert_self ..)
      have e : C = D := by
        simpa only [Finset.erase_insert (excludes ht), Finset.erase_insert (excludes hb')] using
          congrArg (fun B : Finset N => B.erase x) eq
      subst D
      exact ⟨b, hb, hw, x, hg, hf, C, a, u, ht, hb'⟩

end SSA.TypedCompleteness.Complete.Proofs
