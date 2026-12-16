module

public import Silmaril.Proofs.SSA.TypedCompleteness.Complete.Exchange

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
open Reserve.Proofs (X Eql Safe safe_l safe_next typed exact_next alloc_ok cong_op)

variable {P : Assn (model N) Γ} {s : R N Γ A} {n : ℕ}

private noncomputable def lift (t : R N (X :: X :: Γ) A) : R N (X :: Γ) A :=
  .op .alloc zero (t.ren Ren.swap)

-- Try each possible position of the selected name. Every order is
-- a justified rewrite across the admitted inputs.
theorem select (hs : Prepared A (n + 1) s) (hp : Exact P) (ok : Safe P s) :
    ∃ bs : List (R N (X :: Γ) A), (∀ b ∈ bs, Prepared A n b ∧ Eql P s (.op .alloc zero b)) ∧
      ∀ γ w B a u, Path A (n + 1) s γ w B a u → ∀ x ∈ B, ∃ b ∈ bs, ∃ C, B = insert x C ∧
        Path A n b (γ, x) (w.set x (.num 0)) C a u := by
  induction n generalizing Γ with
  | zero =>
    cases hs with
    | @more _ _ t ht =>
      have d := typed (Prepared.more ht).block.choose_spec ok
      refine ⟨[t], fun b hb => ?_, ?_⟩
      · obtain rfl := List.mem_singleton.mp hb
        exact ⟨ht, d.reflReg⟩
      intro γ w B a u h x hx
      obtain ⟨y, C, rfl, _, _, h'⟩ := pop h
      obtain rfl := Finset.card_eq_zero.mp (size h').2
      obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨t, List.mem_cons_self, ∅, rfl, h'⟩
  | succ n ih =>
    cases hs with
    | @more _ _ t ht =>
      have d := typed (Prepared.more ht).block.choose_spec ok
      obtain ⟨bs, spec, cover⟩ := ih ht (exact_next alloc_ok hp) (safe_next ok)
      refine ⟨t :: bs.map lift, ?_, ?_⟩
      · intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ⟨ht, d.reflReg⟩
        obtain ⟨v, hv, rfl⟩ := List.mem_map.mp hb
        obtain ⟨hc, eq⟩ := spec v hv
        have e := cong_op ht.block.choose_spec (Prepared.more hc).block.choose_spec alloc_ok hp ok eq
        have g := Reserve.commute (f := .alloc) zero hc.block.choose_spec alloc_ok hp (safe_l e.symmReg)
        have hzero : (zero (Γ := Γ)).wk (B := X) = zero := by simp [zero, Tm.wk, Tm.ren]
        rw [hzero] at g
        exact ⟨.more (hc.rename Ren.swap), e.transReg g⟩
      intro γ w B a u h x hx
      obtain ⟨y, C, rfl, hy, hw, h'⟩ := pop h
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact ⟨t, List.mem_cons_self, C, rfl, h'⟩
      obtain ⟨v, hv, D, he, he'⟩ := cover _ _ _ _ _ h' x hx
      have ne : y ≠ x := fun e => excludes h' (e.symm ▸ hx)
      exact ⟨lift v, List.mem_cons_of_mem _ (List.mem_map.mpr ⟨v, hv, rfl⟩),
        insert y D, by rw [he, Finset.insert_comm], expose hy hw ne he'⟩

end SSA.TypedCompleteness.Complete.Proofs
