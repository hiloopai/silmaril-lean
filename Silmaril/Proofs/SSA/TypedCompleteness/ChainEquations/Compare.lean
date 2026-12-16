module

public import Silmaril.Proofs.SSA.TypedCompleteness.ChainEquations.Select

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.ChainEquations.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality
open scoped Pointwise
open Silmaril.SSA.AssertionCompleteness (realize)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}

open Chains (Chain)
open Exchange.Proofs (R X V)

open Chains.Proofs (added)

variable {r s : R N Γ A} {v : V Γ} {P : Assn (model N) Γ}

-- A finite disjunction gives one derivation even when the position
-- chosen to match the first allocation depends on the input.
theorem combine {B : Type} (ps : B → Assn (model N) Γ) (bs : List B)
    (eq : ∀ b ∈ bs, EqTop (ps b) r s)
    (cover : ∀ γ w, w ∈ P.sat γ → ∃ b ∈ bs, w ∈ (ps b).sat γ) : EqTop P r s := by
  have all : ∀ xs : List B, (∀ b ∈ xs, EqTop (ps b) r s) →
      ∃ U, EqTop U r s ∧ ∀ b ∈ xs, (ps b).Entails U := by
    intro xs he
    induction xs with
    | nil => exact ⟨.bot, .botEq r s, by simp⟩
    | cons a xs ih =>
      obtain ⟨U, hu, hb⟩ := ih (fun b h => he b (List.mem_cons_of_mem _ h))
      refine ⟨(ps a).or U, .orEq (he a List.mem_cons_self) hu, fun b h => ?_⟩
      rcases List.mem_cons.mp h with rfl | h
      · exact fun _ _ h => .inl h
      exact fun γ _ hw => .inr (hb b h γ hw)
  obtain ⟨U, he, hu⟩ := all bs eq
  refine he.conseqEq ?_
  intro γ w hw
  obtain ⟨b, hb, hp⟩ := cover γ w hw
  exact hu b hb γ hp

private noncomputable def fits (t : R N (X :: Γ) A) (b : Branch s v) : Assn (model N) Γ :=
  .pure (fun γ => b.test γ ∧ ∃ x : N, x ∉ supp γ ∧ Match t b.tail (γ, x)) fun π γ h => by
    obtain ⟨hb, x, hx, hm⟩ := h
    refine ⟨b.stable π γ hb, π x, ?_, match_perm π hm⟩
    rw [supp_smul, FinPerm.mem_map]
    simpa using hx

private theorem value_ret {v : Tm sig .pure Γ A} {γ : (model N).env Γ} {c : (model N).ty A}
    {q : Heap N} (h : Produces (.app .stoup v) γ c q) : (model N).val v γ = c := by
  cases h; rfl

private theorem ret_case (a : Tm sig .pure Γ A) (hs : Chain s)
    (h : ∀ γ, (P.sat γ).Nonempty → Match (.app .stoup a) s γ) :
    EqTop P (.app .stoup a) s := by
  cases hs with
  | ret b =>
    refine jump_eq (fun γ hw => ?_)
    obtain ⟨c, q, ha, hb⟩ := h γ hw
    exact (value_ret ha).trans (value_ret hb).symm
  | alloc z _ =>
    refine (Der.botEq _ _).conseqEq ?_
    intro γ w hw
    obtain ⟨_, _, ha, hs⟩ := h γ ⟨w, hw⟩
    cases ha
    cases hs with
    | alloc _ _ _ hj => exact (not_empty hj).elim

theorem compare (hr : Chain r) (hs : Chain s) (h : ∀ γ, (P.sat γ).Nonempty → Match r s γ) :
    EqTop P r s := by
  refine induction (F := fun Γ r => ∀ (P : Assn (model N) Γ) (s : R N Γ A), Chain s →
    (∀ γ, (P.sat γ).Nonempty → Match r s γ) → EqTop P r s) hr ?_ ?_ P s hs h
  · exact fun _ a _ _ hs h => ret_case a hs h
  intro Γ v t ht ih P s hs h
  obtain ⟨bs, hb⟩ := branches hs v
  refine combine (fits t) bs ?_ ?_
  · intro b _
    refine .transReg (cong v ht b.chain (ih _ _ b.chain ?_))
      (b.eqn.symmReg.conseqEq (fun _ _ hw => hw.1))
    rintro ⟨γ, x⟩ ⟨w, hw⟩
    obtain ⟨⟨_, _, y, hy, hm⟩, hx⟩ := added_fresh v hw
    have he := match_perm (FinPerm.swap y x) hm
    rwa [move_fresh hy hx] at he
  intro γ w hw
  obtain ⟨a, u, ha, hs⟩ := h γ ⟨w, hw⟩
  cases ha with
  | @alloc _ _ _ _ x _ p _ hx hprod hj =>
    obtain ⟨b, hmem, htest, hb'⟩ := hb γ x a u p hs hj
    exact ⟨b, hmem, htest, x, hx, a, p, hprod, hb'⟩

end SSA.TypedCompleteness.ChainEquations.Proofs
