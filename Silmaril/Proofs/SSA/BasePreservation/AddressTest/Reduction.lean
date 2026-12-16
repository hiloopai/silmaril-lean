module

public import Silmaril.Proofs.SSA.BasePreservation.AddressTest.Fresh

/-! Combine the caller-domain reduction with local substitution. Limit
the induction to one new name even at nested proof sites. -/

public section

namespace SSA.BasePreservation.AddressTest.Proofs

open Ref Nom SSA.Std SepAlg BaseStructure Escape CallDomain

variable {N : Type} [DecidableEq N] [Infinite N] {j : Site.J N}

private theorem drop {Γ : Ctx sig} {l : sig.LTy} {P : Assn (model N) Γ}
    {L : LTyR (model N) Γ l} {r : RTm (model N) Γ l .reg} {ε : Fx} {μ : Mode}
    (d : Proven (wk Addr (.reg μ L r P ε))) : Proven (.reg μ L r P ε) := by
  obtain ⟨a⟩ := Infinite.nonempty N
  exact .conseq (.exReg d) (fun _ _ h => ⟨a, h⟩)

private theorem valid {s : Site N} (c : Proven (wk Addr s.produce)) : s.produce.Valid :=
  Der.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim) (drop c)

theorem before (s : Site N) (c : Proven (wk Addr s.produce)) (l : Proven (wk Addr s.left))
    (r : Proven (wk Addr s.right)) : Proven s.equation :=
  .replace s.r (drop c) s.nb s.exactPre s.uniquePost (fun a => ⟨a, rfl⟩) (drop l) (drop r)

theorem withCore (s : Site N) (c : Proven (wk Addr s.produce)) (l : Proven (wk Addr s.left))
    (r : Proven (wk Addr s.right)) :
    AlwaysLive (core s) ∧ Proven (wk Addr (core s).produce) ∧ Proven (wk Addr (core s).left) ∧
      Proven (wk Addr (core s).right) ∧
      (Proven (wk Addr s.equation) ↔ Proven (freshComparison (core s))) := by
  let σ := Subst.ofRen (Ren.wk (Γ := s.Γ) (A := Addr))
  have v := valid c
  have hc := (wk_subst s.produce Addr).symm ▸ c
  have hl := (wk_subst s.left Addr).symm ▸ l
  have hr := (wk_subst s.right Addr).symm ▸ r
  obtain ⟨dc, dl, dr⟩ := core_premises s σ hc hl hr
  have ec := wk_subst (core s).produce Addr ▸ dc
  have el := wk_subst (core s).left Addr ▸ dl
  have er := wk_subst (core s).right Addr ▸ dr
  refine ⟨fun γ p hp => ((core_iff s v γ p).mp hp).2, ec, el, er, ?_⟩
  apply Iff.trans _ (fresh_eq (before (core s) ec el er))
  change Proven (wk Addr s.equation) ↔ Proven (wk Addr (core s).equation)
  rw [← wk_subst, ← wk_subst]
  exact (core_test s σ v hc hl hr).trans (remaining_iff (core s) σ dc dl dr).symm

private theorem loc_small (x : (model N).ty Addr) : (supp (𝔸 := N) x).card ≤ 1 := by
  change N at x
  rw [supp_name, Finset.card_singleton]

private theorem one (h : AddressComparisons N) : Comparisons N 1 := by
  intro s c l r
  apply address_eq
  obtain ⟨a, ec, el, er, e⟩ := withCore s (wk_small c loc_small) (wk_small l loc_small) (wk_small r loc_small)
  apply e.mpr
  by_cases hi : ∃ γ, ((core s).P.sat γ).Nonempty
  · exact h (core s) a hi ec el er
  · refine .conseqEq (.botEq _ _) ?_
    rintro ⟨γ, _⟩ _ ⟨⟨p, _, hp, _, _⟩, _⟩
    exact (hi ⟨γ, p, hp⟩).elim

theorem weakening_iff : (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔ AddressComparisons N := by
  refine ⟨?_, fun h => single_address.mpr ?_⟩
  · intro h s _ _ c l r
    have d := before s c l r
    exact (fresh_eq d).mp (h _ Addr d)
  · intro Γ l L r t P d
    exact wk_small (rules (one h) d) loc_small

theorem failure (d : Proven j) {A : sig.Ty} (bad : ¬ Proven (wk A j)) :
    ∃ s : Site N, AlwaysLive s ∧ (∃ γ, (s.P.sat γ).Nonempty) ∧
      Proven (wk Addr s.produce) ∧ Proven (wk Addr s.left) ∧ Proven (wk Addr s.right) ∧
      Proven s.equation ∧ ¬ Proven (freshComparison s) ∧ ¬ Proven (wk Addr s.equation) := by
  by_contra hn
  apply bad
  refine weakening_iff.mpr ?_ j A d
  intro s a hi c l r
  have b := before s c l r
  exact Classical.byContradiction fun f => hn ⟨s, a, hi, c, l, r, b, f, fun w => f ((fresh_eq b).mp w)⟩

end SSA.BasePreservation.AddressTest.Proofs
