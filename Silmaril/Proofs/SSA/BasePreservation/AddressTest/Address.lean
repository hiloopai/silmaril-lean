module

public import Silmaril.Proofs.SSA.BasePreservation.AddressTest.Witness
public import Silmaril.Proofs.SSA.BasePreservation.AddressTest.Rules

/-! In a region equation a single unused location can stand for any
argument with at most one name. Existential elimination does the decoding. -/

public section

namespace SSA.BasePreservation.AddressTest.Proofs

open Ref Nom SSA.Std SepAlg BaseStructure Escape
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {l : sig.LTy}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ l} {r t : RTm (model N) Γ l .reg}
  {ε : Fx} {μ : Mode} {σ : Subst Γ Δ} {k : ℕ} {j : Site.J N}

theorem transport (h : Proven j) : Works 0 j := rules zero h

private theorem address (s : Finset N) (h : s.card ≤ 1) :
    ∃ a : (model N).ty Addr, s ⊆ supp a := by
  change ∃ a : N, s ⊆ supp (𝔸 := N) a
  rcases s.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
  · obtain ⟨a⟩ := Infinite.nonempty N
    exact ⟨a, Finset.empty_subset _⟩
  · refine ⟨a, ?_⟩
    rw [supp_name]
    exact fun _ hb => Finset.mem_singleton.mpr (Finset.card_le_one.mp h _ hb _ ha)

theorem small (hs : ∀ x : (model N).ty A, (supp (𝔸 := N) x).card ≤ k) :
    Within k (Subst.ofRen (Ren.wk (A := A) (Γ := Γ))) (Assn.emp (I := model N)) := by
  refine ⟨fun _ _ h => h, ?_⟩
  rintro ⟨γ, x⟩ _
  refine le_trans (Finset.card_le_card ?_) (hs x)
  unfold extra
  rw [Model.substEnv_ofRen, Model.renEnv_wk, supp_prod]
  intro a ha
  obtain ⟨hx, hn⟩ := Finset.mem_sdiff.mp ha
  exact (Finset.mem_union.mp hx).resolve_left hn

theorem wk_small (h : Works k j) (hs : ∀ x : (model N).ty A, (supp (𝔸 := N) x).card ≤ k) :
    Proven (wk A j) := by
  have d := h (Subst.ofRen (Ren.wk (A := A))) .emp (small hs)
  rw [← wk_subst]
  cases j <;> simp only [restrict, ctx, LTyR.star_emp, star_emp, subst] at d ⊢ <;> exact d

private theorem visible {U : Assn (model N) Δ} (hg : Within 1 σ U)
    (δ : (model N).env Δ) (hn : (((P.substS σ).star U).sat δ).Nonempty) :
    ∃ a : (model N).ty Addr, extra σ δ ⊆ supp a := by
  obtain ⟨w, hw⟩ := hn
  exact address _ (hg.2 δ ((mem hg.1 _ _ _).mp hw).2)

theorem address_eq (h : Proven (wk Addr (.eqReg L r t P))) : Works 1 (.eqReg L r t P) := by
  intro Δ σ U hg
  change Subst Γ Δ at σ
  let T := (P.substS σ).star U
  have d := carry_eq (transport h) (D := T) (fun δ w hw => ((mem hg.1 _ δ w).mp hw).1) (visible hg)
  exact .conseqEq (.frameEq d U) (fun δ w hw => (mem hg.1 T δ w).mpr ⟨hw, ((mem hg.1 _ δ w).mp hw).2⟩)

theorem address_reg (h : Proven (wk Addr (.reg μ L r P ε))) : Works 1 (.reg μ L r P ε) := by
  intro Δ σ U hg
  change Subst Γ Δ at σ
  let T := (P.substS σ).star U
  have d := carry_reg (transport h) (D := T) (fun δ w hw => ((mem hg.1 _ δ w).mp hw).1) (visible hg)
  exact .conseq (.frameReg d U) (fun δ w hw => (mem hg.1 T δ w).mpr ⟨hw, ((mem hg.1 _ δ w).mp hw).2⟩)

theorem slot_eq :
    Proven (wk Endpoints.slot (.eqReg L r t P)) ↔ Proven (wk Addr (.eqReg L r t P)) :=
  ⟨fun h => Endpoints.base h .loc, fun h => wk_small (address_eq h) Endpoints.slot_small⟩

theorem slot_reg :
    Proven (wk Endpoints.slot (.reg μ L r P ε)) ↔ Proven (wk Addr (.reg μ L r P ε)) :=
  ⟨fun h => Endpoints.base h .loc, fun h => wk_small (address_reg h) Endpoints.slot_small⟩

theorem slot_lab {b : sig.LTy} {u : RTm (model N) Γ l (.lab b)} {M : LTyR (model N) Γ b} :
    Proven (wk Endpoints.slot (.lab μ L u M)) ↔ Proven (wk Addr (.lab μ L u M)) := by
  refine ⟨fun h => Endpoints.base h .loc, fun h => ?_⟩
  let σ := Subst.ofRen (Ren.wk (A := Endpoints.slot) (Γ := Γ))
  have q := carry_lab (transport h) (σ := σ) (SubD.refl (M.substS σ))
    (fun δ _ _ => address _ ((small Endpoints.slot_small).2 δ rfl))
  rw [← wk_subst]
  exact q

theorem single_address :
    (∀ (j : Site.J N) A, Proven j → Proven (wk A j)) ↔
      (∀ {Γ l} {L : LTyR (model N) Γ l} {r t : RTm (model N) Γ l .reg} {P : Assn (model N) Γ},
        Proven (.eqReg L r t P) → Proven (wk Addr (.eqReg L r t P))) := by
  refine ⟨fun h _ _ _ _ _ _ d => h _ Addr d, fun h => Endpoints.single_sort.mpr ?_⟩
  intro Γ l L r t P d
  exact slot_eq.mpr (h d)

end SSA.BasePreservation.AddressTest.Proofs
