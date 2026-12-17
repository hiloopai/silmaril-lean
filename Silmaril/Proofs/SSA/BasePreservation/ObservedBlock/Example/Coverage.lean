module

public import Silmaril.Proofs.SSA.BasePreservation.ObservedBlock.Example.Typing

/-! Check why this client needs the new proof. Ordinary action typing
would require an observation witness even at a dangling parameter.
At an actual fresh reply the footprint allows different keys. -/

public section
namespace SSA.BasePreservation.ObservedBlock.Example.Proofs
open Ref Nom SSA.Std BaseStructure Standard Escape SepAlg
open scoped ProdAlg

variable (N : Type) [DecidableEq N] [Infinite N] (k : ℕ)

local notation "E" => HeapTypicality.effects N

theorem outside : ¬ AllocationKeys.Check false (code N k).c ∧ ¬ ProtectedNames.Relayed false (code N k).c := by
  obtain ⟨x⟩ := Infinite.nonempty N
  let γ : (model N).env Params := (((), x), x)
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  let δ : (model N).env (Addr :: Addr :: Params) := ((γ, z), x)
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) δ)
  have old : x ∈ supp (𝔸 := N) γ := by
    rw [show supp (𝔸 := N) γ = _ from supp_cons γ.1 γ.2, supp_name]
    exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
  have fresh : y ∉ supp (𝔸 := N) γ ∧ y ≠ z := by
    have h : y ∉ supp (𝔸 := N) γ ∪ {z} ∪ {x} := by
      simpa only [δ, supp_prod, supp_name] using hy
    exact ⟨fun a => h (by simp [a]), fun e => h (by simp [e])⟩
  let p := Heap.single x (.num 0)
  let w := fun a => p.set a (.num k)
  have test (a : N) (ha : a ∉ supp (𝔸 := N) γ) : w a ∈ (footprint N k).sat δ := by
    have neq : a ≠ x := fun e => ha (e ▸ old)
    have j := Heap.join_single (h := p) (l := a) (by simpa [p] using neq) (.num k)
    have out := (freshExit_iff (Q := output N k) γ () _).mpr ⟨a, ha, cell N k γ a⟩
    refine ⟨?_, ⟨p, Heap.single a (.num k), ?_, out, j⟩, ?_⟩
    · change x = (model N).val (Γ := Addr :: Params) (.var (.s .z)) (γ, z)
      rw [Model.val_var]
      rfl
    · change p = Heap.single ((model N).val (.var .z) γ) ((model N).val (numT 0) γ)
      rw [val_numT, Model.val_var]
      rfl
    · change Disjoint (supp z) (supp γ)
      rwa [supp_name, Finset.disjoint_singleton_left]
  have yes : y ∈ (w y).dom := by simp [w]
  have no : y ∉ (w z).dom := by
    have nx : y ≠ x := fun e => fresh.1 (e ▸ old)
    simp [w, p, fresh.2, nx]
  constructor
  · intro h
    rcases h.2 with r | ⟨fixed, _⟩
    · cases r.1 rfl
    · exact no (fixed δ _ _ (test y fresh.1) (test z hz) ▸ yes)
  · intro h
    rcases h.1 with owned | jump
    · exact hy (owned δ _ (test y fresh.1) (Heap.dom_subset_supp _ yes))
    · cases jump

private def Offers : Site.J N → Prop
  | .reg (Γ := Γ) _ _ r P _ =>
    ∀ (v : Tm sig .pure Γ (sig.esrc .alloc)) A (H : Assn (model N) (A :: Addr :: Γ)) u,
      r = .op .alloc v (.observe A H u) → ∀ γ w, w ∈ P.sat γ →
      ∀ z : N, z ∉ w.dom → ∃ a q, q ∈ H.sat ((γ, z), a)
  | _ => True

private theorem offers {j : Site.J N} (d : On (specs N) E (fun a => a ≠ .opFresh) j) : Offers N j := by
  induction d with
  | opFresh h => exact (h rfl).elim
  | op _ v e d _ =>
    rintro arg _ _ _ he γ _ ⟨_, q, _, hq, hj⟩ z hz
    cases he
    rw [Heap.join_dom hj, Finset.mem_union, not_or] at hz
    have a := Heap.join_single hz.2 ((model N).val arg γ)
    obtain ⟨x, p, _, hp, _⟩ := Coarse.has_part (toDer d) (γ := (γ, z)) ⟨_, q, rfl, hq, join_comm a⟩
    exact ⟨x, p, hp⟩
  | eqEffectReg _ _ _ _ ih _ _ | forgetReg _ _ ih | subEffectReg _ _ _ ih | narrowReg _ _ _ ih
  | thenReg _ _ _ ih => exact ih
  | conseq _ _ hp ih => exact fun _ _ _ _ h γ w hw => ih _ _ _ _ h γ w (hp γ hw)
  | or _ _ _ ih t => exact fun _ _ _ _ h γ w hw => hw.elim (ih _ _ _ _ h γ w) (t _ _ _ _ h γ w)
  | exReg _ _ ih =>
    rintro v A H u rfl γ w ⟨x, hx⟩ z hz
    obtain ⟨a, q, h⟩ := ih _ _ _ _ rfl (γ, x) w hx z hz
    refine ⟨a, q, ?_⟩
    change q ∈ H.sat ((model N).renEnv Ren.wk.lift.lift (((γ, x), z), a)) at h
    rwa [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at h
  | bot => exact fun _ _ _ _ _ _ _ h => h.elim
  | frameReg _ _ _ ih =>
    rintro _ _ _ _ h γ _ ⟨p, _, hp, _, j⟩ z hz
    rw [Heap.join_dom j, Finset.mem_union, not_or] at hz
    exact ih _ _ _ _ h γ p hp z hz.1
  | roInv _ _ _ _ _ _ ih =>
    rintro _ _ _ _ h γ _ ⟨p, _, ⟨hp, _⟩, _, j⟩ z hz
    rw [Heap.join_dom j, Finset.mem_union, not_or] at hz
    exact ih _ _ _ _ h γ p hp z hz.1
  | _ => first | exact trivial | intro _ _ _ _ h; cases h

theorem needs_fresh : ¬ On (specs N) E (fun a => a ≠ .opFresh) (ProtectedNames.trial (code N k)) := by
  intro d
  let p := code N k
  obtain ⟨x⟩ := Infinite.nonempty N
  obtain ⟨z, hz⟩ := Infinite.exists_notMem_finset ({x} : Finset N)
  let γ : (model N).env Params := (((), z), x)
  let w := Heap.single x (.num 0)
  let R := ((p.P.wk (A := Addr)).and .fresh).ex
  have hw : w ∈ R.sat γ := by
    obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
    refine ⟨b, ?_, ?_⟩
    · change w = Heap.single ((model N).val (.var .z) γ) ((model N).val (numT 0) γ)
      rw [val_numT, Model.val_var]
      rfl
    · change Disjoint (supp b) (supp γ)
      rwa [supp_name, Finset.disjoint_singleton_left]
  have t := On.exReg (𝓔 := E) (ε := Fx.nbOnly) (by decide) d
  obtain ⟨_, _, _, _, h⟩ := offers N t _ _ (footprint N k) _ rfl γ w hw z (by simpa [w] using hz)
  change Disjoint (supp z) (supp γ) at h
  rw [supp_name, Finset.disjoint_singleton_left] at h
  apply h
  simp only [γ, supp_prod, supp_name, Finset.mem_union, Finset.mem_singleton]
  exact .inl (.inr trivial)

end SSA.BasePreservation.ObservedBlock.Example.Proofs
