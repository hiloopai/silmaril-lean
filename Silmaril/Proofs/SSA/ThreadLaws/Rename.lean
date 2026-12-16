module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLaw.Thms

/-! Indexed simulations modulo permutations, with exact observations of SSA pools. -/

@[expose] public section

namespace SSA.Pool.ThreadLaws

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig} {W : Type}
  [NomSepAlg 𝔸 W] {Fml : Type} [Nominal 𝔸 Fml] {X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]
  {D : Finset 𝔸} {σ τ : Cfg 𝔸 S W Fml X} {t a : 𝔸} {q : E.Q}

local notation "Thread" => Tree (ActSig.R (thrSigF 𝔸 Fml S)) X
local notation "Resource" => Part 𝔸 W Fml
local notation "State" => Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q

abbrev Fix (D : Finset 𝔸) (π : FinPerm 𝔸) : Prop := ∀ a ∈ D, π a = a

theorem state_fixed {u : State} (hk : Known E u.1 u.2.1 u.2.2)
    {π : FinPerm 𝔸} (hπ : Fix u.1 π) : stSmul π u = u := by
  rw [stSmul, FinPerm.map_eq_of_fixes hπ, hk.pool π hπ, hk.state π hπ]

omit [Infinite 𝔸] in
theorem state_one (u : State) : stSmul (1 : FinPerm 𝔸) u = u := by
  rw [stSmul, FinPerm.map_eq_of_fixes (fun _ _ => rfl), one_smul, one_smul]

omit [Infinite 𝔸] in
theorem state_mul (π ρ : FinPerm 𝔸) (u : State) :
    stSmul (ρ * π) u = stSmul ρ (stSmul π u) := by
  simp only [stSmul, mul_smul, Finset.map_map]
  rfl

/-- Rename an allocation away from a name already reserved in the matching run. -/
theorem avoid (u' : State) (ha : a ∉ D) :
    ∃ π : FinPerm 𝔸, Fix D π ∧ a ∉ (stSmul π u').1 := by
  obtain ⟨b, hb⟩ := Infinite.exists_notMem_finset (D ∪ u'.1)
  refine ⟨FinPerm.swap a b, fun x hx => FinPerm.swap_apply_of_ne_of_ne (fun e => ha (e ▸ hx))
    (fun e => hb (Finset.mem_union_left _ (e ▸ hx))), ?_⟩
  simpa only [stSmul, FinPerm.mem_map, FinPerm.swap_inv, FinPerm.swap_apply_left] using (fun h => hb (Finset.mem_union_right _ h))

variable (hE : M.Equivariant)
  (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))

/-- Close a simulation relation under renaming the observed run outside the initial support. -/
def Ren (G : Finset 𝔸) (R : ℕ → State → State → Prop) (n : ℕ) (u v : State) : Prop :=
  ∃ π : FinPerm 𝔸, Fix G π ∧ G ⊆ (stSmul π u).1 ∧ R n (stSmul π u) v

omit [Infinite 𝔸] in
theorem ren_refl {R : ℕ → State → State → Prop} {n : ℕ} {u v : State} (hr : R n u v)
    (hd : D ⊆ u.1) : Ren D R n u v := by
  refine ⟨1, fun _ _ => rfl, ?_⟩
  rw [state_one]
  exact ⟨hd, hr⟩

omit [Infinite 𝔸] in
theorem ren_trans {R : ℕ → State → State → Prop} {n : ℕ} {u v : State}
    {G : Finset 𝔸} {π : FinPerm 𝔸} (hp : Fix G π) (hD : G ⊆ D)
    (hr : Ren D R n (stSmul π u) v) : Ren G R n u v := by
  obtain ⟨ρ, he, hD', hr⟩ := hr
  refine ⟨ρ * π, fun x hx => ?_, ?_⟩
  · change ρ (π x) = x
    rw [hp x hx, he x (hD hx)]
  · rw [state_mul]
    exact ⟨hD.trans hD', hr⟩

local notation "U" => sys M sem E

include hE hsem in
theorem ren_isim {R : ℕ → State → State → Prop} (hN : E.Named D)
    (hs : ∀ n u v u', R n u v → (U).step u u' →
      (∃ m v₁ v', (U).step v v₁ ∧ (U).SReach v₁ v' ∧ Ren u.1 R m u' v') ∨
      (∃ m, m < n ∧ Ren u.1 R m u' v))
    (hm : ∀ n u v b u', R n u v → (U).move u b u' →
      ∃ m v', (U).move v b v' ∧ Ren u.1 R m u' v')
    (hb : ∀ n u v, R n u v → (U).bot u → ∃ v', (U).SReach v v' ∧ (U).bot v') :
    (U).ISim U (Ren D R) := by
  constructor
  · rintro n u v u' ⟨π, hp, hD, hr⟩ hh
    obtain ⟨_, hx, rfl⟩ := (sys_smul hE hsem hN hp).step _ _ _ rfl hh
    rcases hs _ _ _ _ hr hx with ⟨m, v₁, v', he, he', hr⟩ | ⟨m, he, hr⟩
    · exact .inl ⟨m, v₁, v', he, he', ren_trans hp hD hr⟩
    · exact .inr ⟨m, he, ren_trans hp hD hr⟩
  · rintro n u v b u' ⟨π, hp, hD, hr⟩ hh
    obtain ⟨b', _, hx, he, rfl⟩ := (sys_smul hE hsem hN hp).move _ _ _ _ rfl hh
    obtain ⟨m, v', hv, hr⟩ := hm _ _ _ _ _ hr hx
    exact ⟨m, b', v', hv, he, ren_trans hp hD hr⟩
  · rintro n u v ⟨π, hp, _, hr⟩ hh
    exact hb _ _ _ hr ((sys_smul hE hsem hN hp).bot _ _ rfl hh)

include hE hsem in
theorem poolLe_ren {R : ℕ → State → State → Prop}
    (hs : (U).ISim U (Ren D R))
    (he : ∀ n u v, R n u v → v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1))
    {n : ℕ} (hr : R n (D, σ, q) (D, τ, q)) (hk : Known E D τ q) :
    PoolLe M sem E D σ τ q := by
  have h := ren_refl hr (Finset.Subset.refl D)
  constructor
  · rintro ξ q' ⟨hem, _, hh⟩
    obtain ⟨⟨D₁, ξ', q₁⟩, _, hu, π, hp, _, hv⟩ := hs.reach h hh
    obtain ⟨hq, hf⟩ := he _ _ _ hv
    have hem' : (π • ξ).pool.dom = ∅ := by simp [hem]
    have eq : ξ' = π • ξ := hf hem'
    change q₁ = π • q' at hq
    rw [eq, hq] at hu
    exact Ends.rename hE hsem hk hp ⟨hem', _, hu⟩
  · rintro q' ⟨_, _, hh⟩
    obtain ⟨⟨D₁, ξ, q₁⟩, _, hu, π, hp, _, hv⟩ := hs.reach h hh
    have heq : q₁ = π • q' := (he _ _ _ hv).1
    rw [heq] at hu
    exact Covers.rename hE hsem hk hp ⟨_, _, hu⟩
  · rintro q' ⟨_, _, hh, hd⟩
    obtain ⟨⟨D₁, ξ, q₁⟩, _, hu, hv⟩ := hs.reach h hh
    have hd' := hs.div hv hd
    obtain ⟨π, hp, _, hv⟩ := hv
    have heq : q₁ = π • q' := (he _ _ _ hv).1
    rw [heq] at hu hd'
    exact DivAt.rename hE hsem hk hp ⟨_, _, hu, hd'⟩
  · exact hs.inf h

end SSA.Pool.ThreadLaws
