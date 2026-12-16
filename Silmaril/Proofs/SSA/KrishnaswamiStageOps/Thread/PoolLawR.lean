module

public import Silmaril.SSA.KrishnaswamiOpSpecs.Thread.PoolLawR.Thms
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolLawAhead.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolLawR.lean
   Revision e12336bd2bf1086fc0c25a4b0fdf748215ba19a5. See docs/ssa/ssa-v2/krishnaswami-stage-ops.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {E : Env 𝔸 W Fml X}

omit [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Waits.proof_kind {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {z : Part 𝔸 W Fml}
    {a : (thrSigF 𝔸 Fml S).Act} {κ : (thrSigF 𝔸 Fml S).R a → Tree (thrSigF 𝔸 Fml S).R X}
    (h : Waits M D σ z (Tree.node a κ)) :
    a.kind = .inr .join ∨ a.kind = .inr .acquire ∨ ∃ k, a.kind = .inl k := by
  cases h with
  | act hc _ _ =>
    cases Tree.node_act_inj hc
    exact Or.inr (Or.inr ⟨_, rfl⟩)
  | join hc _ =>
    cases Tree.node_act_inj hc
    exact Or.inl rfl
  | acquire hc _ =>
    cases Tree.node_act_inj hc
    exact Or.inr (Or.inl rfl)

omit [Nominal 𝔸 Fml] [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Waits.proof_node {D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml X} {z : Part 𝔸 W Fml}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (h : Waits M D σ z c) :
    ∃ (α : (thrSigF 𝔸 Fml S).Act) (κ : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X),
      c = Tree.node α κ := by
  cases h with
  | act hc _ _ => exact ⟨_, _, hc⟩
  | join hc _ => exact ⟨_, _, hc⟩
  | acquire hc _ => exact ⟨_, _, hc⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_not_join {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .join, a⟩ κ, p))
    (hr : ∀ Q pq, σ.th.val a ≠ some (Q, .stopped pq)) : False := by
  obtain ⟨pq, p', T', -, -, hact, -⟩ := h.join_inv hs
  obtain ⟨Q', p₀, -, hth, -, -⟩ := hact.join_inv
  exact hr Q' pq hth

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_not_acquire {σ σ₁ : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml} (h : Step M sem σ g s B N σ₁)
    (hs : σ.pool.val s = some (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p))
    (hr : ∀ R r, σ.lk.val ℓ ≠ some (R, .free r)) : False := by
  obtain ⟨r, p', T', -, -, hact, -⟩ := h.acquire_inv hs
  obtain ⟨cl, p₀, p₁, -, -, hl, -, -, -⟩ := hact.acquire_inv
  exact hr _ _ hl

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem Step.proof_not_of_waits {D : Finset 𝔸} {σ τ σ₁ : Cfg 𝔸 S W Fml X} {g z z' : Part 𝔸 W Fml}
    {s : 𝔸} {B N : Finset 𝔸} {α : (thrSigF 𝔸 Fml S).Act}
    {κ κ' : (thrSigF 𝔸 Fml S).R α → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hw : Waits M D τ z' (Tree.node α κ')) (hF : FitsAt sem σ g z) (hz : z.1 = z'.1)
    (hth : ∀ b Q pq, σ.th.val b = some (Q, .stopped pq) → ∀ Q', τ.th.val b ≠ some (Q', .running))
    (hlk : ∀ ℓ R, τ.lk.val ℓ = some (R, .held) → σ.lk.val ℓ = some (R, .held))
    (hs : σ.pool.val s = some (Tree.node α κ, p)) (h : Step M sem σ g s B N σ₁)
    (hd : Disjoint B D) : False := by
  cases hw with
  | act hc hne hno =>
    cases Tree.node_act_inj hc
    obtain ⟨e, z₀, b, w', h', he, hj, hact, -, -, -⟩ := h.base_inv hs
    obtain ⟨e₁, he₁, hj₁⟩ := Cfg.take_thr hF.prod hs
    obtain rfl := he₁.func he
    obtain rfl := join_func hj₁ hj
    exact hno B b w' (hz ▸ hact) hd
  | join hc hrun =>
    cases Tree.node_act_inj hc
    exact Step.proof_not_join h hs fun Q pq e => hth _ _ _ e _ hrun
  | acquire hc hheld =>
    cases Tree.node_act_inj hc
    exact Step.proof_not_acquire h hs fun R r e => by
      rw [hlk _ _ hheld] at e
      cases (Prod.mk.inj (Option.some.inj e)).2

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_dead_one_join {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t a : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .join, a⟩ → Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    (hr : ∀ Q pq, T.th.val a ≠ some (Q, .stopped pq))
    (hm : ∀ acc u', ¬ (sys M sem E).move
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .join, a⟩ κ, p), tk, out, rest⟩, q) acc u') :
    (sys M sem E).Dead
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .join, a⟩ κ, p), tk, out, rest⟩, q) := by
  refine ⟨fun hb => one_not_atBot hb, ?_⟩
  rintro u' (hs | ⟨acc, hm'⟩)
  · cases hs with
    | @mk _ _ σ₁ _ s B N z hF hs hd =>
      obtain rfl : s = t := one_thr_eq hs.mem_pool
      exact Step.proof_not_join hs (FMap.val_single_self _ _) hr
  · exact hm acc u' hm'

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_dead_one_acquire {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t ℓ : 𝔸}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inr .acquire, ℓ⟩ → Tree (thrSigF 𝔸 Fml S).R X}
    {p : Part 𝔸 W Fml}
    {tk : FMap 𝔸 Fml} {out : FMap 𝔸 (X × Part 𝔸 W Fml)} {rest : Part 𝔸 W Fml} {q : E.Q}
    (hr : ∀ R r, T.lk.val ℓ ≠ some (R, .free r))
    (hm : ∀ acc u', ¬ (sys M sem E).move
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p), tk, out, rest⟩, q) acc u') :
    (sys M sem E).Dead
      (D, ⟨T, FMap.single t (Tree.node ⟨.inr .acquire, ℓ⟩ κ, p), tk, out, rest⟩, q) := by
  refine ⟨fun hb => one_not_atBot hb, ?_⟩
  rintro u' (hs | ⟨acc, hm'⟩)
  · cases hs with
    | @mk _ _ σ₁ _ s B N z hF hs hd =>
      obtain rfl : s = t := one_thr_eq hs.mem_pool
      exact Step.proof_not_acquire hs (FMap.val_single_self _ _) hr
  · exact hm acc u' hm'

variable [MulAction (FinPerm 𝔸) E.Q]

theorem proof_stuck_of_isim_ren (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {R : ℕ → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q → Prop}
    (h : (sys M sem E).ISim (sys M sem E) R) {D : Finset 𝔸}
    (hq : ∀ n u v, R n u v → ∃ π : FinPerm 𝔸, (∀ a ∈ D, π a = a) ∧ v.2.2 = π • u.2.2)
    (hdead : ∀ n u v, R n u v → Sound M sem E u → Sound M sem E v →
      Known E u.1 u.2.1 u.2.2 → Known E v.1 v.2.1 v.2.2 → u.2.1.pool.dom ≠ ∅ →
      (sys M sem E).Dead u →
      ∃ v', (sys M sem E).SReach v v' ∧ v'.2.1.pool.dom ≠ ∅ ∧ (sys M sem E).Dead v')
    {n : ℕ} {σ σ' : Cfg 𝔸 S W Fml X} {q : E.Q} (hR : R n (D, σ, q) (D, σ', q))
    (hK : Known E D σ q) (hK' : Known E D σ' q) (hG : Sound M sem E (D, σ, q))
    (hG' : Sound M sem E (D, σ', q)) :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' := by
  rintro q' ⟨D₁, σ₁, hr, hne, hd⟩
  obtain ⟨v, m, hv, hR'⟩ := h.reach hR hr
  obtain ⟨⟨D₂, σ₂, q₂⟩, hs, hne₂, hd₂⟩ := hdead m _ v hR' (hG.reach hr) (hG'.reach hv)
    (Known.reach hW hr hK) (Known.reach hW hv hK') hne hd
  obtain ⟨π, hπ, e⟩ := hq _ _ _ hR'
  obtain rfl : q₂ = π • q' := (sreach_env hs).trans e
  exact StuckAt.rename hW hE hsem hK' hπ ⟨D₂, σ₂, hv.trans hs.reach, hne₂, hd₂⟩

theorem proof_stuck_of_sreach_le (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D D₂ : Finset 𝔸} {σ σ' σ₂ : Cfg 𝔸 S W Fml X} {q : E.Q} (hK : Known E D σ q)
    (hK' : Known E D σ' q) (hD : D ⊆ D₂)
    (hr : (sys M sem E).SReach (D, σ', q) (D₂, σ₂, q))
    (hle : ∀ q', StuckAt M sem E D₂ σ q q' → StuckAt M sem E D₂ σ₂ q q') :
    ∀ q', StuckAt M sem E D σ q q' → StuckAt M sem E D σ' q q' := by
  rintro q' ⟨D₁, σ₁, hr₁, hne, hd⟩
  have hR₀ : MoreRel E D D₂ (D, σ, q) (D₂, σ, q) := by
    refine ⟨Finset.Subset.refl _, hK, 1, fun _ _ => rfl, ?_⟩
    show (D₂, σ, q) = (D.map (1 : FinPerm 𝔸).toEmbedding ∪ D₂, (1 : FinPerm 𝔸) • σ,
      (1 : FinPerm 𝔸) • q)
    rw [FinPerm.map_eq_of_fixes fun _ _ => rfl, one_smul, one_smul, Finset.union_eq_right.2 hD]
  obtain ⟨v', hr', -, -, π, hπ, rfl⟩ := (more_sim (M := M) hW hE hsem hK.env D₂).reach hR₀ hr₁
  have hd' := dead_names hW hE hsem (Known.reach hW hr' (hK.mono hD))
    (dead_smul hE hsem hK.env hπ hd)
  have hne' : (π • σ₁).pool.dom ≠ ∅ := by
    rw [Cfg.smul_pool, FMap.smul_dom]
    exact fun e => hne (Finset.map_eq_empty.1 e)
  obtain ⟨D₃, σ₃, hr₃, hne₃, hd₃⟩ := hle (π • q') ⟨_, _, hr', hne', hd'⟩
  exact StuckAt.rename hW hE hsem hK' hπ ⟨D₃, σ₃, hr.reach.trans hr₃, hne₃, hd₃⟩

end Pool

end SSA
