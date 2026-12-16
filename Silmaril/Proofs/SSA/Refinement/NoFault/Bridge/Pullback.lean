module

public import Silmaril.SSA.Refinement.NoFault.Bridge.Union.Thms

/-!
# Replacement from fault freedom of the upper pool

**Neel Krishnaswami**, *ssa-v2*, `notes/concurrent/refinement.md`
§§4.11–4.12 (O1–O2), revision `e62cbca451533ba53a47f62ce5b214cf3ce59a7f`.
See `NOTICES/KrishnaswamiSSA`. The start and transitivity arguments adapt
his P3 proofs in `SC/Thread/PoolReplace.lean` and `PoolFork.lean`.
Pulling back fault freedom along finite coverage is an independent result.
-/

public section

namespace SSA.Refinement.NoFault.BridgeProofs

universe u

open Nom SepAlg Pool Observations
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F X : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A X] {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Pool.Env A W F X} [MulAction (FinPerm A) E.Q] {q : E.Q} {f : E.Q → Prop}
  {σ σ' ρ ρ' : Cfg A S W F X} {y : Cfg A S W F X × Part A W F × E.Q}
  {D s : Finset A} {t : A} {c c' : Tree (thrSigF A F S).R X} {p : Part A W F}
  {tests : Set (Test A S W F X)} {Sp : Finset A → Set (Part A W F)}
  (hW : NomSepAlg.W1 A W) (hM : ∀ a, M.PersAct a)

include hW hM in
theorem of_covers (hk : Known E D σ q) (hj : JRel sem E (D, σ, q) (D, ρ, y))
    (hj' : JRel sem E (D, σ', q) (D, ρ', y))
    (hc : ∀ y', Covers M sem (E.beside M sem f) D ρ y y' →
      Covers M sem (E.beside M sem f) D ρ' y y')
    (unitFree : Free M sem (E.beside M sem f) (D, ρ, y))
    (upper : Free M sem E (D, σ', q)) : Free M sem E (D, σ, q) := by
  let I := fun u : Finset A × Cfg A S W F X × E.Q => Known E u.1 u.2.1 u.2.2 ∧
    ∃ v, (W3 M sem E).joined.Reach (D, ρ, y) v ∧ JRel sem E u v ∧ u.1 = v.1
  have now : ∀ u, I u → ¬ LFault M sem u.1 u.2.1 := by
    rintro u ⟨_, v, hr, j, same⟩ fault
    cases j with
    | @mk K H τ τ₁ τ₂ g q' sp _ _ _ _ =>
      obtain rfl : K = H := same
      have run := (reach_beside_iff (F := f)).mpr hr
      rcases (lFault_split sp).mp fault with own | sibling
      · exact free_iff_no_lFault.mp unitFree _ run own
      · obtain ⟨K', τ₁', matched⟩ := hc (τ₂, g, q') ⟨K, τ₁, run⟩
        obtain ⟨w, merged, j'⟩ := beside_merge hW hM f hj' matched
        cases j' with
        | mk sp' _ _ _ _ =>
          apply free_iff_no_lFault.mp upper _ merged
          apply (lFault_split sp').mpr
          exact .inr ((LocalOutcomes.lfault_iff_empty hW).mpr
            ((LocalOutcomes.lfault_iff_empty hW).mp sibling))
  refine Free.coind (I := I) ⟨hk, _, .refl _, hj, rfl⟩
    (fun u h fault => now u h (LocalOutcomes.lfault_iff.mpr fault)) ?_
  rintro u w h tr
  have nf := now u h
  obtain ⟨known, v, hr, j, eq⟩ := h
  obtain ⟨v', st, j', eq'⟩ := NoFault.split_transition hW known nf j eq tr
  exact ⟨Known.reach hW (.single tr) known, v', hr.tail st, j', eq'⟩

variable (hE : M.Equivariant) (hI : M.NoInvent)
  (hsem : ∀ (π : FinPerm A) (φ : F) (r : Part A W F), r ∈ sem φ → π • r ∈ sem (π • φ))

include hW hM hE hI hsem in
theorem free_down (dom : Domain M sem Sp s c p) (h : ShowsLeS M sem Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (upper : Free M sem E (D, σ.setThr t c' p, q)) (ho : StopOk sem Sp (σ.tok.val t)) :
    Free M sem E (D, σ, q) := by
  obtain ⟨g, side, fit, rest⟩ := replace_start ht hfit
  let β := (((σ.dropThr t).dropTok t).withTbl Tbl.nil)
  let B := E.beside M sem (fun _ => True)
  let y : B.Q := (β, g, q)
  let one := fun d : Tree (thrSigF A F S).R X => Cfg.one σ.toTbl t d p (σ.tok.val t)
  obtain ⟨tid, _, hp⟩ := Cfg.supports_thr hk.pool ht
  have hβ : Supports (↑D : Set A) β := Cfg.supports_withTbl
    (Cfg.supports_dropTok (Cfg.supports_dropThr hk.pool tid) tid) Tbl.supports_nil
  have hs : Start B D σ.toTbl t p (σ.tok.val t) y :=
    ⟨hk.env.beside hW hM hE hI hsem (fun _ _ _ _ => trivial), tid, Cfg.supports_tbl hk.pool,
      hp, fun _ hQ => (Cfg.supports_tok hk.pool hQ).2,
      supports_pair hβ (supports_pair (Cfg.supports_prod hβ
        (supports_iff_supp.mpr (hk.env.supp_part (Finset.Subset.refl _) hk.state)) side) hk.state)⟩
  have hto : t ∉ σ.out.dom :=
    Finset.disjoint_left.mp hfit.choose_spec.out (FMap.mem_dom_of_eq_some ht)
  have hj : JRel sem E (D, σ, q) (D, one c, y) :=
    .mk (Split.start ht hto) side hfit (Finset.Subset.refl _) (Cfg.ids_subset hβ)
  have hj' : JRel sem E (D, σ.setThr t c' p, q) (D, one c', y) :=
    .mk (rest c').1 side (rest c').2 (Finset.Subset.refl _) (Cfg.ids_subset hβ)
  exact of_covers hW hM hk hj hj' (h.covers B D y t _ _ hd hs ho fit)
    (dom.free B D y t _ _ hd hs ho fit) upper

include hW hM hE hI hsem in
theorem replace_upper (hf : Factors tests) (h : NoFault.Order M sem tests Sp s c c' p)
    (hd : s ⊆ D) (ht : σ.pool.val t = some (c, p))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (upper : Free M sem E (D, σ.setThr t c' p, q)) (ho : StopOk sem Sp (σ.tok.val t)) :
    Free M sem E (D, σ, q) ∧ PoolOrder M sem tests E D σ (σ.setThr t c' p) q := by
  have lower := free_down hW hM hE hI hsem h.left h.shows hd ht hk hfit upper ho
  exact ⟨lower, NoFault.Order.replace hW hM hE hI hsem hf h hd ht hk hfit lower upper ho⟩

include hW hM hE hI hsem in
theorem replace_two (hf : Factors tests)
    {Sp₁ Sp₂ : Finset A → Set (Part A W F)} {s₁ s₂ : Finset A}
    {c₁ c₁' c₂ c₂' : Tree (thrSigF A F S).R X} {p₁ p₂ : Part A W F}
    (h₁ : NoFault.Order M sem tests Sp₁ s₁ c₁ c₁' p₁) (h₂ : NoFault.Order M sem tests Sp₂ s₂ c₂ c₂' p₂)
    (hs₁ : s₁ ⊆ D) (hs₂ : s₂ ⊆ D) {t₁ t₂ : A} (hne : t₂ ≠ t₁)
    (ht₁ : σ.pool.val t₁ = some (c₁, p₁)) (ht₂ : σ.pool.val t₂ = some (c₂, p₂))
    (hk : Known E D σ q) (hfit : Fits sem σ (E.part q))
    (upper : Free M sem E (D, (σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂, q))
    (ho₁ : StopOk sem Sp₁ (σ.tok.val t₁)) (ho₂ : StopOk sem Sp₂ (σ.tok.val t₂)) :
    Free M sem E (D, σ, q) ∧ Free M sem E (D, σ.setThr t₁ c₁' p₁, q) ∧
      PoolOrder M sem tests E D σ ((σ.setThr t₁ c₁' p₁).setThr t₂ c₂' p₂) q := by
  have ht₂' : (σ.setThr t₁ c₁' p₁).pool.val t₂ = some (c₂, p₂) :=
    (FMap.val_insert_of_ne _ hne _).trans ht₂
  obtain ⟨_, _, _, hfit'⟩ := replace_start ht₁ hfit
  obtain ⟨mid, second⟩ := replace_upper hW hM hE hI hsem hf h₂ hs₂ ht₂'
    (hk.setThr ht₁ (h₁.right.supports.mono hs₁)) (hfit' c₁').2 upper ho₂
  obtain ⟨low, first⟩ := replace_upper hW hM hE hI hsem hf h₁ hs₁ ht₁ hk hfit mid ho₁
  exact ⟨low, mid, first.base.trans second.base, fun P hP q' h =>
    second.extra P hP q' (first.extra P hP q' h)⟩

end SSA.Refinement.NoFault.BridgeProofs
