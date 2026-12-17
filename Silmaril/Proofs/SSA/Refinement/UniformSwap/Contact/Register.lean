module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Round
public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Transfer

/-!
# A named observer that can restart using previously received names

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs
open UniformSwap.Proofs

/-- Local convention, with no instance on ordinary finite sets outside this scope. -/
scoped instance registers : MulAction (FinPerm 𝔸) (Finset 𝔸) where
  smul π V := V.map π.toEmbedding
  one_smul _ := FinPerm.map_eq_of_fixes fun _ _ => rfl
  mul_smul := map_mul_perm

theorem reg_sub {V : Finset 𝔸} (hs : Supports (↑D : Set 𝔸) V) : V ⊆ D := by
  intro i hi
  by_contra hn
  obtain ⟨j, hj⟩ := Infinite.exists_notMem_finset (D ∪ V)
  have e : V.map (FinPerm.swap i j).toEmbedding = V := hs (FinPerm.swap i j) fun k hk =>
    FinPerm.swap_apply_of_ne_of_ne (fun eq => hn (eq ▸ hk))
      (fun eq => hj (Finset.mem_union_left _ (eq ▸ hk)))
  exact hj (Finset.mem_union_right _ (e ▸ Finset.mem_map.mpr ⟨i, hi, FinPerm.swap_apply_left _ _⟩))

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem reg_sup {V : Finset 𝔸} (hs : V ⊆ D) : Supports (↑D : Set 𝔸) V :=
  fun _ hπ => FinPerm.map_eq_of_fixes fun i hi => hπ i (hs hi)

theorem perm_receipt (π : FinPerm 𝔸) (l : MvLbl 𝔸 W Fml Y) :
    receipt (π • l) = (receipt l).map π.toEmbedding := by
  cases l with
  | quiet => simp [receipt]
  | cont => simp [receipt]
  | node l => cases l <;> simp [receipt, Pool.Lbl.given, supp_smul]

theorem receipt_sub (l : MvLbl 𝔸 W Fml Y) : receipt l ⊆ l.given := by
  cases l <;> simp [receipt, MvLbl.given]

@[expose] def cache (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (E : Env 𝔸 W Fml Y) (J : Set (A × Part 𝔸 W Fml))
    (c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)) (τ : A → A') : Env 𝔸 W Fml (Y ⊕ A') where
  Q := Finset 𝔸 × (Peer S E × Bool)
  part x := x.2.1.2.1
  move x B N l i y := (E.loopCD16 M sem (Allowed J x.1 τ) c τ fun _ => False).move x.2 B N l i y.2 ∧
    y.1 = x.1 ∪ B ∪ receipt l

noncomputable instance cacheAction : MulAction (FinPerm 𝔸) (cache M sem E J c τ).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Finset 𝔸 × (E.loop M sem c fun _ => False).Q))

variable (H : RunSquare M sem J J' sd c c' τ)
  (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

include H in
private theorem goes_map {V : Finset 𝔸} (π : FinPerm 𝔸) (fix : ∀ i ∈ sd, π i = i)
    {z : Y ⊕ A'} {r u} (h : GoesD16 (Allowed J V τ) c τ z r u) :
    GoesD16 (Allowed J (V.map π.toEmbedding) τ) c τ (π • z) (π • r) (π • u) := by
  cases z with
  | inl y =>
    change u = Tree.ret y at h
    rw [Sum.smul_inl, h, Tree.smul_ret]
    rfl
  | inr y =>
    obtain ⟨x, rfl, ⟨mem, names⟩, rfl⟩ := h
    have eq := (H.hτs π fix x).symm
    rw [Sum.smul_inr]
    refine ⟨π • x, eq, ⟨H.stable π fix x r mem, ?_⟩, H.hcs.dagger π fix x⟩
    rw [eq, supp_smul, supp_smul, supp_smul, ← Finset.map_union, ← Finset.map_union]
    exact Finset.map_subset_map.mpr names

include H hB in
private theorem named_at (V : Finset 𝔸) :
    (E.loopCD16 M sem (Allowed J V τ) c τ fun _ => False).Named (D ∪ V) := by
  have base := hB.base.trans (Finset.subset_union_left (s₂ := V))
  apply Env.Named.gate _ (fun _ _ _ h => h)
  apply (hB.known.env.mono (hB.sub.trans Finset.subset_union_left)).guess
    H.hW H.hM H.hE H.hI H.hsem _ _ (fun _ _ _ h => h)
  · intro π fix z r u h
    have ok := goes_map H π (fun i hi => fix i (base hi)) h
    rwa [FinPerm.map_eq_of_fixes (fun i hi => fix i (Finset.mem_union_right _ hi))] at ok
  · rintro (y | b) r u h s hs hz hr
    · change u = Tree.ret y at h
      subst u
      exact supports_ret_selfD16 fun π hπ => Sum.inl.inj ((supports_iff_supp.mpr hz) π hπ)
    · obtain ⟨x, rfl, ⟨_, names⟩, rfl⟩ := h
      have hy := supp_subset (x := τ x) fun π hπ => Sum.inr.inj ((supports_iff_supp.mpr hz) π hπ)
      exact H.hcs.dagger.apply_of (base.trans hs) (supports_iff_supp.mpr
        (names.trans (Finset.union_subset (Finset.union_subset (Finset.subset_union_right.trans hs) hy) hr)))

include H hB in
theorem named_cache : (cache M sem E J c τ).Named D where
  part _ _ _ := rfl
  move π fix s B N l bit s' hm := by
    obtain ⟨⟨m, flag, gate⟩, update⟩ := hm
    refine ⟨⟨?_, flag, ?_⟩, ?_⟩
    · have en := hB.known.env.mono hB.sub
      rcases m with ⟨hr, hacc⟩ | ⟨l₀, hl, hb⟩
      · refine Or.inl ⟨?_, hacc⟩
        -- Vary the allowed guesses with the image of the register.
        obtain ⟨V, x, fl⟩ := s
        obtain ⟨V', x', fl'⟩ := s'
        cases hr with
        | thr hl hb => exact GsThr.thr (hl.smul_noRes π) (hb.smul H.hE H.hsem en fix)
        | @resume σ₂ g g' q t z r o u hp ho hu prod =>
          have pg := Cfg.prod_smul π prod
          rw [← Cfg.slots_smul, Cfg.smul_putTok, Cfg.smul_setThr, ← en.part π fix] at pg
          have h : GsThr M sem E (GoesD16 (Allowed J (V.map π.toEmbedding) τ) c τ)
              (π • σ₂, π • g, π • q) ∅ ∅ (.cont (π t) (π • z) (π • r) (π • o))
              ((((π • σ₂).setThr (π t) (π • u) (π • r)).putTok (π t) (π • o)), π • g', π • q) :=
            .resume (fun h => hp (FMap.mem_smul_dom.mp h)) (fun h => ho (FMap.mem_smul_dom.mp h))
              (goes_map H π (fun i hi => fix i (hB.base hi)) hu) pg
          rw [← Cfg.smul_setThr, ← Cfg.smul_putTok] at h
          exact h
      · exact Or.inr ⟨π • l₀, hl.smul_noRes π, hb.smul H.hsem en fix⟩
    · intro i x r o eq
      have e := congrArg (π⁻¹ • ·) eq
      rw [inv_smul_smul, MvLbl.smul_cont, Sum.smul_inr] at e
      exact gate _ _ _ _ e
    · change s'.1.map π.toEmbedding = s.1.map π.toEmbedding ∪ _ ∪ _
      rw [update, perm_receipt, Finset.map_union, Finset.map_union]
  known s _ _ _ _ _ h := (named_at H hB s.1).known _ _ _ _ _ _ h.1
  fresh s _ _ _ _ _ h := (named_at H hB s.1).fresh _ _ _ _ _ _ h.1
  made V s B N l bit s' hd sup h := by
    have sub := reg_sub (V := s.1) fun π hπ => congrArg Prod.fst (sup π hπ)
    obtain ⟨hstate, hl⟩ := (named_at H hB s.1).made V _ B N l bit _ (Finset.union_subset hd sub)
      (fun π hπ => congrArg Prod.snd (sup π hπ)) h.1
    have new : s'.1 ⊆ V ∪ B ∪ l.given := by
      rw [h.2]
      exact Finset.union_subset_union (Finset.union_subset_union_left sub) (receipt_sub l)
    exact ⟨fun π hπ => Prod.ext (reg_sup new π hπ) (hstate π hπ), hl⟩

instance recordAction : MulAction (FinPerm 𝔸) (record E).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Finset 𝔸 × E.Q))

theorem named_record (en : E.Named D) : (record E).Named D where
  part π fix s := en.part π fix s.2
  move π fix _ _ _ _ _ _ h := by
    refine ⟨en.move π fix _ _ _ _ _ _ h.1, ?_⟩
    change Finset.map π.toEmbedding _ = Finset.map π.toEmbedding _ ∪ _ ∪ _
    rw [h.2, perm_receipt, Finset.map_union, Finset.map_union]
  known _ _ _ _ _ _ h := en.known _ _ _ _ _ _ h.1
  fresh _ _ _ _ _ _ h := en.fresh _ _ _ _ _ _ h.1
  made V s B N l bit s' hd sup h := by
    have sub := reg_sub (V := s.1) fun π hπ => congrArg Prod.fst (sup π hπ)
    obtain ⟨hstate, hl⟩ := en.made V _ B N l bit _ hd (fun π hπ => congrArg Prod.snd (sup π hπ)) h.1
    have new : s'.1 ⊆ V ∪ B ∪ l.given := by
      rw [h.2]
      exact Finset.union_subset_union (Finset.union_subset_union_left sub) (receipt_sub l)
    exact ⟨fun π hπ => Prod.ext (reg_sup new π hπ) (hstate π hπ), hl⟩

end Proofs
end SSA.Pool.UniformSwap.Contact
