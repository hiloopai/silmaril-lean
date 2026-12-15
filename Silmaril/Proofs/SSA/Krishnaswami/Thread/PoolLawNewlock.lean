module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawNewlock.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawNewlock.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {X : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {R : Fml} {r : Tree (thrSigF 𝔸 Fml S).R X}
  {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_nd_isim : (sys M sem E).ISim (sys M sem E) (NDRel (S := S) E t R r p) where
  step n u v u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨ℓ, pR, p₁, T', rfl, rfl, hact, rfl⟩ := hs.newlock_inv (FMap.val_single_self _ _)
        obtain ⟨p₀, -, hl, -, hj, hj', rfl⟩ := hact.newlock_inv
        refine Or.inr ⟨1, by decide, ?_⟩
        rw [one_setThr]
        have key := NDRel.mid (E := E) (S := S) (t := s) (r := r) (tk := tk) (out := out) (rest := rest)
          (q := q) (T := T.lkIns ℓ (R, .free pR)) (D := D ∪ {ℓ} ∪ supp z.1) (D' := D')
          (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (FMap.val_insert_self _ _ _) hj' (join_comm hj)
        rwa [Tbl.lkDel_lkIns hl] at key
    | @mid D D' T tk out rest q ℓ pR p₀ p₁ hD hT hj hjp =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨r', p', T', rfl, rfl, hact, rfl⟩ := hs.destroy_inv (FMap.val_single_self _ _)
        obtain ⟨R', p₀', hj1, hl1, hj2, rfl⟩ := hact.destroy_inv
        obtain ⟨rfl, e⟩ := Prod.mk.inj (Option.some.inj (hl1.symm.trans hT))
        obtain rfl : r' = pR := LockE.free.inj e
        obtain rfl : p₀' = p₀ := join_cancel hj1 hj
        obtain rfl : p' = p := join_func hj2 hjp
        refine Or.inr ⟨0, by decide, ?_⟩
        rw [one_setThr]
        exact NDRel.done (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          rfl
    | @done u v h1 h2 =>
      obtain ⟨v', hv', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u v u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, v', v', hv', Relation.ReflTransGen.refl, NDRel.done hR'.1 hR'.2⟩
  move n u v acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, -, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True) (c' := r) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ r p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨2, acc, _, hmv, id, NDRel.start hsub⟩
    | @mid D D' T tk out rest q ℓ pR p₀ p₁ hD hT hj hjp =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, -, hsub, hT₁, hmv⟩ :=
        EMove.one_tbl (f := fun T => T.lkDel ℓ)
          (Inv := fun T : Tbl 𝔸 W Fml => T.lk.val ℓ = some (R, .free pR)) (c' := r) (p' := p)
          (fun _ => rfl)
          (fun T g l T₁ g' x hI hx h => by
            have hne := h.lockOf_ne_of_full hj hx (by rw [hI]; exact Option.some_ne_none _)
            obtain ⟨h1, h2⟩ := h.lkSet hne none
            exact ⟨h2.trans hI, h1⟩)
          (fun T tk out rest g z hI hF => by
            obtain ⟨z', hz', ez, -⟩ := TAct.fitsAt_thr_lk
              (TAct.destroy (sem := sem) ℓ R pR hj hI hjp) trivial hF
              (FMap.val_single_self _ _) r
            rw [one_setThr] at hz'
            exact ⟨z', hz', ez⟩)
          hD hT hmove
      exact ⟨1, acc, _, hmv, id, NDRel.mid hsub hT₁ hj hjp⟩
    | @done u v h1 h2 =>
      obtain ⟨b', v', hv', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u v acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', v', hv', hb, NDRel.done hR'.1 hR'.2⟩
  bot n u v hR hb := by
    cases hR with
    | start hD => exact (one_not_atBot hb).elim
    | mid hD hT hj hjp => exact (one_not_atBot hb).elim
    | @done u v h1 h2 =>
      refine ⟨v, Relation.ReflTransGen.refl, ?_⟩
      show v.2.1.AtBot
      rw [h2]
      exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem NDRel.proof_same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : NDRel E t R r p n u v) : v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | start hD => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | mid hD hT hj hjp => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem proof_nd_sreach {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D₀ (newlockN R fun ℓ => destroyN ℓ r) p)
    {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q}
    (hF : Fits sem (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o, q) (D₂, Cfg.one T t r p o, q) := by
  obtain ⟨z, hF⟩ := hF
  obtain ⟨hP, pR, p₀, hpR, hj, -⟩ := hs.unfold.newlock R _ rfl
  obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ T.lk.dom)
  have hl : T.lk.val ℓ = none :=
    FMap.not_mem_dom_iff.1 fun h => hℓ (Finset.mem_union_right _ h)
  have hz : ℓ ∉ z.2.2.1.dom := FMap.not_mem_dom_iff.2 (by
    have hc : z.2.2.1.val ℓ = (T.lk.val ℓ).map fun e => LCell.full e.2.isHeld e.1 :=
      hF.agree.cells ℓ
    rw [hl] at hc
    exact hc)
  have ht : (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg 𝔸 S W Fml X).pool.val t =
      some (newlockN R fun ℓ => destroyN ℓ r, p) := FMap.val_single_self _ _
  obtain ⟨Er, -, hpE⟩ := Cfg.take_thr hF.prod ht
  obtain ⟨E', -, hp₀⟩ := join_assoc (join_comm hj) hpE
  obtain ⟨p₁, hj', -⟩ := join_xchg hp₀ (join_cell_of_not_mem (LCell.full false R) hz)
  have hstep1 := Step.newlock (M := M) (g := E.part q) ht
    (TAct.newlock (sem := sem) (T := T) ℓ R pR hP hl hpR hj hj')
  have e1 := EStep.mk (D := D) hF hstep1 (Finset.disjoint_singleton_left.2 fun h =>
    hℓ (Finset.mem_union_left _ h))
  obtain ⟨z₁, hF₁⟩ := hstep1.fits ⟨z, hF⟩
  rw [show (Cfg.one T t (newlockN R fun ℓ => destroyN ℓ r) p o : Cfg 𝔸 S W Fml X) =
    ⟨T, FMap.single t (newlockN R fun ℓ => destroyN ℓ r, p), tokOne t o, FMap.empty, emp⟩ from rfl,
    one_setThr] at hF₁ e1
  have hstep2 := Step.destroy (M := M) (g := E.part q)
    (σ := (⟨T.lkIns ℓ (R, .free pR), FMap.single t (destroyN ℓ r, p₁), tokOne t o, FMap.empty,
      emp⟩ :
      Cfg 𝔸 S W Fml X)) (FMap.val_single_self _ _)
    (TAct.destroy (sem := sem) ℓ R pR hj' (FMap.val_insert_self _ _ _) (join_comm hj))
  have e2 := EStep.mk (D := D ∪ {ℓ} ∪ supp z.1) hF₁ hstep2 (Finset.disjoint_empty_left _)
  rw [one_setThr, Tbl.lkDel_lkIns hl] at e2
  exact ⟨_, Finset.subset_union_left.trans (Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)),
    (Relation.ReflTransGen.single e1).tail e2⟩

theorem EquivS.proof_newlock_destroy (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (newlockN R fun ℓ => destroyN ℓ r) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D r p) :
    EquivS M sem Sp D (newlockN R fun ℓ => destroyN ℓ r) r p := by
  refine ⟨⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩,
    ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩⟩
  · exact PoolLe.of_isim proof_nd_isim (fun _ _ _ h => h.proof_same)
      (NDRel.start (E := E) (t := t) (R := R) (r := r) (p := p) (T := T) (tk := tokOne t o) (out := FMap.empty)
        (rest := emp) (q := q) (Finset.Subset.refl D₁))
  · obtain ⟨D₂, hD₂, hr⟩ := proof_nd_sreach (D := D₁) hs (fits_one_iff.1 hF)
    exact PoolLe.of_sreach hW hE hsem
      (hSt.known (hs'.supports.mono (Finset.coe_subset.2 hD)))
      (hSt.known (hs.supports.mono (Finset.coe_subset.2 hD))) hD₂ hr

end Pool

end SSA
