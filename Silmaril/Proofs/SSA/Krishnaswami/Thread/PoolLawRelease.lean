module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawRelease.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawRelease.lean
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

variable {E : Env 𝔸 W Fml X} {t ℓ : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_ar_isim : (sys M sem E).ISim (sys M sem E) (ARRel (S := S) sem E t ℓ r p) where
  step n u v u' hR hstep := by
    cases hR with
    | @start D D' T tk out rest q hD =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨rℓ, p₁, T', rfl, rfl, hact, rfl⟩ := hs.acquire_inv (FMap.val_single_self _ _)
        obtain ⟨Rf, hH, hl, rfl⟩ := Held.of_acquire hact hF.good
        refine Or.inr ⟨1, by decide, ?_⟩
        rw [one_setThr]
        have key := ARRel.mid (E := E) (S := S) (t := s) (r := r) (tk := tk) (out := out) (rest := rest)
          (q := q) (T := T.lkIns ℓ (Rf, .held)) (D := D ∪ supp rℓ ∪ supp z.1) (D' := D')
          (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (FMap.val_insert_self _ _ _) hH
        rwa [Tbl.lkIns_lkIns, Tbl.lkIns_self hl] at key
    | @mid D D' T tk out rest q Rf rℓ p₁ hD hT hH =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨pR, p', T', rfl, rfl, hact, rfl⟩ := hs.release_inv (FMap.val_single_self _ _)
        obtain ⟨cl, p₀, pm, hh, hj, hl, hpR, hj₀, hj', eT⟩ := hact.release_inv
        obtain ⟨hfml, -⟩ := Prod.mk.inj (Option.some.inj (hl.symm.trans hT))
        -- the part that the `release` leaves is the part that the `acquire` took
        have hP : Precise sem Rf := hF.good.precise ℓ _ hT
        obtain rfl : pR = rℓ := hP p₁ pR rℓ (hfml ▸ hpR) (by
            obtain ⟨_, _, _, _, _, _, hr, _, _⟩ := id hH
            exact hr)
          ((Sub.of_join_left hj₀).trans (Sub.of_join_left hj)) hH.sub
        rw [hfml] at eT
        subst eT
        -- the two pools after it fit with the same whole: the parts of the thread are the same
        obtain ⟨z₁, hz₁, e₁⟩ := TAct.fitsAt_thr_lk hact trivial hF (FMap.val_single_self _ _) r
        rw [one_setThr] at hz₁
        obtain ⟨z₂, hz₂, e₂⟩ := hH.fitsAt hT hF r
        obtain rfl : z₂ = z₁ := hz₁.whole_eq hz₂ rfl (e₂.1.trans e₁.1.symm)
          (e₂.2.trans e₁.2.symm)
        obtain rfl : p' = p := hz₂.one_part_eq hz₁
        refine Or.inr ⟨0, by decide, ?_⟩
        rw [one_setThr]
        exact ARRel.done (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          rfl
    | @done u v h1 h2 =>
      obtain ⟨v', hv', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u v u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, v', v', hv', Relation.ReflTransGen.refl, ARRel.done hR'.1 hR'.2⟩
  move n u v acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, -, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True) (c' := r) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ r p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨2, acc, _, hmv, id, ARRel.start hsub⟩
    | @mid D D' T tk out rest q Rf rℓ p₁ hD hT hH =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, -, hsub, hT₁, hmv⟩ := EMove.held (c' := r) hH hD hT hmove
      exact ⟨1, acc, _, hmv, id, ARRel.mid hsub hT₁ hH⟩
    | @done u v h1 h2 =>
      obtain ⟨b', v', hv', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u v acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', v', hv', hb, ARRel.done hR'.1 hR'.2⟩
  bot n u v hR hb := by
    cases hR with
    | start hD => exact (one_not_atBot hb).elim
    | mid hD hT hH => exact (one_not_atBot hb).elim
    | @done u v h1 h2 =>
      refine ⟨v, Relation.ReflTransGen.refl, ?_⟩
      show v.2.1.AtBot
      rw [h2]
      exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem ARRel.proof_same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : ARRel sem E t ℓ r p n u v) : v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | start hD => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | mid hD hT hH => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem LeS.proof_acquire_release {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D r p) :
    LeS M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p :=
  ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o _ _ _ _ =>
    PoolLe.of_isim proof_ar_isim (fun _ _ _ h => h.proof_same)
      (ARRel.start (sem := sem) (E := E) (t := t) (ℓ := ℓ) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))⟩

theorem proof_free_of_full {T : Tbl 𝔸 W Fml} {z x p₀ p : Part 𝔸 W Fml} {R : Fml}
    (hA : T.Agree z) (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p) (hx : Join p x z) :
    ∃ rℓ, T.lk.val ℓ = some (R, .free rℓ) := by
  have hsub : Sub (cell W ℓ (LCell.full false R)) z :=
    (Sub.of_join_right hfull).trans (Sub.of_join_left hx)
  obtain ⟨cz, e, hc⟩ := cell_sub hsub
  have hcz : cz = LCell.full false R := by
    rcases hc with rfl | ⟨c₀, -, -, h3, -, -⟩
    · rfl
    · have := cz.le
      have := c₀.pos
      rw [LCell.full_q] at h3
      linarith
  subst hcz
  have hc := hA.cells ℓ
  rw [e] at hc
  cases hT : T.lk.val ℓ with
  | none => rw [hT] at hc; cases hc
  | some e' =>
    rw [hT] at hc
    obtain ⟨R', l⟩ := e'
    have h2 : LCell.full false R = LCell.full l.isHeld R' := Option.some.inj hc
    obtain rfl : R = R' := congrArg LCell.fml h2
    cases l with
    | free rℓ => exact ⟨rℓ, rfl⟩
    | held => cases congrArg LCell.held h2

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_ar_sreach {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {o : Option Fml} {q : E.Q} {R : Fml}
    {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hF : Fits sem (Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o) (E.part q)) :
    ∃ D₂, D ⊆ D₂ ∧ (sys M sem E).SReach
      (D, Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o, q) (D₂, Cfg.one T t r p o, q) := by
  obtain ⟨z, hF⟩ := hF
  have ht : (Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o : Cfg 𝔸 S W Fml X).pool.val t =
      some (acquireN ℓ (releaseN ℓ r), p) := FMap.val_single_self _ _
  obtain ⟨Er, -, hpE⟩ := Cfg.take_thr hF.prod ht
  obtain ⟨rℓ, hl⟩ := proof_free_of_full hF.agree hfull hpE
  obtain ⟨-, y₁, p₁, -, -, hact⟩ := hF.acquire ht rfl hfull hl
  obtain ⟨Rf, hH, hl', eT⟩ := Held.of_acquire hact hF.good
  have hstep1 := Step.acquire (M := M) (g := E.part q) ht hact
  have e1 := EStep.mk (D := D) hF hstep1 (Finset.disjoint_empty_left _)
  obtain ⟨z₁, hF₁⟩ := hstep1.fits ⟨z, hF⟩
  rw [eT, show (Cfg.one T t (acquireN ℓ (releaseN ℓ r)) p o : Cfg 𝔸 S W Fml X) =
    ⟨T, FMap.single t (acquireN ℓ (releaseN ℓ r), p), tokOne t o, FMap.empty, emp⟩ from rfl,
    one_setThr] at hF₁ e1
  have hstep2 := Step.release (M := M) (g := E.part q)
    (σ := (⟨T.lkIns ℓ (Rf, .held), FMap.single t (releaseN ℓ r, p₁), tokOne t o, FMap.empty,
      emp⟩ :
      Cfg 𝔸 S W Fml X)) (FMap.val_single_self _ _)
    (hH.release (FMap.val_insert_self _ _ _))
  have e2 := EStep.mk (D := D ∪ supp rℓ ∪ supp z.1) hF₁ hstep2 (Finset.disjoint_empty_left _)
  have hl'' : T.lk.val ℓ = some (Rf, .free rℓ) := hl'
  rw [one_setThr, Tbl.lkIns_lkIns, Tbl.lkIns_self hl''] at e2
  exact ⟨_, Finset.subset_union_left.trans (Finset.subset_union_left.trans
    (Finset.subset_union_left.trans Finset.subset_union_left)),
    (Relation.ReflTransGen.single e1).tail e2⟩

theorem EquivS.proof_acquire_release (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {R : Fml} {p₀ : Part 𝔸 W Fml}
    (hfull : Join p₀ (cell W ℓ (LCell.full false R)) p)
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN ℓ (releaseN ℓ r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D r p) :
    EquivS M sem Sp D (acquireN ℓ (releaseN ℓ r)) r p := by
  refine ⟨LeS.proof_acquire_release hs hs',
    ⟨hs', hs, showsLeS_iff.2 fun E _ D₁ q t T o hD hSt hSp hF => ?_⟩⟩
  obtain ⟨D₂, hD₂, hr⟩ := proof_ar_sreach (D := D₁) hfull (fits_one_iff.1 hF)
  exact PoolLe.of_sreach hW hE hsem
    (hSt.known (hs'.supports.mono (Finset.coe_subset.2 hD)))
    (hSt.known (hs.supports.mono (Finset.coe_subset.2 hD))) hD₂ hr

end Pool

end SSA
