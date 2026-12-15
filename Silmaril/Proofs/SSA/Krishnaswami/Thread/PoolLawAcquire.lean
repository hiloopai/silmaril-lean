module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLawAcquire.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLawAcquire.lean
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

theorem AcqThen.proof_of_safeD {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸} {m ℓ : 𝔸}
    {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
    (hs : M.SafeD sem Q Sp D (acquireN m (acquireN ℓ r)) p) : AcqThen sem m ℓ p := by
  obtain ⟨cm, x₀, hh, hj, hall⟩ := hs.unfold.acquire m _ rfl
  refine ⟨cm, x₀, hh, hj, fun pR hpR y₁ y hy₁ hy => ?_⟩
  obtain ⟨cl, p₀, hh', hj', -⟩ := (hall pR hpR y₁ y hy₁ hy).unfold.acquire ℓ _ rfl
  exact ⟨cl, p₀, hh', hj'⟩

variable {E : Env 𝔸 W Fml X} {t ℓ m : 𝔸} {r : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_aa_isim (hA : AcqThen sem m ℓ p) :
    (sys M sem E).ISim (sys M sem E) (AARel (S := S) sem E t ℓ m r p) where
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
        have key := AARel.mid (E := E) (S := S) (t := s) (m := m) (r := r) (tk := tk) (out := out)
          (rest := rest) (q := q) (T := T.lkIns ℓ (Rf, .held)) (D := D ∪ supp rℓ ∪ supp z.1)
          (D' := D') (hD.trans (Finset.subset_union_left.trans Finset.subset_union_left))
          (Finset.subset_union_right.trans Finset.subset_union_left)
          (FMap.val_insert_self _ _ _) hH
        rwa [Tbl.lkIns_lkIns, Tbl.lkIns_self hl] at key
    | @mid D D' T tk out rest q Rf rℓ p₁ hD hrD hT hH =>
      cases hstep with
      | @mk _ _ σ₁ _ s B N z hF hs hd =>
        obtain rfl : s = t := one_thr_eq hs.mem_pool
        obtain ⟨rm, p₂, T', rfl, rfl, hact, rfl⟩ := hs.acquire_inv (FMap.val_single_self _ _)
        obtain ⟨cmL, -, -, -, -, hlm, -, -, eT⟩ := hact.acquire_inv
        have hne : m ≠ ℓ := by
          rintro rfl
          rw [hT] at hlm
          cases (Prod.mk.inj (Option.some.inj hlm)).2
        -- the whole of the left after its step
        obtain ⟨zL, hzL, eL⟩ := TAct.fitsAt_thr_lk hact trivial hF (FMap.val_single_self _ _) r
        rw [one_setThr] at hzL
        -- the right acquires `m`
        obtain ⟨z₀, hz₀, e₀⟩ := hH.fitsAt hT hF (acquireN m (acquireN ℓ r))
        obtain ⟨cm, x₀, hh, hjm, hnext⟩ := hA
        have hlm' : (T.lkIns ℓ (Rf, .free rℓ)).lk.val m = some (cmL.fml, .free rm) :=
          (FMap.val_insert_of_ne _ hne _).trans hlm
        obtain ⟨hfm, y₁, y, hy₁, hy, hact1⟩ := hz₀.acquire (FMap.val_single_self _ _) hh hjm hlm'
        have hstep1 := Step.acquire (M := M) (g := E.part q) (FMap.val_single_self _ _) hact1
        have e1 := EStep.mk (D := D') hz₀ hstep1 (Finset.disjoint_empty_left _)
        obtain ⟨z₁, hz₁, e₁⟩ := TAct.fitsAt_thr_lk hact1 trivial hz₀ (FMap.val_single_self _ _)
          (acquireN ℓ r)
        rw [one_setThr] at hz₁ e1
        -- the right acquires `ℓ`
        have hrm : rm ∈ sem cm.fml := hfm ▸ hz₀.good.free m _ _ hlm'
        obtain ⟨cl, p₀, hh', hjℓ⟩ := hnext rm hrm y₁ y hy₁ hy
        have hlℓ : ((T.lkIns ℓ (Rf, .free rℓ)).lkIns m (cm.fml, .held)).lk.val ℓ =
            some (Rf, .free rℓ) :=
          (FMap.val_insert_of_ne _ hne.symm _).trans (FMap.val_insert_self _ _ _)
        obtain ⟨hfℓ, y₁', y', -, -, hact2⟩ := hz₁.acquire (FMap.val_single_self _ _) hh' hjℓ hlℓ
        have hstep2 := Step.acquire (M := M) (g := E.part q)
          (σ := (⟨(T.lkIns ℓ (Rf, .free rℓ)).lkIns m (cm.fml, .held),
            FMap.single s (acquireN ℓ r, y), tk, out, rest⟩ : Cfg 𝔸 S W Fml X))
          (FMap.val_single_self _ _) hact2
        have e2 := EStep.mk (D := D' ∪ supp rm ∪ supp z₀.1) hz₁ hstep2
          (Finset.disjoint_empty_left _)
        obtain ⟨z₂, hz₂, e₂⟩ := TAct.fitsAt_thr_lk hact2 trivial hz₁ (FMap.val_single_self _ _) r
        rw [one_setThr] at hz₂ e2
        -- the two tables are the same
        have hTT : ((T.lkIns ℓ (Rf, .free rℓ)).lkIns m (cm.fml, .held)).lkIns ℓ (cl.fml, .held) =
            T' := by
          rw [eT, ← hfℓ, ← hfm, Tbl.lkIns_comm hne.symm, Tbl.lkIns_lkIns,
            ← Tbl.lkIns_comm hne.symm, Tbl.lkIns_self hT]
        rw [hTT] at hz₂ e2
        -- so are the wholes, and the parts of the thread
        obtain rfl : z₂ = zL := hzL.whole_eq hz₂ rfl
          (e₂.1.trans (e₁.1.trans (e₀.1.trans eL.1.symm)))
          (e₂.2.trans (e₁.2.trans (e₀.2.trans eL.2.symm)))
        obtain rfl : y' = p₂ := hzL.one_part_eq hz₂
        refine Or.inl ⟨0, _, _, e1, Relation.ReflTransGen.single e2, ?_⟩
        rw [one_setThr]
        refine AARel.done ?_ rfl
        show D' ∪ supp rm ∪ supp z₀.1 ∪ supp rℓ ∪ supp z₁.1 ⊆ D ∪ supp rm ∪ supp z.1
        rw [e₁.1, e₀.1]
        intro a ha
        simp only [Finset.mem_union] at ha ⊢
        rcases ha with (((h | h) | h) | h) | h
        · exact Or.inl (Or.inl (hD h))
        · exact Or.inl (Or.inr h)
        · exact Or.inr h
        · exact Or.inl (Or.inl (hrD h))
        · exact Or.inr h
    | @done u v h1 h2 =>
      obtain ⟨v', hv', hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).step u v u' ⟨h1, h2⟩
        hstep
      exact Or.inl ⟨0, v', v', hv', Relation.ReflTransGen.refl, AARel.done hR'.1 hR'.2⟩
  move n u v acc u' hR hmove := by
    cases hR with
    | @start D D' T tk out rest q hD =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, -, hsub, -, hmv⟩ :=
        EMove.one_tbl (f := id) (Inv := fun _ => True) (c' := acquireN m (acquireN ℓ r)) (p' := p)
          (fun _ => rfl) (fun _ _ _ _ _ _ _ _ h => ⟨trivial, h⟩)
          (fun T tk out rest g z _ hF => ⟨z, (prel_one T t _ _ p tk out rest).fitsAt hF, rfl⟩)
          hD trivial hmove
      exact ⟨2, acc, _, hmv, id, AARel.start hsub⟩
    | @mid D D' T tk out rest q Rf rℓ p₁ hD hrD hT hH =>
      obtain ⟨D₁, D₁', T₁, tk₁, out₁, q₁, rfl, hDD, hsub, hT₁, hmv⟩ :=
        EMove.held (c' := acquireN m (acquireN ℓ r)) hH hD hT hmove
      exact ⟨1, acc, _, hmv, id, AARel.mid hsub (hrD.trans hDD) hT₁ hH⟩
    | @done u v h1 h2 =>
      obtain ⟨b', v', hv', hb, hR'⟩ := (fewer_sim (M := M) (sem := sem) (E := E)).move u v acc u'
        ⟨h1, h2⟩ hmove
      exact ⟨0, b', v', hv', hb, AARel.done hR'.1 hR'.2⟩
  bot n u v hR hb := by
    cases hR with
    | start hD => exact (one_not_atBot hb).elim
    | mid hD hrD hT hH => exact (one_not_atBot hb).elim
    | @done u v h1 h2 =>
      refine ⟨v, Relation.ReflTransGen.refl, ?_⟩
      show v.2.1.AtBot
      rw [h2]
      exact hb

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem AARel.proof_same {n : ℕ} {u v : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : AARel sem E t ℓ m r p n u v) :
    v.2.2 = u.2.2 ∧ (u.2.1.pool.dom = ∅ → v.2.1 = u.2.1) := by
  cases h with
  | start hD => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | mid hD hrD hT hH => exact ⟨rfl, fun he => absurd he (Finset.singleton_ne_empty t)⟩
  | done h1 h2 => exact ⟨by rw [h2], fun _ => by rw [h2]⟩

theorem LeS.proof_acquire_acquire {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    (hs : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN ℓ (acquireN m r)) p)
    (hs' : M.SafeD sem (fun _ => Set.univ) Sp D (acquireN m (acquireN ℓ r)) p) :
    LeS M sem Sp D (acquireN ℓ (acquireN m r)) (acquireN m (acquireN ℓ r)) p :=
  ⟨hs, hs', showsLeS_iff.2 fun E _ D₁ q t T o _ _ _ _ =>
    PoolLe.of_isim (proof_aa_isim (AcqThen.proof_of_safeD hs')) (fun _ _ _ h => h.proof_same)
      (AARel.start (sem := sem) (E := E) (t := t) (ℓ := ℓ) (m := m) (r := r) (p := p) (T := T)
        (tk := tokOne t o) (out := FMap.empty) (rest := emp) (q := q) (Finset.Subset.refl D₁))⟩

end Pool

end SSA
