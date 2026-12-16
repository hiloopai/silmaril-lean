module

public import Silmaril.SSA.Krishnaswami9BA.Thread.UnitNb.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/UnitNb.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/projects/ssa-krishnaswami-9ba.md. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {Sp Sp' : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D D' : Finset 𝔸}
  {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}

theorem NbMid.proof_at_node {k : ThrKind.{u}} {v : ThrKind.ArgF 𝔸 Fml k}
    {κ : ThrKind.Ret 𝔸 k → Tree (thrSigF 𝔸 Fml S).R X} {s : Finset 𝔸}
    (h : NbMid M sem Sp D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p)
    (hs : Supports (↑s : Set 𝔸) (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ)) :
    ∃ D₀, D₀ ⊆ D ∧ thrGen (S := S) .nb (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) p ∧
      M.SafeDFRev sem (NbRel M sem) (fun _ => Set.univ) Sp D₀
        (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ) p := by
  obtain ⟨D₀, hD₀, hn⟩ := h
  have h1 := hn D₀ (Tree.fs 𝔸 (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inr k, v⟩ κ)) p.1
    (by rw [Tree.cut_thr]; exact Machine.SegEnd.ret _ _ _)
  rw [Tree.fs_val hs] at h1
  exact ⟨D₀, hD₀, h1.1 _ _ rfl, h1.2⟩

theorem NbMid.proof_step {k : S.Kind} {v : S.Arg k}
    {κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X} {g w w' h' : W}
    {B : Finset 𝔸} {b : S.Ret k}
    (h : NbMid M sem Sp D (Tree.node (R := (thrSigF 𝔸 Fml S).R) ⟨.inl k, v⟩ κ) p)
    (hj : Join p.1 g w) (hact : M.ActStep ⟨k, v⟩ w B b w') (hd : Disjoint B D)
    (hj' : Join h' g w') :
    NbMid M sem Sp (D ∪ supp w ∪ supp (b, w')) (κ b) (h', p.2) := by
  obtain ⟨D₀, hD₀, hn⟩ := h
  refine ⟨D₀ ∪ supp w ∪ supp (b, w'),
    Finset.union_subset_union_left (Finset.union_subset_union_left hD₀), fun D₁ t h₁ hx => ?_⟩
  refine hn D₁ t h₁ ?_
  have e := Tree.cut_node (𝔸 := 𝔸) (Fml := Fml) (X := X) k v κ
  exact Eq.mpr (congrArg (fun t' => M.SegEnd D₀ t' p.1 D₁ (Sum.inr t) h₁) e)
    (Machine.SegEnd.step hj hact (hd.mono_right hD₀) hj' hx)

section Step

variable {σ σ' : Cfg 𝔸 S W Fml X} {g : Part 𝔸 W Fml} {t : 𝔸} {B N : Finset 𝔸}

theorem Step.proof_nb_class (hG : GoodRev M sem D σ g)
    (hmid : ∀ c p, σ.pool.val t = some (c, p) → NbMid M sem (σ.stopPost sem t) D c p)
    (hpD : σ.pool.dom ⊆ D) (h : Step M sem σ g t B N σ') (hd : Disjoint B D) {s : 𝔸}
    (hs : σ'.pool.val s = some (c, p)) (hst : s = t ∨ s ∈ B) :
    (s = t ∧ ¬ σ.AtEnd t ∧ NbMid M sem (σ'.stopPost sem s) (D ∪ N) c p) ∨
      NbFresh M sem (σ'.stopPost sem s) (D ∪ N) c p := by
  obtain ⟨z, hFz⟩ := hG.fits
  have hold : σ.pool.val s = some (c, p) → s ∈ B → False := fun h1 h2 =>
    Finset.disjoint_left.1 hd h2 (hpD (FMap.mem_dom_of_eq_some h1))
  cases h with
  | @base k v κ p₀ e z₀ B b w' h' ht he hpe hact hj' =>
    by_cases est : s = t
    · subst est
      rw [show (σ.setThr s (κ b) (h', p₀.2)).pool.val s = some (κ b, (h', p₀.2)) from
        FMap.val_insert_self _ _ _] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      refine Or.inl ⟨rfl, ?_, ?_⟩
      · rintro ⟨c₁, p₁, e₁, hc₁, hcut⟩
        rw [ht] at hc₁
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hc₁)
        exact Tree.ret_ne_node _ _ _
          ((Tree.cut_node (𝔸 := 𝔸) (Fml := Fml) (X := X) k v κ).symm.trans hcut).symm
      · exact ((hmid _ _ ht).proof_step hpe.1 hact hd hj').mono (by rw [Finset.union_assoc])
    · rw [show (σ.setThr t (κ b) (h', p₀.2)).pool.val s = σ.pool.val s from
        FMap.val_insert_of_ne _ est _] at hs
      exact (hold hs (hst.resolve_left est)).elim
  | @fork P Q κ p₀ pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨hth, hjh, rfl⟩ := hact.fork_inv
    obtain ⟨D₀, hD₀, -, hF⟩ := (hmid _ _ ht).proof_at_node (hG.safe _ _ _ ht).supports
    obtain ⟨-, pc', pp₀, hpc', hsplit', hall⟩ := hF.fork P Q κ rfl
    obtain rfl : pc = pc' :=
      hP _ _ _ hpc hpc' (Sub.of_join_left hsplit) (Sub.of_join_left hsplit')
    obtain rfl : pp = pp₀ := join_cancel (join_comm hsplit) (join_comm hsplit')
    have haD : a ∉ D := Finset.disjoint_singleton_left.1 hd
    have haD₀ : a ∉ D₀ := fun h => haD (hD₀ h)
    have hta : t ≠ a := fun e => hap (e ▸ FMap.mem_dom_of_eq_some ht)
    have hsub : insert a D₀ ⊆ D ∪ {a} := by
      rw [Finset.union_comm, ← Finset.insert_eq]
      exact Finset.insert_subset_insert a hD₀
    refine Or.inr ?_
    by_cases est : s = t
    · subst est
      rw [show ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Q, .running))).setThr s (κ (Sum.inl a)) pp').setTok a Q).pool.val s =
          some (κ (Sum.inl a), pp') from FMap.val_insert_self _ _ _] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact ⟨insert a D₀, hsub, ((hall a haD₀).2 _ hjh).conseq (fun _ => subset_rfl)
        (fun _ _ ⟨Q', hQ', hq⟩ => ⟨Q', (FMap.val_insert_of_ne σ.tok hta Q).trans hQ', hq⟩)⟩
    · obtain rfl : s = a := Finset.mem_singleton.1 (hst.resolve_left est)
      rw [show ((((σ.setThr s (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns s (Q, .running))).setThr t (κ (Sum.inl s)) pp').setTok s Q).pool.val s =
          (σ.pool.insert s (κ (Sum.inr PUnit.unit), pc)).val s from
          FMap.val_insert_of_ne _ est _, FMap.val_insert_self] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      exact ⟨insert s D₀, hsub, ((hall s haD₀).1).conseq (fun _ => Set.empty_subset _)
        (fun _ _ hq => ⟨Q, FMap.val_insert_self σ.tok s Q, hq⟩)⟩
  | @stop κ p₀ Q ht htok hth hpQ =>
    obtain rfl : s = t := hst.resolve_right (Finset.notMem_empty _)
    rw [show (((σ.withTbl (σ.toTbl.thIns s (Q, .stopped p₀))).dropThr s).dropTok s).pool.val s =
      (σ.pool.erase s).val s from rfl, FMap.val_erase_self] at hs
    cases hs
  | @stopRest κ p₀ r' Q ht htok hpQ hth hr =>
    obtain rfl : s = t := hst.resolve_right (Finset.notMem_empty _)
    rw [show (((σ.dropThr s).setRest r').dropTok s).pool.val s =
      (σ.pool.erase s).val s from rfl, FMap.val_erase_self] at hs
    cases hs
  | @ret x p₀ ht =>
    obtain rfl : s = t := hst.resolve_right (Finset.notMem_empty _)
    rw [show ((σ.dropThr s).putOut s x p₀).pool.val s =
      (σ.pool.erase s).val s from rfl, FMap.val_erase_self] at hs
    cases hs
  | @join a κ p₀ pq p' T' ht hact =>
    obtain ⟨D₀, hD₀, hgen, hF⟩ := (hmid _ _ ht).proof_at_node (hG.safe _ _ _ ht).supports
    exact hgen.elim
  | @detach a κ p₀ p' T' ht hact =>
    obtain rfl : s = t := hst.resolve_right (Finset.notMem_empty _)
    obtain ⟨Q, e, hj, hQ, ha, he, rfl⟩ := hact.detach_inv
    obtain ⟨D₀, hD₀, -, hF⟩ := (hmid _ _ ht).proof_at_node (hG.safe _ _ _ ht).supports
    obtain ⟨Qf, p₀', hj₀, -, hs'⟩ := hF.detach a κ rfl
    obtain rfl : Q = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p' = p₀' := join_cancel hj hj₀
    rw [show ((σ.withTbl (σ.toTbl.thDel a)).setThr s (κ PUnit.unit) p').pool.val s =
      some (κ PUnit.unit, p') from FMap.val_insert_self _ _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact Or.inr ⟨D₀, hD₀.trans Finset.subset_union_left, hs'⟩
  | @newlock R κ p₀ r p' ℓ T' ht hact =>
    obtain ⟨p₁, hP, hl, hr, hj, hj', rfl⟩ := hact.newlock_inv
    obtain ⟨D₀, hD₀, -, hF⟩ := (hmid _ _ ht).proof_at_node (hG.safe _ _ _ ht).supports
    obtain ⟨-, pR', p₁', hr', hj₀, hall⟩ := hF.newlock R κ rfl
    obtain rfl : r = pR' := hP _ _ _ hr hr' (Sub.of_join_left hj) (Sub.of_join_left hj₀)
    obtain rfl : p₁ = p₁' := join_cancel (join_comm hj) (join_comm hj₀)
    have hlD : ℓ ∉ D₀ := fun h => Finset.disjoint_singleton_left.1 hd (hD₀ h)
    by_cases est : s = t
    · subst est
      rw [show ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr s (κ ℓ) p').pool.val s =
        some (κ ℓ, p') from FMap.val_insert_self _ _ _] at hs
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
      refine Or.inr ⟨insert ℓ D₀, ?_, hall ℓ hlD _ hj'⟩
      rw [Finset.union_comm, ← Finset.insert_eq]
      exact Finset.insert_subset_insert ℓ hD₀
    · rw [show ((σ.withTbl (σ.toTbl.lkIns ℓ (R, .free r))).setThr t (κ ℓ) p').pool.val s =
        σ.pool.val s from FMap.val_insert_of_ne _ est _] at hs
      exact (hold hs (hst.resolve_left est)).elim
  | @acquire ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨D₀, hD₀, hgen, hF⟩ := (hmid _ _ ht).proof_at_node (hG.safe _ _ _ ht).supports
    exact hgen.elim
  | @release ℓ κ p₀ r p' T' ht hact =>
    obtain rfl : s = t := hst.resolve_right (Finset.notMem_empty _)
    obtain ⟨cl, p₁, p₂, hh, hj, hl, hr, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨D₀, hD₀, -, hF⟩ := (hmid _ _ ht).proof_at_node (hG.safe _ _ _ ht).supports
    obtain ⟨cl', q₀, pR', q₁, hh', -, hjq, hr', hjq₀, hall⟩ := hF.release ℓ κ rfl
    obtain ⟨c₁, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hjq) hc).1
    have hP : Precise sem cl.fml := hFz.good.precise ℓ _ hl
    obtain rfl : r = pR' := hP _ _ _ hr (hfml ▸ hr')
      (Sub.trans (Sub.of_join_left hj₀) (Sub.of_join_left hj))
      (Sub.trans (Sub.of_join_left hjq₀) (Sub.of_join_left hjq))
    obtain ⟨x, hx, hrx⟩ := join_assoc hj₀ hj
    obtain ⟨y, hy, hry⟩ := join_assoc hjq₀ hjq
    obtain rfl : x = y := join_cancel (join_comm hrx) (join_comm hry)
    obtain ⟨cx, hcx, -⟩ := cell_sub (Sub.of_join_right hx)
    have hcxh : cx.held = true := (cell_sub_fml (Sub.of_join_right hx) hcx).2 hh
    obtain rfl := join_func hj' (cell_flip_part hx hcx (hh.trans hcxh.symm) false)
    rw [show ((σ.withTbl (σ.toTbl.lkIns ℓ (cl.fml, .free r))).setThr s (κ PUnit.unit)
      _).pool.val s = some (κ PUnit.unit, _) from FMap.val_insert_self _ _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact Or.inr ⟨D₀, hD₀.trans Finset.subset_union_left,
      hall _ (cell_flip_part hy hcx (hh'.trans hcxh.symm) false)⟩
  | @destroy ℓ κ p₀ r p' T' ht hact =>
    obtain rfl : s = t := hst.resolve_right (Finset.notMem_empty _)
    obtain ⟨R, p₁, hj, hl, hj', rfl⟩ := hact.destroy_inv
    obtain ⟨D₀, hD₀, -, hF⟩ := (hmid _ _ ht).proof_at_node (hG.safe _ _ _ ht).supports
    obtain ⟨Rf, p₁', hj₀, hall⟩ := hF.destroy ℓ κ rfl
    obtain rfl : R = Rf := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right hj)).symm.trans (cell_full_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₁ = p₁' := join_cancel hj hj₀
    rw [show ((σ.withTbl (σ.toTbl.lkDel ℓ)).setThr s (κ PUnit.unit) p').pool.val s =
      some (κ PUnit.unit, p') from FMap.val_insert_self _ _ _] at hs
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hs)
    exact Or.inr ⟨D₀ ∪ supp r, Finset.union_subset_union_left hD₀,
      hall r (hFz.good.free ℓ R r hl) _ hj'⟩

end Step

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem Cfg.proof_stopPost_congr {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} (h : σ'.tok.val t = σ.tok.val t) :
    σ'.stopPost sem t = σ.stopPost sem t := by
  unfold Cfg.stopPost
  rw [h]

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem Cfg.proof_atEnd_congr {σ σ' : Cfg 𝔸 S W Fml X} {t : 𝔸} (h : σ'.pool.val t = σ.pool.val t) :
    σ'.AtEnd t ↔ σ.AtEnd t := by
  unfold Cfg.AtEnd
  rw [h]

section Inv

variable {E : Env 𝔸 W Fml X}

variable {s₀ s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem NbInv.proof_start (hG : GoodRev M sem s.1 s.2.1 (E.part s.2.2)) (hids : s.2.1.pool.dom ⊆ s.1)
    (hmid : ∀ t c p, s.2.1.pool.val t = some (c, p) →
      NbMid M sem (s.2.1.stopPost sem t) s.1 c p)
    (hΨ : ∀ t c p, s.2.1.pool.val t = some (c, p) → ¬ s.2.1.AtEnd t →
      M.psiNb (Tree.End 𝔸 Fml S X) s.1 (Tree.cut c) p.1) : NbInv M sem E s s :=
  ⟨hG, hids, hmid, fun t c p ht hne =>
    ⟨s, c, p, Sys.Reach.refl _, ht, hΨ t c p ht hne, Relation.ReflTransGen.refl⟩⟩

theorem NbInv.proof_tr (hI : NbInv M sem E s₀ s) (hr : (sys M sem E).Reach s₀ s)
    (ht : (sys M sem E).tr s s') : NbInv M sem E s₀ s' := by
  have hr' : (sys M sem E).Reach s₀ s' := hr.tail ht
  rcases ht with hs | ⟨acc, hm⟩
  · have hG' := EStep.goodRev hs hI.good
    cases hs with
    | @mk D σ σ' q t B N z hF hst hd =>
      have hdD : Disjoint B D := hd.mono_right Finset.subset_union_left
      have hsub : D ∪ N ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left
      have hstep : (sys M sem E).tr (D, σ, q) (D ∪ N ∪ supp z.1, σ', q) :=
        Or.inl (EStep.mk hF hst hd)
      have hmid : ∀ c p, σ.pool.val t = some (c, p) → NbMid M sem (σ.stopPost sem t) D c p :=
        fun c p h => hI.mid t c p h
      have hother : ∀ s₁, ¬ (s₁ = t ∨ s₁ ∈ B) → s₁ ∈ σ'.pool.dom →
          σ'.pool.val s₁ = σ.pool.val s₁ ∧ σ'.tok.val s₁ = σ.tok.val s₁ := fun s₁ hn hm =>
        ⟨hst.pool_val_other (fun e => hn (Or.inl e)) (fun e => hn (Or.inr e)),
          hst.tok_of (fun e => hn (Or.inr e)) hm⟩
      refine ⟨hG', ?_, fun s₁ c p hs₁ => ?_, fun s₁ c p hs₁ hne => ?_⟩
      · intro a ha
        rcases Finset.mem_union.1 (hst.pool_dom ha) with h | h
        · exact Finset.mem_union_left _ (Finset.mem_union_left _ (hI.ids h))
        · exact Finset.mem_union_left _ (Finset.mem_union_right _ (hst.made_subset h))
      · by_cases hc : s₁ = t ∨ s₁ ∈ B
        · rcases hst.proof_nb_class hI.good hmid hI.ids hdD hs₁ hc with ⟨-, -, h⟩ | h
          · exact h.mono hsub
          · exact h.mid.mono hsub
        · obtain ⟨h1, h2⟩ := hother s₁ hc (FMap.mem_dom_of_eq_some hs₁)
          rw [Cfg.proof_stopPost_congr h2]
          exact (hI.mid s₁ c p (h1 ▸ hs₁)).mono (Finset.subset_union_left.trans hsub)
      · have hold : σ.pool.val s₁ = some (c, p) → ¬ σ.AtEnd s₁ →
            ∃ (sᵢ : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q) (cᵢ : Tree (thrSigF 𝔸 Fml S).R X)
              (pᵢ : Part 𝔸 W Fml), (sys M sem E).Reach s₀ sᵢ ∧
                sᵢ.2.1.pool.val s₁ = some (cᵢ, pᵢ) ∧
                M.psiNb (Tree.End 𝔸 Fml S X) sᵢ.1 (Tree.cut cᵢ) pᵢ.1 ∧
                InSeg M sem E s₁ sᵢ (D ∪ N ∪ supp z.1, σ', q) := by
          intro h1 h2
          obtain ⟨sᵢ, cᵢ, pᵢ, hrᵢ, hvᵢ, hΨ, hseg⟩ := hI.pend s₁ c p h1 h2
          exact ⟨sᵢ, cᵢ, pᵢ, hrᵢ, hvᵢ, hΨ, hseg.tail ⟨h2, hstep⟩⟩
        by_cases hc : s₁ = t ∨ s₁ ∈ B
        · rcases hst.proof_nb_class hI.good hmid hI.ids hdD hs₁ hc with ⟨rfl, hne', -⟩ | ⟨D₀, hD₀, hf⟩
          · obtain ⟨⟨c₀, p₀⟩, h0⟩ := FMap.mem_dom_iff.1 hst.mem_pool
            obtain ⟨sᵢ, cᵢ, pᵢ, hrᵢ, hvᵢ, hΨ, hseg⟩ := hI.pend s₁ c₀ p₀ h0 hne'
            exact ⟨sᵢ, cᵢ, pᵢ, hrᵢ, hvᵢ, hΨ, hseg.tail ⟨hne', hstep⟩⟩
          · exact ⟨_, c, p, hr', hs₁, psiNb_mono hf.unfold.seg (hD₀.trans hsub),
              Relation.ReflTransGen.refl⟩
        · obtain ⟨h1, -⟩ := hother s₁ hc (FMap.mem_dom_of_eq_some hs₁)
          exact hold (h1 ▸ hs₁) fun h => hne ((Cfg.proof_atEnd_congr h1).2 h)
  · have hG' := EMove.goodRev hm hI.good
    have hmove : (sys M sem E).tr s s' := Or.inr ⟨acc, hm⟩
    cases hm with
    | @mk D σ σ' q q' B N l z hF hmv hmove' hfit hd =>
      have hp : σ'.pool = σ.pool := hmove'.pool_eq
      have hD : D ⊆ D ∪ N ∪ supp z.1 := Finset.subset_union_left.trans Finset.subset_union_left
      refine ⟨hG', ?_, fun s₁ c p hs₁ => ?_, fun s₁ c p hs₁ hne => ?_⟩
      · show σ'.pool.dom ⊆ _
        rw [hp]
        exact hI.ids.trans hD
      · have hs₁' : σ.pool.val s₁ = some (c, p) := hp ▸ hs₁
        rw [Cfg.proof_stopPost_congr (hmove'.tok_of hF.out (FMap.mem_dom_of_eq_some hs₁'))]
        exact (hI.mid s₁ c p hs₁').mono hD
      · have hs₁' : σ.pool.val s₁ = some (c, p) := hp ▸ hs₁
        have hne' : ¬ σ.AtEnd s₁ := fun h =>
          hne ((Cfg.proof_atEnd_congr (congrArg (fun m => m.val s₁) hp)).2 h)
        obtain ⟨sᵢ, cᵢ, pᵢ, hrᵢ, hvᵢ, hΨ, hseg⟩ := hI.pend s₁ c p hs₁' hne'
        exact ⟨sᵢ, cᵢ, pᵢ, hrᵢ, hvᵢ, hΨ, hseg.tail ⟨hne', hmove⟩⟩

theorem NbInv.proof_reach (hI : NbInv M sem E s₀ s₀) (hr : (sys M sem E).Reach s₀ s) :
    NbInv M sem E s₀ s := by
  induction hr with
  | refl => exact hI
  | tail hr ht ih => exact ih.proof_tr hr ht

end Inv

omit [Infinite 𝔸] [NomSepAlg 𝔸 W] in
theorem Cfg.proof_mem_mids {σ : Cfg 𝔸 S W Fml X} {v : 𝔸} :
    v ∈ σ.mids ↔ v ∈ σ.pool.dom ∧ ¬ σ.AtEnd v := by
  classical
  unfold Cfg.mids
  exact Finset.mem_filter

section Replace

variable {E : Env 𝔸 W Fml X}

theorem proof_tr_seg {t : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (h : (sys M sem E).tr u u')
    (h1 : u.2.1.pool.dom = {t}) (hne : ¬ u.2.1.AtEnd t) :
    (segSys M sem E t).tr u u' ∧ u'.2.1.pool.dom = {t} := by
  rcases h with hs | ⟨acc, hm⟩
  · obtain ⟨hs', hc⟩ := step_seg hs h1 hne
    exact ⟨Or.inl hs', hc⟩
  · exact ⟨Or.inr ⟨acc, hm⟩, (congrArg FMap.dom (move_pool hm)).trans h1⟩

theorem InSeg.proof_split (hW : NomSepAlg.W1 𝔸 W) {u : 𝔸}
    {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}
    (h : InSeg M sem E u s s') (hJ : JRel sem E s v) (hD : s.1 = v.1)
    (hG : GoodRev M sem s.1 s.2.1 (E.part s.2.2)) (h1 : v.2.1.pool.dom = {u}) :
    ∃ v', (segSys M sem (E.beside M sem fun _ => False) u).Reach v v' ∧ JRel sem E s' v' ∧
      s'.1 = v'.1 ∧ GoodRev M sem s'.1 s'.2.1 (E.part s'.2.2) ∧ v'.2.1.pool.dom = {u} := by
  induction h with
  | refl => exact ⟨v, Sys.Reach.refl _, hJ, hD, hG, h1⟩
  | @tail s₁ s₂ _ ht ih =>
    obtain ⟨v₁, hr₁, hJ₁, hD₁, hG₁, h1₁⟩ := ih
    obtain ⟨hne, htr⟩ := ht
    have hne₁ : ¬ v₁.2.1.AtEnd u := by
      rintro ⟨c, p, e, hc, he⟩
      cases hJ₁ with
      | mk hsp _ _ _ _ => exact hne ⟨c, p, e, hsp.pool.left hc, he⟩
    obtain ⟨v₂, htr₂, hJ₂, hD₂, hG₂⟩ : ∃ v₂, (W3 M sem E).joined.tr v₁ v₂ ∧ JRel sem E s₂ v₂ ∧
        s₂.1 = v₂.1 ∧ GoodRev M sem s₂.1 s₂.2.1 (E.part s₂.2.2) := by
      rcases htr with hs | ⟨acc, hm⟩
      · obtain ⟨v₂, hs₂, hR⟩ := (split_simRev (M := M) (sem := sem) (E := E) hW).step _ _ _
          ⟨hJ₁, hD₁, hG₁⟩ hs
        exact ⟨v₂, Or.inl hs₂, hR⟩
      · obtain ⟨b', v₂, hm₂, -, hR⟩ := (split_simRev (M := M) (sem := sem) (E := E) hW).move _ _ _ _
          ⟨hJ₁, hD₁, hG₁⟩ hm
        exact ⟨v₂, Or.inr ⟨b', hm₂⟩, hR⟩
    have htr' : (sys M sem (E.beside M sem fun _ => False)).tr v₁ v₂ := by
      rw [sys_beside]
      exact Sys3.apart_tr_iff.2 htr₂
    obtain ⟨hseg, h1₂⟩ := proof_tr_seg htr' h1₁ hne₁
    exact ⟨v₂, hr₁.tail hseg, hJ₂, hD₂, hG₂, h1₂⟩

variable [MulAction (FinPerm 𝔸) E.Q]

theorem proof_replace_thread (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} {u : 𝔸}
    (hK : Known E D σ q) (hG : GoodRev M sem D σ (E.part q)) (hu : σ.pool.val u = some (c, p))
    (hΨ : M.psiNb (Tree.End 𝔸 Fml S X) D (Tree.cut c) p.1)
    (hseg : InSeg M sem E u (D, σ, q) (D', σ', q')) (hne : ¬ σ'.AtEnd u)
    (hu' : u ∈ σ'.pool.dom) :
    (∃ D'' σ'', (sys M sem E).Reach (D, σ, q) (D'', σ'', q') ∧ σ''.mids ⊂ σ'.mids) ∨
      DivAt M sem E D σ q q' := by
  obtain ⟨g₁, hside, hfit₁, hrest⟩ := replace_start hu hG.fits
  obtain ⟨htD, hcD, hp⟩ := Cfg.supports_thr hK.pool hu
  have hT : Supports (↑D : Set 𝔸) σ.toTbl := Cfg.supports_tbl hK.pool
  have hσ₂ : Supports (↑D : Set 𝔸) (((σ.dropThr u).dropTok u).withTbl Tbl.nil) :=
    Cfg.supports_withTbl (Cfg.supports_dropTok
      (Cfg.supports_dropThr hK.pool (Finset.mem_coe.2 htD)) (Finset.mem_coe.2 htD))
      Tbl.supports_nil
  have ho : ∀ Q, σ.tok.val u = some Q → supp Q ⊆ D := fun Q hQ =>
    (Cfg.supports_tok hK.pool hQ).2
  have hg₁ : Supports (↑D : Set 𝔸) g₁ := Cfg.supports_prod hσ₂
    (supports_iff_supp.2 (hK.env.supp_part (Finset.Subset.refl _) hK.state)) hside
  have hx : Supports (↑D : Set 𝔸) (((σ.dropThr u).dropTok u).withTbl Tbl.nil, g₁, q) :=
    supports_pair hσ₂ (supports_pair hg₁ hK.state)
  have hids' : (((σ.dropThr u).dropTok u).withTbl Tbl.nil).pool.dom ∪
      (((σ.dropThr u).dropTok u).withTbl Tbl.nil).out.dom ⊆ D := Cfg.ids_subset hσ₂
  have hto : u ∉ σ.out.dom := by
    obtain ⟨z, hF⟩ := hG.fits
    exact fun hm => Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hu) hm
  have hK' : Known (E.beside M sem fun _ => False) D (Cfg.one σ.toTbl u c p (σ.tok.val u))
      (((σ.dropThr u).dropTok u).withTbl Tbl.nil, g₁, q) :=
    (Start.mk (hK.env.beside hW hM hE hI hsem fun _ _ _ h => h) htD hT hp ho hx).known hcD
  have hJ : JRel sem E (D, σ, q) (D, Cfg.one σ.toTbl u c p (σ.tok.val u),
      (((σ.dropThr u).dropTok u).withTbl Tbl.nil, g₁, q)) :=
    JRel.mk (Split.start hu hto) hside hG.fits (Finset.Subset.refl _) hids'
  obtain ⟨⟨D₁, σ₁', σ₂', g₁', q₁⟩, hsegS, hJ', -, -, hdom'⟩ :=
    hseg.proof_split hW hJ rfl hG (FMap.dom_single _ _)
  cases hJ' with
  | mk hsp' hside' hfit' hsub' hids'' =>
    have hu₁ : u ∈ σ₁'.pool.dom := by
      rw [hdom']
      exact Finset.mem_singleton_self u
    obtain ⟨z, hFz⟩ := hfit₁
    have htu : (Cfg.one σ.toTbl u c p (σ.tok.val u) : Cfg 𝔸 S W Fml X).pool.val u =
        some (c, (p.1, p.2)) := FMap.val_single_self _ _
    obtain ⟨z₀, hF₀, hjz, -⟩ := hFz.hole htu
    have hf : ∃ w, Join p.1 z₀.1 w := ⟨_, hjz⟩
    obtain ⟨⟨Da, c₂, h₂, s₂⟩, hv, -, -, c₁', k₁, z₁, ht₁', rfl, rfl, hF₁⟩ :=
      (seg_along (M := M) hW).reach
        (v := (D, Tree.cut c, p.1, ((Cfg.one σ.toTbl u c p (σ.tok.val u)).hole u p.2,
          (((σ.dropThr u).dropTok u).withTbl Tbl.nil, g₁, q), z₀)))
        ⟨subset_rfl, hK', c, p.2, z₀, htu, rfl, rfl, hF₀⟩ hsegS
    obtain ⟨B, N, r, -⟩ := ARuns.of_reach hv
    have hAK := Known.seg hsem hK' htu hF₀
    have hends := (hΨ emp p.1 (join_emp _)).2 _ D _ _ (Finset.union_subset subset_rfl hAK.part)
      hAK.env hAK.state hf B N _ _ r
    rcases hends with ⟨B', N', e, h₁, hx'⟩ | ⟨B', N', c₃, h₃, r₃, hd₃⟩
    · obtain ⟨τ₁, d₁, k₁', π, Dp, hτ₁, hcut, hhole, -, hπ, hreach⟩ :=
        exits_segSys hW hE hI hsem hK' htu hF₀ hf hx'
      obtain ⟨_, hreach', rfl⟩ := (segSys_le _ u).reach rfl hreach
      obtain ⟨D₃, hreach''⟩ := reach_rename hE hsem hK' hπ hreach'
      obtain ⟨s'', hr'', hJ''⟩ := beside_merge hW hM (fun _ => False) hJ hreach''
      cases hJ'' with
      | @mk D₄ _ σ'' _ _ _ _ hsp'' _ _ _ _ =>
        refine Or.inl ⟨D₄, σ'', hr'', ?_⟩
        have hdomτ : τ₁.pool.dom = {u} := by
          rw [← Cfg.hole_dom (k := k₁') (FMap.mem_dom_of_eq_some hτ₁), hhole,
            Cfg.hole_dom hu₁, hdom']
        have hend : σ''.AtEnd u := ⟨d₁, _, e, hsp''.pool.left hτ₁, hcut⟩
        refine ⟨fun a ha => ?_, fun hsub => ?_⟩
        · obtain ⟨ha1, ha2⟩ := Cfg.proof_mem_mids.1 ha
          rcases hsp''.pool.mem_dom.1 ha1 with h | h
          · rw [hdomτ] at h
            obtain rfl := Finset.mem_singleton.1 h
            exact (ha2 hend).elim
          · obtain ⟨y, hy⟩ := FMap.mem_dom_iff.1 h
            have e1 : σ''.pool.val a = σ'.pool.val a :=
              (hsp''.pool.right hy).trans (hsp'.pool.right hy).symm
            exact Cfg.proof_mem_mids.2 ⟨FMap.mem_dom_of_eq_some (hsp'.pool.right hy),
              fun h => ha2 ((Cfg.proof_atEnd_congr e1).2 h)⟩
        · exact (Cfg.proof_mem_mids.1 (hsub (Cfg.proof_mem_mids.2 ⟨hu', hne⟩))).2 hend
    · obtain ⟨D₄, σ₄, hr₄, hd₄⟩ := divAt_seg hW hE hI hsem hK' htu hF₀ hf (r₃.divAt hd₃)
      obtain ⟨s₄, hr₄', hJ₄⟩ := beside_merge hW hM (fun _ => False) hJ hr₄
      have hdiv : (sys M sem E).Div s₄ :=
        (merge_sim hW hM).div (R := fun v u => JRel sem E u v) hJ₄
          (Sys3.div_joined_of_apart (div_beside_iff.1 hd₄))
      cases hJ₄ with
      | mk _ _ _ _ _ => exact Or.inr ⟨_, _, hr₄', hdiv⟩

end Replace

section Ends

variable {E : Env 𝔸 W Fml X} {s₀ s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem NbInv.proof_restart (hI : NbInv M sem E s₀ s) (h0 : s.2.1.mids = ∅) : NbInv M sem E s s :=
  NbInv.proof_start hI.good hI.ids hI.mid fun t c p ht hne =>
    absurd (Cfg.proof_mem_mids.2 ⟨FMap.mem_dom_of_eq_some ht, hne⟩) (by
      rw [h0]
      exact Finset.notMem_empty _)

theorem NbInv.proof_start_step (hI : NbInv M sem E s s) (h0 : s.2.1.mids = ∅)
    (hs : (sys M sem E).step s s') : NbInv M sem E s' s' := by
  have hI' := hI.proof_tr (Sys.Reach.refl _) (Or.inl hs)
  refine NbInv.proof_start hI'.good hI'.ids hI'.mid ?_
  cases hs with
  | @mk D σ σ' q t B N z hF hst hd =>
    have hall : ∀ v, v ∈ σ.pool.dom → σ.AtEnd v := fun v hv => by
      by_contra h
      have h1 := Cfg.proof_mem_mids.2 ⟨hv, h⟩
      rw [show σ.mids = ∅ from h0] at h1
      exact Finset.notMem_empty _ h1
    intro s₁ c p hs₁ hne
    by_cases hc : s₁ = t ∨ s₁ ∈ B
    · rcases hst.proof_nb_class hI.good (fun c p h => hI.mid t c p h) hI.ids
        (hd.mono_right Finset.subset_union_left) hs₁ hc with ⟨-, hne', -⟩ | ⟨D₀, hD₀, hf⟩
      · exact (hne' (hall t hst.mem_pool)).elim
      · exact psiNb_mono hf.unfold.seg (hD₀.trans Finset.subset_union_left)
    · have h1 : σ'.pool.val s₁ = σ.pool.val s₁ :=
        hst.pool_val_other (fun e => hc (Or.inl e)) (fun e => hc (Or.inr e))
      exact (hne ((Cfg.proof_atEnd_congr h1).2
        (hall s₁ (FMap.mem_dom_of_eq_some (h1 ▸ hs₁))))).elim

variable [MulAction (FinPerm 𝔸) E.Q]

theorem proof_all_ends (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK₀ : Known E s₀.1 s₀.2.1 s₀.2.2) (hI₀ : NbInv M sem E s₀ s₀)
    (hr : (sys M sem E).Reach s₀ s) :
    (∃ s', (sys M sem E).Reach s₀ s' ∧ s'.2.2 = s.2.2 ∧ s'.2.1.mids = ∅) ∨
      DivAt M sem E s₀.1 s₀.2.1 s₀.2.2 s.2.2 := by
  generalize hn : s.2.1.mids.card = n
  induction n using Nat.strong_induction_on generalizing s with
  | _ n ih =>
    by_cases h0 : s.2.1.mids = ∅
    · exact Or.inl ⟨s, hr, rfl, h0⟩
    · obtain ⟨u, hu⟩ := Finset.nonempty_iff_ne_empty.2 h0
      obtain ⟨hud, hune⟩ := Cfg.proof_mem_mids.1 hu
      obtain ⟨⟨cu, pu⟩, hcu⟩ := FMap.mem_dom_iff.1 hud
      obtain ⟨⟨Dᵢ, σᵢ, qᵢ⟩, cᵢ, pᵢ, hrᵢ, hvᵢ, hΨ, hseg⟩ :=
        (hI₀.proof_reach hr).pend u cu pu hcu hune
      obtain ⟨D', σ', q'⟩ := s
      have hKᵢ := Known.reach hW hrᵢ hK₀
      rcases proof_replace_thread hW hM hE hI hsem hKᵢ (hI₀.proof_reach hrᵢ).good hvᵢ hΨ hseg hune hud with
        ⟨D'', σ'', hreach, hlt⟩ | ⟨D₄, σ₄, hr₄, hd₄⟩
      · have hlt' : σ''.mids.card < n := by
          rw [← hn]
          exact Finset.card_lt_card hlt
        exact ih _ hlt' (s := (D'', σ'', q')) (hrᵢ.trans hreach) rfl
      · exact Or.inr ⟨D₄, σ₄, hrᵢ.trans hr₄, hd₄⟩

end Ends

section Progress

variable {E : Env 𝔸 W Fml X} {σ : Cfg 𝔸 S W Fml X} {q : E.Q}

theorem proof_nb_progress (hG : GoodRev M sem D σ (E.part q))
    (hmid : ∀ t c p, σ.pool.val t = some (c, p) → NbMid M sem (σ.stopPost sem t) D c p) {t : 𝔸}
    (hend : σ.AtEnd t) : ∃ s', (sys M sem E).step (D, σ, q) s' := by
  obtain ⟨z, hF⟩ := hG.fits
  obtain ⟨c, p, e, hc, hcut⟩ := hend
  have hsafe := hG.safe t c p hc
  have key : ∀ {B N : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml X}, Step M sem σ (E.part q) t B N σ' →
      Disjoint B (D ∪ supp z.1) → ∃ s', (sys M sem E).step (D, σ, q) s' :=
    fun hst hd => ⟨_, EStep.mk hF hst hd⟩
  have h0 : Disjoint (∅ : Finset 𝔸) (D ∪ supp z.1) := Finset.disjoint_empty_left _
  rcases Tree.thr_cases c with rfl | ⟨x, rfl⟩ | ⟨k, v, κ, rfl⟩ | ⟨k, v, κ, rfl⟩
  · rw [Tree.cut_bot] at hcut
    exact (Tree.bot_ne_ret _ hcut).elim
  · exact key (Step.ret hc) h0
  · rw [Tree.cut_node] at hcut
    exact (Tree.ret_ne_node _ _ _ hcut.symm).elim
  · obtain ⟨D₀, hD₀, hgen, -⟩ := (hmid t _ p hc).proof_at_node hsafe.supports
    obtain ⟨Er, hEr, hpE⟩ := hF.prod.take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some hc))
    rw [Cfg.part_thr_of hc] at hpE
    cases k with
    | fork =>
      obtain ⟨P, Qf⟩ := v
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset
        (D ∪ supp z.1 ∪ σ.pool.dom ∪ σ.out.dom ∪ z.2.1.dom ∪ z.2.2.2.dom)
      simp only [Finset.mem_union, not_or] at ha
      obtain ⟨⟨⟨⟨⟨haD, haz⟩, hap⟩, hao⟩, hah⟩, har⟩ := ha
      have hath : σ.th.val a = none := by
        have h1 := hF.agree.hdls a
        rw [FMap.not_mem_dom_iff.1 hah] at h1
        cases hth : σ.th.val a with
        | none => rfl
        | some e =>
          rw [show σ.toTbl.th.val a = some e from hth] at h1
          cases h1
      obtain ⟨pc, pp', hst⟩ := can_forkRev (a := a) hF hc hsafe hap hao hath har
      exact key hst (Finset.disjoint_singleton_left.2 (by simp [haD, haz]))
    | stop =>
      obtain ⟨Q, htok, hp⟩ : ∃ Q, σ.tok.val t = some Q ∧ p ∈ sem Q := hsafe.unfold.stop κ rfl
      cases hth : σ.th.val t with
      | none =>
        obtain ⟨r', hst⟩ := can_stopRest (M := M) hF hc htok hp hth
        exact key hst h0
      | some e =>
        obtain ⟨Q', e⟩ := e
        cases e with
        | running =>
          have h1 := hF.agree.runs t Q' hth
          rw [Cfg.tok_whole hF.prod htok] at h1
          obtain rfl : Q' = Q := (congrArg Excl.val (Option.some.inj h1)).symm
          exact key (can_stop (M := M) (g := E.part q) hc htok hth hp) h0
        | stopped pq =>
          have h1 := hF.agree.stopped t Q' pq hth
          rw [Cfg.tok_whole hF.prod htok] at h1
          cases h1
    | join => exact hgen.elim
    | detach =>
      obtain ⟨v, rfl⟩ : ∃ a : 𝔸, a = v := ⟨v, rfl⟩
      obtain ⟨Qf, p₀, hj, -, -⟩ := hsafe.unfold.detach v κ rfl
      have hz : z.2.1.val v = some ⟨Qf⟩ :=
        hdl_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))
      have h1 := hF.agree.hdls v
      rw [hz] at h1
      cases hth : σ.th.val v with
      | none =>
        rw [show σ.toTbl.th.val v = none from hth] at h1
        cases h1
      | some e =>
        obtain ⟨Qa, e⟩ := e
        obtain ⟨p', hst⟩ := can_detachRev hF hc hsafe hth
        exact key hst h0
    | newlock =>
      obtain ⟨ℓ, hℓ⟩ := Infinite.exists_notMem_finset (D ∪ supp z.1 ∪ z.2.2.1.dom)
      simp only [Finset.mem_union, not_or] at hℓ
      obtain ⟨⟨hℓD, hℓz⟩, hℓc⟩ := hℓ
      have hl : σ.lk.val ℓ = none := by
        have h1 := hF.agree.cells ℓ
        rw [FMap.not_mem_dom_iff.1 hℓc] at h1
        cases hlk : σ.lk.val ℓ with
        | none => rfl
        | some e =>
          rw [show σ.toTbl.lk.val ℓ = some e from hlk] at h1
          cases h1
      obtain ⟨r, p', hst⟩ := can_newlockRev (ℓ := ℓ) hF hc hsafe hl
      exact key hst (Finset.disjoint_singleton_left.2 (by simp [hℓD, hℓz]))
    | acquire => exact hgen.elim
    | release =>
      obtain ⟨v, rfl⟩ : ∃ ℓ : 𝔸, ℓ = v := ⟨v, rfl⟩
      obtain ⟨cl, p₀, pR, p₁, hh, -, hj, -⟩ := hsafe.unfold.release v κ rfl
      have hsub : Sub (cell W v cl) z := (Sub.of_join_right hj).trans (Sub.of_join_left hpE)
      obtain ⟨cz, hcz, -⟩ := cell_sub hsub
      have hheld : cz.held = true := (cell_sub_fml hsub hcz).2 hh
      have h1 := hF.agree.cells v
      rw [hcz] at h1
      cases hl : σ.lk.val v with
      | none =>
        rw [show σ.toTbl.lk.val v = none from hl] at h1
        cases h1
      | some e =>
        obtain ⟨R, st⟩ := e
        rw [show σ.toTbl.lk.val v = some (R, st) from hl] at h1
        obtain rfl := Option.some.inj h1
        cases st with
        | free r =>
          rw [LCell.full_held] at hheld
          cases hheld
        | held =>
          obtain ⟨r, p', hst⟩ := can_releaseRev hF hc hsafe hl
          exact key hst h0
    | destroy =>
      obtain ⟨v, rfl⟩ : ∃ ℓ : 𝔸, ℓ = v := ⟨v, rfl⟩
      obtain ⟨Rf, p₀, hj, -⟩ := hsafe.unfold.destroy v κ rfl
      have hz := cell_full_sub ((Sub.of_join_right hj).trans (Sub.of_join_left hpE))
      have h1 := hF.agree.cells v
      rw [hz] at h1
      cases hl : σ.lk.val v with
      | none =>
        rw [show σ.toTbl.lk.val v = none from hl] at h1
        cases h1
      | some e =>
        obtain ⟨R, st⟩ := e
        rw [show σ.toTbl.lk.val v = some (R, st) from hl] at h1
        cases st with
        | free r =>
          obtain ⟨p', hst⟩ := can_destroyRev hF hc hsafe hl
          exact key hst h0
        | held =>
          have h2 := congrArg LCell.held (Option.some.inj h1)
          rw [LCell.full_held, LCell.full_held] at h2
          cases h2

end Progress

section Still

variable {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q]

theorem proof_ends_or_div (hW : NomSepAlg.W1 𝔸 W) (hM : ∀ a, M.PersAct a) (hE : M.Equivariant)
    (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hnm : ∀ q B N l acc q', ¬ E.move q B N l acc q')
    {s : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} (hK : Known E s.1 s.2.1 s.2.2)
    (hI₀ : NbInv M sem E s s) (h0 : s.2.1.mids = ∅) :
    (∃ s', (sys M sem E).SReach s s' ∧ s'.2.1.pool.dom = ∅) ∨ (sys M sem E).Div s := by
  have hsr : ∀ {a b : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}, (sys M sem E).Reach a b →
      (sys M sem E).SReach a b := fun h =>
    Sys.rtg_mono (fun x y htr => htr.elim id fun ⟨acc, hm⟩ => by
      cases hm with
      | mk _ hmv _ _ _ => exact (hnm _ _ _ _ _ _ hmv).elim) h
  by_cases hex : ∃ s', (sys M sem E).SReach s s' ∧ s'.2.1.pool.dom = ∅
  · exact Or.inl hex
  · refine Or.inr ⟨fun x => (∃ y, (sys M sem E).SReach s x ∧ (sys M sem E).SReach x y ∧
        Known E y.1 y.2.1 y.2.2 ∧ NbInv M sem E y y ∧ y.2.1.mids = ∅) ∨ (sys M sem E).Div x,
      Or.inl ⟨s, Relation.ReflTransGen.refl, Relation.ReflTransGen.refl, hK, hI₀, h0⟩, ?_⟩
    rintro x (⟨y, hsx, hxy, hKy, hIy, h0y⟩ | hd)
    · rcases Relation.ReflTransGen.cases_head hxy with rfl | ⟨x₁, hst, hx₁y⟩
      · have hne : x.2.1.pool.dom ≠ ∅ := fun h => hex ⟨x, hsx, h⟩
        obtain ⟨t, ht⟩ := Finset.nonempty_iff_ne_empty.2 hne
        have hend : x.2.1.AtEnd t := by
          by_contra h
          have h1 := Cfg.proof_mem_mids.2 ⟨ht, h⟩
          rw [h0y] at h1
          exact Finset.notMem_empty _ h1
        obtain ⟨D, σ, q⟩ := x
        obtain ⟨x', hst⟩ := proof_nb_progress hIy.good hIy.mid hend
        have hI' := NbInv.proof_start_step hIy h0y hst
        have hK' := hKy.step hW hst
        rcases proof_all_ends hW hM hE hI hsem hK' hI' (Sys.Reach.refl x') with
          ⟨y', hr, -, h0'⟩ | ⟨D', σ', hr, hd⟩
        · exact Or.inr ⟨x', hst, Or.inl ⟨y', hsx.tail hst, hsr hr, Known.reach hW hr hK',
            (hI'.proof_reach hr).proof_restart h0', h0'⟩⟩
        · exact Or.inr ⟨x', hst, Or.inr (Sys.Div.of_sreach (hsr hr) hd)⟩
      · exact Or.inr ⟨x₁, hst, Or.inl ⟨y, hsx.tail hst, hx₁y, hKy, hIy, h0y⟩⟩
    · rcases hd.unfold with hb | ⟨x', hs, hd'⟩
      · exact Or.inl hb
      · exact Or.inr ⟨x', hs, Or.inr hd'⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_still_step {q : E.Q}
    {x x' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Env.still X (E.part q)).Q}
    (h : (sys M sem (Env.still X (E.part q))).step x x') :
    (sys M sem E).step (x.1, x.2.1, q) (x'.1, x'.2.1, q) := by
  cases h with
  | mk hF hst hd => exact EStep.mk hF hst hd

end Still

section Unit

variable {Q : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}

theorem NbU.proof_of_piSafe (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hP : ∀ a, M.PersAct a)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hs : M.SafeDRev sem (fun _ => Set.univ) Sp D c p)
    (hπ : M.PiSafeRev sem M.psiNb (thrGen .nb) Q Sp D c p) : NbU M sem Sp D c p := by
  intro E _ D₁ q t T o hD hSt hSp hfit q' ⟨D', σ', hr⟩
  have hK₀ : Known E D₁ (Cfg.one T t c p o) q :=
    hSt.known (hs.supports.mono (Finset.coe_subset.2 hD))
  have hG₀ : GoodRev M sem D₁ (Cfg.one T t c p o) (E.part q) := good_one_of_safeDRev hs hD hSp hfit
  have hSp' : StopOk sem Sp ((Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t) := by
    rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t = o from tokOne_val_self t o]
    exact hSp
  have hone : ∀ t' c' p', (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val t' = some (c', p') →
      t' = t ∧ c' = c ∧ p' = p := by
    intro t' c' p' h
    by_cases e : t' = t
    · subst e
      rw [show (Cfg.one T t' c p o : Cfg 𝔸 S W Fml X).pool.val t' = some (c, p) from
        FMap.val_single_self _ _] at h
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨rfl, rfl, rfl⟩
    · rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).pool.val t' = none from
        FMap.val_single_of_ne e _] at h
      cases h
  have hI₀ : NbInv M sem E (D₁, Cfg.one T t c p o, q) (D₁, Cfg.one T t c p o, q) := by
    refine NbInv.proof_start hG₀ ?_ (fun t' c' p' h => ?_) (fun t' c' p' h _ => ?_)
    · show (FMap.single t (c, p)).dom ⊆ D₁
      rw [FMap.dom_single]
      exact Finset.singleton_subset_iff.2 hSt.id
    · obtain ⟨rfl, rfl, rfl⟩ := hone t' c' p' h
      exact NbFresh.mid ⟨D, hD, hπ.conseq (fun _ => Set.subset_univ _) (StopOk.stopPost hSp')⟩
    · obtain ⟨rfl, rfl, rfl⟩ := hone t' c' p' h
      exact psiNb_mono hπ.unfold.seg hD
  rcases proof_all_ends hW hP hE hI hsem hK₀ hI₀ hr with ⟨⟨D₂, σ₂, q₂⟩, hr₂, rfl, h0⟩ | hdiv
  · have hK₂ : Known E D₂ σ₂ q₂ := Known.reach hW hr₂ hK₀
    have hI₂ := hI₀.proof_reach hr₂
    have hKs : Known (Env.still X (E.part q₂)) D₂ σ₂ PUnit.unit :=
      ⟨Env.still_named (hK₂.env.supp_part subset_rfl hK₂.state), hK₂.pool, fun _ _ => rfl⟩
    have hIs : NbInv M sem (Env.still X (E.part q₂)) (D₂, σ₂, PUnit.unit) (D₂, σ₂, PUnit.unit) :=
      NbInv.proof_start (E := Env.still X (E.part q₂)) (s := (D₂, σ₂, PUnit.unit)) hI₂.good hI₂.ids
        hI₂.mid fun t' c' p' ht hne =>
          absurd (Cfg.proof_mem_mids.2 ⟨FMap.mem_dom_of_eq_some ht, hne⟩) (by
            rw [show σ₂.mids = ∅ from h0]
            exact Finset.notMem_empty _)
    have hto : ∀ {x x' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Env.still X (E.part q₂)).Q},
        (sys M sem (Env.still X (E.part q₂))).SReach x x' →
          (sys M sem E).Reach (x.1, x.2.1, q₂) (x'.1, x'.2.1, q₂) := by
      intro x x' h
      induction h with
      | refl => exact Sys.Reach.refl _
      | tail _ hst ih => exact ih.trans (Sys.Reach.step (proof_still_step hst))
    rcases proof_ends_or_div hW hP hE hI hsem (fun _ _ _ _ _ _ h => h) hKs hIs h0 with
      ⟨⟨D₃, σ₃, u⟩, hsr, hemp⟩ | hdiv
    · exact Or.inl ⟨σ₃, hemp, D₃, hr₂.trans (hto hsr)⟩
    · refine Or.inr ⟨D₂, σ₂, hr₂, ?_⟩
      exact Sys.div_of (U := sys M sem (Env.still X (E.part q₂))) (V := sys M sem E)
        (R := fun x y => y = (x.1, x.2.1, q₂))
        (fun x _ x' e hst => ⟨_, e ▸ proof_still_step hst, rfl⟩) (fun x _ e hb => e ▸ hb) rfl hdiv
  · exact Or.inr hdiv

end Unit

end Pool

end SSA
