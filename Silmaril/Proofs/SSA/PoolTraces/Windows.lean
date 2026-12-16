module

public import Silmaril.Proofs.SSA.PoolTraces.Layers

/-! Neel Krishnaswami, *ssa-v2*, `lean/SSA/Thread/{PoolSafe,PoolBeside,PoolResume}.lean`.
Adapted step and resumption proofs. In an open prefix, a return may name a
recursive continuation even in a child. Parameterize the step invariant by
a local typing discipline with this freedom at returns. -/

@[expose] public section

namespace SSA.Pool.PoolTraces.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {A : Type u} [Nominal 𝔸 A] {J : Inv 𝔸 W Fml X A} {Q : Post 𝔸 W Fml X}
  {Sp : Stops 𝔸 W Fml} {D s : Finset 𝔸} {p : Part 𝔸 W Fml}
  {c c' : A → Tr 𝔸 Fml S (X ⊕ A)} {a : A} {v v' : Tr 𝔸 Fml S (X ⊕ A)}

structure Discipline (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml))
    (X : Type u) [Nominal 𝔸 X] where
  ok : Stops 𝔸 W Fml → Finset 𝔸 → Tr 𝔸 Fml S X → Part 𝔸 W Fml → Prop
  relax : ∀ {Sp Sp' D D' v p}, ok Sp D v p → D ⊆ D' → Monotone Sp' →
    (∀ i j, i ⊆ j → Sp i ⊆ Sp' j) → ok Sp' D' v p
  advance : ∀ {Sp D v p}, ok Sp D v p →
    M.SafeDF sem (fun _ => ok) (fun _ => Set.univ) Sp D v p

def windows (M : Machine 𝔸 S W) (sem : Fml → Set (Part 𝔸 W Fml)) (J : Inv 𝔸 W Fml X A) :
    Discipline M sem (X ⊕ A) where
  ok Sp D v p := Layer M sem J (fun _ => Set.univ) Sp D v v p
  relax h hd hm hs := weaken h hd hm (fun _ _ _ => subset_rfl) hs
  advance h := by
    rcases front h with ⟨_, _, _, _, rfl, _⟩ | hf
    · exact Machine.safeDF_ret (sup h) trivial
    rename_i Sp D v p
    rcases Tree.cases v with rfl | ⟨x, rfl⟩ | ⟨a, κ, rfl⟩
    · exact Machine.safeDF_bot
    · exact Machine.safeDF_ret hf.sup trivial
    · exact hf.node_map hf.sup id (fun _ _ _ _ h => h)
        (fun _ _ _ _ _ h => weaken h subset_rfl (fun _ _ _ => subset_rfl)
          (fun _ _ _ _ _ => trivial) (fun _ _ _ => subset_rfl))

structure Checked (C : Discipline M sem X) (D : Finset 𝔸) (σ : Cfg 𝔸 S W Fml X)
    (g : Part 𝔸 W Fml) : Prop where
  fits : Fits sem σ g
  safe : ∀ t c p, σ.pool.val t = some (c, p) → C.ok (σ.stopPost sem t) D c p

variable {C : Discipline M sem X} {D' : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml X}
  {g g' : Part 𝔸 W Fml}

namespace Checked

theorem mono (h : Checked C D σ g) (hd : D ⊆ D') : Checked C D' σ g :=
  ⟨h.fits, fun t c p ht => C.relax (h.safe t c p ht) hd (fun _ _ _ => subset_rfl)
    (fun _ _ _ => subset_rfl)⟩

theorem safe_other (hG : Checked C D σ g) {τ : Cfg 𝔸 S W Fml X} (hD : D ⊆ D') {t : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (ht : σ.pool.val t = some (c, p))
    (htok : ∀ Q, σ.tok.val t = some Q → τ.tok.val t = some Q) :
    C.ok (τ.stopPost sem t) D' c p :=
  C.relax (hG.safe t c p ht) hD (fun _ _ _ => subset_rfl)
    (fun _ _ _ _ ⟨Q, hQ, hq⟩ => ⟨Q, htok Q hQ, hq⟩)

/-- A pool in which one thread has taken a step is good, if the thread is safe with its new
part. -/
theorem of_setThr (hG : Checked C D σ g) {τ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    {c' : Tree (thrSigF 𝔸 Fml S).R X} {p' : Part 𝔸 W Fml} {D₁ : Finset 𝔸}
    (hpool : τ.pool = σ.pool) (hD : D ⊆ D') (hD₁ : D₁ ⊆ D') (hfit : Fits sem (τ.setThr t c' p') g)
    (htok : ∀ s Q, σ.tok.val s = some Q → τ.tok.val s = some Q)
    (hs : C.ok (σ.stopPost sem t) D₁ c' p') :
    Checked C D' (τ.setThr t c' p') g := by
  refine ⟨hfit, fun s c p hsp => ?_⟩
  by_cases hst : s = t
  · subst hst
    rw [show (τ.setThr s c' p').pool.val s = some (c', p') from FMap.val_insert_self _ _ _] at hsp
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsp)
    exact C.relax hs hD₁ (fun _ _ _ => subset_rfl)
      (fun _ _ _ _ ⟨Q, hQ, hq⟩ => ⟨Q, htok s Q hQ, hq⟩)
  · rw [show (τ.setThr t c' p').pool.val s = τ.pool.val s from FMap.val_insert_of_ne _ hst _,
      hpool] at hsp
    exact hG.safe_other hD hsp (htok s)

/-- A pool that a thread has left is good. -/
theorem of_dropThr (hG : Checked C D σ g) {τ : Cfg 𝔸 S W Fml X} {t : 𝔸}
    (hpool : τ.pool = σ.pool.erase t) (hD : D ⊆ D') (hfit : Fits sem τ g)
    (htok : ∀ s Q, s ≠ t → σ.tok.val s = some Q → τ.tok.val s = some Q) :
    Checked C D' τ g := by
  refine ⟨hfit, fun s c p hsp => ?_⟩
  rw [hpool] at hsp
  by_cases hst : s = t
  · subst hst
    rw [FMap.val_erase_self] at hsp
    cases hsp
  · rw [FMap.val_erase_of_ne _ hst] at hsp
    exact hG.safe_other hD hsp (fun Q => htok s Q hst)
theorem step {t : 𝔸} {B N : Finset 𝔸}
    (hG : Checked C D σ g) (h : Step M sem σ g t B N σ')
    (hd : Disjoint B D) : Checked C (D ∪ N) σ' g := by
  have hfit := h.fits hG.fits
  obtain ⟨z, hFz⟩ := hG.fits
  cases h with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    obtain ⟨-, hst⟩ := (C.advance (hG.safe _ _ _ ht)).base k v κ rfl e.1 z₀.1 hpe.1
    obtain ⟨h'', hj'', hs⟩ := hst B b w' hact hd
    obtain rfl : h' = h'' := join_cancel hj' hj''
    exact hG.of_setThr rfl Finset.subset_union_left
      (by rw [Finset.union_assoc]) hfit (fun _ _ h => h) hs
  | @fork P Q κ p pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨hth, hjh, rfl⟩ := hact.fork_inv
    obtain ⟨-, pc', pp₀, hpc', hsplit', hall⟩ := (C.advance (hG.safe _ _ _ ht)).fork P Q κ rfl
    obtain rfl : pc = pc' :=
      hP _ _ _ hpc hpc' (Sub.of_join_left hsplit) (Sub.of_join_left hsplit')
    obtain rfl : pp = pp₀ := join_cancel (join_comm hsplit) (join_comm hsplit')
    have haD : a ∉ D := Finset.disjoint_singleton_left.1 hd
    have hDa : insert a D ⊆ D ∪ {a} := by
      rw [Finset.union_comm, ← Finset.insert_eq]
    have htm : t ∈ σ.pool.dom := FMap.mem_dom_of_eq_some ht
    have hta : t ≠ a := fun e => hap (e ▸ htm)
    refine ⟨hfit, fun s c q hsq => ?_⟩
    by_cases hst : s = t
    · subst hst
      rw [show ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Q, .running))).setThr s (κ (Sum.inl a)) pp').setTok a Q).pool.val s =
          some (κ (Sum.inl a), pp') from FMap.val_insert_self _ _ _] at hsq
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsq)
      refine C.relax ((hall a haD).2 pp' hjh) hDa (fun _ _ _ => subset_rfl)
        (fun _ _ _ _ ⟨Q', hQ', hq⟩ => ⟨Q', ?_, hq⟩)
      exact (FMap.val_insert_of_ne σ.tok hta Q).trans hQ'
    · rw [show ((((σ.setThr a (κ (Sum.inr PUnit.unit)) pc).withTbl
          (σ.toTbl.thIns a (Q, .running))).setThr t (κ (Sum.inl a)) pp').setTok a Q).pool.val s =
          (σ.pool.insert a (κ (Sum.inr PUnit.unit), pc)).val s from
          FMap.val_insert_of_ne _ hst _] at hsq
      by_cases hsa : s = a
      · subst hsa
        rw [FMap.val_insert_self] at hsq
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hsq)
        exact C.relax ((hall s haD).1) hDa (fun _ _ _ => subset_rfl)
          (fun _ _ _ _ hq => ⟨Q, FMap.val_insert_self σ.tok s Q, hq⟩)
      · rw [FMap.val_insert_of_ne _ hsa] at hsq
        exact hG.safe_other Finset.subset_union_left hsq (fun Q' hQ' =>
          (FMap.val_insert_of_ne σ.tok hsa Q).trans hQ')
  | @stop κ p Q ht htok hth hpQ =>
    exact hG.of_dropThr rfl Finset.subset_union_left hfit
      (fun s Q' hs h => (FMap.val_erase_of_ne σ.tok hs).trans h)
  | @stopRest κ p r' Q ht htok hpQ hth hr =>
    exact hG.of_dropThr rfl Finset.subset_union_left hfit
      (fun s Q' hs h => (FMap.val_erase_of_ne σ.tok hs).trans h)
  | @ret x p ht =>
    exact hG.of_dropThr rfl Finset.subset_union_left hfit (fun _ _ _ h => h)
  | @join a κ p pq p' T' ht hact =>
    obtain ⟨Q, p₀, hj, ha, hj', rfl⟩ := hact.join_inv
    obtain ⟨Qf, p₀', hj₀, hall⟩ := (C.advance (hG.safe _ _ _ ht)).join a κ rfl
    obtain rfl : Q = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    exact hG.of_setThr rfl Finset.subset_union_left (Finset.Subset.refl _) hfit (fun _ _ h => h)
      (hall pq (hFz.good.stopped a Q pq ha) p' hj')
  | @detach a κ p p' T' ht hact =>
    obtain ⟨Q, e, hj, hQ, ha, he, rfl⟩ := hact.detach_inv
    obtain ⟨Qf, p₀', hj₀, -, hs⟩ := (C.advance (hG.safe _ _ _ ht)).detach a κ rfl
    obtain rfl : Q = Qf := Excl.mk.inj (Option.some.inj
      ((hdl_sub (Sub.of_join_right hj)).symm.trans (hdl_sub (Sub.of_join_right hj₀))))
    obtain rfl : p' = p₀' := join_cancel hj hj₀
    exact hG.of_setThr rfl Finset.subset_union_left Finset.subset_union_left hfit (fun _ _ h => h) hs
  | @newlock R κ p r p' ℓ T' ht hact =>
    obtain ⟨p₀, hP, hl, hr, hj, hj', rfl⟩ := hact.newlock_inv
    obtain ⟨-, pR', p₀', hr', hj₀, hall⟩ := (C.advance (hG.safe _ _ _ ht)).newlock R κ rfl
    obtain rfl : r = pR' := hP _ _ _ hr hr' (Sub.of_join_left hj) (Sub.of_join_left hj₀)
    obtain rfl : p₀ = p₀' := join_cancel (join_comm hj) (join_comm hj₀)
    have hlD : ℓ ∉ D := Finset.disjoint_singleton_left.1 hd
    exact hG.of_setThr rfl Finset.subset_union_left
      (by rw [Finset.union_comm, ← Finset.insert_eq]) hfit (fun _ _ h => h) (hall ℓ hlD p' hj')
  | @acquire ℓ κ p r p' T' ht hact =>
    obtain ⟨cl, p₀, p₁, hh, hj, hl, hj₁, hj', rfl⟩ := hact.acquire_inv
    obtain ⟨cl', p₀', hh', hj₀, hall⟩ := (C.advance (hG.safe _ _ _ ht)).acquire ℓ κ rfl
    obtain ⟨c, hc, -⟩ := cell_sub (Sub.of_join_right hj)
    have hch : c.held = false := cell_plain_of_set hj hj₁ hc hh
    obtain rfl := join_func hj₁ (cell_flip_part hj hc (hh.trans hch.symm) true)
    have hfml : cl.fml = cl'.fml :=
      (cell_sub_fml (Sub.of_join_right hj) hc).1.symm.trans
        (cell_sub_fml (Sub.of_join_right hj₀) hc).1
    have hr : r ∈ sem cl'.fml := hfml ▸ hFz.good.free ℓ cl.fml r hl
    exact hG.of_setThr rfl Finset.subset_union_left (Finset.Subset.refl _) hfit (fun _ _ h => h)
      (hall r hr _ p' (cell_flip_part hj₀ hc (hh'.trans hch.symm) true) hj')
  | @release ℓ κ p r p' T' ht hact =>
    obtain ⟨cl, p₀, p₁, hh, hj, hl, hr, hj₀, hj', rfl⟩ := hact.release_inv
    obtain ⟨cl', q₀, pR', q₁, hh', hjq, hr', hjq₀, hall⟩ :=
      (C.advance (hG.safe _ _ _ ht)).release ℓ κ rfl
    obtain ⟨c, hc, -⟩ := cell_sub (Sub.of_join_right hj)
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
    exact hG.of_setThr rfl Finset.subset_union_left Finset.subset_union_left hfit (fun _ _ h => h)
      (hall _ (cell_flip_part hy hcx (hh'.trans hcxh.symm) false))
  | @destroy ℓ κ p r p' T' ht hact =>
    obtain ⟨R, p₀, hj, hl, hj', rfl⟩ := hact.destroy_inv
    obtain ⟨Rf, p₀', hj₀, hall⟩ := (C.advance (hG.safe _ _ _ ht)).destroy ℓ κ rfl
    obtain rfl : R = Rf := congrArg LCell.fml (Option.some.inj
      ((cell_full_sub (Sub.of_join_right hj)).symm.trans (cell_full_sub (Sub.of_join_right hj₀))))
    obtain rfl : p₀ = p₀' := join_cancel hj hj₀
    exact hG.of_setThr rfl Finset.subset_union_left (Finset.Subset.refl _) hfit (fun _ _ h => h)
      (hall r (hFz.good.free ℓ R r hl) p' hj')

/-- **Lemma 0, a move.**  A move of the environment after which the pool fits keeps it good. -/
theorem move {l : MvLbl 𝔸 W Fml X}
    (hG : Checked C D σ g) (h : Move sem σ g l σ' g')
    (hfit : Fits sem σ' g') : Checked C D σ' g' := by
  cases h with
  | quiet _ => exact ⟨hfit, hG.safe⟩
  | node hact hnew => exact ⟨hfit, fun s c p hsp => hG.safe s c p hsp⟩
  | @cont _ t x p p' ho _ _ =>
    obtain ⟨z, hF⟩ := hG.fits
    refine ⟨hfit, fun s c p₁ hsp =>
      C.relax (hG.safe s c p₁ hsp) (Finset.Subset.refl _) (fun _ _ _ => subset_rfl) ?_⟩
    rintro D₁ _ _ q ⟨Q, hQ, hq⟩
    have hst : s ≠ t := fun e => Finset.disjoint_left.1 hF.out
      (FMap.mem_dom_of_eq_some hsp) (e ▸ FMap.mem_dom_of_eq_some ho)
    exact ⟨Q, (FMap.val_erase_of_ne σ.tok hst).trans hQ, hq⟩

variable {E : Env 𝔸 W Fml X} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}

theorem estep (hs : (sys M sem E).step u u')
    (h : Checked C u.1 u.2.1 (E.part u.2.2)) : Checked C u'.1 u'.2.1 (E.part u'.2.2) := by
  cases hs with
  | mk _ ht hd => exact (h.step ht (hd.mono_right Finset.subset_union_left)).mono Finset.subset_union_left

theorem emove {b} (hs : (sys M sem E).move u b u')
    (h : Checked C u.1 u.2.1 (E.part u.2.2)) : Checked C u'.1 u'.2.1 (E.part u'.2.2) := by
  cases hs with
  | mk _ _ ht hf _ =>
    exact (h.move ht hf).mono (Finset.subset_union_left.trans Finset.subset_union_left)

theorem reach (hr : (sys M sem E).Reach u u') (h : Checked C u.1 u.2.1 (E.part u.2.2)) :
    Checked C u'.1 u'.2.1 (E.part u'.2.2) := by
  induction hr with
  | refl => exact h
  | tail _ ht ih =>
    rcases ht with hs | ⟨_, hm⟩
    · exact estep hs ih
    · exact emove hm ih

end Checked

private theorem splitChecked (hW : NomSepAlg.W1 𝔸 W) {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g g₁ z : Part 𝔸 W Fml} {s : 𝔸} {B N : Finset 𝔸} (h : Step M sem σ g s B N σ')
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part g) σ₂.slots g₁) (hF : FitsAt sem σ g z)
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D : Finset 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml} (hsafe : C.ok Sp D c p)
    (hd : Disjoint B D) (hs₂ : σ₂.pool.val s = some (c, p)) :
    ∃ σ₂' g₁' l σ₁', BStep M sem σ₂ s B N l σ₂' ∧ BigJoin (σ₂'.part g) σ₂'.slots g₁' ∧
      Move sem σ₁ g₁ l σ₁' g₁' ∧ Split σ' σ₁' σ₂' := by
  have hs : σ.pool.val s = some (c, p) := hsp.pool.right hs₂
  have hn₁ : σ₁.pool.val s = none := hsp.pool.left_none hs₂
  have hsm₂ : s ∈ σ₂.pool.dom := FMap.mem_dom_of_eq_some hs₂
  have hk₁ : σ₁.tok.val s = none := hsp.tokL s (Finset.mem_union_left _ hsm₂)
  have hfit' : Fits sem σ' g := h.fits ⟨z, hF⟩
  cases h with
  | @base k v κ p₀ e z₀ B b w' h' ht he hpe hact hj' =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have hsp' := hsp.setThr_right hn₁ hk₁ (κ b) (h', p.2)
    obtain ⟨z', hF'⟩ := hfit'
    obtain ⟨g₁', hside'⟩ := hsp'.side_exists hF'.prod
    have hsl : (σ₂.setThr s (κ b) (h', p.2)).slots = σ₂.slots := by
      rw [Cfg.slots_setThr, Finset.insert_eq_of_mem (Cfg.thr_mem_slots.2 hsm₂)]
    have hsnd : g₁'.2 = g₁.2 := by
      have h1 := bigJoin_snd hside'
      rw [hsl] at h1
      exact h1.func ((bigJoin_snd hside).congr fun i _ =>
        (Cfg.part_snd_setThr (c' := κ b) (p' := (h', p.2)) hs₂ rfl g i).symm)
    have hnf : M.step ⟨k, v⟩ p.1 ≠ none :=
      ((C.advance hsafe).base k v κ rfl emp p.1 (join_emp p.1)).1
    have hdv : Disjoint B (supp v) := hd.mono_right
      (supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := Sum.inl k) (v := v)
        (Tree.supports_node_act (C.advance hsafe).sup)))
    have hN : supp (𝔸 := 𝔸) b ∪ supp h' ⊆ supp z₀.1 ∪ supp (b, w') := by
      rw [supp_prod, hW _ _ _ hj']
      intro a ha
      simp only [Finset.mem_union] at ha ⊢
      tauto
    exact ⟨_, g₁', .quiet, σ₁, BStep.base hs₂ hnf hpe.1 hact hj' hdv hN, hside', .quiet hsnd, hsp'⟩
  | @fork P Qf κ p₀ pc pp pp' z₀ a T' ht hP hpc hsplit hap hao hact hz₀ haz =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have ha₁ : σ₁.pool.val a = none := FMap.not_mem_dom_iff.1 fun hm => hap (hsp.pool_sub_left hm)
    have ha₂ : a ∉ σ₂.pool.dom := fun hm => hap (hsp.pool_sub_right hm)
    have has : a ≠ s := fun e => ha₂ (e ▸ hsm₂)
    have hka₁ : σ₁.tok.val a = none := hsp.tok_left_none hz₀ haz
    have hka₂ : σ₂.tok.val a = none := hsp.tok_right_none hz₀ haz
    have hao₁ : σ₁.out.val a = none := FMap.not_mem_dom_iff.1 fun hm => hao (hsp.out_sub_left hm)
    have hsp' := (((hsp.setThr_right ha₁ hka₁ (κ (Sum.inr PUnit.unit)) pc).withTbl T').setThr_right
      hn₁ hk₁ (κ (Sum.inl a)) pp').setTok_right ha₁ hao₁ hka₁ Qf
    obtain ⟨z', hF'⟩ := hfit'
    obtain ⟨g₁', hside'⟩ := hsp'.side_exists hF'.prod
    -- the product of the second pool, without the run token of the child
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok a hside'
    rw [Cfg.tokPart_of (σ := ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s (κ (Sum.inl a))
      pp').setTok a Qf) (FMap.val_insert_self _ _ _)] at hjr
    rw [Cfg.dropTok_setTok (σ := (σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).setThr s
      (κ (Sum.inl a)) pp') hka₂ Qf] at hr
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨fr, hfr, hppfr⟩ := join_assoc (join_comm hsplit) hpR
    obtain ⟨R', hR', hpR'⟩ := Cfg.take_thr hr (FMap.val_insert_self _ _ _)
    have hR'' := Cfg.setThr_others.1 hR'
    have hput : BigJoin ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).part g)
        ((σ₂.setThr a (κ (Sum.inr PUnit.unit)) pc).slots.erase (.thr s)) fr := by
      rw [Cfg.slots_setThr, Cfg.part_setThr,
        Finset.erase_insert_of_ne (fun e => has (Slot.thr.inj e))]
      exact BigJoin.put (fun hm => ha₂ (Cfg.thr_mem_slots.1 (Finset.mem_of_mem_erase hm))) hR hfr
    obtain rfl := hR''.func hput
    have hact' : TAct sem σ₁.toTbl g₁ (.fork a Qf) T' r := by
      rw [hsp.tbl]
      exact hact.frame hppfr hpR'
    refine ⟨_, g₁', .node (.fork a Qf), σ₁.withTbl T',
      BStep.fork hs₂ hP hpc hsplit ha₂ (fun hm => hao (hsp.out_sub_right hm)) hact, hside',
      .node (.fork a Qf hact' (join_comm hjr)) ?_, hsp'⟩
    exact Finset.disjoint_singleton_left.2 fun hm =>
      (Finset.mem_union.1 hm).elim (fun h => hap (hsp.pool_sub_left h))
        (fun h => hao (hsp.out_sub_left h))
  | @stop κ p₀ Qf ht htok hth hpQ =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have htok₂ : σ₂.tok.val s = some Qf := (hsp.tok_right hsm₂).trans htok
    have hsp' := ((hsp.withTbl (σ.toTbl.thIns s (Qf, .stopped p))).dropThr_right hn₁).dropTok_right
      hk₁
    obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
    obtain ⟨r, hr, hjr⟩ := Cfg.bigJoin_dropTok s (Cfg.prod_dropThr.2 hR)
    rw [Cfg.tokPart_of (σ := σ₂.dropThr s) htok₂] at hjr
    obtain ⟨x, hx, hxr⟩ := join_assoc' hpR (join_comm hjr)
    have hth₁ : σ₁.th.val s = some (Qf, .running) := by rw [hsp.th_left]; exact hth
    have hact' : EAct sem σ₁.toTbl g₁ (.stop s p) (σ.toTbl.thIns s (Qf, .stopped p)) r := by
      refine .stop s Qf p hxr hth₁ ?_
      rw [hsp.tbl]
      exact .stop s Qf p hth hpQ hx
    exact ⟨_, r, .node (.stop s p), σ₁.withTbl _, BStep.stop hs₂ htok₂ hpQ, hr,
      .node hact' (Finset.disjoint_empty_left _), hsp'⟩
  | @stopRest κ p₀ r' Qf ht htok hpQ hth hr =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have htok₂ : σ₂.tok.val s = some Qf := (hsp.tok_right hsm₂).trans htok
    obtain ⟨pr₂, hpr₂, hj⟩ := join_assoc' hr (join_comm hsp.rest)
    have hsp' := ((hsp.dropThr_right hn₁).setRest_right (join_comm hj)).dropTok_right hk₁
    have hside₀ : BigJoin (((σ₂.dropThr s).setRest pr₂).part g) ((σ₂.dropThr s).setRest pr₂).slots
        g₁ := by
      rw [Cfg.slots_setRest, Cfg.slots_dropThr, Cfg.part_setRest, Cfg.part_dropThr,
        Function.update_comm (by simp : Slot.thr s ≠ Slot.rest)]
      exact bigJoin_merge (i := Slot.thr s) (j := Slot.rest) (Cfg.thr_mem_slots.2 hsm₂)
        Cfg.rest_mem_slots (by simp) hside (by rw [Cfg.part_thr_of hs₂]; exact hpr₂)
    obtain ⟨r, hr', hjr⟩ := Cfg.bigJoin_dropTok s hside₀
    rw [Cfg.tokPart_of (σ := (σ₂.dropThr s).setRest pr₂) htok₂] at hjr
    exact ⟨_, r, .node (.stop s p), σ₁, BStep.stopRest hs₂ htok₂ hpQ hpr₂, hr',
      .node (.gone s Qf p (join_comm hjr) (by rw [hsp.th_left]; exact hth) hpQ)
        (Finset.disjoint_empty_left _), hsp'⟩
  | @ret x p₀ ht =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    have hso : s ∉ σ.out.dom := fun hm =>
      Finset.disjoint_left.1 hF.out (FMap.mem_dom_of_eq_some hs) hm
    have ho₁ : σ₁.out.val s = none := FMap.not_mem_dom_iff.1 fun hm => hso (hsp.out_sub_left hm)
    have hsp' := (hsp.dropThr_right hn₁).putOut_right ho₁ hk₁ x p
    have hside' : BigJoin (((σ₂.dropThr s).putOut s x p).part g) ((σ₂.dropThr s).putOut s x p).slots
        g₁ := by
      rw [Cfg.slots_putOut, Cfg.slots_dropThr, Cfg.part_putOut, Cfg.part_dropThr]
      have h1 := BigJoin.move (k := Slot.out s) (Cfg.thr_mem_slots.2 hsm₂)
        (fun hm => hso (hsp.out_sub_right (Cfg.out_mem_slots.1 hm))) hside
      rwa [Cfg.part_thr_of hs₂] at h1
    exact ⟨_, g₁, .quiet, σ₁, BStep.ret hs₂, hside', .quiet rfl, hsp'⟩
  | @join a κ p₀ pq p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.join hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.join hact, hs', hm, hsp'⟩
  | @detach a κ p₀ p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.detach hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.detach hact, hs', hm, hsp'⟩
  | @newlock R κ p₀ r p' ℓ T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.newlock hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.newlock hact, hs', hm, hsp'⟩
  | @acquire ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.acquire hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.acquire hact, hs', hm, hsp'⟩
  | @release ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.release hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.release hact, hs', hm, hsp'⟩
  | @destroy ℓ κ p₀ r p' T' ht hact =>
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hs.symm.trans ht))
    obtain ⟨g₁', hs', hm, hsp'⟩ := split_right_node hsp hside hs₂ NodeOf.destroy hact hfit'
    exact ⟨_, g₁', _, _, BStep.node hs₂ NodeOf.destroy hact, hs', hm, hsp'⟩


variable {Y Z : Type u} [Nominal 𝔸 Y] [Nominal 𝔸 Z] {R : Discipline M sem Y}

omit [Nominal 𝔸 Z] in
/-- **A step of a thread of the pool beside `E`.**  It is a move of the environment that goes on. -/
theorem splitPeer (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D₁ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ : Finset 𝔸}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hs₂ : σ₂.pool.val s = some (c, p))
    (hsafe : R.ok Sp D₀ c p) (hdB : Disjoint B D₀) (hd₁ : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', (W3r M sem E d).b (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧ Split σ' ρ₁' σ₂' ∧
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ N ∧
      σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ σ₁.pool.dom ∪ σ₁.out.dom := by
  obtain ⟨σ₂', g₁', l, ρ₁', hb, hside', hmv, hsp'⟩ :=
    splitChecked hW hs hsp hside hF hsafe hdB hs₂
  obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv.rel hP.flip
  obtain ⟨z', hF'⟩ := hs.fits ⟨z, hF⟩
  have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
  exact ⟨σ₁', ρ₁', σ₂', g₁', EMove.mk hF₁ (RsThr.thr hl.flip (BsThr.mk hb hside')) hmZ
    ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩ hd₁, hP'.flip, hsp', hside', hb.ids, by
      rw [hmZ.ids.1]
      exact Finset.union_subset_union (Finset.Subset.refl _) hmZ.ids.2⟩

/-- A state of the pool that goes on with `d`, beside `E`, and a state of the pool `σ₁` beside the
environment that goes on.  The pool `ρ₁` is `σ₁` followed by `d`, and the pool beside `E` is `ρ₁` and the pool of
the environment, side by side.  The second state knows the names of the first, and at most the
names of the whole besides; the threads of `σ₁` are known. -/
def Forward (R : Discipline M sem Y) (E : Env 𝔸 W Fml Y)
    (d : Z → Tree (thrSigF 𝔸 Fml S).R Y) (u : Finset 𝔸 × Cfg 𝔸 S W Fml Y × E.Q)
    (v : Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Cfg 𝔸 S W Fml Y × Part 𝔸 W Fml × E.Q)) : Prop :=
  ∃ ρ₁ : Cfg 𝔸 S W Fml Y, PRel (Cont d) NoRes v.2.1 ρ₁ ∧
    JRel sem E (v.1, u.2.1, u.2.2) (v.1, ρ₁, v.2.2) ∧ u.1 ⊆ v.1 ∧
    (∀ z, FitsAt sem u.2.1 (E.part u.2.2) z → v.1 ⊆ u.1 ∪ supp z.1) ∧
    Checked R u.1 u.2.1 (E.part u.2.2) ∧ v.2.1.pool.dom ∪ v.2.1.out.dom ⊆ v.1

omit [Nominal 𝔸 Z] in
/-- **From the pool that goes on, to the pool beside the environment that goes on.**  A step of a
thread of the first is a step of the second; before it, a thread that has come to `ret` returns
and its result goes on. -/
theorem resumeChecked (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} :
    Sys.WSim (sys M sem E) (W3r M sem E d).joined (Forward R E d) (fun _ => 0) where
  step := by
    rintro u ⟨D₁, σ₁, σ₂, g₁, q'⟩ u' ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ hstep
    have hG' := Checked.estep hstep hG
    cases hstep with
    | @mk D σ σ' q s B N z hF hs hd =>
      cases hJ with
      | mk hsp hside hfit hsub hids =>
        have hD₁ : D₁ ⊆ D ∪ supp z.1 := hsubD z hF
        have hd₁ : Disjoint B (D₁ ∪ supp z.1) :=
          hd.mono_right (Finset.union_subset hD₁ Finset.subset_union_right)
        have hfit' : Fits sem σ' (E.part q) := hs.fits ⟨z, hF⟩
        have hsub' : ∀ D₂ : Finset 𝔸, D ⊆ D₂ → D₂ ⊆ D ∪ supp z.1 →
            D ∪ N ∪ supp z.1 ⊆ D₂ ∪ N ∪ supp z.1 ∧
            ∀ z₁ : Part 𝔸 W Fml, D₂ ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z.1 ∪ supp z₁.1 := by
          intro D₂ h1 h2
          refine ⟨Finset.union_subset_union_left (Finset.union_subset_union_left h1),
            fun z₁ a ha => ?_⟩
          have := @h2 a
          simp only [Finset.mem_union] at ha this ⊢
          tauto
        obtain ⟨⟨c, p⟩, hsc⟩ := FMap.mem_dom_iff.1 hs.mem_pool
        rcases hsp.pool.cases hsc with ⟨hs₁, -⟩ | ⟨hs₂, -⟩
        · -- a thread of the first pool
          obtain ⟨a, ha, hca⟩ := hP.thr' hs₁
          by_cases hret : ∃ y, a = Tree.ret y
          · -- it has come to `ret`: it returns, its result goes on, and it takes its step
            obtain ⟨y, rfl⟩ := hret
            obtain ⟨g₁', ha₁, hb₁, hP₂, hsp₂, hside₂⟩ := resume_norm D₁ hP hsp hside hF ha
            obtain rfl : c = d y := by
              rw [show c = Tree.bind (Tree.ret y) d from hca, Tree.ret_bind]
            have hD₂ : D₁ ∪ ∅ ∪ supp z.1 ∪ ∅ ∪ supp z.1 ⊆ D ∪ supp z.1 := by
              intro a ha
              have := @hD₁ a
              simp only [Finset.mem_union, Finset.notMem_empty, or_false] at ha this ⊢
              tauto
            obtain ⟨σ₁', ρ₁', σ₂', g₁'', hb₂, hP', hsp', hside', hids', hpool⟩ :=
              splitPeer hW (D₁ := D₁ ∪ ∅ ∪ supp z.1 ∪ ∅ ∪ supp z.1) hP₂ hsp₂ hside₂ hF hs
                (FMap.val_insert_self _ _ _) (hG.safe s _ p hsc)
                (hd.mono_right Finset.subset_union_left)
                (hd.mono_right (Finset.union_subset hD₂ Finset.subset_union_right))
            have hDD₂ : D ⊆ D₁ ∪ ∅ ∪ supp z.1 ∪ ∅ ∪ supp z.1 := fun a ha => by
              simp only [Finset.mem_union]
              exact Or.inl (Or.inl (Or.inl (Or.inl (hDD ha))))
            refine Or.inl ⟨_, _, Or.inl ha₁, Relation.ReflTransGen.head (Or.inr hb₁)
              (Relation.ReflTransGen.single (Or.inr hb₂)), ρ₁', hP',
              JRel.mk hsp' hside' hfit' (Finset.Subset.refl _) ?_, (hsub' _ hDD₂ hD₂).1,
              fun z₁ _ => (hsub' _ hDD₂ hD₂).2 z₁, hG', ?_⟩
            · have h2 : s ∈ D₁ := hpids (Finset.mem_union_left _ (FMap.mem_dom_of_eq_some ha))
              refine hids'.trans fun a ha => ?_
              have h1 := @hids a
              simp only [Cfg.setThr, Cfg.putTok, FMap.dom_insert, Finset.mem_union,
                Finset.mem_insert, Finset.notMem_empty, or_false] at ha h1 ⊢
              rcases ha with ((rfl | ha) | ha) | ha
              · exact Or.inl (Or.inl (Or.inl (Or.inl h2)))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (h1 (Or.inl ha)))))
              · exact Or.inl (Or.inl (Or.inl (Or.inl (h1 (Or.inr ha)))))
              · exact Or.inl (Or.inr ha)
            · refine hpool.trans fun a ha => ?_
              have h1 := @hpids a
              simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_union,
                Finset.mem_erase] at ha h1 ⊢
              exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (h1 (ha.imp And.right id)))))))
          · -- it takes its step
            obtain ⟨ρ₁', hs', hsp'⟩ := hs.split_left hsp hside hF hs₁
            obtain ⟨σ₁', hsZ, hP'⟩ := hs'.rel hP.flip (fun c₀ a₀ p₀ hc₀ ha₀ hcb => by
              obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (hc₀.symm.trans hs₁))
              obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ha₀.symm.trans ha))
              rw [show c₀ = Tree.bind a₀ d from hca] at hcb ⊢
              exact (head_cont d (fun e => hcb (by rw [e, Tree.bot_bind]))
                (fun y e => hret ⟨y, e⟩)).flip)
            have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
            refine Or.inl ⟨(D₁ ∪ N ∪ supp z.1, σ₁', (σ₂, g₁, q)), _,
              Or.inl (EStep.mk hF₁ hsZ hd₁), Relation.ReflTransGen.refl, ρ₁', hP'.flip,
              JRel.mk hsp' hside hfit' (Finset.Subset.refl _)
                (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
              (hsub' _ hDD hD₁).1, fun z₁ _ => (hsub' _ hDD hD₁).2 z₁, hG', ?_⟩
            exact hsZ.ids.trans ((Finset.union_subset_union_left hpids).trans
              Finset.subset_union_left)
        · -- a thread of the pool beside `E`
          obtain ⟨σ₁', ρ₁', σ₂', g₁', hb₂, hP', hsp', hside', hids', hpool⟩ :=
            splitPeer hW (D₁ := D₁) hP hsp hside hF hs hs₂ (hG.safe s c p hsc)
              (hd.mono_right Finset.subset_union_left) hd₁
          refine Or.inl ⟨_, _, Or.inr hb₂, Relation.ReflTransGen.refl, ρ₁', hP',
            JRel.mk hsp' hside' hfit' (Finset.Subset.refl _) ?_, (hsub' _ hDD hD₁).1,
            fun z₁ _ => (hsub' _ hDD hD₁).2 z₁, hG', ?_⟩
          · exact hids'.trans ((Finset.union_subset_union_left hids).trans
              Finset.subset_union_left)
          · exact hpool.trans (hpids.trans
              (Finset.subset_union_left.trans Finset.subset_union_left))
  move := by
    rintro u ⟨D₁, σ₁, σ₂, g₁, q₀⟩ acc u' ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ hmove
    have hG' := Checked.emove hmove hG
    cases hmove with
    | @mk D σ σ' q q' B N l z hF hmE hmv hfit' hd =>
      cases hJ with
      | mk hsp hside hfit hsub hids =>
        have hD₁ : D₁ ⊆ D ∪ supp z.1 := hsubD z hF
        have hd₁ : Disjoint B (D₁ ∪ supp z.1) :=
          hd.mono_right (Finset.union_subset hD₁ Finset.subset_union_right)
        have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
        have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D₁ ∪ N ∪ supp z.1 :=
          hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
        have hsub₁ : D ∪ N ∪ supp z.1 ⊆ D₁ ∪ N ∪ supp z.1 :=
          Finset.union_subset_union_left (Finset.union_subset_union_left hDD)
        have hsub₂ : ∀ z₁ : Part 𝔸 W Fml,
            D₁ ∪ N ∪ supp z.1 ⊆ D ∪ N ∪ supp z.1 ∪ supp z₁.1 := fun z₁ a ha => by
          have := @hD₁ a
          simp only [Finset.mem_union] at ha this ⊢
          tauto
        rcases hmv.split_env hfit' hsp hside with
          ⟨ρ₁', g₁', hsp', hside', hmv₁, hnew⟩ | ⟨s, x, r, r', rfl, ho₂, hr, hj, hsp', hside'⟩
        · obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv₁.rel hP.flip
          obtain ⟨z', hF'⟩ := hfit'
          refine ⟨acc, (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂, g₁', q')),
            EMove.mk hF₁ ⟨l, hl.flip, BsEnv.env hmE hnew hmv.ok hside'⟩ hmZ
              ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩ hd₁,
            fun h => h, ρ₁', hP'.flip, JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) hids',
            hsub₁, fun z₁ _ => hsub₂ z₁, hG', ?_⟩
          show σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ _
          rw [hmZ.ids.1]
          exact (Finset.union_subset_union (Finset.Subset.refl _) hmZ.ids.2).trans
            (hpids.trans (Finset.subset_union_left.trans Finset.subset_union_left))
        · refine ⟨acc, (D₁ ∪ N ∪ supp z.1, σ₁, ((σ₂.dropOut s).dropTok s, g₁, q')),
            EMove.mk hF₁ ⟨.quiet, .quiet, BsEnv.take hmE ho₂ hr hj hside'⟩ (Move.quiet rfl)
              ⟨z, hF₁⟩ hd₁,
            fun h => h, ρ₁, hP, JRel.mk hsp' hside' hfit' (Finset.Subset.refl _) ?_,
            hsub₁, fun z₁ _ => hsub₂ z₁, hG',
            hpids.trans (Finset.subset_union_left.trans Finset.subset_union_left)⟩
          exact (Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)).trans
            hids'
  bot := by
    rintro ⟨D, σ, q⟩ ⟨D₁, σ₁, σ₂, g₁, q₀⟩ ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ ⟨s, p, hs⟩
    cases hJ with
    | mk hsp hside hfit hsub hids =>
      rcases hsp.pool.cases hs with ⟨hs₁, -⟩ | ⟨hs₂, -⟩
      · obtain ⟨a, ha, hca⟩ := hP.thr' hs₁
        rcases Tree.cases a with rfl | ⟨y, rfl⟩ | ⟨α, κ, rfl⟩
        · exact ⟨_, Relation.ReflTransGen.refl, Or.inl ⟨s, p, ha⟩⟩
        · obtain ⟨z, hF⟩ := hG.fits
          obtain ⟨g₁', ha₁, hb₁, -, -, -⟩ := resume_norm (M := M) D₁ hP hsp hside hF ha
          refine ⟨_, Relation.ReflTransGen.head (Or.inl ha₁)
            (Relation.ReflTransGen.single (Or.inr hb₁)), Or.inr ⟨s, p, ?_⟩⟩
          have e : (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = d y := by
            rw [show (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = Tree.bind (Tree.ret y) d from hca,
              Tree.ret_bind]
          rw [e]
          exact FMap.val_insert_self _ _ _
        · have e : (⊥ : Tree (thrSigF 𝔸 Fml S).R Y) = Tree.bind (Tree.node α κ) d := hca
          rw [Tree.bind_node] at e
          exact (Tree.bot_ne_node _ _ e).elim
      · exact ⟨_, Relation.ReflTransGen.refl, Or.inr ⟨s, p, hs₂⟩⟩


end SSA.Pool.PoolTraces.Proofs
