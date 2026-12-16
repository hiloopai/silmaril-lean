module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolAdvance.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolAdvance.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  (M : Machine 𝔸 S W)

variable {M}

theorem LOut.proof_move (hW : NomSepAlg.W1 𝔸 W) {k : S.Kind} {v : S.Arg k} {h h' : W}
    {B : Finset 𝔸} {b : S.Ret k} (hL : M.LocalAct ⟨k, v⟩) (ho : M.LOut k v h B b h')
    {g₂ w₂ : W} (hj : Join h g₂ w₂) (hd : Disjoint B (supp g₂)) :
    ∃ w₂', Join h' g₂ w₂' ∧ M.ActStep ⟨k, v⟩ w₂ B b w₂' := by
  obtain ⟨g, w, w', hjw, ⟨O, hO, hmem, hsub, hdis⟩, hjw'⟩ := ho.out
  obtain ⟨w₂', O₂, hj₂', hO₂, hmem₂⟩ := hL.move ho.safe hjw hO hmem hsub
    (by rw [ActSig.supp_act]; exact ho.apart) hdis hjw' hj hd
  refine ⟨w₂', hj₂', O₂, hO₂, hmem₂, ?_, ?_⟩
  · intro a ha
    have h1 := hsub ha
    have h2 : a ∉ supp w := Finset.disjoint_left.1 hdis ha
    rw [supp_prod, hW _ _ _ hjw'] at h1
    rw [hW _ _ _ hjw] at h2
    rw [supp_prod, hW _ _ _ hj₂']
    simp only [Finset.mem_union] at h1 h2 ⊢
    tauto
  · rw [hW _ _ _ hj]
    exact Finset.disjoint_union_right.2
      ⟨hdis.mono_right (by rw [hW _ _ _ hjw]; exact Finset.subset_union_left), hd⟩

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

theorem Keeps.proof_join {B : Finset 𝔸} {g ga f x : Part 𝔸 W Fml} (hk : Keeps B g ga)
    (hj : Join g f x) (hB : Disjoint B (supp f.1)) :
    ∃ xa : Part 𝔸 W Fml, Join ga f xa ∧ xa.2 = x.2 := by
  obtain ⟨fw, hfw⟩ := hk.2 f.1 x.1 hj.1 hB
  refine ⟨(fw, x.2), ?_, rfl⟩
  have h2 : Join ga.2 f.2 x.2 := by
    rw [hk.1]
    exact hj.2
  exact ⟨hfw, h2⟩

theorem Cfg.proof_env_swap {σ : Cfg 𝔸 S W Fml X} {g e : Part 𝔸 W Fml} {s : Finset (Slot 𝔸)}
    (hs : Slot.env ∈ s) (h : BigJoin (σ.part g) s e) :
    ∃ Re, Join g Re e ∧ ∀ g' e', Join g' Re e' → BigJoin (σ.part g') s e' := by
  obtain ⟨Re, hRe, hj⟩ := h.take hs
  refine ⟨Re, hj, fun g' e' hj' => BigJoin.of_take hs ?_ hj'⟩
  rw [Cfg.part_env σ g g']
  exact hRe.congr fun i hi => (Function.update_of_ne (Finset.ne_of_mem_erase hi) _ _).symm

theorem FitsAt.proof_keeps (hW : NomSepAlg.W1 𝔸 W) {σ : Cfg 𝔸 S W Fml X} {g ga z : Part 𝔸 W Fml}
    {B H : Finset 𝔸} (hk : Keeps B g ga) (hsup : supp ga.1 ⊆ supp g.1 ∪ H)
    (hF : FitsAt sem σ g z) (hB : Disjoint B (supp z.1)) :
    ∃ za, FitsAt sem σ ga za ∧ za.2 = z.2 ∧ supp za.1 ⊆ supp z.1 ∪ H := by
  obtain ⟨Re, hj, hsw⟩ := Cfg.proof_env_swap Cfg.env_mem_slots hF.prod
  have hz : supp (𝔸 := 𝔸) z.1 = supp g.1 ∪ supp Re.1 := hW _ _ _ hj.1
  obtain ⟨za, hja, e⟩ := hk.proof_join hj
    (hB.mono_right (by rw [hz]; exact Finset.subset_union_right))
  refine ⟨za, ⟨hsw ga za hja, ?_, hF.good, hF.out⟩, e, ?_⟩
  · exact ⟨fun a => by rw [e]; exact hF.agree.hdls a, fun ℓ => by rw [e]; exact hF.agree.cells ℓ,
      fun a Q h => by rw [e]; exact hF.agree.runs a Q h,
      fun a Q p h => by rw [e]; exact hF.agree.stopped a Q p h⟩
  · rw [hW _ _ _ hja.1, hz]
    intro a ha
    have := @hsup a
    simp only [Finset.mem_union] at ha this ⊢
    tauto

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 X] in
theorem _root_.SSA.Machine.LOut.proof_keeps (hW : NomSepAlg.W1 𝔸 W) {k : S.Kind} {v : S.Arg k}
    {p R g ga : Part 𝔸 W Fml} {h' : W} {B : Finset 𝔸} {b : S.Ret k} (hL : M.LocalAct ⟨k, v⟩)
    (ho : M.LOut k v p.1 B b h') (hj : Join p R g) (hja : Join ((h', p.2) : Part 𝔸 W Fml) R ga)
    (hB : Disjoint B (supp R.1)) :
    Keeps B g ga ∧ supp (𝔸 := 𝔸) ga.1 ⊆ supp g.1 ∪ supp h' := by
  refine ⟨⟨join_func hja.2 hj.2, fun f fw hf hBf => ?_⟩, ?_⟩
  · obtain ⟨x, hx, hpx⟩ := join_assoc hj.1 hf
    obtain ⟨w₂', hj₂, -⟩ := ho.proof_move hW hL hpx
      (by rw [hW _ _ _ hx]; exact Finset.disjoint_union_right.2 ⟨hB, hBf⟩)
    obtain ⟨y, hy, hyf⟩ := join_assoc' hj₂ hx
    have e : y = ga.1 := join_func hy hja.1
    rw [e] at hyf
    exact ⟨w₂', hyf⟩
  · rw [hW _ _ _ hja.1, hW _ _ _ hj.1]
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto

omit [Nominal 𝔸 X] in
theorem Step.proof_keeps (hW : NomSepAlg.W1 𝔸 W) (hP : ∀ a, M.PersAct a) {σ σ' : Cfg 𝔸 S W Fml X}
    {g ga z : Part 𝔸 W Fml} {B₀ H : Finset 𝔸} {t : 𝔸} {B N : Finset 𝔸}
    (hk : Keeps B₀ g ga) (hsup : supp ga.1 ⊆ supp g.1 ∪ H)
    (h : Step M sem σ g t B N σ') (hF : FitsAt sem σ g z) (hB₀ : Disjoint B₀ (supp z.1))
    (hB₀' : ∀ z', BigJoin (σ'.part g) σ'.slots z' → Disjoint B₀ (supp z'.1))
    (hsafe : ∀ (k : S.Kind) (v : S.Arg k) κ p,
      σ.pool.val t = some (Tree.node ⟨.inl k, v⟩ κ, p) →
        M.step ⟨k, v⟩ p.1 ≠ none ∧ Disjoint B (supp v))
    (hBz : Disjoint B (supp z.1)) (hBH : Disjoint B H) :
    ∃ Na, Step M sem σ ga t B Na σ' ∧ Na ⊆ N ∪ supp z.1 ∪ H := by
  have hsub : N ⊆ N ∪ supp z.1 ∪ H := Finset.subset_union_left.trans Finset.subset_union_left
  cases h with
  | @base k v κ p e z₀ B b w' h' ht he hpe hact hj' =>
    obtain ⟨hnf, hdv⟩ := hsafe k v κ p ht
    obtain rfl : z₀ = z := (BigJoin.of_take
      (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some ht)) he
      (by rw [Cfg.part_thr_of ht]; exact hpe)).func hF.prod
    have henv : Slot.env ∈ σ.slots.erase (.thr t) :=
      Finset.mem_erase.2 ⟨by simp, Cfg.env_mem_slots⟩
    obtain ⟨Re, hgRe, hsw⟩ := Cfg.proof_env_swap henv he
    have hze : supp (𝔸 := 𝔸) z₀.1 = supp p.1 ∪ supp e.1 := hW _ _ _ hpe.1
    have hee : supp (𝔸 := 𝔸) e.1 = supp g.1 ∪ supp Re.1 := hW _ _ _ hgRe.1
    -- the rest, with the new part of the environment
    obtain ⟨ea, hgRea, -⟩ := hk.proof_join hgRe (hB₀.mono_right (by
      rw [hze, hee]
      exact Finset.subset_union_right.trans Finset.subset_union_right))
    have heea : supp (𝔸 := 𝔸) ea.1 = supp ga.1 ∪ supp Re.1 := hW _ _ _ hgRea.1
    -- the whole
    obtain ⟨x, hx, hgx⟩ := join_assoc hgRe (join_comm hpe)
    have hzx : supp (𝔸 := 𝔸) z₀.1 = supp g.1 ∪ supp x.1 := hW _ _ _ hgx.1
    obtain ⟨za, hgxa, -⟩ := hk.proof_join hgx
      (hB₀.mono_right (by rw [hzx]; exact Finset.subset_union_right))
    obtain ⟨y, hy, hyp⟩ := join_assoc' hgxa hx
    have ey : y = ea := join_func hy hgRea
    rw [ey] at hyp
    have hpea : Join p ea za := join_comm hyp
    have hzea : supp (𝔸 := 𝔸) za.1 = supp p.1 ∪ supp ea.1 := hW _ _ _ hpea.1
    -- the part after composes with the new rest
    obtain ⟨O, hO, hmem, hBsub, hBw⟩ := hact
    obtain ⟨x', hx', hgx'⟩ := join_assoc hgRe.1 (join_comm hj')
    have hz' : BigJoin ((σ.setThr t (κ b) (h', p.2)).part g) (σ.setThr t (κ b) (h', p.2)).slots
        ((w', z₀.2) : Part 𝔸 W Fml) :=
      BigJoin.of_take (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _)))
        (Cfg.setThr_others.2 he)
        (by rw [Cfg.part_thr_of (FMap.val_insert_self _ _ _)]; exact ⟨hj', hpe.2⟩)
    have hw' : Disjoint B₀ (supp w') := hB₀' _ hz'
    have hwx' : supp (𝔸 := 𝔸) w' = supp g.1 ∪ supp x' := hW _ _ _ hgx'
    obtain ⟨fw, hfw⟩ := hk.2 x' w' hgx'
      (hw'.mono_right (by rw [hwx']; exact Finset.subset_union_right))
    obtain ⟨y', hy', hy'h⟩ := join_assoc' hfw hx'
    have ey' : y' = ea.1 := join_func hy' hgRea.1
    rw [ey'] at hy'h
    have hj'a : Join h' ea.1 fw := join_comm hy'h
    -- the names
    have hea : supp (𝔸 := 𝔸) ea.1 ⊆ supp z₀.1 ∪ H := by
      rw [heea, hze, hee]
      intro a ha
      have := @hsup a
      simp only [Finset.mem_union] at ha this ⊢
      tauto
    have hBea : Disjoint B (supp ea.1) :=
      (Finset.disjoint_union_right.2 ⟨hBz, hBH⟩).mono_right hea
    obtain ⟨O₂, hO₂, hmem₂⟩ := (hP ⟨k, v⟩).move hnf hpe.1 hO hmem hBsub
      (by rw [ActSig.supp_act]; exact hdv) hBw hj' hpea.1 hj'a hBea
    have hw'e : supp (𝔸 := 𝔸) w' = supp h' ∪ supp e.1 := hW _ _ _ hj'
    have hfwe : supp (𝔸 := 𝔸) fw = supp h' ∪ supp ea.1 := hW _ _ _ hj'a
    have hBsub' : B ⊆ supp (b, fw) := by
      intro a ha
      have h1 := hBsub ha
      have h2 : a ∉ supp z₀.1 := Finset.disjoint_left.1 hBw ha
      rw [supp_prod, hw'e] at h1
      rw [hze] at h2
      rw [supp_prod, hfwe]
      simp only [Finset.mem_union] at h1 h2 ⊢
      tauto
    have hBza : Disjoint B (supp za.1) := by
      rw [hzea]
      exact Finset.disjoint_union_right.2
        ⟨hBz.mono_right (by rw [hze]; exact Finset.subset_union_left), hBea⟩
    refine ⟨_, Step.base ht (hsw ga ea hgRea) hpea ⟨O₂, hO₂, hmem₂, hBsub', hBza⟩ hj'a, ?_⟩
    intro a ha
    have h3 := @hea a
    rw [supp_prod, hfwe, hzea] at ha
    rw [supp_prod, hw'e, hze]
    rw [hze] at h3
    simp only [Finset.mem_union] at ha h3 ⊢
    tauto
  | @fork P Qf κ p pc pp pp' z₀ a T' ht hP' hpc hsplit ha hao hact hz₀ haz =>
    obtain rfl := hz₀.func hF.prod
    obtain ⟨za, hFa, e, -⟩ := FitsAt.proof_keeps hW hk hsup hF hB₀
    exact ⟨_, Step.fork ht hP' hpc hsplit ha hao hact hFa.prod (by rw [e]; exact haz), hsub⟩
  | stop h1 h2 h3 h4 => exact ⟨_, Step.stop h1 h2 h3 h4, hsub⟩
  | stopRest h1 h2 h3 h4 h5 => exact ⟨_, Step.stopRest h1 h2 h3 h4 h5, hsub⟩
  | ret h1 => exact ⟨_, Step.ret h1, hsub⟩
  | join h1 h2 => exact ⟨_, Step.join h1 h2, hsub⟩
  | detach h1 h2 => exact ⟨_, Step.detach h1 h2, hsub⟩
  | newlock h1 h2 => exact ⟨_, Step.newlock h1 h2, hsub⟩
  | acquire h1 h2 => exact ⟨_, Step.acquire h1 h2, hsub⟩
  | release h1 h2 => exact ⟨_, Step.release h1 h2, hsub⟩
  | destroy h1 h2 => exact ⟨_, Step.destroy h1 h2, hsub⟩

omit [Nominal 𝔸 X] in
theorem proof_side_keeps (hW : NomSepAlg.W1 𝔸 W) {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸}
    {b₀ : S.Ret k₀} {h' : W} (hL : M.LocalAct ⟨k₀, v₀⟩) {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸}
    {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p g g₁ ga : Part 𝔸 W Fml}
    (hs₂ : σ₂.pool.val s = some (c, p)) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (hside' : BigJoin ((σ₂.setThr s c' (h', p.2)).part g) (σ₂.setThr s c' (h', p.2)).slots ga)
    (ho : M.LOut k₀ v₀ p.1 B₀ b₀ h') (hB : Disjoint B₀ (supp g₁.1)) :
    Keeps B₀ g₁ ga ∧ supp (𝔸 := 𝔸) ga.1 ⊆ supp g₁.1 ∪ supp h' := by
  obtain ⟨R, hpR, hp'R⟩ := side_setThr hside hs₂ hside'
  exact ho.proof_keeps hW hL hpR hp'R
    (hB.mono_right (by rw [hW _ _ _ hpR.1]; exact Finset.subset_union_right))

omit [Nominal 𝔸 X] in
theorem proof_side_adv (hW : NomSepAlg.W1 𝔸 W) {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸}
    {b₀ : S.Ret k₀} {h' : W} (hL : M.LocalAct ⟨k₀, v₀⟩) {σ₂ : Cfg 𝔸 S W Fml X} {s : 𝔸}
    {c : Tree (thrSigF 𝔸 Fml S).R X} (c' : Tree (thrSigF 𝔸 Fml S).R X) {p g g₁ : Part 𝔸 W Fml}
    (hs₂ : σ₂.pool.val s = some (c, p)) (hside : BigJoin (σ₂.part g) σ₂.slots g₁)
    (ho : M.LOut k₀ v₀ p.1 B₀ b₀ h') (hB : Disjoint B₀ (supp g₁.1)) :
    ∃ w₂ : W, BigJoin ((σ₂.setThr s c' (h', p.2)).part g) (σ₂.setThr s c' (h', p.2)).slots
      ((w₂, g₁.2) : Part 𝔸 W Fml) := by
  obtain ⟨R, hR, hpR⟩ := Cfg.take_thr hside hs₂
  obtain ⟨w₂, hw₂, -⟩ := ho.proof_move hW hL hpR.1
    (hB.mono_right (by rw [hW _ _ _ hpR.1]; exact Finset.subset_union_right))
  exact ⟨w₂, BigJoin.of_take
    (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _)))
    (Cfg.setThr_others.2 hR)
    (by rw [Cfg.part_thr_of (FMap.val_insert_self _ _ _)]; exact ⟨hw₂, hpR.2⟩)⟩

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FitsAt.proof_supp_env (hW : NomSepAlg.W1 𝔸 W) {σ : Cfg 𝔸 S W Fml X} {g z : Part 𝔸 W Fml}
    (hF : FitsAt sem σ g z) : supp (𝔸 := 𝔸) g.1 ⊆ supp z.1 := by
  obtain ⟨R, -, hj⟩ := Cfg.take_env hF.prod
  rw [hW _ _ _ hj.1]
  exact Finset.subset_union_left

omit [Infinite 𝔸] in
theorem proof_names_sub {D Da N Na Z Za H B₀ : Finset 𝔸} (hDa : Da ⊆ D ∪ B₀)
    (hNa : Na ⊆ N ∪ Z ∪ H) (hza : Za ⊆ Z ∪ H) (hh : H ⊆ D ∪ B₀) :
    Da ∪ Na ∪ Za ⊆ D ∪ N ∪ Z ∪ B₀ := by
  intro a ha
  have h1 := @hDa a
  have h2 := @hza a
  have h3 := @hh a
  have h4 := @hNa a
  simp only [Finset.mem_union] at ha h1 h2 h3 h4 ⊢
  tauto

omit [Infinite 𝔸] in
theorem proof_names_disj {B D Da Z Za H B₀ : Finset 𝔸} (hDa : Da ⊆ D ∪ B₀) (hza : Za ⊆ Z ∪ H)
    (hh : H ⊆ D ∪ B₀) (hd : Disjoint B (D ∪ Z)) (hB : Disjoint B B₀) :
    Disjoint B (Da ∪ Za) := by
  rw [Finset.disjoint_left] at hd hB ⊢
  intro a ha hx
  have h0 := hd ha
  have h00 := hB ha
  have h1 := @hDa a
  have h2 := @hza a
  have h3 := @hh a
  simp only [Finset.mem_union] at hx h0 h1 h2 h3
  tauto

variable {E : Env 𝔸 W Fml X} {s : 𝔸} {k₀ : S.Kind} {v₀ : S.Arg k₀} {B₀ : Finset 𝔸}
  {b₀ : S.Ret k₀} {h' : W} {c' : Tree (thrSigF 𝔸 Fml S).R X}
  {u u' v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q)}

theorem AdvR.proof_step (hW : NomSepAlg.W1 𝔸 W) (hL : M.LocalAct ⟨k₀, v₀⟩) (hP : ∀ a, M.PersAct a)
    (hR : AdvR M E s k₀ v₀ B₀ b₀ h' c' u v) (hG : GoodRev M sem u.1 u.2.1 u.2.2.2.1)
    (hoff : ∀ z, FitsAt sem u.2.1 u.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hoff' : ∀ z, FitsAt sem u'.2.1 u'.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hfr : ∀ B, Disjoint B u.1 → B ⊆ u'.1 → Disjoint B B₀)
    (hs : (W3 M sem E).a u u') :
    ∃ v', (W3 M sem E).a v v' ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' u' v' := by
  cases hR with
  | @mk D Da σ₁ σ₂ g₁ ga q c p hs₂ hout hside hside' ho hDa hh' =>
    have hs' : EStep M sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
        (D, σ₁, (σ₂, g₁, q)) u' := hs
    cases hs' with
    | @mk _ _ σ₁' _ t B N z hF hst hd =>
      have hBz := hoff z hF
      obtain ⟨hk, hsup⟩ := proof_side_keeps hW hL hs₂ hside hside' ho
        (hBz.mono_right (hF.proof_supp_env hW))
      obtain ⟨za, hFa, -, hza⟩ := FitsAt.proof_keeps hW hk hsup hF hBz
      obtain ⟨z'', hF''⟩ := hst.fits ⟨z, hF⟩
      have hG' : GoodRev M sem D σ₁ g₁ := hG
      have hBB : Disjoint B B₀ := hfr B (hd.mono_right Finset.subset_union_left)
        (hst.made_subset.trans (Finset.subset_union_right.trans Finset.subset_union_left))
      obtain ⟨Na, hsta, hNa⟩ := Step.proof_keeps hW hP hk hsup hst hF hBz
        (fun z' hz' => by rw [hz'.func hF''.prod]; exact hoff' z'' hF'')
        (fun k v κ p₁ ht =>
          ⟨((hG'.safe t _ p₁ ht).unfold.base k v κ rfl emp p₁.1 (join_emp p₁.1)).1,
            (hd.mono_right Finset.subset_union_left).mono_right
              (supp_subset (Machine.supports_arg (S' := thrSigF 𝔸 Fml S) (k := Sum.inl k)
                (v := v) (Tree.supports_node_act (hG'.safe t _ p₁ ht).unfold.sup)))⟩)
        (hd.mono_right Finset.subset_union_right)
        ((Finset.disjoint_union_right.2
          ⟨hd.mono_right Finset.subset_union_left, hBB⟩).mono_right hh')
      have hda : Disjoint B (Da ∪ supp za.1) := proof_names_disj hDa hza hh' hd hBB
      refine ⟨(Da ∪ Na ∪ supp za.1, σ₁', (σ₂.setThr s c' (h', p.2), ga, q)),
        EStep.mk (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
          (q := (σ₂.setThr s c' (h', p.2), ga, q)) hFa hsta hda,
        AdvR.mk hs₂ hout hside hside' ho (proof_names_sub hDa hNa hza hh') (hh'.trans ?_)⟩
      exact Finset.union_subset_union_left
        (Finset.subset_union_left.trans Finset.subset_union_left)

omit [Nominal 𝔸 X] in
theorem AdvR.proof_move (hW : NomSepAlg.W1 𝔸 W) (hL : M.LocalAct ⟨k₀, v₀⟩)
    (hB : ∀ q B N l acc q', E.move q B N l acc q' → B ⊆ N)
    (hR : AdvR M E s k₀ v₀ B₀ b₀ h' c' u v)
    (hoff : ∀ z, FitsAt sem u.2.1 u.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hoff' : ∀ z, FitsAt sem u'.2.1 u'.2.2.2.1 z → Disjoint B₀ (supp z.1))
    (hfr : ∀ B, Disjoint B u.1 → B ⊆ u'.1 → Disjoint B B₀) {acc : Bool}
    (hm : (W3 M sem E).m u acc u') :
    ∃ v', (W3 M sem E).m v acc v' ∧ AdvR M E s k₀ v₀ B₀ b₀ h' c' u' v' := by
  cases hR with
  | @mk D Da σ₁ σ₂ g₁ ga q c p hs₂ hout hside hside' ho hDa hh' =>
    have hm' : EMove sem (fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
        (fun x B N l x' => BsEnv sem E x B N l acc x') (D, σ₁, (σ₂, g₁, q)) u' := hm
    cases hm' with
    | @mk _ _ σ₁' _ x' B N l z hF hmE hmv hfit' hd =>
      have hmE' : BsEnv sem E (σ₂, g₁, q) B N l acc x' := hmE
      cases hmE' with
      | @env _ _ g₁' _ q' _ _ _ _ hmq hnew hok hprod' =>
        obtain ⟨z', hF'⟩ := hfit'
        have hF₁ : FitsAt sem σ₁' g₁' z' := hF'
        have hmv₁ : Move sem σ₁ g₁ l σ₁' g₁' := hmv
        have hBz := hoff z hF
        have hBz' := hoff' z' hF₁
        -- the product of the pool of the thread after its step, with the new part of `E`
        obtain ⟨R', hR', hpR'⟩ := Cfg.take_thr hprod' hs₂
        have hR'z : supp (𝔸 := 𝔸) R'.1 ⊆ supp z'.1 := by
          refine Finset.Subset.trans ?_ (hF₁.proof_supp_env hW)
          rw [hW _ _ _ hpR'.1]
          exact Finset.subset_union_right
        obtain ⟨w₂, hw₂, -⟩ := ho.proof_move hW hL hpR'.1 (hBz'.mono_right hR'z)
        have hprod'a : BigJoin ((σ₂.setThr s c' (h', p.2)).part (E.part q'))
            (σ₂.setThr s c' (h', p.2)).slots ((w₂, g₁'.2) : Part 𝔸 W Fml) :=
          BigJoin.of_take
            (Cfg.thr_mem_slots.2 (FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _)))
            (Cfg.setThr_others.2 hR')
            (by rw [Cfg.part_thr_of (FMap.val_insert_self _ _ _)]; exact ⟨hw₂, hpR'.2⟩)
        obtain ⟨hk, hsup⟩ := proof_side_keeps hW hL hs₂ hside hside' ho
          (hBz.mono_right (hF.proof_supp_env hW))
        obtain ⟨hk', hsup'⟩ := proof_side_keeps hW hL hs₂ hprod' hprod'a ho
          (hBz'.mono_right (hF₁.proof_supp_env hW))
        obtain ⟨za, hFa, -, hza⟩ := FitsAt.proof_keeps hW hk hsup hF hBz
        obtain ⟨za', hFa', -, -⟩ := FitsAt.proof_keeps hW hk' hsup' hF₁ hBz'
        -- the move, with the new parts
        obtain ⟨φ, hφ, hGφ⟩ := Cfg.take_env hside
        obtain ⟨φ', hφ', hGφ'⟩ := Cfg.take_env hprod'
        have eφ : φ' = φ := (Cfg.env_others hφ').func hφ
        rw [eφ] at hGφ'
        obtain ⟨ψ, hψ, hGψ⟩ := Cfg.take_env hside'
        obtain ⟨ψ', hψ', hGψ'⟩ := Cfg.take_env hprod'a
        have eψ : ψ' = ψ := (Cfg.env_others hψ').func hψ
        rw [eψ] at hGψ'
        have hmva := (hmv₁.restrict hok hGφ hGφ').frame hGψ hGψ'
        have hdom : (σ₂.setThr s c' (h', p.2)).pool.dom = σ₂.pool.dom := by
          simp [Cfg.setThr, FMap.dom_insert,
            Finset.insert_eq_of_mem (FMap.mem_dom_of_eq_some hs₂)]
        have hnew' : ∀ l₀, l = .node l₀ → Disjoint l₀.new
            ((σ₂.setThr s c' (h', p.2)).pool.dom ∪ (σ₂.setThr s c' (h', p.2)).out.dom) := by
          intro l₀ e
          rw [hdom]
          exact hnew l₀ e
        have hBB : Disjoint B B₀ := hfr B (hd.mono_right Finset.subset_union_left)
          ((hB _ _ _ _ _ _ hmq).trans
            (Finset.subset_union_right.trans Finset.subset_union_left))
        have hda : Disjoint B (Da ∪ supp za.1) := proof_names_disj hDa hza hh' hd hBB
        refine ⟨(Da ∪ N ∪ supp za.1, σ₁', (σ₂.setThr s c' (h', p.2), (w₂, g₁'.2), q')),
          EMove.mk (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
            (q := (σ₂.setThr s c' (h', p.2), ga, q))
            (q' := (σ₂.setThr s c' (h', p.2), (w₂, g₁'.2), q')) hFa
            (BsEnv.env hmq hnew' hok hprod'a) hmva ⟨za', hFa'⟩ hda,
          AdvR.mk hs₂ hout hprod' hprod'a ho
            (proof_names_sub hDa (Finset.subset_union_left.trans Finset.subset_union_left) hza hh')
            (hh'.trans ?_)⟩
        exact Finset.union_subset_union_left
          (Finset.subset_union_left.trans Finset.subset_union_left)
      | @take _ _ _ q' _ _ _ s₁ x r r' hmq ho₂ hr hj hprod' =>
        rw [hout s₁] at ho₂
        cases ho₂

end Pool

end SSA
