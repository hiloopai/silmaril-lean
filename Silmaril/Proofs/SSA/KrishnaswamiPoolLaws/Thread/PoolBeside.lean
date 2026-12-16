module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolBeside.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolBeside.lean
   Revision 0073283811a26494f0d9949b79fb87b73d97a6fe. See docs/ssa/ssa-v2/krishnaswami-pool-laws.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 X] in
theorem BStep.proof_ids_new {σ₂ σ₂' : Cfg 𝔸 S W Fml X} {s : 𝔸} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X}
    (h : BStep M sem σ₂ s B N l σ₂') :
    σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ B := by
  intro a ha
  cases h with
  | base hs₂ _ _ _ _ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
    rcases ha with (rfl | ha) | ha <;> tauto
  | fork hs₂ _ _ _ _ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    simp only [Cfg.setThr, Cfg.setTok, FMap.dom_insert, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton] at ha ⊢
    rcases ha with (rfl | rfl | ha) | ha <;> tauto
  | stop hs₂ _ _ =>
    simp only [Cfg.dropThr, Cfg.dropTok, FMap.dom_erase, Finset.mem_union, Finset.mem_erase]
      at ha ⊢
    tauto
  | stopRest hs₂ _ _ _ =>
    simp only [Cfg.dropThr, Cfg.dropTok, Cfg.setRest, FMap.dom_erase, Finset.mem_union,
      Finset.mem_erase] at ha ⊢
    tauto
  | ret hs₂ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    simp only [Cfg.dropThr, Cfg.putOut, FMap.dom_erase, FMap.dom_insert, Finset.mem_union,
      Finset.mem_erase, Finset.mem_insert] at ha ⊢
    rcases ha with ha | rfl | ha <;> tauto
  | node hs₂ _ _ =>
    have hsm := FMap.mem_dom_of_eq_some hs₂
    simp only [Cfg.setThr, FMap.dom_insert, Finset.mem_union, Finset.mem_insert] at ha ⊢
    rcases ha with (rfl | ha) | ha <;> tauto

section Sims

variable {E : Env 𝔸 W Fml X}

theorem proof_split_step (hW : NomSepAlg.W1 𝔸 W) {D : Finset 𝔸} {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X}
    {g₁ z : Part 𝔸 W Fml} {q : E.Q} {s : 𝔸} {B N : Finset 𝔸}
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hd : Disjoint B (D ∪ supp z.1))
    (hthr : ∀ c p, σ₂.pool.val s = some (c, p) →
      (∀ (k : S.Kind) (v : S.Arg k)
        (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R X),
        c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none) ∧ Supports (↑D : Set 𝔸) c) :
    ∃ σ₁' σ₂' g₁',
      (W3 M sem E).joined.step (D, σ₁, (σ₂, g₁, q)) (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q) (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      (s ∈ σ₁.pool.dom → σ₂' = σ₂) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ B := by
  have hF₁ := hsp.fitsAt_left hside hF
  have hfit' : Fits sem σ' (E.part q) := hs.fits ⟨z, hF⟩
  obtain ⟨⟨c, p⟩, hsc⟩ := FMap.mem_dom_iff.1 hs.mem_pool
  rcases hsp.pool.cases hsc with ⟨hs₁, -⟩ | ⟨hs₂, hn₁⟩
  · obtain ⟨σ₁', hs', hsp'⟩ := hs.split_left hsp hside hF hs₁
    exact ⟨σ₁', σ₂, g₁,
      Or.inl (EStep.mk
        (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
        (q := (σ₂, g₁, q)) hF₁ hs' hd),
      JRel.mk hsp' hside hfit' (Finset.Subset.refl _)
        (hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)),
      fun _ => rfl, Finset.subset_union_left⟩
  · obtain ⟨σ₂', g₁', l, σ₁', hb, hside', hmv, hsp'⟩ :=
      hs.split_right_of hW hsp hside hF (hthr c p hs₂).1 (hthr c p hs₂).2
        (hd.mono_right Finset.subset_union_left) hs₂
    obtain ⟨z', hF'⟩ := hfit'
    refine ⟨σ₁', σ₂', g₁',
      Or.inr (EMove.mk
        (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
        (q := (σ₂, g₁, q)) (q' := (σ₂', g₁', q)) hF₁ (BsThr.mk hb hside') hmv
        ⟨z', hsp'.fitsAt_left hside' hF'⟩ hd),
      JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) ?_,
      fun hm => absurd hn₁ ((σ₁.pool.hdom s).1 hm), hb.proof_ids_new⟩
    intro a ha
    have h1 := hb.ids ha
    have h2 := @hids a
    simp only [Finset.mem_union] at h1 h2 ⊢
    tauto

omit [Nominal 𝔸 X] in
theorem proof_split_move {D : Finset 𝔸} {σ σ' σ₁ σ₂ : Cfg 𝔸 S W Fml X} {g₁ z : Part 𝔸 W Fml}
    {q q' : E.Q} {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool}
    (hsp : Split σ σ₁ σ₂) (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁)
    (hids : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D) (hF : FitsAt sem σ (E.part q) z)
    (hmE : E.move q B N l acc q') (hmv : Move sem σ (E.part q) l σ' (E.part q'))
    (hfit' : Fits sem σ' (E.part q')) (hd : Disjoint B (D ∪ supp z.1)) :
    ∃ σ₁' σ₂' g₁',
      (W3 M sem E).joined.move (D, σ₁, (σ₂, g₁, q)) acc
        (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q')) ∧
      JRel sem E (D ∪ N ∪ supp z.1, σ', q') (D ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q')) ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom := by
  have hF₁ := hsp.fitsAt_left hside hF
  have hids' : σ₂.pool.dom ∪ σ₂.out.dom ⊆ D ∪ N ∪ supp z.1 :=
    hids.trans (Finset.subset_union_left.trans Finset.subset_union_left)
  rcases hmv.split_env hfit' hsp hside with
    ⟨σ₁', g₁', hsp', hside', hmv₁, hnew⟩ | ⟨s, x, r, r', rfl, ho₂, hr, hj, hsp', hside'⟩
  · obtain ⟨z', hF'⟩ := hfit'
    exact ⟨σ₁', σ₂, g₁',
      EMove.mk (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
        (q := (σ₂, g₁, q)) (q' := (σ₂, g₁', q')) hF₁ (BsEnv.env hmE hnew hmv.ok hside')
        hmv₁ ⟨z', hsp'.fitsAt_left hside' hF'⟩ hd,
      JRel.mk hsp' hside' ⟨z', hF'⟩ (Finset.Subset.refl _) hids', Finset.Subset.refl _⟩
  · have hsub : ((σ₂.dropOut s).dropTok s).pool.dom ∪ ((σ₂.dropOut s).dropTok s).out.dom ⊆
        σ₂.pool.dom ∪ σ₂.out.dom :=
      Finset.union_subset_union (Finset.Subset.refl _) (Finset.erase_subset _ _)
    exact ⟨σ₁, (σ₂.dropOut s).dropTok s, g₁,
      EMove.mk (part := fun x : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => x.2.1)
        (q := (σ₂, g₁, q)) (q' := ((σ₂.dropOut s).dropTok s, g₁, q')) hF₁
        (BsEnv.take hmE ho₂ hr hj hside')
        (Move.quiet rfl) ⟨z, hF₁⟩ hd,
      JRel.mk hsp' hside' hfit' (Finset.Subset.refl _) (hsub.trans hids'), hsub⟩

theorem proof_split_sim_sound_via_parts (hW : NomSepAlg.W1 𝔸 W) :
    Sys.Sim (sys M sem E) (W3 M sem E).joined
      (fun u v => JRel sem E u v ∧ u.1 = v.1 ∧ Sound M sem E u) where
  step := by
    rintro _ _ u' ⟨hJ, hD, hG⟩ hstep
    cases hJ with
    | @mk D D₁ σ σ₁ σ₂ g₁ q hsp hside hfit hsub hids =>
      obtain rfl : D = D₁ := hD
      have hG' := hG.step hstep
      cases hstep with
      | @mk _ _ σ' _ s B N z hF hs hd =>
        obtain ⟨σ₁', σ₂', g₁', hv, hJ', -, -⟩ := proof_split_step hW hsp hside hids hF hs hd
          fun c p hs₂ => ⟨fun k v κ e => by
            subst e
            exact not_thrFault_step (hG.thread (hsp.pool.right hs₂)).1,
            (hG.thread (hsp.pool.right hs₂)).2⟩
        exact ⟨_, hv, hJ', rfl, hG'⟩
  move := by
    rintro _ _ acc u' ⟨hJ, hD, hG⟩ hmove
    cases hJ with
    | @mk D D₁ σ σ₁ σ₂ g₁ q hsp hside hfit hsub hids =>
      obtain rfl : D = D₁ := hD
      have hG' := hG.move hmove
      cases hmove with
      | @mk _ _ σ' _ q' B N l z hF hmE hmv hfit' hd =>
        obtain ⟨σ₁', σ₂', g₁', hv, hJ', -⟩ := proof_split_move hsp hside hids hF hmE hmv hfit' hd
        exact ⟨acc, _, hv, fun h => h, hJ', rfl, hG'⟩
  bot := by
    rintro _ _ ⟨hJ, -, -⟩ hb
    cases hJ with
    | mk hsp _ _ _ _ => exact hsp.atBot_iff.1 hb

end Sims

end Pool

end SSA
