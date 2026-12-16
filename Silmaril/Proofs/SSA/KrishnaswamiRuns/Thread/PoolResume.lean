module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolResume.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolResume.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}

variable {Y Z : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

omit [Nominal 𝔸 Z] in
theorem proof_resume_split_b_of (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} {D₁ : Finset 𝔸} {σ σ' : Cfg 𝔸 S W Fml Y} {q : E.Q}
    {σ₁ : Cfg 𝔸 S W Fml Z} {ρ₁ σ₂ : Cfg 𝔸 S W Fml Y} {g₁ z : Part 𝔸 W Fml} {s : 𝔸}
    {B N : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R Y} {p : Part 𝔸 W Fml}
    {D₀ : Finset 𝔸}
    (hP : PRel (Cont d) NoRes σ₁ ρ₁) (hsp : Split σ ρ₁ σ₂)
    (hside : BigJoin (σ₂.part (E.part q)) σ₂.slots g₁) (hF : FitsAt sem σ (E.part q) z)
    (hs : Step M sem σ (E.part q) s B N σ') (hs₂ : σ₂.pool.val s = some (c, p))
    (hnofault : ∀ (k : S.Kind) (v : S.Arg k)
      (κ : (thrSigF 𝔸 Fml S).R ⟨.inl k, v⟩ → Tree (thrSigF 𝔸 Fml S).R Y),
      c = Tree.node ⟨.inl k, v⟩ κ → M.step ⟨k, v⟩ p.1 ≠ none)
    (hsup : Supports (↑D₀ : Set 𝔸) c) (hdB : Disjoint B D₀) (hd₁ : Disjoint B (D₁ ∪ supp z.1)) :
    ∃ σ₁' ρ₁' σ₂' g₁', (W3r M sem E d).b (D₁, σ₁, (σ₂, g₁, q))
        (D₁ ∪ N ∪ supp z.1, σ₁', (σ₂', g₁', q)) ∧
      PRel (Cont d) NoRes σ₁' ρ₁' ∧ Split σ' ρ₁' σ₂' ∧
      BigJoin (σ₂'.part (E.part q)) σ₂'.slots g₁' ∧
      σ₂'.pool.dom ∪ σ₂'.out.dom ⊆ σ₂.pool.dom ∪ σ₂.out.dom ∪ N ∧
      σ₁'.pool.dom ∪ σ₁'.out.dom ⊆ σ₁.pool.dom ∪ σ₁.out.dom := by
  obtain ⟨σ₂', g₁', l, ρ₁', hb, hside', hmv, hsp'⟩ :=
    hs.split_right_of hW hsp hside hF hnofault hsup hdB hs₂
  obtain ⟨l', σ₁', hmZ, hP', hl⟩ := hmv.rel hP.flip
  obtain ⟨z', hF'⟩ := hs.fits ⟨z, hF⟩
  have hF₁ : FitsAt sem σ₁ g₁ z := hP.fitsAt_iff.1 (hsp.fitsAt_left hside hF)
  exact ⟨σ₁', ρ₁', σ₂', g₁', EMove.mk hF₁ (RsThr.thr hl.flip (BsThr.mk hb hside')) hmZ
    ⟨z', hP'.fitsAt (hsp'.fitsAt_left hside' hF')⟩ hd₁, hP'.flip, hsp', hside', hb.ids, by
      rw [hmZ.ids.1]
      exact Finset.union_subset_union (Finset.Subset.refl _) hmZ.ids.2⟩

omit [Nominal 𝔸 Z] in
theorem proof_resume_split_sound (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} :
    Sys.WSim (sys M sem E) (W3r M sem E d).joined (FRelOf sem E (Sound M sem E) d) (fun _ => 0) where
  step := by
    rintro u ⟨D₁, σ₁, σ₂, g₁, q'⟩ u' ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ hstep
    have hG' := hG.step hstep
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
              proof_resume_split_b_of hW (D₁ := D₁ ∪ ∅ ∪ supp z.1 ∪ ∅ ∪ supp z.1) hP₂ hsp₂ hside₂ hF hs
                (FMap.val_insert_self _ _ _)
                (fun k v κ e => not_thrFault_step (e ▸ (hG.thread hsc).1)) (hG.thread hsc).2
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
            proof_resume_split_b_of hW (D₁ := D₁) hP hsp hside hF hs hs₂
              (fun k v κ e => not_thrFault_step (e ▸ (hG.thread hsc).1)) (hG.thread hsc).2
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
    have hG' := hG.move hmove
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
        · obtain ⟨z, hF⟩ := hG.here.fits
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

omit [Nominal 𝔸 Z] in
theorem proof_resume_split_via_sound (hW : NomSepAlg.W1 𝔸 W) {E : Env 𝔸 W Fml Y}
    {d : Z → Tree (thrSigF 𝔸 Fml S).R Y} :
    Sys.WSim (sys M sem E) (W3r M sem E d).joined (FRelGood M sem E d) (fun _ => 0) :=
  (proof_resume_split_sound hW).sub
    (fun _ _ ⟨ρ₁, hP, hJ, hDD, hsubD, hG, hpids⟩ => ⟨ρ₁, hP, hJ, hDD, hsubD, GoodRev.sound hG, hpids⟩)
    fun _ _ _ _ ⟨_, _, _, _, _, hG, _⟩ ht ⟨ρ₁, hP, hJ, hDD, hsubD, _, hpids⟩ =>
      ⟨ρ₁, hP, hJ, hDD, hsubD, GoodRev.reach (Relation.ReflTransGen.single ht) hG, hpids⟩

end Pool

end SSA
