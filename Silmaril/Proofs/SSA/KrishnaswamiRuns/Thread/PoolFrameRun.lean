module

public import Silmaril.SSA.KrishnaswamiRuns.Thread.PoolFrameRun.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Thread/PoolFrameRun.lean
   Revision 5f29657e4c03b9bd407e591ba9a912bad3c82c35. See docs/ssa/ssa-v2/krishnaswami-runs.md. -/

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

section Sims

variable {E : Env 𝔸 W Fml X} {t : 𝔸} {f : Part 𝔸 W Fml}

variable {I : Finset 𝔸 → Cfg 𝔸 S W Fml X → E.Q × Option (Part 𝔸 W Fml) →
  Tree (thrSigF 𝔸 Fml S).R X → Part 𝔸 W Fml → Prop}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] in
theorem FrRelOf.proof_atBot_iff {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrRelOf E t f I u v) : u.2.1.AtBot ↔ v.2.1.AtBot := by
  cases h with
  | @thr D σ q c p pf gf ht hpf hgf hsafe =>
    constructor
    · rintro ⟨a, r, ha⟩
      by_cases hat : a = t
      · subst hat
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj ((FMap.val_insert_self _ _ _).symm.trans ha))
        exact ⟨a, p, ht⟩
      · exact ⟨a, r, (FMap.val_insert_of_ne _ hat _).symm.trans ha⟩
    · rintro ⟨a, r, ha⟩
      by_cases hat : a = t
      · subst hat
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ha))
        exact ⟨a, pf, FMap.val_insert_self _ _ _⟩
      · exact ⟨a, r, (FMap.val_insert_of_ne _ hat _).trans ha⟩
  | out _ _ _ => exact Iff.rfl
  | done => exact Iff.rfl

theorem proof_frame_sim_of (hI : FrInv M sem E t f I) :
    Sys.Sim (sys M sem E) (sys M sem (E.framed sem t f)) (FrRelOf E t f I) where
  step := by
    rintro _ _ u' hR hstep
    cases hR with
    | @thr D σ q c p pf gf ht hpf hgf hsafe =>
      cases hstep with
      | @mk _ _ σf' _ s B N z hF hs hd =>
        have hF' : FitsAt sem σ gf z := (fitsAt_thr_iff ht hpf hgf).1 hF
        by_cases hst : s = t
        · subst hst
          by_cases hret : ∃ x, c = Tree.ret x
          · obtain ⟨x, rfl⟩ := hret
            obtain ⟨rfl, rfl, rfl⟩ := hs.ret_inv (FMap.val_insert_self _ _ _)
            refine ⟨(D ∪ ∅ ∪ supp z.1, (σ.dropThr s).putOut s x p, (q, some gf)),
              EStep.mk (part := (E.framed sem s f).part) (q := (q, some gf)) hF' (Step.ret ht) hd,
              ?_⟩
            rw [Cfg.ret_frame_eq σ s _ x p pf]
            exact FrRelOf.out (FMap.val_insert_self _ _ _) hpf hgf
          · have hret' : ∀ x, c ≠ Tree.ret x := fun x e => hret ⟨x, e⟩
            have hU := hI.unfold hsafe hF' ht
            have hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
              fun κ e => (hU.stop κ e).elim
            obtain ⟨σ', c', p', pf', hs', ht', hpf', rfl, -⟩ :=
              hs.unframe_of ht hpf hgf hF' hU (hd.mono_right Finset.subset_union_left) hret' hstop
            exact ⟨(_, σ', (q, some gf)),
              EStep.mk (part := (E.framed sem s f).part) (q := (q, some gf)) hF' hs' hd,
              FrRelOf.thr ht' hpf' hgf (hI.self hsafe hF' ht hs' hd hret' ht')⟩
        · obtain ⟨σ', hs', rfl, ht'⟩ := hs.thr_down ht hpf hgf hst
          exact ⟨(_, σ', (q, some gf)),
            EStep.mk (part := (E.framed sem t f).part) (q := (q, some gf)) hF' hs' hd,
            FrRelOf.thr ht' hpf hgf (hI.step hsafe
              (EStep.mk (part := (E.framed sem t f).part) (q := (q, some gf)) hF' hs' hd))⟩
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hstep with
      | @mk _ _ σf' _ s B N z hF hs hd =>
        have hF' : FitsAt sem σ gf z := (fitsAt_out_iff ht hpf hgf).1 hF
        have hst : s ≠ t := fun e =>
          Finset.disjoint_left.1 hF.out hs.mem_pool (e ▸ Finset.mem_insert_self _ _)
        obtain ⟨σ', hs', rfl, ht'⟩ := hs.out_down ht hpf hgf hst
        exact ⟨(_, σ', (q, some gf)),
          EStep.mk (part := (E.framed sem t f).part) (q := (q, some gf)) hF' hs' hd,
          FrRelOf.out ht' hpf hgf⟩
    | done =>
      cases hstep with
      | mk hF hs hd =>
        exact ⟨_, EStep.mk (part := (E.framed sem t f).part) (q := (_, none)) hF hs hd, FrRelOf.done⟩
  move := by
    rintro _ _ acc u' hR hmove
    cases hR with
    | @thr D σ q c p pf gf ht hpf hgf hsafe =>
      cases hmove with
      | @mk _ _ σf' _ q' B N l z hF hm hmv hfit hd =>
        have hF' : FitsAt sem σ gf z := (fitsAt_thr_iff ht hpf hgf).1 hF
        obtain ⟨σ', hmv', rfl, ht'⟩ := hmv.thr_down ht
        obtain ⟨z', hfitz⟩ := hfit
        obtain ⟨gf', hgf'⟩ := hfitz.join_of_thr (FMap.val_insert_self _ _ _) hpf
        have hl : ∀ y r o, l ≠ .cont t y r o := by
          rintro y r o rfl
          exact Finset.disjoint_left.1 hF.out (Finset.mem_insert_self _ _)
            (FMap.mem_dom_of_eq_some hmv.cont_inv.1)
        have hmV : (sys M sem (E.framed sem t f)).move (D, σ, (q, some gf)) acc
            (D ∪ N ∪ supp z.1, σ', (q', some gf')) :=
          EMove.mk (part := (E.framed sem t f).part) (q := (q, some gf)) (q' := (q', some gf'))
            hF' (FrMove.keep hm hgf' hl hmv.ok) (hmv'.frame hgf hgf')
            ⟨z', (fitsAt_thr_iff ht' hpf hgf').1 hfitz⟩ hd
        exact ⟨acc, (_, σ', (q', some gf')), hmV, fun h => h,
          FrRelOf.thr ht' hpf hgf' (hI.move hsafe hmV)⟩
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hmove with
      | @mk _ _ σf' _ q' B N l z hF hm hmv hfit hd =>
        have hF' : FitsAt sem σ gf z := (fitsAt_out_iff ht hpf hgf).1 hF
        by_cases hl : ∃ y r o, l = .cont t y r o
        · obtain ⟨y, r, o, rfl⟩ := hl
          obtain ⟨ho, rfl, ⟨r', hr, hj⟩, rfl⟩ := hmv.cont_inv
          obtain ⟨rfl, rfl⟩ :=
            Prod.mk.inj (Option.some.inj ((FMap.val_insert_self _ _ _).symm.trans ho))
          have hr' : Join pf (σ.tokPart t) r' := hr
          obtain ⟨p', hp', hp'f⟩ := join_xchg hpf hr'
          obtain ⟨x', hx', hj'⟩ := join_assoc' hj (join_comm hp'f)
          obtain rfl := join_func hgf hx'
          rw [Cfg.dropOut_putOut_self] at hfit ⊢
          exact ⟨acc, (_, (σ.dropOut t).dropTok t, (q', none)),
            EMove.mk (part := (E.framed sem t f).part) (q := (q, some gf)) (q' := (q', none))
              hF' (FrMove.give hm hpf) (Move.cont ht hp' hj') hfit hd,
            fun h => h, FrRelOf.done⟩
        · have hl' : ∀ y r o, l ≠ .cont t y r o := fun y r o e => hl ⟨y, r, o, e⟩
          obtain ⟨σ', hmv', rfl, ht'⟩ := hmv.out_down ht hl'
          obtain ⟨z', hfitz⟩ := hfit
          obtain ⟨gf', hgf'⟩ := hfitz.join_of_out (FMap.val_insert_self _ _ _) hpf
          exact ⟨acc, (_, σ', (q', some gf')),
            EMove.mk (part := (E.framed sem t f).part) (q := (q, some gf)) (q' := (q', some gf'))
              hF' (FrMove.keep hm hgf' hl' hmv.ok) (hmv'.frame hgf hgf')
              ⟨z', (fitsAt_out_iff ht' hpf hgf').1 hfitz⟩ hd,
            fun h => h, FrRelOf.out ht' hpf hgf'⟩
    | done =>
      cases hmove with
      | mk hF hm hmv hfit hd =>
        exact ⟨acc, _,
          EMove.mk (part := (E.framed sem t f).part) (q := (_, none)) (q' := (_, none))
            hF (FrMove.free hm) hmv hfit hd,
          fun h => h, FrRelOf.done⟩
  bot := fun _ _ hR hb => hR.proof_atBot_iff.1 hb

theorem proof_unframe_sim_of (hI : FrInv M sem E t f I) :
    Sys.Sim (sys M sem (E.framed sem t f)) (sys M sem E) (fun v u => FrRelOf E t f I u v) where
  step := by
    rintro _ _ v' hR hstep
    cases hR with
    | @thr D σ q c p pf gf ht hpf hgf hsafe =>
      cases hstep with
      | @mk _ _ σ' _ s B N z hF hs hd =>
        have hF₀ : FitsAt sem σ gf z := hF
        have hs₀ : Step M sem σ gf s B N σ' := hs
        have hFf : FitsAt sem (σ.setThr t c pf) (E.part q) z := (fitsAt_thr_iff ht hpf hgf).2 hF₀
        by_cases hst : s = t
        · subst hst
          by_cases hret : ∃ x, c = Tree.ret x
          · obtain ⟨x, rfl⟩ := hret
            obtain ⟨rfl, rfl, rfl⟩ := hs₀.ret_inv ht
            refine ⟨(D ∪ ∅ ∪ supp z.1, ((σ.setThr s (Tree.ret x) pf).dropThr s).putOut s x pf, q),
              EStep.mk hFf (Step.ret (FMap.val_insert_self _ _ _)) hd, ?_⟩
            rw [Cfg.ret_frame_eq σ s _ x p pf]
            exact FrRelOf.out (FMap.val_insert_self _ _ _) hpf hgf
          · have hret' : ∀ x, c ≠ Tree.ret x := fun x e => hret ⟨x, e⟩
            have hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
              fun κ e => ((hI.unfold hsafe hF₀ ht).stop κ e).elim
            obtain ⟨c', p', pf', ht', hpf', hs'⟩ :=
              hs₀.frame_of_fits ⟨z, hF₀⟩ ht hpf hgf hret' hstop
            exact ⟨(_, σ'.setThr s c' pf', q), EStep.mk hFf hs' hd,
              FrRelOf.thr ht' hpf' hgf (hI.self hsafe hF₀ ht hs₀ hd hret' ht')⟩
        · obtain ⟨hs', ht'⟩ := hs₀.thr_up ht hpf hgf hst
          exact ⟨(_, σ'.setThr t c pf, q), EStep.mk hFf hs' hd,
            FrRelOf.thr ht' hpf hgf (hI.step hsafe
              (EStep.mk (part := (E.framed sem t f).part) (q := (q, some gf)) hF₀ hs₀ hd))⟩
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hstep with
      | @mk _ _ σ' _ s B N z hF hs hd =>
        have hF₀ : FitsAt sem σ gf z := hF
        have hs₀ : Step M sem σ gf s B N σ' := hs
        have hFf : FitsAt sem (σ.putOut t x pf) (E.part q) z := (fitsAt_out_iff ht hpf hgf).2 hF₀
        have hst : s ≠ t := fun e =>
          Finset.disjoint_left.1 hF₀.out hs₀.mem_pool (e ▸ FMap.mem_dom_of_eq_some ht)
        obtain ⟨hs', ht'⟩ := hs₀.out_up ht hpf hgf hst
        exact ⟨(_, σ'.putOut t x pf, q), EStep.mk hFf hs' hd, FrRelOf.out ht' hpf hgf⟩
    | done =>
      cases hstep with
      | mk hF hs hd => exact ⟨_, EStep.mk (part := E.part) hF hs hd, FrRelOf.done⟩
  move := by
    rintro _ _ acc v' hR hmove
    cases hR with
    | @thr D σ q c p pf gf ht hpf hgf hsafe =>
      cases hmove with
      | @mk _ _ σ' _ q'' B N l z hF hm hmv hfit hd =>
        have hF₀ : FitsAt sem σ gf z := hF
        have hFf : FitsAt sem (σ.setThr t c pf) (E.part q) z := (fitsAt_thr_iff ht hpf hgf).2 hF₀
        have hm' : FrMove sem E t f (q, some gf) B N l acc q'' := hm
        cases hm' with
        | @keep _ q' _ _ _ _ _ gf' hmE hgf' hl hok =>
          have hmv₀ : Move sem σ gf l σ' gf' := hmv
          obtain ⟨hmv₁, ht'⟩ := (hmv₀.restrict hok hgf hgf').thr_up ht pf
          obtain ⟨z', hfitz⟩ := hfit
          have hfitz₀ : FitsAt sem σ' gf' z' := hfitz
          exact ⟨acc, (_, σ'.setThr t c pf, q'),
            EMove.mk (part := E.part) hFf hmE hmv₁ ⟨z', (fitsAt_thr_iff ht' hpf hgf').2 hfitz₀⟩ hd,
            fun h => h, FrRelOf.thr ht' hpf hgf' (hI.move hsafe
              (show (sys M sem (E.framed sem t f)).move (D, σ, (q, some gf)) acc
                  (D ∪ N ∪ supp z.1, σ', (q', some gf')) from
                EMove.mk (part := (E.framed sem t f).part) (q := (q, some gf))
                  (q' := (q', some gf')) hF₀ (FrMove.keep hmE hgf' hl hok) hmv₀
                  ⟨z', hfitz₀⟩ hd))⟩
        | @give _ q' _ _ _ x₁ _ p₁ pf₁ o₁ hmE hpf₁ =>
          have hmv₀ : Move sem σ gf (.cont t x₁ p₁ o₁) σ' (E.part q') := hmv
          exact (Finset.disjoint_left.1 hF₀.out (FMap.mem_dom_of_eq_some ht)
            (FMap.mem_dom_of_eq_some hmv₀.cont_inv.1)).elim
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hmove with
      | @mk _ _ σ' _ q'' B N l z hF hm hmv hfit hd =>
        have hF₀ : FitsAt sem σ gf z := hF
        have hFf : FitsAt sem (σ.putOut t x pf) (E.part q) z := (fitsAt_out_iff ht hpf hgf).2 hF₀
        have hm' : FrMove sem E t f (q, some gf) B N l acc q'' := hm
        cases hm' with
        | @keep _ q' _ _ _ _ _ gf' hmE hgf' hl hok =>
          have hmv₀ : Move sem σ gf l σ' gf' := hmv
          obtain ⟨hmv₁, ht'⟩ := (hmv₀.restrict hok hgf hgf').out_up ht pf hl
          obtain ⟨z', hfitz⟩ := hfit
          have hfitz₀ : FitsAt sem σ' gf' z' := hfitz
          exact ⟨acc, (_, σ'.putOut t x pf, q'),
            EMove.mk (part := E.part) hFf hmE hmv₁ ⟨z', (fitsAt_out_iff ht' hpf hgf').2 hfitz₀⟩ hd,
            fun h => h, FrRelOf.out ht' hpf hgf'⟩
        | @give _ q' _ _ _ x₁ _ p₁ pf₁ o₁ hmE hpf₁ =>
          have hmv₀ : Move sem σ gf (.cont t x₁ p₁ o₁) σ' (E.part q') := hmv
          obtain ⟨ho, rfl, ⟨r', hr, hj⟩, rfl⟩ := hmv₀.cont_inv
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht.symm.trans ho))
          obtain rfl := join_func hpf hpf₁
          obtain ⟨fr, hfr, hj'⟩ := join_assoc hgf hj
          obtain ⟨y, hy, hyr⟩ := join_assoc' hfr hr
          obtain rfl := join_func hpf (join_comm hy)
          have hfit₀ : Fits sem ((σ.dropOut t).dropTok t) (E.part q') := hfit
          have hyr' : Join pf ((σ.putOut t x pf).tokPart t) fr := hyr
          refine ⟨acc, (_, ((σ.putOut t x pf).dropOut t).dropTok t, q'),
            EMove.mk (part := E.part) hFf hmE
              (Move.cont (FMap.val_insert_self _ _ _) hyr' hj')
              (by rw [Cfg.dropOut_putOut_self]; exact hfit₀) hd,
            fun h => h, ?_⟩
          rw [Cfg.dropOut_putOut_self]
          exact FrRelOf.done
    | done =>
      cases hmove with
      | @mk _ _ σ' _ q'' B N l z hF hm hmv hfit hd =>
        rename_i D σ q
        have hm' : FrMove sem E t f (q, none) B N l acc q'' := hm
        cases hm' with
        | free hmE =>
          exact ⟨acc, _, EMove.mk (part := E.part) hF hmE hmv hfit hd, fun h => h, FrRelOf.done⟩
  bot := fun _ _ hR hb => hR.proof_atBot_iff.2 hb

theorem proof_frInv_safeRet : FrInv M sem E t f fun D _ _ c p => SafeRetRev M sem D c p where
  unfold h _ _ := Machine.SafeDFRev.mono (fun _ _ _ _ _ _ => trivial) (Machine.SafeDRev.unfold h)
  self h hF ht hs hd hret ht' :=
    SafeRetRev.mono (hs.safe_selfRev ht hF h (hd.mono_right Finset.subset_union_left) hret
      (fun κ e => ((Machine.SafeDRev.unfold h).stop κ e).elim) ht') Finset.subset_union_left
  step h hs := by
    cases hs with
    | mk _ _ _ => exact SafeRetRev.mono h (Finset.subset_union_left.trans Finset.subset_union_left)
  move h hm := by
    cases hm with
    | mk _ _ _ _ _ =>
      exact SafeRetRev.mono h (Finset.subset_union_left.trans Finset.subset_union_left)

theorem proof_frInv_sound : FrInv M sem E t f fun D σ x _ _ => FrSound M sem E t f D σ x where
  unfold h hF ht :=
    safeDF_of_not_thrFault hF ht (fun hf => h.here.1.nofault ⟨_, _, _, ht, hf⟩)
      (h.here.1.sup _ _ _ ht) (fun _ _ => trivial) fun κ e => (h.here.2 κ _ (e ▸ ht)).elim
  self h hF _ hs hd _ _ :=
    Sys.Always.step h (EStep.mk (part := (E.framed sem t f).part) hF hs hd)
  step h hs := Sys.Always.step h hs
  move h hm := Sys.Always.move h hm

end Sims

end Pool

end SSA
