module

public import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolFrameRun.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolFrameRun.lean
   Revision dc2923236a7349a66e9b3a9670d6590f23c112b5. See docs/ssa/guides/ssa-krishnaswami-revised.md. -/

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

theorem FrRelRev.proof_atBot_iff {u : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : FrRelRev M sem E t f u v) : u.2.1.AtBot ↔ v.2.1.AtBot := by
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

theorem proof_frame_simRev :
    Sys.Sim (sys M sem E) (sys M sem (E.framed sem t f)) (FrRelRev M sem E t f) where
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
            exact FrRelRev.out (FMap.val_insert_self _ _ _) hpf hgf
          · have hret' : ∀ x, c ≠ Tree.ret x := fun x e => hret ⟨x, e⟩
            have hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
              fun κ e => (hsafe.unfold.stop κ e).elim
            obtain ⟨σ', c', p', pf', hs', ht', hpf', rfl, hsafe'⟩ :=
              hs.unframeRev ht hpf hgf hF' hsafe (hd.mono_right Finset.subset_union_left) hret' hstop
            exact ⟨(_, σ', (q, some gf)),
              EStep.mk (part := (E.framed sem s f).part) (q := (q, some gf)) hF' hs' hd,
              FrRelRev.thr ht' hpf' hgf (SafeRetRev.mono hsafe' Finset.subset_union_left)⟩
        · obtain ⟨σ', hs', rfl, ht'⟩ := hs.thr_down ht hpf hgf hst
          exact ⟨(_, σ', (q, some gf)),
            EStep.mk (part := (E.framed sem t f).part) (q := (q, some gf)) hF' hs' hd,
            FrRelRev.thr ht' hpf hgf (SafeRetRev.mono hsafe
              (Finset.subset_union_left.trans Finset.subset_union_left))⟩
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hstep with
      | @mk _ _ σf' _ s B N z hF hs hd =>
        have hF' : FitsAt sem σ gf z := (fitsAt_out_iff ht hpf hgf).1 hF
        have hst : s ≠ t := fun e =>
          Finset.disjoint_left.1 hF.out hs.mem_pool (e ▸ Finset.mem_insert_self _ _)
        obtain ⟨σ', hs', rfl, ht'⟩ := hs.out_down ht hpf hgf hst
        exact ⟨(_, σ', (q, some gf)),
          EStep.mk (part := (E.framed sem t f).part) (q := (q, some gf)) hF' hs' hd,
          FrRelRev.out ht' hpf hgf⟩
    | done =>
      cases hstep with
      | mk hF hs hd =>
        exact ⟨_, EStep.mk (part := (E.framed sem t f).part) (q := (_, none)) hF hs hd, FrRelRev.done⟩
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
        exact ⟨acc, (_, σ', (q', some gf')),
          EMove.mk (part := (E.framed sem t f).part) (q := (q, some gf)) (q' := (q', some gf'))
            hF' (FrMove.keep hm hgf' hl hmv.ok) (hmv'.frame hgf hgf')
            ⟨z', (fitsAt_thr_iff ht' hpf hgf').1 hfitz⟩ hd,
          fun h => h, FrRelRev.thr ht' hpf hgf' (SafeRetRev.mono hsafe
            (Finset.subset_union_left.trans Finset.subset_union_left))⟩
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
            fun h => h, FrRelRev.done⟩
        · have hl' : ∀ y r o, l ≠ .cont t y r o := fun y r o e => hl ⟨y, r, o, e⟩
          obtain ⟨σ', hmv', rfl, ht'⟩ := hmv.out_down ht hl'
          obtain ⟨z', hfitz⟩ := hfit
          obtain ⟨gf', hgf'⟩ := hfitz.join_of_out (FMap.val_insert_self _ _ _) hpf
          exact ⟨acc, (_, σ', (q', some gf')),
            EMove.mk (part := (E.framed sem t f).part) (q := (q, some gf)) (q' := (q', some gf'))
              hF' (FrMove.keep hm hgf' hl' hmv.ok) (hmv'.frame hgf hgf')
              ⟨z', (fitsAt_out_iff ht' hpf hgf').1 hfitz⟩ hd,
            fun h => h, FrRelRev.out ht' hpf hgf'⟩
    | done =>
      cases hmove with
      | mk hF hm hmv hfit hd =>
        exact ⟨acc, _,
          EMove.mk (part := (E.framed sem t f).part) (q := (_, none)) (q' := (_, none))
            hF (FrMove.free hm) hmv hfit hd,
          fun h => h, FrRelRev.done⟩
  bot := fun _ _ hR hb => hR.proof_atBot_iff.1 hb

theorem proof_unframe_simRev :
    Sys.Sim (sys M sem (E.framed sem t f)) (sys M sem E) (fun v u => FrRelRev M sem E t f u v) where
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
            exact FrRelRev.out (FMap.val_insert_self _ _ _) hpf hgf
          · have hret' : ∀ x, c ≠ Tree.ret x := fun x e => hret ⟨x, e⟩
            have hstop : ∀ κ, c ≠ Tree.node ⟨.inr .stop, PUnit.unit⟩ κ :=
              fun κ e => (hsafe.unfold.stop κ e).elim
            obtain ⟨c', p', pf', ht', hpf', hs'⟩ :=
              hs₀.frame_of_fits ⟨z, hF₀⟩ ht hpf hgf hret' hstop
            have hsafe' := hs₀.safe_selfRev ht hF₀ hsafe (hd.mono_right Finset.subset_union_left)
              hret' hstop ht'
            exact ⟨(_, σ'.setThr s c' pf', q), EStep.mk hFf hs' hd,
              FrRelRev.thr ht' hpf' hgf (SafeRetRev.mono hsafe' Finset.subset_union_left)⟩
        · obtain ⟨hs', ht'⟩ := hs₀.thr_up ht hpf hgf hst
          exact ⟨(_, σ'.setThr t c pf, q), EStep.mk hFf hs' hd,
            FrRelRev.thr ht' hpf hgf (SafeRetRev.mono hsafe
              (Finset.subset_union_left.trans Finset.subset_union_left))⟩
    | @out D σ q x p pf gf ht hpf hgf =>
      cases hstep with
      | @mk _ _ σ' _ s B N z hF hs hd =>
        have hF₀ : FitsAt sem σ gf z := hF
        have hs₀ : Step M sem σ gf s B N σ' := hs
        have hFf : FitsAt sem (σ.putOut t x pf) (E.part q) z := (fitsAt_out_iff ht hpf hgf).2 hF₀
        have hst : s ≠ t := fun e =>
          Finset.disjoint_left.1 hF₀.out hs₀.mem_pool (e ▸ FMap.mem_dom_of_eq_some ht)
        obtain ⟨hs', ht'⟩ := hs₀.out_up ht hpf hgf hst
        exact ⟨(_, σ'.putOut t x pf, q), EStep.mk hFf hs' hd, FrRelRev.out ht' hpf hgf⟩
    | done =>
      cases hstep with
      | mk hF hs hd => exact ⟨_, EStep.mk (part := E.part) hF hs hd, FrRelRev.done⟩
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
            fun h => h, FrRelRev.thr ht' hpf hgf' (SafeRetRev.mono hsafe
              (Finset.subset_union_left.trans Finset.subset_union_left))⟩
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
            fun h => h, FrRelRev.out ht' hpf hgf'⟩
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
          exact FrRelRev.done
    | done =>
      cases hmove with
      | @mk _ _ σ' _ q'' B N l z hF hm hmv hfit hd =>
        rename_i D σ q
        have hm' : FrMove sem E t f (q, none) B N l acc q'' := hm
        cases hm' with
        | free hmE =>
          exact ⟨acc, _, EMove.mk (part := E.part) hF hmE hmv hfit hd, fun h => h, FrRelRev.done⟩
  bot := fun _ _ hR hb => hR.proof_atBot_iff.2 hb

theorem FrRelRev.proof_one {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRetRev M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) :
    FrRelRev M sem E t f (D, Cfg.one T t c pf o, q) (D, Cfg.one T t c p o, (q, some gf)) := by
  rw [← Cfg.one_setThr T t c p pf o]
  exact FrRelRev.thr (FMap.val_single_self _ _) hpf hgf hs

theorem proof_frame_reachRev {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRetRev M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf) {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u') :
    ∃ v', (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v' ∧
      FrRelRev M sem E t f u' v' :=
  proof_frame_simRev.reach (FrRelRev.proof_one hs hpf hgf) h

theorem proof_unframe_reachRev {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {c : Tree (thrSigF 𝔸 Fml S).R X}
    {p pf gf : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} (hs : SafeRetRev M sem D c p)
    (hpf : Join p f pf)
    (hgf : Join (E.part q) f gf)
    {v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.Q × Option (Part 𝔸 W Fml))}
    (h : (sys M sem (E.framed sem t f)).Reach (D, Cfg.one T t c p o, (q, some gf)) v') :
    ∃ u', (sys M sem E).Reach (D, Cfg.one T t c pf o, q) u' ∧ FrRelRev M sem E t f u' v' :=
  proof_unframe_simRev.reach (R := fun v u => FrRelRev M sem E t f u v) (FrRelRev.proof_one hs hpf hgf) h

end Sims

theorem SafeRetRev.proof_frame {D : Finset 𝔸} {c : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : SafeRetRev M sem D c p) (hpf : Join p f pf) : SafeRetRev M sem D c pf :=
  (Machine.SafeDRev.frame h hpf).conseq (fun _ _ _ => trivial) (fun _ _ ⟨_, _, hp⟩ => hp.elim)

theorem LeRev.proof_frame (hW : NomSepAlg.W1 𝔸 W)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {D : Finset 𝔸} {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p f pf : Part 𝔸 W Fml}
    (h : LeRev M sem D c c' p) (hpf : Join p f pf) : LeRev M sem D c c' pf := by
  refine ⟨SafeRetRev.proof_frame h.safe hpf, SafeRetRev.proof_frame h.safe' hpf, ?_⟩
  have hW' := part_W1 (Fml := Fml) hW
  -- the start, for an environment and a table
  have start : ∀ (E : Env 𝔸 W Fml X) [MulAction (FinPerm 𝔸) E.Q] (D₁ : Finset 𝔸) (q : E.Q) (t : 𝔸)
      (T : Tbl 𝔸 W Fml) (o : Option Fml), Start E D₁ T t pf o q → Fits sem (Cfg.one T t c pf o) (E.part q) →
      ∃ gf, Join (E.part q) f gf ∧ Start (E.framed sem t f) D₁ T t p o (q, some gf) ∧
        Fits sem (Cfg.one T t c p o) ((E.framed sem t f).part (q, some gf)) := by
    intro E _ D₁ q t T o hK ⟨z, hF⟩
    obtain ⟨gf, hgf⟩ := hF.join_of_thr (FMap.val_single_self _ _) hpf
    have hp : supp p ⊆ D₁ := fun a ha => hK.part (by
      rw [hW' _ _ _ hpf]
      exact Finset.mem_union_left _ ha)
    have hf : supp f ⊆ D₁ := fun a ha => hK.part (by
      rw [hW' _ _ _ hpf]
      exact Finset.mem_union_right _ ha)
    have hgf' : supp gf ⊆ D₁ := by
      rw [hW' _ _ _ hgf]
      exact Finset.union_subset (hK.env.supp_part (Finset.Subset.refl _) hK.state) hf
    refine ⟨gf, hgf, ⟨hK.env.framed hW hsem hK.id hf, hK.id, hK.tbl, hp, hK.tok,
      supports_pair hK.state fun π hπ => congrArg some (supports_iff_supp.2 hgf' π hπ)⟩, z, ?_⟩
    rw [← Cfg.one_setThr T t c p pf o] at hF
    exact (fitsAt_thr_iff (FMap.val_single_self _ _) hpf hgf).1 hF
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro E _ D₁ q t T o hD hK hSp hF σ' q' ⟨hemp, D', hr⟩
    obtain ⟨gf, hgf, hK', hF'⟩ := start E D₁ q t T o hK hF
    obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := proof_frame_reachRev (SafeRetRev.mono h.safe hD) hpf hgf hr
    have hemp₁ : σ₁.pool.dom = ∅ := by
      cases hR₁ with
      | thr ht _ _ _ =>
        exact absurd (show _ ∈ (FMap.insert _ _ _).dom from Finset.mem_insert_self _ _)
          (by rw [show (FMap.insert _ _ _).dom = (∅ : Finset 𝔸) from hemp]; simp)
      | out _ _ _ => exact hemp
      | done => exact hemp
    obtain ⟨D₂, hr₂⟩ := (h.shows.ends (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' σ₁ q₁
      ⟨hemp₁, D₁', hr₁⟩).2
    obtain ⟨u₂, hr₃, hR₂⟩ := proof_unframe_reachRev (SafeRetRev.mono h.safe' hD) hpf hgf hr₂
    refine ⟨hemp, ?_⟩
    cases hR₁ with
    | thr ht _ _ _ =>
      exact absurd (FMap.mem_dom_of_eq_some ht) (by rw [hemp₁]; simp)
    | out ht₁ hpf₁ _ =>
      cases hR₂ with
      | thr ht _ _ _ => exact absurd (FMap.mem_dom_of_eq_some ht) (by rw [hemp₁]; simp)
      | out ht₂ hpf₂ _ =>
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₂))
        obtain rfl := join_func hpf₁ hpf₂
        exact ⟨_, hr₃⟩
    | done =>
      cases hR₂ with
      | done => exact ⟨_, hr₃⟩
  · intro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr⟩
    obtain ⟨gf, hgf, hK', hF'⟩ := start E D₁ q t T o hK hF
    obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := proof_frame_reachRev (SafeRetRev.mono h.safe hD) hpf hgf hr
    obtain ⟨D₂, σ₂, hr₂⟩ := h.shows.covers (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' q₁
      ⟨D₁', σ₁, hr₁⟩
    obtain ⟨⟨D₃, σ₃, q₃⟩, hr₃, hR₂⟩ := proof_unframe_reachRev (SafeRetRev.mono h.safe' hD) hpf hgf hr₂
    have e₁ : q₁.1 = q' := by cases hR₁ <;> rfl
    have e₂ : q₁.1 = q₃ := by cases hR₂ <;> rfl
    exact ⟨D₃, σ₃, by rw [← e₁, e₂]; exact hr₃⟩
  · intro E _ D₁ q t T o hD hK hSp hF q' ⟨D', σ', hr, hdiv⟩
    obtain ⟨gf, hgf, hK', hF'⟩ := start E D₁ q t T o hK hF
    obtain ⟨⟨D₁', σ₁, q₁⟩, hr₁, hR₁⟩ := proof_frame_reachRev (SafeRetRev.mono h.safe hD) hpf hgf hr
    obtain ⟨D₂, σ₂, hr₂, hdiv₂⟩ := h.shows.divAt (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp
      hF' q₁ ⟨D₁', σ₁, hr₁, proof_frame_simRev.div hR₁ hdiv⟩
    obtain ⟨⟨D₃, σ₃, q₃⟩, hr₃, hR₂⟩ := proof_unframe_reachRev (SafeRetRev.mono h.safe' hD) hpf hgf hr₂
    have e₁ : q₁.1 = q' := by cases hR₁ <;> rfl
    have e₂ : q₁.1 = q₃ := by cases hR₂ <;> rfl
    have hdiv₃ := (proof_unframe_simRev (M := M)).div (R := fun v u => FrRelRev M sem E t f u v) hR₂ hdiv₂
    exact ⟨D₃, σ₃, by rw [← e₁, e₂]; exact hr₃, by rw [← e₁, e₂]; exact hdiv₃⟩
  · intro E _ D₁ q t T o hD hK hSp hF hinf
    obtain ⟨gf, hgf, hK', hF'⟩ := start E D₁ q t T o hK hF
    have hinf₁ := proof_frame_simRev.inf (FrRelRev.proof_one (T := T) (SafeRetRev.mono h.safe hD) hpf hgf) hinf
    have hinf₂ := h.shows.infs (E.framed sem t f) D₁ (q, some gf) t T o hD hK' hSp hF' hinf₁
    exact (proof_unframe_simRev (M := M)).inf (R := fun v u => FrRelRev M sem E t f u v)
      (FrRelRev.proof_one (T := T) (SafeRetRev.mono h.safe' hD) hpf hgf) hinf₂

end Pool

end SSA
