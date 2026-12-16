module

public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolSloppyEnd.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolSloppyEnd.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_seg_tok {E : Env 𝔸 W Fml X} {t : 𝔸} {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q}
    (h : (segSys M sem E t).Reach u u') (ht : t ∈ u.2.1.pool.dom) :
    t ∈ u'.2.1.pool.dom ∧ u'.2.1.tok.val t = u.2.1.tok.val t := by
  induction h with
  | refl => exact ⟨ht, rfl⟩
  | @tail b c _ hbc ih =>
    obtain ⟨hb, hk⟩ := ih
    rcases hbc with hs | ⟨acc, hm⟩
    · obtain ⟨k', v, κ, p', z, B, N, hc, -, hst, -, -, -⟩ := hs
      obtain ⟨e, z', r, w', h', -, -, -, -, -, e'⟩ := hst.base_inv hc
      rw [e']
      exact ⟨FMap.mem_dom_of_eq_some (FMap.val_insert_self _ _ _), hk⟩
    · obtain ⟨Db, σb, qb⟩ := b
      obtain ⟨Dc, σc, qc⟩ := c
      cases hm with
      | mk hF _ hmv _ _ =>
        exact ⟨by rw [hmv.pool_eq]; exact hb, (hmv.tok_of hF.out hb).trans hk⟩

end Pool

namespace Machine

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}
  {Sp : Finset 𝔸 → Set (Part 𝔸 W Fml)} {D₀ D : Finset 𝔸}
  {c c' : Tree (thrSigF 𝔸 Fml S).R X} {p : Part 𝔸 W Fml}
  {E : Pool.Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {q : E.Q} {t : 𝔸} {T : Pool.Tbl 𝔸 W Fml}
  {o : Option Fml}

open Pool in
theorem TEqRev.proof_pool_end_link (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hSpm : Monotone Sp) (hl : M.TEqRev sem (fun _ => Set.univ) Sp D₀ c c' p) (hD : D₀ ⊆ D)
    (hS : Start E D T t p o q) (hSp : StopOk sem Sp o)
    (hfit : Fits sem (Cfg.one T t c p o) (E.part q))
    {D₁ : Finset 𝔸} {σ₁ : Cfg 𝔸 S W Fml X} {q₁ : E.Q}
    (hr : (segSys M sem E t).Reach (D, Cfg.one T t c p o, q) (D₁, σ₁, q₁))
    {c₁ : Tree (thrSigF 𝔸 Fml S).R X} {p₁ : Part 𝔸 W Fml} {e : Tree.End 𝔸 Fml S X}
    (ht₁ : σ₁.pool.val t = some (c₁, p₁)) (hce : Tree.cut c₁ = Tree.ret e) :
    ∃ (c₁' : Tree (thrSigF 𝔸 Fml S).R X) (π : FinPerm 𝔸) (Dp G : Finset 𝔸),
      (∀ a ∈ D, π a = a) ∧
      (segSys M sem E t).Reach (D, Cfg.one T t c' p o, q)
        (Dp, π • σ₁.setThr t c₁' p₁, π • q₁) ∧
      (c₁' = c₁ ∨ (IsThr c₁ ∧ IsThr c₁' ∧ M.TEqRev sem (fun _ => Set.univ) Sp G c₁ c₁' p₁)) := by
  have hF := hl.unfold
  have hs : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c p := hF.safe
  have hs' : M.SafeDRev sem (fun _ => Set.univ) Sp D₀ c' p := hF.safe'
  obtain ⟨z₀, hK, hK', ht, ht', hh, hF₀, hf, hN, hq⟩ := one_start hsem
    (hs.supports.mono (Finset.coe_subset.2 hD)) (hs'.supports.mono (Finset.coe_subset.2 hD)) hS hfit
  obtain ⟨⟨c₁₀, h₁, ht₁₀⟩, -⟩ := seg_keeps (k := p.2) hr ⟨c, p.1, ht⟩
    (show StopOk sem Sp ((Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t) by
      rw [show (Cfg.one T t c p o : Cfg 𝔸 S W Fml X).tok.val t = o from tokOne_val_self t o]
      exact hSp)
  obtain ⟨rfl, rfl⟩ : c₁ = c₁₀ ∧ p₁ = (h₁, p.2) :=
    Prod.mk.inj (Option.some.inj (ht₁.symm.trans ht₁₀))
  have hF₀' : FitsAt sem ((Cfg.one T t c' p o).hole t p.2) (E.part q) z₀ := by rw [hh]; exact hF₀
  have kn := hK.seg hsem ht hF₀
  have kn' : AKnown (S := S) (E.seg S sem) D (Tree.cut c') p.1
      ((Cfg.one T t c p o).hole t p.2, q, z₀) := by
    rw [← hh]
    exact hK'.seg hsem ht' hF₀'
  obtain ⟨B, B', N, e', c₁', π, Dp, hsub, -, ⟨hER, hse, hse'⟩, hce', hK₁, hK₂, hπ, hreach⟩ :=
    end_rel_seg (ρ := fun G e e' h' => EndRel sem (M.TEqRev sem) (fun _ => Set.univ) Sp G e e'
          (h', p.2) ∧
        (∀ tt : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e = Sum.inr tt →
          M.SafeDRev sem (fun _ => Set.univ) Sp G tt.1 (h', p.2)) ∧
        ∀ tt : FsTree 𝔸 (thrSigF 𝔸 Fml S) X, e' = Sum.inr tt →
          M.SafeDRev sem (fun _ => Set.univ) Sp G tt.1 (h', p.2))
      hW hE hI hsem hK ht hK' ht' hh hF₀ hf
      (fun B N e h₂ s₁ hx F => by
        obtain ⟨B', e', hx', hd, hER⟩ := hF.seg.left.exits _ D _ hD hN hq hf B N e h₂ s₁ hx F
        obtain ⟨D', hD', -, hsafe⟩ := SafeDRev.aexits (τ := p.2) hI hW hx rfl kn hD hs
        obtain ⟨D'', hD'', -, hsafe'⟩ := SafeDRev.aexits (τ := p.2) hI hW hx' rfl kn' hD hs'
        refine ⟨B', e', hx', hd, hER, fun tt et => (hsafe tt et).1.weaken (hD'.trans ?_)
          (fun _ _ _ => subset_rfl) (fun _ _ h => hSpm h), fun tt et =>
          (hsafe' tt et).1.weaken (hD''.trans ?_) (fun _ _ _ => subset_rfl) (fun _ _ h => hSpm h)⟩
        · intro a ha
          simp only [Finset.mem_union] at ha ⊢
          tauto
        · intro a ha
          simp only [Finset.mem_union] at ha ⊢
          tauto)
      hr ht₁ hce ∅
  have ht₂ : (σ₁.setThr t c₁' (h₁, p.2)).pool.val t = some (c₁', (h₁, p.2)) :=
    FMap.val_insert_self _ _ _
  have hc₁s := (Cfg.supports_thr hK₁.pool ht₁).2.1
  obtain ⟨-, hc₁s', hp₁⟩ := Cfg.supports_thr hK₂.pool ht₂
  refine ⟨c₁', π, Dp, D ∪ N ∪ (B ∪ B'), hπ, hreach, ?_⟩
  rcases hER with ⟨x, rfl, rfl⟩ | ⟨tt, tt', k, v, κ, κ', rfl, rfl, etc, etc', hNR⟩
  · exact Or.inl (Tree.cut_ret_inj hc₁s' hc₁s hce' hce)
  · obtain rfl : c₁ = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ :=
      (Tree.cut_eq_ret hc₁s hce).trans etc
    obtain rfl : c₁' = Tree.node (⟨.inr k, v⟩ : (thrSigF 𝔸 Fml S).Act) κ' :=
      (Tree.cut_eq_ret hc₁s' hce').trans etc'
    refine Or.inr ⟨⟨k, v, κ, rfl⟩, ⟨k, v, κ', rfl⟩,
      TEqRev.thr' (fun _ _ _ => le_rfl) hSpm (hp₁.trans ?_) (etc ▸ hse tt rfl) (etc' ▸ hse' tt' rfl)
        hNR⟩
    intro a ha
    simp only [Finset.mem_union] at ha ⊢
    tauto

end Machine

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [(k : S.Kind) → Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]
  [MulAction (FinPerm 𝔸) E.Q] in
theorem BsEnv.proof_env_move {x x' : Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q} {B N : Finset 𝔸}
    {l : MvLbl 𝔸 W Fml X} {acc : Bool} (h : BsEnv sem E x B N l acc x') :
    ∃ l', E.move x.2.2 B N l' acc x'.2.2 := by
  cases h with
  | env hmE _ _ _ => exact ⟨_, hmE⟩
  | take hmE _ _ _ _ => exact ⟨_, hmE⟩

theorem SlMove.proof_keeps {G : Finset 𝔸} (hFm : E.Marks F G) {x x' : (E.sloppy M sem F).Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} (hm : SlMove M sem E F x B N l acc x')
    (hx : F x.2.2.2.2) : F x'.2.2.2.2 := by
  cases hm with
  | thr _ _ _ _ _ => exact hx
  | bot _ _ => exact hx
  | env hbe =>
    obtain ⟨l', h⟩ := hbe.proof_env_move
    exact hFm.move _ _ _ _ _ _ hx h

theorem SlMove.proof_at_marks {G : Finset 𝔸} (hFm : E.Marks F G) {x x' : (E.sloppy M sem F).Q}
    {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml X} {acc : Bool} (hm : SlMove M sem E F x B N l acc x')
    (hx : F x.2.2.2.2) (b₀ : Option ℕ) (acc₀ : Bool) (hacc₀ : acc₀ = acc ∨ acc₀ = true) :
    ∃ x'' : (E.sloppy M sem F).Q, SlMove M sem E F (b₀, x.2) B N l acc₀ x'' ∧ x''.2 = x'.2 := by
  cases hm with
  | thr hx₂ hb hside' hbud hacc =>
    exact ⟨_, SlMove.thr hx₂ hb hside' (BudStep.free fun h => h.2 hx) (fun _ => hx), rfl⟩
  | bot ht hacc => exact ⟨_, SlMove.bot ht (fun _ => hx), rfl⟩
  | env hbe =>
    rcases hacc₀ with rfl | rfl
    · exact ⟨_, SlMove.env hbe, rfl⟩
    · cases hbe with
      | env hmE hnew hok hside' =>
        exact ⟨_, SlMove.env (BsEnv.env (hFm.mark _ _ _ _ _ _ hx hmE) hnew hok hside'), rfl⟩
      | take hmE ho₂ hr hj hside' =>
        exact ⟨_, SlMove.env (BsEnv.take (hFm.mark _ _ _ _ _ _ hx hmE) ho₂ hr hj hside'), rfl⟩

theorem proof_sloppy_move_at_marks {G : Finset 𝔸} (hFm : E.Marks F G)
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q} {acc : Bool}
    (hm : (sys M sem (E.sloppy M sem F)).move v acc v') (hv : F v.2.2.2.2.2.2)
    (b₀ : Option ℕ) (acc₀ : Bool) (hacc₀ : acc₀ = acc ∨ acc₀ = true) :
    ∃ v'', (sys M sem (E.sloppy M sem F)).move (v.1, v.2.1, ((b₀, v.2.2.2) :
        (E.sloppy M sem F).Q)) acc₀ v'' ∧ BudUp M sem E F v' v'' := by
  cases hm with
  | @mk D₁ σ₁ σ₁' x x' B N l z hF₁ hmES hmv hfit hd =>
    obtain ⟨x'', hm'', e⟩ := SlMove.proof_at_marks hFm hmES hv b₀ acc₀ hacc₀
    have ep : (E.sloppy M sem F).part x'' = (E.sloppy M sem F).part x' :=
      congrArg (fun y : KMap 𝔸 × Cfg 𝔸 S W Fml X × Part 𝔸 W Fml × E.Q => y.2.2.1) e
    refine ⟨(D₁ ∪ N ∪ supp z.1, σ₁', x''), ?_, SlMove.proof_keeps hFm hmES hv, rfl, rfl, e⟩
    exact EMove.mk (part := (E.sloppy M sem F).part)
      (mv := fun x B N l x' => (E.sloppy M sem F).move x B N l acc₀ x')
      (q := ((b₀, x.2) : (E.sloppy M sem F).Q)) (q' := x'') hF₁ hm''
      (by rw [ep]; exact hmv) (by rw [ep]; exact hfit) hd

theorem proof_seg_keeps_marks {G : Finset 𝔸} (hFm : E.Marks F G) {s : 𝔸}
    {v v' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q} (hv : F v.2.2.2.2.2.2)
    (ht : (segSys M sem (E.sloppy M sem F) s).tr v v') : F v'.2.2.2.2.2.2 := by
  rcases ht with hs | ⟨acc, hm⟩
  · obtain ⟨_, _, _, _, _, _, _, -, -, -, -, -, hq⟩ := hs
    rw [hq]
    exact hv
  · cases hm with
    | mk hF hmES hmv hfit hd => exact SlMove.proof_keeps hFm hmES hv

theorem proof_budUp_sim {G : Finset 𝔸} (hFm : E.Marks F G) (s : 𝔸) :
    Sys.Sim (segMark M sem E F s) (segMark M sem E F s) (BudUp M sem E F) where
  step _ _ _ _ hs := hs.elim
  bot _ _ _ hb := hb.elim
  move := by
    rintro ⟨D₁, σ₁, b, y⟩ ⟨D', σ', b₀, y'⟩ acc v₂ ⟨hF, e1, e2, e3⟩ hm
    obtain rfl : D₁ = D' := e1.symm
    obtain rfl : σ₁ = σ' := e2.symm
    obtain rfl : y = y' := e3.symm
    rcases hm with hm | ⟨hst, hacc⟩ | ⟨hbot, e, hacc⟩
    · obtain ⟨v'', hm'', hup⟩ := proof_sloppy_move_at_marks hFm hm hF b₀ acc (Or.inl rfl)
      exact ⟨acc, v'', Or.inl hm'', id, hup⟩
    · obtain ⟨D₂, σ₂, x₂⟩ := v₂
      obtain ⟨k, v, κ, p, z, B, N, hcs, hF₁, hst', hd, hD', hx'⟩ := hst
      obtain rfl : x₂ = ((b, y) : (E.sloppy M sem F).Q) := hx'
      exact ⟨acc, (D₂, σ₂, ((b₀, y) : (E.sloppy M sem F).Q)),
        Or.inr (Or.inl ⟨⟨k, v, κ, p, z, B, N, hcs, hF₁, hst', hd, hD', rfl⟩, hacc⟩), id,
        hF, rfl, rfl, rfl⟩
    · obtain rfl : v₂ = (D₁, σ₁, ((b, y) : (E.sloppy M sem F).Q)) := e
      exact ⟨acc, (D₁, σ₁, ((b₀, y) : (E.sloppy M sem F).Q)),
        Or.inr (Or.inr ⟨hbot, rfl, hacc⟩), id, hF, rfl, rfl, rfl⟩

theorem proof_seg_marks_cases {G : Finset 𝔸} (hFm : E.Marks F G) {s : 𝔸}
    {v : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.sloppy M sem F).Q}
    (h : (segMark M sem E F s).Inf v) :
    (segSys M sem (E.sloppy M sem F) s).Inf v ∨
      ∃ w, (segSys M sem (E.sloppy M sem F) s).Reach v w ∧ F w.2.2.2.2.2.2 ∧
        (segSys M sem (E.sloppy M sem F) s).Div w :=
  Sys.mark_inf_cases (S := segSys M sem (E.sloppy M sem F) s) (F := fun v => F v.2.2.2.2.2.2)
    (Up := BudUp M sem E F) (fun _ _ hv ht => proof_seg_keeps_marks hFm hv ht)
    (fun v acc v' hv hm => by
      obtain ⟨v'', hm'', hup⟩ := proof_sloppy_move_at_marks hFm hm hv v.2.2.1 true (Or.inr rfl)
      exact ⟨v'', hm'', hup⟩)
    (fun _ _ hup hi => (proof_budUp_sim hFm s).inf hup hi) h

omit [MulAction (FinPerm 𝔸) E.Q] in
theorem proof_gsys_get_mono {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.ghost.Q}
    (hr : (gsys M sem E F).Reach u u') (t : 𝔸) : u.2.2.2.1.get t ⊆ u'.2.2.2.1.get t := by
  induction hr with
  | refl => exact Finset.Subset.refl _
  | @tail u₁ u₂ _ ht ih =>
    refine ih.trans ?_
    rcases ht with ht | ⟨acc, ht | ht⟩
    · exact ht.elim
    · cases ht with
      | mk _ _ _ _ _ _ => exact KMap.get_subset_add _ _ _ _
      | bot _ _ => exact Finset.Subset.refl _
    · cases ht with
      | mk _ hm _ _ _ =>
        rw [hm.2.1]

end Pool

end SSA
