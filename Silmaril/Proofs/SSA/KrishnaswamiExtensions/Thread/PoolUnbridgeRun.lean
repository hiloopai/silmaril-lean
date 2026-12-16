module

public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeRun.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolUnbridgeRun.lean
   Adapted from revision dc2923236a7349a66e9b3a9670d6590f23c112b5.
   See NOTICES/KrishnaswamiSSA for attribution. -/

public section

universe u

namespace SSA

open Nom SepAlg Machine

open scoped Pointwise ProdAlg

namespace Tree

variable {𝔸 : Type u} {Fml : Type u} {S : ActSig.{u}} {X : Type u}

theorem proof_thrF_injective :
    Function.Injective (thrF : Tree S.R X → Tree (thrSigF 𝔸 Fml S).R X) :=
  mapSig_injective fun a a' h => by
    obtain ⟨k, v⟩ := a
    obtain ⟨k', v'⟩ := a'
    cases h
    rfl

theorem proof_thrF_eq_bot {c : Tree S.R X} :
    (thrF c : Tree (thrSigF 𝔸 Fml S).R X) = ⊥ ↔ c = ⊥ :=
  mapSig_eq_bot_iff

theorem proof_supports_of_thrF [DecidableEq 𝔸] [Nominal 𝔸 Fml] [∀ k, Nominal 𝔸 (S.Arg k)]
    [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {s : Set 𝔸} {c : Tree S.R X}
    (hs : Supports s (thrF c : Tree (thrSigF 𝔸 Fml S).R X)) : Supports s c := fun π hπ =>
  proof_thrF_injective (𝔸 := 𝔸) (Fml := Fml) (by rw [← smul_thrF, hs π hπ])

end Tree

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X] {M : Machine 𝔸 S W}

theorem proof_reach_rename (hE : M.Equivariant)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    {E : Env 𝔸 W Fml X} [MulAction (FinPerm 𝔸) E.Q] {D D' : Finset 𝔸} {π : FinPerm 𝔸}
    {σ σ' : Cfg 𝔸 S W Fml X} {q q' : E.Q} (hK : Known E D σ q) (hπ : ∀ a ∈ D, π a = a)
    (h : (sys M sem E).Reach (D, σ, q) (D', π • σ', π • q')) :
    ∃ D'', (sys M sem E).Reach (D, σ, q) (D'', σ', q') := by
  have hπ' : ∀ a ∈ D, π⁻¹ a = a := fun a ha => FinPerm.inv_apply_of_fixes (hπ a ha)
  obtain ⟨_, hr', rfl⟩ :=
    (sys_smul hE hsem hK.env hπ').reach (R := fun u v => v = stSmul π⁻¹ u) rfl h
  have h1 : (sys M sem E).Reach (D.map π⁻¹.toEmbedding, π⁻¹ • σ, π⁻¹ • q)
      (D'.map π⁻¹.toEmbedding, π⁻¹ • π • σ', π⁻¹ • π • q') := hr'
  rw [FinPerm.map_eq_of_fixes hπ', hK.pool π⁻¹ hπ', hK.state π⁻¹ hπ', inv_smul_smul,
    inv_smul_smul] at h1
  exact ⟨_, h1⟩

section Forth

variable {E : SSA.Env 𝔸 W} {t : 𝔸} {o : Option Fml}

variable (sem t o) in
theorem proof_along_poolSeg :
    Sys.Sim (M.asys (X := X) E)
      (M.asys (X := Tree.End 𝔸 Fml S X) ((E.pool Fml X).seg S sem))
      (fun v v' => v' = (v.1, Tree.bind v.2.1 (fun x => Tree.ret (.inl x)), v.2.2.1,
        ((Cfg.one Tbl.nil t ⊥ (((emp : W), emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X), v.2.2.2,
          ((E.frame v.2.2.2, (optTok W t o).2) : Part 𝔸 W Fml)))) where
  step v v' v₁ hR hs := by
    subst hR
    obtain ⟨D, c, h, q⟩ := v
    obtain ⟨D₁, c₁, h₁, q₁⟩ := v₁
    obtain ⟨w, B, w', hj, hst, hj', hdis, rfl, rfl⟩ := (asys_step_iff (M := M)).1 hs
    have hd : FunSupports (↑(∅ : Finset 𝔸) : Set 𝔸)
        (fun x : X => (Tree.ret (.inl x) : Tree S.R (Tree.End 𝔸 Fml S X))) :=
      fun π _ x => Tree.smul_ret π _
    exact ⟨(D ∪ B, Tree.bind c₁ (fun x => Tree.ret (.inl x)), h₁,
        ((Cfg.one Tbl.nil t ⊥ (((emp : W), emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X), q₁,
          ((E.frame q₁, (optTok W t o).2) : Part 𝔸 W Fml))),
      (asys_step_iff (M := M)).2 ⟨w, B, w', hj,
        hst.bind hd (Finset.disjoint_empty_right _), hj', hdis, rfl, rfl⟩, rfl⟩
  move v v' acc v₁ hR hm := by
    subst hR
    obtain ⟨D, c, h, q⟩ := v
    obtain ⟨D₁, c₁, h₁, q₁⟩ := v₁
    obtain ⟨N, w, hmv, hj, hdis, hdh, rfl, rfl, rfl⟩ := (asys_move_iff (M := M)).1 hm
    exact ⟨acc, (D ∪ N, Tree.bind c₁ (fun x => Tree.ret (.inl x)), h₁,
        ((Cfg.one Tbl.nil t ⊥ (((emp : W), emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X), q₁,
          ((E.frame q₁, (optTok W t o).2) : Part 𝔸 W Fml))),
      (asys_move_iff (M := M)).2 ⟨N, w,
        ⟨N, .quiet, ⟨hmv, rfl, rfl⟩, Move.quiet rfl, fitsAt_one (join_comm (join_emp _))⟩,
        hj, hdis, hdh, rfl, rfl, rfl⟩, id, rfl⟩
  bot v v' hR hb := by
    subst hR
    show Tree.bind v.2.1 _ = ⊥
    rw [show v.2.1 = ⊥ from hb, Tree.bot_bind]

variable [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}

theorem proof_covers_of_along (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q)
    (hf : E.Fits h q) {q' : E.Q} (hx : M.ACovers E D c h q q') :
    Covers M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q q' := by
  obtain ⟨D', c', h', hr⟩ := hx
  obtain ⟨_, hr', rfl⟩ := (proof_along_poolSeg (M := M) (E := E) sem t o).reach rfl hr
  have e := Cfg.one_hole (S := S) (X := X) Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o emp
  refine covers_seg hW hE hI hsem hK (FMap.val_single_self _ _)
    (z₀ := ((E.frame q, (optTok W t o).2) : Part 𝔸 W Fml))
    (by rw [e]; exact fitsAt_one (join_comm (join_emp _))) hf
    (σ₀ := Cfg.one Tbl.nil t ⊥ (((emp : W), emp) : Part 𝔸 W Fml) o)
    (z₁ := ((E.frame q', (optTok W t o).2) : Part 𝔸 W Fml)) ?_
  rw [e, Tree.cut_thrF]
  exact ⟨_, _, _, hr'⟩

theorem proof_divAt_of_along (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q)
    (hf : E.Fits h q) {q' : E.Q} (hx : M.ADivAt E D c h q q') :
    DivAt M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q q' := by
  obtain ⟨D', c', h', hr, hd⟩ := hx
  obtain ⟨_, hr', rfl⟩ := (proof_along_poolSeg (M := M) (E := E) sem t o).reach rfl hr
  have hd' := (proof_along_poolSeg (M := M) (E := E) sem t o).div rfl hd
  have e := Cfg.one_hole (S := S) (X := X) Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o emp
  refine divAt_seg hW hE hI hsem hK (FMap.val_single_self _ _)
    (z₀ := ((E.frame q, (optTok W t o).2) : Part 𝔸 W Fml))
    (by rw [e]; exact fitsAt_one (join_comm (join_emp _))) hf
    (σ₀ := Cfg.one Tbl.nil t ⊥ (((emp : W), emp) : Part 𝔸 W Fml) o)
    (z₁ := ((E.frame q', (optTok W t o).2) : Part 𝔸 W Fml)) ?_
  rw [e, Tree.cut_thrF]
  exact ⟨_, _, _, hr', hd'⟩

theorem proof_infs_of_along (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q)
    (hf : E.Fits h q) (hx : M.AInfs E D c h q) :
    Infs M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q := by
  have hi := (proof_along_poolSeg (M := M) (E := E) sem t o).inf rfl hx
  have e := Cfg.one_hole (S := S) (X := X) Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o emp
  refine infs_seg hW hE hI hsem hK (FMap.val_single_self _ _)
    (z₀ := ((E.frame q, (optTok W t o).2) : Part 𝔸 W Fml))
    (by rw [e]; exact fitsAt_one (join_comm (join_emp _))) hf ?_
  rw [e, Tree.cut_thrF]
  exact hi

theorem proof_ends_of_along (hW : NomSepAlg.W1 𝔸 W) (hE : M.Equivariant) (hI : M.NoInvent)
    (hsem : ∀ (π : FinPerm 𝔸) (φ : Fml) (p : Part 𝔸 W Fml), p ∈ sem φ → π • p ∈ sem (π • φ))
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q)
    (hf : E.Fits h q) {B N : Finset 𝔸} {x : X} {h' : W} {q'' : E.Q}
    (hx : M.AExits E D c h q B N x h' q'') :
    Ends M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q
      (Cfg.oneRet Tbl.nil t x ((h', emp) : Part 𝔸 W Fml) o) q'' := by
  -- the run of the first segment beside `E.pool.seg`
  obtain ⟨_, hr', rfl⟩ := (proof_along_poolSeg (M := M) (E := E) sem t o).reach rfl hx.runs.reach
  obtain ⟨B₁, N₁, r₁, -⟩ := ARuns.of_reach hr'
  have e₁ := r₁.exits (Tree.ret_bind x _)
  have e := Cfg.one_hole (S := S) (X := X) Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o emp
  -- the run of the pool, renamed
  obtain ⟨σ₁, c₁, k₁, π, Dp, ht₁, hc₁, hh₁, hK₁, hπ, hreach⟩ :=
    exits_seg hW hE hI hsem hK (FMap.val_single_self _ _)
      (z₀ := ((E.frame q, (optTok W t o).2) : Part 𝔸 W Fml))
      (by rw [e]; exact fitsAt_one (join_comm (join_emp _))) hf
      (σ₀ := Cfg.one Tbl.nil t ⊥ (((emp : W), emp) : Part 𝔸 W Fml) o)
      (z₁ := ((E.frame q'', (optTok W t o).2) : Part 𝔸 W Fml))
      (by rw [e, Tree.cut_thrF]; exact e₁)
  -- the pool at the end of the segment is the pool of `t` at `ret x`
  have hc₁' : c₁ = Tree.ret x := Tree.cut_eq_ret (Cfg.supports_thr hK₁.pool ht₁).2.1 hc₁
  subst hc₁'
  have hσ₁ : σ₁ = Cfg.one Tbl.nil t (Tree.ret x) ((h', emp) : Part 𝔸 W Fml) o :=
    Cfg.eq_of_hole (k := k₁) (k' := emp) (by rw [hh₁, Cfg.one_hole]) ht₁
      (FMap.val_single_self _ _)
  subst hσ₁
  obtain ⟨D₂, hr₂⟩ := proof_reach_rename hE hsem hK hπ hreach
  -- the step of `ret x`
  obtain ⟨w', hj'⟩ := hx.fits hf
  have hst : (sys M sem (E.pool Fml X)).step
      (D₂, Cfg.one Tbl.nil t (Tree.ret x) ((h', emp) : Part 𝔸 W Fml) o, q'') _ :=
    EStep.mk (fitsAt_one (sem := sem) (t := t) (c := Tree.ret x) (o := o) hj')
      (Step.ret (M := M) (FMap.val_single_self _ _)) (Finset.disjoint_empty_left _)
  rw [Cfg.one_dropThr_putOut] at hst
  exact ⟨rfl, _, hr₂.trans (Sys.Reach.step hst)⟩

end Forth

section Back

variable {E : SSA.Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {t : 𝔸} {o : Option Fml}
  {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (E.pool Fml X).Q} {v : Finset 𝔸 × Tree S.R X × W × E.Q}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_not_step_oneRet {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} {u' : Finset 𝔸 × Cfg 𝔸 S W Fml X × E.Q} :
    ¬ (sys M sem E).step (D, Cfg.oneRet T t x p o, q) u' := by
  intro hs
  cases hs with
  | mk _ hst _ => exact Finset.notMem_empty _ hst.mem_pool

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 X] in
theorem proof_not_div_oneRet {E : Env 𝔸 W Fml X} {D : Finset 𝔸} {T : Tbl 𝔸 W Fml} {t : 𝔸} {x : X}
    {p : Part 𝔸 W Fml} {o : Option Fml} {q : E.Q} :
    ¬ (sys M sem E).Div (D, Cfg.oneRet T t x p o, q) := by
  intro hd
  rcases hd.unfold with ⟨s, p', hs⟩ | ⟨u', hs, -⟩
  · cases hs
  · exact proof_not_step_oneRet hs

theorem Back.proof_step (hW : NomSepAlg.W1 𝔸 W) (hR : Back E t o u v)
    (hs : (sys M sem (E.pool Fml X)).step u u') :
    (∃ v', (M.asys E).step v v' ∧ Back E t o u' v') ∨
      ∃ (D' : Finset 𝔸) (x : X) (h : W) (q : E.Q),
        u' = (D', Cfg.oneRet Tbl.nil t x ((h, emp) : Part 𝔸 W Fml) o, q) ∧ Back E t o u' v := by
  cases hR with
  | @ret Dp Da x h q hsub hK => exact (proof_not_step_oneRet hs).elim
  | @run Dp Da c h q hsub hK =>
    have hK' := Known.step hW (s := (Dp, _, _)) hK hs
    cases hs with
    | @mk _ _ σ' _ s B N z hF hst hd =>
      obtain rfl : s = t := Finset.mem_singleton.1 hst.mem_pool
      have ht : (Cfg.one Tbl.nil s (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o :
          Cfg 𝔸 S W Fml X).pool.val s = some (Tree.thrF c, (h, emp)) := FMap.val_single_self _ _
      have hc : Supports (↑Dp : Set 𝔸) c := Tree.proof_supports_of_thrF (Cfg.supports_thr hK.pool ht).2.1
      rcases Tree.cases c with rfl | ⟨x, rfl⟩ | ⟨⟨k, a⟩, κ, rfl⟩
      · exact (hst.not_bot (ht.trans (congrArg (fun c' => some (c', ((h, emp) : Part 𝔸 W Fml)))
          Tree.thrF_bot))).elim
      · obtain ⟨rfl, rfl, rfl⟩ := hst.ret_inv
          (ht.trans (congrArg (fun c' => some (c', ((h, emp) : Part 𝔸 W Fml))) (Tree.thrF_ret x)))
        rw [Cfg.one_dropThr_putOut] at hK' ⊢
        exact Or.inr ⟨_, x, h, q, rfl, Back.ret
          (hsub.trans (Finset.subset_union_left.trans Finset.subset_union_left)) hK'⟩
      · obtain ⟨e, z', b, w', h', he, hj, hact, hj', rfl, rfl⟩ := hst.base_inv
          (ht.trans (congrArg (fun c' => some (c', ((h, emp) : Part 𝔸 W Fml)))
            (Tree.thrF_node_mk k a κ)))
        obtain rfl := join_func hj (hF.thr_join ht he)
        have he1 : e.1 = E.frame q := one_rest_fst he
        have hB : B ⊆ supp (b, w') := by
          obtain ⟨O, -, -, hB, -⟩ := hact
          exact hB
        rw [Cfg.one_setThr'] at hK' ⊢
        refine Or.inl ⟨(Da ∪ B, κ b, h', q), (asys_step_iff (M := M)).2 ⟨z'.1, B, w', ?_,
          step_node_iff.2 ⟨b, hact, ⟨Dp, hc, hd.mono_right Finset.subset_union_left⟩, rfl⟩, ?_,
          hd.mono_right (hsub.trans Finset.subset_union_left), rfl, rfl⟩, Back.run ?_ hK'⟩
        · rw [← he1]
          exact hj.1
        · rw [← he1]
          exact hj'
        · exact Finset.union_subset (hsub.trans (Finset.subset_union_left.trans
            Finset.subset_union_left)) (hB.trans (Finset.subset_union_right.trans
              (Finset.subset_union_right.trans Finset.subset_union_left)))

theorem Back.proof_move (hW : NomSepAlg.W1 𝔸 W) {acc : Bool} (hR : Back E t o u v)
    (hm : (sys M sem (E.pool Fml X)).move u acc u') :
    ∃ v', (M.asys E).move v acc v' ∧ Back E t o u' v' := by
  cases hR with
  | @run Dp Da c h q hsub hK =>
    have hK' := Known.move (M := M) (s := (Dp, _, _)) hK hm
    cases hm with
    | @mk _ _ σ' _ q' B N l z hF hmv hmove hfit hd =>
      obtain ⟨hmE, hNB, hl⟩ := hmv
      subst hl
      obtain ⟨rfl, -⟩ := hmove.quiet_inv
      obtain ⟨z', hF'⟩ := hfit
      have hj : Join h (E.frame q) z.1 := fitsAt_one_fst hF
      have hj' : Join h (E.frame q') z'.1 := fitsAt_one_fst hF'
      have hh : supp (𝔸 := 𝔸) h ⊆ supp z.1 := by
        rw [hW _ _ _ hj]
        exact Finset.subset_union_left
      exact ⟨(Da ∪ B, c, h, q'), (asys_move_iff (M := M)).2 ⟨B, z'.1, hmE, hj',
        hd.mono_right (hsub.trans Finset.subset_union_left),
        hd.mono_right (hh.trans Finset.subset_union_right), rfl, rfl, rfl⟩,
        Back.run (Finset.union_subset (hsub.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)) (hNB ▸ Finset.subset_union_right.trans
            Finset.subset_union_left)) hK'⟩
  | @ret Dp Da x h q hsub hK =>
    have hK' := Known.move (M := M) (s := (Dp, _, _)) hK hm
    cases hm with
    | @mk _ _ σ' _ q' B N l z hF hmv hmove hfit hd =>
      obtain ⟨hmE, hNB, hl⟩ := hmv
      subst hl
      obtain ⟨rfl, -⟩ := hmove.quiet_inv
      obtain ⟨z', hF'⟩ := hfit
      have hj : Join h (E.frame q) z.1 := fitsAt_oneRet_fst hF
      have hj' : Join h (E.frame q') z'.1 := fitsAt_oneRet_fst hF'
      have hh : supp (𝔸 := 𝔸) h ⊆ supp z.1 := by
        rw [hW _ _ _ hj]
        exact Finset.subset_union_left
      exact ⟨(Da ∪ B, Tree.ret x, h, q'), (asys_move_iff (M := M)).2 ⟨B, z'.1, hmE, hj',
        hd.mono_right (hsub.trans Finset.subset_union_left),
        hd.mono_right (hh.trans Finset.subset_union_right), rfl, rfl, rfl⟩,
        Back.ret (Finset.union_subset (hsub.trans (Finset.subset_union_left.trans
          Finset.subset_union_left)) (hNB ▸ Finset.subset_union_right.trans
            Finset.subset_union_left)) hK'⟩

theorem Back.proof_bot (hR : Back E t o u v) (hb : (sys M sem (E.pool Fml X)).bot u) :
    (M.asys E).bot v := by
  cases hR with
  | @run Dp Da c h q hsub hK =>
    obtain ⟨s, p, hs⟩ := hb
    replace hs : (FMap.single t (Tree.thrF c, ((h, emp) : Part 𝔸 W Fml))).val s =
      some ((⊥ : Tree (thrSigF 𝔸 Fml S).R X), p) := hs
    by_cases hst : s = t
    · subst hst
      rw [FMap.val_single_self] at hs
      exact Tree.proof_thrF_eq_bot.1 (Prod.mk.inj (Option.some.inj hs)).1
    · rw [FMap.val_single_of_ne hst] at hs
      cases hs
  | @ret Dp Da x h q hsub hK =>
    obtain ⟨s, p, hs⟩ := hb
    cases hs

theorem Back.proof_reach (hW : NomSepAlg.W1 𝔸 W) (hR : Back E t o u v)
    (h : (sys M sem (E.pool Fml X)).Reach u u') :
    ∃ v', (M.asys E).Reach v v' ∧ Back E t o u' v' :=
  Sys.reach_of (R := Back E t o) (fun u v u' hR ht => by
    rcases ht with hs | ⟨b, hm⟩
    · rcases hR.proof_step hW hs with ⟨v', hv', hR'⟩ | ⟨_, _, _, _, -, hR'⟩
      · exact ⟨v', Sys.Reach.step hv', hR'⟩
      · exact ⟨v, Sys.Reach.refl v, hR'⟩
    · obtain ⟨v', hv', hR'⟩ := hR.proof_move hW hm
      exact ⟨v', Sys.Reach.move hv', hR'⟩) hR h

theorem Back.proof_div (hW : NomSepAlg.W1 𝔸 W) (hR : Back E t o u v)
    (h : (sys M sem (E.pool Fml X)).Div u) : (M.asys E).Div v :=
  ⟨fun v => ∃ u, Back E t o u v ∧ (sys M sem (E.pool Fml X)).Div u, ⟨u, hR, h⟩,
    fun v ⟨u, hR, hd⟩ => by
      rcases hd.unfold with hb | ⟨u', hs, hd'⟩
      · exact Or.inl (hR.proof_bot hb)
      · rcases hR.proof_step hW hs with ⟨v', hv', hR'⟩ | ⟨_, _, _, _, rfl, -⟩
        · exact Or.inr ⟨v', hv', u', hR', hd'⟩
        · exact (proof_not_div_oneRet hd').elim⟩

variable {D : Finset 𝔸} {c : Tree S.R X} {h : W} {q : E.Q}

theorem proof_along_of_divAt (hW : NomSepAlg.W1 𝔸 W)
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q)
    {q' : E.Q}
    (hx : DivAt M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q q') :
    M.ADivAt E D c h q q' := by
  obtain ⟨D', σ', hr, hd⟩ := hx
  obtain ⟨⟨Da, c₁, h₁, q₁⟩, hv, hR'⟩ := (Back.run subset_rfl hK).proof_reach hW hr
  have hd' := hR'.proof_div hW hd
  cases hR' <;> exact ⟨_, _, _, hv, hd'⟩

theorem proof_along_of_ends (hW : NomSepAlg.W1 𝔸 W)
    (hK : Known (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o : Cfg 𝔸 S W Fml X) q)
    {σ' : Cfg 𝔸 S W Fml X} {q'' : E.Q}
    (hx : Ends M sem (E.pool Fml X) D
      (Cfg.one Tbl.nil t (Tree.thrF c) ((h, emp) : Part 𝔸 W Fml) o) q σ' q'') :
    ∃ (B N : Finset 𝔸) (x : X) (h' : W), M.AExits E D c h q B N x h' q'' ∧
      σ' = Cfg.oneRet Tbl.nil t x ((h', emp) : Part 𝔸 W Fml) o := by
  obtain ⟨hemp, D', hr⟩ := hx
  obtain ⟨⟨Da, c₁, h₁, q₁⟩, hv, hR'⟩ := (Back.run subset_rfl hK).proof_reach hW hr
  cases hR' with
  | run _ _ => exact (Finset.singleton_ne_empty t hemp).elim
  | ret _ _ =>
    obtain ⟨B, N, r, -⟩ := ARuns.of_reach hv
    exact ⟨B, N, _, _, r.exits rfl, rfl⟩

end Back

end Pool

end SSA
