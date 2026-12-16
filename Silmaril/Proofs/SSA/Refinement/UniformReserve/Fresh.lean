module

public import Silmaril.SSA.Refinement.UniformReserve.Fresh.Defs
public import Silmaril.SSA.Refinement.UniformReserve.Execution.Thms
public import Silmaril.SSA.Krishnaswami.Tree.Bisim.Thms
public import Silmaril.SSA.KrishnaswamiDesignations.Conc.MetaLawLeft.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-!
# A fresh hidden name on every backedge

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve.Fresh

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

namespace Proofs

theorem onto : Onto erase M K := by
  intro γ y q _
  exact ⟨(0 : ℕ), trivial, rfl⟩

private theorem mapTy : Fixed ℕ (.lab .part K erase M) := by
  refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
  exact .app (.inr rfl) .part (.stoup (.inr rfl) .part) .unit (Fx.le_refl _)

theorem step : Fixed ℕ (.lab .part (.prod K M) source M) := by
  refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
  refine forkThen_ty (ξ := (Comp.all9BA []).c) (u := .app (.snd .stoup) (.var .z)) ?_
  have lab : Fixed ℕ (.lab (ξ := Comp.all9BA [tid, tid]) .part (Ref.LTyR.prod K M).wk.wk
      (.snd .stoup) M.wk.wk) := .snd (.inr rfl) .part (.stoup (.inr rfl) .part)
  exact Ref.CDerOn.app (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part lab (.var .z) (Fx.le_refl _)

private theorem middleTy : Fixed ℕ (.lab .part (.prod K K) middle K) := by
  refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
  refine forkSkip_ty (ξ := (Comp.all9BA []).c) ?_
  exact .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)

private abbrev unitPair := LTy.prod void void
private noncomputable abbrev ctx : Ctx sigD16 := [tid]
private noncomputable abbrev H := (Ref.LTyR.prod K K).wk (A := tid)
private noncomputable abbrev plain : CTm (thr ℕ) ctx (Comp.all9BA ctx) unitPair .reg :=
  .app (.snd .stoup) .unit
private noncomputable abbrev e : CTm (thr ℕ) [tid, tid] (Comp.all9BA [tid, tid]) unitPair (.lab key) :=
  .lam (.app (.snd .stoup) .unit)
private noncomputable abbrev pairMap := CTm.pair (.fst .stoup) e
private noncomputable abbrev jump := (CTm.snd pairMap).app (.var .z)

private theorem pt : Fixed ℕ (.reg .part H plain .top Fx.none) :=
  .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)

private theorem project (b : Bool) : Fixed ℕ (.eqReg b H.wk jump plain.wk .top) := by
  have te : Fixed ℕ (.lab .part H.wk e M.wk.wk) := by
    refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
    exact .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)
  have sel : Fixed ℕ (.lab .part H.wk (.snd pairMap) M.wk.wk) :=
    .snd (.inr rfl) .part (.pair (.inr rfl) .part (.fst (.inr rfl) .part (.stoup (.inr rfl) .part)) te)
  have ta : Fixed ℕ (.reg .part H.wk (.app e (.var .z)) .top Fx.none) :=
    .app (.inr rfl) .part te (.var .z) (Fx.le_refl _)
  have tr : Fixed ℕ (.reg .part (H.wk (A := tid)) plain.wk .top Fx.none) :=
    .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)
  exact .transReg (.inl (by decide))
    (.congApp (.inl (by decide)) (.andBeta2 (.inl (by decide)) sel te) (.var .z))
    (.arrBeta (.inl (by decide)) ta tr)

private theorem eraseID (b : Bool) :
    Fixed ℕ (.eqLab b (.prod K K) left (.lam (forkSkip plain)) M) :=
  .congLam (.inl (by decide)) Fx.none (forkThen_cong (ξ := Comp.all9BA ctx) (project b))

theorem inner : Fixed ℕ (.eqLab false (.prod K K) left via M) := by
  have m : Fixed ℕ (.lab .part H middle.wk K.wk) :=
    middleTy.wk (.inr rfl) (fun _ _ => .inl (by decide)) (fun _ _ => Ref.CLaw.substClosed ax_substClosed) tid
  have a : Fixed ℕ (.reg .part H (.app middle.wk .unit) .top Fx.none) :=
    .app (.inr rfl) .part m .unit (Fx.le_refl _)
  have b : Fixed ℕ (.eqReg false H (.app middle.wk .unit) (forkSkip plain) .top) := by
    have eq : middle.wk (A := tid) = .lam (forkSkip plain).wk := rfl
    rw [eq] at a ⊢
    have wk := Ref.CTm.wk_subst₁ (A := .unit) (forkSkip plain) .unit
    have d : Fixed ℕ (.reg .part H (((forkSkip plain).wk (A := .unit)).subst₁ .unit) .top Fx.none) := by
      rw [wk]; exact forkSkip_ty pt
    have beta := Ref.CDerOn.arrBeta (b := false) (.inr rfl) a d
    rwa [wk] at beta
  exact .transLab (.inr rfl) (eraseID false) (.congLam (.inr rfl) Fx.none (.symmReg (.inr rfl) b))

theorem square : Fixed ℕ (.eqLab true (.prod K K) left right M) :=
  .transLab (.inl (by decide)) (eraseID true) (.congLam (.inl (by decide)) Fx.none (forkSkip_eq pt))

theorem poolLoop : CEqLab (poolEq ℕ) K loopL loopR M :=
  feedback_via (s := exit) (t := source) (t' := target) (u := middle) onto (.lam (.app .unit .stoup))
    (.stoup (.inr rfl) .part) step middleTy mapTy inner square

local instance : Nominal ℕ (thr ℕ).Fml := (thr ℕ).nomF
local instance : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml) := inferInstance

local instance : SepAlg (Part ℕ (Heap ℕ) (thr ℕ).Fml) :=
  (inferInstance : NomSepAlg ℕ (Part ℕ (Heap ℕ) (thr ℕ).Fml)).toSepAlg

private noncomputable abbrev formula := (nothing (A := ℕ) (Γ := [tid])).at ((), (0 : ℕ))
private noncomputable abbrev go (a : ℕ) : (thr ℕ).Tr ((model ℕ).lab (.prod void key)) :=
  joinN a (Tree.ret (.inr a))

private theorem freshJump (x : ℕ) :
    source.den () x = Tree.node (⟨.inr .fork, (formula, formula)⟩ : (thrSigF ℕ (thr ℕ).Fml (model ℕ).sig).Act)
      (Sum.elim go (fun _ => Tree.stopT)) := by
  let back : CTm (thr ℕ) [tid, tid] (Comp.all9BA [tid, tid]) (.prod void key) .reg :=
    .app (.snd .stoup) (.var .z)
  change (forkThen back).den ((), x) = _
  unfold forkThen
  erw [Ref.CTm.den_fork]
  refine congrArg _ (funext ?_)
  rintro (a | b)
  · change (CTm.join (.var .z) back).den (((), x), (thr ℕ).tidN.of a) = go a
    erw [Ref.CTm.den_join]
    have ha : (model ℕ).val (Tm.lg (c := Comp.all9BA [tid, tid]) (.var .z))
        (((), x), (thr ℕ).tidN.of a) = (thr ℕ).tidN.of a := by
      simp only [Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    have hb : back.den (((), x), (thr ℕ).tidN.of a) = Tree.ret (.inr a) := by
      simp only [back, Ref.CTm.den, Tm.lg, Tm.ren, Ref.Interpretation.val]
      rfl
    erw [ha, hb]
  · exact Tree.ret_bind _ _

theorem freshPost {D : Finset ℕ} {P : Set ((model ℕ).lab (.prod void key) × Part ℕ (Heap ℕ) (thr ℕ).Fml)}
    {x a : ℕ} (ha : a ∉ D)
    (h : (model ℕ).Mt.SafeDRev (thr ℕ).sem (fun _ => P) (fun _ => ∅) D (source.den () x) emp) :
    (Sum.inr a, emp) ∈ P := by
  obtain ⟨_, pc, pp, hc, hp, hij⟩ := h.unfold.fork formula formula _ (freshJump x)
  have c : pc = emp := Body.mem_sem_emp.mp hc
  subst pc
  have e : pp = emp := join_cancel (join_comm hp) (join_emp _)
  subst pp
  have j := (hij a ha).2 _ (join_comm (join_emp (hdl (Heap ℕ) a formula)))
  obtain ⟨Q, p, hj, hk⟩ := j.unfold.join a _ rfl
  have eq : Q = formula := by
    have h₁ := hdl_sub (Sub.of_join_left (join_comm hj))
    have h₂ := hdl_sub (Sub.of_join_left (join_emp (hdl (Heap ℕ) a formula)))
    exact congrArg (fun c => c.val) (Option.some.inj (h₁.symm.trans h₂))
  subst Q
  have e : p = emp := join_cancel hj (join_comm (join_emp _))
  subst p
  exact (hk emp (Body.mem_sem_emp.mpr rfl) emp (join_emp _)).unfold.ret _ rfl

theorem noIndex {O : sigD16.Ty} (V : LTyR (thr ℕ).parts [O] key) (idx : Indexed M erase V) :
    ¬ CValidLab (.prod K.wk V) source.wkG V := by
  intro stable
  let x : (model ℕ).lab key := (0 : ℕ)
  let q : LPart ℕ (Heap ℕ) (thr ℕ).Fml := (emp, Obs.none)
  have init : q ∈ V.ex.at () x := idx.cover.sound.1 () x (show q ∈ M.at () x from trivial)
  rw [Ref.LTyR.at_ex] at init
  obtain ⟨o, ho⟩ := init
  let γ : (model ℕ).env [O] := ((), o)
  let D := supp (𝔸 := ℕ) γ ∪ supp x ∪ supp q.1
  obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
  have h := stable γ x q ho D Finset.subset_union_left Finset.subset_union_right
  rw [show source.wkG.den γ = source.den () from Ref.CTm.den_wkG source () o] at h
  obtain ⟨b, hb⟩ := freshPost ha h
  have ret : erase.wkG.den γ a = Tree.ret () := by
    rw [show erase.wkG.den γ = erase.den () from Ref.CTm.den_wkG erase () o]
    rfl
  have k := idx.keeps γ a () (q.1, q.2.set b) hb ret
  change supp (𝔸 := ℕ) a ⊆ supp γ ∪ supp () ∪ supp q.1 at k
  have hu : supp (𝔸 := ℕ) () = ∅ := Finset.subset_empty.1 (supp_subset fun _ _ => rfl)
  rw [supp_name, hu, Finset.union_empty] at k
  exact ha (Finset.union_subset_union Finset.subset_union_left subset_rfl (k (Finset.mem_singleton_self a)))

theorem notTyped : ¬ CEqLab (teqEq ℕ) (.prod K K) left right M := by
  intro h
  let γ : (model ℕ).env [] := ()
  let x : (model ℕ).lab key := (0 : ℕ)
  let q : LPart ℕ (Heap ℕ) (thr ℕ).Fml := (emp, Obs.none)
  let D := supp (𝔸 := ℕ) γ ∪ supp x ∪ supp q.1
  have seg := (h γ x q trivial D Finset.subset_union_left Finset.subset_union_right).2.2.unfold.seg.left
  have ret : right.den γ x = Tree.ret (.inr ()) := rfl
  erw [ret, left, Ref.CTm.den_ssubst_lab, freshJump, Tree.bind_node] at seg
  refine Machine.not_relHalf_cut_thr_ret ?_ .fork _ _ _ D _ seg
  exact fun _ _ _ _ => EndRel.not_inr_inl

theorem noVariant {O : sigD16.Ty} (V : LTyR (thr ℕ).parts [O] key)
    (ρ : (thr ℕ).parts.ty O → (thr ℕ).parts.ty O → Prop)
    (hρ : ∀ (π : FinPerm ℕ) a b, ρ a b → ρ (π • a) (π • b)) (wf : WellFounded ρ)
    {x : (model ℕ).lab key} {b : Obs} (init : (emp, b) ∈ V.ex.at () x) :
    ¬ CValidLab (.prod K.wk (V.lower ρ hρ)) source.wkG V := by
  intro lower
  have impossible (o : (thr ℕ).parts.ty O) :
      ∀ (y : (model ℕ).lab key) (b : Obs), (emp, b) ∉ V.at ((), o) y := by
    induction o using wf.induction with
    | h o ih =>
      intro y b hy
      let γ : (model ℕ).env [O] := ((), o)
      let q : LPart ℕ (Heap ℕ) (thr ℕ).Fml := (emp, b)
      let D := supp (𝔸 := ℕ) γ ∪ supp y ∪ supp q.1
      obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset D
      have h := lower γ y q hy D Finset.subset_union_left Finset.subset_union_right
      rw [show source.wkG.den γ = source.den () from Ref.CTm.den_wkG source () o] at h
      obtain ⟨c, hc⟩ := freshPost ha h
      change (emp, b.set c) ∈ (V.lower ρ hρ).at ((), o) a at hc
      erw [Ref.LTyR.at_lower] at hc
      obtain ⟨o', ho', hz⟩ := hc
      exact ih o' ho' a _ hz
  rw [Ref.LTyR.at_ex] at init
  obtain ⟨o, ho⟩ := init
  exact impossible o x b ho

private noncomputable abbrev next (a : ℕ) := joinN a (loopL.den () a)

private theorem unfoldFresh (x : ℕ) :
    loopL.den () x = Tree.node (⟨.inr .fork, (formula, formula)⟩ : (thrSigF ℕ (thr ℕ).Fml (model ℕ).sig).Act)
      (Sum.elim next (fun _ => Tree.stopT)) := by
  conv_lhs =>
    unfold loopL
    erw [Ref.CTm.den_fix_beta, Ref.CTm.den_ssubst_lab, freshJump, Tree.bind_node]
  refine congrArg _ (funext ?_)
  rintro (a | b)
  · change Tree.bind (go a) _ = next a
    unfold go joinN
    erw [Tree.bind_node, Tree.ret_bind]
    rfl
  · exact Tree.stopT_bind _

theorem sameLoop (x y : ℕ) : loopL.den () x = Repeat.loopL.den () y := by
  let B (u v : (thr ℕ).Tr ((model ℕ).lab void)) := u = v ∨
    (∃ a : ℕ, u = loopL.den () a ∧ v = Repeat.loopL.den () y) ∨
    ∃ a : ℕ, u = next a ∧ v = joinN a (Repeat.loopL.den () y)
  apply Tree.eq_of_bisim B _ (.inr (.inl ⟨x, rfl, rfl⟩))
  rintro u v (he | ⟨a, rfl, rfl⟩ | ⟨a, rfl, rfl⟩)
  · exact .inl he
  · refine .inr (.inr (.inr ⟨_, _, _, unfoldFresh a, Repeat.unfoldSource y, ?_⟩))
    rintro (b | c)
    · exact .inr (.inr ⟨b, rfl, rfl⟩)
    · refine .inl ?_
      change Tree.stopT = Tree.bind (Tree.ret ()) _
      erw [Tree.ret_bind, Tree.stopT_eq]
  · exact .inr (.inr (.inr ⟨_, _, _, rfl, rfl, fun _ => .inr (.inl ⟨a, rfl, rfl⟩)⟩))

end Proofs

end SSA.Designated.SC.Std.UniformReserve.Fresh
