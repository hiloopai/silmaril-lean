module

public import Silmaril.SSA.Refinement.UniformReserve.Repeat.Defs
public import Silmaril.SSA.KrishnaswamiDec16.Thread.PoolUnbridgeNode.Thms

/-!
# The fixed-axiom square and its unbounded feedback

**Neel Krishnaswami**, *ssa-v2*, concurrent equations §4.6 and refinement §4
at `2c0ba0bf53c31d88694957eb01b89c8a1fb7bd13`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.Designated.SC.Std.UniformReserve.Repeat

open _root_.SSA.Ref _root_.SSA.Std
open _root_.SSA.Designated.Ref _root_.SSA.Designated.Ref.UniformDer _root_.SSA.Designated.Ref.UniformReserve
open ForgetLocation (Label void loc erase exit repeatUnit)
open Nom Pool SepAlg
open scoped Pointwise ProdAlg

namespace Proofs

theorem indexed : Indexed M erase V := by
  constructor
  · exact .arr (fun _ _ _ => trivial) (Fx.le_refl _)
  · exact .arr (fun γ _ _ => ⟨γ.2, rfl⟩) (Fx.le_refl _)
  · intro γ x y q hq _
    change x = γ.2 at hq
    subst x
    rw [Ref.supp_cons]
    exact (Finset.subset_union_right.trans Finset.subset_union_left).trans Finset.subset_union_left

theorem stable : Fixed ℕ (.lab .part (.prod K.wk V) source.wkG V) := by
  refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
  refine forkSkip_ty (ξ := (Comp.all9BA []).g.c) (r := .app (.snd .stoup) (.var .z)) ?_
  have lab : Fixed ℕ (.lab (ξ := (Comp.all9BA []).g.c) .part
      ((Ref.LTyR.prod K.wk V).wk (A := (.base .loc : sigD16.Ty))) (.snd .stoup) V.wk) :=
    .snd (.inr rfl) .part (.stoup (.inr rfl) .part)
  have a := Ref.CDerOn.app (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part lab (.var .z) (Fx.le_refl _)
  refine .conseq (.inr rfl) .part a ?_
  lg_simp
  intro γ q v
  change (thr ℕ).parts.val (.var .z) γ = γ.1.2
  rw [Ref.val_var_z]
  exact v

private theorem mapTy : Fixed ℕ (.lab .part K erase M) := by
  refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
  exact .app (.inr rfl) .part (.stoup (.inr rfl) .part) .unit (Fx.le_refl _)

private abbrev here : Ctx sigD16 := [.base .loc]
private abbrev unitPair := LTy.prod void void
private noncomputable abbrev H := (Ref.LTyR.prod K K).wk (A := (.base .loc : sigD16.Ty))
private noncomputable abbrev e : CTm (thr ℕ) here (Comp.all9BA here) unitPair (.lab loc) :=
  .lam (.app (.snd .stoup) .unit)
private noncomputable abbrev pairMap := CTm.pair (.fst .stoup) e
private noncomputable abbrev jump := (CTm.snd pairMap).app (.var .z)
private noncomputable abbrev jump' : CTm (thr ℕ) here (Comp.all9BA here) unitPair .reg :=
  .app (.snd .stoup) .unit

theorem square : Fixed ℕ (.eqLab true (.prod K K) left right M) := by
  have te : Fixed ℕ (.lab .part H e M.wk) := by
    refine Ref.CDerOn.lam (𝓔 := eff ℕ) (ε := Fx.none) (.inr rfl) .part ?_
    exact .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)
  have sel : Fixed ℕ (.lab .part H (.snd pairMap) M.wk) :=
    .snd (.inr rfl) .part (.pair (.inr rfl) .part (.fst (.inr rfl) .part (.stoup (.inr rfl) .part)) te)
  have tj : Fixed ℕ (.reg .part H jump .top Fx.none) :=
    .app (.inr rfl) .part sel (.var .z) (Fx.le_refl _)
  have ta : Fixed ℕ (.reg .part H (.app e (.var .z)) .top Fx.none) :=
    .app (.inr rfl) .part te (.var .z) (Fx.le_refl _)
  have tr : Fixed ℕ (.reg .part H jump' .top Fx.none) :=
    .app (.inr rfl) .part (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) .unit (Fx.le_refl _)
  have beta : Fixed ℕ (.eqReg true H jump jump' .top) :=
    .transReg (.inl (by decide))
      (.congApp (.inl (by decide)) (.andBeta2 (.inl (by decide)) sel te) (.var .z))
      (.arrBeta (.inl (by decide)) ta tr)
  exact .congLam (.inl (by decide)) Fx.none (.transReg (.inl (by decide)) (forkSkip_eq tj) beta)

theorem loop : Fixed ℕ (.eqLab true K loopL loopR M) :=
  feedback (s := exit) (t := source) (t' := target) indexed (.lam (.app .unit .stoup))
    (.stoup (.inr rfl) .part) stable (.snd (.inr rfl) .part (.stoup (.inr rfl) .part)) mapTy square

theorem notTyped : ¬ CEqLab (teqEq ℕ) (.prod K K) left right M := by
  intro h
  let _ : Nominal ℕ (thr ℕ).Fml := (thr ℕ).nomF
  let _ : NomSepAlg ℕ (Tok ℕ (thr ℕ).Fml) := inferInstance
  let γ : (model ℕ).env [] := ()
  let x : (model ℕ).lab loc := (0 : ℕ)
  let q : LPart ℕ (Heap ℕ) (thr ℕ).Fml := ((emp, emp), Obs.none)
  let D := supp (𝔸 := ℕ) γ ∪ supp x ∪ supp q.1
  have hseg := (h γ x q trivial D Finset.subset_union_left Finset.subset_union_right).2.2.unfold.seg.left
  let r := CTm.join (.var .z) jump.wk
  have l : left.den γ x = (CTm.fork nothing nothing child r).den (γ, x) := rfl
  have u : right.den γ x = Tree.ret (.inr ()) := rfl
  rw [l, Ref.CTm.den_fork, u] at hseg
  refine Machine.not_relHalf_cut_thr_ret ?_ .fork _ _ _ D _ hseg
  exact fun _ _ _ _ => EndRel.not_inr_inl

end Proofs

end SSA.Designated.SC.Std.UniformReserve.Repeat
