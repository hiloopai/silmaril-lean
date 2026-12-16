module

public import Silmaril.SSA.HavocAllocation.Binder.Thms
public import Silmaril.SSA.ContextsComparison.FreeGuard.Thms

/-! # A known frame probes the instant a precise part is released -/

public noncomputable section

namespace SSA.HavocAllocation.Proofs

open Ref SSA.Std Nom SepAlg Machine HavocDerivations
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]

local notation "I" => model A
local notation "M" => Model.Mt (model A)
local notation "Code" => Model.T (model A) A
local notation "Family" => Fam A PUnit (Heap A)
local notation "Loc" => Ty.base SBase.loc

private abbrev reset (P : Family) (c : Code) : Code :=
  Tree.bind (Tree.op (exhaleA .unit P)) fun _ => Tree.bind (Tree.op (inhaleA .unit P)) fun _ => c

private abbrev addCell (l : A) (v : Val A) (c : Code) : Code :=
  Tree.bind (inhalePtT l v) fun _ => c

variable {P : Fam A PUnit (Heap A)} {l y : A} {v : Val A} {h u : Heap A} {D : Finset A}
  {c : (model A).T A}

private theorem supports_reset (hp : supp P ⊆ D) (hs : Supports (↑D : Set A) c) :
    Supports (↑D : Set A) (reset P c) :=
  supports_bind' (supports_exhaleT hp) (fun π f _ =>
    supports_bind' (supports_inhaleT hp) (fun ρ g _ => hs ρ g) π f)

private theorem supports_cell (hl : l ∈ D) (hv : supp v ⊆ D) (hs : Supports (↑D : Set A) c) :
    Supports (↑D : Set A) (addCell l v c) :=
  supports_bind' (supports_inhaleT ((supp_ptF l v).trans (Finset.insert_subset hl hv)))
    (fun π f _ => hs π f)

private theorem releases (hd : P.Determinate) (hh : h ∈ P.sat .unit)
    (hp : supp P ⊆ D) (hs : Supports (↑D : Set A) c) :
    ∃ c', (M).ReachesAv D (reset P c) h c' emp := by
  have st : (M).Step (Tree.op (exhaleA .unit P)) h ∅ (Tree.ret .unit) emp :=
    step_exhale_of Heap.w1 hd (join_comm (join_emp h)) hh
  have hrest : Supports (↑D : Set A) (Tree.bind (Tree.op (inhaleA .unit P)) fun _ => c) :=
    supports_bind' (supports_inhaleT hp) (fun π f _ => hs π f)
  obtain ⟨_, st'⟩ := (st.op_bind (fun π f _ => hrest π f) (Finset.disjoint_empty_left _)).stepN
  exact ⟨_, .step st' (Finset.disjoint_empty_left _) (.refl _ _ _)⟩

/-- Before the inhale we own the original cell at `y`. Afterwards we
retain `l` even while havoc has released all of its input. -/
private theorem retains (hd : P.Determinate) (hh : h ∈ P.sat .unit) (hy : y ∈ h.dom)
    (r : (M).Reaches (addCell l v (reset P (Tree.ret l))) h c u) :
    y ∈ u.dom ∨ l ∈ u.dom := by
  cases r with
  | refl => exact .inl hy
  | step i r =>
    obtain ⟨_, rfl, st⟩ := i.of_op_bind
    have cell := (step_inhale_pt_iff.mp st).1
    right
    cases r with
    | refl => simp [Heap.join_dom cell]
    | step e r =>
      obtain ⟨_, rfl, se⟩ := e.of_op_bind
      obtain ⟨_, hg, j, _⟩ := exhale_step_state Heap.w1 hd se
      rw [(hd j (join_comm cell) hg hh).2] at r
      cases r with
      | refl => simp
      | step k r =>
        obtain ⟨_, rfl, si⟩ := k.of_op_bind
        obtain ⟨_, _, j', _⟩ := inhale_step_part Heap.w1 (join_emp _) si (join_emp _)
        cases r with
        | refl => simp [Heap.join_dom j']
        | step bad _ => exact ((M).not_step_ret bad).elim

private theorem no_refinement (hd : P.Determinate) (hh : h ∈ P.sat .unit) (hy : y ∈ h.dom)
    (hp : supp P ⊆ D) (hs : Supports (↑D : Set A) c) :
    ¬ (M).RefNom D (reset P c) (addCell l v (reset P (Tree.ret l))) h := by
  intro hr
  let g := (Heap.single y (.num 0)).set l (.num 0)
  let G := D ∪ supp g
  have dg : D ⊆ G := Finset.subset_union_left
  have sg : Supports (↑G : Set A) g :=
    (supp_supports g).mono (Finset.coe_subset.mpr Finset.subset_union_right)
  obtain ⟨_, r⟩ := releases hd hh (hp.trans dg) (hs.mono (Finset.coe_subset.mpr dg))
  obtain ⟨_, _, t, _, j⟩ := ContextsComparison.FreeGuard.reachable_room hr dg sg r
    ⟨_, join_comm (join_emp _)⟩
  rcases retains hd hh hy t with e | e
  · exact Heap.not_mem_right j e (by simp [g])
  · exact Heap.not_mem_right j e (by simp [g])

variable {Γ : Ctx sig} {Q : Assn (model A) Γ} {w : Tm sig .pure Γ (.base .val)} {γ : (model A).env Γ}
  {r : CTm (thr A) (.base .loc :: Γ) (.arr (.base .loc)) .reg}

private theorem den_return :
    (response (𝔸 := A) (Γ := Γ) Loc).den (γ, l) = Tree.thrF (Tree.ret l : Code) := by
  rw [Tree.thrF_ret]
  simp only [response, CTm.den, Model.val, Model.var]

private theorem den_reset (er : r.den (γ, l) = Tree.thrF c) :
    (CTm.havoc Q.wk r).den (γ, l) = Tree.thrF (reset ((Q.wk (A := .unit)).fam γ) c) := by
  rw [den_havoc, er, Model.havocT, Tree.thrF_bind, Tree.bind_assoc, reset,
    Tree.thrF_bind, Tree.thrF_bind]
  rfl

private theorem den_cell (er : r.den (γ, l) = Tree.thrF c) :
    (supply (pt (.var .z) w.wk) r).den (γ, l) = Tree.thrF (addCell l ((I).val w γ) c) := by
  rw [supply, den_inhale, fam_pt_new, addCell, Tree.thrF_bind]
  congr 1
  funext z
  exact (CTm.den_wk r _ z).trans er

local instance : SepAlg (Tok A (thr A).Fml) :=
  (inferInstance : NomSepAlg A (Tok A (thr A).Fml)).toSepAlg

theorem not_showsLe (hd : ((Q.wk (A := .unit)).fam γ).Determinate)
    (hh : h ∈ Q.sat γ) (hy : y ∈ h.dom) (he : supp γ ⊆ D) (hl : l ∈ D) (hu : supp h ⊆ D)
    (p : Placement) (hne : p ≠ .after) :
    ¬ Pool.ShowsLe M (thr A).sem D ((body p Q w (response Loc)).den (γ, l))
      ((body .after Q w (response Loc)).den (γ, l)) (h, emp) := by
  let P := (Q.wk (A := .unit)).fam γ
  have hp : supp P ⊆ D := (Assn.supp_fam _ γ).trans he
  have hv : supp ((I).val w γ) ⊆ D := (supp_val w γ).trans he
  have hr : Supports (↑D : Set A) (Tree.ret l : Code) :=
    fun π f => by rw [Tree.smul_ret]; exact congrArg Tree.ret (f l hl)
  have e : (body .after Q w (response Loc)).den (γ, l) =
      Tree.thrF (addCell l ((I).val w γ) (reset P (Tree.ret l))) :=
    den_cell (den_reset den_return)
  obtain ⟨c, hc, eq⟩ : ∃ c : Code, Supports (↑D : Set A) c ∧
      (body p Q w (response Loc)).den (γ, l) = Tree.thrF (reset P c) := by
    cases p with
    | before => exact ⟨_, supports_cell hl hv hr, den_reset (den_cell den_return)⟩
    | after => exact (hne rfl).elim
    | both => exact ⟨_, supports_cell hl hv (supports_reset hp hr), den_reset e⟩
  intro le
  rw [eq, e] at le
  apply no_refinement (l := l) (v := (I).val w γ) hd hh hy hp hc
  exact le.refNom Heap.w1 mt_equivariant mt_noInvent (thr A).sem_smul none (Pool.stopOk_empty none)
    (fun _ e => nomatch e) (supports_reset hp hc) (supports_cell hl hv (supports_reset hp hr)) hu

theorem pool_requires_emp (p : Placement) (hne : p ≠ .after)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate)
    (e : PoolEqAt (body p Q w (response Loc)) (body .after Q w (response Loc))
      ((liftA (thr A) Q).wk.and Assn.fresh)) : Q.Entails .emp := by
  intro γ h hh
  change h = Heap.empty
  apply Heap.ext_val
  funext y
  change h.val y = none
  by_contra hy
  obtain ⟨l, fresh⟩ := Finset.exists_notMem (supp (𝔸 := A) γ ∪ supp h)
  let D : Finset A := insert l (supp γ ∪ supp h)
  have he : supp γ ⊆ D := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hu : supp h ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have hl : l ∈ D := Finset.mem_insert_self _ _
  have entry : ((h, emp), Obs.none) ∈
      ((liftA (thr A) Q).wk.and (Assn.fresh (A := Loc))).sat (γ, l) := by
    refine ⟨⟨hh, rfl, rfl⟩, ?_⟩
    change Disjoint (supp (𝔸 := A) l) (supp γ)
    rw [supp_name, Finset.disjoint_singleton_left]
    exact fun m => fresh (Finset.mem_union_left _ m)
  apply not_showsLe (w := w) (hd γ) hh ((h.hdom y).mpr hy) he hl hu p hne
  refine (e (γ, l) _ entry D ?_ ?_).1
  · rw [supp_prod, supp_name]
    exact Finset.union_subset he (Finset.singleton_subset_iff.mpr hl)
  · rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]
    exact hu

theorem open_iff (b : Bool) (p : Placement) (hne : p ≠ .after)
    (hd : ∀ γ, ((Q.wk (A := .unit)).fam γ).Determinate) :
    CDer (specs A) (eff A) (ax A) (.eqReg b (resultType Q SEOp.alloc w .unit).wk
      (body p Q w (response Loc)) (body .after Q w (response Loc)) ((liftA (thr A) Q).wk.and Assn.fresh))
      ↔ Q.Entails .emp := by
  refine ⟨fun eq => pool_requires_emp p hne hd (OuterSoundness.region eq).2.2, ?_⟩
  intro sub
  have test := empty_body (b := b) (F := .emp) hd (response_typed (Q := Q) (w := w)) p sub
  rw [wk_emp, star_emp] at test
  exact test.eqConseq fun _ _ hx => hx.1

end SSA.HavocAllocation.Proofs
