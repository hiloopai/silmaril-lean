module

public import Silmaril.SSA.HavocResponse.Sound.Thms
public import Silmaril.SSA.HavocDerivations.Response.Thms
public import Silmaril.Proofs.SSA.HavocResponse.Laws
public import Silmaril.Proofs.SSA.HavocResponse.Runs
public import Silmaril.SSA.KrishnaswamiExtensions.Thread.PoolUnbridgeOrder.Thms

/-! # Recovering a forbidden exit from open-pool equality -/

public section

namespace SSA.HavocResponse.Free.Proofs

open Nom Ref SepAlg SSA.Std Machine HavocDerivations
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸

private noncomputable def family (Q : Assn I Γ) (γ : (I).env Γ) : Fam 𝔸 Unit (Heap 𝔸) :=
  (Q.wk (A := .unit)).fam γ

private theorem den_later (Q : Assn I Γ) (a : Tm sig .pure Γ (.base .loc)) (γ : (I).env Γ) :
    (interpret (Placement.after.region Q .free a (response .unit))).den γ =
      Tree.thrF (later ((I).val a γ) (family Q γ) (family (selected Q) γ)) := by
  rw [Placement.region, interpret, interpret_havoc, den_op, later, Tree.thrF_bind]
  congr 1
  funext u
  rw [den_lam_apply, HavocResponse.Proofs.den_reset, Tree.thrF_bind]
  congr 1
  funext v
  have endTree : (interpret (response (𝔸 := 𝔸) (Γ := Γ) .unit)).den (γ, u) = Tree.ret () := by
    simp only [response, interpret, CTm.den, Model.val, Model.var]
  rw [endTree, Tree.bind_ret]
  rfl

private theorem den_twice (Q : Assn I Γ) (a : Tm sig .pure Γ (.base .loc)) (γ : (I).env Γ) :
    (interpret (Placement.both.region Q .free a (response .unit))).den γ =
      Tree.thrF (twice ((I).val a γ) (family Q γ) (family (selected Q) γ)) := by
  change (interpret (CTm.havoc Q (Placement.after.region Q .free a (response .unit)))).den γ = _
  rw [interpret_havoc, HavocResponse.Proofs.den_reset, den_later, twice, Tree.thrF_bind,
    Tree.thrF_bind]
  rfl

variable {Q : Assn (model 𝔸) Γ} {a : Tm sig .pure Γ (.base .loc)} {γ : (model 𝔸).env Γ}
  {p : Heap 𝔸}

theorem separation (hd : ((Q.wk (A := .unit)).fam γ).Determinate)
    (hp : p ∈ Q.sat γ) (absent : (I).val a γ ∉ p.dom)
    (has : ((selected Q).sat γ).Nonempty) (need : ∀ q ∈ (selected Q).sat γ, (I).val a γ ∈ q.dom) :
    ¬ PoolEqAt (interpret (Placement.both.region Q .free a (response .unit)))
      (interpret (Placement.after.region Q .free a (response .unit)))
      (liftA T (Q.star (((specs 𝔸).sp SEOp.free).preAt a .unit))) := by
  intro eq
  let l := (I).val a γ
  let w := p.set l (.num 0)
  have j : Join p (Heap.single l (.num 0)) w := Heap.join_single absent _
  have mem : ((w, emp), Obs.none) ∈ (liftA T (Q.star (((specs 𝔸).sp SEOp.free).preAt a .unit))).sat γ := by
    rw [free_preAt]
    exact ⟨⟨_, _, hp, ⟨.num 0, rfl⟩, j⟩, rfl, rfl⟩
  let D := insert l (supp (𝔸 := 𝔸) γ ∪ supp w)
  have hg : supp γ ⊆ D := Finset.subset_union_left.trans (Finset.subset_insert _ _)
  have hw : supp w ⊆ D := Finset.subset_union_right.trans (Finset.subset_insert _ _)
  have obs := eq γ _ mem D hg (by rw [supp_prod, NomSepAlg.supp_emp, Finset.union_empty]; exact hw)
  rw [den_twice, den_later] at obs
  let A := family Q γ
  let B := family (selected Q) γ
  have sa : Supports (↑D : Set 𝔸) ((I).exhale .unit A) :=
    supports_exhaleT (((Q.wk (A := .unit)).supp_fam γ).trans hg)
  have sb : Supports (↑D : Set 𝔸) ((I).inhale .unit B) :=
    supports_inhaleT ((((selected Q).wk (A := .unit)).supp_fam γ).trans hg)
  have sl : Supports (↑D : Set 𝔸) (later l A B) :=
    HavocResponse.Proofs.seq_support (supports_freeT (Finset.mem_insert_self _ _))
      (HavocResponse.Proofs.seq_support sa sb)
  have st : Supports (↑D : Set 𝔸) (twice l A B) :=
    HavocResponse.Proofs.seq_support sa (HavocResponse.Proofs.seq_support sb sl)
  have agree : (I).Mt.AgreeNom D (later l A B) (twice l A B) w := agreeNom_iff.mpr
    ⟨obs.2.refNom Heap.w1 mt_equivariant mt_noInvent (T).sem_smul none (Pool.stopOk_empty none)
      (fun _ e => nomatch e) sl st hw,
     obs.1.refNom Heap.w1 mt_equivariant mt_noInvent (T).sem_smul none (Pool.stopOk_empty none)
      (fun _ e => nomatch e) st sl hw⟩
  obtain ⟨_, exit⟩ := later_exits (Q := A) (J := B) hd hp j has
  exact twice_no_exit (Q := A) (J := B) hd hp j need (agree.exitsTo mt_equivariant exit)

end SSA.HavocResponse.Free.Proofs
