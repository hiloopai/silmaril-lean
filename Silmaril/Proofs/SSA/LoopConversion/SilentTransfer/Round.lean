module

public import Silmaril.SSA.LoopConversion.SilentTransfer.Defs
public import Silmaril.Proofs.SSA.LoopConversion.SilentTransfer.Compare

/-! Read Neel Krishnaswami's partial label judgments with their actual
tokens and obligations. Allow a smaller invariant at original backedges. -/

@[expose] public section
namespace SSA.LoopConversion.SilentTransfer.Proofs

open Nom SepAlg Machine Pool Designated.SC Designated.Ref Labels
open Designated.SC.Std
open SSA.Std (sigD16 equivariantD16 noInventD16 localActD16)
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A]
  {Γ : Ctx sigD16} {ξ : Comp Γ} {l k m m' : sigD16.LTy}
  {L : LTyR (thr A).parts Γ l} {K : LTyR (thr A).parts Γ k}
  {J : LTyR (thr A).parts Γ m} {J' : LTyR (thr A).parts Γ m'}
  {e : CTm (thr A) Γ ξ l (.lab k)} {h : CTm (thr A) Γ ξ m' (.lab m)}
  {t : CTm (thr A) Γ ξ (.prod k m) (.lab m)} {u : CTm (thr A) Γ ξ (.prod k m') (.lab m')}

noncomputable section

variable {s : Finset A} {γ : (model A).env Γ} {o : Obs}
  {P : Set ((model A).lab m × State A)}

theorem local_den (ph : h.Local) :
    h.den γ = fun x => Tree.thrF (base h γ x) :=
  funext fun x => Refinement.UniformDer.lift_local (CTm.den_local localActD16 Heap.w1 h ph γ x)

theorem respects (hg : supp γ ⊆ s) : Respects s (postD J γ o) := by
  intro π fix x p mem
  rw [← supports_postD J γ o π (fun i h => fix i (hg h))]
  exact Set.smul_mem_smul_set mem

theorem entry {x : (model A).lab m} {q : LPart A (Heap A) (thr A).Fml}
    (had : q ∈ J.at γ x) : (x, q.1) ∈ postD J γ q.2 := by
  obtain ⟨O, eq⟩ := q.2.exists_set
  exact ⟨O, by rw [eq]; exact had⟩

theorem round_safe (vt : CValidLab (.prod K J) t J) :
    ∀ D x p, supp γ ⊆ D → Supports (↑D : Set A) (Tree.ret x : (thr A).Tr ((model A).lab m)) →
      (x, p) ∈ known (postD J γ o) D →
      (model A).Mt.SafeDRev (thr A).sem (branch ((model A).lab k) (known (postD J γ o)))
        (fun _ => ∅) D (t.den γ x) p := by
  rintro D x p hg hx ⟨⟨O, hm⟩, hp⟩
  have v := (vt γ x (p, o.set O) hm D (Finset.union_subset hg (SSA.Ref.supp_of_supports_ret hx)) hp).names
    equivariantD16 Heap.w1 hg hp
  rw [postD_set] at v
  exact v.conseq (by rintro _ ⟨_ | _, _⟩ hy; exact trivial; exact hy) (fun _ => subset_rfl)

def round (hg : supp γ ⊆ s) (vt : CValidLab (.prod K J) t J) :
    Arrow s (known (postD J γ o)) (branch ((model A).lab k) (known (postD J γ o))) :=
  ⟨t.den γ, fun π hp => t.funSupports_den γ π (fun i a => hp i (hg a)),
    fun D x p sub => round_safe vt D x p (hg.trans sub)⟩

def limited (hg : supp γ ⊆ s) (bound : FeedbackWithin J t) :
    Arrow s (known (within s J γ o)) (branch ((model A).lab k) (known (within s J γ o))) where
  run := t.den γ
  sup π hp := t.funSupports_den γ π (fun i a => hp i (hg a))
  safe D x p sub _ mem := by
    have v := bound γ o s x p hg mem.1
    have v' := v.weaken sub (fun _ _ _ => subset_rfl) (fun _ _ _ => subset_rfl)
    exact (v'.namesAt Heap.w1 mem.2).conseq
      (by rintro _ ⟨_ | _, _⟩ hy; exact trivial; exact hy) (fun _ _ h => h.1)

variable (ph : Private h) (vh : CValidLab J' h J) (endH : Terminates J h)

def convert (hg : supp γ ⊆ s) (i : P ⊆ postD J γ o) : LocalMap s P (postD J' γ o) := by
  have conv := Labels.conversion equivariantD16 noInventD16 Heap.w1 localActD16 ph vh endH γ
  refine ⟨base h γ, fun π hp => conv.support π (fun j a => hp j (hg a)), conv.actions, ?_, ?_⟩
  · intro x p mem
    obtain ⟨O, had⟩ := i mem
    have ow : Owned J γ x p.1 := ⟨p.2, o.set O, had⟩
    exact ⟨⟨conv.actions x, conv.safe x _ ow⟩, conv.ends x _ ow⟩
  intro x p y v mem ex
  obtain ⟨O, had⟩ := i mem
  let D := supp (𝔸 := A) γ ∪ supp x ∪ supp p
  have ok := vh γ x (p, o.set O) had D Finset.subset_union_left Finset.subset_union_right
  rw [local_den ph.1] at ok
  obtain ⟨_, _, _, av, eq⟩ := ex.avoiding mt_equivariant D
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Res.eq_of_mk_eq_mk_empty eq.symm).1
  obtain ⟨_, _, path, j⟩ := av.segEnd Heap.w1 (Model.mt_persAct localActD16 Heap.w1)
    ((conv.support.apply x).mono (Finset.coe_subset.mpr Finset.subset_union_left))
    (conv.safe x _ ⟨p.2, o.set O, had⟩) (join_emp p.1)
  have out := ok.segEnd_thrF path
  rw [postD_set, join_func (join_emp _) j] at out
  exact out

theorem edge_den : (Labels.edge (k := k) h).den γ = hat (h.den γ) := by
  funext z
  cases z with
  | inl y => rfl
  | inr x => exact CTm.den_ssubst_lab h (.snd .stoup) γ x

end
end SSA.LoopConversion.SilentTransfer.Proofs
