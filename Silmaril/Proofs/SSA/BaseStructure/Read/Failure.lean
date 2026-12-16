module

public import Silmaril.SSA.BaseStructure.Read.Defs
import Silmaril.Proofs.SSA.BaseStructure.Read.Domain

/-!
# Two reads separated by an observation

Neel Krishnaswami, *ssa-v2*, `notes/lab-assertions-theory.md` §1.6.
This base proof adapts Silmaril's concurrent `StoupRead` argument.
See `NOTICES/KrishnaswamiSSA` and `docs/projects/compilers/ssa-base-structure.md`.
-/

public section

namespace SSA.BaseStructure.Read.Proofs

open Nom Ref SepAlg
open scoped Pointwise ProdAlg
open Silmaril.SSA.StoupRead (someZero Arg)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]
variable {Γ : Ctx Std.sig}

private theorem impossible (v : Tm Std.sig .pure Γ (.base .loc))
    (γ : (Std.model 𝔸).env Γ) (a : 𝔸) :
    ¬ Admits ((readObserve v).ssubst (.lam (A := .unit) (readJump v.wk))) γ () {a} := by
  rintro ⟨_, b, x, h, D, ⟨z, rfl⟩, hd, hs, go⟩
  change Disjoint {z} D at hd
  change {z} ∪ D ⊆ {a} at hs
  have za : z = a := Finset.mem_singleton.mp (hs (Finset.mem_union_left _ (Finset.mem_singleton_self _)))
  have empty : D = ∅ := by
    apply Finset.subset_empty.mp
    intro y hy
    have ya := Finset.mem_singleton.mp (hs (Finset.mem_union_right _ hy))
    exact (Finset.disjoint_left.mp hd (Finset.mem_singleton.mpr (ya.trans za.symm)) hy).elim
  subst D
  have atAny (u : 𝔸) := (go (Heap.single u (.num 0)) ⟨u, rfl⟩ (Finset.disjoint_empty_right _)).1
  obtain ⟨i, j, ne⟩ := exists_pair_ne 𝔸
  have hi := atAny i
  have hj := atAny j
  rw [Finset.union_empty] at hi hj
  exact ne ((Finset.mem_singleton.mp hi).symm.trans (Finset.mem_singleton.mp hj))

private theorem observe_type (μ : Mode) (v : Tm Std.sig .pure Γ (.base .loc)) :
    Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg μ (.arr .unit .top Fx.one)
      (readObserve v) (Std.pt v (Std.numT 0)) Fx.one) := by
  have h : Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸) (.reg μ (.arr .unit .top Fx.one)
      (readObserve v) ((Std.pt v (Std.numT 0)).star .emp) (Fx.one.both (Fx.one.both Fx.one))) := by
    refine .op (𝓔 := HeapTypicality.effects 𝔸) (Sg := Std.specs 𝔸) (f := Std.SEOp.read)
      (ε := Fx.one.both Fx.one) v (Std.numT 0) ?_
    refine .conseq (.observe (𝓔 := HeapTypicality.effects 𝔸) (P := someZero) (F := .emp)
      (ε := Fx.one) .unit ?_ ?_) ?_
    · intro γ _ _ _ _ _ x y _ _ _ _
      cases x; cases y; rfl
    · exact .conseq (.app .stoup .unit (Fx.one_le _))
        (fun _ _ _ => trivial)
    · rintro ⟨γ, b⟩ w ⟨p, q, ⟨_, hp⟩, hq, j⟩
      refine ⟨p, q, ⟨(Std.model 𝔸).val v γ, ?_⟩, hq, j⟩
      rw [← Std.val_numT 0 γ]
      exact hp
  rw [Std.star_emp] at h
  exact .subEffectReg h (Fx.le_both (Fx.le_refl _) (Fx.le_both (Fx.le_refl _) (Fx.le_refl _)))

private theorem jump_type (μ : Mode) (v : Tm Std.sig .pure Γ (.base .loc)) :
    On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace (.reg μ (.arr .unit .top Fx.one)
      (readJump v) (Std.pt v (Std.numT 0)) Fx.one) := by
  have h : On (Std.specs 𝔸) (HeapTypicality.effects 𝔸) NoReplace (.reg μ (.arr .unit .top Fx.one)
      (readJump v) ((Std.pt v (Std.numT 0)).star .emp) (Fx.one.both Fx.one)) := by
    refine .op (𝓔 := HeapTypicality.effects 𝔸) (Sg := Std.specs 𝔸) (f := Std.SEOp.read)
      (ε := Fx.one) (by unfold NoReplace; decide) v (Std.numT 0) ?_
    exact .conseq (by unfold NoReplace; decide)
      (.app (by unfold NoReplace; decide) (.stoup (by unfold NoReplace; decide)) .unit (Fx.one_le _))
      (fun _ _ _ => trivial)
  rw [Std.star_emp] at h
  exact .subEffectReg (by unfold NoReplace; decide) h (Fx.le_both (Fx.le_refl _) (Fx.le_refl _))

private theorem singleton_owned :
    let v : Tm Std.sig .pure [.base .loc] (.base .loc) := .var .z
    let Q := Std.pt (𝔸 := 𝔸) v (Std.numT 0)
    ∃ γ z, z ∈ Q.sat γ ∧ z.dom = {γ.2} := by
  intro v Q
  obtain ⟨a⟩ := (inferInstance : Nonempty 𝔸)
  refine ⟨(PUnit.unit, a), Heap.single a (.num 0), ?_, rfl⟩
  simp [Q, v, Std.pt, Std.numT, Ref.Model.val, Ref.Model.var, Std.pop]

/-- Under the unchanged standard read contract, unrestricted S4 fails even
from two total typings. Neither typing nor equality can certify the result. -/
theorem region_failure (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : RegionFailure 𝔸 := by
  unfold RegionFailure
  intro v Sg 𝓔 L r t Q
  have hr := observe_type (𝔸 := 𝔸) .tot v
  have hr' := Der.roInv hr trivial Q .emp Fx.one
  refine ⟨_, _, .conseq hr' ?_, ?_, ?_⟩
  · exact fun _ p hp => ⟨p, emp, ⟨hp, hp⟩, rfl, join_emp p⟩
  · have ht := jump_type (𝔸 := 𝔸) .tot (v.wk (B := .unit))
    refine .subLab (by unfold NoReplace; decide) (.lam (by unfold NoReplace; decide) ht) (.arr ?_ (Fx.one_le _))
    rintro ⟨γ, a⟩ z ⟨p, b, ⟨_, hp⟩, rfl, j⟩
    obtain rfl := join_func j (join_emp p)
    change z ∈ (Std.pt (𝔸 := 𝔸) (.var (.s .z)) (Std.numT 0)).sat (γ, a)
    rw [← Std.pt_wk_num]
    exact hp
  · obtain ⟨γ, z, hz, hc⟩ := singleton_owned (𝔸 := 𝔸)
    have bad : ¬ RegBound (r.ssubst t) Q := by
      intro hb
      have b := hb _ z hz
      rw [hc] at b
      exact impossible v γ γ.2 b
    exact ⟨fun _ _ h => bad (necessary h), fun _ h => bad (necessary h).1⟩

/-- Abstracting the first region refutes the label version as well. -/
theorem label_failure (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : LabelFailure 𝔸 := by
  unfold LabelFailure
  intro v Sg 𝓔 L r t Q u
  obtain ⟨M, ε, hr, ht, _⟩ := region_failure 𝔸
  have hw := weaken_nameFree (heapSubst 𝔸) hr .unit (fun a => Std.supp_punit a)
  refine ⟨M, _, .lam hw, ht, ?_⟩
  obtain ⟨γ, z, hz, hc⟩ := singleton_owned (𝔸 := 𝔸)
  have bad (φ : Fx) : ¬ LabBound (u.ssubst t) (.arr .unit Q.wk φ) := by
    intro hb
    have b := hb γ PUnit.unit z hz
    rw [hc] at b
    change Admits ((r.wk (A := .unit)).ssubst t.wk) (γ, PUnit.unit) () {γ.2} at b
    rw [← ssubst_wk] at b
    exact impossible v γ γ.2 ((admits_wk (B := .unit) (r.ssubst t) γ PUnit.unit () _).mp b)
  exact ⟨fun _ φ h => bad φ (necessary h), fun _ φ h => bad φ (necessary h).1⟩

/-- No alternative typing derivation can move the read-only invariant off the active stoup here. -/
theorem active_invariant_needed (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] :
    ∃ (L : LTyR (Std.model 𝔸) [.base .loc] (.arr .unit)) (ε : Fx),
      Der (Std.specs 𝔸) (HeapTypicality.effects 𝔸)
        (.reg .tot L (readObserve (.var .z)) (Std.pt (.var .z) (Std.numT 0)) ε) ∧
      ∀ μ δ, ¬ Scoped (Std.specs 𝔸) (HeapTypicality.effects 𝔸) True
        (.reg μ L (readObserve (.var .z)) (Std.pt (.var .z) (Std.numT 0)) δ) := by
  obtain ⟨L, ε, hr, ht, bad, _⟩ := region_failure 𝔸
  refine ⟨L, ε, hr, fun μ δ h => bad .part δ ?_⟩
  exact ssubst_reg (heapSubst 𝔸) (heap_frame 𝔸) (heap_then 𝔸) (heap_represents 𝔸)
    h (Mode.Below.part μ) (mode_insert ht (Mode.Below.part _))

end SSA.BaseStructure.Read.Proofs
