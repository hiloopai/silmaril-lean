module

public import Silmaril.SSA.OuterSoundness.Sound
public import Silmaril.SSA.Krishnaswami.Std.Fml.Thms
public import Silmaril.SSA.Krishnaswami.Std.EqTEqEff.Thms

/-!
# A typed separation between pool and inner equations

Neel Krishnaswami gives tree counterexamples in `lean/SSA/Conc/EqPoolNoEff.lean`
after the pin. This client derives a single whole-lock equation in the pinned
standard model and separates all three predicates. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.OuterSoundness.Proofs

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
  (v : Tm sig .pure Γ (.base .lck)) (R : FmlIn (thr 𝔸) Γ)

theorem whole_nonempty (γ : (model 𝔸).env Γ) : ((whole v R).sat γ).Nonempty := by
  let p := cellAt 1 one_pos (le_refl 1) false v R γ
  let o := Obs.obs ⊤ ∅
  refine ⟨(p, o), (p, o), emp, ?_, rfl, join_emp _⟩
  exact ⟨(emp, o), (p, .none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, join_comm (join_emp p), join_emp o⟩

private theorem returns (P : CAssn (thr 𝔸) Γ) :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸)
      (.reg .part (unitExit (thr 𝔸) Γ) (CTm.retUnit (thr 𝔸) Γ) P Fx.one) :=
  .conseq .part (.app .part (.stoup .part) .unit (Fx.le_refl _)) (fun _ _ _ => trivial)

theorem roundTrip_eq :
    Der (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg true (unitExit (thr 𝔸) Γ)
      (roundTrip v) (CTm.retUnit (thr 𝔸) Γ) (whole v R)) := by
  have ht : CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .part (unitExit (thr 𝔸) Γ)
      (roundTrip v) (whole v R) (Fx.both Fx.none (Fx.both Fx.nbOnly Fx.one))) :=
    .acquire1 .part (by simp) (.release .part (by simp) (returns _))
  exact .law (.acquireRelease R v _) (fun _ h => h)
    (.inner trivial ht) (.inner trivial (returns _))

theorem roundTrip_no_effect (π : Pred) (γ : (model 𝔸).env Γ) (D : Finset 𝔸)
    (q : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) :
    ¬ EffAt (effSem 𝔸) π (unitExit (thr 𝔸) Γ) γ D ((roundTrip v).den γ) q := by
  unfold roundTrip
  rw [CTm.den_acquire]
  intro h
  have h' := Machine.PiSafe.unfold h
  have n := h'.node D (Tree.fs 𝔸 _) q.1.1 (by erw [Tree.cut_thr]; exact Machine.SegEnd.ret _ _ _)
  exact n.1 _ _ (Tree.fs_val h'.sup)

private theorem separates (π : Pred) (γ : (model 𝔸).env Γ) {E : EqSem (thr 𝔸)}
    (keep : E.KeepsEffAt (effSem 𝔸) π) :
    ¬ CEqReg E (unitExit (thr 𝔸) Γ) (roundTrip v) (CTm.retUnit (thr 𝔸) Γ) (whole v R) := by
  intro eq
  obtain ⟨q, hq⟩ := whole_nonempty v R γ
  let D : Finset 𝔸 := supp γ ∪ supp q.1
  have hg : supp γ ⊆ D := Finset.subset_union_left
  have hd : supp q.1 ⊆ D := Finset.subset_union_right
  have valid := (Der.inner (by trivial) (returns (whole v R))).standard
  have hr := valid.2 π (by cases π <;> trivial) γ q hq D hg hd
  exact roundTrip_no_effect v π γ D q (EffAt.of_eq_at Heap.w1 keep
    (supports_mono hg ((roundTrip v).supports_den γ))
    (supports_mono hg ((CTm.retUnit (thr 𝔸) Γ).supports_den γ)) hd (eq γ q hq D hg hd) hr)

theorem not_keepsEffAt (π : Pred) : ¬ (poolEq 𝔸).KeepsEffAt (effSem 𝔸) π := by
  intro keep
  obtain ⟨ℓ⟩ := (inferInstance : Nonempty 𝔸)
  let v : Tm sig .pure [.base .lck] (.base .lck) := .var .z
  let R : FmlIn (thr 𝔸) [.base .lck] := BodyIn.emp.fml 0
  exact separates v R π (⟨⟩, ℓ) keep (roundTrip_eq v R).standard

theorem roundTrip_not_inner (γ : (model 𝔸).env Γ) :
    ¬ CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.eqReg false (unitExit (thr 𝔸) Γ)
      (roundTrip v) (CTm.retUnit (thr 𝔸) Γ) (whole v R)) := by
  intro h
  exact separates v R .nb γ keepsEffAt_teqEq_nb ((DeterministicRule.Der.ofCDer h).std_inner rfl)

end SSA.OuterSoundness.Proofs
