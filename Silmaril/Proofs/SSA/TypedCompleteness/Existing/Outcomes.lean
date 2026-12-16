module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Footprint
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Total

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
variable {r s : Reg sig Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}
  {γ : (model N).env Γ} {w u v : Heap N} {a b : (model N).lab l}

theorem sound {j : Judg (model N) (effects N)} (d : Der (specs N) (effects N) j) : j.Valid :=
  Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid (fun _ _ _ _ h => h.elim) d

theorem post_of_typ (ht : TypReg L (realize (model N) r) P) (hw : w ∈ P.sat γ)
    (hx : (model N).M.Exits ((realize (model N) r).den γ) w ∅ a u) : u ∈ L.at γ a := by
  obtain ⟨q, hj, hq⟩ := (ht γ).exits (L.supports_post γ) hw (join_emp w) hx (Finset.disjoint_empty_left _)
  obtain rfl := join_func hj (join_emp q)
  exact hq

theorem total_of_typ (hr : existing r) (ht : TypReg L (realize (model N) r) P) :
    Der (specs N) (effects N) (.reg .tot (L.set .one) (realize (model N) r) P Fx.detNb) := by
  refine total_of_returns hr fun γ w hw => ?_
  obtain ⟨D, a, u, _, hx⟩ := footprint hr γ w (ht γ w hw _ _ (join_emp w)).1
  exact ⟨a, u, whole hx, post_of_typ ht hw (whole hx)⟩

private theorem concrete {X : Type} [Nominal N X] {x y : X}
    (h : Res.mk (∅ : Finset N) x = Res.mk ∅ y) : x = y := by
  obtain ⟨π, he, hf, _⟩ := Res.exists_perm_of_mk_eq h (supp x)
    (Finset.disjoint_empty_left _) (Finset.disjoint_empty_left _)
  rwa [smul_eq_of_fixes_supp hf] at he

-- One successful execution suffices to derive determinism on that
-- input. The maximal success precondition is equivariant.
theorem unique {A : sig.Ty} {r : Reg sig Γ (.arr A)} {a b : (model N).ty A}
    (hr : existing r) (hx : (model N).M.Exits ((realize (model N) r).den γ) w ∅ a u)
    (hy : (model N).M.ExitsTo ((realize (model N) r).den γ) w (Res.mk ∅ (b, v))) :
    (a, u) = (b, v) := by
  let L : LTyR (model N) Γ (.arr A) := .arr A .top .one
  have dt := total_of_returns (L := L) (P := wp L r) hr (fun _ _ h => h)
  have hd : (model N).M.Det ((realize (model N) r).den γ) ((wp L r).sat γ) :=
    (((sound dt) γ).2 .det trivial).1
  have ho : (model N).M.ExitsTo ((realize (model N) r).den γ) w (Res.mk ∅ (a, u)) :=
    ⟨_, _, _, hx, rfl⟩
  rcases (hd w ⟨a, u, hx, trivial⟩ _ _ (join_emp w)).2 with ⟨_, hn⟩ | ⟨_, _, _, he⟩
  · exact (hn _ ho).elim
  · exact concrete ((he _ ho).trans (he _ hy).symm)

private theorem original_exits (L : LTyR (model N) Γ l) : SubD L ((L.set .one).seq .none) := by
  induction L with
  | top => exact .top
  | arr => exact .arr (fun _ _ h => h) ((Fx.le_none _).trans (Fx.both_le_right _ _))
  | prod _ _ ih jh => exact .prod ih jh

theorem typing_iff (hr : existing r) :
    TypReg L (realize (model N) r) P ↔
      Der (specs N) (effects N) (.reg .tot L (realize (model N) r) P Fx.none) := by
  refine ⟨fun ht => ?_, fun d => (sound d).typ⟩
  have d := Der.thenReg (𝓔 := effects N) (total_of_typ hr ht) Fx.none
  exact .subEffectReg (d.narrowReg (original_exits L)) (Fx.le_none _)

end SSA.TypedCompleteness.Existing.Proofs
