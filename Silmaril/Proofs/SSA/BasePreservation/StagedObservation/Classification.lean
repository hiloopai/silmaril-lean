module

public import Silmaril.Proofs.SSA.BasePreservation.StagedObservation.Outcomes

/-! Every typing of the original spelling admits every singleton at
the exit. For the equation we needed only one typing of the new spelling. -/

public section
namespace SSA.BasePreservation.StagedObservation.Proofs.Retain
open Nom Ref SSA.Std BaseStructure Standard Escape SepAlg StagedObservation.Retain

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {k : ℕ}
  {w : Heap N} {x y z : N} {γ : (model N).env Γ}
  {P : Assn (model N) Γ} {L : LTyR (model N) Γ (.arr .unit)}
  {H : EffAlg (model N)} {ε : H.E Γ} {m : Mode}

omit [Infinite N] in
theorem pair (h : x ≠ z) : ∃ u, Join (Cell k x) (Cell k z) u := by
  refine ⟨_, Heap.join_iff.mpr ⟨?_, rfl⟩⟩
  rwa [Heap.single_dom, Heap.single_dom, Finset.disjoint_singleton_left, Finset.mem_singleton]

private theorem probe_release (γ : (model N).env Γ) (j : Join (Cell k x) (Cell k y) w) (ne : x ≠ z) :
    Probe (release N k Γ) ((γ, x), y) w () (Cell k z) := by
  refine .obs (release_active γ j) ?_
  rintro a p f ⟨ha, b, hp⟩ jf
  change a = x at ha
  subst a
  refine ⟨empty_of_card ?_, fun D => ?_⟩
  · have t := card jf
    rw [pair_size j, pair_size hp] at t
    omega
  obtain ⟨u, hu⟩ := pair (k := k) ne
  exact ⟨u, ⟨rfl, z, hu⟩, disposed (Γ := Addr :: Addr :: Γ) ((γ, x), y) hu D⟩

private theorem probe (γ : (model N).env Γ) (z : N) :
    Probe (program N k Γ) γ emp () (Cell k z) := by
  refine .alloc {z} (program_active γ) ?_
  intro x hx u j
  rw [val_numT] at j
  rw [join_func j (join_emp _)]
  refine .alloc ∅ (second_active γ) ?_
  intro y _ v a
  rw [val_numT] at a
  exact probe_release γ (join_comm a) (fun eq => hx (Finset.mem_singleton.mpr eq))

theorem forced (d : Der (specs N) H (.reg m L (program N k Γ) P ε)) (hp : emp ∈ P.sat γ) (z : N) :
    Heap.single z (.num k) ∈ L.at γ () :=
  necessary d hp (probe γ z)

theorem typed_iff (X : Assn (model N) (.unit :: Γ)) :
    Proven (.reg .tot (.arr .unit X .one) (program N k Γ) .emp Fx.detNb) ↔
      ∀ γ z, Heap.single z (.num k) ∈ X.sat (γ, ()) :=
  ⟨fun d γ z => forced (γ := γ) d rfl z, fun h => toDer (program_type h)⟩

theorem no_target (N : Type) [DecidableEq N] [Infinite N] (k : ℕ)
    (H : EffAlg (model N)) (m : Mode) (ε : H.E [Addr]) :
    let σ := Subst.ofRen (Ren.wk (A := Addr) (Γ := []))
    ¬ Der (specs N) H (.reg m (.arr .unit (freshExit ((code N k).Q.substS σ.lift.lift)) .one)
      (program N k []).wk (Assn.emp.and .fresh) ε) := by
  intro σ d
  rw [adapt] at d
  let z := Classical.choice (inferInstance : Nonempty N)
  let δ : (model N).env [Addr] := ((), z)
  have hp : emp ∈ (Assn.emp.and Assn.fresh).sat δ := by
    refine ⟨rfl, ?_⟩
    change Disjoint (supp (𝔸 := N) z) (supp (𝔸 := N) (δ.1 : (model N).env []))
    rw [Weakening.empty_support]; exact Finset.disjoint_empty_right _
  have out : Cell k z ∈ (freshExit ((code N k).Q.substS σ.lift.lift)).sat (δ, ()) := forced d hp z
  obtain ⟨a, ha, h⟩ := (freshExit_iff _ _ _).mp out
  change Cell k z ∈ ((((specs N).sp SEOp.alloc).postAt (numT k) .unit).wk (A := .unit)).sat
    ((model N).substEnv σ.lift.lift ((δ, a), ())) at h
  rw [Model.substEnv_lift, Model.substEnv_lift] at h
  change Cell k z = Heap.single a ((model N).val (numT k) ((model N).substEnv σ δ)) at h
  have eq := congrArg Heap.dom h
  rw [Heap.single_dom, Heap.single_dom, Finset.singleton_inj] at eq
  apply ha
  rw [← eq, show supp (𝔸 := N) δ = _ from supp_cons δ.1 δ.2, supp_name]
  exact Finset.mem_union_right _ (Finset.mem_singleton_self _)

end SSA.BasePreservation.StagedObservation.Proofs.Retain
