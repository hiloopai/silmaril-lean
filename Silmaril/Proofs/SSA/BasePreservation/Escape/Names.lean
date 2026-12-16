module

public import Silmaril.SSA.BasePreservation.Escape.Defs

/-! Exact comparison of the two fresh exits, including framed semantic executions. -/

public section

namespace SSA.BasePreservation.Escape.Proofs

open Ref Nom SSA.Std BaseStructure BaseStructure.Standard SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {Q : Assn (model N) (A :: Addr :: Γ)}

theorem target_subset (σ : Subst Γ Δ) :
    (freshExit (Q.substS σ.lift.lift)).Entails ((freshExit Q).substS σ.lift) := by
  rintro ⟨δ, x⟩ w hw
  obtain ⟨y, hy, h⟩ := (freshExit_iff δ x w).mp hw
  change w ∈ Q.sat ((model N).substEnv σ.lift.lift ((δ, y), x)) at h
  rw [Model.substEnv_lift, Model.substEnv_lift] at h
  change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, x))
  rw [Model.substEnv_lift]
  exact (freshExit_iff _ x w).mpr ⟨y, fun hg => hy (supp_substEnv σ δ hg), h⟩

theorem commute_iff (h : NoChoice Q) (σ : Subst Γ Δ) :
    (freshExit Q).substS σ.lift = freshExit (Q.substS σ.lift.lift) ↔ ¬ Collision Q σ := by
  constructor
  · rintro he ⟨δ, x, w, a, hw, hx, hd, ha⟩
    have hv : w ∈ ((freshExit Q).substS σ.lift).sat (δ, x) := by
      change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, x))
      rwa [Model.substEnv_lift]
    rw [he] at hv
    obtain ⟨y, hy, hv⟩ := (freshExit_iff δ x w).mp hv
    change w ∈ Q.sat ((model N).substEnv σ.lift.lift ((δ, y), x)) at hv
    rw [Model.substEnv_lift, Model.substEnv_lift] at hv
    have hm := h.supp_le (y := y) hv hx
    have eq := Finset.mem_singleton.mp ((Finset.mem_union.mp hm).resolve_left ha)
    exact hy (eq ▸ hd)
  · intro hn
    refine Assn.ext fun ⟨δ, x⟩ => Set.Subset.antisymm ?_ (target_subset σ _)
    intro w hw
    change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, x)) at hw
    rw [Model.substEnv_lift] at hw
    refine freshExit_move σ δ x w ?_ hw
    intro b hb
    obtain ⟨hx, hd⟩ := Finset.mem_inter.mp hb
    exact Classical.byContradiction fun ha => hn ⟨δ, x, w, b, hw, hx, hd, ha⟩

theorem hidden_iff :
    Hidden Q ↔ ¬ Collision Q (Subst.ofRen (Ren.wk (A := Addr))) := by
  constructor
  · rintro h ⟨δ, x, w, a, hw, hx, _, ha⟩
    exact ha (h _ _ _ hw hx)
  · intro hn γ x w hw a hx
    by_contra ha
    apply hn
    refine ⟨(γ, a), x, w, a, ?_, hx, ?_, ?_⟩
    · rwa [Model.substEnv_ofRen, Model.renEnv_wk]
    · rw [supp_cons γ (A := Addr), supp_name]
      exact Finset.mem_union_right _ (Finset.mem_singleton_self _)
    · rwa [Model.substEnv_ofRen, Model.renEnv_wk]

theorem framed_exit (s : Site N) (h : Proven s.produce) (σ : Subst s.Γ Δ)
    (δ : (model N).env Δ) {p f w u : Heap N} (hp : p ∈ (s.P.substS σ).sat δ) (hj : Join p f w)
    {B : Finset N} {x : (model N).ty s.A}
    (he : (model N).M.Exits ((s.c.subst σ).den δ) w B x u)
    (hb : Disjoint B (supp f ∪ supp δ)) :
    ∃ q, Join q f u ∧ q ∈ (freshExit (s.Q.substS σ.lift.lift)).sat (δ, x) := by
  let γ := (model N).substEnv σ δ
  have hv := Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ e => e.elim) h γ
  have sw : supp (𝔸 := N) p ⊆ supp γ := by
    refine supp_subset fun π hπ => s.exactPre γ ?_ hp
    have ht := s.P.smul_mem π γ p hp
    rwa [smul_eq_of_fixes_supp hπ] at ht
  rw [RTm.den_subst] at he
  have hd : Disjoint B (supp γ ∪ supp p ∪ supp f) := by
    rw [Finset.union_eq_left.mpr sw, Finset.union_comm]
    exact hb.mono_right (Finset.union_subset_union_right (supp_substEnv σ δ))
  obtain ⟨q, hq, hs⟩ := ((hv.2 .nb s.nb).1 p hp f w hj).2.2 B x u he hd
  have hc : Disjoint B (supp f ∪ supp γ) := by
    rwa [Finset.union_eq_left.mpr sw, Finset.union_comm] at hd
  obtain ⟨q', hq', hpost⟩ := hv.triple.exits ((LTyR.arr s.A (freshExit s.Q) .one).supports_post γ)
    hp hj he hc
  rw [join_cancel hq' hq] at hpost
  refine ⟨q, hq, freshExit_move σ δ x q ?_ hpost⟩
  rw [Finset.union_eq_left.mpr sw] at hs
  intro a ha
  obtain ⟨ho, hδ⟩ := Finset.mem_inter.mp ha
  exact (Finset.mem_union.mp (hs ho)).resolve_right (fun b => Finset.disjoint_left.mp hb b
    (Finset.mem_union_right _ hδ))

theorem valid_target (s : Site N) (h : Proven s.produce) (σ : Subst s.Γ Δ) :
    (s.target σ s.ε₀).Valid := by
  have orig := Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid
    (fun _ _ _ _ e => e.elim) h
  intro δ
  have hv := (ValidReg.substS orig σ δ).holds
  let L := LTyR.arr s.A (freshExit (s.Q.substS σ.lift.lift)) Fx.one
  apply Machine.holdsL_one_iff.mpr
  refine ⟨⟨?_, hv.1.2⟩, hv.2⟩
  intro p hp f w hj
  refine ⟨(hv.triple p hp f w hj).1, fun B x u hx => ?_⟩
  obtain ⟨B', x', u', he, eq, hd⟩ := hx.exists_rep_disjoint (Machine.withGhost_equivariant Std.equivariant)
    (supp f ∪ supp δ)
  obtain ⟨q, hq, hpost⟩ := framed_exit s h σ δ hp hj he hd
  exact ⟨B', x', q, u', eq, hd.mono_right Finset.subset_union_left,
    ⟨supp δ, L.supports_post δ, hd.mono_right Finset.subset_union_right⟩, hq, hpost⟩

end SSA.BasePreservation.Escape.Proofs
