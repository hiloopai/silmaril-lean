module

public import Silmaril.Proofs.SSA.HeapTypicality.Observed.Local
public import Silmaril.Proofs.SSA.HeapTypicality.Observed.Ordinary

/-! Use the actual finite-heap run for the strong typing and ordinary
separated replies for the comparison. Only the latter needs the safety test. -/

public section
namespace SSA.HeapTypicality.Observed.Proofs
open Ref Nom SSA.Std BaseStructure Standard BasePreservation Escape StagedObservation
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty} {d n : ℕ}
  {r : RTm (model N) Γ (.arr A) .reg} {P : Assn (model N) Γ}
  {Q : Assn (model N) (A :: Addr :: Γ)} {p : Parameters.Code N Γ} (σ : Subst Γ Δ)

/-- Even if the trial was proved in the *larger* context, the denotation
and exact pre-heap are supported by the original parameter tuple. -/
private theorem movePost (hp : Exact P)
    (ok : LocalPost n (r.subst σ) (P.substS σ) ((freshExit Q).substS σ.lift)) :
    LocalPost n (r.subst σ) (P.substS σ) (freshExit (Q.substS σ.lift.lift)) := by
  intro δ w hw
  obtain ⟨hs, out⟩ := ok δ w hw
  refine ⟨hs, fun C a u ex hd hc => ?_⟩
  have hu := out C a u ex hd hc
  change u ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) at hu
  rw [Model.substEnv_lift] at hu
  refine freshExit_move σ δ a u ?_ hu
  rw [RTm.den_subst] at ex
  have hi : (model N).M.NoInvent := Machine.withGhost_noInvent SSA.Std.noInvent Heap.w1
  have h := ex.supp_subset_union hi (r.supports_den _)
  rw [Finset.union_eq_left.mpr (HeapTypicality.Proofs.supp_exact hp hw)] at h
  intro x hx
  obtain ⟨hr, he⟩ := Finset.mem_inter.mp hx
  exact (Finset.mem_union.mp (h hr)).resolve_right (fun hc => Finset.disjoint_left.mp hd hc he)

private theorem atSubst (ok : LocalPost n r P (freshExit Q)) :
    LocalPost n (r.subst σ) (P.substS σ) ((freshExit Q).substS σ.lift) := by
  intro δ w hw
  rw [RTm.den_subst]
  obtain ⟨hs, h⟩ := ok _ w hw
  refine ⟨hs, fun C a u ex hd hc => ?_⟩
  change u ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a))
  rw [Model.substEnv_lift]
  exact h C a u ex (hd.mono_right (supp_substEnv σ δ)) hc

theorem strong (hr : Path A d n r) (hp : Exact P) (ok : LocalPost n r P (freshExit Q)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one)
      (stage true (r.subst σ)) (P.substS σ) Fx.nbOnly) :=
  exact_total (reindex hr σ) (fun _ => hp _) (movePost σ hp (atSubst σ ok))

theorem compare (hr : Path A d n r) (h : ∀ γ, P.sat γ ⊆ safe r γ) :
    Proven (.eqReg (.arr A .top .one) (r.subst σ) (stage true (r.subst σ)) (P.substS σ)) := by
  have k := on_subst (heapSubst N) (by unfold ObservationRelay.Ordinary; decide)
    (fun _ => by unfold ObservationRelay.Ordinary; decide) (checkSafe hr h) σ (fun a => (a.1 rfl).elim)
  exact (through_alloc (R := ObservationRelay.Ordinary) (fun a => a.2 rfl) k).2

theorem equation (hr : Path p.A d n p.c) (h : ∀ γ, p.P.sat γ ⊆ safe p.c γ)
    (ok : LocalPost n p.c p.P (freshExit p.Q)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) :=
  ProducerTest.alternative σ (ε := Fx.nbOnly) trivial (strong σ hr p.exactPre ok) (compare σ hr h)

theorem fresh (hr : Path p.A d n p.c) (h : ∀ γ, p.P.sat γ ⊆ safe p.c γ)
    (t : Proven (ProtectedNames.trial p)) : Proven (ProducerTest.fresh p) := by
  have d := ProtectedNames.original t
  have v := Der.sound SSA.Std.equivariant SSA.Std.noInvent Heap.w1 SSA.Std.w2 SSA.Std.specs_valid
    (fun _ _ _ _ a => a.elim) d
  have e := equation (Subst.ofRen (Ren.wk (A := Addr))) hr h (HeapTypicality.Proofs.local_of_typ v.typ)
  have e := wk_subst (ProducerTest.equation p) Addr ▸ e
  exact .conseqEq e (fun _ _ a => a.1)

theorem site (s : Site N) (k : passes s) (τ : Subst s.Γ Δ) (t : Proven (subst (heapSubst N) s.produce τ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation (ProducerTest.code s)) τ) := by
  obtain ⟨⟨d, n, hr⟩, ok⟩ := k
  simp only [Site.produce, subst, ctx, csubst] at t
  have v := Der.sound SSA.Std.equivariant SSA.Std.noInvent Heap.w1 SSA.Std.w2 SSA.Std.specs_valid
    (fun _ _ _ _ a => a.elim) t
  have hp := movePost τ (n := n) s.exactPre (HeapTypicality.Proofs.local_of_typ (ValidReg.typ v))
  exact ProducerTest.alternative (p := ProducerTest.code s) τ (ε := Fx.nbOnly) trivial
    (exact_total (reindex hr τ) (fun _ => s.exactPre _) hp) (compare τ hr ok)

end SSA.HeapTypicality.Observed.Proofs
