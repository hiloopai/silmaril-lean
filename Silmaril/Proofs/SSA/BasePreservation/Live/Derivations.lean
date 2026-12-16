module

public import Silmaril.Proofs.SSA.BasePreservation.Live.Transport
import Silmaril.SSA.VectorTypicality.Names.Thms

/-! S2 for derivations with local producer tests. Adapts the auxiliary
equation elimination of Silmaril's `Escape.Covered.substitute`. -/

public section

namespace SSA.BasePreservation.Live.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Δ : Ctx sig} (s : Site N)
variable {Γ : Ctx sig} {j : Site.J N}

theorem valid (d : Proven j) : j.Valid :=
  Der.sound Std.equivariant Std.noInvent Heap.w1 Std.w2 Std.specs_valid (fun _ _ _ _ h => h.elim) d

theorem count (d : s.produce.Valid) {γ : (model N).env s.Γ} {p f w : Heap N}
    (hp : p ∈ s.P.sat γ) (j : Join p f w) {B : Finset N} {x : (model N).ty s.A} {u : Heap N}
    (hx : (model N).M.Exits (s.c.den γ) w B x u) :
    (Unbound s γ p ∧ (B ∩ supp (x, u)).card = 0) ∨
      (¬ Unbound s γ p ∧ (B ∩ supp (x, u)).card = 1) := by
  have he := ((outcomes s d hp j).2.2 (Res.mk B (x, u))).mp ⟨_, _, _, hx, rfl⟩
  obtain ⟨a, z, q, v, ha, hf, hq, hj, eq⟩ := specOut_canon Heap.w1 s.uniquePost he
  rw [VectorTypicality.live_card eq, unbound_iff s d hp ha hq]
  have h : a ∈ supp (z, v) ↔ a ∈ supp (z, q) := by
    rw [supp_prod, supp_prod, Heap.w1 _ _ _ hj]
    simp only [Finset.mem_union, hf, false_or]
  by_cases hs : a ∈ supp (z, q)
  · exact .inr ⟨not_not_intro hs, by rw [Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (h.mpr hs)),
      Finset.card_singleton]⟩
  · exact .inl ⟨hs, by rw [Finset.disjoint_iff_inter_eq_empty.mp (Finset.disjoint_singleton_left.mpr (mt h.mp hs)),
      Finset.card_empty]⟩

theorem covered (h : Covered j) : Tracked j := by
  induction h with
  | infer hn hs _ ih => exact .infer hn hs ih
  | certified s hc _ _ il ir => exact .certified s hc il ir
  | localExit s hu hc _ _ ic il ir =>
    refine .safe s ?_ ic il ir
    intro γ p hp
    obtain ⟨a, ha⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
    obtain ⟨x, q, hq⟩ := at_name s (valid hc.der) hp ha
    apply (unbound_iff s (valid hc.der) hp ha hq).mpr
    exact fun he => ha (hu γ x q ((freshExit_iff γ x q).mpr ⟨a, ha, hq⟩) he)

private def schema (N : Type) [DecidableEq N] [Infinite N] : Specs (model N) :=
  { specs N with
    ax := fun L r t P => ∀ {Δ : Ctx sig} (σ : Subst _ Δ),
      Proven (.eqReg (L.substS σ) (r.subst σ) (t.subst σ) (P.substS σ)) }

private abbrev Encoded (j : Site.J N) := On (schema N) (HeapTypicality.effects N) NoReplace j

private theorem eliminate (h : Der (schema N) (HeapTypicality.effects N) j) : Proven j := by
  induction h with
  | ax σ F he => exact .frameEq (he σ) F
  | _ => rule_by_tag SSA.Ref.Der <;> assumption

private theorem ordinary {b : Rule} (hn : NoReplace b)
    (h : Step (specs N) (HeapTypicality.effects N) Encoded b j) : Encoded j := by
  cases h with
  | ax _ _ he => exact he.elim
  | _ => rule_by_tag SSA.BaseStructure.On <;> assumption

private theorem apply_subst (h : Encoded j) (σ : Subst (ctx j) Δ) :
    Proven (subst (heapSubst N) j σ) :=
  eliminate (toDer (on_subst (heapSubst N) (by unfold NoReplace; decide)
    (fun _ => by unfold NoReplace; decide) h σ (fun e => (e rfl).elim)))

private theorem term_id {l : sig.LTy} {k : sig.CTy} (r : RTm (model N) Γ l k) :
    r.subst (Subst.id Γ) = r := by
  induction r <;> simp_all [RTm.subst, Subst.lift_id, Tm.subst_id, Assn.substS_id]

private theorem use_schema (s : Site N)
    (h : ∀ {Δ : Ctx sig} (σ : Subst s.Γ Δ), Proven (subst (heapSubst N) s.equation σ)) :
    Encoded s.equation := by
  have e := On.ax (Sg := schema N) (𝓔 := HeapTypicality.effects N) (rules := NoReplace)
    (L₀ := s.L) (r := .slet (.lam s.r) s.c) (r' := statement s.P s.Q s.r) (P₀ := s.P.star s.F)
    (by unfold NoReplace; decide) (Subst.id s.Γ) .emp (@h)
  unfold Encoded Site.equation
  simpa only [LTyR.substS_id, Assn.substS_id, term_id, Std.star_emp, LTyR.star_emp] using e

private theorem encode (d : Tracked j) : Encoded j := by
  induction d with
  | infer hn hs _ ih => exact ordinary hn (step_mono ih hs)
  | safe s h _ _ _ ic il ir =>
    apply use_schema s
    intro Δ σ
    have hn : ¬ Exposes s σ := fun ⟨_, _, _, hp, _, _, hu⟩ => hu (h _ _ hp)
    have hc := retype s (valid (eliminate (toDer ic))) σ hn (apply_subst ic σ)
    exact s.reapply σ hc s.nb (apply_subst il σ) (apply_subst ir σ)
  | certified s h _ _ il ir =>
    apply use_schema s
    intro Δ σ
    obtain ⟨_, hn, hc⟩ := producer_exit σ s.exactPre h
    exact s.reapply σ hc hn (apply_subst il σ) (apply_subst ir σ)

theorem tracked_der (d : Tracked j) : Proven j := eliminate (toDer (encode d))

theorem tracked_subst (d : Tracked j) (σ : Subst (ctx j) Δ) : Proven (subst (heapSubst N) j σ) :=
  apply_subst (encode d) σ

theorem obstruction (o : Obstruction N) :
    o.site.produce.Valid ∧ Exposes o.site (Subst.ofRen (Ren.wk (A := o.added))) ∧ ¬ o.site.ε₀.ro := by
  let σ := Subst.ofRen (Ren.wk (Γ := o.site.Γ) (A := o.added))
  have ht := o.produce (Subst.id _)
  simp only [Site.produce, subst, ctx, LTyR.substS_id, Assn.substS_id, term_id] at ht
  have hv : o.site.produce.Valid := valid ht
  have he : Exposes o.site σ := Classical.byContradiction fun hn =>
    o.noTarget _ o.site.nb (retype o.site hv σ hn (o.produce σ))
  refine ⟨hv, he, fun hr => ?_⟩
  obtain ⟨_, _, _, hp, _, _, hu⟩ := he
  exact hu (read_only o.site hv hr _ _ hp)

end SSA.BasePreservation.Live.Proofs
