module

public import Silmaril.SSA.ResourceLaws.Precision.Defs

/-! Neel Krishnaswami's theory §5.3. A new counterexample to dropping
precision, with both endpoint triples. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.ResourceLaws.Balance.Proofs

open Nom SepAlg Machine Ref PrimitiveExchange
open scoped Pointwise

private theorem discrete_state (x : State) : supp (𝔸 := ℕ) x = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

private theorem discrete_pair (x : PUnit.{1}) (w : State) : supp (𝔸 := ℕ) (x, w) = ∅ :=
  Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)

private abbrev F := (part.wk (A := .unit)).fam .unit
private noncomputable abbrev c := model.havocT F
private noncomputable abbrev M := model.M
private theorem eqv : M.Equivariant := withGhost_equivariant equivariant
private theorem invt : M.NoInvent := withGhost_noInvent noInvent w1

private theorem once_den : once.den .unit = c := by
  rw [once, RTm.den_havoc]
  exact Tree.bind_ret _

private theorem remove_zero (w : State) : Res.mk ∅ (PUnit.unit, w) ∈ exhaleSet F w := by
  refine ⟨.unit, w, emp, join_emp w, Or.inl rfl, ?_⟩
  have h : supp (𝔸 := ℕ) PUnit.unit = ∅ :=
    Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
  rw [h, Finset.empty_sdiff]

private theorem give (w : State) : M.OutIs (model.exhale .unit F) w (exhaleSet F w) := by
  apply outIs_op
  change orFault (exhaleSet F w) = _
  have hn : (exhaleSet F w).Nonempty := ⟨_, remove_zero w⟩
  simp [orFault, hn.ne_empty]
  rfl

private theorem take (w : State) : M.OutIs (model.inhale .unit F) w (inhaleSet F w) :=
  outIs_op rfl

private theorem add_one (w : State) :
    M.ExitsTo c w (Res.mk ∅ (PUnit.unit, State.mk (w.balance + 1))) := by
  have h := ((give w).2.2 _).mpr (remove_zero w)
  have ht : Res.mk ∅ (PUnit.unit, State.mk (w.balance + 1)) ∈ inhaleSet F w := by
    refine ⟨.unit, ⟨1⟩, ⟨w.balance + 1⟩, Or.inr rfl, rfl, ?_, ?_⟩
    · rw [discrete_state]; simp
    · rw [discrete_pair, Finset.empty_sdiff]
  have k := h.bind eqv invt (d := fun _ => model.inhale .unit F)
    (fun π hf _ => supports_inhale part.wk .unit π hf) (Finset.disjoint_empty_left _)
    (((take w).2.2 _).mpr ht)
  rwa [Res.nu_empty] at k

private theorem step_bound (w : State) : ¬ M.Faults c w ∧
    ∀ v, M.ExitsTo c w (Res.mk ∅ (PUnit.unit, v)) → v.balance ≤ w.balance + 1 := by
  have h := OutIs.bind eqv invt (supports_exhale (part.wk (A := .unit)) .unit)
    (d := fun _ => model.inhale .unit F) (fun π hf _ => supports_inhale part.wk .unit π hf)
    (give w) _ (Finset.Subset.refl _) (fun _ _ u _ _ => take u)
  refine ⟨h.1, fun v hv => ?_⟩
  obtain ⟨B, x, u, o, ex, _, ⟨a, q, z, hq, k, _, rfl⟩, eq⟩ := (h.2.2 _).mp hv
  obtain ⟨b, y, p, j, hp, eq'⟩ := ((give w).2.2 _).mp ⟨_, _, _, ex, rfl⟩
  have hu : u = y := by
    have hb : supp (𝔸 := ℕ) b = ∅ :=
      Finset.subset_empty.mp (supp_subset (t := ∅) fun _ _ => rfl)
    rw [hb, Finset.empty_sdiff] at eq'
    exact congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty eq').1
  rw [Res.nu_mk] at eq
  have hz : z = v := congrArg Prod.snd (Res.eq_of_mk_eq_mk_empty eq.symm).1
  change p.balance = 0 ∨ p.balance = 1 at hp
  change q.balance = 0 ∨ q.balance = 1 at hq
  change y.balance + p.balance = w.balance at j
  change u.balance + q.balance = z.balance at k
  subst z
  subst y
  omega

private theorem triple (r : RTm model [] (.arr .unit) .reg)
    (h : ∀ w, ¬ M.Faults (r.den .unit) w) : TypReg (.arr .unit .top Fx.one) r .top := by
  rintro ⟨⟩ p _ g w _
  refine ⟨h w, fun B x u _ => ⟨B, x, ⟨u.balance - g.balance⟩, u, rfl, ?_, ?_, ?_, trivial⟩⟩
  · rw [discrete_state]; simp
  · exact ⟨∅, fun _ _ => Set.smul_set_univ, Finset.disjoint_empty_right _⟩
  · exact sub_add_cancel _ _

/-- Semantic endpoint typings do not license havoc idempotence or absorption. -/
theorem counterexample :
    ¬ Silmaril.SSA.FixIgnores.Precise part ∧
    TypReg (.arr .unit .top Fx.one) once .top ∧
    TypReg (.arr .unit .top Fx.one) (RTm.havoc part once) .top ∧
    ¬ AgreeReg (RTm.havoc part once) once .top := by
  have twice : (RTm.havoc part once).den .unit = c.bind fun _ => c := by
    rw [RTm.den_havoc, once_den]
  refine ⟨?_, triple once (by rw [once_den]; exact fun w => (step_bound w).1),
    triple _ ?_, ?_⟩
  · intro hp
    have h := (Silmaril.SSA.FixIgnores.precise_iff part).mp hp .unit ⟨0⟩ ⟨1⟩ ⟨1⟩ ⟨0⟩ ⟨1⟩
      (Or.inl rfl) (Or.inr rfl) rfl rfl
    cases h
  · rw [twice]
    intro w hf
    rcases Halts.of_bind eqv eqv.fault (supports_havocT part .unit) hf ∅ with
      h | ⟨_, _, u, _, _, h⟩
    · exact (step_bound w).1 h
    · exact (step_bound u).1 h
  · intro eq
    have h := eq .unit ⟨0⟩ trivial emp ⟨0⟩ (join_emp _)
    rw [once_den, twice] at h
    have ok := (out_eq_iff.mp h.symm).2 (step_bound ⟨0⟩).1
    have step := (add_one ⟨0⟩).bind eqv invt (d := fun _ => c)
      (fun π hf _ => supports_havocT part .unit π hf) (Finset.disjoint_empty_left _) (add_one ⟨1⟩)
    rw [Res.nu_empty] at step
    have bad := (step_bound ⟨0⟩).2 ⟨2⟩ ((ok.1 _).mpr step)
    exact (by decide : ¬ (2 : Int) ≤ 0 + 1) bad

end SSA.ResourceLaws.Balance.Proofs
