module

public import Silmaril.SSA.FreshRefill.Total.Thms

/-! Cancellation of temporary storage after generating several names.
Neel Krishnaswami's sequential calculus, theory §5.3. -/

public section

namespace SSA.FreshRefill.Proofs

open Nom SepAlg Machine Ref Silmaril.SSA.FixIgnores

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {k : S.LTy} {A : S.Ty} {n : ℕ}
  (P : Assn I (A :: context I n Γ))

private theorem factor (r : RTm I Γ k .reg) (γ : I.env Γ) :
    (generate n (.inhale A P (.exhale .unit P.wk (liftTail n r).wk.wk))).den γ =
      ((generate n (.inhale A P (.exhale .unit P.wk (RTm.exit .unit)))).den γ).bind
        (fun _ => r.den γ) := by
  induction n generalizing Γ with
  | zero =>
    simp only [generate, liftTail, RTm.den, Tree.bind_assoc, Tree.ret_bind]
    congr 1
    funext a
    congr 1
    funext u
    rw [RTm.den_wk, RTm.den_wk]
  | succ n ih =>
    simp only [generate, liftTail, RTm.den, Tree.bind_assoc]
    congr 1
    funext x
    rw [ih, RTm.den_wk]

variable (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)

include he hi h1 h2 in
/-- Fresh introduction followed by removal restores the whole state.
Precision is required per witness, not uniqueness of the witness. -/
theorem restores (ha : Available n P) (hp : Precise P) (γ : I.env Γ) (w : W) :
    I.M.OutIs ((generate n (.inhale A P (.exhale .unit P.wk (RTm.exit .unit)))).den γ)
      w {Res.mk ∅ (PUnit.unit, w)} := by
  obtain ⟨δ, B, hc⟩ := exists_choices n γ (supp γ ∪ supp w)
  obtain ⟨f, _, d, e⟩ :=
    behavior he hi h1 hc (.inhale A P (.exhale .unit P.wk (RTm.exit .unit))) w (Finset.Subset.refl _)
  have h := outIs_inhaleExhale he hi h1 h2 hp δ w (ha γ w δ B hc)
  have hd := (count hc).2.mono_right Finset.subset_union_right
  have same : Res.nu B (Res.mk ∅ (PUnit.unit, w)) = Res.mk ∅ (PUnit.unit, w) := by
    rw [Res.nu_mk, Finset.union_empty, mk_unit_eq hd]
  refine ⟨mt f.mp h.1, mt d.mp h.2.1, fun o => (e o).trans ?_⟩
  constructor
  · rintro ⟨v, hv, rfl⟩
    rw [Set.mem_singleton_iff.mp ((h.2.2 v).mp hv)]
    exact same
  · rintro rfl
    exact ⟨_, (h.2.2 _).mpr rfl, same.symm⟩

include he hi h1 h2 in
/-- Vector new-inhale-exhale with an arbitrary continuation that cannot
refer to the temporary names or the discarded witness. -/
theorem cancel (ha : Available n P) (hp : Precise P) (r : RTm I Γ k .reg) (F : Assn I Γ) :
    AgreeReg (generate n (.inhale A P (.exhale .unit P.wk (liftTail n r).wk.wk))) r F := by
  intro γ _ _ _ w _
  rw [factor]
  have h := restores P he hi h1 h2 ha hp γ w
  exact out_bind_uniq (withGhost_equivariant he) (withGhost_noInvent hi h1)
    (RTm.supports_den _ γ) (fun π hπ _ => r.supports_den γ π hπ)
    h.1 h.2.1 ((h.2.2 _).mpr rfl) (fun o => (h.2.2 o).mp)

end SSA.FreshRefill.Proofs
