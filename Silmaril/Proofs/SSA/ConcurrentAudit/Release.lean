module

public import Silmaril.SSA.ConcurrentAudit.Release.Defs

/-! Total validity of a release on parts excluded by pool fit.
New tests of Neel Krishnaswami's concurrent §5.12. See `NOTICES/KrishnaswamiSSA`. -/

public section

namespace SSA.ConcurrentAudit.Release.Proofs

open Nom SepAlg Ref SSA.Std
open DeterministicRule (unitExit)
open scoped ProdAlg

variable (A : Type) [DecidableEq A] [Infinite A]

theorem unsat (γ : (model A).env Γ) : (thr A).sem ((conflict A).at γ) = ∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro p ⟨x, y, ⟨v, rfl⟩, ⟨w, rfl⟩, j⟩
  exact Heap.not_mem_right j.1 (mem_dom_single _ _) (mem_dom_single _ _)

theorem valid : CValidRegT (unitExit (thr A) Γ) (term A) (pre A) := by
  intro γ q mem D hg _ m O _
  obtain ⟨h, f, ⟨hh, -⟩, ⟨hf, -⟩, j⟩ := mem
  have j' := j.1
  rw [hh, hf] at j'
  have sc := supports_mono hg ((term A).supports_den γ)
  unfold term at sc ⊢
  rw [CTm.den_release] at sc ⊢
  refine Machine.safeDTot_release (cl := LCell.full true ((BodyIn.emp.fml 0).at γ)) sc
    rfl (join_comm j') (pR := emp) rfl (join_comm (join_emp _)) (fun _ => noHeld_emp) ?_
  intro p' jp
  have sd := supports_mono hg ((CTm.destroy free (CTm.retUnit (thr A) Γ)).supports_den γ)
  erw [CTm.den_destroy] at sd ⊢
  refine Machine.safeDTot_destroy sd (join_comm jp) ?_
  intro r hr
  rw [unsat A] at hr
  exact hr.elim

theorem inhabited_input :
    ∃ (γ : (model A).env Γ) (q : LPart A (Heap A) (thr A).Fml),
      q ∈ (pre A).sat γ ∧ q.2 = Obs.none := by
  obtain ⟨a, b, ne⟩ := exists_pair_ne A
  let γ : (model A).env Γ := ((((), a), b), a)
  let h := cellAt 1 one_pos (le_refl 1) true held (BodyIn.emp.fml 0) γ
  let f := cellAt 1 one_pos (le_refl 1) false free (conflict A) γ
  have room : (thr A).lckN.nm ((model A).val free γ) ∉ h.2.2.1.dom := by
    unfold h cellAt held free
    rw [Ref.Model.val_var, Ref.Model.val_var]
    change b ∉ ({a} : Finset A)
    exact fun e => ne (Finset.mem_singleton.mp e).symm
  obtain ⟨p, j⟩ : ∃ p, Join h f p :=
    ⟨_, join_cell_of_not_mem (LCell.full false ((conflict A).at γ)) room⟩
  exact ⟨γ, (p, .none), ⟨(h, .none), (f, .none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, j, join_emp _⟩, rfl⟩

theorem no_fit {γ : (model A).env Γ} {q : LPart A (Heap A) (thr A).Fml}
    (mem : q ∈ (pre A).sat γ) {S : ActSig} {X : Type} {σ : Pool.Cfg A S (Heap A) (thr A).Fml X}
    {g z : Part A (Heap A) (thr A).Fml} (fit : Pool.FitsAt (thr A).sem σ g z) :
    ¬ Sub q.1 z := by
  intro sub
  obtain ⟨h, f, -, ⟨hf, -⟩, j⟩ := mem
  let ℓ := (thr A).lckN.nm ((model A).val free γ)
  have fc : Sub (cell (Heap A) ℓ (LCell.full false ((conflict A).at γ))) z := by
    have step := (Sub.of_join_right j.1).trans sub
    rw [hf] at step
    exact step
  have eq := cell_full_sub fc
  rw [fit.agree.cells ℓ] at eq
  cases he : σ.lk.val ℓ with
  | none => rw [he] at eq; cases eq
  | some e =>
    rw [he] at eq
    rcases e with ⟨R, r | _⟩
    · obtain rfl := congrArg LCell.fml (Option.some.inj eq)
      have mem' := fit.good.free _ _ _ he
      erw [unsat A] at mem'
      exact mem'.elim
    · cases eq

theorem not_typed (ε : (eff A).E Γ) (μ : Mode) :
    ¬ CDer (specs A) (eff A) (ax A) (.reg μ (unitExit (thr A) Γ) (term A) (pre A) ε) := by
  intro h
  obtain ⟨γ, q, hq, no⟩ := inhabited_input A
  exact release_needs_obs h hq no

end SSA.ConcurrentAudit.Release.Proofs
