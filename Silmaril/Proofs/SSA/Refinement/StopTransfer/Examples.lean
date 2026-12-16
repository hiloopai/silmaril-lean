module

public import Silmaril.SSA.Refinement.StopTransfer.Examples.Defs
public import Silmaril.SSA.Refinement.RunValidity.Runs
public import Silmaril.SSA.KrishnaswamiValidity.Thread.PoolValidSafe.Thms
import Silmaril.SSA.KrishnaswamiRevised.Thread.PoolLawNewlock.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, invariant-safety §§4, 6, (R-s) after (O2).
New Silmaril example using his newlock–destroy law. -/

public section

namespace SSA.Refinement.StopTransfer.Examples

open Pool SepAlg Nom Machine.DetCounter Observations.Examples NoFault.Examples
open scoped ProdAlg
attribute [local instance] Observations.Examples.parts Observations.Examples.tokens

namespace Proofs

local notation "D₀" => ({0,1} : Finset ℕ)
private noncomputable abbrev S₀ (_ : Finset ℕ) : Set (Part ℕ World PUnit) := {emp}
local notation "M" => mach ℕ

theorem counted_mono : Monotone counted :=
  fun _ _ hd _ ⟨n, e⟩ => ⟨n.trans (Finset.card_le_card hd), e⟩

private theorem known_stop (π : FinPerm ℕ) : π • deposit = deposit :=
  Tree.supports_node_const (s := ∅) (fun _ _ => rfl) (fun ρ _ => Tree.smul_bot ρ) π (by simp)

private theorem rename_destroy (π : FinPerm ℕ) (ℓ : ℕ) :
    π • (destroyN ℓ deposit) = destroyN (π ℓ) deposit := by
  unfold destroyN
  erw [Tree.smul_node_mk (S := thrSigF ℕ PUnit sig), known_stop]
  rfl

private theorem immediate : (M).SafeDRev sem (fun _ => Set.univ) S₀ D₀ deposit emp :=
  Machine.safeD_stopRev (fun π _ => known_stop π) rfl

private theorem delayed_safe : (M).SafeDRev sem (fun _ => Set.univ) counted D₀ delayed emp := by
  have supported : Supports (↑D₀ : Set ℕ) delayed := by
    intro π _
    unfold delayed newlockN
    erw [Tree.smul_node_mk (S := thrSigF ℕ PUnit sig)]
    change newlockN PUnit.unit (fun ℓ => π • destroyN (π⁻¹ ℓ) deposit) = delayed
    simp only [rename_destroy, FinPerm.apply_inv_self, delayed]
  have prec : Precise sem PUnit.unit := fun _ _ _ h k _ _ => h.trans k.symm
  refine Machine.safeD_newlockRev supported prec rfl (join_emp emp) ?_
  intro ℓ fresh p' hj
  have ready : Supports (↑(insert ℓ D₀) : Set ℕ) (destroyN ℓ deposit) := by
    intro π hπ
    rw [rename_destroy, hπ ℓ (by simp)]
  refine Machine.safeD_destroyRev ready hj ?_
  rintro r rfl p hp
  obtain rfl := join_func hp (join_emp emp)
  apply Machine.safeD_stopRev (fun π _ => known_stop π)
  apply counted_mono Finset.subset_union_left
  exact ⟨by simp [Finset.card_insert_of_notMem fresh], rfl⟩

private theorem token {o : Option PUnit} (ho : StopOk sem counted o) : StopOk sem S₀ o := by
  cases o with
  | some _ => exact fun _ => Set.Subset.rfl
  | none =>
    have : (emp : Part ℕ World PUnit) ∈ counted {0,1,2} := ⟨by decide, rfl⟩
    rw [ho _] at this
    exact this.elim

variable {E : Pool.Env ℕ World PUnit PUnit} {t : ℕ} {T : Tbl ℕ World PUnit} {o : Option PUnit}
  {q : E.Q} {D : Finset ℕ} {v : Finset ℕ × Config × E.Q}

private theorem shape (h : (sys M sem E).Reach (D, Cfg.one T t deposit emp o, q) v) :
    v.2.1.pool = FMap.single t (deposit, emp) ∨ v.2.1.pool.dom = ∅ := by
  induction h with
  | refl => exact .inl rfl
  | @tail u v _ tr ih =>
    rcases tr with step | ⟨_, mv⟩
    · cases step with
      | @mk K σ τ q i B N z fit st fresh =>
        have mem := st.mem_pool
        rcases ih with eq | no
        · change σ.pool = _ at eq
          rw [eq] at mem
          have : i = t := Finset.mem_singleton.mp mem
          subst i
          have here : σ.pool.val t = some (deposit, emp) := by rw [eq]; exact FMap.val_single_self ..
          have stop := RunValidity.StopStep.mk here fit st fresh
          obtain ⟨_, _, _, _, ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩⟩ := stop.deposit <;>
            right <;> change σ.pool.dom.erase t = ∅ <;> rw [eq] <;> exact Finset.erase_singleton _
        · change σ.pool.dom = ∅ at no
          simp [no] at mem
    · cases mv with
      | mk _ _ move _ _ => simpa only [move.pool_eq] using ih

private theorem wide : (M).SafeDRev sem (fun _ => Set.univ) S₀ D₀ delayed emp :=
  delayed_safe.weaken (Finset.Subset.refl _) (fun _ _ _ => Set.Subset.rfl)
    (fun _ _ _ _ h => h.2)

private theorem avoids (c : Program) (hc : c = delayed ∨ c = deposit)
    (safe : (M).SafeDRev sem (fun _ => Set.univ) S₀ D₀ c emp) :
    NoFault.Avoids M sem {Observations.dead} counted D₀ c emp := by
  rintro E _ K q t T o hd _ ho hf _ rfl q' ⟨K', σ, run, live, nb, off⟩
  have good := GoodRev.reach run (good_one_of_safeDRev safe hd (token ho) hf)
  obtain ⟨z, fit⟩ := good.fits
  have all := ((LocalOutcomes.disabled_iff fit (LocalOutcomes.goodQRev_not_localFault good) nb).mp off).1
  have done : σ.pool = FMap.single t (deposit, emp) ∨ σ.pool.dom = ∅ → False := by
    rintro (eq | no)
    · have ht : σ.pool.val t = some (deposit, emp) := by rw [eq]; exact FMap.val_single_self ..
      exact LocalOutcomes.waits_node.mp (all t _ _ ht)
    · exact live no
  rcases hc with rfl | rfl
  · have init : NDRel E t PUnit.unit deposit emp 2
        (K, Cfg.one T t delayed emp o, q) (K, Cfg.one T t deposit emp o, q) :=
      .start (Finset.Subset.refl K)
    obtain ⟨⟨_, τ, _⟩, _, hr, rel⟩ := nd_isim.reach init run
    cases rel with
    | start _ | mid _ _ _ _ => exact LocalOutcomes.waits_node.mp (all t _ _ (FMap.val_single_self ..))
    | done _ he =>
      obtain ⟨rfl, _⟩ := Prod.mk.inj he
      exact done (shape hr)
  · exact done (shape run)

private theorem narrow {c d : Program} (hc : c = delayed ∨ c = deposit)
    (h : LeSRev M sem S₀ D₀ c d emp) : NoFault.LeS M sem counted D₀ c d emp := by
  have domain : ∀ {e : Program}, (M).SafeDRev sem (fun _ => Set.univ) S₀ D₀ e emp →
      NoFault.Domain M sem counted D₀ e emp := by
    intro e he
    exact ⟨he.supports, fun E _ D q t T o hd hs ho hf =>
      (NoFault.Domain.of_safe he).free E D q t T o hd hs (token ho) hf⟩
  refine (NoFault.on_iff_of_avoids (avoids c hc h.safe)).mpr ⟨domain h.safe, domain h.safe', ?_⟩
  exact showsLeS_iff.mpr fun E _ D q t T o hd hs ho hf =>
    (showsLeS_iff.mp h.shows) E D q t T o hd hs (token ho) hf

theorem equiv : NoFault.EquivS M sem counted D₀ deposit delayed emp := by
  have h := EquivSRev.newlock_destroy tok_w1 mach_equivariant sem_equivariant wide immediate
  exact ⟨narrow (.inr rfl) h.2, narrow (.inl rfl) h.1⟩

theorem witness :
    let o := some PUnit.unit
    let σ : Config := Cfg.one Tbl.nil 0 deposit emp o
    Start idle D₀ Tbl.nil 0 emp o .unit ∧ StopOk sem counted o ∧ Fits sem σ (idle.part .unit) ∧
    ∃ τ, RunValidity.StopStep M sem idle 0 emp (D₀, σ, .unit) (D₀, τ, .unit) := by
  intro o σ
  have start := (wait_dead (d := deposit)).1
  have hk : Start idle D₀ Tbl.nil 0 emp o .unit :=
    ⟨start.env, start.id, start.tbl, by rw [NomSepAlg.supp_emp]; exact Finset.empty_subset _,
      fun _ _ => supp_subset (fun _ _ => rfl), start.state⟩
  have fits : FitsAt sem σ (idle.part .unit) (emp, (optTok World 0 o).2) :=
    fitsAt_one (join_emp emp)
  have st : Step M sem σ (idle.part .unit) 0 ∅ ∅ (((σ.dropThr 0).setRest emp).dropTok 0) :=
    .stopRest (FMap.val_single_self ..) (tokOne_val_self 0 o) rfl rfl (join_emp _)
  refine ⟨hk, fun _ _ h => h.2, ⟨_, fits⟩, ((σ.dropThr 0).setRest emp).dropTok 0, ?_⟩
  have ev := RunValidity.StopStep.mk (D := D₀) (κ := fun _ => ⊥)
    (FMap.val_single_self 0 (deposit, emp)) fits st (Finset.disjoint_empty_left _)
  simpa only [NomSepAlg.supp_emp, Finset.union_empty] using ev

theorem counted_gap :
    NoFault.EquivS M sem counted D₀ deposit delayed emp ∧
    Outbox.Valid M sem (fun _ => Set.univ) counted D₀ delayed emp ∧
    ¬ NoFault.Stops M sem counted D₀ deposit emp ∧
    ¬ RunValidity.ValidRuns M sem (fun _ => Set.univ) counted D₀ deposit emp := by
  obtain ⟨hk, ho, hf, _, st⟩ := witness
  have no : (emp : Part ℕ World PUnit) ∉ counted D₀ := fun h => by simpa using h.1
  refine ⟨equiv, Outbox.valid_of_safe counted_mono monotone_const delayed_safe, ?_, ?_⟩
  · intro h
    exact no (h idle D₀ .unit 0 Tbl.nil _ (Finset.Subset.refl _) hk ho hf _ _ _ (.refl _)
      _ emp (FMap.val_single_self ..) _ (Finset.Subset.refl _))
  · intro h
    exact no ((h.prefixes idle D₀ .unit 0 Tbl.nil _ (Finset.Subset.refl _) hk ho hf _ (.refl _)).2
      _ _ _ st (.refl _))

theorem source_gap :
    NoFault.EquivS M sem counted D₀ deposit delayed emp ∧
    Pool.ValidRuns M sem (fun _ => Set.univ) counted D₀ delayed emp ∧
    ¬ Pool.ValidRuns M sem (fun _ => Set.univ) counted D₀ deposit emp := by
  have top := delayed_safe.validRuns (fun _ _ _ => Set.Subset.rfl) (fun _ _ h => counted_mono h)
  refine ⟨equiv, top, ?_⟩
  intro h
  obtain ⟨start, tok, fit, _⟩ := witness
  have ok := h.runs idle D₀ .unit 0 Tbl.nil _ (Finset.Subset.refl _) start tok fit _ _ _ (.refl _)
  have bad := ok.stop _ _ (FMap.val_single_self 0 (deposit, emp))
  simpa using bad.1

end Proofs
end SSA.Refinement.StopTransfer.Examples
