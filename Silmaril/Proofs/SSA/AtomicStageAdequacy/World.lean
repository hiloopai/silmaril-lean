module

public import Silmaril.SSA.AtomicStageAdequacy.Fresh.Thms
public import Silmaril.SSA.AtomicStageAdequacy.Match.Thms
public import Silmaril.SSA.MixedSCBounds.Ghost.Thms
public import Silmaril.SSA.KrishnaswamiRunSafety.RA.Atomic.GhostStage.Thms

public section
namespace Silmaril.Proofs.SSA.AtomicStageAdequacy
open Silmaril.SSA.AtomicStageAdequacy
open _root_.SSA SSA.Nom SSA.RAV SSA.RAV.Atomic SSA.SepAlg
open Silmaril.SSA.MixedSCBounds (sc sc_below sc_equivariant)
open scoped ProdAlg

variable {𝔸 Fam Fml X : Type} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 Fam]
  [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  {sem : RSem 𝔸 (CMem 𝔸 Fam) Fml} {app : Fam → Val 𝔸 → Fml}
  {Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X} {Z : RPostS 𝔸 (CMem 𝔸 Fam) Fml}
  {g z : APart 𝔸 Fam Fml} {D B : Finset 𝔸} {x : X} {V : RA.View 𝔸}
  {c : St 𝔸 (gsigW 𝔸 Fam) X × Views 𝔸} {m n : Mem 𝔸}
  {d : WData 𝔸 (gsigW 𝔸 Fam) (CMem 𝔸 Fam) Fml X}

private abbrev Data (𝔸 Fam Fml X : Type) [DecidableEq 𝔸] [Infinite 𝔸]
    [Nominal 𝔸 Fam] [Nominal 𝔸 Fml] [Nominal 𝔸 X] :=
  Finset 𝔸 × WData 𝔸 (gsigW 𝔸 Fam) (CMem 𝔸 Fam) Fml X × APart 𝔸 Fam Fml

private def Inv (sem : RSem 𝔸 (CMem 𝔸 Fam) Fml) (app : Fam → Val 𝔸 → Fml)
    (Q : RPostQ 𝔸 (CMem 𝔸 Fam) Fml X) (Z : RPostS 𝔸 (CMem 𝔸 Fam) Fml)
    (g : APart 𝔸 Fam Fml) (D : Finset 𝔸) (s : St 𝔸 (gsigW 𝔸 Fam) X × Views 𝔸)
    (w : Mem 𝔸) (a : Data 𝔸 Fam Fml X) : Prop :=
  D ⊆ a.1 ∧ AGoodW sem app Q Z g a.1 s.1 s.2 w a.2.1 a.2.2

private theorem advance (hQ : ∀ a b, a ⊆ b → Q a ⊆ Q b) (hZ : ∀ a b, a ⊆ b → Z a ⊆ Z b) :
    ∀ s w a K t w', Inv sem app Q Z g D s w a → RPoolStep (machW 𝔸 Fam) s w K t w' →
      Disjoint K a.1 → ∃ b, Inv sem app Q Z g D t w' b := by
  rintro _ _ _ _ _ _ ⟨hk, h⟩ hs ha
  obtain ⟨K, d', z', he, hw'⟩ := AGoodW.step hQ hZ h hs ha
  exact ⟨(K, d', z'), hk.trans he, hw'⟩

/-- Strengthen Krishnaswami's AGoodW.exits on the physical pool.
The original frame is a factor of the *same* final world in which
the main thread owns the postcondition. Its view grows and the
representative can avoid any prescribed names. -/
theorem framed_exit (hQ : ∀ a b, a ⊆ b → Q a ⊆ Q b) (hZ : ∀ a b, a ⊆ b → Z a ⊆ Z b)
    (hw : AGoodW sem app Q Z g D c.1 c.2 m d z) (hx : RPoolExitsV (machW 𝔸 Fam) c m B x V n)
    (F : Finset 𝔸) :
    ∃ (C : Finset 𝔸) (y : X) (U : RA.View 𝔸) (E : Finset 𝔸) (t own whole : APart 𝔸 Fam Fml),
      Res.mk B (x, V, n) = Res.mk C (y, U, whole.1.1) ∧
      RPoolExitsV (machW 𝔸 Fam) c m C y U whole.1.1 ∧ Disjoint C F ∧ c.2.view Thr.main ≤ U ∧
      D ⊆ E ∧ Join own g whole ∧ SSA.Sub t own ∧ (y, U, t) ∈ Q E := by
  obtain ⟨C, y, w, s, ⟨E, data, whole⟩, ⟨hE, hg⟩, hd, hf, hr, eq⟩ :=
    fresh_exit machW_equivariant (Inv sem app Q Z g D) Prod.fst (advance hQ hZ)
      (y := (D, d, z)) ⟨Finset.Subset.refl _, hw⟩ hx F
  have hm : whole.1.1 = w := hg.mem
  subst w
  obtain ⟨own, hown, hj⟩ := hg.prod.take env_mem_wslots
  obtain ⟨r, _, ht⟩ := hown.take (Finset.mem_erase.mpr
    ⟨by simp, thr_mem_wslots.mpr (St.main_mem_threads s.1)⟩)
  exact ⟨C, y, _, E, data.pt Thr.main, own, whole, eq, hr, hf, exit_mono machW_viewGrows hr,
    hE, join_comm hj, ⟨r, join_comm ht⟩, (hg.done hd).1⟩

/-- At a strong SC exit, replay both schedulers at the *same*
fresh names, result and projected heap. The RA part satisfying
the postcondition occupies the complement of the original frame. -/
theorem matched_frame (hQ : ∀ a b, a ⊆ b → Q a ⊆ Q b) (hZ : ∀ a b, a ⊆ b → Z a ⊆ Z b)
    (hw : AGoodW sem app Q Z g D c.1 c.2 m d z) {h : Heap 𝔸}
    (hx : (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolExits c.1 (erase m) B x h) (F : Finset 𝔸) :
    ∃ (C : Finset 𝔸) (y : X) (U : RA.View 𝔸) (E : Finset 𝔸) (t own whole : APart 𝔸 Fam Fml),
      Res.mk B (x, h) = Res.mk C (y, erase whole.1.1) ∧
      (sc 𝔸 Fam (SSA.Ref.TyDen (Std.base 𝔸))).PoolExits c.1 (erase m) C y (erase whole.1.1) ∧
      RPoolExitsV (machW 𝔸 Fam) c m C y U whole.1.1 ∧ Disjoint C F ∧ c.2.view Thr.main ≤ U ∧
      D ⊆ E ∧ Join own g whole ∧ SSA.Sub t own ∧ (y, U, t) ∈ Q E := by
  obtain ⟨C, y, w, s, ⟨E, data, whole⟩, ⟨hE, hg⟩, hd, hf, hs, hr, eq⟩ :=
    matched_exit (sc_below Fam _) (sc_equivariant Fam _) (Inv sem app Q Z g D) Prod.fst
      (fun _ _ _ h => not_fault_of_not_faults (AGoodW.not_faults hQ hZ h.2))
      (advance hQ hZ) (y := (D, d, z)) ⟨Finset.Subset.refl _, hw⟩ hx F
  have hm : whole.1.1 = w := hg.mem
  subst w
  obtain ⟨own, hown, hj⟩ := hg.prod.take env_mem_wslots
  obtain ⟨r, _, ht⟩ := hown.take (Finset.mem_erase.mpr
    ⟨by simp, thr_mem_wslots.mpr (St.main_mem_threads s.1)⟩)
  exact ⟨C, y, _, E, data.pt Thr.main, own, whole, eq, hs, hr, hf, exit_mono machW_viewGrows hr,
    hE, join_comm hj, ⟨r, join_comm ht⟩, (hg.done hd).1⟩

end Silmaril.Proofs.SSA.AtomicStageAdequacy
