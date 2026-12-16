module

public import Silmaril.SSA.Krishnaswami.Model.RARefine.Thms
public import Silmaril.SSA.SpawnLaws.Thms

/-! The second slot of parallel refinement in Neel Krishnaswami's *ssa-v2*
§9.5. The restriction argument follows Silmaril's FixedFrame.
See `NOTICES/KrishnaswamiSSA`. -/

public section
namespace SSA.SeparationComparison.Proofs
open Nom SepAlg Machine RA
open Silmaril.SSA.SpawnLaws (faults_inter_iff)

variable {A W X Y : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [NomSepAlg A W]
  [Nominal A X] [Nominal A Y] {M : Machine A S W} {D : Finset A} {w : W}
  {c c' : Tree S.R X} {t t' : Tree S.R Y}

theorem swap_inclusion
    (he : ∀ o, M.PExitsTo D c t w o → M.PExitsTo D c' t' w o)
    (hd : M.PDiv D c t w → M.PDiv D c' t' w) :
    (∀ o, M.PExitsTo D t c w o → M.PExitsTo D t' c' w o) ∧
      (M.PDiv D t c w → M.PDiv D t' c' w) := by
  refine ⟨?_, fun div => (hd div.swap).swap⟩
  rintro _ ⟨B, y, x, v, hr, rfl⟩
  obtain ⟨B', x', y', v', hr', eq⟩ := he _ ⟨B, x, y, v, hr.swap, rfl⟩
  obtain ⟨π, hp, hn⟩ := Res.mk_eq_mk.mp eq
  refine ⟨B', y', x', v', hr'.swap, Res.mk_eq_mk.mpr
    ⟨π, congrArg (fun p : (X × Y) × W => (p.1.swap, p.2)) hp, ?_⟩⟩
  simpa only [supp_prod, Finset.union_comm] using hn

private theorem swap_fault (s : M.Sched) (e : M.Equivariant) (i : M.NoInvent)
    (g : Known D c t w) (hf : M.Faults (s.inter c t) w) : M.Faults (s.inter t c) w := by
  obtain ⟨d, u, v, hr, _, bad⟩ := (faults_inter_iff s e i g).mp hf
  exact (faults_inter_iff s e i ⟨g.s₂, g.s₁, g.sw⟩).mpr
    ⟨u, d, v, hr.swap, by simp, bad.symm⟩

private theorem div_inter (s : M.Sched) (e : M.Equivariant) (i : M.NoInvent)
    (g : Known D c t w) : M.Diverges (s.inter c t) w ↔ M.PDiv D c t w := by
  have hs : Supports (↑D : Set A) (s.inter c t) := fun π hπ => by
    rw [s.smul_inter, g.s₁ π hπ, g.s₂ π hπ]
  exact ⟨fun hd => s.pDiv_of_divD i (hd.divD e i hs D) g,
    fun hd => (s.divD_of_pDiv i hd g).diverges⟩

theorem swap_inter (s : M.Sched) (e : M.Equivariant) (i : M.NoInvent)
    (g : Known D c t w) (g' : Known D c' t' w)
    (hh : M.RefAt (s.inter c t) (s.inter c' t') w) :
    M.RefAt (s.inter t c) (s.inter t' c') w := by
  rcases hh with bad | ⟨safe, ex, div⟩
  · exact .inl (swap_fault s e i g' bad)
  have k : Known D t c w := ⟨g.s₂, g.s₁, g.sw⟩
  have k' : Known D t' c' w := ⟨g'.s₂, g'.s₁, g'.sw⟩
  simp only [s.exitsTo_inter_iff e i g, s.exitsTo_inter_iff e i g'] at ex
  rw [div_inter s e i g, div_inter s e i g'] at div
  obtain ⟨hx, hd⟩ := swap_inclusion ex div
  refine .inr ⟨fun bad => safe (swap_fault s e i k bad), ?_, ?_⟩
  · simpa only [s.exitsTo_inter_iff e i k, s.exitsTo_inter_iff e i k'] using hx
  · rwa [div_inter s e i k, div_inter s e i k']

variable {V : Type} [Nominal A V] {c₁ c₂ : Tree (raSig A V).R X} {t₁ t₂ : Tree (raSig A V).R Y}
  {h k u r z : WStore A V}

theorem raW_inter_both
    (l : (raW A V).Refines c₁ c₂ {h}) (b : (raW A V).Refines t₁ t₂ {k})
    (hc : ¬ (raW A V).Faults c₂ h) (ht : ¬ (raW A V).Faults t₂ k)
    (hu : Join k u r) (hw : Join h r z)
    (g : Known D c₁ t₁ z) (g' : Known D c₂ t₂ z) :
    (raW A V).RefAt (raWSched.inter c₁ t₁) (raWSched.inter c₂ t₂) z := by
  have hc' := ((l h rfl _ _ (join_emp h)).resolve_left hc).1
  have ht' := ((b k rfl _ _ (join_emp k)).resolve_left ht).1
  have g₀ : Known D c₂ t₁ z := ⟨g'.s₁, g.s₂, g.sw⟩
  have g₁ : Known D t₁ c₂ z := ⟨g.s₂, g'.s₁, g.sw⟩
  have g₂ : Known D t₂ c₂ z := ⟨g'.s₂, g'.s₁, g.sw⟩
  refine (raW_inter_mono l hc' hc ht' hu hw g g₀).trans ?_
  obtain ⟨_, u', w'⟩ := join_assoc hu (join_comm hw)
  exact swap_inter raWSched raW_equivariant raW_noInvent g₁ g₂
    (raW_inter_mono b ht' ht hc (join_comm u') w' g₁ g₂)

end SSA.SeparationComparison.Proofs
