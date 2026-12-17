module

public import Silmaril.Proofs.SSA.BasePreservation.ProtectedNames.Replay

/-! At the root, the input heap uses only parameter names. Avoidance
of the remaining names in the result and heap enables witness exchange. -/

public section
namespace SSA.BasePreservation.ProtectedNames.Proofs
open Ref Nom SSA.Std Escape Parameters BaseStructure Standard Footprints
open scoped ProdAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A : sig.Ty}
  {P : Assn (model N) Γ} {Q : Assn (model N) (A :: Addr :: Γ)}
  {c : RTm (model N) Γ (.arr A) .reg} {ε : Fx} (σ : Subst Γ Δ)

private theorem rebuildWith {ax : Table N} {nb : Bool} {R : Assn (model N) Δ}
    (sound : ∀ {j : Site.J N}, WithTable ax j → j.Valid)
    (hp : ∀ δ w, w ∈ R.sat δ → supp (𝔸 := N) w ⊆ supp ((model N).substEnv σ δ)) (h : Relayed nb c)
    (d : WithTable ax (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) R ε)) :
    WithTable ax (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) R (grade nb)) := by
  let g := Fence.extra (N := N) .full σ
  have ok (δ : (model N).env Δ) : Safe (g.names δ) ((model N).substEnv σ δ) :=
    Finset.disjoint_left.mpr fun _ h k => (Finset.mem_sdiff.mp k).2 h
  have a : g.Good nb (c.subst σ) := fun δ _ => (safe_subst c σ δ).mpr (check_safe c h _ (ok δ))
  refine .conseq (.narrowReg (replayWith sound d g (fun _ => rfl) a) (.arr ?_ (Fx.one_le _))) ?_
  · rintro ⟨δ, a⟩ w ⟨hw, ⟨_, ha⟩, hs⟩
    change w ∈ (freshExit Q).sat ((model N).substEnv σ.lift (δ, a)) at hw
    rw [Model.substEnv_lift] at hw
    refine freshExit_move σ δ a w ?_ hw
    have k : Safe (g.names δ) (a, w) := by
      rw [Safe, supp_prod, Finset.disjoint_union_left]
      exact ⟨ha, hs⟩
    intro x hx
    obtain ⟨hx, he⟩ := Finset.mem_inter.mp hx
    exact Classical.byContradiction fun hj => Finset.disjoint_left.mp k hx (Finset.mem_sdiff.mpr ⟨he, hj⟩)
  · exact fun δ w hw => ⟨hw, trivial, (ok δ).mono_left (hp _ w hw)⟩

theorem tighten {ax : Table N} {nb : Bool} {R : Assn (model N) Δ}
    (sound : ∀ {j : Site.J N}, WithTable ax j → j.Valid)
    (hp : ∀ δ w, w ∈ R.sat δ → supp (𝔸 := N) w ⊆ supp ((model N).substEnv σ δ)) (h : Relayed nb c)
    (d : WithTable ax (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) R ε)) :
    WithTable ax (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one)
      (c.subst σ) R (if nb then Fx.nbOnly else Fx.none)) := by
  have t := rebuildWith σ sound hp h d
  cases nb
  · exact .subEffectReg t (Fx.le_none _)
  · exact .subEffectReg t ⟨False.elim, False.elim, fun _ => rfl⟩

theorem total_relayed (hp : Owned P) (h : Relayed false c)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.none) :=
  tighten (ax := (specs N).ax) σ valid (fun _ => hp _) h d

theorem nonblocking_relayed (hp : Owned P) (h : Relayed true c)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.nbOnly) :=
  tighten (ax := (specs N).ax) σ valid (fun _ => hp _) h d

theorem total_exit (hp : Owned P) (h : Check false c)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.none) :=
  total_relayed σ hp (relayed c h) d

theorem nonblocking_exit (hp : Owned P) (h : Check true c)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.nbOnly) :=
  nonblocking_relayed σ hp (relayed c h) d

theorem typed (hp : Owned P) (h : Eligible c Q σ) (hn : ε.nb)
    (d : Proven (.reg .tot (.arr A ((freshExit Q).substS σ.lift) .one) (c.subst σ) (P.substS σ) ε)) :
    Proven (.reg .tot (.arr A (freshExit (Q.substS σ.lift.lift)) .one) (c.subst σ) (P.substS σ) Fx.nbOnly) := by
  rcases h with h | ⟨h, k⟩
  · exact nonblocking_exit σ hp h d
  · have t := total_exit σ hp h d
    have e : ExitGuard.Restricts (.arr A (freshExit (Q.substS σ.lift.lift)) .one)
        (.arr A ((freshExit Q).substS σ.lift) .one) := ⟨rfl, target_subset σ, k⟩
    exact .subEffectReg (ExitGuard.region e t d) ⟨False.elim, False.elim, fun _ => hn⟩

theorem target (s : Site N) (τ : Subst s.Γ Δ) (h : Eligible s.c s.Q τ)
    (d : Proven (subst (heapSubst N) s.produce τ)) : Proven (s.target τ Fx.nbOnly) := by
  simp only [Site.produce, subst, ctx, csubst] at d
  exact typed τ (Owned.of_exact s.exactPre) h s.nb d

theorem equation {p : Code N Γ} (h : Eligible p.c p.Q σ) (d : Proven (subst (heapSubst N) p.typing σ)) :
    Proven (subst (heapSubst N) (ProducerTest.equation p) σ) := by
  simp only [Code.typing, subst, ctx, csubst] at d
  have t := typed σ (Owned.of_exact p.exactPre) h p.nb d
  exact ProducerTest.alternative σ (ε := Fx.nbOnly) trivial t (.reflReg (.forgetReg t))

end SSA.BasePreservation.ProtectedNames.Proofs
