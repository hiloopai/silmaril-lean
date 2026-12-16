module

public import Silmaril.Proofs.SSA.BasePreservation.Generation.Recode

/-! Change the producer, reapply the pinned rule, then use transitivity.
No stronger typing of the original producer is required. -/

public section

namespace SSA.BasePreservation.Generation.Proofs

open Nom Ref SSA.Std BaseStructure BaseStructure.Standard Escape SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {A B : sig.Ty} {l k : sig.LTy}

variable {μ : Mode} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ} {ε : Fx}
  {r t : RTm (model N) Γ l .reg}

private theorem loose (g : Generate r t)
    (d : On (specs N) (HeapTypicality.effects N) NoInv (.reg μ L r P ε)) :
    D (.reg μ L t P Fx.none) ∧ E (.eqReg L r t P) :=
  regular g (.narrowReg (by unfold Regular; decide) (erase_reg d) (SubD.seq L .none))

theorem convert (g : Generate r t)
    (d : On (specs N) (HeapTypicality.effects N) NoInv (.reg μ L r P ε)) :
    Proven (.reg μ L t P ε) ∧ On (specs N) (HeapTypicality.effects N) NoReplace (.eqReg L r t P) := by
  obtain ⟨h, e⟩ := loose g d
  exact ⟨.eqEffectReg (toDer h) (.symmReg (toDer e)) (toMode_reg (toDer d) (Mode.Below.part _)), e⟩

theorem producer {Q : Assn (model N) (A :: Addr :: Γ)} {c b : RTm (model N) Γ (.arr A) .reg}
    (g : Generate c b) (hb : HeapCode b)
    (d : On (specs N) (HeapTypicality.effects N) NoInv (.reg .tot (.arr A (freshExit Q) .one) c P ε)) :
    Producer Q b P :=
  code_producer hb (mono (loose g d).1 (fun _ h => h.1))

variable (s : Site N) {b : RTm (model N) s.Γ (.arr s.A) .reg}

/-- The two actual caller sides can use different criteria. -/
theorem tracked (g : Generate s.c b) (hb : Producer s.Q b s.P)
    (hl : On (specs N) (HeapTypicality.effects N) NoInv s.left) (hr : Live.Tracked s.right) :
    Live.Tracked s.equation := by
  obtain ⟨d, e⟩ := loose (.slet (.lam s.r) g) hl
  let alt := {s with c := b, ε₁ := Fx.none}
  have hc : Live.Tracked alt.left := .of_covered (covered_of_noReplace (regular_insert d trivial))
  have he := Live.Tracked.of_covered (covered_of_noReplace e)
  exact .infer (by decide) (.transReg he (.certified alt hb hc hr)) (fun _ h => h)

/-- Change the producer in the source and apply the rule in the target. -/
theorem substitute (σ : Subst s.Γ Δ) (g : Generate s.c b)
    (hl : On (specs N) (HeapTypicality.effects N) NoInv s.left)
    (hr : Proven (subst (heapSubst N) s.right σ))
    (hb : Proven (({s with c := b} : Site N).target σ ε)) (hn : ε.nb) :
    Proven (subst (heapSubst N) s.equation σ) := by
  obtain ⟨d, e⟩ := loose (.slet (.lam s.r) g) hl
  let alt := {s with c := b, ε₁ := Fx.none}
  have dc : Covered alt.left := covered_of_noReplace (regular_insert d trivial)
  have he := (covered_of_noReplace e).substitute σ
  exact .transReg he (alt.reapply σ hb hn (dc.substitute σ) hr)

/-- Change the producer at an actual caller, potentially after substitution. -/
theorem local_change (g : Generate s.c b)
    (hl : On (specs N) (HeapTypicality.effects N) NoInv s.left)
    (hr : Proven s.right) (hb : Proven (.reg .tot (.arr s.A (freshExit s.Q) .one) b s.P ε)) (hn : ε.nb) :
    Proven s.equation := by
  obtain ⟨d, e⟩ := loose (.slet (.lam s.r) g) hl
  exact .transReg (toDer e) (.replace s.r hb hn s.exactPre s.uniquePost (fun x => ⟨x, rfl⟩) (toDer d) hr)

theorem obstruction (o : Obstruction N) {b : RTm (model N) o.site.Γ (.arr o.site.A) .reg}
    (g : Generate o.site.c b) (hl : On (specs N) (HeapTypicality.effects N) NoInv o.site.left) :
    ¬ Producer o.site.Q b o.site.P := by
  intro hc
  let σ := Subst.ofRen (Ren.wk (Γ := o.site.Γ) (A := o.added))
  obtain ⟨_, hn, hb⟩ := producer_exit σ o.site.exactPre hc
  have he := substitute o.site σ g hl (o.right σ) hb hn
  exact o.after (wk_subst o.site.equation o.added ▸ he)

end SSA.BasePreservation.Generation.Proofs
