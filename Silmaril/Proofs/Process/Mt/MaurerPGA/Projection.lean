module

public import Silmaril.Process.Mt.MaurerPGA.Defs
public import Silmaril.Process.Mt.Drf.Thms

@[expose] public section

namespace Silmaril.Proofs.Process.Mt.MaurerPGA

open Silmaril.Process Silmaril.Process.Mt Silmaril.Process.Mt.MaurerPGA

variable {H γ : Type} {size : H → Nat} {base : Base γ}
  {C₀ : MtCfg (State size γ) γ Memory} {S : Drf.Sys} {n : Nat} {D₀ : Drf.Cfg S}

theorem sc_replay (X : DrfProjection C₀ base S n D₀) {D : Drf.Cfg S} (h : Drf.ScReach S n D₀ D) :
    ∃ C, MtReach (isa size γ) sc Prim.table base C₀ C ∧ X.relates C D := by
  have replay {A B : Drf.Cfg S} (run : Drf.ScReach S n A B) {C : MtCfg (State size γ) γ Memory}
      (r : MtReach (isa size γ) sc Prim.table base C₀ C) (rep : X.relates C A) :
      ∃ C', MtReach (isa size γ) sc Prim.table base C₀ C' ∧ X.relates C' B := by
    induction run generalizing C with
    | refl => exact ⟨C, r, rep⟩
    | step step _ ih =>
      obtain ⟨C', tail, rel⟩ := X.replay r rep step
      exact ih (r.trans tail) rel
  exact replay h Relation.ReflTransGen.refl X.initial

theorem drained_replay (X : DrfProjection C₀ base S n D₀) {R : Drf.Cfg S → Drf.Own → Prop}
    (cert : Drf.Cert S n R) {o : Drf.Own} (init : R D₀ o)
    {P : MtCfg (State size γ) γ Memory → Prop}
    (safe : ∀ C, MtReach (isa size γ) sc Prim.table base C₀ C → P C)
    {model : Drf.Model} {D : Drf.BCfg S} (h : Drf.BReach model S n D₀.toB D) (drained : D.Drained) :
    ∃ C, X.relates C ⟨D.ts, D.mem⟩ ∧ P C :=
  Drf.drf_sc_safety (P := fun D => ∃ C, X.relates C D ∧ P C) cert init
    (fun _ r => let ⟨C, h, rep⟩ := sc_replay X r; ⟨C, rep, safe C h⟩) h drained

end Silmaril.Proofs.Process.Mt.MaurerPGA
