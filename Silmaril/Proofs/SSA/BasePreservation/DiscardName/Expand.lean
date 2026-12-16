module

public import Silmaril.Proofs.SSA.BasePreservation.DiscardName.Contract

/-! Introducing an unused fresh location can recover even the effects
lost by extending the context. The last result tests this distinction. -/

public section

namespace SSA.BasePreservation.DiscardName.Proofs

open Ref SSA.Std BaseStructure Escape

variable {N : Type} [DecidableEq N] [Infinite N] {S : Specs (model N)}
  {Γ : Ctx sig} {l : sig.LTy} {L : LTyR (model N) Γ l}
  {r t : RTm (model N) Γ l .reg} {P : Assn (model N) Γ} {ε δ : Fx} {m : Mode}

local notation "D" => Der S (HeapTypicality.effects N)

theorem expand (d : D (.reg m L r P ε))
    (h : D (.reg m (L.wk (A := Addr)) r.wk (P.wk.and Assn.fresh) δ)) :
    D (.reg m L (.new r.wk) P ε) ∧ D (.eqReg L (.new r.wk) r P) := by
  have x := Der.new (𝓔 := HeapTypicality.effects N) (ε := δ) h
  have p := toMode_reg d (Mode.Below.part _)
  have e := Der.newDiscard r (toMode_reg x (Mode.Below.part _)) p
  exact ⟨.eqEffectReg x e p, e⟩

theorem of_wk (d : D (.reg m L r P ε)) (h : D (wk Addr (.reg m L r P δ))) :
    D (.reg m L (.new r.wk) P ε) ∧ D (.eqReg L (.new r.wk) r P) :=
  expand d (.conseq h (fun _ _ a => a.1))

theorem noInv (d : On S (HeapTypicality.effects N) Standard.NoInv (.reg m L r P ε)) :
    D (.reg m L (.new r.wk) P ε) ∧ D (.eqReg L (.new r.wk) r P) :=
  of_wk (toDer d) (Grades.loose_wk d Addr)

theorem equation_iff (ha : ∀ {Δ k} X (x y : RTm (model N) Δ k .reg) Q, ¬ S.ax X x y Q) :
    D (.eqReg L (.new r.wk) (.new t.wk) P) ↔
      D (.eqReg L r t P) ∧ D (.reg .part L (.new r.wk) P Fx.none) ∧ D (.reg .part L (.new t.wk) P Fx.none) := by
  constructor
  · intro e
    obtain ⟨a, b⟩ := Endpoints.region ha e
    exact ⟨.transReg (contract a).2.symmReg (.transReg e (contract b).2), a, b⟩
  · rintro ⟨e, a, b⟩
    exact .transReg (contract a).2 (.transReg e (contract b).2.symmReg)

theorem imprecise (N : Type) [DecidableEq N] [Infinite N] :
    Der (Weakening.specs N) (HeapTypicality.effects N)
      (.reg .tot (.arr (.base SBase.val) .top .one) (.new (Weakening.program N).wk) .emp Fx.detNb) ∧
      ∀ (m : Mode) (φ : Fx), φ.det →
        ¬ Der (Weakening.specs N) (HeapTypicality.effects N) (wk Addr (Weakening.regionTyping N m φ)) :=
  ⟨(of_wk (Weakening.region_total N) (Grades.scheduler_wk N Addr).1).1, Weakening.no_region_det N⟩

end SSA.BasePreservation.DiscardName.Proofs
