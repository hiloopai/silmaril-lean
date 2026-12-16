module

public import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Compose
public import Silmaril.Proofs.SSA.BasePreservation.ProducerTest.Shape

/-! Rebuild the specification prefix. Extract the continuation and retain
a comparison of the substituted code with the original spelling. -/

public section
namespace SSA.BasePreservation.ProducerTest.Proofs
open Ref Nom SSA.Std BaseStructure Escape RecordSaturation SepAlg

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B : sig.Ty} {l : sig.LTy}
  {t : RTm (model N) Γ l (.lab (.arr A))} {c : RTm (model N) Γ (.arr A) .reg}
  {r : RTm (model N) Γ l .reg} {P R F : Assn (model N) Γ} {i : Nat}
  {L : LTyR (model N) Γ l} {m : Mode} {ε : Fx}

@[expose] def Joined (t : RTm (model N) Γ l (.lab (.arr A))) (c : RTm (model N) Γ (.arr A) .reg)
    (r : RTm (model N) Γ l .reg) (P : Assn (model N) Γ) : Prop :=
  Split t c P ∧ Proven (.eqReg (exits (model N) Γ l) (c.ssubst t) r P)

theorem Joined.restrict (a : Joined t c r P) (h : R.Entails P) : Joined t c r R :=
  ⟨Proofs.restrict a.1 h, .conseqEq a.2 h⟩

theorem Joined.frame (a : Joined t c r P) (F : Assn (model N) Γ) : Joined t c r (P.star F) :=
  ⟨extend a.1 F, .narrowEq (.frameEq a.2 F) (allow _)⟩

theorem Joined.hide {U : Assn (model N) (B :: Γ)} (a : Joined t.wk c.wk r.wk U) : Joined t c r U.ex := by
  obtain ⟨d, e⟩ := a
  rw [← ssubst_wk, ← allow_wk] at e
  exact ⟨Proofs.hide d, .exEq e⟩

theorem Joined.jump (v : Tm sig .pure Γ A) (g : BindBeta.ThroughPar r (.app t v))
    (h : Proven (.reg m L r P ε)) : Joined t (.app .stoup v) r P := by
  have d := (loose h).narrowReg (allow L)
  cases g with
  | same => exact ⟨Proofs.jump v d, .reflReg d⟩
  | insert a =>
    obtain ⟨dt, e⟩ := a.expand d
    exact ⟨Proofs.jump v dt, e⟩

variable {u : RTm (model N) (B :: Γ) (.arr A) .reg} {v : RTm (model N) (B :: Γ) l .reg}
  {Q : Assn (model N) (B :: Γ)}

theorem Joined.release (x : Tm sig .pure Γ B) (hd : ∀ γ, (Q.fam γ).Determinate)
    (a : Joined t.wk u v (F.wk.and (Assn.eqTop x))) :
    Joined t (.exhale B Q u) (.exhale B Q v) ((Q.subst x).star F) := by
  obtain ⟨d, e⟩ := a
  obtain ⟨U, h, b⟩ := project d
  rw [← allow_wk] at e
  exact ⟨⟨U, h, loose (.exhale (ε := Fx.none) x hd b)⟩, .congExhale x hd e⟩

theorem Joined.receive (a : Joined t.wk u v (Q.star F.wk)) :
    Joined t (.inhale B Q u) (.inhale B Q v) F := by
  obtain ⟨d, e⟩ := a
  obtain ⟨U, h, b⟩ := project d
  rw [← allow_wk] at e
  exact ⟨⟨U, h, loose (.inhale (𝓔 := HeapTypicality.effects N) (ε := Fx.none) b)⟩, .congInhale e⟩

theorem Joined.fresh {u : RTm (model N) (Addr :: Γ) (.arr A) .reg} {v : RTm (model N) (Addr :: Γ) l .reg}
    (a : Joined t.wk u v (F.wk.and .fresh)) : Joined t (.new u) (.new v) F := by
  obtain ⟨d, e⟩ := a
  obtain ⟨U, h, b⟩ := project d
  rw [← allow_wk] at e
  exact ⟨⟨U, h, loose (.new (ε := Fx.none) b)⟩, .congNew e⟩

theorem Joined.bind (a : Joined t c r P) :
    Proven (.eqReg (exits (model N) Γ l) (.slet t c) r P) := by
  obtain ⟨⟨_, h, b⟩, e⟩ := a
  have dt := (Endpoints.region (fun _ _ _ _ h => h) e).1
  exact .transReg (.stoupBetaReg (.sletReg h b) dt) e

end SSA.BasePreservation.ProducerTest.Proofs
