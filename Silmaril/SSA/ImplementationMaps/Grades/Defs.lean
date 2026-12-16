module

public import Silmaril.SSA.ImplementationMaps.Institution.Thms
public import Silmaril.SSA.ImplementationMaps.Names.Thms
public import Silmaril.SSA.ImplementationMaps.Computations.Thms

/-! # Action effects in the model of Neel Krishnaswami's implementation morphism -/

@[expose] public section

namespace SSA.Ref.ImplementationMaps

open Silmaril.SSA.SpawnLaws (Sequential)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {F : Syntax I} {E D : EffAlg I} (keep : F.body I.sched.ch.kind = none)

/-- The two global per-instruction requirements of the pinned effect algebra. -/
structure Attributes (E : EffAlg I) : Prop where
  ro : ∀ {Γ} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    E.pred .ro (E.act f v) → (reduct F keep).ReadOnly f
  det : ∀ {Γ} (f : S.EOp) (v : Tm S .pure Γ (S.esrc f)),
    E.pred .det (E.act f v) → (reduct F keep).Deterministic f

/-- Keep the target grade language. Give each action the image of its source
effect. Evaluate the order at the represented predicate, without inverting a
representation map. -/
noncomputable def grades (G : Effects F E D) (a : Attributes keep E) : EffAlg (reduct F keep) :=
  { D with
    act := fun f v => G.send (E.act f v)
    le := fun P => D.le ⟨P.sat, P.smul_mem⟩
    pred_le := fun π P => D.pred_le π ⟨P.sat, P.smul_mem⟩
    ro_act := fun f v h => a.ro f v ((G.pred .ro _).mp h)
    det_act := fun f v h => a.det f v ((G.pred .det _).mp h) }

/-- The source interpretation has the same effects as the image, but runs
primitive actions in the reduct. -/
noncomputable def represented (G : Effects F E D) (a : Attributes keep E) :
    Judg I E → Judg (reduct F keep) (grades keep G a)
  | .reg m L r P ε => .reg m (exits F keep L) (represent F keep r) (predicate F keep P) (G.send ε)
  | .lab m L t K => .lab m (exits F keep L) (represent F keep t) (exits F keep K)
  | .eqReg L r s P =>
    .eqReg (exits F keep L) (represent F keep r) (represent F keep s) (predicate F keep P)
  | .eqLab L t u K =>
    .eqLab (exits F keep L) (represent F keep t) (represent F keep u) (exits F keep K)

def SeqJudgement : Judg I E → Prop
  | .reg _ _ r _ _ => Sequential r
  | .lab _ _ t _ => Sequential t
  | .eqReg _ r s _ => Sequential r ∧ Sequential s
  | .eqLab _ t u _ => Sequential t ∧ Sequential u

/-- Equations only test partial correctness. -/
def mode : Judg I E → Mode
  | .reg m .. | .lab m .. => m
  | .eqReg .. | .eqLab .. => .part

end SSA.Ref.ImplementationMaps
