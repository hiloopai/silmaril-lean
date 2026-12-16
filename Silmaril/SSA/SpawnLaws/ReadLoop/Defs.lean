module

public import Silmaril.SSA.SpawnLaws.Image.Defs
public import Silmaril.SSA.Krishnaswami.Model.HeapMachine.Part1.Thms

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

/-- A small effect algebra. Only structural code and observations qualify for
the three predicates. The single bit is represented by a proposition. -/
def observationEffects (I : Model 𝔸 S W) : EffAlg I where
  E _ := Prop
  one := True
  seq := And
  join := And
  star := id
  act _ _ := False
  inhale := False
  exhale := False
  observe := True
  new := False
  par := False
  wk := id
  le _ a b := b → a
  pred _ p := p
  pred_seq _ _ _ := id
  pred_join _ _ _ := id
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ := id
  ro_act _ _ := False.elim
  det_act _ _ := False.elim
  not_inhale _ := id
  not_ro_exhale := id
  not_ro_new := id
  not_par _ := id

/-- Observe the owned resource and take the back edge forever. With a
points-to assertion this checks the cell without changing its value. -/
def readLoop (P : Assn I Γ) : RTm I Γ (.arr .unit) .reg :=
  .app (.fix .stoup (.lam (.observe .unit P.wk.wk (.app (.snd .stoup) .unit)))) .unit

/-- Return immediately after starting the loop. -/
def startLoop (P : Assn I Γ) : STm I Γ (.arr .unit) :=
  .spawn (.lift (readLoop P)) (.lift (.app .stoup .unit))

/-- Observing the empty predicate always faults. -/
def badRead (I : Model 𝔸 S W) (Γ : Ctx S) : RTm I Γ (.arr .unit) .reg :=
  .observe .unit .bot (.app .stoup .unit)

/-- Place the faulting block at the main exit of the region in §6.2. -/
def badProgram (P : Assn I Γ) : STm I Γ (.arr .unit) :=
  .seq (startLoop P) (.lift (badRead I (.unit :: Γ)))

end Silmaril.SSA.SpawnLaws
