module

public import Silmaril.SSA.SpawnLaws.Translation.Thms

@[expose] public section

namespace Silmaril.SSA.SpawnLaws

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

/-- The structured fragment admits nested spawns in either branch and
arbitrary joined loops. No live child crosses a sequence or join input
or a loop back edge. Lifted terms use only local thread actions. -/
def Structured : {Γ : Ctx S} → {l : S.LTy} → STm I Γ l → Prop
  | _, _, .lift r => NoInhale r ∧ r.Thr
  | _, _, .spawn e r => Structured e ∧ Structured r
  | _, _, .seq a b => maySpawn a = false ∧ Structured a ∧ Structured b
  | _, _, .par a b k => maySpawn a = false ∧ maySpawn b = false ∧
      Structured a ∧ Structured b ∧ Structured k
  | _, _, .case _ a b => Structured a ∧ Structured b
  | _, _, .iter _ a => maySpawn a = false ∧ Structured a

/-- Closed observations in all environments and frames. -/
def ClosedAgreement (r : STm I Γ l) (P : Assn I Γ) : Prop :=
  ∀ γ, I.M.Agree (Machine.Sched.close (r.den γ)) ((serialS r).den γ) (P.sat γ)

end Silmaril.SSA.SpawnLaws
