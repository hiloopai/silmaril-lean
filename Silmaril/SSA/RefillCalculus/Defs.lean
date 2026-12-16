module

public import Silmaril.SSA.FreshRefill.Thms
public import Silmaril.SSA.AddressSimulation.Endpoints.Thms

/-! A proposed rule for disposable refills in Neel Krishnaswami's λ_lab
with assertions, base §4.8 and theory §8.4. The port is unchanged.
See NOTICES/KrishnaswamiSSA. -/

@[expose] public noncomputable section

namespace SSA.RefillCalculus

open Nom SepAlg Ref FreshRefill

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy}

/-- Remove a part, ignoring the unit witness. -/
def take (P : Assn I Γ) (r : RTm I Γ l .reg) : RTm I Γ l .reg :=
  .exhale .unit P.wk r.wk

/-- Refill a part, ignoring the unit witness. -/
def put (P : Assn I Γ) (r : RTm I Γ l .reg) : RTm I Γ l .reg :=
  .inhale .unit P.wk r.wk

/-- Delete a temporary refill followed by a precise removal. The context
that made room stays in the program. The second form retains all fresh
names. Neither form mentions primitive actions, loops or their equations. -/
inductive Schema (F : Assn I Γ) : RTm I Γ l .reg → RTm I Γ l .reg → Prop
  | vacated (P Q R : Assn I Γ) (r : RTm I Γ l .reg) :
      F.Entails (P.star .top) → Silmaril.SSA.FixIgnores.Precise P → Silmaril.SSA.FixIgnores.Precise R → Q.Entails R →
      P.Room (Q.wk (A := .unit)) → Schema F (take P (put Q (take R r))) (take P r)
  | generated (n : ℕ) (Q R : Assn I (context I n Γ)) (r : RTm I (context I n Γ) l .reg) :
      Silmaril.SSA.FixIgnores.Precise R → Q.Entails R → Available n (Q.wk (A := .unit)) →
      Schema F (generate n (put Q (take R r))) (generate n r)

/-- Keep the old signature. For either new schema require the partial
contract of the shorter program. Agreement supplies the other contract. -/
def extend (Sg : Specs I) : Specs I :=
  { Sg with ax := fun L r s F => Sg.ax L r s F ∨ Schema F r s ∧ TypReg L s F }

end SSA.RefillCalculus
