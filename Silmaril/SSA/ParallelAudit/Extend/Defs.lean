module

public import Silmaril.SSA.ExecGhost.Choice.Thms
public import Silmaril.SSA.Krishnaswami.Par.Nest.Thms

/-! **Neel Krishnaswami**, *ssa-v2*, `lab-assertions-par.md` §10.1.
The existing specification choice implements his binary scheduler. -/

@[expose] public section

namespace SSA.ExecGhost

open Nom

variable {𝔸 W : Type} {S : ActSig} [DecidableEq 𝔸] [Infinite 𝔸]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]

/-- Supply a scheduler without changing the old actions or the state space. -/
noncomputable def choiceSched (M : Machine 𝔸 S W) : (choiceMachine M).Sched where
  ch := flip S
  l := Sum.inl ()
  r := Sum.inr ()
  ne := Sum.inl_ne_inr
  fix_ch := fun _ => rfl
  fix_res := fun _ b => by cases b <;> rfl
  step_eq w := congrArg some (Set.ext fun o => by
    constructor
    · rintro ⟨(_ | _), rfl⟩ <;> first | exact .inl rfl | exact .inr rfl
    · rintro (rfl | rfl) <;> exact ⟨_, rfl⟩)

end SSA.ExecGhost
