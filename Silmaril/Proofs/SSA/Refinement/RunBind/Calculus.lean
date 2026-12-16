module

public import Silmaril.SSA.Refinement.RunBind.Thms
public import Silmaril.SSA.Refinement.RunValidityBridge.Contracts

/-! Recover the intermediate lockset needed by Neel Krishnaswami's
indexed calculus. The final post existentially replaces this lockset. -/

public section

namespace SSA.Refinement.RunBind.Proofs

open Nom Ref RunValidity.Bridge
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : Sig} {W : Type} [NomSepAlg A W]
  {I : ModelD16 A S W} {T : ThrModelD16 I}

theorem live_seq (hw : NomSepAlg.W1 A W) (hm : ∀ a, I.Mt.PersAct a)
    (he : I.Mt.Equivariant) (hi : I.Mt.NoInvent) : (livePart T).Seq := by
  intro k l Mid Post s D c d ρ hd _ sub _ first next
  refine RunBind.bind hw hm he hi T.sem_smul (hd.mono sub) first ?_
  rintro B x r more hx hr ⟨O, hO⟩
  have h := next x (r, ρ.2.set O) B more hx hr hO
  change Pool.ValidRuns I.Mt T.sem (fun _ => postP Post (ρ.2.set O)) (fun _ => ∅) B (d x) r at h
  rwa [postP_set] at h

end SSA.Refinement.RunBind.Proofs
