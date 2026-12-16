module

public import Silmaril.SSA.SpawnLaws.Translation.Defs
import Silmaril.Proofs.SSA.SpawnLaws.Translation.Fork
import Silmaril.Proofs.SSA.SpawnLaws.Translation.Close

public section

namespace Silmaril.SSA.SpawnLaws.Proofs

open _root_.SSA Nom Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {Γ : Ctx S} {l : S.LTy} {T : S.CTy}

open SepAlg Machine
open scoped ProdAlg

attribute [local instance] Machine.instNominalPUnit

theorem fork_terms {e : STm I Γ (.arr .unit)} {r : STm I Γ l} {P F : Assn I Γ}
    {L : LTyR I Γ l} {φ : Fx} (child : ValidS (.arr .unit .emp φ) e P) (main : ValidS L r F)
    (γ : I.env Γ) {h f w : W} (hc : h ∈ P.sat γ) (hm : f ∈ F.sat γ) (split : Join h f w)
    {D : Finset 𝔸} (known : supp γ ∪ supp h ⊆ D) (τ : Tok 𝔸 W) :
    I.M.SafeD exactPart (fun _ => {p | p.2.2 = τ ∧ (p.1, p.2.1) ∈ L.post γ})
      (fun _ => ∅) D (forkSpawn h (Sched.close (e.den γ)) (Sched.close (r.den γ))) (w, τ) := by
  have hd := Finset.subset_union_left.trans known
  have he := (child γ h hc D hd).close monotone_const
  have hr := (main γ f hm D hd).close monotone_const
  exact forkSpawn_safe (he.conseq fun _ _ p => p) hr monotone_const
    (Finset.subset_union_right.trans known) split τ

private theorem close_sup (c : STm I Γ l) (γ : I.env Γ) :
    Supports (↑(supp (𝔸 := 𝔸) γ) : Set 𝔸) (Sched.close (c.den γ)) :=
  fun π hπ => by rw [Sched.smul_close, c.supports_den γ π hπ]

theorem close_spawn_terms (e : STm I Γ (.arr .unit)) (r : STm I Γ l) (γ : I.env Γ) :
    Sched.close ((STm.spawn e r).den γ) =
      (I.sch.inter (Sched.close (e.den γ)) (Sched.close (r.den γ))).bind
        (fun p => Tree.ret p.2) :=
  close_spawn I.sch _ _ ⟨_, close_sup e γ⟩

end Silmaril.SSA.SpawnLaws.Proofs
