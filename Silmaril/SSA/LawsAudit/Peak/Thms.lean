module

public import Silmaril.SSA.LawsAudit.Peak.Defs
public import Silmaril.SSA.Krishnaswami.Conc.EqPoolBridge.Thms
public import Silmaril.SSA.Krishnaswami.Conc.EqTEqAt.Thms
import Silmaril.Proofs.SSA.LawsAudit.Peak.Thms

/-!
# Cancelling a temporary allocation beside other threads

New proofs for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/equations.md`
§4.8, L1. The proof extends his one-name `agreeAt_newInhaleExhale` and
`agreeNom_new_inhale_exhale` arguments. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Peak

open Nom Ref FreshRefill Machine SepAlg
open scoped ProdAlg

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S} {k : S.LTy} {A : S.Ty}
  {n : ℕ} {P : Assn I (A :: context I n Γ)} {F : CAssn T Γ} {L : LTyR T.parts Γ k}

/-- The two prefixes agree along moving frames for every finite number of
names. Availability refers to the whole framed state, precision to each
individual choice of the names and witness. -/
theorem agree (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W)
    (ha : Available n P) (hp : Silmaril.SSA.FixIgnores.Precise P) (r : CTm T Γ k .reg) :
    AgreeAt (withNames n P r) r F :=
  Proofs.agree h1 h2 ha hp r

/-- Both interpretations of the vector equation on valid endpoints. -/
theorem cancel (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (h1 : NomSepAlg.W1 𝔸 W) (h2 : NomSepAlg.W2 𝔸 W)
    (hl : ∀ a, I.mach.LocalAct a) (hc : ∀ p : Part 𝔸 W T.Fml, LocksPrecise T.sem p)
    (ha : Available n P) (hp : Silmaril.SSA.FixIgnores.Precise P) {r : CTm T Γ k .reg}
    (hv : CValidReg L (withNames n P r) F) (hr : CValidReg L r F) :
    TEqAt L (withNames n P r) r F ∧ PoolEqAt (withNames n P r) r F :=
  Proofs.cancel he hi h1 h2 hl hc ha hp hv hr

end SSA.LawsAudit.Peak
