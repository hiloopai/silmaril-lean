module

public import Silmaril.SSA.FreshRefill.Cancel.Thms
public import Silmaril.SSA.Krishnaswami.Conc.LawAgree.Thms

/-!
# A temporary allocation with several fresh names

Neel Krishnaswami, *ssa-v2*, `notes/concurrent/equations.md` §4.8.
New expansion in the pinned concurrent syntax. See `NOTICES/KrishnaswamiSSA`.
-/

@[expose] public section

namespace SSA.LawsAudit.Peak

open Ref FreshRefill

variable {𝔸 W : Type} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : Sig} {I : Model 𝔸 S W} {T : ThrModel I} {k : S.LTy} {A : S.Ty}

/-- Generate distinct locations, inhale a witness and its part, and
exhale that part. All new binders are out of scope in the threaded tail. -/
noncomputable def withNames : (n : ℕ) → {Γ : Ctx S} → Assn I (A :: context I n Γ) →
    CTm T Γ k .reg → CTm T Γ k .reg
  | 0, _, P, r => .inhale A P (.exhale .unit P.wk r.wk.wk)
  | n + 1, _, P, r => .new (withNames n P r.wk)

end SSA.LawsAudit.Peak
