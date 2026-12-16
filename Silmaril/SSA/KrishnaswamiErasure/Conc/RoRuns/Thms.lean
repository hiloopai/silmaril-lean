module

public import Silmaril.SSA.KrishnaswamiErasure.Conc.RoRuns.Defs
import Silmaril.Proofs.SSA.KrishnaswamiErasure.Conc.RoRuns

/- Neel Krishnaswami · ssa-v2 · lean/SSA/SC/Conc/RoRuns.lean
   Revision 38a3f6c3eb04c11840c4aebe570a09fdc1219ede. See docs/ssa/ssa-v2/krishnaswami-erasure.md. -/

@[expose] public section

namespace SSA.Designated

open _root_.SSA.Ref
open _root_.SSA.Designated.SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Γ : Ctx S} {ξ : Comp Γ} {l : S.LTy}

variable {L : LTyR T.parts Γ l} {P F' F : CAssn T Γ} {r : CTm T Γ ξ l .reg}

/-- **`ro-inv` on runs, from "valid for the one result".**  Let `r` be valid on runs for `L` from
`P`, and from each part `q` of `P` valid for the one result `x` with the part `q.1`, for some `x`,
or for no result.  Let `F'`, or `L` at each exit, not read the lockset.  Then `r` is valid for
`(L ∧ F') ∗ F` from `(P ∧ F') ∗ F`. -/
theorem scRuns_roInv_of (hW1 : NomSepAlg.W1 𝔸 W)
    (hlk : (∀ γ, NoLockset (F'.sat γ)) ∨ ∀ γ e, NoLockset (L.at γ e))
    (hv : (scRuns T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => {y | y = (x, q.1)}) (fun _ => ∅) D
        (r.den γ) q.1) ∨
      _root_.SSA.Pool.ValidRuns I.Mt T.sem (fun _ => ∅) (fun _ => ∅) D (r.den γ) q.1)
    (φ : Fx) : (scRuns T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scRuns_roInv_of hW1 hlk hv hro φ

/-- **`ro-inv` on runs, along the order on runs.**  The reading of `ro`: at each part of `P` the tree
of `r` is below `ret x` for one `x`, or below `⊥`, in the order on runs with the stuck clause, for a
thread that does not stop. -/
theorem scRuns_roInv_leRet (hW1 : NomSepAlg.W1 𝔸 W)
    (hlk : (∀ γ, NoLockset (F'.sat γ)) ∨ ∀ γ e, NoLockset (L.at γ e))
    (hv : (scRuns T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, _root_.SSA.Pool.LeRet I.Mt T.sem D (r.den γ) (Tree.ret x) q.1) ∨
      _root_.SSA.Pool.LeRet I.Mt T.sem D (r.den γ) ⊥ q.1)
    (φ : Fx) : (scRuns T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scRuns_roInv_leRet hW1 hlk hv hro φ

/-- **`ro-inv` on runs, along the order of pools of today**, whose sides are safe. -/
theorem scRuns_roInv_le (hW1 : NomSepAlg.W1 𝔸 W)
    (hlk : (∀ γ, NoLockset (F'.sat γ)) ∨ ∀ γ e, NoLockset (L.at γ e))
    (hv : (scRuns T).ValidReg L r P)
    (hro : ∀ γ : I.env Γ, ∀ q ∈ P.sat γ, ∀ D : Finset 𝔸, supp γ ⊆ D → supp q.1 ⊆ D →
      (∃ x : I.lab l, _root_.SSA.Pool.LeRev I.Mt T.sem D (r.den γ) (Tree.ret x) q.1) ∨
      _root_.SSA.Pool.LeRev I.Mt T.sem D (r.den γ) ⊥ q.1)
    (φ : Fx) : (scRuns T).ValidReg (((L.and F').star F).seq φ) r ((P.and F').star F) :=
  proof_scRuns_roInv_le hW1 hlk hv hro φ

/-! ## The lockset -/

/-- `ret x`, from the part with no state and the obligation token at the lockset `O`, is valid on
runs for the postcondition "the same part, with the token at `O'`": the lockset at an exit is not
tracked. -/
theorem validP_ret_lockset {x : I.lab l} {D : Finset 𝔸} (hx : supp x ⊆ D) (m : WithTop ℕ)
    (O O' : Finset ℕ) :
    ValidP (T := T) (fun _ => {((emp, Obs.obs m O') : LPart 𝔸 W T.Fml)}) D (Tree.ret x)
      (emp, Obs.obs m O) :=
  _root_.SSA.Pool.ValidRuns.ret (supports_ret_of hx) fun _ _ => ⟨O', rfl⟩

/-- **The conclusion of `ro-inv` fails on runs for an assertion that reads the lockset.**  `ret x` is
below itself, it is valid for the postcondition with the token at `O'` (`validP_ret_lockset`), and
the part of the entry is in `F' := {(emp, obs(m, O))}`; it is not valid for the postcondition
and `F'`, if `O ≠ O'`. -/
theorem not_validP_ret_lockset (hW1 : NomSepAlg.W1 𝔸 W) {x : I.lab l} {D : Finset 𝔸}
    {m : WithTop ℕ} {O O' : Finset ℕ} (hO : O ≠ O') :
    ¬ ValidP (T := T) (fun _ => {((emp, Obs.obs m O') : LPart 𝔸 W T.Fml)} ∩
      {((emp, Obs.obs m O) : LPart 𝔸 W T.Fml)}) D (Tree.ret x) (emp, Obs.obs m O) :=
  proof_not_validP_ret_lockset hW1 hO

end Ref

end SSA.Designated
