module

import Silmaril.SSA.KrishnaswamiPermRuns.Thms
import Silmaril.SSA.RunEffects.Equivariance.Thms
meta import Lean.Elab.Command

/-!
# Comparing the two observers for SC runs

Independent client of **Neel Krishnaswami**, *ssa-v2*,
`lean/SSA/SC/Thread/EffRSmul.lean` at `26b65f27bbb41acd9277548fd81c824699bcaaa2`.
Both imports expose the same run predicates. The observers have different state types.
-/

open Lean in
run_cmd do
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/perm-runs-names.tsv"
  unless rows.size == 49 do throwError "Expected 48 author declarations"
  let env ← getEnv
  let mut seen : NameHashSet := {}
  let defs := [`stMap, `ConjQ, `ConjQ.instMulAction, `Env.conj, `Env.conj.instMulAction]
  for row in rows[1:] do
    let [src, dst, file] := row.splitOn "\t" | throwError "Malformed name table"
    let n := dst.toName
    let short := n.replacePrefix `SSA.Pool .anonymous
    let kind := if defs.contains short then `Defs else `Thms
    let header := `Silmaril.SSA.KrishnaswamiPermRuns.Thread.EffRSmul ++ kind
    let owner := (env.getModuleIdxFor? n).map fun i => env.header.moduleNames[i.toNat]!
    let resolved ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent src.toName)
    unless file == "SSA.SC.Thread.EffRSmul" && owner == some header && resolved == n &&
        src.toName == `SSA.SC.Pool ++ short && !seen.contains n do
      throwError "Wrong alias, duplicate or wrong owner for {src}"
    seen := seen.insert n

namespace SSA.Pool.PermRunsExample

open Nom SepAlg
open scoped Pointwise ProdAlg

universe u

variable {A W F X : Type u} [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}}
  [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]

section Observers

variable (E : Env A W F X) [MulAction (FinPerm A) E.Q] (π : FinPerm A)

/-- Identify the wrapped state with its inverse image in the old action. -/
private def coordinates : (E.conj π).Q ≃ (E.permuted π⁻¹).Q where
  toFun q := π⁻¹ • q.val
  invFun q := ⟨π • q⟩
  left_inv q := congrArg (ConjQ.mk (π := π)) (smul_inv_smul π q.val)
  right_inv q := inv_smul_smul π q

private theorem action (τ : FinPerm A) (q : (E.conj π).Q) :
    coordinates E π (τ • q) = τ • coordinates E π q := by
  change π⁻¹ • (π * τ * π⁻¹) • q.val = τ • π⁻¹ • q.val
  rw [mul_smul, mul_smul, inv_smul_smul]

private theorem part (q : (E.conj π).Q) :
    (E.permuted π⁻¹).part (coordinates E π q) = (E.conj π).part q := by
  change π⁻¹ • E.part (π⁻¹⁻¹ • π⁻¹ • q.val) = π⁻¹ • E.part q.val
  rw [inv_inv, smul_inv_smul]

private theorem move (q q' : (E.conj π).Q) (B N : Finset A) (l : MvLbl A W F X) (acc : Bool) :
    (E.permuted π⁻¹).move (coordinates E π q) B N l acc (coordinates E π q') ↔
      (E.conj π).move q B N l acc q' := by
  change E.move (π⁻¹⁻¹ • π⁻¹ • q.val) (B.map π⁻¹⁻¹.toEmbedding) (N.map π⁻¹⁻¹.toEmbedding)
    (π⁻¹⁻¹ • l) acc (π⁻¹⁻¹ • π⁻¹ • q'.val) ↔
      E.move q.val (B.map π.toEmbedding) (N.map π.toEmbedding) (π • l) acc q'.val
  rw [inv_inv, smul_inv_smul, smul_inv_smul]

end Observers

private theorem toPermPost {Y : Type u} [MulAction (FinPerm A) Y] (π : FinPerm A)
    (P : Finset A → Set Y) (D : Finset A) (y : Y) (hy : y ∈ P D) :
    π • y ∈ permPost π P (D.map π.toEmbedding) := by
  change π⁻¹ • π • y ∈ P ((D.map π.toEmbedding).map π⁻¹.toEmbedding)
  rwa [inv_smul_smul, FinPerm.map_map_inv]

variable [DecidableEq A] [Infinite A] {M : Machine A S W} {sem : F → Set (Part A W F)}
  (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) (φ : F) (p : Part A W F), p ∈ sem φ → π • p ∈ sem (π • φ))
  {D : Finset A} {c b : Tree (thrSigF A F S).R X} {p : Part A W F}
  {Post : Finset A → Set (X × Part A W F)} {Sp : Finset A → Set (Part A W F)}

include he hs

/-- Both endpoints are transported even when the observer has no action on states. -/
example (π : FinPerm A) (E : Env A W F X) (σ : Cfg A S W F X) (q r : E.Q) :
    DivAt M sem (E.conj π) (D.map π⁻¹.toEmbedding) (π⁻¹ • σ) ⟨q⟩ ⟨r⟩ ↔
      DivAt M sem E D σ q r := by
  refine ⟨fun h => ?_, SC.Pool.DivAt.conj he hs⟩
  simpa only [FinPerm.map_inv_map, smul_inv_smul] using SC.Pool.DivAt.unconj he hs h

/-- Specialize the author's two forward inclusions to the posts in `ValidRuns.perm`. -/
example (π : FinPerm A) (h : ValidRuns M sem Post Sp D c p) :
    ValidRuns M sem (permPost π Post) (permPost π Sp) (D.map π.toEmbedding) (π • c) (π • p) :=
  SC.Pool.ValidRuns.smul he hs π (toPermPost π Post) (toPermPost π Sp) h

/-- Recover the conclusion of `LeR.permPost` with an arbitrary indexed stop post. -/
example (π : FinPerm A) (h : LeR M sem Sp D c b p) :
    LeR M sem (permPost π Sp) (D.map π.toEmbedding) (π • c) (π • b) (π • p) :=
  SC.Pool.LeR.smul he hs π (toPermPost π Sp) h

end SSA.Pool.PermRunsExample
