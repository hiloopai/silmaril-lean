module

public import Silmaril.SSA.Krishnaswami.Model.Twice.Defs

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/Twice.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise

namespace Machine

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W}

attribute [local instance] instNominalPUnitTwice

theorem proof_twiceRest_injective {acq rel rd flt : S.Act} (bA : S.R acq) (bR : S.R rel)
    {x y : S.R rd} (h : twiceRest acq rel rd flt x = twiceRest acq rel rd flt y) : x = y := by
  by_contra hne
  have h1 := congrFun (Tree.node_inj h) bA
  have h2 := congrFun (Tree.node_inj h1) y
  have h3 := congrFun (Tree.node_inj h2) bR
  rw [twiceEnd_ne flt hne, twiceEnd_self] at h3
  exact Tree.ret_ne_node _ _ _ h3

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_smul_twiceRest (π : FinPerm 𝔸) {acq rel rd flt : S.Act} (hacq : π • acq = acq)
    (hrel : π • rel = rel) (hrd : π • rd = rd) (hflt : π • flt = flt) (x : S.R rd) :
    π • twiceRest acq rel rd flt x =
      twiceRest acq rel rd flt (π • (x : S.Ret rd.kind) : S.Ret rd.kind) := by
  have hF : π • (Tree.node flt fun _ => Tree.ret PUnit.unit : Tree S.R PUnit.{u + 1}) =
      Tree.node flt fun _ => Tree.ret PUnit.unit := by
    rw [Tree.smul_node_fixed π hflt]
    congr 1
    funext _
    rw [Tree.smul_ret]
  unfold twiceRest
  rw [Tree.smul_node_fixed π hacq]
  congr 1
  funext _
  rw [Tree.smul_node_fixed π hrd]
  congr 1
  funext x'
  rw [Tree.smul_node_fixed π hrel]
  congr 1
  funext _
  by_cases e : x = (π⁻¹ • (x' : S.Ret rd.kind) : S.Ret rd.kind)
  · rw [← e, twiceEnd_self, hF, show x' = π • x by rw [e, smul_inv_smul], twiceEnd_self]
  · rw [twiceEnd_ne flt e, twiceEnd_ne flt fun e' => e (by rw [← e', inv_smul_smul]),
      Tree.smul_ret]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem proof_supports_twice {acq rel rd flt : S.Act} {s : Set 𝔸} (hacq : Supports s acq)
    (hrel : Supports s rel) (hrd : Supports s rd) (hflt : Supports s flt) :
    Supports s (twice acq rel rd flt) := by
  intro π hπ
  unfold twice
  rw [Tree.smul_node_fixed π (hacq π hπ)]
  congr 1
  funext _
  rw [Tree.smul_node_fixed π (hrd π hπ)]
  congr 1
  funext x
  rw [Tree.smul_node_fixed π (hrel π hπ)]
  congr 1
  funext _
  rw [proof_smul_twiceRest π (hacq π hπ) (hrel π hπ) (hrd π hπ) (hflt π hπ), smul_inv_smul]

theorem proof_twice_faults {acq rel rd flt : S.Act} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (twice acq rel rd flt)) {w w₁ : W} {bA : S.R acq}
    {bR : S.R rel} {v : S.R rd} {OA : Set (Res 𝔸 (S.Ret acq.kind × W))}
    {OD : Set (Res 𝔸 (S.Ret rd.kind × W))} {OR : Set (Res 𝔸 (S.Ret rel.kind × W))}
    (hA : M.step acq w = some OA) (hAm : Res.mk ∅ (bA, w₁) ∈ OA)
    (hD : M.step rd w₁ = some OD) (hDm : Res.mk ∅ (v, w₁) ∈ OD)
    (hR : M.step rel w₁ = some OR) (hRm : Res.mk ∅ (bR, w) ∈ OR) (hF : M.step flt w = none) :
    M.Faults (twice acq rel rd flt) w := by
  have h1 := Tree.supports_node_sub hs bA
  have h2 := Tree.supports_node_sub h1 v
  have h3 : Supports _ (twiceRest acq rel rd flt v) := Tree.supports_node_sub h2 bR
  have h4 := Tree.supports_node_sub h3 bA
  have h5 := Tree.supports_node_sub h4 v
  refine Faults.step_empty hs hA hAm (Faults.step_empty h1 hD hDm (Faults.step_empty h2 hR hRm
    (Faults.step_empty h3 hA hAm (Faults.step_empty h4 hD hDm
      (Faults.step_empty h5 hR hRm ?_)))))
  rw [twiceEnd_self]
  exact faults_node_none hF

theorem Locks.proof_twice_faults {ι : Type u} [DecidableEq ι] (ℒ : M.Locks ι)
    {acq rel rd flt : S.Act} {s : Finset 𝔸}
    (hs : Supports (↑s : Set 𝔸) (twice acq rel rd flt)) {i : ι} {bA : S.R acq} {bR : S.R rel}
    (hopA : ℒ.op acq = some (.acq i)) (hopR : ℒ.op rel = some (.rel i)) (hokA : ℒ.ok acq bA)
    (hokR : ℒ.ok rel bR) (hopD : ℒ.op rd = none) (hopF : ℒ.op flt = none) {p : W}
    {v : S.R rd} {OD : Set (Res 𝔸 (S.Ret rd.kind × W))} (hD : M.step rd p = some OD)
    (hDm : Res.mk ∅ (v, p) ∈ OD) (hF : M.step flt p = none) {F : Finset ι} (hi : i ∈ F) :
    (lockMachine ℒ).Faults (twice acq rel rd flt) (p, (Free.some F : Free ι)) := by
  refine Machine.proof_twice_faults (M := lockMachine ℒ) hs
    (w₁ := (p, (Free.some (F.erase i) : Free ι))) (bA := bA) (bR := bR) (v := v)
    (OA := ?OA) (OD := ?OD) (OR := ?OR) ?hA ?hAm ?hD ?hDm ?hR ?hRm ?hF
  case hA =>
    show lockStep ℒ acq _ (ℒ.op acq) = _
    rw [hopA]
    rfl
  case hAm => exact ⟨bA, F, rfl, hi, hokA, rfl⟩
  case hD =>
    show lockStep ℒ rd _ (ℒ.op rd) = _
    rw [hopD]
    simp only [lockStep, hD, Option.map_some]
    rfl
  case hDm => exact ⟨∅, v, p, hDm, rfl⟩
  case hR =>
    show lockStep ℒ rel _ (ℒ.op rel) = _
    rw [hopR]
    rfl
  case hRm => exact ⟨bR, F.erase i, rfl, hokR, by rw [Finset.insert_erase hi]⟩
  case hF =>
    show lockStep ℒ flt _ (ℒ.op flt) = _
    rw [hopF]
    simp only [lockStep, hF, Option.map_none]

end Machine

end SSA
