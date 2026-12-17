module

import Silmaril.SSA.KrishnaswamiRelabelSound.Thms
meta import Lean.Elab.Command

/-! Client of Neel Krishnaswami's erasure theorems at *ssa-v2* `b386361f`. -/

-- Check every source spelling against its kernel name, including the shared exports.
open Lean in
run_cmd do
  let rows ← IO.FS.lines "docs/ssa/ssa-v2/relabel-sound-names.tsv"
  unless rows.size == 28 do throwError "Incomplete erasure table"
  let mut seen : NameHashSet := {}
  for row in rows[1:] do
    let [source, target, _, _] := row.splitOn "\t" | throwError "Invalid row"
    let name := source.toName.replacePrefix `SSA `SSA.RelabelSound
    if seen.contains name then throwError "Duplicate name {name}"
    seen := seen.insert name
    let actual ← Elab.Command.liftCoreM <| realizeGlobalConstNoOverload (mkIdent name)
    unless actual == target.toName do throwError "Unexpected target {actual} for {name}"

namespace SSA.RelabelSound

open Nom SepAlg SSA.RAV
open scoped ProdAlg

-- On the canonical restriction, even a total triple can be read backwards.
example {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes}
    {W Mem : Type} [NomSepAlg 𝔸 W] [NomSepAlg 𝔸 Mem] {I : Designated.Ref.Interpretation 𝔸 𝒟 W}
    (T : Designated.Ref.ThrModel I 𝒩) {Γ : Ctx S} {l : S.LTy} (e : Designated.ETm 𝒩 Γ l .reg)
    (γ : I.env Γ) (M : Machine 𝔸 (I.sig.withView 𝔸) Mem)
    {PR : Set (RA.View 𝔸 × Mem)} {QR : Set (I.lab l × RA.View 𝔸 × Mem)}
    (h : RPoolTripleTotalV (M.restrict I.inclG.withView) (St.init (e.den₀ T γ)) PR QR) :
    RPoolTripleTotalV M (St.init (e.tree T γ)) PR QR :=
  (ETm.poolTripleTotalV_den₀_iff (T := T) e γ rfl).2 h

-- The atomic stage keeps exactly its two previous signatures.
example : @RAV.Atomic.CTm.outR_er_mach = @RunOrder.RAV.Atomic.CTm.outR_er_mach := rfl
example : @RAV.Atomic.CDerOn.run_triple_er_mach = @RunOrder.RAV.Atomic.CDerOn.run_triple_er_mach := rfl

open Designated.SC.Std (eff_actValid model post1 prog1 thr)
open Designated.Ref (exitPost exitPostT)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

-- Krishnaswami's child writes 1 to a cell and the parent joins it.
variable (𝔸) in
private noncomputable def physical :=
  St.init ((prog1 (𝔸 := 𝔸)).erased.den₀ (thr 𝔸) ((model 𝔸).cenv .nil PUnit.unit))

private theorem initial :
    ∀ h ∈ ({emp} : Set (Heap 𝔸)), (((h, emp), Obs.obs ⊤ ∅) : LPart 𝔸 (Heap 𝔸) (thr 𝔸).Fml) ∈
      (Designated.Ref.obsA (thr 𝔸) [] ⊤ ∅).sat PUnit.unit := by
  rintro h rfl
  exact ⟨rfl, rfl⟩

example : RPoolTripleV (mach 𝔸) (physical 𝔸) ((over 𝔸).upPre {emp})
    (plusR ((over 𝔸).upQ (fun _ =>
      exitPost ((Designated.Ref.obsA (thr 𝔸) [Ty.base Std.SBase.val] ⊤ ∅).star post1) (Obs.obs ⊤ ∅)) ∅)) :=
  RAV.run_triple_er_mach_std (eff_actValid 𝔸) (fun h => h.1 rfl) (fun h => h.2 rfl)
    (RunOrder.SC.Std.prog1_der (Ax := fun _ _ _ _ => False) .part) initial

private theorem total : RPoolTripleTotalV (mach 𝔸) (physical 𝔸) ((over 𝔸).upPre {emp})
    (plusR ((over 𝔸).upQ (fun _ => exitPostT post1) ∅)) :=
  RAV.run_tripleTotal_er_mach_std (eff_actValid 𝔸) (fun h => h.1 rfl) (fun h => h.2 rfl)
    (RunOrder.SC.Std.prog1_der (Ax := fun _ _ _ _ => False) .tot) initial

-- The owned part is empty, so every initial memory can serve as the frame.
example (V : RA.View 𝔸) (m : Mem 𝔸) :
    ¬ RPoolFaults (mach 𝔸) (physical 𝔸, Views.init V) m ∧
    ¬ RPoolDiverges (mach 𝔸) (physical 𝔸, Views.init V) m ∧
    ¬ RPoolDeadlocks9BA (mach 𝔸) (physical 𝔸, Views.init V) m := by
  have hp : (V, emp) ∈ (over 𝔸).upPre {emp} := ⟨(over 𝔸).erase_emp, (over 𝔸).cur_emp V⟩
  have hj : Join emp m m := join_comm (join_emp m)
  exact ⟨(total.1 V emp m m hp hj).1, total.2 V emp m m hp hj⟩

example (V : RA.View 𝔸) (m : Mem 𝔸) :
    outR (overT 𝔸).MR (St.init (Tree.forget ((prog1 (𝔸 := 𝔸)).den PUnit.unit)), Views.init V) m =
      outR (mach 𝔸) (physical 𝔸, Views.init V) m :=
  (RAV.outR_er_mach_std (eff_actValid 𝔸) (fun h => h.1 rfl) (fun h => h.2 rfl)
    (RunOrder.SC.Std.prog1_der (Ax := fun _ _ _ _ => False) .part) initial
    (overT 𝔸).erase_emp ((overT 𝔸).cur_emp V) (join_comm (join_emp m))).1

end SSA.RelabelSound
