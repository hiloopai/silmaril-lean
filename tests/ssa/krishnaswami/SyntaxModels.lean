module

import Silmaril.SSA.KrishnaswamiSyntax.Std.UnitDeadlock.Thms
import Silmaril.SSA.KrishnaswamiSyntax.RA.Atomic.RelabelRuns.Thms

/-! Apply Neel Krishnaswami's stage theorem to the typed deadlock example N3. -/

namespace SSA.Interpreted

open Nom SepAlg _root_.SSA.Interpreted.Ref SC.Std
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

example :
    let post := (Ref.obsA (thr 𝔸) [.unit] ⊤ ∅).star Ref.Assn.emp
    let tree := (dlProg (𝔸 := 𝔸)).den (PUnit.unit : (model 𝔸).env [])
    SSA.RAV.RPoolTripleV (SSA.RAV.Atomic.machG 𝔸)
      (St.init (SSA.RAV.Atomic.inStageG (Tree.forget tree)))
      ((SSA.RAV.overT 𝔸).upPre {emp})
      (SSA.RAV.plusR ((SSA.RAV.overT 𝔸).upQ (fun _ => exitPost post (Obs.obs ⊤ ∅)) ∅)) ∧
    ¬ SC.CUnitReg .nb (dlProg (𝔸 := 𝔸)) (Ref.obsA (thr 𝔸) [] ⊤ ∅) := by
  refine ⟨RAV.run_triple_stage (eff_actValid 𝔸) (fun h => h.1 rfl) (fun h => h.2 rfl)
    (n3 (𝔸 := 𝔸)).1 ?_, n3_not_nb⟩
  intro h he
  subst h
  exact ⟨rfl, rfl⟩

end SSA.Interpreted
