module

public import Silmaril.SSA.KrishnaswamiRelabelSound.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiAtomicErasure.RA.Atomic.StageEraseRun.Thms
public import Silmaril.SSA.KrishnaswamiStep2.RA.Adequacy.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
   Revision ff77e9047eafd3ef8dc127ac841d28152639861d. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Vff77e904

open _root_.SSA.Designated _root_.SSA.Designated.Ref
open _root_.SSA.Ref (CRuleD16)
open _root_.SSA.Designated.SC
open _root_.SSA.Vff77e904.Ref
open _root_.SSA.Designated.RAV _root_.SSA.RAV
open Nom SepAlg
open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {𝒟 : S.BaseDes} {𝒩 : S.ThrDes} {W : Type}
  [NomSepAlg 𝔸 W]
  {I : Model 𝔸 𝒟 W} {T : ThrModel I.toInterpretation 𝒩} {Mem : Type} [NomSepAlg 𝔸 Mem]

theorem Over.proof_withGhostT_rstutters (R₀ : RAV.Over I.mach Mem) :
    RAV.RStutters (R₀.withGhostT (SSA.Ref.TyDen I.base)).MR I.toInterpretation.IsGhost where
  same := fun k v V m B b V' m' hk h => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨hB, hV, hm, -⟩ := R₀.machT_actStep_ghost.1 h
      exact ⟨hm, hV, hB⟩
  some := fun k v V m hk hne => by
    rcases k with k | γ
    · exact hk.elim
    · obtain ⟨O, hO⟩ := Option.ne_none_iff_exists'.1 (R₀.machT_ghost_ne_none.1 hne)
      obtain ⟨o, ho⟩ := Machine.withGhostT_ghost_nonempty hO
      obtain ⟨b, rfl⟩ := Machine.withGhostT_ghost_mem R₀.sc_w1 hO ho
      exact ⟨b, R₀.machT_actStep_ghost.2 ⟨rfl, rfl, rfl, O, hO, ho⟩⟩

end Ref

end SSA.Vff77e904
