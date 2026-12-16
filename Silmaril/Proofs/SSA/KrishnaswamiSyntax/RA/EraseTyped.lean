module

public import Silmaril.SSA.KrishnaswamiValidity.RA.EraseTyped.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.RA.Adequacy.Thms
public import Silmaril.SSA.KrishnaswamiSyntax.Conc.ErasePool.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/EraseTyped.lean
   Revision 146c6de8f986ac823e6d6bff7aee3a5f86d5a283. See docs/ssa/ssa-v2/krishnaswami-syntax.md. -/

public section

namespace SSA.Interpreted

open _root_.SSA.Ref

open SC

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Ref

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I.toInterpretation} {Mem : Type} [NomSepAlg 𝔸 Mem]

theorem Over.proof_withGhostT_rstutters (R₀ : RAV.Over I.mach Mem) :
    RAV.RStutters (R₀.withGhostT (TyDen I.base)).MR I.IsGhost where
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

end SSA.Interpreted
