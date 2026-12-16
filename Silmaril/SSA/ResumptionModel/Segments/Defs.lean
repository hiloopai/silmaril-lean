module

public import Silmaril.SSA.ResumptionModel.Heads.Thms

/-! # Equivariant images of Krishnaswami's marked observations under name restriction -/

@[expose] public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u

variable {𝔸 P L X Y Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

/-- Restrict after mapping the result. Keep the position and bound names. -/
def mapExit (f : Arrow 𝔸 X Y) : Res 𝔸 (X × P) → Res 𝔸 (Y × P) :=
  Seg.rmap (fun z => (f z.1, z.2)) (fun π z => Prod.ext (f.map_smul π z.1) rfl)

/-- Image of the successful ends only. Dead ends and infinity are unchanged. -/
def mapObs (f : Arrow 𝔸 X Y) : Seg.NObs 𝔸 P L X → Seg.NObs 𝔸 P L Y :=
  Seg.Obs.map (mapExit f)

theorem mapExit_mk (f : Arrow 𝔸 X Y) (b : Finset 𝔸) (x : X) (p : P) :
    mapExit f (Res.mk b (x, p)) = Res.mk b (f x, p) := rfl

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]

omit [DecidableEq 𝔸] [Infinite 𝔸] in
theorem supports_map (f : Arrow 𝔸 X Y) (s : Set 𝔸) :
    FunSupports s fun x => (Tree.ret (f x) : Tree S.R Y) :=
  fun π _ x => (Tree.smul_ret π _).trans (congrArg Tree.ret (f.map_smul π x).symm)

noncomputable def mapTree (f : Arrow 𝔸 X Y) (c : FsTree 𝔸 S X) : FsTree 𝔸 S Y :=
  ⟨Tree.bind c.1 fun x => Tree.ret (f x), by
    obtain ⟨s, hs⟩ := c.2
    exact ⟨s, by simpa only [Set.union_self] using Tree.supports_bind hs (supports_map f ↑s)⟩⟩

end Silmaril.SSA.ResumptionModel
