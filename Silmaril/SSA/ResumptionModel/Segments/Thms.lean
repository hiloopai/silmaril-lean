module

public import Silmaril.SSA.ResumptionModel.Segments.Defs
import Silmaril.Proofs.SSA.ResumptionModel.Segments

public section

namespace Silmaril.SSA.ResumptionModel

open _root_.SSA _root_.SSA.Nom
universe u

variable {𝔸 P L X Y Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem mapObs_id (o : Seg.NObs 𝔸 P L X) : mapObs (MulActionHom.id _) o = o :=
  Proofs.mapObs_id o

theorem mapObs_comp (f : Arrow 𝔸 X Y) (g : Arrow 𝔸 Y Z) (o : Seg.NObs 𝔸 P L X) :
    mapObs (g.comp f) o = mapObs g (mapObs f o) :=
  Proofs.mapObs_comp f g o

theorem segment_map (E : Seg.NEnv 𝔸 P L) (f : Arrow 𝔸 X Y)
    (m : (Seg.segN 𝔸 E).T X) (p : P) :
    ((Seg.segN 𝔸 E).bind m fun x => (Seg.segN 𝔸 E).ret (f x)).1.1 p =
      mapObs f (m.1.1 p) :=
  Proofs.segment_map E f m p

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {W : Type u} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

theorem segFam_map (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) (f : Arrow 𝔸 X Y) (c : FsTree 𝔸 S X) (p : W × E.FsQ) :
    M.segFam E G (mapTree f c) p = mapObs f (M.segFam E G c p) :=
  Proofs.segFam_map hE hI hW hN f c p

end Silmaril.SSA.ResumptionModel
