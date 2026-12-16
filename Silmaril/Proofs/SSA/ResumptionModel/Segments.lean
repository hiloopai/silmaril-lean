module

public import Silmaril.SSA.ResumptionModel.Segments.Defs

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u

variable {𝔸 P L X Y Z : Type u} [DecidableEq 𝔸] [Infinite 𝔸]
  [Nominal 𝔸 P] [Nominal 𝔸 L] [Nominal 𝔸 X] [Nominal 𝔸 Y] [Nominal 𝔸 Z]

theorem mapObs_id (o : Seg.NObs 𝔸 P L X) : mapObs (MulActionHom.id _) o = o := by
  have e : mapExit (P := P) (MulActionHom.id (FinPerm 𝔸) (X := X)) = fun x => x := by
    funext x
    induction x using Res.ind
    rfl
  rw [mapObs, e, Seg.Obs.map_id]

theorem mapObs_comp (f : Arrow 𝔸 X Y) (g : Arrow 𝔸 Y Z) (o : Seg.NObs 𝔸 P L X) :
    mapObs (g.comp f) o = mapObs g (mapObs f o) := by
  have e : mapExit (P := P) (g.comp f) = fun x => mapExit g (mapExit f x) := by
    funext x
    induction x using Res.ind
    rfl
  unfold mapObs
  rw [e, Seg.Obs.map_map]

omit [Infinite 𝔸] in
private theorem map_wait (M : ElgotMonad.{u,u,u} 𝔸) (w : M.T (Seg.Pt.{u}))
    (t : M.T X) (ht : M.Fixed w t) (f : Arrow 𝔸 X Y) :
    M.bind t (fun x => M.waitRet w (f x)) = M.bind t (fun x => M.ret (f x)) := by
  have hf := M.adm_pure (FsFun.of_equivariant fun π x => (f.map_smul π x).symm)
  calc
    _ = M.bind t (fun x => M.bind (M.waitRet w x) (fun x' => M.ret (f x'))) :=
      congrArg (M.bind t) (funext fun x => (M.waitRet_bind w x hf).symm)
    _ = _ := by rw [← M.bind_assoc t (M.adm_waitRet w) hf, ht.2]

theorem segment_map (E : Seg.NEnv 𝔸 P L) (f : Arrow 𝔸 X Y)
    (m : (Seg.segN 𝔸 E).T X) (p : P) :
    ((Seg.segN 𝔸 E).bind m fun x => (Seg.segN 𝔸 E).ret (f x)).1.1 p =
      mapObs f (m.1.1 p) := by
  let M := Seg.nseg 𝔸 E.div
  let w := Seg.waitS E
  have hf : FsFun 𝔸 (f : X → Y) := FsFun.of_equivariant fun π x => (f.map_smul π x).symm
  have hv := M.fbind_val w (Seg.waitS_waitS E) m (fun x => (Seg.segN 𝔸 E).ret (f x))
    ((Seg.segN 𝔸 E).adm_pure hf)
  refine (congrArg (fun n : M.T Y => n.1 p) hv).trans ?_
  change (M.bind m.1 fun x => M.waitRet w (f x)).1 p = _
  rw [map_wait M w m.1 m.2 f]
  have h := Seg.NSeg.bind_val (δ := E.div) m.1 (M.adm_pure hf)
  refine (congrFun h p).trans ?_
  have he : Seg.ext (fun x p => (Seg.nret (f x) p : Seg.NObs 𝔸 P L Y)) =
      fun o => Seg.Obs.ret (mapExit f o) := by
    funext o
    induction o using Res.ind with
    | h b z =>
      exact Seg.ext_nret_comp (s := ∅) (fun π _ x => (f.map_smul π x).symm)
        (Finset.disjoint_empty_right b) z.1 z.2
  change (m.1.1 p).bind (Seg.ext (fun x p => Seg.nret (f x) p)) = _
  rw [he, Seg.Obs.bind_ret_eq_map]
  rfl

variable {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  {W : Type u} [NomSepAlg 𝔸 W] {M : Machine 𝔸 S W}

theorem segFam_map (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
    {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸}
    (hN : E.Named G) (f : Arrow 𝔸 X Y) (c : FsTree 𝔸 S X) (p : W × E.FsQ) :
    M.segFam E G (mapTree f c) p = mapObs f (M.segFam E G c p) := by
  let H := M.seg hE hI hW hN
  let T := fsTree 𝔸 S
  have hf := T.adm_pure (FsFun.of_equivariant fun π x => (f.map_smul π x).symm)
  have he : mapTree f c = T.bind c (fun x => T.ret (f x)) :=
    Subtype.ext (FsTree.bind_val c hf).symm
  change (H.app (mapTree f c)).1.1 p = mapObs f ((H.app c).1.1 p)
  rw [he, H.app_bind c hf]
  simp only [T, H.app_ret]
  exact segment_map _ f (H.app c) p

end Silmaril.SSA.ResumptionModel.Proofs
