module

public import Silmaril.Logic.Ephemeris.Barycentric.Defs
public import Silmaril.Logic.Ephemeris.Origin.Thms
import Silmaril.Proofs.Logic.Ephemeris.Barycentric

@[expose] public section
namespace Silmaril.Logic.Ephemeris

open CategoryTheory Silmaril.Logic.Institution

noncomputable section

variable {A B C TT UT1 : Type}

theorem MassSupport.barycentre_shift (w : MassSupport A) (position : A → Vec3) (offset : Vec3) :
    w.barycentre (fun b => position b - offset) = w.barycentre position - offset :=
  Proofs.barycentre_shift w position offset

theorem Model.barycentre_shiftOrigin (M : Model A TT UT1) (w : MassSupport A)
    (offset : TT → Vec3) (t : TT) :
    (M.shiftOrigin offset).barycentre w t = M.barycentre w t - offset t :=
  w.barycentre_shift (fun b => M.position b t) (offset t)

/-- In the barycentric coordinates the mass-weighted first moment vanishes at every epoch. -/
theorem Model.barycentric_isBarycentric (M : Model A TT UT1) (w : MassSupport A) :
    (M.barycentric w).IsBarycentric w :=
  fun t => Proofs.moment_barycentric w (fun b => M.position b t)

theorem Model.barycentre_eq_zero {M : Model A TT UT1} {w : MassSupport A}
    (h : M.IsBarycentric w) : M.barycentre w = 0 := by
  funext t i
  change w.moment (fun b => M.position b t) i / w.total = 0
  rw [h t, Pi.zero_apply, zero_div]

@[simp] theorem Model.barycentric_reconstruct (M : Model A TT UT1) (w : MassSupport A) :
    (M.barycentric w).shiftOrigin (-M.barycentre w) = M := M.shiftOrigin_inverse _

theorem Model.barycentric_eq_self {M : Model A TT UT1} {w : MassSupport A}
    (h : M.IsBarycentric w) : M.barycentric w = M := by
  change M.shiftOrigin (M.barycentre w) = M
  rw [Model.barycentre_eq_zero h, Model.shiftOrigin_zero]

@[simp] theorem Model.barycentric_idempotent (M : Model A TT UT1) (w : MassSupport A) :
    (M.barycentric w).barycentric w = M.barycentric w :=
  Model.barycentric_eq_self (M.barycentric_isBarycentric w)

theorem Model.barycentric_shiftOrigin (M : Model A TT UT1) (w : MassSupport A)
    (offset : TT → Vec3) : (M.shiftOrigin offset).barycentric w = M.barycentric w := by
  change (M.shiftOrigin offset).shiftOrigin ((M.shiftOrigin offset).barycentre w) =
    M.shiftOrigin (M.barycentre w)
  rw [Model.shiftOrigin_comp, show (M.shiftOrigin offset).barycentre w = M.barycentre w - offset
    from funext (M.barycentre_shiftOrigin w offset), add_sub_cancel]

/-- Relative to a named anchor, subtract the barycentre expressed in those same coordinates. -/
theorem Model.barycentric_from_centered (M : Model A TT UT1) (w : MassSupport A) (anchor b : A)
    (t : TT) :
    (M.barycentric w).position b t =
      (M.centerAt anchor).position b t - (M.centerAt anchor).barycentre w t :=
  congrArg (fun N => N.position b t) (M.barycentric_shiftOrigin w (M.position anchor)).symm

def BarycentricModel.ofModel (S : BarycentricSignature) (M : Model S.Body TT UT1) :
    BarycentricModel S TT UT1 := ⟨M.barycentric S.weights, M.barycentric_isBarycentric S.weights⟩

theorem MassSupport.Compatible.total_eq {f : A ↪ B} {w : MassSupport A} {v : MassSupport B}
    (h : MassSupport.Compatible f w v) : w.total = v.total := Proofs.total_compatible h

theorem MassSupport.Compatible.moment_eq {f : A ↪ B} {w : MassSupport A} {v : MassSupport B}
    (h : MassSupport.Compatible f w v) (position : B → Vec3) :
    w.moment (position ∘ f) = v.moment position := Proofs.moment_compatible h position

theorem MassSupport.Compatible.barycentre_eq {f : A ↪ B} {w : MassSupport A} {v : MassSupport B}
    (h : MassSupport.Compatible f w v) (position : B → Vec3) :
    w.barycentre (position ∘ f) = v.barycentre position := by
  unfold MassSupport.barycentre
  rw [h.moment_eq, h.total_eq]

/-- Recomputing the origin after a reduct commutes when the mass support is retained. -/
theorem Model.barycentric_reduct (M : Model B TT UT1) {f : A ↪ B}
    {w : MassSupport A} {v : MassSupport B} (h : MassSupport.Compatible f w v) :
    (M.barycentric v).reduct f = (M.reduct f).barycentric w := by
  change (M.shiftOrigin (M.barycentre v)).reduct f = _
  rw [Model.shiftOrigin_reduct]
  exact congrArg (M.reduct f).shiftOrigin (funext fun t => (h.barycentre_eq (M.position · t)).symm)

theorem MassSupport.Compatible.trans {f : A ↪ B} {g : B ↪ C}
    {w : MassSupport A} {v : MassSupport B} {u : MassSupport C}
    (h : MassSupport.Compatible f w v) (k : MassSupport.Compatible g v u) :
    MassSupport.Compatible (f.trans g) w u where
  bodies_eq := by rw [← Finset.map_map, h.bodies_eq, k.bodies_eq]
  mass_eq b hb := (h.mass_eq b hb).trans
    (k.mass_eq (f b) (h.bodies_eq ▸ Finset.mem_map.mpr ⟨b, hb, rfl⟩))

instance : Category BarycentricSignature where
  Hom := BarycentricSignature.Hom
  id S := ⟨Function.Embedding.refl S.Body, ⟨Finset.map_refl, fun _ _ => rfl⟩⟩
  comp f g := ⟨f.body.trans g.body, f.compatible.trans g.compatible⟩

def BarycentricSignature.bodyMap {S T : BarycentricSignature} (f : S ⟶ T) : S.Body ↪ T.Body :=
  BarycentricSignature.Hom.body f

def barycentricCorridor {S T : BarycentricSignature} (f : S ⟶ T) :
    barycentricRoom S TT UT1 ⟶ barycentricRoom T TT UT1 :=
  restrictedCorridor (BarycentricSignature.bodyMap f) fun M h t =>
    ((BarycentricSignature.Hom.compatible f).moment_eq (M.position · t)).trans (h t)

/-- The arrows retain the weighted support. Extra unweighted targets may be forgotten. -/
def barycentricInstitution (TT UT1 : Type) : BarycentricSignature ⥤ Room.{0, 0, 0} where
  obj S := barycentricRoom S TT UT1
  map f := barycentricCorridor f
  map_id _ := restrictedCorridor_id _ _
  map_comp f g := restrictedCorridor_comp (BarycentricSignature.bodyMap f)
    (BarycentricSignature.bodyMap g) _ _

end
end Silmaril.Logic.Ephemeris
