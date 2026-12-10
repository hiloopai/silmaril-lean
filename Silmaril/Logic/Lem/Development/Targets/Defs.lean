module

public import Silmaril.Logic.Lem.Development.Thms

/-! # Restricting an existing target translation to a defined development -/

@[expose] public section

namespace Silmaril.Logic.Lem.Development.Target

open CategoryTheory Core
open Institution (Corridor)
open Silmaril.Inst (Comorphism)

universe u v

variable {B : Silmaril.Inst.Institution.{u, v, 0, 0, 1}} (c : Comorphism Core.institution B)
  {S T : Signature}

/-- Keep precisely the target models whose source reduct meets the
development contract. As for Core, arrows between models are equalities. -/
abbrev Model (S : Signature) :=
  {N : B.Mod (c.sig S.frag) // c.mod S.frag N ∈ S.contract.admitted}

def read (N : Model c S) : S.Model := ⟨c.mod S.frag N.val, N.property⟩

abbrev components :=
  presentations ⋙ Institution.Presentation.forget Lem.ToHOL.institution.I ⋙ c.Φ ⋙ B.I

theorem reduct_commutes (f : Embedding S T) (N : B.Mod (c.sig T.frag)) :
    c.mod S.frag (((components c).map f).mod.obj N) =
      (Interpretation.reduct f.hom) (c.mod T.frag N) :=
  congrArg (fun d : Corridor (Core.plain.room S.frag) (B.I.obj (c.sig T.frag)) => d.mod.obj N)
    (c.ρ.naturality f.hom).symm

def reduct (f : Embedding S T) (N : Model c T) : Model c S :=
  ⟨((components c).map f).mod.obj N.val,
    (reduct_commutes c f N.val).symm ▸ (f.reduct (read c N)).property⟩

def plain : Silmaril.Inst.Plain Signature where
  Sen S := ((components c).obj S).Sen
  map f := ((components c).map f).sen
  map_id S p := congrArg (fun d : Corridor _ _ => d.sen p) ((components c).map_id S)
  map_comp f g p := congrArg (fun d : Corridor _ _ => d.sen p) ((components c).map_comp f g)
  Mod := Model c
  reduct := reduct c
  reduct_id S N := Subtype.ext (congrArg (fun d : Corridor _ _ => d.mod.obj N.val) ((components c).map_id S))
  reduct_comp f g N := Subtype.ext (congrArg (fun d : Corridor _ _ => d.mod.obj N.val) ((components c).map_comp f g))
  Sat {S} N p := ((components c).obj S).Sat N.val p
  sat_map f N p := ((components c).map f).sat N.val p

/-- Reuse the original syntax and both naturality squares. -/
def lower : Comorphism Development.institution (plain c).toInst :=
  Comorphism.ofPlain (𝟭 Signature) (fun S => c.sen S.frag) (fun _ => read c)
    (fun S N p => (c.ρ.app S.frag).sat N.val p)
    (fun f p => congrFun (congrArg Corridor.sen (c.ρ.naturality f.hom)) p)
    (fun f N => Subtype.ext (reduct_commutes c f N.val).symm)

end Silmaril.Logic.Lem.Development.Target
