module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client.Defs
public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Thms
public import Silmaril.Logic.Lem.Datatype.Adapter.Instance.Thms

/-! # Ground coordinates at the types of Core constructor applications -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
open Core Adapter
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor}
  {P : Plan heads} {L : Labels G heads} {F : Fields P L} {D J : TypeModel}
  (same : Agrees H.old J D) (h : L.Realizes D) (r : F.group.Realizes J)
  {p : TypeCtor} {x : Point p}

/-- A routed field acts on products componentwise and lists by map. -/
noncomputable def routed : {s : Field H} → {a : Label heads p s} → {f : Field P.header} →
    Route P x a f → Value J (f.type anchor) ≃ @Val _ D (x.denote D).2 (a.template.erase x.widths)
  | _, _, _, .atom _ _ e => Equiv.cast (atom_eq same anchor Fin.elim0 e)
  | _, _, _, .child _ _ _ k e =>
    (member same anchor Fin.elim0 h r k).trans (Equiv.cast (congrArg (Assignment.carrier D) (child_eq e)))
  | _, _, _, .prod a b => (routed a).prodCongr (routed b)
  | _, _, _, .list a => (routed a).listEquivOfEquiv

variable (k : P.header.Index) (c : F.group.Tag k)

abbrev indexed : Focus D 0 :=
  ⟨H, G, .indexed h, P.origin k, P.tags G k c, (P.point k).widths, (P.point k).args⟩

abbrev regular : Focus J 0 :=
  ⟨P.header, F.group, .regular r, k, c, anchor, Ty.param⟩

def fieldCast {D} (b : Focus D 0) (j : b.Slot) :
    Value D (b.arg j) ≃ @Val _ D (b.params Fin.elim0) (b.fields j) :=
  Equiv.cast (congrArg HOL.Pointed.carrier ((b.fields j).denote_subst b.args Fin.elim0))

def Types.cast {α β : Type} (s t : Ty 0) (u : Value D s = α) (v : Value J t = β)
    (e : β ≃ α) : Types D J :=
  ⟨s, t, ((Equiv.cast v).trans e).trans (Equiv.cast u.symm)⟩

/-- Independent of the tag. The casts account for type substitution
inside a Core reference, including nominal argument vectors. -/
noncomputable def object : Types D J :=
  let a := Labels.self (heads (P.origin k)) (P.point k).widths
  let b := P.header.self anchor k
  Types.cast (a.subst (P.point k).args) (b.subst Ty.param)
    (congrArg HOL.Pointed.carrier (@Ty.denote_subst _ _ D a _ Fin.elim0))
    (congrArg HOL.Pointed.carrier (@Ty.denote_subst _ _ J b _ Fin.elim0))
    (member same anchor Fin.elim0 h r k)

/-- Retain exactly the two instantiated field types used by Core. -/
noncomputable def port {s} {a : Label heads p s} {b : Field P.header} (m : Route P x a b) : Types D J :=
  Types.cast (x.apply a.template) ((b.type anchor).subst Ty.param)
    (congrArg HOL.Pointed.carrier (@Ty.denote_subst _ _ D _ _ Fin.elim0))
    (congrArg HOL.Pointed.carrier (@Ty.denote_subst _ _ J _ _ Fin.elim0))
    (routed same h r m)

noncomputable def field (j : F.group.Slot k c) : Types D J :=
  port same h r (F.route k c j)

/-- A compositional view for building the argument of a constructor or
the handler of a case from the very same child coordinates. -/
noncomputable def shape : {s : Field H} → {a : Label heads p s} → {b : Field P.header} →
    Route P x a b → Types D J
  | _, _, _, .atom t b e => port same h r (.atom t b e)
  | _, _, _, .child _ _ _ j _ => object same h r j
  | _, _, _, .prod a b => (shape a).prod (shape b)
  | _, _, _, .list a => (shape a).list

end Silmaril.Logic.Lem.Datatype.Indexed.Ground.Client
