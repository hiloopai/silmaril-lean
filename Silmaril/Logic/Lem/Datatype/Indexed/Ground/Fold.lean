module

public import Silmaril.Logic.Lem.Datatype.Indexed.Ground.Defs

/-! # Fold a regular value back into its original indexed instance -/

@[expose] public section
namespace Silmaril.Logic.Lem.Datatype.Indexed.Ground
open Core
variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {p : TypeCtor}
  {P : Plan heads} {D J : TypeModel} {x : Point p}

abbrev Assignment (heads : H.Index → TypeCtor) := Σ i, Instance (heads i)

def Site.denote (D : TypeModel) (s : Site heads) : Assignment heads := ⟨s.1, s.2.denote D⟩

abbrev Assignment.carrier (D : TypeModel) (a : Assignment heads) := Carrier D (heads a.1) a.2

theorem child_eq {i ws ts k} (eq : P.site k = ⟨i, x.next i ws ts⟩) :
    (P.site k).denote D = ⟨i, (Label.child i ws ts).context D (x.denote D)⟩ := by
  rw [eq]; refine congrArg (Sigma.mk i) (Prod.ext rfl (funext fun j => ?_))
  exact Ty.denote_subst _ _ _

variable (same : Agrees H.old J D) (ν : Sizes 0) (δ : TyEnv 0)

include same in
theorem atom_eq {t : External H p} {b : P.header.Atom}
    (eq : b.val.erase Fin.elim0 = x.apply t.val) :
    P.header.values J ν δ b = @Val _ D (x.denote D).2 (t.val.erase x.widths) := by
  have hn : ν = Fin.elim0 := funext fun j => j.elim0
  have ht : δ = Fin.elim0 := funext fun j => j.elim0
  rw [Header.values_eq (H := P.header) same, hn, ht, Header.values, eq, Point.apply]
  exact congrArg HOL.Pointed.carrier (@Ty.denote_subst _ _ D _ _ _)

/-- After folding each child at the target index given by its route,
the field is a value of the original labeled type. -/
def Route.align : {s : Field H} → {a : Label heads p s} → {f : Field P.header} → Route P x a f →
    f.Result (P.header.values J ν δ) (P.Source D) ≃ @Val _ D (x.denote D).2 (a.template.erase x.widths)
  | _, _, _, .atom _ _ e => Equiv.cast (atom_eq same ν δ e)
  | _, _, _, .child _ _ _ _ e => Equiv.cast (congrArg (Assignment.carrier D) (child_eq e))
  | _, _, _, .prod a b => (align a).prodCongr (align b)
  | _, _, _, .list a => (align a).listEquivOfEquiv

variable {L : Labels G heads} (F : Fields P L) (h : L.Realizes D)

def Fields.algebra : F.group.Algebra (P.header.values J ν δ) (P.Source D) :=
  fun k c ys => h.make (P.origin k) (P.inst D k) (P.tags G k c)
    (fun j => (F.route k c j).align same ν δ (ys j))

variable {F} (r : F.group.Realizes J)

def back (k : P.header.Index) : @Val _ J δ (P.header.self ν k) → P.Source D k :=
  r.fold ν δ (F.algebra same ν δ h) k

def fieldBack {s} {a : Label heads p s} {f : Field P.header} (m : Route P x a f) :
    @Val _ J δ (f.type ν) → @Val _ D (x.denote D).2 (a.template.erase x.widths) :=
  fun v => m.align same ν δ (Field.mapChildren ν δ (back same ν δ h r) f v)

def argsBack (k : P.header.Index) (c : F.group.Tag k)
    (ys : @Curried.Args _ J _ δ (F.group.args ν k c)) :
    @Curried.Args _ D _ (P.inst D k).2 (L.args (P.origin k) (P.point k).widths (P.tags G k c)) :=
  fun j => fieldBack same ν δ h r (F.route k c j) (ys j)

theorem back_make (k : P.header.Index) (c : F.group.Tag k) (ys : @Curried.Args _ J _ δ (F.group.args ν k c)) :
    back same ν δ h r k (r.make ν δ k c ys) =
      h.make (P.origin k) (P.inst D k) (P.tags G k c) (argsBack same ν δ h r k c ys) :=
  r.fold_make ν δ (F.algebra same ν δ h) k c ys

end Silmaril.Logic.Lem.Datatype.Indexed.Ground
