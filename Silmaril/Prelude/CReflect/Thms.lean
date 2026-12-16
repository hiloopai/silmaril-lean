module

public import Mathlib.Logic.Equiv.Defs
public import Silmaril.Prelude.CReflect.Projection
public import Silmaril.Prelude.LayoutTree.Thms
import Silmaril.Prelude.CLayout.Thms
import Silmaril.Proofs.Prelude.CReflect.Projection

/-! # Placement and selected type agreement -/

public section
namespace Silmaril.CReflect

open LayoutTree (Tree)
variable {ι T : Type} {t : Tree ι} {s : Slots} {sh : Shape} {k : CLayout.Kind} {p : Profile}

@[expose] def Slots.equivFin (s : Slots) : s.Index ≃ Fin s.count :=
  ⟨s.toFin, s.fromFin, s.from_to, s.to_from⟩

@[simp] theorem root_layout (t : Tree ι) : (root t).layout = t.layout := by
  induction t <;> simp [root, Tree.layout, *]

@[simp] theorem child_layout (t : Tree ι) : (child t).layout = t.layout := by
  cases t <;> rfl

@[simp] theorem unlabel_layout (t : Tree ι) : (unlabel t).layout = t.layout := by
  induction t <;> simp [unlabel, Tree.layout, *]

@[simp] theorem unlabel_ty (t : Tree ι) : (unlabel t).ty = t.ty := by
  induction t <;> simp [unlabel, Tree.ty, *]

theorem Provider.matches.ty_eq {r : Provider T ι p} (h : r.matches t) : t.ty = r.tree.ty := by
  simpa using congrArg Tree.ty h

@[simp] theorem Provider.tree_layout (r : Provider T ι p) : r.tree.layout = r.layout := by
  cases r <;> simp [tree, layout]

theorem Provider.matches.layout_eq {r : Provider T ι p} (h : r.matches t) : t.layout = r.layout := by
  simpa using congrArg Tree.layout h

@[simp] theorem Projection.effective_size (x : Projection ι) :
    x.effective.size = x.node.layout.size := by
  cases e : x.packed <;> simp [effective, CLayout.effective, e, OffsetSet.Placement.Field.packed]

theorem Projection.fits_self (t : Tree ι) : ({ node := t } : Projection ι).Fits t.layout := by
  simp [Fits, effective, CLayout.effective]

theorem Projection.Fits.inside {x y : Projection ι} {l : Layout}
    (hx : x.Fits y.node.layout) (hy : y.Fits l) : (x.inside y).Fits l :=
  Proofs.Prelude.CReflect.fits_inside x y l hx hy

theorem Group.layout_eq (g : Group k s t) : g.placement.field = t.layout :=
  (congrArg Tree.layout g.eq.symm).trans (root_layout t)

theorem Group.name_fits (g : Group k s t) (i : s.Index) :
    nameFits (s.name i) (g.members (s.toFin i)) := by
  simpa only [s.from_to] using g.names (s.toFin i)

theorem Group.effective_eq (g : Group k s t) (i : s.Index) :
    g.placement.member (s.toFin i) = (g.project i).effective := by
  simp [placement, project, Projection.effective, member]

theorem Group.fits (g : Group k s t) (i : s.Index) : (g.project i).Fits t.layout := by
  rw [Projection.Fits, ← Projection.effective_size, ← g.effective_eq, ← g.layout_eq]
  exact ⟨g.placement.bound _, g.placement.offset_aligned _, g.placement.member_dvd _⟩

theorem Group.ordered (g : Group .struct s t) (i j : s.Index) (lt : s.toFin i < s.toFin j) :
    (g.project i).offset + (g.project i).node.layout.size ≤ (g.project j).offset := by
  rw [← Projection.effective_size, ← g.effective_eq]
  exact g.placement.ordered _ rfl _ lt

@[simp] theorem Group.union_offset (g : Group .union s t) (i : s.Index) :
    (g.project i).offset = 0 := g.placement.union_offset _ rfl

@[simp] theorem Product.project_node (x : Product s t) (i : s.Index) :
    (x.project i).node = x.member i := by cases x <;> rfl

theorem Product.fits (x : Product s t) (i : s.Index) : (x.project i).Fits t.layout := by
  cases x with
  | direct _ => exact Projection.fits_self t
  | record g => exact g.fits i

theorem Alternatives.fits (a : Alternatives sh t) (v : sh.variants.Index) (i : (sh.fields v).Index) :
    (a.field v i).Fits t.layout :=
  Projection.Fits.inside ((a.products v).fits i) (a.group.fits v)

theorem Alternatives.variant_layout (a : Alternatives sh t) {r : ArmProviders p ι sh}
    (h : a.agrees r) (v : sh.variants.Index) {ref : Provider (sh.variants.type v) ι p}
    (has : r.variant v = some ref) : (a.group.member v).layout = ref.layout := by
  have hm := h.2 v
  rw [has] at hm
  exact Provider.matches.layout_eq hm

theorem Binding.field_fits (b : Binding sh t) (v : sh.variants.Index) (i : (sh.fields v).Index) :
    (b.field v i).Fits t.layout := by
  cases b <;> try first | apply Group.fits | apply Alternatives.fits | exact Fin.elim0 i
  case tagged _ o a => exact Projection.Fits.inside (a.fits v i) (o.fits 1)

theorem Binding.field_matches (b : Binding sh t) (r : b.Providers p) (h : b.agrees T r)
    (v : sh.variants.Index) (i : (sh.fields v).Index) :
    (b.fieldProvider r v i).matches (b.field v i).node := by
  cases b <;> simp only [field, fieldProvider, Alternatives.field, Projection.inside, Product.project_node]
  all_goals first | exact h.2 i | exact h.1 v i | exact h.2.1 v i | exact Fin.elim0 i

theorem Binding.field_layout (b : Binding sh t) (r : b.Providers p) (h : b.agrees T r)
    (v : sh.variants.Index) (i : (sh.fields v).Index) :
    (b.field v i).node.layout = (b.fieldProvider r v i).layout :=
  (b.field_matches r h v i).layout_eq

theorem Binding.variant_fits (b : Binding sh t) (v : sh.variants.Index) {x : Projection ι}
    (h : b.variant? v = some x) : x.Fits t.layout := by
  cases b <;> simp [variant?] at h <;> subst x
  all_goals try first | apply Projection.fits_self | apply Group.fits
  case tagged _ o a => exact Projection.Fits.inside (a.group.fits v) (o.fits 1)

theorem Binding.tag_fits (b : Binding sh t) {x : Projection ι} (h : b.tag? = some x) :
    x.Fits t.layout := by
  cases b <;> simp [tag?] at h <;> subst x
  all_goals first | apply Projection.fits_self | apply Group.fits

theorem Product.ordered (x : Product s t) (i j : s.Index) (lt : s.toFin i < s.toFin j) :
    (x.project i).offset + (x.project i).node.layout.size ≤ (x.project j).offset := by
  cases x with
  | direct one => have := (s.toFin j).isLt; omega
  | record g => exact g.ordered i j lt

theorem Projection.ordered_inside (x y outer : Projection ι)
    (h : x.offset + x.node.layout.size ≤ y.offset) :
    (x.inside outer).offset + (x.inside outer).node.layout.size ≤ (y.inside outer).offset := by
  simpa only [inside, Nat.add_assoc] using Nat.add_le_add_left h outer.offset

theorem Alternatives.ordered (a : Alternatives sh t) (v : sh.variants.Index)
    (i j : (sh.fields v).Index) (lt : (sh.fields v).toFin i < (sh.fields v).toFin j) :
    (a.field v i).offset + (a.field v i).node.layout.size ≤ (a.field v j).offset :=
  Projection.ordered_inside _ _ _ ((a.products v).ordered i j lt)

theorem Binding.ordered (b : Binding sh t) (v : sh.variants.Index)
    (i j : (sh.fields v).Index) (lt : (sh.fields v).toFin i < (sh.fields v).toFin j) :
    (b.field v i).offset + (b.field v i).node.layout.size ≤ (b.field v j).offset := by
  cases b <;> try first | exact Group.ordered _ i j lt | exact Alternatives.ordered _ v i j lt
                        | exact Fin.elim0 i
  case tagged _ o a => exact Projection.ordered_inside _ _ (o.project 1) (a.ordered v i j lt)

end Silmaril.CReflect
