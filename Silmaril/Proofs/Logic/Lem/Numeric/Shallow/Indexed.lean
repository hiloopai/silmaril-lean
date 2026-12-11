module

public import Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Defs
import all Silmaril.Logic.Lem.Numeric.Shallow.Indexed.Defs
import all Silmaril.Logic.Lem.Shallow.Standard

public section
namespace Silmaril.Logic.Lem.Numeric.Indexed.Proofs
open scoped Shallow
set_option maxRecDepth 30000
attribute [local irreducible] linked prior g mkTypes tagTypes packTypes
variable {t : Surface.Target} (ht : t = .hol ∨ t = .isabelle)

theorem world_eq : (linked ht).development.world = installed ht := by
  rcases ht with rfl | rfl <;> lem_rfl

private theorem direct_eq {F U} (M : @Core.Model (Vector.types U) F) {p q r : Arrow}
    (f : Symbol p F) (z : Symbol q F)
    (τ υ : Fin 1 → Ty 1 1) (σ η : Fin 1 → Core.NumExpr 1)
    (input : Same r.1 (p.1.subst τ σ)) (middle : Same (p.2.subst τ σ) (q.1.subst υ η))
    (output : Same (q.2.subst υ η) r.2) (hp : p = tagSpec) (hq : q = packSpec) (hr : r = mkSpec)
    (hf : τ = fun i => .list (.param i)) (hz : υ = Ty.param) (hs : σ = .var) (he : η = .var) :
    present hr ((profile r).scheme.denote M (direct f z τ υ σ η input middle output)) =
      inject (present hp ((fam f).denote M)) (present hq ((fam z).denote M)) := by
  subst p; subst q; subst r; subst τ; subst υ; subst σ; subst η
  rfl

private theorem body_eq :
    present mk_shape ((profile mkTypes).scheme.denote ((world ht).runtimeAt (before ht)) (body ht)) =
      inject (present tag_shape ((tag ht).atModel (before ht)))
        (present pack_shape ((pack ht).atModel (before ht))) := by
  unfold body
  refine direct_eq _ _ _ _ _ _ _ _ _ _ tag_shape pack_shape mk_shape ?_ ?_ ?_ ?_
  all_goals funext i; cases Fin.eq_zero i; lem_rfl

private theorem realizes (z : Elaboration.World) (same : z = installed ht) (hz : z.types = T ht) :
    ∃ i : Adapter.Realization ((world ht).runtimeAt (before ht)) (profile mkTypes).scheme (body ht) (z.runtimeAt hz),
      z.familyAt ["Client", "mk"] = some i.family := by
  subst z
  exact Adapter.realizes_batch _ (data ht) (vec ht) _ _ _ (by rcases ht with rfl | rfl <;> lem_rfl)

theorem composition :
    present mk_shape ((mk ht).atModel (after ht)) =
      inject (present tag_shape ((tag ht).atModel (before ht)))
        (present pack_shape ((pack ht).atModel (before ht))) := by
  obtain ⟨i, h⟩ := realizes ht _ (world_eq ht) (after ht)
  have key : (mk ht).key = ["Client", "mk"] := by rcases ht with rfl | rfl <;> lem_rfl
  rw [(mk ht).realized (after ht) i (key.symm ▸ h)]
  exact body_eq ht

private theorem exported {t reg init fs path} {b : Elaboration.Build t reg init fs}
    {s : Datatype.Indexed.Schema} {i : s.header.Index} {c : s.group.Tag i} {x}
    (E : Standard.Variant.Indexed.Exported b.world s) (name : (s.group.body i).constructorName c = some x)
    (sized : (s.heads i).numArity ≠ 0) {p D} (h : (s.labels.ctorFamily i c).profile = p)
    (u : Shallow.FamilyValue b path p) (hd : b.world.types = D)
    (key : u.key = s.header.modulePath ++ [x]) :
    letI := b.world.types
    u.atModel hd = cast (congrArg₂ (fun (q : FamilyProfile) U => q.scheme.Values U) h hd)
      ((s.labels.ctorFamily i c).denote E.layout.model) := by
  subst p; subst D
  exact Shallow.FamilyValue.indexed E name sized u (.id _) key

private theorem tag_eq : (tag ht).atModel (before ht) = constructor ht inner inn tag_profile := by
  refine exported (x := "Tag") (exports ht) ?_ ?_ tag_profile _ _ ?_
  · decide +kernel
  · decide +kernel
  · rcases ht with rfl | rfl <;> decide +kernel

private theorem pack_eq : (pack ht).atModel (before ht) = constructor ht outer out pack_profile := by
  refine exported (x := "Pack") (exports ht) ?_ ?_ pack_profile _ _ ?_
  · decide +kernel
  · decide +kernel
  · rcases ht with rfl | rfl <;> decide +kernel

theorem native : present mk_shape ((profile mkTypes).scheme.denote ((world ht).runtimeAt (before ht)) (body ht)) =
    injections ht := by
  rw [body_eq, tag_eq, pack_eq]; rfl

theorem value : present mk_shape ((mk ht).atModel (after ht)) = injections ht := by
  rw [composition, tag_eq, pack_eq]; rfl

end Silmaril.Logic.Lem.Numeric.Indexed.Proofs
