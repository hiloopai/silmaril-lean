module

public import Silmaril.Logic.Lem.Datatype.Indexed.Coordinates.Image
public import Silmaril.Logic.Lem.Standard.Variant.Indexed.Thms
public import Silmaril.Logic.Lem.ToIsabelle.Variant.Slots
public import Silmaril.Logic.Lem.ToIsabelle.Equations

/-! # Finite Isabelle/HOL views of parameter-changing datatype groups

Each occurrence is typed at its own specialization. The deep syntax
uses the existing HOL signature and Pure judgments, independently of
whether the Isabelle datatype command accepts the source declaration.
-/

@[expose] public section
namespace Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed

open Core Datatype Datatype.Indexed Datatype.Indexed.Coordinates
export Standard.Variant.Indexed (Exported exports? imports link)

variable {H : Header} {G : Group H} {heads : H.Index → TypeCtor} {L : Labels G heads}
  {D : TypeModel} {R : Results heads}

/-- Derive the table from the target's constructor decomposition. -/
def table (v : View L D R) (e : Maps L D R) : Table D L.fragment :=
  encodeTable (Coordinates.model v e)

def target (h : L.Realizes D) : Target L.fragment :=
  ⟨D, table (out L D) (carrier h)⟩

/-- Exact criterion in the shared carrier and off-tag convention. -/
theorem table_eq_iff (h : L.Realizes D) (v : View L D R) (e : Maps L D R) :
    table v e = encodeTable h.model ↔ Preserves h (ctor v) e := by
  rw [← model_eq_iff]; exact ⟨fun eq => by simpa only [table, decodeTable_encodeTable] using congrArg decodeTable eq,
    congrArg encodeTable⟩

theorem representable_iff (h : L.Realizes D) (v : View L D R) :
    (∃ e, table v e = encodeTable h.model) ↔ ∀ i q, Function.Surjective (fold (ctor v) i q) :=
  (exists_congr fun e => table_eq_iff h v e).trans (view_iff h v)

theorem holds_iff (h : L.Realizes D) (q : Sentence L.fragment) :
    (translate q).holds (target h) ↔ q.holds ⟨D, h.model⟩ := by
  rw [satisfaction, target, (table_eq_iff ..).mpr (canonical h), restrict, decodeTable_encodeTable]

variable {ss : Elaboration.Sources} (d : Standard.Linked .isabelle ss)
  (h : L.Realizes d.development.world.types)

/-- The linked model restricts to the canonical indexed interpretation. -/
theorem reduct :
    (expand (Development.runtime d.development.world)).reduct (link d h) = target h := by
  let _ := d.development.world.types
  change Target.mk _ (encodeTable (@Model.reduct _ _ _ (link d h) d.development.world.runtime)) = _
  rw [link, (imports d h).agrees, target, (table_eq_iff ..).mpr (canonical h)]

theorem judgment_iff (q : Judgment L.fragment) :
    (q.map (link d h)).holds (expand (Development.runtime d.development.world)) ↔ q.holds (target h) := by
  rw [← reduct d h]; exact plain.sat_map _ _ _

/-- An independently given view uses the same judgment translation
once its injections commute at all instances. -/
theorem view_judgment_iff (v : View L d.development.world.types R) (e : Maps L d.development.world.types R)
    (ok : Preserves h (ctor v) e) (q : Judgment L.fragment) :
    (q.map (link d h)).holds (expand (Development.runtime d.development.world)) ↔
      q.holds ⟨_, table v e⟩ := by
  rw [judgment_iff, target, (table_eq_iff ..).mpr (canonical h), (table_eq_iff ..).mpr ok]

/-- A decoder may leave extra values in its ambient carrier. Use the image at
each assignment as the coordinates, retaining the Core point on a missed tag. -/
theorem image_judgment_iff {b : L.Branches d.development.world.types R}
    (v : Decoder b) (q : Judgment L.fragment) :
    (q.map (link d h)).holds (expand (Development.runtime d.development.world)) ↔
      q.holds ⟨_, table (imageView h v) (imageMaps h v)⟩ :=
  view_judgment_iff d h _ _ (image_preserves h v) q

theorem linked_iff (q : Sentence L.fragment) :
    (translate q).holds (target h) ↔ (q.map (link d h)).holds (Development.runtime d.development.world) := by
  rw [← judgment_iff, ← translate_map, satisfaction, restrict_expand]

/-- Includes all anonymous methods, numeric instances and phantom arguments. -/
theorem operation {s n} (z : L.Sym s) (σ : Fin s.arity → Ty n) (δ : TyEnv n) :
    letI := d.development.world.types
    let r := Ref.mk s (link d h s z) σ
    specialize r δ (Equiv.refl _) (r.eval d.development.world.runtime δ) =
      Coordinates.model (out L _) (carrier h) s z (params r δ) := by
  let _ := d.development.world.types; intro r; erw [specialize_eval, model_eq (canonical h)]
  exact congrFun (congrFun (congrFun (imports d h).agrees s) z) _

variable {w : Elaboration.World} {g : Datatype.Indexed.Schema} (E : Exported w g) {i : g.header.Index}
  {c : g.group.Tag i} {x : String} (name : (g.group.body i).constructorName c = some x)

open Adapter (anchor)

include name in
/-- Full function in ordered coordinates at the composed assignment. -/
theorem requested {n} (ordinary : (g.heads i).numArity = 0)
    {z : w.frag.Const ⟨_, g.labels.ctorTy i c anchor⟩}
    (found : w.lookup (g.header.modulePath ++ [x]) = some ⟨_, z⟩)
    (σ : Fin (g.heads i).arity → Ty n) (θ : TyEnv n) :
    letI := w.types
    let r := Ref.mk _ z σ
    let q := (anchor, params r θ)
    let e := carrier E.layout
    specialize r θ (callable g.labels e i q c (e i q)) (r.eval w.runtime θ) =
      ctor (out g.labels w.types) i q c := by
  let _ := w.types; intro r q e; erw [specialize_eval, E.atSymbol name ordinary found]; funext ys
  obtain ⟨xs, rfl⟩ := (args g.labels e i q c).surjective ys
  erw [callable_apply, Labels.Realizes.ctor_eq]; exact canonical E.layout i q c xs

include name in
theorem sized (numeric : (g.heads i).numArity ≠ 0) :
    letI := w.types
    ∃ f : Pattern.Includes w.runtime E.layout.model,
      w.familyAt (g.header.modulePath ++ [x]) = some ((g.labels.ctorFamily i c).map f.hom) ∧
      ∀ ν ok δ, HEq (w.runtime _ (((g.labels.ctorFamily i c).map f.hom).symbol ν ok) δ)
        (Coordinates.model (out g.labels w.types) (carrier E.layout) _ (.ctor i c ν) δ) := by
  let _ := w.types; erw [model_eq (canonical E.layout)]; exact E.atFamily name numeric

end Silmaril.Logic.Lem.ToIsabelle.Variant.Indexed

namespace Silmaril.Logic.Lem.ToIsabelle.Variant

open Core

/-- A deep equation in one HOL signature, valid with arbitrary open
arguments. The focus may be regular or indexed. -/
theorem selection_equation {D : TypeModel} {F : Fragment} {M : @Model D F} {n d : Nat} {Γ : Ctx n d}
    (b : Datatype.Adapter.Focus D n) (f : Pattern.Includes M b.law.model)
    (xs : ∀ j, Term F Γ (b.arg j)) (j : b.Slot) :
    family.holds ⟨D, M⟩ (comparison (b.get f (Term.apps (b.intro f) xs) j) (xs j)) := by
  apply (comparison_iff ..).mpr; intro δ ρ
  erw [b.selection, Term.eval_apps, b.introduction, b.project_build]

end Silmaril.Logic.Lem.ToIsabelle.Variant
