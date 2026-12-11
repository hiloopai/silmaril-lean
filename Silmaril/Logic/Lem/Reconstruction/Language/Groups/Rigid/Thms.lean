module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Defs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Groups.Rigid.Least

/-! # Conditional denotation and rigid uses of generated relations -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid

open Core Elaboration Indreln.Source.Adapter
variable {g : Store} {s : Scope} {ms bs : List Surface.Relation} {rs : List Surface.Rule}
  {sp : Surface.Span} {ts : Surface.Targets} {w : World} {D : TypeModel} {t : Surface.Target}
  {h : Relations g s ms rs} {b : Linked w s bs rs} {v : h.header.Index}
  {u : (h.plan (sp := sp) (ts := ts)).Value (D := D)} {a : Assignment h D}
  {e : Specializes h a.width b} {M : @Model D w.frag}

theorem Context.back_heq {k} {X Y : Context k} (eq : X = Y) (δ : TyEnv X.params.length)
    (Z : Y.Candidates D (Context.assign eq δ)) : HEq Z (Context.back eq δ Z) := by cases eq; rfl

theorem Specializes.roles_at (e : Specializes h v b) (i : Fin bs.length) :
    roles (bs.get i) = roles (ms.get (i.cast (congrArg Context.count e.layout.symm))) := by
  have q := congrArg (fun xs => xs[i.val]?) e.requests
  simpa [show i.val < ms.length from (i.cast (congrArg Context.count e.layout.symm)).isLt] using q

/-- Recover the original descriptor and ordinal even when two modes have the same carrier. -/
theorem Specializes.mode_at (e : Specializes h v b) (i : Fin bs.length) (j : Indreln.Source.Functions bs i) :
    let m := ms.get (i.cast (congrArg Context.count e.layout.symm))
    ∃ l : Fin m.functions.length, l.val = j.val ∧ (m.functions.get l).1.val = Indreln.Source.functionName bs i j ∧
      Indreln.Source.SpecifiesMode (m.witness.map (·.val)) (m.functions.get l).2.val (b.mode i j) := by
  have key := e.roles_at i
  dsimp only; simp only [roles, Prod.mk.injEq] at key
  rw [← key.2.1, ← key.2.2.2]; exact ⟨j, rfl, rfl, (b.request i j).property⟩

theorem typed_iff : Typed t h v b sp ts ↔
    selected t ts = true ∧ Nonempty ((h.plan (sp := sp) (ts := ts)).Terms g s) ∧ Specializes h v b := by
  rw [Typed, Plan.judges_iff]

/-- No hypothesis about the fixed point or an implementation. -/
theorem Presents.least (ok : Presents u a e M) :
    IsLeast {Y | h.Closed u a.width a.types a.dictionaries Y}
      (Context.back e.layout a.types (b.block.denotes M (types a e))) :=
  Proofs.least ok

/-- The original public predicate, if interpreted, agrees with the
finite program at exactly the supplied dictionaries. -/
theorem Presents.public_eq {z : Store} {N : @Model D z.frag} {Q : Model (Qualified.fragment z)}
    (ok : Presents u a e M) (law : h.Means u N Q) :
    ∃ xs, h.header.Public s (Indreln.Source.memberNames ms) N Q a.types a.width xs ∧
      Indreln.relations (h.predicates a.width a.types (h.header.apply a.width a.types xs a.dictionaries)) =
        Context.back e.layout a.types (b.block.denotes M (types a e)) := by
  obtain ⟨xs, key, least⟩ := law a.width a.types
  exact ⟨xs, key, (least a.dictionaries).unique ok.least⟩

namespace Binding
variable {xs : (h.plan (sp := sp) (ts := ts)).Terms g s} {I : Inputs w.types}
  {A : Valuation w.types g} {a : Assignment h w.types} (f : Binding t xs I A a b)

include f in
theorem typed : Typed t h a.width b sp ts := typed_iff.mpr ⟨f.active, ⟨xs⟩, f.spec⟩

theorem means :
    Means (Plan.denote (fun i ν => (xs i ν).val) I A) a f.spec (f.program.carriers f.spec.generated)
      w.runtime f.program.runtime :=
  Proofs.program a f.spec _ f.program f.agrees

variable {z : World} (ext : Extension (w.install (f.program.package f.advertised)) z)

/-- Restrict the later table to this batch at this assignment. -/
theorem installed :
    Means (Plan.denote (fun i ν => (xs i ν).val) I A) a f.spec (f.program.carriers f.spec.generated)
      w.runtime (@Model.reduct w.types _ _ (Hom.right.comp ext.hom) (z.runtimeAt ext.types_eq)) := by
  exact (congrArg (Means _ a f.spec _ w.runtime) ((f.program.package f.advertised).agreement ext)).mpr f.means

/-- An imported operation and the value allowed by the finite rule
semantics coincide, including the order and multiplicity of list rows. -/
theorem read {client ns site path} (item : Item b) (ok : Use a item client ns site path) :
    let ty : Scheme := ⟨b.ps.length, item.type⟩
    let c := (Hom.right.comp ext.hom) ty (.extra f.spec.generated item)
    let δ := types a f.spec
    client = a ∧ ns.Resolves (components path) (s.key item.name) ∧ z.lookup (s.key item.name) = some ⟨ty, c⟩ ∧
      ∀ y, Meaning b (f.program.carriers f.spec.generated) w.runtime δ item y ↔
        y = z.runtimeAt ext.types_eq ty c δ := by
  obtain ⟨key, law⟩ := f.program.generated_at f.advertised ext f.spec.generated item
  exact ⟨ok.same, ok.resolves, key, fun _ => ⟨fun h => meaning_unique _ _ _ _ _ h (law _), fun eq => eq.symm ▸ law _⟩⟩

end Binding
end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid
