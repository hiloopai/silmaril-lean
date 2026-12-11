module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Thms
public import Silmaril.Logic.Lem.Reconstruction.Language.Emission

/-! # Constructing the group operands from issued source trees -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups
open Core Elaboration
variable {F : Fragment} {D : TypeModel} {g : Store} {s : Scope} {sp : Surface.Span} {ts : Surface.Targets}
  {w : World} {f : Symbols g w} {M : @Model D w.frag} {I : Inputs D}

abbrev CodeAt (F : Fragment) (c : Demand) := Term F c.ctx c.type

private theorem read_at.{u} {α β : Type} (e : α ≃ β) (A : β → Type u)
    (x : ∀ i, A (e i)) (i : α) : read e A x (e i) = x i := by
  unfold read
  exact eq_of_heq ((eqRec_heq _ _).trans (by rw [e.symm_apply_apply]))

private theorem read_eval {α β : Type} (e : α ≃ β) (site : β → Demand)
    (code : ∀ i, CodeAt F (site (e i))) (val : ∀ i, (site (e i)).Value (D := D)) (N : Model F)
    (ok : ∀ i δ, (code i).eval N δ = val i δ) (j : β) (δ) :
    (read e (fun x => CodeAt F (site x)) code j).eval N δ =
      read e (fun x => (site x).Value (D := D)) val j δ := by
  obtain ⟨i, rfl⟩ := e.surjective j
  rw [read_at, read_at, ok]

namespace Relations
variable {ms : List Surface.Relation} {rs : List Surface.Rule} (h : Relations g s ms rs)
  {xs : (h.plan (sp := sp) (ts := ts)).Terms g s} (b : Plan.Emissions xs f)
  (v : h.header.Index) (ds : ∀ i, Term w.frag Fin.elim0 ((h.header.dicts v).ctx i))

noncomputable def emit : h.Code v w.frag :=
  ⟨ds, read (locate sp ts ms rs) (fun x => CodeAt w.frag (h.site x v)) (fun i => (b i v).code)⟩

theorem emit_agrees (ok : ∀ i, (b i v).Realized I M) (δ : TyEnv h.params.length) :
    (h.emit b v ds).Agrees M δ (Plan.denote (fun i ν => (xs i ν).val) I (f.read M)) :=
  fun x => read_eval (locate sp ts ms rs) (h.site · v) _ _ M (fun i η => (b i v).eval (ok i) η) x δ

/-- A certified search or checker program fixes all generated values,
including in later importing worlds. The outgoing symbol map and the
program must both resolve the same advertised source keys. -/
theorem Exports.of_program {h : Relations g s ms rs} (req : h.Requests) {names fresh}
    {b : Indreln.Source.Linked (Indreln.Source.Adapter.environment s) w s ms rs}
    (prog : Indreln.Source.Adapter.Program b) (adm : Indreln.Source.Adapter.Advertised b)
    {z : World} (ext : Extension (w.install (prog.package adm)) z)
    (out : Symbols (Exports.generated req names fresh).publish z)
    {u : (h.plan (sp := sp) (ts := ts)).Value (D := w.types)} (ok : req.Presents u b w.runtime)
    (keys : ∀ item : Indreln.Source.Adapter.Item b,
      (Exports.generated req names fresh).publish.known (s.key item.name) ⟨b.ps.length, item.type⟩) :
    (Exports.generated req names fresh).Auxiliary u (out.read (z.runtimeAt ext.types_eq)).plain := by
  apply Exports.of_interprets req b ok (prog.preserved adm ext)
  intro item
  have key := out.found (Store.symbol ⟨s.key item.name, keys item⟩)
  have same := Option.some.inj (key.symm.trans (prog.generated_at adm ext req.requested item).1)
  exact ⟨keys item, congrArg (z.runtimeAt ext.types_eq _) (eq_of_heq (Sigma.mk.inj same).2)⟩

end Relations

namespace Recursive
variable {bs : List Binding} (h : Recursive g s bs)
  {xs : (h.plan (sp := sp) (ts := ts)).Terms g s} (b : Plan.Emissions xs f)
  (v : h.header.Index) {O : @Pattern.Observations D} (R : Pattern.Resolver M h.params.length)
  (L : Pattern.Includes M Lists.model)
  (A : ∀ i, Pattern.Source.Arms (ps := h.params) R (h.rows.outer h.header v)
    (Pattern.Expression.packed (h.inputs v i)) (h.rows.arms i))
  (laws : ∀ δ i, (h.patterns v i).Implements (I.ops δ).patterns (A i))

def child (i j) : ((h.patterns v i).sites (h.result v i) j).Code w.frag :=
  read (h.rows.locate (ts := ts)) (fun x => CodeAt w.frag (h.site x v)) (fun k => (b k v).code) ⟨i, j⟩

/-- The primitive pattern laws identify the exact ordinal and type
of each source local with those of the compiler's own arms. -/
def emit : h.Decisions v R where
  lists := L
  arms := A
  child i := (Patterns.Arms.sites_eq (laws (fun _ => ⟨Unit, ()⟩) i) (h.result v i)) ▸ h.child b v i

private theorem eval_cast {n ps} {q r : Fin n → Expression.Site ps} (eq : q = r)
    (x : ∀ i, (q i).Code F) (N : @Model D F) (δ : TyEnv ps.length) :
    HEq (fun i => ((eq ▸ x : ∀ j, (r j).Code F) i).eval N δ) (fun i => (x i).eval N δ) := by cases eq; rfl

theorem emit_agrees (ok : ∀ i, (b i v).Realized I M) :
    (h.emit b v R L A laws).Agrees (fun δ => (I.ops δ).patterns)
      (Plan.denote (fun i ν => (xs i ν).val) I (f.read M)) := by
  intro δ i
  refine ⟨laws δ i, (eval_cast (Patterns.Arms.sites_eq (laws δ i) _) (h.child b v i) M δ).trans ?_⟩
  exact heq_of_eq (funext fun j => read_eval (h.rows.locate (ts := ts)) (h.site · v) _ _ M
    (fun k η => (b k v).eval (ok k) η) ⟨i, j⟩ δ)

end Recursive
end Silmaril.Logic.Lem.Reconstruction.Language.Groups
