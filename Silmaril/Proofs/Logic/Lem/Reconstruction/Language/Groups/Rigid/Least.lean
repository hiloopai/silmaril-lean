module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Rigid.Defs

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs

open Core Elaboration Indreln.Source.Adapter
variable {g : Store} {s : Scope} {ms bs : List Surface.Relation} {rs : List Surface.Rule}
  {sp : Surface.Span} {ts : Surface.Targets} {w : World} {D : TypeModel}
  {h : Relations g s ms rs} {b : Linked w s bs rs}
  {u : (h.plan (sp := sp) (ts := ts)).Value (D := D)} {a : Assignment h D}
  {e : Specializes h a.width b} {M : @Model D w.frag}

private def closed {k} {A : Context k} {δ : TyEnv A.params.length}
    (r : A.Rows D δ) (Y : A.Candidates D δ) : Prop :=
  ∀ j ρ, (r j Y ρ).1 → (r j Y ρ).2.holds Y

private theorem transfer {k} {A B : Context k} (eq : A = B) {δ : TyEnv A.params.length}
    {r : A.Rows D δ} {q : B.Rows D (Context.assign eq δ)} (same : ∀ j, HEq (r j) (q j))
    {Y : B.Candidates D (Context.assign eq δ)} (least : IsLeast {Z | closed q Z} Y) :
    IsLeast {Z | closed r Z} (Context.back eq δ Y) := by
  cases eq
  cases funext (fun j => eq_of_heq (same j))
  exact least

theorem least (ok : Presents u a e M) :
    IsLeast {Y | h.Closed u a.width a.types a.dictionaries Y}
      (Context.back e.layout a.types (b.block.denotes M (types a e))) := by
  refine transfer (r := original u a) (q := instances b M (types a e)) e.layout ok ?_
  have eq (Y) : closed (instances b M (types a e)) Y ↔ b.block.Closed M (types a e) Y := by
    simp only [closed, instances, Indreln.Block.Closed, Indreln.Source.Linked.block,
      List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff, Indreln.Rule.closed]
  simp only [eq]
  exact b.block.isLeast M _

variable (a : Assignment h w.types) (e : Specializes h a.width b)
  (u : (h.plan (sp := sp) (ts := ts)).Value (D := w.types)) (prog : Program b)

theorem program (ok : Presents u a e w.runtime) :
    Means u a e (prog.carriers e.generated) w.runtime prog.runtime := by
  refine ⟨ok, ?_, fun item => prog.generated_value _ item _⟩
  simp only [prog.predicate_value, Indreln.relations_characteristic]
  exact least ok

end Silmaril.Logic.Lem.Reconstruction.Language.Groups.Relations.Rigid.Proofs
