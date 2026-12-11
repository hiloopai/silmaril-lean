module

public import Silmaril.Logic.Lem.Reconstruction.Language.Groups.Lowering
public import Silmaril.Logic.Lem.Indreln.Positive.Compile.Targets
import Silmaril.Proofs.Logic.Lem.Reconstruction.Language.Groups.Closure

/-! # Soundness of simultaneous installations -/

public section
namespace Silmaril.Logic.Lem.Reconstruction.Language.Groups
open Core Elaboration

variable {F : Fragment} {D : TypeModel} {g : Store} {s : Scope} {sp : Surface.Span} {ts : Surface.Targets}
  {M : @Model D F} {O : @Pattern.Observations D} {ops : PatternOps D}

/-- Exact projection exports describe a simultaneous match iff the
*actual* initializer hits at every specialization. -/
theorem Destructure.iff_hits {b} {h : Destructure g s ts b} {p : Pattern.Pat M h.type}
    {term : Pattern.Closed F h.type} {u : (h.plan (sp := sp)).Value (D := D)} {N : Model h.publish.frag}
    (pat : ∀ δ, Patterns.Implements (ops δ) h.pat.tree p)
    (init : ∀ δ, term.value M δ = u (0 : Fin 1) () δ (fun i => i.elim0))
    (eq : p.scope [] = h.bound) (saved : h.Published p term eq N) :
    h.Means ops N u ↔ Pattern.Linker.Hits p term :=
  Proofs.Destructure.iff_hits pat init eq saved

/-- At one width the target equations describe exactly the first
matching RHS at all type assignments, dictionaries and arguments.
The set of simultaneous solutions may be empty. -/
theorem Recursive.Decisions.targets_iff {bs} {h : Recursive g s bs} {v : h.header.Index}
    {R : Pattern.Resolver M h.params.length} (b : h.Decisions v R)
    (refs : Refs F (h.header.dicts v) (h.header.types v))
    {u : (h.plan (sp := sp) (ts := ts)).Value (D := D)}
    (law : b.Agrees ops u) (covers : h.Hits ops v) :
    Recursion.ClosedTargets (b.sides refs) M ↔
    ∀ δ ds, h.Equations ops u v δ (h.header.apply v δ (fun i => (refs i).value M δ) ds) ds :=
  Proofs.Recursive.targets b refs law covers

namespace Relations.Code
variable {ms : List Surface.Relation} {rs : List Surface.Rule} {h : Relations g s ms rs}
  {v : h.header.Index} {b : h.Code v F} {δ : TyEnv h.params.length}
  {u : (h.plan (sp := sp) (ts := ts)).Value (D := D)} (ok : b.Agrees M δ u)
include ok

theorem closed_iff (Y : Indreln.Relations D (h.sig v) δ) :
    Indreln.Positive.Closed M δ b.clauses Y ↔ h.Closed u v δ (b.dicts M δ) Y :=
  Proofs.Relations.closed ok Y

variable (mono : Monotone (Indreln.Positive.consequences M δ b.clauses))
include mono

theorem least :
    IsLeast {Z | h.Closed u v δ (b.dicts M δ) Z} (Indreln.Positive.denotes M δ b.clauses mono) := by
  simp only [← closed_iff ok]
  exact Indreln.Positive.isLeast _ _ _ mono

/-- Both readings recover the independently specified least predicate.
The prerequisite concerns the whole operator, including head arguments. -/
theorem targets (Y : Indreln.Relations D (h.sig v) δ)
    (source : IsLeast {Z | h.Closed u v δ (b.dicts M δ) Z} Y)
    (i : Fin ms.length) (V : HOL4.FromLem.Family.Vocabulary h.params.length) (stem : String) :
    let t := Indreln.Positive.Compile.declaration b.clauses i
    HOL4.FromLem.Family.read V t stem (Indreln.Compile.model M) δ = Indreln.characteristic Y i ∧
      ToIsabelle.value (ToIsabelle.encodeTable (Indreln.Compile.model M)) t δ =
        ToIsabelle.nativeEquiv D δ _ (Indreln.characteristic Y i) := by
  rw [source.unique (least ok mono)]
  exact ⟨Indreln.Positive.Compile.hol4_value M δ _ mono i V stem,
    Indreln.Positive.Compile.isabelle_value M δ _ mono i⟩

end Relations.Code

/-- The source witness tree can therefore use
`Indreln.Source.Adapter.Polymorphic.fixedTree` at every assignment. -/
theorem Relations.Requests.fixed {ms rs} {h : Relations g s ms rs} (req : h.Requests)
    (poly : h.params ≠ []) (witness : Indreln.Source.witnessNames ms ≠ []) :
    Indreln.Source.Adapter.NoModes ms ∧ Indreln.Source.Adapter.Polymorphic.Fixed (h.shape req.index req.children) := by
  cases req.profile with
  | mono eq => exact (poly eq).elim
  | checkers no ok => exact ⟨no, ok⟩
  | lists eq _ => exact (witness eq).elim

/-- Reuse a finite generator at exactly these original rules, modes
and public identities. Predicate equality alone cannot justify witnesses. -/
theorem Relations.Exports.of_interprets {ms rs} {h : Relations g s ms rs} (req : h.Requests)
    {names fresh} {w : World} (b : Indreln.Source.Linked (Indreln.Source.Adapter.environment s) w s ms rs)
    {Y : @Model w.types (Indreln.Source.Adapter.fragment b)}
    {N : @Model w.types (Relations.Exports.generated req names fresh).publish.frag}
    {u : (h.plan (sp := sp) (ts := ts)).Value (D := w.types)}
    (ok : req.Presents u b w.runtime) (laws : Indreln.Source.Adapter.Interprets b Y)
    (keys : ∀ item : Indreln.Source.Adapter.Item b,
      ∃ f : (Relations.Exports.generated req names fresh).publish.known (s.key item.name) ⟨b.ps.length, item.type⟩,
        N _ ⟨_, f⟩ = Y _ (.extra req.requested item)) :
    (Relations.Exports.generated req names fresh).Auxiliary u N := by
  obtain ⟨C, law⟩ := laws.2 req.requested
  refine ⟨w, b, w.runtime, C, ok, fun item => ?_⟩
  obtain ⟨f, eq⟩ := keys item
  exact ⟨f, by rw [eq]; exact law item⟩

theorem Rule.means_of_realized {v : Store} {t d p plan} (r : Rule t g s d p v plan)
    {A : @Model D g.frag} {B : Model v.frag} {X : Model (Qualified.fragment g)} {Y : Model (Qualified.fragment v)}
    {u : plan.Value (D := D)} (ok : r.Realized ops A B X Y u) : r.Means ops A B X Y u :=
  Proofs.realized r ok

end Silmaril.Logic.Lem.Reconstruction.Language.Groups
