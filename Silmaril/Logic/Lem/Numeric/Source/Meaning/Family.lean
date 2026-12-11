module

public import Silmaril.Logic.Lem.Numeric.Source.Meaning.References
public import Silmaril.Logic.Lem.Numeric.Shallow.Qualified
public import Silmaril.Logic.Lem.Reconstruction.Expression.Thms

/-! # Intrinsic Lem RHSs over an entire constraint domain -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Meaning
open Reconstruction.Expression
open Core (TypeModel TyEnv)
open Elaboration (Frame World Namespace)

abbrev DomainForms (s : Signature) :=
  (ν : Assignment s.params.sizes.length) → Satisfies s.scheme.ranges ν → Forms s.params.types

/-- One physical source and one profile, with open meaning at every
admitted assignment. Empty domains cannot certify a source. -/
structure RHS (w : Frame) (ns : Namespace) (s : Signature) (ls : Locals s) (X : DomainForms s) where
  source : Surface.Expr
  inhabited : ∃ ν, Satisfies s.scheme.ranges ν
  tree : ∀ ν ok, Tree w.lookup ns s.params.types (profile ns s ν (references w ns s ν (X ν ok)))
    (names ls) (context ν ls) source.val (s.scheme.body.erase ν)

variable {w : Frame} {ns : Namespace} {s : Signature} {ls : Locals s} {X : DomainForms s}
  {T : TypeModel}

def RHS.atSize (u : RHS w ns s ls X) (ν : Assignment s.params.sizes.length) (ok : Satisfies s.scheme.ranges ν) :
    Located w.lookup ns s.params.types (profile ns s ν (references w ns s ν (X ν ok)))
      (names ls) (context ν ls) (s.scheme.body.erase ν) := ⟨u.source, u.tree ν ok⟩

/-- No proposed implementation or solved sample appears in this judgment. -/
def AdmittedTyping (w : Frame) (ns : Namespace) (s : Signature) (ls : Locals s)
    (X : DomainForms s) (e : Surface.Expr) : Prop :=
  (∃ ν, Satisfies s.scheme.ranges ν) ∧
    ∀ ν ok, Typed (registered w.lookup) ns s.params.types (profile ns s ν (references w ns s ν (X ν ok)))
      (names ls) (context ν ls) e.val (s.scheme.body.erase ν)

theorem RHS.typing (u : RHS w ns s ls X) : AdmittedTyping w ns s ls X u.source :=
  ⟨u.inhabited, fun ν ok => (u.tree ν ok).typing⟩

theorem admitted_iff_source {e} : AdmittedTyping w ns s ls X e ↔ ∃ u : RHS w ns s ls X, u.source = e := by
  constructor
  · exact fun h => ⟨⟨e, h.1, fun ν ok => Classical.choice ((h.2 ν ok).intrinsic fun _ _ p => p)⟩, rfl⟩
  · rintro ⟨u, rfl⟩; exact u.typing

abbrev Plain (w : Frame) (ns : Namespace) (s : Signature) :=
  RHS w ns s [] (fun _ _ => ordinary s.params.types)

noncomputable def plainValue (hd : w.types = Vector.types T) (u : Plain w ns s) : s.scheme.Values (Vector.types T) :=
  letI := Vector.types T
  fun ν ok δ => cast (congrArg HOL.Pointed.carrier (s.scheme.body.denote_erase ν δ))
    ((u.tree ν ok).denote (w.runtimeAt hd) δ (direct ok (values hd ok (fun _ => noForms)) δ)
      (env ν δ [] (fun i => i.elim0)))

open Adapter.Constrained (locals supply)
variable {v : World} {b : Adapter.Constrained.Scope v} {q : Adapter.Constrained.Signature}

abbrev Qualified (b : Adapter.Constrained.Scope v) (q : Adapter.Constrained.Signature) :=
  RHS v.frame b.visible q.plain (locals [] q.needs) (Methods b q.needs)

theorem qualifiedData (i : Adapter.Constrained.Site v) (hd : v.types = T) :
    @Core.Model.reduct T _ _ v.data (v.runtimeAt hd) = @Core.Data.model T := by
  cases hd; exact v.dataLaw (by simp [i.enabled])

noncomputable def qualifiedValue (hd : v.types = Vector.types T)
    (data : letI := Vector.types T; (v.runtimeAt hd).reduct v.data = Core.Data.model)
    (u : Qualified b q) : q.Values (Vector.types T) :=
  letI := Vector.types T
  fun ν ok δ ds =>
    let meaning := Methods.value (ds := q.needs) (ok := ok) (b := b) (v.runtimeAt hd) data
    let ρ := supply ν δ [] (fun i => i.elim0) q.needs ds
    cast (congrArg HOL.Pointed.carrier (q.plain.scheme.body.denote_erase ν δ))
      ((u.tree ν ok).denote (v.runtimeAt hd) δ (direct ok (values (w := v.frame) hd ok meaning) δ)
        (env ν δ _ ρ))

end Silmaril.Logic.Lem.Numeric.Source.Meaning
