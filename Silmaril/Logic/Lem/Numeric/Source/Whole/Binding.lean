module

public import Silmaril.Logic.Lem.Numeric.Source.Whole.Operand
public import Silmaril.Logic.Lem.Numeric.Source.Whole.Dictionaries
public import Silmaril.Logic.Lem.Numeric.Source.Meaning.Public

/-! # Lexical numeric profiles and equations for the chosen operand trees -/

@[expose] public section
namespace Silmaril.Logic.Lem.Numeric.Source.Whole
open Elaboration (Frame World Key Scope)
variable {T : Core.TypeModel} {s : Scope} {k : Key} {v w : Frame}
  {x : String} {rhs : Surface.Expr} {b : Surface.Binding Surface.Expr} {sig : Signature}

/-- The actual newly installed symbol at every size, including
assignments that the erased result alone cannot distinguish. -/
structure Export (T : Core.TypeModel) (v : Frame) (k : Key) (sig : Signature) where
  types : v.types = Vector.types T
  hom : Core.Hom sig.scheme.fragment v.frag
  found : v.familyAt k = some ⟨_, _, sig.scheme, hom⟩

def Export.value (z : Export T v k sig) (N : @Core.Model v.types v.frag) : sig.scheme.Values (Vector.types T) :=
  letI := Vector.types T
  let m : @Core.Model (Vector.types T) v.frag := z.types ▸ N
  sig.scheme.valuesEquiv _ (m.reduct z.hom)

/-- These three source rules contain no proposed body or expected
answer. Qualified profiles retain the original class inventory. -/
inductive Binding (T : Core.TypeModel) (s : Scope) (x : String) (b : Surface.Binding Surface.Expr)
    (rhs : Surface.Expr) (v : Frame) : Frame → Type 1 where
  | plain {w : Frame} (sig : Signature) (hd : w.types = Vector.types T)
      (inh : Populated sig) (out : Export T v (s.key x) sig)
      (u : Operand s.visible sig [] b.body.val rhs.val) :
      Adapter.agreesWithSpec s x sig → Adapter.Profile rhs sig (s.familySpecs.lookup x) →
      (s.familySpecs.lookup x = none → (Adapter.freeParams rhs).sizes ≠ []) → Binding T s x b rhs v w
  | forward {w : Frame} (sig : Signature) (hd : w.types = Vector.types T)
      (inh : Populated sig) (out : Export T v (s.key x) sig)
      (ref : Adapter.Forward w s.visible rhs.val sig) (u : Prefix ref (parameters b) b.body.val) :
      Adapter.agreesWithSpec s x sig → s.familySpecs.lookup x = none → Binding T s x b rhs v w
  | qualified {w : World} (i : Adapter.Constrained.Site w) (q : Adapter.Constrained.Signature)
      (c : Adapter.Constrained.Scope w) (hd : w.types = Vector.types T)
      (inh : Populated q.plain) (out : Export T v (s.key x) q.lower)
      (u : Operand c.visible q.plain (Adapter.Constrained.locals [] q.needs) b.body.val rhs.val) :
      (∃ ns ty, s.familySpecs.lookup x = some (ns, ty) ∧ q.Specifies ns (i.lookup ns) ty) →
      (i.table.lookup (s.key x) = some q ∨ i.table.lookup (s.key x) = none ∧ q.needs = []) →
      s.pendingFamilies.lookup x = some q.lower →
      (c.visible = s.visible ∧ c.ctx = (i.inventory s.visible).context ∧ c.table = i.table) →
      Binding T s x b rhs v w.frame

namespace Binding
variable (g : Binding T s x b rhs v w)

def signature : {w : Frame} → Binding T s x b rhs v w → Signature
  | _, .plain sig .. | _, .forward sig .. => sig
  | _, .qualified _ q .. => q.lower

def family : {w : Frame} → Binding T s x b rhs v w → Reconstruction.Whole.Family
  | w, .plain sig _ h _ u .. => u.family w h (bare sig)
  | _, .forward _ _ h _ _ u .. => u.family h
  | _, .qualified (w := w) _ q c _ h _ u .. => u.family w.frame h (Meaning.Methods c q.needs)

abbrev Forest (g : Binding T s x b rhs v w) := Trees w s.visible b.body.val g.family

def output : {w : Frame} → (g : Binding T s x b rhs v w) → Export T v (s.key x) g.signature
  | _, .plain _ _ _ z .. | _, .forward _ _ _ z .. | _, .qualified _ _ _ _ _ z .. => z

/-- A native function from the chosen source trees. Its lexical
globals, family symbols and dictionaries use the incoming model. -/
noncomputable def value : {w : Frame} → (g : Binding T s x b rhs v w) → g.Forest →
    @Core.Model w.types w.frag → g.signature.scheme.Values (Vector.types T)
  | _, .plain _ hd _ _ u .., ys, M => u.plain hd M ys
  | _, .forward _ hd _ _ _ u .., ys, M => u.value hd M ys
  | _, .qualified (w := w) _ q c hd h _ u _ _ _ ctx, ys, M =>
    (q.dictionaryEquiv (Vector.types T)).symm (u.qualified hd M
      (Eq.ndrec (motive := fun ns => Trees w.frame ns b.body.val (u.family w.frame h (Meaning.Methods c q.needs)))
        ys ctx.1.symm))

/-- Compare whole functions, including every type-correct dictionary. -/
def Computes (ys : g.Forest) (M : @Core.Model w.types w.frag) (N : @Core.Model v.types v.frag) : Prop :=
  g.output.value N = g.value ys M

abbrev Matches (ys : g.Forest) := g.Computes ys w.runtime v.runtime

include g in
theorem types : w.types = Vector.types T := by cases g <;> assumption

theorem domain : g.family.Index = {ν // Satisfies g.signature.scheme.ranges ν} := by
  cases g <;> rfl

theorem populated : Populated g.signature := by cases g <;> assumption

theorem agrees : Adapter.agreesWithSpec s x g.signature := by
  cases g <;> try assumption
  rename_i declared _ pending _
  obtain ⟨_, _, eq, _⟩ := declared; simpa [Adapter.agreesWithSpec, eq, signature] using pending

end Binding
end Silmaril.Logic.Lem.Numeric.Source.Whole
