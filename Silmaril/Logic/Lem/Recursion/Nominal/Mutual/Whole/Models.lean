module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Primitive
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Whole.Primitive

/-! # Unique primitive assignments for simultaneous nominal recursion -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
open Core Elaboration Reconstruction.Expression
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope}
    {d : Surface.DeclNode} {w : World} {X : Forms []} {I : TypeModel}
    {x : Layout P t s d} {b : x.Terms w.frag} {m : Option (Written.MapSymbol w.frag)}
    {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
    (u : Written.Certificate x b m code ok) (z : Heads (w := w) x.rows u.trees)

/-- Exact meaning of the new symbols on any old model realizing
the datatype and the imports used in the checked row trees. -/
theorem assignment_iff (M : @Model I w.frag) (H : ∀ δ, Handler X (@Site.Value [] I δ))
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
    (mapped : Written.MapLaw (w := w) M m) (forms : ∀ δ, Realizes (ps := []) M δ code ok (H δ))
    (h : x.family.G.Realizes I) (N : @Model I x.family.fragment) :
    assigns z M H h N ↔ N = assign (fun δ => (x.code b).run δ M h) :=
  Proofs.assignment_iff u z M H data lists mapped forms h N

/-- Every such admitted old interpretation has exactly one extension
in the sum signature with these source equations as import contract. -/
theorem extension (C : Development.Contract w.frag) (M : Interpretation w.frag) (old : M ∈ C.admitted)
    (H : (L : Interpretation w.frag) → x.family.G.Realizes L.types → ∀ δ, Handler X (@Site.Value [] L.types δ))
    (h : x.family.G.Realizes M.types)
    (data : @Model.reduct M.types _ _ w.data M.terms = @Data.model M.types)
    (lists : @Model.reduct M.types _ _ w.lists M.terms = @Lists.model M.types)
    (mapped : Written.MapLaw (w := w) M.terms m)
    (forms : ∀ δ, @Realizes [] X M.types _ M.terms δ code ok (H M h δ)) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (relation z H))).admitted, N.reduct Hom.left = M :=
  Proofs.extension u z C M old H h data lists mapped forms

namespace Group
variable {v : World} {f : Extension w v} {decl : Surface.Decl} {p : Publication}
    (g : Group P t f s decl p)

def hom : Hom g.layout.family.fragment v.frag := fun _ c => c.property ▸ g.exports.symbol c.val

/-- Restrict the actual successor runtime to the public symbols. This
also works when several steps implement one declaration. -/
def designated : @Model w.types g.layout.family.fragment :=
  @Model.reduct w.types _ _ g.hom (v.runtimeAt f.types_eq)

def Assigns (N : @Model w.types g.layout.family.fragment) : Prop :=
  ∀ δ, g.Equations δ (table δ N (slotSymbol g.layout.family))

theorem designated_eq : g.designated = assign g.published :=
  (assign_table g.designated).symm

theorem assignment_iff (N : @Model w.types g.layout.family.fragment) :
    g.Assigns N ↔ N = g.designated := by
  rw [g.designated_eq]
  exact Proofs.assignment _ (fun _ => forall_congr' fun δ => g.exact δ _) N

theorem installed_eq : g.designated = (g.layout.code g.terms).runtime g.realization := by
  rw [g.designated_eq]
  have eq : g.published = fun δ => (g.layout.code g.terms).run δ w.runtime g.realization := funext (g.exports.unique ·)
  rw [eq]; rfl

theorem consistent : ∃! N, g.Assigns N :=
  ⟨g.designated, (g.assignment_iff _).mpr rfl, fun N h => (g.assignment_iff N).mp h⟩

end Group

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole
