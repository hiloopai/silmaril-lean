module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Primitive

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Proofs
open Core Elaboration Reconstruction.Expression
variable {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope}
    {d : Surface.DeclNode} {w : World} {X : Forms []} {I : TypeModel}
    {x : Layout P t s d} {b : x.Terms w.frag} {m : Option (Written.MapSymbol w.frag)}
    {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
    (u : Written.Certificate x b m code ok) (z : Heads (w := w) x.rows u.trees)

theorem assignment {a : Family} {law : @Model I a.fragment → Prop}
    (T : ∀ δ, a.Table (I := I) δ)
    (eq : ∀ N, law N ↔ ∀ δ, table δ N (slotSymbol a) = T δ) :
    ∀ N, law N ↔ N = assign T := by
  intro N
  rw [eq]
  exact ⟨fun hits => (assign_table N).symm.trans (congrArg assign (funext hits)),
    fun same δ => same ▸ table_assign T δ⟩

theorem assignment_iff (M : @Model I w.frag) (H : ∀ δ, Handler X (@Site.Value [] I δ))
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
    (mapped : Written.MapLaw (w := w) M m) (forms : ∀ δ, Realizes (ps := []) M δ code ok (H δ))
    (h : x.family.G.Realizes I) (N : @Model I x.family.fragment) :
    assigns z M H h N ↔ N = assign (fun δ => (x.code b).run δ M h) := by
  refine assignment _ (fun K => ?_) N
  unfold assigns
  exact forall_congr' fun δ => (satisfies_iff ..).trans (u.equations_iff data lists mapped (forms δ) h _)

theorem extension (C : Development.Contract w.frag) (M : Interpretation w.frag) (old : M ∈ C.admitted)
    (H : (L : Interpretation w.frag) → x.family.G.Realizes L.types → ∀ δ, Handler X (@Site.Value [] L.types δ))
    (h : x.family.G.Realizes M.types)
    (data : @Model.reduct M.types _ _ w.data M.terms = @Data.model M.types)
    (lists : @Model.reduct M.types _ _ w.lists M.terms = @Lists.model M.types)
    (mapped : Written.MapLaw (w := w) M.terms m)
    (forms : ∀ δ, @Realizes [] X M.types _ M.terms δ code ok (H M h δ)) :
    ∃! N ∈ (C.extend Hom.left (Development.primitives (relation z H))).admitted, N.reduct Hom.left = M := by
  apply Development.primitives_unique C _ M old
  have eq := assignment_iff u z M.terms (H M h) data lists mapped forms h
  exact ⟨_, ⟨h, (eq _).mpr rfl⟩, fun L ⟨_, spec⟩ => (eq L).mp spec⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Whole.Proofs
