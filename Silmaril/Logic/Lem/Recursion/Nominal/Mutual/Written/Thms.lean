module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Check
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Written.Equations

/-! # Locality, existence and uniqueness on written right-hand sides -/

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
open Core Elaboration Reconstruction.Expression
variable {w : World} {P : Datatype.Adapter.Prepared} {t : Surface.Target} {s : Scope}
  {d : Surface.DeclNode} {X : Forms []} {I : TypeModel}
  {x : Layout P t s d} {b : x.Terms w.frag} {m : Option (MapSymbol w.frag)}
  {code : Handler X (Site.Code w.frag)} {ok : Condition X w.frag}
  (u : Certificate x b m code ok)

theorem Certificate.lowers (license : Licensed w s.visible code ok)
    (i : x.family.Id) (c : x.family.G.Tag i) :
    Lowers w s.visible [] (locals (x.rows.env i c)) (ctx (x.rows.env i c))
      (x.rows.rhs i c).val (x.family.out i) ((u.trees i c).emit code).erase :=
  (u.trees i c).lowers license (u.meets i c)

variable {M : @Model I w.frag} {δ : TyEnv 0} {meaning : Handler X (Site.Value δ)}
  (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
  (mapped : MapLaw (w := w) M m) (forms : Realizes (ps := []) M δ code ok meaning)
  (h : x.family.G.Realizes I)

include data lists mapped forms in
/-- This holds at every candidate table, also for calls with new parameter values. -/
theorem Certificate.evaluate (f : x.family.Table (I := I) δ) (i : x.family.Id) (c : x.family.G.Tag i)
    (xs : Inputs (I := I) δ x.family i c) (vs : x.family.Args (I := I) δ) :
    u.trees.rhs M δ meaning h f i c xs vs =
      (x.code b i c).eval δ M xs vs (fun j r => r.value δ Collect.standard f (xs j)) :=
  Proofs.evaluate data lists mapped forms u h f i c xs vs

include data lists mapped forms in
/-- Agreement on the structural children suffices even though the original
functions are in scope on the whole domain. -/
theorem Certificate.local_on (f g : x.family.Table (I := I) δ) (i : x.family.Id) (c : x.family.G.Tag i)
    (xs : Inputs (I := I) δ x.family i c) (vs : x.family.Args (I := I) δ)
    (children : ∀ k y, Child h Fin.elim0 δ ⟨k, y⟩ ⟨i, h.make Fin.elim0 δ i c xs⟩ → f k y = g k y) :
    u.trees.rhs M δ meaning h f i c xs vs = u.trees.rhs M δ meaning h g i c xs vs := by
  rw [u.evaluate data lists mapped forms h, u.evaluate data lists mapped forms h]
  exact (x.code b).local_on δ M h f g i c xs children vs

include data lists mapped forms in
theorem Certificate.equations_iff (f : x.family.Table (I := I) δ) :
    Equations u.trees M δ meaning h f ↔ f = (x.code b).run δ M h := by
  simp only [Equations, u.evaluate data lists mapped forms h]
  exact ⟨(x.code b).unique δ M h f, fun e => e.symm ▸ (x.code b).equations δ M h⟩

/-- The solution is exactly the tuple of public functions, also after
further linked files. The data and list laws come from the active world. -/
theorem Certificate.exported {v : World} {h : x.family.G.Realizes w.types}
    (e : Exports w.frame v.frame s (x.code b) h) (on : w.rules.isSome)
    (map : MapLaw (w := w) w.runtime m) (δ : TyEnv 0)
    {meaning : @Handler [] X (@Site.Value [] w.types δ)}
    (form : @Realizes [] X w.types w.frag w.runtime δ code ok meaning) (f : x.family.Table (I := w.types) δ) :
    Equations u.trees w.runtime δ meaning h f ↔ f = table δ (v.runtimeAt e.same) e.symbol := by
  erw [e.unique δ]
  exact u.equations_iff (w.dataLaw on) (w.listsLaw on) map form h f

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written
