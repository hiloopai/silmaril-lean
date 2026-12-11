module

public import Silmaril.Logic.Lem.Directives.Family.Indexed.Named.Defs
public import Silmaril.Logic.Lem.Directives.Family.Priority.Thms

/-! # First-match and target laws for one specialization of the winning family -/

public section
namespace Silmaril.Logic.Lem.Directives.Family.Indexed.Winner
open Core Elaboration Pattern
open CrossTarget.Scheduled (sites)

variable {ns names ty pats t z i hist} {c : Priority.Column ns names ty pats}
    (a : Winner (z := z) c t i hist)

theorem newest :
    ∃ newer older, hist.reverse = newer ++ a.site :: older ∧
      ∀ b ∈ newer, Priority.status c t b = .other ∨ Priority.status c t b = .incomplete :=
  ((Priority.latest_iff c t hist a.site).mp a.first).2

theorem origin {reg w fs} (b : Build t reg w fs) {cut} (win : Winner c t cut (sites b.files)) :
    InSources fs win.site.scope.path win.site.decl.val ∧ active t win.site.decl.val :=
  scheduled b (List.mem_reverse.mp (List.mem_of_find?_eq_some win.first))

theorem requested (r : Priority.Request) (h : r ∈ c.requests) :
    ∃ j, (a.registered.members j).key = r.key ∧ (a.registered.members j).args.length = r.arity := by
  obtain ⟨j, eq⟩ := List.mem_ofFn.mp (a.members (List.mem_map.mpr ⟨_, h, rfl⟩))
  exact ⟨j, congrArg Prod.fst eq, congrArg Prod.snd eq⟩

namespace Use
variable {m : Nat} {l : Locals m} {query : Priority.Column ns (l.map Prod.fst) ty pats}
    {a : Winner (z := z) query t i hist} {ν σ} (u : Use a ν σ)
    {D : TypeModel} {O : @Observations D} {M : Model z.frag} (δ : TyEnv m) (ρ : Env δ l.ctx)

private theorem eval_cast {x y : Ty m} (h : x = y) (t : Term z.frag l.ctx x) :
    (h ▸ t).eval M δ ρ = cast (congrArg (Val δ) h) (t.eval M δ ρ) := by cases h; rfl

/-- The emitted constructor applies the very dictionaries that determine
the independent source injection. No uniformity in those values is assumed. -/
theorem eval_ctor (data : M.reduct z.data = Data.model) (p : (a.layout ν σ).Payload (D := D) δ) :
    Curried.uncurry δ _ _ ((u.ctor p.1).eval M δ ρ) p.2 = u.make M δ ρ p := by
  unfold ctor make
  erw [eval_cast, Classes.Reconstruction.Arguments.eval _ data]

/-- A closed pattern view may be reused only if its introduction
operation agrees with the actual open dictionary application. -/
@[expose] def Represents (j : Fin a.registered.paths.length) :
    Pattern.Constructor M (a.layout ν σ).carrier → Prop
  | .constant v => (a.layout ν σ).count j = 0 ∧
      ∀ δ ρ xs, v.value.value M δ = u.make M δ ρ ⟨j, xs⟩
  | .applied k ty build _ => (a.layout ν σ).count j = k + 1 ∧
      ∃ e : Datatype.Payload.type ((a.layout ν σ).fields j) = ty,
        ∀ δ ρ xs, build.value M δ (e ▸ Datatype.Payload.encode δ _ xs) = u.make M δ ρ ⟨j, xs⟩

/-- Pin each located occurrence to the member at its canonical key.
A shadowing binder or an inverse for a different operation cannot stand in. -/
@[expose] def Resolves (R : Pattern.Resolver M m) : Prop :=
  ∀ req ∈ query.requests, ∃ j h v, (a.registered.members j).key = req.key ∧
    R.head? req.path = some h ∧ h.arity = req.arity ∧ v.arity = req.arity ∧
    h.instantiate (a.layout ν σ).carrier = some v ∧ u.Represents j v

variable {r : Ty m}
    {bs : ∀ j, Term z.frag l.ctx ((a.layout ν σ).branch r j)}
    {alt : Layout.Default a.registered.exhaustive (Term z.frag l.ctx r)}
    {cs : List (Clause M l (a.layout ν σ).carrier r)}

/-- A single assignment suffices to justify this split. Exhaustiveness
is an obligation on the actual injection. Rows are in source order,
callbacks in declaration order. Neither premise mentions compiled code. -/
theorem first_iff (sep : (a.layout ν σ).Separates δ (u.make M δ ρ))
    (order : (a.layout ν σ).RowsAt δ ρ (u.make M δ ρ)
      (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) cs)
    (x : Val δ (a.layout ν σ).carrier) (y : Val δ r) :
    (a.layout ν σ).Result δ (u.make M δ ρ) x
      (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) y ↔ ∃ j, First δ ρ x cs j y :=
  Priority.rows_iff (a.layout ν σ) order sep x y

theorem covers (sep : ∀ δ ρ, (a.layout ν σ).Separates δ (u.make M δ ρ))
    (order : ∀ δ ρ, (a.layout ν σ).RowsAt δ ρ (u.make M δ ρ)
      (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) cs) : Covers cs := by
  intro δ ρ x
  obtain ⟨y, hy, _⟩ := (a.layout ν σ).unique_result δ _ (sep δ ρ) x _ _
  exact ((u.first_iff δ ρ (sep δ ρ) (order δ ρ) x y).mp hy).imp fun _ h => ⟨y, h⟩

variable (ops : Includes M Data.model) (x : Term z.frag l.ctx (a.layout ν σ).carrier)
    (fallback : Term z.frag l.ctx r)

theorem compile_iff (sep : (a.layout ν σ).Separates δ (u.make M δ ρ))
    (order : (a.layout ν σ).RowsAt δ ρ (u.make M δ ρ)
      (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) cs) (y : Val δ r) :
    (Pattern.compile ops x fallback cs).value.eval M δ ρ = y ↔
      (a.layout ν σ).Result δ (u.make M δ ρ) (x.eval M δ ρ)
        (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) y := by
  obtain ⟨v, hv, unique⟩ := (a.layout ν σ).unique_result δ _ sep (x.eval M δ ρ) _ _
  obtain ⟨_, hit⟩ := (u.first_iff δ ρ sep order _ v).mp hv
  exact (Pattern.compile_hit ops δ ρ x fallback hit).2.symm ▸ ⟨fun e => e ▸ hv, fun h => (unique _ h).symm⟩

universe U V
open Silmaril.Inst (Comorphism)
variable {B : Silmaril.Inst.Institution.{U, V, 0, 0, 1}} {c : Comorphism Core.institution B}

/-- The full equation ranges over every environment of this instance,
including dictionary locals. No other numeric instance needs a split law. -/
theorem target_iff (E : Development.Target.EquationCompiler c) (X : B.Mod (c.sig z.frag))
    (table : c.mod _ X = ⟨D, M⟩)
    (sep : ∀ δ ρ, (a.layout ν σ).Separates δ (u.make M δ ρ))
    (order : ∀ δ ρ, (a.layout ν σ).RowsAt δ ρ (u.make M δ ρ)
      (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) cs)
    (candidate : Term z.frag l.ctx r) :
    (B.I.obj (c.sig z.frag)).Sat X (E.emit (Pattern.compile ops x fallback cs).value candidate) ↔
      ∀ δ ρ, (a.layout ν σ).Result δ (u.make M δ ρ) (x.eval M δ ρ)
        (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) (candidate.eval M δ ρ) := by
  rw [E.sat, table, Lem.ToHOL.equation_holds_iff]
  exact forall_congr' fun δ => forall_congr' fun ρ => u.compile_iff δ ρ ops x fallback (sep δ ρ) (order δ ρ) _

namespace Named
variable {u} (e : u.Named r) (data : M.reduct z.data = Data.model)

include data in
theorem eval_term : e.term.eval M δ ρ = e.meaning M δ ρ := by
  unfold term meaning
  erw [eval_cast, Classes.Reconstruction.Arguments.eval _ data]

include data in
/-- Only the hit and miss equations and separation at this assignment
are needed, even for a result with its own dictionary requirements. -/
theorem case_iff (law : e.Realizes M δ ρ) (y : Val δ r) :
    (e.call x bs alt).eval M δ ρ = y ↔
      (a.layout ν σ).Result δ (u.make M δ ρ) (x.eval M δ ρ)
        (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) y := by
  erw [call, Layout.eval_openCall, eval_term _ _ _ data]
  exact (((a.layout ν σ).computes_iff δ _ law.1 _).mp law.2 ..).symm

include data in
theorem first_iff (law : e.Realizes M δ ρ)
    (order : (a.layout ν σ).RowsAt δ ρ (u.make M δ ρ)
      (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) cs) (y : Val δ r) :
    (e.call x bs alt).eval M δ ρ = y ↔ ∃ j, First δ ρ (x.eval M δ ρ) cs j y :=
  (e.case_iff δ ρ x data law y).trans (u.first_iff δ ρ law.1 order _ y)

include data in
theorem compile_eq (law : e.Realizes M δ ρ)
    (order : (a.layout ν σ).RowsAt δ ρ (u.make M δ ρ)
      (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) cs) :
    (Pattern.compile ops x fallback cs).value.eval M δ ρ = (e.call x bs alt).eval M δ ρ :=
  (u.compile_iff δ ρ ops x fallback law.1 order _).mpr ((e.case_iff δ ρ x data law _).mp rfl)

include data in
/-- The decision tree and the winning case call satisfy the emitted
equation also in a larger signature with the same model at the use. -/
theorem agree_after {G : Fragment} (f : Hom z.frag G)
    (E : Development.Target.EquationCompiler c) (X : B.Mod (c.sig G))
    (table : (c.mod G X).reduct f = ⟨D, M⟩)
    (law : ∀ δ ρ, e.Realizes M δ ρ)
    (order : ∀ δ ρ, (a.layout ν σ).RowsAt δ ρ (u.make M δ ρ)
      (fun j => (bs j).eval M δ ρ) (fun h => (alt h).eval M δ ρ) cs) :
    (B.I.obj (c.sig G)).Sat X (E.emit ((Pattern.compile ops x fallback cs).value.map f)
      ((e.call x bs alt).map f)) := by
  rw [E.sat, Lem.ToHOL.equation_map]
  refine (Lem.ToHOL.family.plain.sat_map f _ _).mpr (show Lem.ToHOL.family.holds ((c.mod G X).reduct f) _ from table.symm ▸ ?_)
  exact (Lem.ToHOL.equation_holds_iff _ _ _).mpr fun δ ρ => e.compile_eq δ ρ ops x fallback data (law δ ρ) (order δ ρ)

end Named

end Use

/-- Supply the resolver (including any certified constructor inverses)
and the exact recursive judgments under the original pattern binders.
No notation or pattern interpretation is installed by registration. -/
@[expose] def Use.step {ps : List String} {l : Locals ps.length}
    {src : Surface.Expr} {rows : Pattern.Expression.Rows}
    {col : Priority.Column ns (l.map Prod.fst) ty (rows.map Prod.fst)}
    {win : Winner (z := z) col t i hist} {ν σ} (u : Use win ν σ)
    {obs : @Observations z.types}
    (R : letI := z.types; {base : Pattern.Resolver z.runtime ps.length // u.Resolves base})
    {r : Ty ps.length} (x : Term z.frag l.ctx (win.layout ν σ).carrier) (fallback : Term z.frag l.ctx r)
    {cs : letI := z.types; List (Clause z.runtime l (win.layout ν σ).carrier r)}
    (align : Pattern.Linker.Aligned R.val rows cs) (arity : TupleArity.Consistent rows.arities)
    (children : ∀ c ∈ Pattern.Linker.child l src x :: Pattern.Linker.bodies rows cs, Pattern.Linker.Justified z ns c)
    {bs : ∀ j, Term z.frag l.ctx ((win.layout ν σ).branch r j)}
    {alt : Layout.Default win.registered.exhaustive (Term z.frag l.ctx r)}
    (sep : letI := z.types; ∀ δ ρ, (win.layout ν σ).Separates δ (u.make z.runtime δ ρ))
    (order : letI := z.types; ∀ δ ρ, (win.layout ν σ).RowsAt δ ρ (u.make z.runtime δ ρ)
      (fun j => (bs j).eval z.runtime δ ρ) (fun h => (alt h).eval z.runtime δ ρ) cs) :
    Pattern.Linker.ResultStep R.val ns l (.cases (some src) rows) :=
  letI := z.types
  let coverage := u.covers sep order
  ⟨r, (Pattern.compile R.val.data x fallback cs).value, _, .input x cs _ (.cases src rows) align coverage
    (fun δ ρ => coverage.total R.val.data δ ρ x fallback) arity, children⟩

/-- Emit the named call at these located rows only, using the same
constructor inverses and scoped children as the decision tree. -/
@[expose] def Use.Named.step {ps : List String} {l : Locals ps.length}
    {src : Surface.Expr} {rows : Pattern.Expression.Rows}
    {col : Priority.Column ns (l.map Prod.fst) ty (rows.map Prod.fst)}
    {win : Winner (z := z) col t i hist} {ν σ} {u : Use win ν σ}
    {r : Ty ps.length} (e : u.Named r)
    {obs : @Observations z.types}
    (R : letI := z.types; {base : Pattern.Resolver z.runtime ps.length // u.Resolves base})
    (x : Term z.frag l.ctx (win.layout ν σ).carrier)
    {cs : letI := z.types; List (Clause z.runtime l (win.layout ν σ).carrier r)}
    (align : Pattern.Linker.Aligned R.val rows cs) (arity : TupleArity.Consistent rows.arities)
    (children : ∀ c ∈ Pattern.Linker.child l src x :: Pattern.Linker.bodies rows cs, Pattern.Linker.Justified z ns c)
    {bs : ∀ j, Term z.frag l.ctx ((win.layout ν σ).branch r j)}
    {alt : Layout.Default win.registered.exhaustive (Term z.frag l.ctx r)}
    (data : letI := z.types; z.runtime.reduct z.data = Data.model)
    (law : letI := z.types; ∀ δ ρ, e.Realizes z.runtime δ ρ)
    (order : letI := z.types; ∀ δ ρ, (win.layout ν σ).RowsAt δ ρ (u.make z.runtime δ ρ)
      (fun j => (bs j).eval z.runtime δ ρ) (fun h => (alt h).eval z.runtime δ ρ) cs) :
    Pattern.Linker.ResultStep R.val ns l (.cases (some src) rows) :=
  letI := z.types
  ⟨r, e.call x bs alt, _, .input x cs _ (.cases src rows) align (u.covers (fun δ ρ => (law δ ρ).1) order)
    (fun δ ρ => (e.first_iff δ ρ x data (law δ ρ) (order δ ρ) _).mp rfl) arity, children⟩

end Silmaril.Logic.Lem.Directives.Family.Indexed.Winner
