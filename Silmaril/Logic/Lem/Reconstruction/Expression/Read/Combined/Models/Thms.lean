module

public import Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Defs
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Operations
import Silmaril.Proofs.Logic.Lem.Reconstruction.Expression.Read.Combined.Models.Runtime

/-! # Independent source values at the preceding interpretation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models
open Core Elaboration
variable {ps : List String} {D : TypeModel} {F : Fragment} {M R : Model F} {X : Forms ps}
  {c : Handler X (Site.Code F)} {ok : Condition X F}
  {q : Site ps} {n : Nat} {qs : Fin n → Site ps} {op : X q qs} {xs : ∀ i, (qs i).Code F}

/-- The identity renaming suffices when inputs on this step are unchanged. -/
theorem fixed (root : slots M R (c op xs)) (children : ∀ i, slots M R (xs i)) (h : ok op xs) :
    recheck R M c ok op xs := Proofs.fixed root children h

section
open Pattern Pattern.Source Pattern.Linker
variable {w : World} {obs : @Observations w.types} {V : @Resolver w.types obs _ w.runtime ps.length}
    {L : @Includes w.types _ _ w.runtime (@Lists.model w.types)}
    {ls : List String} {Γ : Ctx ps.length ls.length} {l : Locals ps.length} {a b : Ty ps.length}
    {bind rhs src rows} {s : SameScope l ls Γ} {head : Input V (.letIn bind rhs) src rows}
    {arms : Arms V l a rows} {M : @Model w.types w.frag}

theorem let_hits {xs : ∀ i, Site.Code w.frag (Fin.cons (α := fun _ => Site ps) (atScope l src a) (arms.sites b) i)}
    (ok : recheck w.runtime M (Guard.code V L) strict (.input s head arms) xs) :
    letI := w.types
    ∀ δ ρ, arms.Hits δ ρ ((xs 0).eval M δ (toScope (scope _).property δ ρ)) := Proofs.let_hits ok
end

variable {t : Surface.Target} (p : Standard.Prepared t) {r : Rules} (inc : Component p.rules r p.types)
  (s : Mixed.WorldAt r p.types) (ns : Namespace) (h : s.world.types = D) (M : @Model D s.world.frag)

theorem runtime_laws (op : Under.forms p inc s ps ns q qs) (xs : ∀ i, (qs i).Code s.world.frag)
    (ok : Under.ready p inc s ps ns op xs) : laws p inc s ns h (s.world.runtimeAt h) op xs :=
  Proofs.runtime p inc s ns h op xs ok

theorem meaning_runtime (δ : TyEnv ps.length) :
    @meaning ps p.types t p r inc s ns s.types_eq (Under.runtime p s) δ = @Under.meaning t ps p r inc s ns δ :=
  Proofs.meaning_runtime p inc s ns δ

theorem realizes (data : M.reduct s.world.data = Data.model) (δ : TyEnv ps.length) :
    Realizes M δ (Under.code p inc s ps ns) (laws p inc s ns h M) (meaning p inc s ns h M δ) :=
  Proofs.realizes p inc s ns h M data δ

/-- For clients requiring laws on the entire ready profile, including
qualifiedMeaningWith. A single tree can require much less. -/
theorem realizes_ready (data : M.reduct s.world.data = Data.model) (δ : TyEnv ps.length)
    (ops : ∀ {q n} {qs : Fin n → Site ps} (tag : Under.forms p inc s ps ns q qs) xs,
      Under.ready p inc s ps ns tag xs → laws p inc s ns h M tag xs) :
    Realizes M δ (Under.code p inc s ps ns) (Under.ready p inc s ps ns) (meaning p inc s ns h M δ) :=
  fun tag xs ok => realizes p inc s ns h M data δ tag xs (ops tag xs ok)

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Models

namespace Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
open Core Elaboration
variable {t : Surface.Target} (p : Standard.Prepared t) (w : World) (ns : Namespace) (ps : List String)
    {D : TypeModel} (h : w.types = D) (M : @Model D w.frag)

noncomputable def meaningAt (δ : TyEnv ps.length) : Handler (Form p w ns ps) (@Site.Value ps D δ) :=
  fun op => Models.meaning p op.part ⟨w, op.rules_eq, op.types_eq⟩ ns h M δ op.tag

def laws : Condition (Form p w ns ps) w.frag :=
  fun op => Models.laws p op.part ⟨w, op.rules_eq, op.types_eq⟩ ns h M op.tag

theorem runtime_laws {q n} {qs : Fin n → Site ps} (op : Form p w ns ps q qs) (xs : ∀ i, (qs i).Code w.frag)
    (ok : ready p w ns ps op xs) : laws p w ns ps h (w.runtimeAt h) op xs :=
  Models.runtime_laws p op.part ⟨w, op.rules_eq, op.types_eq⟩ ns h op.tag xs ok

theorem meaning_runtime (δ : TyEnv ps.length) :
    @meaningAt t p w ns ps w.types rfl w.runtime δ = @meaning t p w ns ps δ := by
  funext q n qs op
  exact congrArg (fun m : Handler _ (@Site.Value ps w.types δ) => m op.tag)
    (Models.Proofs.meaning_runtimeAt p op.part ⟨w, op.rules_eq, op.types_eq⟩ ns rfl δ)

theorem realizes_model (data : M.reduct w.data = Data.model) (δ : TyEnv ps.length) :
    Realizes M δ (code p w ns ps) (laws p w ns ps h M) (meaningAt p w ns ps h M δ) :=
  fun op => Models.realizes p op.part ⟨w, op.rules_eq, op.types_eq⟩ ns h M data δ op.tag

theorem realizes_ready (data : M.reduct w.data = Data.model) (δ : TyEnv ps.length)
    (ops : ∀ {q n} {qs : Fin n → Site ps} (tag : Form p w ns ps q qs) xs,
      ready p w ns ps tag xs → laws p w ns ps h M tag xs) :
    Realizes M δ (code p w ns ps) (ready p w ns ps) (meaningAt p w ns ps h M δ) :=
  fun tag xs ok => realizes_model p w ns ps h M data δ tag xs (ops tag xs ok)

variable {p w ns ps} {ls : List String} {Γ : Ctx ps.length ls.length} {e : Surface.ExprNode}
    {a : Ty ps.length} {u : Term w.frag Γ a}

/-- Open values under all local assignments. The candidate need only
justify the actual tags and ordered children of the recovered tree. -/
theorem eval_model (x : Result w ns (code p w ns ps) (ready p w ns ps) ls Γ e u)
    (data : M.reduct w.data = Data.model) (lists : M.reduct w.lists = Lists.model)
    (ops : x.tree.Meets (code p w ns ps) (laws p w ns ps h M)) (δ : TyEnv ps.length) :
    u.eval M δ = x.tree.denote M δ (meaningAt p w ns ps h M δ) :=
  (congrArg (fun t => t.eval M δ) x.emits.symm).trans
    (x.tree.eval_emit data lists (realizes_model p w ns ps h M data δ) ops)

end Silmaril.Logic.Lem.Reconstruction.Expression.Read.Combined.Guarded
