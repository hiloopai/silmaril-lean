module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Adapter
public import Silmaril.Logic.Lem.Reconstruction.Defs
public import Silmaril.Logic.Lem.Standard.Variant.Thms
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Relations

/-! # Evidence required in the completed Out10 development -/

@[expose] public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10
open Core Elaboration

def Miss (T : TypeModel) (app : Value T → Value T → Value T) : Prop :=
  ∃ x, ∀ a b, x ≠ app a b

def Apart (v : Elaboration.Frame) : Prop :=
  ∀ z : v.frag.Const ⟨0, tm.arr unary⟩, v.lookup (key "T_app") = some ⟨_, z⟩ →
    Miss v.types (v.runtime _ z Fin.elim0)

variable {t : Surface.Target} (p : Standard.Prepared t) {fs : List Surface.File}
  (b : DevelopmentWith (rules p) p.types fs)

structure Site where
  scope : Scope
  loc : Surface.Span
  member : Surface.Relation
  clauses : List Surface.Rule
  pub : Publication
  job : Job.install scope ⟨loc, .relations .all [member] clauses⟩ pub ∈ b.files.jobs
  metadata : pub.metadata = ["eval"]
  old : Old
  unique : Standard.Variant.Unique p.groups (schema old)
  declared : fs.any (Standard.Variant.declares (schema old))
  vacant : b.world.vacant (key "eval")
  unresolved : ((publicNames b.exports).resolve default (key "eval")).toOption.isNone
  recursive : Nominal.Mutual.Site b (key "tsubst_term")

/-- Require absence from both implementation tables and the public
namespace, including after later jobs. Never count ordinary success. -/
def site? : Option (Site p b) := do
  let recSite ← Nominal.Mutual.site? b (key "tsubst_term")
  if absent : b.world.vacant (key "eval") ∧ ((publicNames b.exports).resolve default (key "eval")).toOption.isNone then
    let o ← layout? p
    if ok : Standard.Variant.Unique p.groups (schema o.val) ∧ fs.any (Standard.Variant.declares (schema o.val)) then
      b.files.jobs.attach.findSome? fun
        | ⟨.install s ⟨l, .relations .all [m] rs⟩ pub, job⟩ =>
          if h : pub.metadata = ["eval"] then
            some ⟨s, l, m, rs, pub, job, h, o.val, ok.1, ok.2, absent.1, absent.2, recSite⟩
          else none
        | _ => none
    else none
  else none

variable {p b} (a : Site p b)
def Site.decl : Surface.Decl := ⟨a.loc, .relations .all [a.member] a.clauses⟩

/-- On the checked two-slot telescope this asserts that no total
function returns a least-relation successor at every argument. -/
def NoTotal {w : World} (B : Indreln.Block w.frag sig) : Prop :=
  ¬ ∃ f : Value w.types → Value w.types,
    ∀ x, (fun j => if j = 0 then x else f x) ∈ B.denotes w.runtime Fin.elim0 0

def Site.Realized : Prop :=
  ∃ (w : World) (e : Evidence t w a.scope a.decl),
    Indreln.Source.Adapter.Represents e.witnesses.group.linked b.world.frame ∧
    NoTotal (Indreln.Source.Comparison.reindex e.sourceRules.profile e.original.group.linked.block)

end Silmaril.Logic.Lem.Recursion.Examples.Out10
