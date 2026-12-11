module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Recovery
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Constructors
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Out10.Reduction
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Out10.Public
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Out10.Recovery

/-! # The original search request, least predicate and surviving witness symbols -/

public section
namespace Silmaril.Logic.Lem.Recursion.Examples.Out10
open Core Indreln Indreln.Source
open Elaboration (World Scope DevelopmentWith)

variable {w : World} {s : Scope} {ms : List Surface.Relation} {rs : List Surface.Rule}
  {t : Surface.Target} {d : Surface.Decl}

/-- No interpretation can satisfy the internal pure, single-rule
contract for the checked original mode. -/
theorem Refused.impossible {g : Group w s ms rs} {i : Fin ms.length} {j : Functions ms i}
    (h : Refused g i j) {T : TypeModel} (C : Adapter.Carriers g T) (M : Model w.frag)
    (δ : TyEnv g.ps.length) (v : Val δ (Adapter.Item.fn (b := g) i j).type) :
    ¬ Adapter.Meaning g C M δ (.fn i j) v :=
  Proofs.refutes h C M δ v

/-- Removing the impossible function from the *installation* changes
neither the typed rules nor their least relation, in any model. -/
theorem Evidence.identical (e : Evidence t w s d) :
    Comparison.reindex e.sourceRules.profile e.original.group.linked.block =
    Comparison.reindex e.witnessRules.profile e.witnesses.group.linked.block :=
  e.sourceRules.clauses.trans e.witnessRules.clauses.symm

theorem only_app (z : Symbols w) (xs : Args w.types sig Fin.elim0 0)
    (h : xs ∈ (block z).denotes w.runtime Fin.elim0 0) :
    ∃ a b, xs 0 = z.app.value Fin.elim0 a b :=
  Proofs.only_app z xs h

variable {p : Standard.Prepared t} {fs : List Surface.File}
  {b : DevelopmentWith (rules p) p.types fs} (a : Site p b)

theorem justified (p : Standard.Prepared t) {v : World} {pub ts}
    (hr : w.rules = some (rules p)) (src : d.val = .relations ts ms rs)
    (metadata : pub.metadata = ["eval"]) (origin : Reconstruction.Authorized w v s d pub) :
    Justified t w.frame s d pub v.frame :=
  Proofs.justified p hr src metadata origin

include a in
theorem Site.before_no_total {v : World} (e : Evidence t v s d) (same : w.frame = v.frame)
    (f : Elaboration.Extension w b.world) :
    NoTotal (Comparison.reindex e.sourceRules.profile e.original.group.linked.block) :=
  Proofs.before_no_total a e same f

theorem Site.constructors : Standard.Variant.Exported b.world (schema a.old) :=
  Proofs.constructors a

theorem owns (q : Standard.Prepared t) : Nominal.Mutual.Written.Owns q.groups (rules q) :=
  Proofs.owns q

theorem Site.written : Nonempty (Nominal.Mutual.Written.Solution a.recursive p.groups) :=
  Nominal.Mutual.Written.linked a.recursive (owns p)

theorem Site.substitution : Nonempty (Nominal.Mutual.Linked a.recursive p.groups) :=
  a.written.map (·.group)

/-- Independently of the selector restriction, a variable has no
successor in the actual original least relation. Its predicate and
every witness operation survive in the final runtime. -/
theorem Site.realized : a.Realized :=
  (Proofs.realized a).1

include a in
/-- All five earlier symbols and the predicate are read by their
public keys in the final runtime, including after later files. -/
theorem Site.predicate (z : Symbols b.world) :
    ∃ r : Named b.world "reduce" reduction, Exact z r :=
  (Proofs.realized a).2 z

include a in
theorem Site.noTotal (z : Symbols b.world) : NoTotal (block z) :=
  Proofs.no_selector a z

include a in
theorem Site.exact (z : Symbols b.world) (r : Named b.world "reduce" reduction) : Exact z r :=
  Proofs.any_named z (a.predicate z) r

include a in
/-- Every argument accepted by the source value guard enables the
substitution rule, including values with free variables. -/
theorem Site.beta (z : Symbols b.world) (r : Named b.world "reduce" reduction)
    (x : Name b.world.types) (body arg : Value b.world.types) (h : valueTest z arg) :
    r.value Fin.elim0 (applyTerm z (lambda z x body) arg) (substitute z arg x body) = true :=
  (a.exact z r _ _).mpr (Proofs.beta z x body arg h)

end Silmaril.Logic.Lem.Recursion.Examples.Out10
