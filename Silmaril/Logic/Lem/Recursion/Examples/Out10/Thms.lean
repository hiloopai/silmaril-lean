module

public import Silmaril.Logic.Lem.Recursion.Examples.Out10.Recovery
public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Constructors
import Silmaril.Proofs.Logic.Lem.Recursion.Examples.Out10.Reduction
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

theorem Site.constructors : Standard.Variant.Exported b.world (schema a.old) :=
  Proofs.constructors a

theorem Site.substitution : Nonempty (Nominal.Mutual.Linked a.recursive p.groups) :=
  a.recursive.linked (Proofs.owns p)

/-- Independently of the selector restriction, a variable has no
successor in the actual original least relation. Its predicate and
every witness operation survive in the final runtime. -/
theorem Site.realized : a.Realized :=
  Proofs.realized a

end Silmaril.Logic.Lem.Recursion.Examples.Out10
