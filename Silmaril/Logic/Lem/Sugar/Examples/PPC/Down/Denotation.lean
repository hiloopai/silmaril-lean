module

public import Silmaril.Logic.Lem.Sugar.Examples.PPC.Down.Source
public import Silmaril.Logic.Lem.Standard.Denotation.Thms
import Silmaril.Proofs.Logic.Lem.Sugar.Examples.PPC.Down.Denotation

/-! # The Standard source judgment for the linked downward closure -/

public section
namespace Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
open Core Elaboration Library.Collections CrossTarget Standard.Denotation
open Development (linked)
variable {t : Surface.Target} {ss : Sources} {d : Spine t ss} {k : Key} {q : Classes.Qualified}

/-- One source reading for every admitted model with standard data.
In the designated runtime, identify its value using the public spelling. -/
theorem Source.denotation (s : Source d k q) (ref : Shallow.Value d.development k q.lower) (key : ref.key = k) :
    letI := d.types
    ∃ src : s.RHS,
      (∀ P C (N : (linked d.development P C).Model), HasData d.world N.val → src.Agrees N.val) ∧
      ∀ δ ds v, s.denotes src δ ds v ↔ v = Curried.uncurry δ (q.domains Ty.param) q.plain.body (ref.apply δ) ds :=
  Proofs.denotes s ref key

open Library.Collections.Sets.Iteration (bounded)
variable {p : Standard.Prepared t} {r : Rules} {inc : Component p.rules r p.types}
  {h : Hooks (some r) p.types} {b : SourceDevelopmentWith r p.types ss}

/-- In the designated model the source judgment holds exactly of the
function computing bounded incoming reachability. Slot 0 is Eq and
slot 1 supplies SetType. No finiteness premise. -/
theorem Verified.denotation (s : Source (.ofCombined p inc h b) (utils "down_closure") downQ)
    (c : Verified p inc b.development) (lib : Client.Schemas.Imports p b.development) :
    letI := p.types
    ∃ src : s.RHS,
      (∀ P C (N : (linked b.development P C).Model), HasData b.development.world N.val → src.Agrees N.val) ∧
      ∀ (δ : TyEnv 1) (ds : Env δ (downQ.domains Ty.param)) (v : Val δ downQ.plain.body),
        s.denotes src δ ds v ↔ ∀ R x, p.carriers.elts δ elt (v R x) =
          bounded (predecessors (edges p.carriers δ R)) (c.deps.budget δ (ds (1 : Fin 2)) R) {x} :=
  Proofs.closure s c lib

end Silmaril.Logic.Lem.Sugar.Examples.PPC.Down
