module

public import Silmaril.Logic.Lem.CrossTarget.Scheduled.Defs
public import Silmaril.Logic.Lem.Development.Coverage.Defs

/-! # Model contracts at the cuts of a scheduled Lem installation -/

@[expose] public section
namespace Silmaril.Logic.Lem.Standard.Denotation
open Core Elaboration Development

variable {w u v z : World}

/-- A factorization valid for every choice of import and installer laws.
The composed renaming must be the one used by the actual code. -/
structure Cut (e : Extension w z) (pre : Extension w u) (rest : Extension u z) : Prop where
  hom : e.hom = pre.hom.comp rest.hom
  contract : ∀ P C, follow P e C = follow P rest (follow P pre C)

/-- Where a fresh canonical value entered the signature. Notes and
preferred inline replacements cannot introduce callable identities. -/
inductive Introduction (e : Extension w z) (k : Key) (s : Scheme) (c : z.frag.Const s) : Prop where
  | defined {u : World} (pre : Extension w u) (b : Body u.frag s) (fresh : u.lookup k = none)
      (g : Option (Shape.Scheme s)) (post : Extension (u.extend k s b g) z) :
      Cut e pre ((Extension.add u k s b fresh g).comp post) →
      c = post.hom s (.inr .fresh) → Introduction e k s c
  | primitive {u : World} (pre : Extension w u) (p : Primitives u) (ok : u.rules.isSome)
      (x : p.frag.Const s) (post : Extension (u.install p) z) :
      Cut e pre ((Extension.install u p ok).comp post) →
      p.names k = some ⟨s, x⟩ → c = post.hom s (.inr x) → Introduction e k s c

end Silmaril.Logic.Lem.Standard.Denotation
