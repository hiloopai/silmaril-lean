module

public import Silmaril.SSA.ResourceLaws.Rules.Thms
public import Silmaril.SSA.ImplementationMaps.Names.Thms

import Silmaril.Proofs.SSA.ResourceLaws.Names

/-! The final clauses of (I5) and (I7) for Neel Krishnaswami's
standard machine. The freshness flag is distinct from framed locality.
See NOTICES/KrishnaswamiSSA and theory §§0.5, 5.4. -/

public section

namespace SSA.ResourceLaws

open Nom SepAlg Ref SSA.Std ImplementationMaps LocalOutcomes

variable {N : Type} [DecidableEq N] [Infinite N]

/-- Standard allocation binds the returned key. -/
theorem allocates (v : Val N) : Allocates (mach N) ⟨SEOp.alloc, v⟩ id :=
  Proofs.allocates v

/-- Restriction of a returned key cannot be represented by an empty
binder, even on the empty input. -/
theorem alloc_binds (v : Val N) : ¬ Unbound (mach N) ⟨SEOp.alloc, v⟩ :=
  Proofs.alloc_binds v

/-- Exactly the nonfresh standard primitives have unbound outcomes. -/
theorem standard_unbound (f : SEOp) (v : (model N).ty (sig.esrc f)) :
    Unbound (mach N) ⟨f, v⟩ ↔ ¬ (specs N).fresh f :=
  Proofs.standard_unbound f v

/-- With arbitrary freshness flags, specification validity and I9 alone
cannot enforce the last clause of I5. Keep the machine and pre/post
conditions fixed, and drop only the declaration of freshness. -/
theorem freshness_independent (N : Type) [DecidableEq N] [Infinite N] :
    ∃ sg : Specs (model N), sg.sp = (specs N).sp ∧
      (∀ f, (sg.sp f).Valid (sg.fresh f)) ∧ I9 sg ∧ ¬ sg.fresh SEOp.alloc ∧
      ∀ v : Val N, ¬ Unbound (mach N) ⟨SEOp.alloc, v⟩ :=
  Proofs.freshness_independent N

end SSA.ResourceLaws
