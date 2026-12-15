module

public import Silmaril.SSA.Krishnaswami.Iter.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Lab.Sound.Thms
public import Silmaril.SSA.Krishnaswami.Trans.Equivalence.Thms
public import Silmaril.SSA.Krishnaswami.Complete.EncDec.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Complete/Complete.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# Completeness of λ_iter (stage 3, second part)

* `Syn.interp_eq` (the key lemma): in the term model, a term `Γ ⊢ a : A` denotes the class of
  `Syn.den a p`, that is of `let y = a[unpack]; enc y`, the term `a` with its context packed
  into the one variable `p : Syn.ctx Γ` and its result encoded.
* `Syn.interpP_eq`: the same for a pure term and its denotation as a map of the base category.
* `Syn.interp_eq_iff`: two terms have the same denotation in the term model if and only if they
  are provably equal.
* `Eqv.complete`: two terms with the same denotation in every indexed Elgot Freyd category (in
  universe 0) under every interpretation are provably equal.
* `Eqv.iff_interp`: with soundness (`Interp.sound`), provable equality is equality of
  denotations in all such models.
* `IterModel S` is the type of all models of the signature in universe 0; `iterComplete_models` and
  `labComplete_models` say that λ_iter and λ_lab are complete for that family, the second from
  the first by `complete_iff`.  `LEqv.complete` and `LEqv.iff_interp` restate the second without
  the bundling, and `Syn.interpL_eq_iff` is completeness of λ_lab for the term model alone.
-/

@[expose] public section

namespace SSA

open CategoryTheory MonoidalCategory CartesianMonoidalCategory

variable {S : Sig}

open Tm

/-! ## λ_lab -/

/-- A model of the signature `S` in universe 0: a distributive category, an indexed Elgot Freyd
category over it, and an interpretation of the signature. -/
structure IterModel (S : Sig) : Type 1 where
  /-- The objects of the category of pure maps. -/
  V : Type
  [cat : Category.{0} V]
  [cart : CartesianMonoidalCategory V]
  [dist : Distributive V]
  /-- The indexed Elgot Freyd category. -/
  K : IndexedElgotFreyd.{0} V
  /-- The interpretation of the signature. -/
  I : Interp S K

attribute [instance] IterModel.cat IterModel.cart IterModel.dist

/-- The term model, as a model. -/
def Syn.model (S : Sig) : IterModel S := ⟨Syn S, Syn.K S, Syn.interp S⟩

end SSA
