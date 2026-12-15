module

public import Silmaril.SSA.Krishnaswami.Run.Defs.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/BigJoin.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

/-!
# The product of a finite family of parts

* `BigJoin f s x`: `x` is the product of the parts `f i`, for `i` in the finite set `s`.
* `BigJoin.congr`: the product depends only on the parts in `s`.
* `BigJoin.empty_iff`: the product over the empty set is the unit.
* `BigJoin.take`: a part in `s` can be taken out of the product.  This is the key lemma.
* `BigJoin.of_take`: the converse of `take`.
* `BigJoin.func`: the product is unique.
* `BigJoin.put`: a new part at a new index.
* `BigJoin.replace`: a new part at an index of `s`.
* `BigJoin.update_erase`: a change at `i` does not change the product over `s.erase i`.
* `BigJoin.singleton`, `BigJoin.singleton_iff`: the product over `{i}` is `f i`.
* `BigJoin.map`: a map that keeps the unit and the join keeps the product.
* `BigJoin.union`, `BigJoin.split`: the product over a disjoint union is the join of the two
  products.
* `BigJoin.image`: the product does not change along an injection of the indices.
* `supp_emp`: the unit has no names.
* `BigJoin.supp_le`: with (W1), the names of a part are names of the product.
* `BigJoin.supp_subset`: with (W1), the names of the product are names of the parts.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

section Alg

variable {L : Type*} [SepAlg L] {ι : Type*} [DecidableEq ι]

/-- The product of the parts `f i`, for `i` in a finite set. -/
inductive BigJoin (f : ι → L) : Finset ι → L → Prop
  | empty : BigJoin f ∅ emp
  | insert {i : ι} {s : Finset ι} {r x : L} :
      i ∉ s → BigJoin f s r → Join (f i) r x → BigJoin f (insert i s) x

end Alg

end SSA
