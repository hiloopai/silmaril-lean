module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Laws.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.Laws

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Laws.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

open Code

variable {D : Finset 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {B : Finset 𝔸} {l : 𝔸} {h : Hist 𝔸}

/-- The names known are needed for `commute` with `alloc`.  If the new name of `alloc(w)` may be a
name of the argument of the other action, the two orders differ after erase: `alloc(w)` and then
`write(l, name a)` can return `a`, and the cell `l` then has the new name; `write(l, name a)` and
then `alloc(w)` cannot return `a`, which the memory has by then.  Here no name is known, and `a` is
new to the memory, to `w` and to the view. -/
theorem commute_alloc_names (V : RA.View 𝔸) {m : Mem 𝔸} {l : 𝔸} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) (w : Val 𝔸) {a : 𝔸}
    (hm : a ∉ supp (𝔸 := 𝔸) m) (hw : a ∉ supp (𝔸 := 𝔸) w) (hVa : a ∉ supp (𝔸 := 𝔸) V) :
    ((alloc w).bind fun x => (write l (Val.name a)).map fun y => (x, y)).erased ∅ V m ≠
      ((write l (Val.name a)).bind fun y => (alloc w).map fun x => (x, y)).erased ∅ V m :=
  proof_commute_alloc_names V e hV w hm hw hVa

end RAV

end SSA
