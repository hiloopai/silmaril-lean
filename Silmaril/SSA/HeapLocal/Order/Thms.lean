module

public import Silmaril.SSA.HeapLocal.Order.Defs

import Silmaril.Proofs.SSA.HeapLocal.Order

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom HeapSlice
variable {A : Type} [DecidableEq A] [Infinite A] {X Y Z : Obj A}

theorem below_antisymm {f g : K X Y} (hf : Below f g) (hg : Below g f) : f = g :=
  Proofs.below_antisymm hf hg

theorem kc_hits (f : K X Y) (g : K Y Z) (x : X) (r : Res A Z) :
    Hits (kc f g) x r ↔ ∃ B y v, Hits f x (Res.mk B y) ∧ Hits g y v ∧ r = Res.nu B v :=
  Proofs.kc_hits f g x r

theorem below_kc {f f' : K X Y} {g g' : K Y Z} (hf : Below f f') (hg : Below g g') :
    Below (kc f g) (kc f' g') :=
  Proofs.below_kc hf hg

theorem union_kc_left {f : ℕ → K X Y} {p : K X Y} (hf : UnionGraph f p) (g : K Y Z) :
    UnionGraph (fun n => kc (f n) g) (kc p g) :=
  Proofs.union_kc_left hf g

theorem union_kc_right (f : K X Y) {g : ℕ → K Y Z} {q : K Y Z} (hg : UnionGraph g q) :
    UnionGraph (fun n => kc f (g n)) (kc f q) :=
  Proofs.union_kc_right f hg

variable (f : ℕ → K X Y)

theorem limitAt_fp (x : X) : (limitAt f x).heap = X.fp x :=
  Proofs.limitAt_fp f x

theorem limitAt_smul (π : FinPerm A) (x : X) : limitAt f (π • x) = π • limitAt f x :=
  Proofs.limitAt_smul f π x

theorem limitAt_hits (hf : Increasing f) (x : X) (r : Res A Y) :
    (limitAt f x).run = .inl r ↔ ∃ n, Hits (f n) x r :=
  Proofs.limitAt_hits f hf x r

noncomputable def limit : K X Y :=
  ⟨limitAt f, limitAt_smul f, limitAt_fp f⟩

theorem union_limit (hf : Increasing f) : UnionGraph f (limit f) :=
  limitAt_hits f hf

variable {f}

theorem UnionGraph.unique {u v : K X Y} (hu : UnionGraph f u) (hv : UnionGraph f v) : u = v :=
  below_antisymm (hu.least hv.upper) (hv.least hu.upper)

end Silmaril.SSA.HeapLocal
