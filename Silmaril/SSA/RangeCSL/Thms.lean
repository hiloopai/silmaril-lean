module

public import Silmaril.SSA.RangeCSL.Defs
import Silmaril.Proofs.SSA.RangeCSL

public section

namespace Silmaril.SSA.RangeCSL

open _root_.SSA SepAlg

variable {V : Type} {q r : Share} {d s n m x : Nat} {v u : Nat → V}
variable {h f w : Heap V}

theorem slice_empty (q : Share) (d : Nat) (v : Nat → V) : slice q d 0 v = emp :=
  Proofs.slice_empty q d v

theorem slice_congr (hv : ∀ x, In d n x → v x = u x) :
    slice q d n v = slice q d n u :=
  Proofs.slice_congr hv

theorem adjacent (q : Share) (d n m : Nat) (v : Nat → V) :
    Join (slice q d n v) (slice q (d+n) m v) (slice q d (n+m) v) :=
  Proofs.adjacent q d n m v

theorem star_singletons (j : Join h f w) : star {h} {f} = {w} :=
  Proofs.star_singletons j

theorem split (q : Share) (d n m : Nat) (v : Nat → V) :
    owns q d (n+m) v = star (owns q d n v) (owns q (d+n) m v) :=
  Proofs.split q d n m v

theorem points_eq (q : Share) (d : Nat) (v : Nat → V) (n : Nat) :
    points q d v n = owns q d n v :=
  Proofs.points_eq q d v n

theorem share_split (a b c : Share) (e : c.val = a.val + b.val) (d n : Nat) (v : Nat → V) :
    owns c d n v = star (owns a d n v) (owns b d n v) :=
  Proofs.share_split a b c e d n v

theorem overlap (j : Join (slice q d n v) (slice r s m u) w)
    (hd : In d n x) (hs : In s m x) : v x = u x ∧ q.val + r.val ≤ 1 :=
  Proofs.overlap j hd hs

theorem read_join (j : Join h f w) {a : LCell V} (ha : h.get x = some a) :
    ∃ b, w.get x = some b ∧ b.fml = a.fml :=
  Proofs.read_join j ha

theorem exclusive (j : Join h f w) {a : V} (ha : h.get x = some (byte whole a)) :
    f.get x = none ∧ w.get x = h.get x :=
  Proofs.exclusive j ha

theorem reads_slice (q : Share) (d n : Nat) (v : Nat → V) :
    Reads (slice q d n v) d n :=
  Proofs.reads_slice q d n v

theorem writes_slice (d n : Nat) (v : Nat → V) :
    Writes (slice whole d n v) d n :=
  Proofs.writes_slice d n v

theorem reads_of_writes (a : Writes h d n) : Reads h d n :=
  Proofs.reads_of_writes a

theorem reads_join (j : Join h f w) (a : Reads h d n) : Reads w d n :=
  Proofs.reads_join j a

theorem writes_join (j : Join h f w) (a : Writes h d n) : Writes w d n :=
  Proofs.writes_join j a

theorem nonalias (j : Join h f w) (a : Writes h d n) (b : Reads f s m) :
    n = 0 ∨ m = 0 ∨ d+n ≤ s ∨ s+m ≤ d :=
  Proofs.nonalias j a b

theorem agrees_part (j : Join h f w) (a : Agrees w v) : Agrees h v :=
  Proofs.agrees_part j a

theorem patch_frame (j : Join h f w) (a : Writes h d n) (v : Nat → V) :
    Join (patch h d n v) f (patch w d n v) :=
  Proofs.patch_frame j a v

theorem patch_slice (d n : Nat) (v u : Nat → V) :
    patch (slice whole d n v) d n u = slice whole d n u :=
  Proofs.patch_slice d n v u

theorem disjoint_slices (sep : n = 0 ∨ m = 0 ∨ d+n ≤ s ∨ s+m ≤ d) :
    ∃ w, Join (slice q d n v) (slice r s m u) w :=
  Proofs.disjoint_slices sep

theorem writes_subrange (a : Writes h d n) (lo : d ≤ s) (hi : s+m ≤ d+n) :
    Writes h s m :=
  Proofs.writes_subrange a lo hi

theorem reads_subrange (a : Reads h d n) (lo : d ≤ s) (hi : s+m ≤ d+n) :
    Reads h s m :=
  Proofs.reads_subrange a lo hi

theorem patch_subrange (lo : d ≤ s) (hi : s+m ≤ d+n) (v u : Nat → V) :
    patch (slice whole d n v) s m u =
      slice whole d n (fun x => if In s m x then u x else v x) :=
  Proofs.patch_subrange lo hi v u

end Silmaril.SSA.RangeCSL
