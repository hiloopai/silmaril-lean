module

public import Silmaril.Semantics.Rust.RustBelt.CPS.Operational.Iris.Heap.Thms

import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.Lifting
import Silmaril.Proofs.Semantics.Rust.RustBelt.CPS.Heap.AccessLifting

/-!
The heap rules of frozen
[`lifting.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lifting.v#L140-227)
(SHA-256 `4f3c3504f4eb8a22408bbcbe123296780dd62f070bb2984c1f61448d03ec46e0`).
The steps use the read and write head rules of frozen
[`lang.v`](https://gitlab.mpi-sws.org/iris/lambda-rust/blob/eec05e0aa61e2e8346ab380d0930bbaca4cc1a31/theories/lang/lang.v#L272-297)
(SHA-256 `c052de66b07d969b227255260880d546bc7df9efc829a637b86fb6b31835582f`).
-/

public section

namespace Silmaril.Semantics.Rust.RustBelt.CPS

open Iris Iris.BI
open Operational (Location)

variable {GF : BundledGFunctors} [LRustG GF]
local bi (IProp GF)

/-- A positive allocation returns a location with the whole block's freeability
token and full ownership of its poison-initialized cells. -/
theorem wp_alloc (E : CoPset) {size : Int} (positive : 0 < size) :
    ⊢ WP (Expr.alloc (.lit (.int size))) @ E {{ w,
      ∃ l : Location, ⌜w = .lit (.loc l)⌝ ∗
        freeable l 1 size.toNat ∗ mapstoVec l 1 (List.replicate size.toNat (.lit .poison)) }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_alloc E positive

/-- Free consumes all the idle points-to assertions and the full freeability token. -/
theorem wp_free (E : CoPset) (l : Location) (vs : List Value) :
    mapstoVec (GF := GF) l 1 vs ∗ freeable l 1 vs.length ⊢
      WP (Expr.free (.lit (.int vs.length)) (.lit (.loc l))) @ E {{ w, ⌜w = .lit .poison⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_free E l vs

/-- The source free rule with later ownership of the cells and block. -/
theorem wp_free_later (E : CoPset) (l : Location) (vs : List Value) :
    (▷ mapstoVec (GF := GF) l 1 vs) ∗ (▷ freeable l 1 vs.length) ⊢
      WP (Expr.free (.lit (.int vs.length)) (.lit (.loc l))) @ E {{ w, ⌜w = .lit .poison⌝ }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_free_later E l vs

/-- SC read accepts a fraction, including when other readers hold the lock. -/
theorem wp_read_sc (E : CoPset) (l : Location) (q : Qp) (v : Value) :
    ▷ mapsto (GF := GF) l q v ⊢
      WP (Expr.read .sc (.lit (.loc l))) @ E {{ w, ⌜w = v⌝ ∗ mapsto l q v }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_read_sc E l q v

/-- Release one reader and recover the original fraction. -/
theorem wp_read_na2 (E : CoPset) (l : Location) (q : Qp) (v : Value) :
    ▷ mapstoState (GF := GF) l q (.rst 1) v ⊢
      WP (Expr.read .na2 (.lit (.loc l))) @ E {{ w, ⌜w = v⌝ ∗ mapsto l q v }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_read_na2 E l q v

/-- Acquire one reader and carry its fragment into phase two. -/
theorem wp_read_na (E : CoPset) (l : Location) (q : Qp) (v : Value) :
    ▷ mapsto (GF := GF) l q v ⊢
      WP (Expr.read .na1 (.lit (.loc l))) @ E {{ w, ⌜w = v⌝ ∗ mapsto l q v }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_read_na E l q v

/-- SC write requires full idle ownership and returns poison and the new cell. -/
theorem wp_write_sc (E : CoPset) (l : Location) {e : Expr} {v : Value} (old : Value)
    (value : e.toValue = some v) :
    ▷ mapsto (GF := GF) l 1 old ⊢
      WP (Expr.write .sc (.lit (.loc l)) e) @ E {{ w, ⌜w = .lit .poison⌝ ∗ mapsto l 1 v }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_write_sc E l old value

/-- Release the exclusive write lock and install the new value. -/
theorem wp_write_na2 (E : CoPset) (l : Location) {e : Expr} {v : Value} (old : Value)
    (value : e.toValue = some v) :
    ▷ mapstoState (GF := GF) l 1 .wst old ⊢
      WP (Expr.write .na2 (.lit (.loc l)) e) @ E {{ w, ⌜w = .lit .poison⌝ ∗ mapsto l 1 v }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_write_na2 E l old value

/-- Acquire the exclusive write lock with the old value and carry it into phase two. -/
theorem wp_write_na (E : CoPset) (l : Location) {e : Expr} {v : Value} (old : Value)
    (value : e.toValue = some v) :
    ▷ mapsto (GF := GF) l 1 old ⊢
      WP (Expr.write .na1 (.lit (.loc l)) e) @ E {{ w, ⌜w = .lit .poison⌝ ∗ mapsto l 1 v }} :=
  Proofs.Semantics.Rust.RustBelt.CPS.Heap.wp_write_na E l old value

end Silmaril.Semantics.Rust.RustBelt.CPS
