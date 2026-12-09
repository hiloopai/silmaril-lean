module

public import Silmaril.Semantics.SparcTso.Buffered.Defs
public import Silmaril.Semantics.Pomset.Thms
import Silmaril.Proofs.Semantics.SparcTso.Buffered.Basic

/-!
# SPARC TSO buffered denotation: laws and checked examples

Kavanagh–Brookes (arXiv:1711.00931v4) §3.3. Proofs are in
`Silmaril.Proofs.Semantics.SparcTso.Buffered.Basic`.

* `Buf.lookup` satisfies the two equations (3.1) defining `β`, and the
  derived law `β(L₁;L₂)(y) = β(L₂)(y) or else β(L₁)(y)`.
* `mem_flushAround` and `mem_flushAroundCmd` unfold `P_T = split ⊳ P_B ⊳ split`:
  a `P_T` triple is a `P_B` triple from a suffix `L₂` of the buffer, preceded by
  the flushed prefix and followed by a flushed prefix of the result buffer.
* Every `P_B` triple is, up to `Iso`, a `P_T` triple (flush nothing).
* A read whose final buffer still holds a write to `x` returned the newest such
  value (the buffer side of axiom Vb).
* The six families of the §3.3 example `P_T_L(x)`, `L = [x:=3, y:=2]`, and the
  TSO pomset `δ → x̄:=1 → x:=1` of `x := 1`. Example pomsets are stated as the
  concrete compositions the clauses produce; the paper's drawings are these up to
  `Iso` (e.g. `flushNothing`).
-/

public section

namespace Silmaril.Semantics.SparcTso

universe v w

variable {Loc : Type v} {Val : Type w}

open Pomset

namespace Buf

theorem split_iff {L L₂ : Buf Loc Val} {P : TPomset Loc Val} :
    (P, L₂) ∈ split L ↔ ∃ L₁, L = L₁ ++ L₂ ∧ P = pomset L₁ :=
  Proofs.Semantics.SparcTso.Buffered.mem_split

theorem nil_mem_split (L : Buf Loc Val) : (pomset [], L) ∈ split L :=
  Proofs.Semantics.SparcTso.Buffered.split_nil_left L

theorem all_mem_split (L : Buf Loc Val) : (pomset L, []) ∈ split L :=
  Proofs.Semantics.SparcTso.Buffered.split_all L

/-- The empty buffer is the empty pomset. -/
def pomsetNil : Iso (pomset ([] : Buf Loc Val)) empty :=
  Proofs.Semantics.SparcTso.Buffered.pomsetNil

variable [DecidableEq Loc]

theorem lookup_nil (y : Loc) : lookup ([] : Buf Loc Val) y = none := rfl

/-- Eq. (3.1), second clause. -/
theorem lookup_snoc (L : Buf Loc Val) (x : Loc) (v : Val) (y : Loc) :
    lookup (L ++ [(x, v)]) y = if x = y then some v else lookup L y :=
  Proofs.Semantics.SparcTso.Buffered.lookup_snoc L x v y

theorem lookup_append (L₁ L₂ : Buf Loc Val) (y : Loc) :
    lookup (L₁ ++ L₂) y = (lookup L₂ y).or (lookup L₁ y) :=
  Proofs.Semantics.SparcTso.Buffered.lookup_append L₁ L₂ y

end Buf

theorem mem_flushAround {A : Type*} {pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)}
    {L : Buf Loc Val} {P : TPomset Loc Val} {a : A} {L' : Buf Loc Val} :
    (P, a, L') ∈ flushAround pb L ↔ ∃ L₁ L₂ Q L₃ L₄, L = L₁ ++ L₂ ∧ (Q, a, L₃) ∈ pb L₂ ∧
      L₃ = L₄ ++ L' ∧ P = seq (seq (Buf.pomset L₁) Q) (Buf.pomset L₄) :=
  Proofs.Semantics.SparcTso.Buffered.mem_flushAround

theorem mem_flushAroundCmd {pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val)}
    {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val} :
    (P, L') ∈ flushAroundCmd pb L ↔ ∃ L₁ L₂ Q L₃ L₄, L = L₁ ++ L₂ ∧ (Q, L₃) ∈ pb L₂ ∧
      L₃ = L₄ ++ L' ∧ P = seq (seq (Buf.pomset L₁) Q) (Buf.pomset L₄) :=
  Proofs.Semantics.SparcTso.Buffered.mem_flushAroundCmd

/-- `[];P;[] ≅ P`. -/
noncomputable def flushNothing (P : TPomset Loc Val) :
    Iso (seq (seq (Buf.pomset []) P) (Buf.pomset [])) P :=
  Proofs.Semantics.SparcTso.Buffered.flushNothing P

theorem exists_flushAround_of_pb {A : Type*}
    (pb : Buf Loc Val → Set (TPomset Loc Val × A × Buf Loc Val)) {L : Buf Loc Val}
    {P : TPomset Loc Val} {a : A} {L' : Buf Loc Val} (h : (P, a, L') ∈ pb L) :
    ∃ Q, (Q, a, L') ∈ flushAround pb L ∧ Nonempty (Iso Q P) :=
  Proofs.Semantics.SparcTso.Buffered.pb_sub_flushAround pb h

theorem exists_flushAroundCmd_of_pb (pb : Buf Loc Val → Set (TPomset Loc Val × Buf Loc Val))
    {L : Buf Loc Val} {P : TPomset Loc Val} {L' : Buf Loc Val} (h : (P, L') ∈ pb L) :
    ∃ Q, (Q, L') ∈ flushAroundCmd pb L ∧ Nonempty (Iso Q P) :=
  Proofs.Semantics.SparcTso.Buffered.pb_sub_flushAroundCmd pb h

variable [DecidableEq Loc]

/-- Fork and join leave an empty buffer. -/
theorem Cmd.par_pb_buf (c₁ c₂ : Cmd Loc Val) {L : Buf Loc Val} {q : TPomset Loc Val × Buf Loc Val}
    (h : q ∈ (Cmd.par c₁ c₂).pb L) : q.2 = [] :=
  Proofs.Semantics.SparcTso.Buffered.par_pb_empty c₁ c₂ h

/-- A read whose final buffer still holds a write to `x` returned the newest such value. -/
theorem VExp.read_sees_pending {x : Loc} {L L' : Buf Loc Val} {P : TPomset Loc Val} {v u : Val}
    (h : (P, v, L') ∈ (VExp.var x).pt L) (hu : L'.lookup x = some u) : v = u :=
  Proofs.Semantics.SparcTso.Buffered.read_sees_pending h hu

/-! ## The §3.3 example `P_T_L(x)` with `L = [x:=3, y:=2]` -/

namespace Example33

variable {x y : Loc}

theorem read_noflush (hxy : x ≠ y) :
    (seq (seq (Buf.pomset []) (single (.read x 3))) (Buf.pomset []), (3 : ℤ), [(x, 3), (y, 2)])
      ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  Proofs.Semantics.SparcTso.Buffered.ex_read_noflush hxy

theorem read_flush_one (hxy : x ≠ y) :
    (seq (seq (Buf.pomset []) (single (.read x 3))) (Buf.pomset [(x, 3)]), (3 : ℤ), [(y, 2)])
      ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  Proofs.Semantics.SparcTso.Buffered.ex_read_flush_one hxy

theorem read_flush_both (hxy : x ≠ y) :
    (seq (seq (Buf.pomset []) (single (.read x 3))) (Buf.pomset [(x, 3), (y, 2)]), (3 : ℤ),
      ([] : Buf Loc ℤ)) ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  Proofs.Semantics.SparcTso.Buffered.ex_read_flush_both hxy

theorem flush_read (hxy : x ≠ y) (v : ℤ) :
    (seq (seq (Buf.pomset [(x, 3)]) (single (.read x v))) (Buf.pomset []), v, [(y, 2)])
      ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  Proofs.Semantics.SparcTso.Buffered.ex_flush_read hxy v

theorem flush_read_flush (hxy : x ≠ y) (v : ℤ) :
    (seq (seq (Buf.pomset [(x, 3)]) (single (.read x v))) (Buf.pomset [(y, 2)]), v,
      ([] : Buf Loc ℤ)) ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  Proofs.Semantics.SparcTso.Buffered.ex_flush_read_flush hxy v

theorem flush_all_read (v : ℤ) :
    (seq (seq (Buf.pomset [(x, 3), (y, 2)]) (single (.read x v))) (Buf.pomset []), v,
      ([] : Buf Loc ℤ)) ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ) :=
  Proofs.Semantics.SparcTso.Buffered.ex_flush_all_read v

/-- While `x := 3` is still buffered, the read returns `3`. -/
theorem no_flush_reads_three (hxy : x ≠ y) {P : TPomset Loc ℤ} {v : ℤ} {L' : Buf Loc ℤ}
    (h : (P, v, L') ∈ (VExp.var x).pt ([(x, 3), (y, 2)] : Buf Loc ℤ))
    (hL' : L' = [(x, 3), (y, 2)] ∨ L' = [(x, 3)]) : v = 3 :=
  Proofs.Semantics.SparcTso.Buffered.ex_no_flush_reads_three hxy h hL'

end Example33

/-- `x := 1` from an empty buffer may leave `x := 1` pending (`δ → x̄:=1`). -/
theorem Example33.store_buffered (x : Loc) :
    (seq (seq (Buf.pomset [])
        (seq (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])) (single (.bufWrite x 1))))
      (Buf.pomset []), ([(x, 1)] : Buf Loc ℤ)) ∈ (Cmd.assign x (.val 1)).pt [] :=
  Proofs.Semantics.SparcTso.Buffered.ex_store_buffered x

/-- `δ → x̄:=1 → x:=1` is a TSO pomset of the program `x := 1`. -/
theorem Example33.store_ptso (x : Loc) :
    seq (seq (Buf.pomset [])
        (seq (seq (seq (Buf.pomset []) (single .skip)) (Buf.pomset [])) (single (.bufWrite x 1))))
      (Buf.pomset [(x, 1)]) ∈ (Cmd.assign x (.val (1 : ℤ))).ptso :=
  Proofs.Semantics.SparcTso.Buffered.ex_store_ptso x

end Silmaril.Semantics.SparcTso
