module

public import Silmaril.SSA.KrishnaswamiDec16.RA.Mem.Thms
public import Silmaril.SSA.KrishnaswamiDec16.Std.Model.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Act.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The RA machine (notes/concurrent/ra/model.md R3)

* `ActSig.withView 𝔸 S`: the signature `S@`.  It has the kinds of `S`; an argument is an argument
  of `S` and a view, and a result is a result of `S` and a view.
* `RAV.wr m l t ht v V`: the memory `m` with the one entry `(t, v, V[l ↦ t])` at `l`.
* `RAV.step`, `RAV.mach`: the machine on memories over `(Std.asig 𝔸).withView 𝔸`, with the table of R3.
  `read@V (l)` faults if `l` has no history or `V(l)` is below the timestamp of the last entry;
  it returns the value of the last entry `e` and `V ⊔ vw(e)`.  `write@V (l, v)` and `free@V (l)` fault
  if `l` has no history or `V(l)` is below the timestamp of the first entry.  `write` replaces
  the history by one entry at a timestamp `t` above `V(l)` and above the history, with the view
  `V[l ↦ t]`, which it returns.  `alloc@V (v)` takes a name that is new to the memory, to `v` and to `V`,
  and a timestamp `t ≥ 1`.  `free` takes the history away.  `flip` returns either injection.
* (RA-M): `RAV.equivariant`, `RAV.noInvent` (I8); `RAV.not_blocked` (I0).
* (RA-L): `RAV.localAct`: every action at every view is local, in the sense of `Machine.LocalAct` as
  it is.  The view is in the argument, so locality is about the memory alone.
* What an outcome is: `read_mem`, `write_mem`, `alloc_mem`, `free_mem`, `flip_mem`.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

/-- The signature `S@`: the actions of `S`, with a view in the argument and in the result. -/
def ActSig.withView (𝔸 : Type) (S : ActSig.{0}) : ActSig.{0} where
  Kind := S.Kind
  Arg k := S.Arg k × RA.View 𝔸
  Ret k := S.Ret k × RA.View 𝔸

/-- The arguments of `S@` are a nominal set. -/
@[reducible]
def ActSig.withView.nominalArg {𝔸 : Type} [DecidableEq 𝔸] (S : ActSig.{0})
    [∀ k, Nominal 𝔸 (S.Arg k)] (k : S.Kind) : Nominal 𝔸 (S.Arg k × RA.View 𝔸) :=
  inferInstance

/-- The results of `S@` are a nominal set. -/
@[reducible]
def ActSig.withView.nominalRet {𝔸 : Type} [DecidableEq 𝔸] (S : ActSig.{0})
    [∀ k, Nominal 𝔸 (S.Ret k)] (k : S.Kind) : Nominal 𝔸 (S.Ret k × RA.View 𝔸) :=
  inferInstance

instance ActSig.withView.instArg {𝔸 : Type} [DecidableEq 𝔸] (S : ActSig.{0})
    [∀ k, Nominal 𝔸 (S.Arg k)] (k : (S.withView 𝔸).Kind) : Nominal 𝔸 ((S.withView 𝔸).Arg k) :=
  ActSig.withView.nominalArg S k

instance ActSig.withView.instRet {𝔸 : Type} [DecidableEq 𝔸] (S : ActSig.{0})
    [∀ k, Nominal 𝔸 (S.Ret k)] (k : (S.withView 𝔸).Kind) : Nominal 𝔸 ((S.withView 𝔸).Ret k) :=
  ActSig.withView.nominalRet S k

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The memory with a new entry -/

/-- The memory `m` with the one entry `(t, v, V[l ↦ t])` at `l`. -/
def wr (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) : Mem 𝔸 :=
  m.insert l ⟨Hist.one t ht (v, V.set l t)⟩

omit [Infinite 𝔸] in
theorem wr_val_self (m : Mem 𝔸) (l : 𝔸) (t : ℕ) (ht : 0 < t) (v : Val 𝔸) (V : RA.View 𝔸) :
    (wr m l t ht v V).val l = some ⟨Hist.one t ht (v, V.set l t)⟩ :=
  FMap.val_insert_self _ _ _

omit [Infinite 𝔸] in
theorem wr_val_of_ne (m : Mem 𝔸) {l a : 𝔸} (h : a ≠ l) (t : ℕ) (ht : 0 < t) (v : Val 𝔸)
    (V : RA.View 𝔸) : (wr m l t ht v V).val a = m.val a :=
  FMap.val_insert_of_ne _ h _

/-! ## The machine -/

variable (𝔸) in
/-- The actions of the standard signature at a view. -/
abbrev asig : ActSig.{0} := (Std.asigD16 𝔸).withView 𝔸

/-- The step of each action at a view: the table of R3. -/
noncomputable def step : (k : SEOpD16) → Ref.TyDen (Std.base 𝔸) (Std.sigD16.esrc k) × RA.View 𝔸 → Mem 𝔸 →
    Option (Set (Res 𝔸 ((Ref.TyDen (Std.base 𝔸) (Std.sigD16.etrg k) × RA.View 𝔸) × Mem 𝔸)))
  | .read, (l, V), m => (m.val l).bind fun c =>
      if V.ts l < c.val.lastTs then none
      else some {Res.mk ∅ ((c.val.lastVal, V ⊔ c.val.lastVw), m)}
  | .write, ((l, v), V), m => (m.val l).bind fun c =>
      if V.ts l < c.val.firstTs then none
      else some {o | ∃ t, ∃ ht : 0 < t, V.ts l < t ∧ c.val.lastTs < t ∧
        o = Res.mk ∅ ((PUnit.unit, V.set l t), wr m l t ht v V)}
  | .alloc, (v, V), m => some {o | ∃ l t, ∃ ht : 0 < t, l ∉ supp (𝔸 := 𝔸) m ∧
      l ∉ supp (𝔸 := 𝔸) v ∧ l ∉ supp (𝔸 := 𝔸) V ∧
      o = Res.mk {l} ((l, V.set l t), wr m l t ht v V)}
  | .free, (l, V), m => (m.val l).bind fun c =>
      if V.ts l < c.val.firstTs then none
      else some {Res.mk ∅ ((PUnit.unit, V), FMap.erase m l)}
  | .flip, (_, V), m => some {o | o = Res.mk ∅ ((Sum.inl PUnit.unit, V), m) ∨
      o = Res.mk ∅ ((Sum.inr PUnit.unit, V), m)}

variable (𝔸) in
/-- The RA machine: the standard actions at a view, on memories. -/
noncomputable def mach : Machine 𝔸 (asig 𝔸) (Mem 𝔸) where
  step a m := step a.kind a.arg m

end RAV

end SSA
