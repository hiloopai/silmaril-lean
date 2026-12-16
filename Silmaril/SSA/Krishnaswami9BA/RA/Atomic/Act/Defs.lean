module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Restrict.Thms
public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Hist.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Cur.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Act.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

/-!
# The machine with atomic locations (notes/concurrent/ra/cas.md 1)

The first stage of weak memory: `alloc_at`, `cas`, `xchg` and `unshare`, beside the actions of
step 1.
The states are the memories of step 1 (`RAV.Mem`), unchanged; the memory does not record that a
location is atomic.

* `Atomic.Op`, `Atomic.sig`: the four kinds, and the typed signature: `Std.sig` with the four
  kinds beside its own (`Sig.addOps`).  `Atomic.asig 𝔸` is its signature of actions and
  `Atomic.asigV 𝔸` is that signature at views.  `alloc_at : Val → Loc`,
  `cas : Loc × (Val × Val) → Val + 1`, `xchg : Loc × Val → Val`, `unshare : Loc → Val`.
* `Atomic.acc l V m U`: an access to the one location `l` at the view `V`.  It faults if `l` has no
  history or `V(l)` is below the timestamp of the first entry.  Otherwise an outcome is a result
  with a view, and a history that replaces the history `h` of `l`, taken from `U h`.
* `Atomic.casUpd`, `Atomic.xchgUpd`, `Atomic.unsUpd`: the results and the new histories of `cas`,
  of `xchg` and of `unshare`.
  `cas@V (l, w, w')` reads an entry `e` that `V` may read (`Hist.Reads`).  If its value is not `w`
  it returns `ιl` of that value with `V ⊔ vw(e)`, and the history is as it was.  If its value is `w`
  and `ts(e) + 1` is free, it returns `ιr ()` with `V' = V ⊔ vw(e) ⊔ [l ↦ ts(e) + 1]` and adds the
  entry `(ts(e) + 1, w', V')`.  `xchg@V (l, w')` is a `cas` that always writes: it reads an entry
  `e` with `ts(e) + 1` free, returns its value, and adds the entry `(ts(e) + 1, w', V')` with the
  same `V'`.  `unshare@V (l)` reads an entry `e` in the same way, with
  `ts(e) + 1` free, and leaves the one entry `(t, val(e), V')` with `t` above the history and
  above `(V ⊔ vw(e))(l)`, where `V' = (V ⊔ vw(e))[l ↦ t]`.
* `Atomic.step`, `Atomic.mach`: the machine over `Atomic.asigV 𝔸`.  The old kinds step as in
  `RAV.mach`, and `alloc_at` steps as `alloc`.
* `Atomic.restrict_incl`: the restriction of the machine to the old kinds is `RAV.mach`.
* `Atomic.equivariant`, `Atomic.noInvent`, `Atomic.not_blocked`, `Atomic.localAct`: the machine is
  equivariant, invents no name, has no action that blocks, and every action is local.
* `Atomic.view_le`: a step does not lower the view.
* `Atomic.cas_mem`, `Atomic.xchg_mem`, `Atomic.unshare_mem`: what an outcome of `cas`, of `xchg`
  and of `unshare` is.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

/-! ## The signature -/

/-- The four kinds of the stage. -/
inductive Op
  /-- `alloc_at : Val → Loc` -/
  | allocAt
  /-- `cas : Loc × (Val × Val) → Val + 1` -/
  | cas
  /-- `xchg : Loc × Val → Val` -/
  | xchg
  /-- `unshare : Loc → Val` -/
  | unshare

/-- The types of the arguments. -/
@[reducible]
def src : Op → Std.sigD16.Ty
  | .allocAt => .base .val
  | .cas => .prod (.base .loc) (.prod (.base .val) (.base .val))
  | .xchg => .prod (.base .loc) (.base .val)
  | .unshare => .base .loc

/-- The types of the results. -/
@[reducible]
def trg : Op → Std.sigD16.Ty
  | .allocAt => .base .loc
  | .cas => .sum (.base .val) .unit
  | .xchg => .base .val
  | .unshare => .base .val

/-- The typed signature of the stage: the standard signature with the four kinds. -/
@[reducible]
def sig : Sig := Std.sigD16.addOps Op src trg

variable (𝔸) in
/-- The actions of the stage, with their arguments and results. -/
abbrev asig : ActSig.{0} := Ref.actSigOf sig (Std.base 𝔸)

variable (𝔸) in
/-- The actions of the stage at a view. -/
abbrev asigV : ActSig.{0} := (asig 𝔸).withView 𝔸

variable (𝔸) in
/-- The inclusion of the actions of step 1 at a view. -/
def incl : ActSig.Hom 𝔸 (RAV.asig 𝔸) (asigV 𝔸) :=
  (Ref.actSigOf.inl Std.sigD16 Op src trg (Std.base 𝔸)).withView

/-! ## An access to one location -/

section Acc

variable {R : Type} [Nominal 𝔸 R]

/-- An access to the location `l` at the view `V`.  It faults if `l` has no history, or if `V`
has not seen the first entry.  Otherwise an outcome is a result `r` and a history `h'` from `U h`,
where `h` is the history of `l`; the new memory has `h'` at `l`. -/
noncomputable def acc (l : 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) (U : Hist 𝔸 → Set (R × Hist 𝔸)) :
    Option (Set (Res 𝔸 (R × Mem 𝔸))) :=
  (m.val l).bind fun c =>
    if V.ts l < c.val.firstTs then none
    else some {o | ∃ r h', (r, h') ∈ U c.val ∧ o = Res.mk ∅ (r, m.insert l ⟨h'⟩)}

end Acc

/-! ## The results and the new histories of `cas` and of `unshare` -/

/-- The new view of a `cas` that writes after the entry `e` at `t`: the join
`V ⊔ vw(e) ⊔ [l ↦ t + 1]`. -/
def casVw (l : 𝔸) (V : RA.View 𝔸) (e : Val 𝔸 × RA.View 𝔸) (t : ℕ) : RA.View 𝔸 :=
  V ⊔ e.2 ⊔ RA.View.pt l (t + 1)

/-- `cas@V (l, w, w')` on a history: an entry that the view may read; a failure with its value,
or the entry `(t + 1, w', V')` right after it. -/
def casUpd (l : 𝔸) (w w' : Val 𝔸) (V : RA.View 𝔸) (h : Hist 𝔸) :
    Set (((Val 𝔸 ⊕ PUnit.{1}) × RA.View 𝔸) × Hist 𝔸) :=
  {x | ∃ t e, h.Reads (V.ts l) t e ∧
    ((e.1 ≠ w ∧ x = ((Sum.inl e.1, V ⊔ e.2), h)) ∨
      (e.1 = w ∧ h.msg (t + 1) = none ∧
        x = ((Sum.inr PUnit.unit, casVw l V e t),
          h.add (t + 1) (Nat.succ_pos t) (w', casVw l V e t))))}

/-- `xchg@V (l, w')` on a history: an entry that the view may read, with no entry right after
it; its value, and the entry `(t + 1, w', V')` right after it. -/
def xchgUpd (l : 𝔸) (w' : Val 𝔸) (V : RA.View 𝔸) (h : Hist 𝔸) :
    Set ((Val 𝔸 × RA.View 𝔸) × Hist 𝔸) :=
  {x | ∃ t e, h.Reads (V.ts l) t e ∧ h.msg (t + 1) = none ∧
    x = ((e.1, casVw l V e t), h.add (t + 1) (Nat.succ_pos t) (w', casVw l V e t))}

/-- `unshare@V (l)` on a history: an entry that the view may read, with no entry right after it;
the one entry `(t', val(e), V')` above the history and the view. -/
def unsUpd (l : 𝔸) (V : RA.View 𝔸) (h : Hist 𝔸) : Set ((Val 𝔸 × RA.View 𝔸) × Hist 𝔸) :=
  {x | ∃ t e t', ∃ ht' : 0 < t', h.Reads (V.ts l) t e ∧ h.msg (t + 1) = none ∧
    (V ⊔ e.2).ts l < t' ∧ h.lastTs < t' ∧
    x = ((e.1, (V ⊔ e.2).set l t'), Hist.one t' ht' (e.1, (V ⊔ e.2).set l t'))}

/-! ## The machine -/

/-- The step of each action at a view.  The old kinds step as in step 1, and `alloc_at` steps as
`alloc`. -/
noncomputable def step : (k : Std.SEOpD16 ⊕ Op) →
    Ref.TyDen (Std.base 𝔸) (sig.esrc k) × RA.View 𝔸 → Mem 𝔸 →
    Option (Set (Res 𝔸 ((Ref.TyDen (Std.base 𝔸) (sig.etrg k) × RA.View 𝔸) × Mem 𝔸)))
  | .inl k, a, m => RAV.step k a m
  | .inr .allocAt, a, m => RAV.step .alloc a m
  | .inr .cas, ((l, w, w'), V), m => acc l V m (casUpd l w w' V)
  | .inr .xchg, ((l, w'), V), m => acc l V m (xchgUpd l w' V)
  | .inr .unshare, (l, V), m => acc l V m (unsUpd l V)

variable (𝔸) in
/-- The machine on memories with atomic locations. -/
noncomputable def mach : Machine 𝔸 (asigV 𝔸) (Mem 𝔸) where
  step a m := step a.kind a.arg m

end Atomic

end RAV

end SSA
