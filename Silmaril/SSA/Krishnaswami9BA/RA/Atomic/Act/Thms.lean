module

public import Silmaril.SSA.Krishnaswami9BA.RA.Atomic.Act.Defs
import Silmaril.Proofs.SSA.Krishnaswami9BA.RA.Atomic.Act

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/Atomic/Act.lean
   Revision 9ba67f0f8893389fba9aa6efa79a30d9ad76d22f. See docs/ssa/guides/ssa-krishnaswami-9ba.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

/-- A map with a cell put where it already is. -/
theorem FMap.insert_eq_self {𝔸 : Type*} {β : Type*} [DecidableEq 𝔸] {m : FMap 𝔸 β} {a : 𝔸} {b : β}
    (e : m.val a = some b) : m.insert a b = m :=
  FMap.proof_insert_eq_self e

namespace RAV

namespace Atomic

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸]

section Acc

variable {R : Type} [Nominal 𝔸 R]

theorem acc_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    (e : m.val l = none) : acc l V m U = none :=
  proof_acc_none e

/-- The access faults if the view has not seen the first entry: a data race. -/
theorem acc_race {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : V.ts l < h.firstTs) : acc l V m U = none :=
  proof_acc_race e hV

theorem acc_some {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h : Hist 𝔸}
    (e : m.val l = some ⟨h⟩) (hV : h.firstTs ≤ V.ts l) :
    acc l V m U = some {o | ∃ r h', (r, h') ∈ U h ∧ o = Res.mk ∅ (r, m.insert l ⟨h'⟩)} :=
  proof_acc_some e hV

/-- An access that does not fault: the location has a history, and the view has seen its first
entry. -/
theorem acc_ne_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    (h0 : acc l V m U ≠ none) : ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l :=
  proof_acc_ne_none h0

/-- An outcome of an access: no new name, and the memory with a history of `U h` at `l`. -/
theorem acc_mem {l : 𝔸} {V : RA.View 𝔸} {m m' : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h : Hist 𝔸}
    {B : Finset 𝔸} {r : R} {O : Set (Res 𝔸 (R × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : acc l V m U = some O) (hmem : Res.mk B (r, m') ∈ O) (hsub : B ⊆ supp (r, m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ h', (r, h') ∈ U h ∧ m' = m.insert l ⟨h'⟩ :=
  proof_acc_mem e hstep hmem hsub

theorem smul_out_acc (π : FinPerm 𝔸) (r : R) (m : Mem 𝔸) (l : 𝔸) (h' : Hist 𝔸) :
    π • (Res.mk ∅ (r, m.insert l ⟨h'⟩) : Res 𝔸 (R × Mem 𝔸)) =
      Res.mk ∅ (π • r, (π • m).insert (π l) ⟨π • h'⟩) :=
  proof_smul_out_acc π r m l h'

/-- An access is equivariant, when its results and histories are. -/
theorem acc_smul (π : FinPerm 𝔸) (l : 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸)
    (U U' : Hist 𝔸 → Set (R × Hist 𝔸)) (h1 : ∀ h x, x ∈ U h → π • x ∈ U' (π • h))
    (h2 : ∀ h x, x ∈ U' (π • h) → π⁻¹ • x ∈ U h) :
    acc (π l) (π • V) (π • m) U' = (acc l V m U).map fun O => (fun x => π • x) '' O :=
  proof_acc_smul π l V m U U' h1 h2

/-- The names of an outcome of an access. -/
theorem acc_supp {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    {s : Finset 𝔸} {O : Set (Res 𝔸 (R × Mem 𝔸))} (hstep : acc l V m U = some O)
    (hU : ∀ h x, x ∈ U h → supp (𝔸 := 𝔸) x ⊆ s ∪ supp h) : ∀ o ∈ O, supp (𝔸 := 𝔸) o ⊆ s ∪ supp m :=
  proof_acc_supp hstep hU

/-- An access does not block, if `U` has a result at each history. -/
theorem acc_not_blocked {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    (hU : ∀ h, (U h).Nonempty) : acc l V m U ≠ some ∅ :=
  proof_acc_not_blocked hU

/-- An access is local: it does not fault in a larger memory. -/
theorem acc_safe {l : 𝔸} {V : RA.View 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h g w : Mem 𝔸}
    (h0 : acc l V h U ≠ none) (hj : Join h g w) : acc l V w U ≠ none :=
  proof_acc_safe h0 hj

/-- An access is local: the frame is kept. -/
theorem acc_frame {l : 𝔸} {V : RA.View 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)} {h g w w' : Mem 𝔸}
    {B : Finset 𝔸} {r : R} {O : Set (Res 𝔸 (R × Mem 𝔸))} (h0 : acc l V h U ≠ none)
    (hj : Join h g w) (hstep : acc l V w U = some O) (hmem : Res.mk B (r, w') ∈ O)
    (hsub : B ⊆ supp (r, w')) : ∃ h', Join h' g w' :=
  proof_acc_frame h0 hj hstep hmem hsub

/-- An access is local: the same outcome with another frame. -/
theorem acc_move {l : 𝔸} {V : RA.View 𝔸} {U : Hist 𝔸 → Set (R × Hist 𝔸)}
    {h g w w' h' g₂ w₂ : Mem 𝔸} {B : Finset 𝔸} {r : R} {O : Set (Res 𝔸 (R × Mem 𝔸))}
    (h0 : acc l V h U ≠ none) (hj : Join h g w) (hstep : acc l V w U = some O)
    (hmem : Res.mk B (r, w') ∈ O) (hsub : B ⊆ supp (r, w')) (hj' : Join h' g w')
    (hj₂ : Join h g₂ w₂) : ∃ w₂' O₂, Join h' g₂ w₂' ∧ acc l V w₂ U = some O₂ ∧ Res.mk B (r, w₂') ∈ O₂ :=
  proof_acc_move h0 hj hstep hmem hsub hj' hj₂

end Acc

omit [Infinite 𝔸] in
theorem smul_casVw (π : FinPerm 𝔸) (l : 𝔸) (V : RA.View 𝔸) (e : Val 𝔸 × RA.View 𝔸) (t : ℕ) :
    π • casVw l V e t = casVw (π l) (π • V) (π • e) t :=
  proof_smul_casVw π l V e t

omit [Infinite 𝔸] in
theorem le_casVw (l : 𝔸) (V : RA.View 𝔸) (e : Val 𝔸 × RA.View 𝔸) (t : ℕ) : V ≤ casVw l V e t :=
  proof_le_casVw l V e t

omit [Infinite 𝔸] in
theorem casVw_ts_self (l : 𝔸) (V : RA.View 𝔸) (e : Val 𝔸 × RA.View 𝔸) (t : ℕ) :
    (casVw l V e t).ts l = max ((V ⊔ e.2).ts l) (t + 1) :=
  RA.View.sup_pt_ts_self _ _ _

omit [Infinite 𝔸] in
theorem casUpd_smul (π : FinPerm 𝔸) {l : 𝔸} {w w' : Val 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : ((Val 𝔸 ⊕ PUnit.{1}) × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ casUpd l w w' V h) :
    π • x ∈ casUpd (π l) (π • w) (π • w') (π • V) (π • h) :=
  proof_casUpd_smul π hx

omit [Infinite 𝔸] in
theorem xchgUpd_smul (π : FinPerm 𝔸) {l : 𝔸} {w' : Val 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : (Val 𝔸 × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ xchgUpd l w' V h) :
    π • x ∈ xchgUpd (π l) (π • w') (π • V) (π • h) :=
  proof_xchgUpd_smul π hx

omit [Infinite 𝔸] in
theorem unsUpd_smul (π : FinPerm 𝔸) {l : 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : (Val 𝔸 × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ unsUpd l V h) :
    π • x ∈ unsUpd (π l) (π • V) (π • h) :=
  proof_unsUpd_smul π hx

/-- The names of a result of `cas`. -/
theorem casUpd_supp {l : 𝔸} {w w' : Val 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : ((Val 𝔸 ⊕ PUnit.{1}) × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ casUpd l w w' V h) :
    supp (𝔸 := 𝔸) x ⊆ supp (((l, w, w'), V) : (𝔸 × Val 𝔸 × Val 𝔸) × RA.View 𝔸) ∪ supp h :=
  proof_casUpd_supp hx

/-- The names of a result of `xchg`. -/
theorem xchgUpd_supp {l : 𝔸} {w' : Val 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸}
    {x : (Val 𝔸 × RA.View 𝔸) × Hist 𝔸} (hx : x ∈ xchgUpd l w' V h) :
    supp (𝔸 := 𝔸) x ⊆ supp (((l, w'), V) : (𝔸 × Val 𝔸) × RA.View 𝔸) ∪ supp h :=
  proof_xchgUpd_supp hx

/-- The names of a result of `unshare`. -/
theorem unsUpd_supp {l : 𝔸} {V : RA.View 𝔸} {h : Hist 𝔸} {x : (Val 𝔸 × RA.View 𝔸) × Hist 𝔸}
    (hx : x ∈ unsUpd l V h) :
    supp (𝔸 := 𝔸) x ⊆ supp ((l, V) : 𝔸 × RA.View 𝔸) ∪ supp h :=
  proof_unsUpd_supp hx

omit [DecidableEq 𝔸] [Infinite 𝔸] in
/-- `cas` has a result at every history: it may read the last entry. -/
theorem casUpd_nonempty [DecidableEq 𝔸] (l : 𝔸) (w w' : Val 𝔸) (V : RA.View 𝔸) (h : Hist 𝔸) :
    (casUpd l w w' V h).Nonempty :=
  proof_casUpd_nonempty l w w' V h

omit [Infinite 𝔸] in
/-- `xchg` has a result at every history: it may read the last entry. -/
theorem xchgUpd_nonempty (l : 𝔸) (w' : Val 𝔸) (V : RA.View 𝔸) (h : Hist 𝔸) :
    (xchgUpd l w' V h).Nonempty :=
  proof_xchgUpd_nonempty l w' V h

omit [Infinite 𝔸] in
/-- `unshare` has a result at every history: it may read the last entry. -/
theorem unsUpd_nonempty (l : 𝔸) (V : RA.View 𝔸) (h : Hist 𝔸) : (unsUpd l V h).Nonempty :=
  proof_unsUpd_nonempty l V h

theorem step_inl (k : SEOpD16) (a : (RAV.asig 𝔸).Arg k) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨.inl k, a⟩ m = (RAV.mach 𝔸).step ⟨k, a⟩ m :=
  rfl

/-- `alloc_at` steps as `alloc`. -/
theorem step_allocAt (v : Val 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨.inr .allocAt, (v, V)⟩ m = (RAV.mach 𝔸).step ⟨SEOpD16.alloc, (v, V)⟩ m :=
  rfl

theorem step_cas (l : 𝔸) (w w' : Val 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨.inr .cas, ((l, w, w'), V)⟩ m = acc l V m (casUpd l w w' V) :=
  rfl

theorem step_xchg (l : 𝔸) (w' : Val 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨.inr .xchg, ((l, w'), V)⟩ m = acc l V m (xchgUpd l w' V) :=
  rfl

theorem step_unshare (l : 𝔸) (V : RA.View 𝔸) (m : Mem 𝔸) :
    (mach 𝔸).step ⟨.inr .unshare, (l, V)⟩ m = acc l V m (unsUpd l V) :=
  rfl

/-- The restriction of the machine to the kinds of step 1 is the machine of step 1. -/
theorem restrict_incl : (mach 𝔸).restrict (incl 𝔸) = RAV.mach 𝔸 :=
  proof_restrict_incl

/-! ## What an outcome of `cas`, of `xchg` and of `unshare` is -/

/-- A `cas` that does not fault: the location has a history, and the view has seen its first
entry. -/
theorem cas_ne_none {l : 𝔸} {w w' : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨.inr .cas, ((l, w, w'), V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l :=
  proof_cas_ne_none h0

/-- An `xchg` that does not fault: the location has a history, and the view has seen its first
entry. -/
theorem xchg_ne_none {l : 𝔸} {w' : Val 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨.inr .xchg, ((l, w'), V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l :=
  proof_xchg_ne_none h0

/-- An `unshare` that does not fault: the location has a history, and the view has seen its
first entry. -/
theorem unshare_ne_none {l : 𝔸} {V : RA.View 𝔸} {m : Mem 𝔸}
    (h0 : (mach 𝔸).step ⟨.inr .unshare, (l, V)⟩ m ≠ none) :
    ∃ h, m.val l = some ⟨h⟩ ∧ h.firstTs ≤ V.ts l :=
  proof_unshare_ne_none h0

/-- An outcome of `cas`: an entry `e` at `t` that the view may read.  Either its value is not `w`:
the result is `ιl` of it, the view is `V ⊔ vw(e)` and the memory is as it was.  Or its value is
`w` and `t + 1` is free: the result is `ιr ()`, the view is `V' = V ⊔ vw(e) ⊔ [l ↦ t + 1]`, and
the history has the new entry `(t + 1, w', V')`. -/
theorem cas_mem {l : 𝔸} {w w' : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸}
    {B : Finset 𝔸} {b : Val 𝔸 ⊕ PUnit.{1}}
    {O : Set (Res 𝔸 (((Val 𝔸 ⊕ PUnit.{1}) × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨.inr .cas, ((l, w, w'), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ t e, h.Reads (V.ts l) t e ∧
      ((e.1 ≠ w ∧ b = Sum.inl e.1 ∧ V' = V ⊔ e.2 ∧ m' = m) ∨
        (e.1 = w ∧ h.msg (t + 1) = none ∧ b = Sum.inr PUnit.unit ∧ V' = casVw l V e t ∧
          m' = m.insert l ⟨h.add (t + 1) (Nat.succ_pos t) (w', V')⟩)) :=
  proof_cas_mem e hstep hmem hsub

/-- An outcome of `xchg`: an entry `e` at `t` that the view may read, with `t + 1` free.  The
result is its value, the view is `V' = V ⊔ vw(e) ⊔ [l ↦ t + 1]`, and the history has the new entry
`(t + 1, w', V')`. -/
theorem xchg_mem {l : 𝔸} {w' : Val 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸}
    {B : Finset 𝔸} {b : Val 𝔸} {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))}
    (e : m.val l = some ⟨h⟩) (hstep : (mach 𝔸).step ⟨.inr .xchg, ((l, w'), V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ t e, h.Reads (V.ts l) t e ∧ h.msg (t + 1) = none ∧ b = e.1 ∧
      V' = casVw l V e t ∧ m' = m.insert l ⟨h.add (t + 1) (Nat.succ_pos t) (w', V')⟩ :=
  proof_xchg_mem e hstep hmem hsub

/-- An outcome of `unshare`: an entry `e` at `t` that the view may read, with `t + 1` free.  The
result is its value, and the location has the one entry `(t', val(e), V')`, with `t'` above the
history and above `(V ⊔ vw(e))(l)`, where `V' = (V ⊔ vw(e))[l ↦ t']`. -/
theorem unshare_mem {l : 𝔸} {V V' : RA.View 𝔸} {m m' : Mem 𝔸} {h : Hist 𝔸} {B : Finset 𝔸}
    {b : Val 𝔸} {O : Set (Res 𝔸 ((Val 𝔸 × RA.View 𝔸) × Mem 𝔸))} (e : m.val l = some ⟨h⟩)
    (hstep : (mach 𝔸).step ⟨.inr .unshare, (l, V)⟩ m = some O)
    (hmem : Res.mk B ((b, V'), m') ∈ O) (hsub : B ⊆ supp ((b, V'), m')) :
    h.firstTs ≤ V.ts l ∧ B = ∅ ∧ ∃ t e t', ∃ ht' : 0 < t', h.Reads (V.ts l) t e ∧
      h.msg (t + 1) = none ∧ (V ⊔ e.2).ts l < t' ∧ h.lastTs < t' ∧ b = e.1 ∧
      V' = (V ⊔ e.2).set l t' ∧ m' = wr m l t' ht' e.1 (V ⊔ e.2) :=
  proof_unshare_mem e hstep hmem hsub

/-! ## (A1): the machine is equivariant -/

/-- The machine is equivariant. -/
theorem equivariant : (mach 𝔸).Equivariant :=
  proof_equivariant

/-! ## (A1): the machine invents no name -/

/-- The machine invents no name. -/
theorem noInvent : (mach 𝔸).NoInvent :=
  proof_noInvent

/-! ## (A1): no action blocks -/

/-- No action of the machine blocks. -/
theorem not_blocked (a : (asigV 𝔸).Act) (m : Mem 𝔸) : (mach 𝔸).step a m ≠ some ∅ :=
  proof_not_blocked a m

/-! ## (A1): every action is local -/

theorem localAct_inl (k : SEOpD16) (arg : (RAV.asig 𝔸).Arg k) : (mach 𝔸).LocalAct ⟨.inl k, arg⟩ :=
  proof_localAct_inl k arg

theorem localAct_allocAt (v : Val 𝔸) (V : RA.View 𝔸) :
    (mach 𝔸).LocalAct ⟨.inr .allocAt, (v, V)⟩ :=
  proof_localAct_allocAt v V

theorem localAct_cas (l : 𝔸) (w w' : Val 𝔸) (V : RA.View 𝔸) :
    (mach 𝔸).LocalAct ⟨.inr .cas, ((l, w, w'), V)⟩ :=
  proof_localAct_cas l w w' V

theorem localAct_xchg (l : 𝔸) (w' : Val 𝔸) (V : RA.View 𝔸) :
    (mach 𝔸).LocalAct ⟨.inr .xchg, ((l, w'), V)⟩ :=
  proof_localAct_xchg l w' V

theorem localAct_unshare (l : 𝔸) (V : RA.View 𝔸) : (mach 𝔸).LocalAct ⟨.inr .unshare, (l, V)⟩ :=
  proof_localAct_unshare l V

/-- Every action of the machine, at every view, is local. -/
theorem localAct : ∀ a : (asigV 𝔸).Act, (mach 𝔸).LocalAct a :=
  proof_localAct

/-! ## (A1): the view grows -/

/-- A step of the machine does not lower the view. -/
theorem view_le (k : (asig 𝔸).Kind) (v : (asig 𝔸).Arg k) (V : RA.View 𝔸) (m : Mem 𝔸)
    (B : Finset 𝔸) (b : (asig 𝔸).Ret k) (V' : RA.View 𝔸) (m' : Mem 𝔸)
    (hs : (mach 𝔸).ActStep (⟨k, (v, V)⟩ : (asigV 𝔸).Act) m B (b, V') m') : V ≤ V' :=
  proof_view_le k v V m B b V' m' hs

end Atomic

end RAV

end SSA
