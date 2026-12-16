module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUpTot.Thms
public import Silmaril.SSA.KrishnaswamiDec16.RA.ViewMono.Thms
public import Silmaril.SSA.KrishnaswamiB387.RA.Mem.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUpStd.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

/-!
# Message views on ordinary histories

`SSA.RAV.msgOrder` constructs the RA-D comparison for the standard machine.
The locations, timestamps and values stay fixed. The message views may grow.
-/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type}

namespace Hist

/-- The history `h'` is `h` with larger views: the same timestamps, the same values. -/
def Le (h h' : Hist 𝔸) : Prop :=
  (∀ t, h.msg t = none ↔ h'.msg t = none) ∧
    ∀ t e e', h.msg t = some e → h'.msg t = some e' → e.1 = e'.1 ∧ e.2 ≤ e'.2

theorem Le.refl (h : Hist 𝔸) : h.Le h :=
  ⟨fun _ => Iff.rfl, fun _ e e' he he' => by
    obtain rfl := Option.some.inj (he.symm.trans he')
    exact ⟨rfl, le_rfl⟩⟩

theorem Le.lastTs {h h' : Hist 𝔸} (hl : h.Le h') : h'.lastTs = h.lastTs :=
  lastTs_eq (fun e => h.msg_lastTs_ne ((hl.1 _).2 e)) fun t ht =>
    le_lastTs fun e => ht ((hl.1 t).1 e)

theorem Le.firstTs {h h' : Hist 𝔸} (hl : h.Le h') : h'.firstTs = h.firstTs :=
  firstTs_eq (fun e => h.msg_firstTs_ne ((hl.1 _).2 e)) fun t ht =>
    firstTs_le fun e => ht ((hl.1 t).1 e)

/-- The last entries have the same value, and the view of the second is larger. -/
theorem Le.last {h h' : Hist 𝔸} (hl : h.Le h') : h.lastVal = h'.lastVal ∧ h.lastVw ≤ h'.lastVw := by
  have e' := h'.msg_lastTs
  rw [hl.lastTs] at e'
  exact hl.2 _ _ _ h.msg_lastTs e'

end Hist

/-! ## The order on memories -/

/-- The order on the cells of a memory. -/
def CLe : Option (Excl (Hist 𝔸)) → Option (Excl (Hist 𝔸)) → Prop
  | none, none => True
  | some c, some c' => c.val.Le c'.val
  | _, _ => False

/-- The memory `m'` is `m` with larger message views: the same locations, and at each location
the same timestamps and values. -/
def MLe (m m' : Mem 𝔸) : Prop := ∀ l, CLe (m.val l) (m'.val l)

end RAV

end SSA
