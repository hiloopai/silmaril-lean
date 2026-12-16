module

import Silmaril.SSA.OuterSoundness.RA.Thms

/-! Clients of the release/acquire comparison for Neel Krishnaswami's SSA.
See `NOTICES/KrishnaswamiSSA`. -/

open SSA SSA.Nom SSA.SepAlg SSA.Ref SSA.Std SSA.RAModelBridge SSA.OuterSoundness.RA
open scoped SSA.ProdAlg

local instance : SepAlg (Tok ℤ (thr ℤ).Fml) :=
  (inferInstance : NomSepAlg ℤ (Tok ℤ (thr ℤ).Fml)).toSepAlg

variable {m : Memory ℤ} (hw : m.WF)
include hw

example : Returns 0 (startAt 0 (prog3.den PUnit.unit) m) (Res.mk ∅ (Val.num 7, m.heap)) :=
  allocator_returns 0 hw

example : ∃ B d, Exits 0 (startAt 0 (serial1.den PUnit.unit) m) B (Val.num 1) d :=
  (serial_value 0 hw).1

example (o : Res ℤ (Val ℤ × Heap ℤ)) :
    SpinReturns 0 (Spin.encode (startAt 0 (prog1.den PUnit.unit) m)) o ↔
      SpinReturns 0 (Spin.encode (startAt 0 (serial1.den PUnit.unit) m)) o :=
  (serialize 0 hw).encode.2.2 o

example :
    let a := startAt 0 ((privateLock (exit7 (Γ := []))).den PUnit.unit) m
    let b := startAt 0 ((exit7 (Γ := [])).den PUnit.unit) m
    out 0 a = out 0 b ∧ Spin.Diverges 0 (Spin.encode a) ∧ ¬ Spin.Diverges 0 (Spin.encode b) :=
  ⟨(lock_erasure 0 hw).outcomes, spin_separates 0 m⟩

example {B : Finset ℤ} {d : Spin.State ℤ (Val ℤ)}
    (run : Spin.Run 0 (Spin.encode (startAt 0 ((privateLock prog2).den PUnit.unit) m)) B d) :
    ∃ B' x e, Spin.Exits 0 d B' x e := by
  have h := shared_lock_total 0 hw
  rw [← Spin.decode_encode (startAt 0 ((privateLock prog2).den PUnit.unit) m)] at h
  exact Spin.completion h run

-- The equation may sit under binders, including in a child.
omit hw in
example {Γ : Ctx sig} {l k : sig.LTy} {L : LTyR (thr ℤ).parts Γ l}
    {r t : CTm (thr ℤ) Γ l .reg} {P : CAssn (thr ℤ) Γ}
    {R : CRule → Prop} {b : Bool} {M : LTyR (thr ℤ).parts [] k} {F : CAssn (thr ℤ) []}
    {C : CCtx (thr ℤ) Γ l [] k .reg} {h g : Heap ℤ} {o : Obs}
    (eq : CDer (specs ℤ) (eff ℤ) (ax ℤ) (.eqReg b L r t P))
    (ctx : CCtxDer (specs ℤ) (eff ℤ) (ax ℤ) R L P (.reg M C F))
    (e : Entry 0 m h g) (hp : ((h, emp), o) ∈ F.sat PUnit.unit) :
    Agreement 0 (startAt 0 ((C.plug r).den PUnit.unit) m)
      (startAt 0 ((C.plug t).den PUnit.unit) m) :=
  regions (context eq ctx) e hp ((supp_subset (t := ∅) fun _ _ => rfl).trans (Finset.empty_subset _))
