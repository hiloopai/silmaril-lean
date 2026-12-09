module

public import Silmaril.Cerberus.Bmc.ConcreteRC11.V2.Defs

/-!
# Lemmas: V2 ordinary completion → CAT set membership

## Coverage

**Gate lemmas** (`mk?_eq_none_of_not_ordinary`, `mk?_eq_some_of_ordinary`):
confirm that the classifier gate in `mk?` declines non-ordinary commands and
returns the full concrete `OrdinaryCompletion` on acceptance.

**CAT-set membership** (`inSet_r_of_read`, `inSet_w_of_write`,
`inSet_f_of_barrier`, `not_inSet_w_of_read`, `not_inSet_r_of_write`):
form-mapping properties.  These hold for all `OrdinaryCompletion` values —
the `isOrdinary` predicate is evidence of the caller's gate, not of CAT
consistency.  Candidate consistency (po, rf, co, etc.) is separate and
not claimed here.

**C order-set membership** (`inSet_sc_of_seqCst_read`, etc.): membership in
the order-annotated CAT sets for specific C orders.

**Fence-kind renaming** (`compFenceProj_form_eq`, `compFenceProj_form_eq_all`):
barrier forms are preserved under `Fence.fenceFunctor` morphisms.

**`SuccessReply` extraction** (`ofReadReply`, `ofWriteReply`, `ofBarrierReply`):
construct a `SuccessReply` from an actual `V2.Reply`, returning `none` for aborts.

All proofs are definitional (`simp`, `rfl`, or one-line delegation);
no `sorry`, no new `axiom`.
-/

@[expose] public section

namespace Silmaril.Cerberus.Bmc.ConcreteRC11.V2

open Machine.MemInterface.V2 (Config Cmd MemRequest ReadResult Reply)
open Machine.MemInterface.FenceKind (FenceKindCat)
open Machine.MemInterface.V2.Fence (BaseConfig)

variable {cfg : Config}

/-! ## SuccessReply extraction helpers -/

/-- Extract a `SuccessReply` for a `read` from a `V2.Reply`:
takes the `Except.ok` branch; returns `none` on abort. -/
def SuccessReply.ofReadReply {n nt : ℕ}
    {req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc}
    (r : Reply cfg (.read n nt req)) :
    Option (SuccessReply cfg (.read n nt req)) :=
  match r with
  | .ok result => some result
  | .error _   => none

/-- Extract a `SuccessReply` for a `write` from a `V2.Reply`:
takes the `Except.ok` branch; returns `none` on abort. -/
def SuccessReply.ofWriteReply {n nt : ℕ}
    {req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc}
    {data : Fin n → UInt8} {tags : Fin nt → Bool}
    (r : Reply cfg (.write n nt req data tags)) :
    Option (SuccessReply cfg (.write n nt req data tags)) :=
  match r with
  | .ok _ => some ()
  | .error _ => none

/-- `SuccessReply` for a `barrier` is trivially available:
barriers never abort (`V2.Reply` is `Unit`). -/
def SuccessReply.ofBarrierReply {k : cfg.barrier}
    (_ : Reply cfg (.barrier k)) :
    SuccessReply cfg (.barrier k) := ()

/-! ## Gate lemmas for `mk?` -/

/-- `mk?` returns `none` when the classifier rejects the command. -/
theorem mk?_eq_none_of_not_ordinary {isOrdinary : Cmd cfg → Bool}
    (cmd : Cmd cfg) (sr : SuccessReply cfg cmd)
    (order : Order) (fenceProj : cfg.barrier → Order)
    (h : isOrdinary cmd ≠ true) :
    OrdinaryCompletion.mk? isOrdinary cmd sr order fenceProj = none := by
  simp [OrdinaryCompletion.mk?, h]

/-- `mk?` returns `some` when the classifier accepts the command. -/
theorem mk?_eq_some_of_ordinary {isOrdinary : Cmd cfg → Bool}
    (cmd : Cmd cfg) (sr : SuccessReply cfg cmd)
    (order : Order) (fenceProj : cfg.barrier → Order)
    (h : isOrdinary cmd = true) :
    OrdinaryCompletion.mk? isOrdinary cmd sr order fenceProj =
    some ⟨cmd, sr, h, order, fenceProj⟩ := by
  simp [OrdinaryCompletion.mk?, h]

/-! ### Concrete gate test -/

/-- A command classified as non-ordinary by the constant-false predicate is
always declined, regardless of which command or reply is supplied.
This confirms the gate rejects non-ordinary access classically. -/
theorem mk?_declines_all_when_always_false
    (cmd : Cmd cfg) (sr : SuccessReply cfg cmd)
    (order : Order) (fenceProj : cfg.barrier → Order) :
    OrdinaryCompletion.mk? (fun _ => false) cmd sr order fenceProj = none := by
  simp [OrdinaryCompletion.mk?]

/-! ## CAT R / W / F set membership -/

/-- A V2 `read` command maps to `Form.load`, which lies in the CAT **R** set. -/
theorem inSet_r_of_read {isOrdinary : Cmd cfg → Bool} (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (hOrd : isOrdinary (.read n nt req) = true)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary := ⟨.read n nt req, sr, hOrd, order, fenceProj⟩
    (oc.event thread).inSet .r = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isRead]

/-- A V2 `write` command maps to `Form.store`, which lies in the CAT **W** set. -/
theorem inSet_w_of_write {isOrdinary : Cmd cfg → Bool} (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool)
    (sr : SuccessReply cfg (.write n nt req data tags))
    (hOrd : isOrdinary (.write n nt req data tags) = true)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary :=
      ⟨.write n nt req data tags, sr, hOrd, order, fenceProj⟩
    (oc.event thread).inSet .w = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isWrite]

/-- A V2 `barrier k` command maps to `Form.fence`, which lies in the CAT **F** set. -/
theorem inSet_f_of_barrier {isOrdinary : Cmd cfg → Bool} (k : cfg.barrier)
    (sr : SuccessReply cfg (.barrier k))
    (hOrd : isOrdinary (.barrier k) = true)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary := ⟨.barrier k, sr, hOrd, order, fenceProj⟩
    (oc.event thread).inSet .f = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet]

/-- A V2 `read` is NOT in the CAT **W** set. -/
theorem not_inSet_w_of_read {isOrdinary : Cmd cfg → Bool} (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (hOrd : isOrdinary (.read n nt req) = true)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary := ⟨.read n nt req, sr, hOrd, order, fenceProj⟩
    (oc.event thread).inSet .w = false := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isWrite]

/-- A V2 `write` is NOT in the CAT **R** set. -/
theorem not_inSet_r_of_write {isOrdinary : Cmd cfg → Bool} (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool)
    (sr : SuccessReply cfg (.write n nt req data tags))
    (hOrd : isOrdinary (.write n nt req data tags) = true)
    (order : Order) (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary :=
      ⟨.write n nt req data tags, sr, hOrd, order, fenceProj⟩
    (oc.event thread).inSet .r = false := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet,
        Form.kind, BaseWitness.Kind.isRead]

/-! ## C order-set membership -/

/-- A `read` with `order = .seqCst` lies in the CAT **SC** set. -/
theorem inSet_sc_of_seqCst_read {isOrdinary : Cmd cfg → Bool} (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (hOrd : isOrdinary (.read n nt req) = true)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary := ⟨.read n nt req, sr, hOrd, .seqCst, fenceProj⟩
    (oc.event thread).inSet .sc = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet, Form.order]

/-- A `read` with `order = .acquire` lies in the CAT **ACQ** set. -/
theorem inSet_acq_of_acquire_read {isOrdinary : Cmd cfg → Bool} (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (hOrd : isOrdinary (.read n nt req) = true)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary := ⟨.read n nt req, sr, hOrd, .acquire, fenceProj⟩
    (oc.event thread).inSet .acq = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet, Form.order]

/-- A `write` with `order = .release` lies in the CAT **REL** set. -/
theorem inSet_rel_of_release_write {isOrdinary : Cmd cfg → Bool} (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (data : Fin n → UInt8) (tags : Fin nt → Bool)
    (sr : SuccessReply cfg (.write n nt req data tags))
    (hOrd : isOrdinary (.write n nt req data tags) = true)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary :=
      ⟨.write n nt req data tags, sr, hOrd, .release, fenceProj⟩
    (oc.event thread).inSet .rel = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet, Form.order]

/-- A `read` with `order ≠ .na` lies in the CAT **A** (atomic) set. -/
theorem inSet_a_of_non_na_read {isOrdinary : Cmd cfg → Bool}
    (order : Order) (hna : order ≠ .na) (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (hOrd : isOrdinary (.read n nt req) = true)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary := ⟨.read n nt req, sr, hOrd, order, fenceProj⟩
    (oc.event thread).inSet .a = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet, Form.order,
        bne_iff_ne, hna]

/-- A `read` with `order = .na` lies in the CAT **NA** (non-atomic) set. -/
theorem inSet_na_of_na_read {isOrdinary : Cmd cfg → Bool} (n nt : ℕ)
    (req : MemRequest n nt cfg.addrSize cfg.addrSpace cfg.memAcc)
    (sr : SuccessReply cfg (.read n nt req))
    (hOrd : isOrdinary (.read n nt req) = true)
    (fenceProj : cfg.barrier → Order) (thread : Thread) :
    let oc : OrdinaryCompletion cfg isOrdinary := ⟨.read n nt req, sr, hOrd, .na, fenceProj⟩
    (oc.event thread).inSet .na = true := by
  simp [OrdinaryCompletion.event, OrdinaryCompletion.form, Event.inSet, Form.order]

/-! ## Fence-kind renaming compatibility -/

/-- Barrier form is preserved under a `FenceKindCat.Hom` renaming composed with
a target projection. -/
theorem compFenceProj_form_eq (base : BaseConfig) {K K' : FenceKindCat}
    {isOrdinaryK  : Cmd (base.withBarrier K)  → Bool}
    {isOrdinaryK' : Cmd (base.withBarrier K') → Bool}
    (ρ : K ⟶ K') (proj' : K' → Order) (k : K)
    (sr  : SuccessReply (base.withBarrier K)  (.barrier k))
    (sr' : SuccessReply (base.withBarrier K') (.barrier (ρ.fn k)))
    (hK  : isOrdinaryK  (.barrier k)        = true)
    (hK' : isOrdinaryK' (.barrier (ρ.fn k)) = true)
    (order : Order) :
    (OrdinaryCompletion.form (isOrdinary := isOrdinaryK)
        ⟨.barrier k, sr, hK, order, compFenceProj ρ proj'⟩) =
    (OrdinaryCompletion.form (isOrdinary := isOrdinaryK')
        ⟨.barrier (ρ.fn k), sr', hK', order, proj'⟩) := by
  simp [OrdinaryCompletion.form, compFenceProj]

/-- Pointwise version: barrier forms under `compFenceProj ρ proj'` agree with
the renamed barrier under `proj'` for all `k : K`. -/
theorem compFenceProj_form_eq_all (base : BaseConfig) {K K' : FenceKindCat}
    {isOrdinaryK  : Cmd (base.withBarrier K)  → Bool}
    {isOrdinaryK' : Cmd (base.withBarrier K') → Bool}
    (ρ : K ⟶ K') (proj' : K' → Order) (order : Order) :
    ∀ (k : K)
      (sr  : SuccessReply (base.withBarrier K)  (.barrier k))
      (sr' : SuccessReply (base.withBarrier K') (.barrier (ρ.fn k)))
      (hK  : isOrdinaryK  (.barrier k)        = true)
      (hK' : isOrdinaryK' (.barrier (ρ.fn k)) = true),
      (OrdinaryCompletion.form (isOrdinary := isOrdinaryK)
          ⟨.barrier k, sr, hK, order, compFenceProj ρ proj'⟩) =
      (OrdinaryCompletion.form (isOrdinary := isOrdinaryK')
          ⟨.barrier (ρ.fn k), sr', hK', order, proj'⟩) :=
  fun k sr sr' hK hK' => compFenceProj_form_eq base ρ proj' k sr sr' hK hK' order

end Silmaril.Cerberus.Bmc.ConcreteRC11.V2
