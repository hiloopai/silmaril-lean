module

public import Silmaril.SSA.Krishnaswami.Model.RACurrent.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Model.RACurrent

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Model/RACurrent.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

namespace SSA

open Nom SepAlg

namespace RA

variable {𝔸 𝕍 : Type} [DecidableEq 𝔸] [Nominal 𝔸 𝕍]

omit [Nominal 𝔸 𝕍] in
theorem Fits.sup {w : Store 𝔸 𝕍} {V V' : View 𝔸} (h : Fits w V) (h' : Fits w V') :
    Fits w (V ⊔ V') :=
  Fits.proof_sup h h'

/-! ## A step on two cells, the first a view -/

section Out

variable {k₁ k₂ : 𝔸} {w : Store 𝔸 𝕍} {o₂ : Option (Cell 𝔸 𝕍)} {V₁ : View 𝔸}

omit [Nominal 𝔸 𝕍] in
/-- The histories after such a step. -/
theorem hist_of_out {y : 𝔸} {H : Hist 𝔸 𝕍}
    (e : ((w.put k₂ o₂).put k₁ (some (.view V₁))).val y = some (.hist H)) :
    y ≠ k₁ ∧ ((y = k₂ ∧ o₂ = some (.hist H)) ∨ (y ≠ k₂ ∧ w.val y = some (.hist H))) :=
  proof_hist_of_out e

omit [Nominal 𝔸 𝕍] in
/-- A view fits the state after, if it fits the histories that are kept and the new one. -/
theorem fits_out {V' : View 𝔸}
    (h₁ : ∀ y H, y ≠ k₁ → y ≠ k₂ → w.val y = some (.hist H) → H.msg (V'.ts y) ≠ none)
    (h₂ : ∀ H', o₂ = some (.hist H') → H'.msg (V'.ts k₂) ≠ none) :
    Fits ((w.put k₂ o₂).put k₁ (some (.view V₁))) V' :=
  proof_fits_out h₁ h₂

omit [Nominal 𝔸 𝕍] in
/-- A view that fits the state before fits the state after, if the history only grows. -/
theorem Fits.out {c₂ : Cell 𝔸 𝕍} (e₂ : w.val k₂ = some c₂)
    (hgrow : ∀ H', o₂ = some (.hist H') →
      ∃ H, c₂ = .hist H ∧ ∀ t, H.msg t ≠ none → H'.msg t ≠ none)
    {V' : View 𝔸} (h : Fits w V') : Fits ((w.put k₂ o₂).put k₁ (some (.view V₁))) V' :=
  Fits.proof_out e₂ hgrow h

omit [Nominal 𝔸 𝕍] in
/-- Such a step keeps `WF`, if the history only grows and the new views fit. -/
theorem WF.out (hw : WF w) {c₂ : Cell 𝔸 𝕍} (e₂ : w.val k₂ = some c₂)
    (hgrow : ∀ H', o₂ = some (.hist H') →
      ∃ H, c₂ = .hist H ∧ ∀ t, H.msg t ≠ none → H'.msg t ≠ none)
    (hV₁ : Fits ((w.put k₂ o₂).put k₁ (some (.view V₁))) V₁)
    (ho₂ : ∀ c₂' V', o₂ = some c₂' → c₂'.HasView V' →
      Fits ((w.put k₂ o₂).put k₁ (some (.view V₁))) V') :
    WF ((w.put k₂ o₂).put k₁ (some (.view V₁))) :=
  WF.proof_out hw e₂ hgrow hV₁ ho₂

omit [Nominal 𝔸 𝕍] in
/-- A step that keeps or drops the second cell, and whose new view fits the state before. -/
theorem WF.out_keep (hw : WF w) {c₂ : Cell 𝔸 𝕍} (e₂ : w.val k₂ = some c₂)
    (ho : o₂ = some c₂ ∨ o₂ = none) (hV₁ : Fits w V₁) :
    WF ((w.put k₂ o₂).put k₁ (some (.view V₁))) :=
  WF.proof_out_keep hw e₂ ho hV₁

omit [Nominal 𝔸 𝕍] in
/-- A step that adds a message at `t` to the history at `x`, with the view `V₀[x ↦ t]`, which
becomes the view of the thread. -/
theorem WF.out_write {τ x : 𝔸} (hw : WF w) {H : Hist 𝔸 𝕍}
    (e₂ : w.val x = some (.hist H)) {V₀ : View 𝔸} (hV₀ : Fits w V₀) (t : ℕ) (v : 𝕍) :
    WF ((w.put x (some (.hist (H.add t (v, V₀.set x t))))).put τ (some (.view (V₀.set x t)))) :=
  WF.proof_out_write hw e₂ hV₀ t v

end Out

/-! ## The actions keep `WF` -/

omit [Nominal 𝔸 𝕍] in
theorem WF.read {τ x : 𝔸} {w w' : Store 𝔸 𝕍} {b : 𝕍} (hw : WF w)
    (h : Out τ x (readF x) w b w') : WF w' :=
  WF.proof_read hw h

omit [Nominal 𝔸 𝕍] in
theorem WF.write {τ x : 𝔸} {v : 𝕍} {w w' : Store 𝔸 𝕍} {b : Unit} (hw : WF w)
    (h : Out τ x (writeF x v) w b w') : WF w' :=
  WF.proof_write hw h

omit [Nominal 𝔸 𝕍] in
theorem WF.cas {τ x : 𝔸} {v v' : 𝕍} {w w' : Store 𝔸 𝕍} {b : Bool} (hw : WF w)
    (h : Out τ x (casF x v v') w b w') : WF w' :=
  WF.proof_cas hw h

omit [Nominal 𝔸 𝕍] in
theorem WF.join {τ τ' : 𝔸} {w w' : Store 𝔸 𝕍} {b : Unit} (hw : WF w)
    (h : Out τ τ' joinF w b w') : WF w' :=
  WF.proof_join hw h

omit [Nominal 𝔸 𝕍] in
theorem WF.fork {τ l : 𝔸} {w : Store 𝔸 𝕍} {V : View 𝔸} (hw : WF w)
    (e : w.val τ = some (.view V)) : WF (w.put l (some (.view V))) :=
  WF.proof_fork hw e

variable [Infinite 𝔸]

/-- A location at which a view is not `0` is a name of the view. -/
theorem View.ts_ne_zero_mem_supp (V : View 𝔸) {a : 𝔸} (ha : V.ts a ≠ 0) :
    a ∈ supp (𝔸 := 𝔸) V :=
  View.proof_ts_ne_zero_mem_supp V ha

/-- The names of a view of a store are names of the store. -/
theorem supp_hasView {w : Store 𝔸 𝕍} {a : 𝔸} {c : Cell 𝔸 𝕍} {V : View 𝔸}
    (e : w.val a = some c) (hv : c.HasView V) : supp (𝔸 := 𝔸) V ⊆ supp w :=
  proof_supp_hasView e hv

/-- A view of a store is `0` at a name that is new for the store. -/
theorem hasView_ts_zero {w : Store 𝔸 𝕍} {a l : 𝔸} {c : Cell 𝔸 𝕍} {V : View 𝔸}
    (e : w.val a = some c) (hv : c.HasView V) (hl : l ∉ supp (𝔸 := 𝔸) w) : V.ts l = 0 :=
  proof_hasView_ts_zero e hv hl

theorem WF.alloc {τ l : 𝔸} {v : 𝕍} {w : Store 𝔸 𝕍} {V : View 𝔸} (hw : WF w)
    (e : w.val τ = some (.view V)) (hl : l ∉ supp (𝔸 := 𝔸) w) :
    WF (w.put l (some (.hist (Hist.empty.add 0 (v, V))))) :=
  WF.proof_alloc hw e hl

/-- Every step of the machine keeps `WF`. -/
theorem _root_.SSA.ra_wf_step {a : (raSig 𝔸 𝕍).Act} {w w' : Store 𝔸 𝕍}
    {O : Set (Res 𝔸 ((raSig 𝔸 𝕍).Ret a.kind × Store 𝔸 𝕍))} {Bs : Finset 𝔸}
    {b : (raSig 𝔸 𝕍).Ret a.kind} (hw : WF w) (hstep : (raMachine 𝔸 𝕍).step a w = some O)
    (hmem : Res.mk Bs (b, w') ∈ O) (hsub : Bs ⊆ supp (b, w')) (hda : Disjoint Bs (supp a))
    (hdw : Disjoint Bs (supp w)) : WF w' :=
  _root_.SSA.proof_ra_wf_step hw hstep hmem hsub hda hdw

/-- Every run keeps `WF`. -/
theorem WF.reaches {X : Type} [Nominal 𝔸 X] {c c' : Tree (raSig 𝔸 𝕍).R X} {w w' : Store 𝔸 𝕍}
    (h : (raMachine 𝔸 𝕍).Reaches c w c' w') (hw : WF w) : WF w' :=
  WF.proof_reaches h hw

/-- If views come from messages, a `read` by a thread that has a view, of a location that has a
history, does not fault: (I0). -/
theorem read_ne_none_of_wf {τ x : 𝔸} {w : Store 𝔸 𝕍} {V : View 𝔸} {H : Hist 𝔸 𝕍} (hw : WF w)
    (e₁ : w.val τ = some (.view V)) (e₂ : w.val x = some (.hist H)) :
    (raMachine 𝔸 𝕍).step ⟨RKind.read, (τ, x)⟩ w ≠ none :=
  proof_read_ne_none_of_wf hw e₁ e₂

/-! ## A current view -/

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
/-- A `read` by a current view returns the value of the last message, and the view stays
current. -/
theorem Current.read {τ x : 𝔸} {w w' : Store 𝔸 𝕍} {b : 𝕍} (hw : WF w) (hc : Current w τ)
    (h : Out τ x (readF x) w b w') :
    (∃ H T Vm, w.val x = some (.hist H) ∧ H.Last T ∧ H.msg T = some (b, Vm)) ∧ Current w' τ :=
  Current.proof_read hw hc h

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
/-- A `write` by a current view keeps it current. -/
theorem Current.write {τ x : 𝔸} {v : 𝕍} {w w' : Store 𝔸 𝕍} {b : Unit} (hc : Current w τ)
    (h : Out τ x (writeF x v) w b w') : Current w' τ :=
  Current.proof_write hc h

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
/-- A `write` by another view of the same part does not keep a view current.  The part has
one location and two views that are current; after a `write` by `σ`, the view of `τ` is not. -/
theorem write_other_not_current {τ σ x : 𝔸} (h₁ : τ ≠ σ) (h₂ : τ ≠ x) (h₃ : σ ≠ x) (v : 𝕍) :
    ∃ w w' : Store 𝔸 𝕍, WF w ∧ Current w τ ∧ Current w σ ∧ Out σ x (writeF x v) w () w' ∧
      ¬ Current w' τ :=
  proof_write_other_not_current h₁ h₂ h₃ v

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
/-- After a `fork` by a current view, both views are current. -/
theorem Current.fork {τ l : 𝔸} {w : Store 𝔸 𝕍} {V : View 𝔸} (hc : Current w τ)
    (e : w.val τ = some (.view V)) (hl : w.val l = none) :
    Current (w.put l (some (.view V))) τ ∧ Current (w.put l (some (.view V))) l :=
  Current.proof_fork hc e hl

omit [Infinite 𝔸] [Nominal 𝔸 𝕍] in
/-- After a `join`, the view is current if one of the two was. -/
theorem Current.join {τ τ' : 𝔸} {w w' : Store 𝔸 𝕍} {b : Unit} (hw : WF w)
    (hc : Current w τ ∨ Current w τ') (h : Out τ τ' joinF w b w') : Current w' τ :=
  Current.proof_join hw hc h

/-- An `alloc` by a current view keeps it current. -/
theorem Current.alloc {τ l : 𝔸} {v : 𝕍} {w : Store 𝔸 𝕍} {V : View 𝔸} (hc : Current w τ)
    (e : w.val τ = some (.view V)) (hl : l ∉ supp (𝔸 := 𝔸) w) :
    Current (w.put l (some (.hist (Hist.empty.add 0 (v, V))))) τ :=
  Current.proof_alloc hc e hl

end RA

end SSA
