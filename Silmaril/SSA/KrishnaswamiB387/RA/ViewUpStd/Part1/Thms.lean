module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUpStd.Defs
import Silmaril.Proofs.SSA.KrishnaswamiB387.RA.ViewUpStd.Part1

/- Neel Krishnaswami · ssa-v2 · lean/SSA/RA/ViewUpStd.lean
   Revision b38772309c535fd1b8fd0c80639f50b3617641aa. See docs/ssa/guides/ssa-krishnaswami-b387.md. -/

@[expose] public section

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace RAV

open _root_.SSA.Std (SEOpD16)

variable {𝔸 : Type}

namespace Hist

/-- A history with one entry is below the history with the entry at a larger view. -/
theorem Le.one (t : ℕ) (ht : 0 < t) (v : Val 𝔸) {W W' : RA.View 𝔸} (hW : W ≤ W') :
    (one t ht (v, W)).Le (one t ht (v, W')) :=
  Le.proof_one t ht v hW

variable [DecidableEq 𝔸] [Infinite 𝔸]

/-- A history with larger views has the names. -/
theorem Le.supp_subset {h h' : Hist 𝔸} (hl : h.Le h') : supp (𝔸 := 𝔸) h ⊆ supp h' :=
  Le.proof_supp_subset hl

end Hist

theorem cLe_refl (x : Option (Excl (Hist 𝔸))) : CLe x x :=
  proof_cLe_refl x

theorem cLe_none_left {y : Option (Excl (Hist 𝔸))} : CLe none y ↔ y = none :=
  proof_cLe_none_left

theorem cLe_none_right {x : Option (Excl (Hist 𝔸))} : CLe x none ↔ x = none :=
  proof_cLe_none_right

theorem cLe_some_left {c : Excl (Hist 𝔸)} {y : Option (Excl (Hist 𝔸))} :
    CLe (some c) y ↔ ∃ c', y = some c' ∧ c.val.Le c'.val :=
  proof_cLe_some_left

theorem MLe.refl (m : Mem 𝔸) : MLe m m := fun l => cLe_refl (m.val l)

theorem MLe.some {m m' : Mem 𝔸} (hm : MLe m m') {l : 𝔸} {h : Hist 𝔸} (e : m.val l = some ⟨h⟩) :
    ∃ h', m'.val l = some ⟨h'⟩ ∧ h.Le h' :=
  MLe.proof_some hm e

theorem MLe.none {m m' : Mem 𝔸} (hm : MLe m m') (l : 𝔸) : m.val l = none ↔ m'.val l = none :=
  MLe.proof_none hm l

theorem MLe.dom {m m' : Mem 𝔸} (hm : MLe m m') : m.dom = m'.dom :=
  MLe.proof_dom hm

/-- A larger memory has the same erasure: the last values are the same. -/
theorem MLe.erase {m m' : Mem 𝔸} (hm : MLe m m') : erase m = erase m' :=
  MLe.proof_erase hm

section Join

variable [DecidableEq 𝔸] [Infinite 𝔸]

theorem MLe.eq_emp {m : Mem 𝔸} (hm : MLe emp m) : m = emp :=
  FMap.ext_val (funext fun l => cLe_none_left.1 (hm l))

theorem MLe.split {a b m m' : Mem 𝔸} (hm : MLe m m') (hj : Join a b m) :
    ∃ a' b', Join a' b' m' ∧ MLe a a' ∧ MLe b b' :=
  MLe.proof_split hm hj

theorem MLe.join {a a' b m' : Mem 𝔸} (ha : MLe a a') (hj : Join a' b m') :
    ∃ m, Join a b m ∧ MLe m m' :=
  MLe.proof_join ha hj

theorem MLe.cancel {a a' g m m' : Mem 𝔸} (hj : Join a g m) (hj' : Join a' g m')
    (hm : MLe m m') : MLe a a' :=
  MLe.proof_cancel hj hj' hm

omit [Infinite 𝔸] in
/-- The memories after the same write, at a view and at a larger view. -/
theorem MLe.wr {m m' : Mem 𝔸} (hm : MLe m m') {V V' : RA.View 𝔸} (hV : V ≤ V') (l : 𝔸) (t : ℕ)
    (ht : 0 < t) (v : Val 𝔸) : MLe (wr m l t ht v V) (wr m' l t ht v V') :=
  MLe.proof_wr hm hV l t ht v

omit [Infinite 𝔸] in
theorem MLe.remove {m m' : Mem 𝔸} (hm : MLe m m') (l : 𝔸) :
    MLe (FMap.erase m l) (FMap.erase m' l) :=
  MLe.proof_remove hm l

end Join

variable [DecidableEq 𝔸] [Infinite 𝔸]

omit [Infinite 𝔸] in
theorem set_mono {V V' : RA.View 𝔸} (hV : V ≤ V') (l : 𝔸) (t : ℕ) : V.set l t ≤ V'.set l t :=
  proof_set_mono hV l t

/-- A larger memory has the names. -/
theorem MLe.supp_subset {m m' : Mem 𝔸} (hm : MLe m m') : supp (𝔸 := 𝔸) m ⊆ supp m' :=
  MLe.proof_supp_subset hm

/-! ## The machine at a larger view, from a larger memory -/

section Steps

variable {V V' : RA.View 𝔸} {m m' : Mem 𝔸}

theorem nofault_read {l : 𝔸} (hV : V ≤ V') (hm : MLe m m')
    (h0 : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m ≠ none) :
    (mach 𝔸).step ⟨SEOpD16.read, (l, V')⟩ m' ≠ none :=
  proof_nofault_read hV hm h0

/-- A `read` at a larger view returns the same value, and the join of larger views. -/
theorem up_read {l : 𝔸} {B : Finset 𝔸} {b : Val 𝔸} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m') (h0 : (mach 𝔸).step ⟨SEOpD16.read, (l, V)⟩ m ≠ none)
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.read, (l, V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.read, (l, V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' :=
  proof_up_read hV hm h0 hstep

theorem nofault_write {l : 𝔸} {v : Val 𝔸} (hV : V ≤ V') (hm : MLe m m')
    (h0 : (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m ≠ none) :
    (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V')⟩ m' ≠ none :=
  proof_nofault_write hV hm h0

/-- A `write` at a larger view takes a timestamp that the write at the view can take, and leaves a
message with a larger view. -/
theorem up_write {l : 𝔸} {v : Val 𝔸} {B : Finset 𝔸} {b : PUnit} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m') (h0 : (mach 𝔸).step ⟨SEOpD16.write, ((l, v), V)⟩ m ≠ none)
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.write, ((l, v), V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.write, ((l, v), V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' :=
  proof_up_write hV hm h0 hstep

/-- An `alloc` at a larger view takes a name that is new to the memory and the view below. -/
theorem up_alloc {v : Val 𝔸} {B : Finset 𝔸} {b : 𝔸} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m')
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.alloc, (v, V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.alloc, (v, V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' :=
  proof_up_alloc hV hm hstep

theorem nofault_free {l : 𝔸} (hV : V ≤ V') (hm : MLe m m')
    (h0 : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m ≠ none) :
    (mach 𝔸).step ⟨SEOpD16.free, (l, V')⟩ m' ≠ none :=
  proof_nofault_free hV hm h0

theorem up_free {l : 𝔸} {B : Finset 𝔸} {b : PUnit} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m') (h0 : (mach 𝔸).step ⟨SEOpD16.free, (l, V)⟩ m ≠ none)
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.free, (l, V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.free, (l, V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' :=
  proof_up_free hV hm h0 hstep

theorem up_flip {u : PUnit} {B : Finset 𝔸} {b : PUnit ⊕ PUnit} {V₁' : RA.View 𝔸} {m₁' : Mem 𝔸}
    (hV : V ≤ V') (hm : MLe m m')
    (hstep : (mach 𝔸).ActStep (⟨SEOpD16.flip, (u, V')⟩ : (asig 𝔸).Act) m' B (b, V₁') m₁') :
    ∃ V₁ m₁, (mach 𝔸).ActStep (⟨SEOpD16.flip, (u, V)⟩ : (asig 𝔸).Act) m B (b, V₁) m₁ ∧
      V₁ ≤ V₁' ∧ MLe m₁ m₁' :=
  proof_up_flip hV hm hstep

end Steps

/-! ## The order of the RA machine -/

variable (𝔸) in
/-- **The order of message views** of the RA machine over the standard machine. -/
noncomputable def msgOrder : (over 𝔸).MsgOrder where
  le := MLe
  refl := MLe.refl
  le_emp := MLe.eq_emp
  supp_le := MLe.supp_subset
  erase_le := MLe.erase
  split := MLe.split
  join := MLe.join
  cancel := MLe.cancel
  nofault := by exact proof_msgOrder_nofault
  noblock := by
    intro k v V V' m m' _ _ _ _
    exact not_blocked _ m'
  step := by exact proof_msgOrder_step

/-- **RA-safety at the RA machine is monotone in the view**, among the views that are current for
the part, if the meaning of the formulas and the postconditions are closed under a larger view of
the thread and larger message views of the part, where the view is current for the part
(`MsgOrder.Up`), and a part of a formula at a view has that view current. -/
theorem rSafeD_mono_view_std {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]
    {semR : RSem 𝔸 (Mem 𝔸) Fml}
    (hcur : ∀ (P : Fml) (V : RA.View 𝔸) (q : Part 𝔸 (Mem 𝔸) Fml), q ∈ semR P V → Cur V q.1)
    (hsem : ∀ (P : Fml) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 (Mem 𝔸) Fml),
      (msgOrder 𝔸).Up V₁ V₂ q₁ q₂ → q₁ ∈ semR P V₁ → q₂ ∈ semR P V₂)
    {Q : RPostQ 𝔸 (Mem 𝔸) Fml X} {Sp : RPostS 𝔸 (Mem 𝔸) Fml}
    (hQ : ∀ D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → (msgOrder 𝔸).Up V₁ V₂ q₁ q₂ → (x, V₁, q₁) ∈ Q D₁ →
      (x, V₂, q₂) ∈ Q D₂)
    (hSp : ∀ D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → (msgOrder 𝔸).Up V₁ V₂ q₁ q₂ → (V₁, q₁) ∈ Sp D₁ →
      (V₂, q₂) ∈ Sp D₂)
    {D : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
    {p : Part 𝔸 (Mem 𝔸) Fml} (hs : RSafeD (mach 𝔸) semR Q Sp D V c p) (hV : V ≤ V')
    (hV' : supp (𝔸 := 𝔸) V' ⊆ D) (hc : Cur V' p.1) : RSafeD (mach 𝔸) semR Q Sp D V' c p :=
  (msgOrder 𝔸).rSafeD_mono_view hcur hsem hQ hSp hs hV hV' hc

/-- **RA-safety with levels at the RA machine is monotone in the view**, under the same closure. -/
theorem rSafeDTot_mono_view_std {Fml : Type} [Nominal 𝔸 Fml] {X : Type} [Nominal 𝔸 X]
    {tot : Prop} {semR : RSem 𝔸 (Mem 𝔸) Fml} {lvl : Fml → ℕ}
    (hcur : ∀ (P : Fml) (V : RA.View 𝔸) (q : Part 𝔸 (Mem 𝔸) Fml), q ∈ semR P V → Cur V q.1)
    (hsem : ∀ (P : Fml) (V₁ V₂ : RA.View 𝔸) (q₁ q₂ : Part 𝔸 (Mem 𝔸) Fml),
      (msgOrder 𝔸).Up V₁ V₂ q₁ q₂ → q₁ ∈ semR P V₁ → q₂ ∈ semR P V₂)
    {Q : RPostQT 𝔸 (Mem 𝔸) Fml X} {Sp : RPostST 𝔸 (Mem 𝔸) Fml}
    (hQ : ∀ O D₁ D₂ x V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → (msgOrder 𝔸).Up V₁ V₂ q₁ q₂ →
      (x, V₁, q₁) ∈ Q O D₁ → (x, V₂, q₂) ∈ Q O D₂)
    (hSp : ∀ O D₁ D₂ V₁ V₂ q₁ q₂, D₁ ⊆ D₂ → (msgOrder 𝔸).Up V₁ V₂ q₁ q₂ →
      (V₁, q₁) ∈ Sp O D₁ → (V₂, q₂) ∈ Sp O D₂)
    {D : Finset 𝔸} {V V' : RA.View 𝔸} {c : Tree (thrSigF 𝔸 Fml (Std.asigD16 𝔸)).R X}
    {p : Part 𝔸 (Mem 𝔸) Fml} {m : WithTop ℕ} {O : Finset ℕ}
    (hs : RSafeDTot (mach 𝔸) tot semR lvl Q Sp D V c p m O) (hV : V ≤ V')
    (hV' : supp (𝔸 := 𝔸) V' ⊆ D) (hc : Cur V' p.1) :
    RSafeDTot (mach 𝔸) tot semR lvl Q Sp D V' c p m O :=
  (msgOrder 𝔸).rSafeDTot_mono_view hcur hsem hQ hSp hs hV hV' hc

end RAV

end SSA
