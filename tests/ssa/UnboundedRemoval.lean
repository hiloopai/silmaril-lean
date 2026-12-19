module

public import Silmaril.SSA.UnboundedRemoval.Thms
public import Silmaril.SSA.HavocDerivations.Boundary.Thms
public import Silmaril.SSA.HavocResponse.Thms

/-! # Public clients for exhale exchange and the limits of reset deletion

Independent applications of Neel Krishnaswami's original *ssa-v2* heap.
See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/unbounded-removal.md`.
-/

public section
noncomputable section

namespace SSA.UnboundedRemoval.Client

open Nom Ref SSA.Std HavocDerivations
open scoped ProdAlg

local notation "T" => thr ℕ
local notation "D" => CDer (specs ℕ) (eff ℕ) (ax ℕ)
local notation "spec" => Specs.sp (specs ℕ)

abbrev ctx : Ctx sig := [.base .loc, .base .loc]
abbrev key : Tm sig .pure ctx (.base .loc) := .var .z
abbrev chain : Assn (model ℕ) ctx := chains.wk
abbrev env : (model ℕ).env ctx := (((), 0), 1)

theorem precise : PrecisePart chain := fun γ => chains_determinate γ.1

/-- Keep both addresses fixed. At every positive chain size a
separate cell at key 1 can still contain zero. -/
theorem unbounded (n : ℕ) :
    ∃ h ∈ chain.sat env, h.dom.card = n + 1 ∧
      stPart T (h.union (Heap.single 1 (.num 0))) ∈ (input chain (pt key (numT 0)) .emp).sat env := by
  obtain ⟨h, hc, hn⟩ := chains_size (𝔸 := ℕ) ((), 0) n
  obtain ⟨z, hz⟩ := Finset.exists_notMem (insert 0 h.dom)
  have z0 : 0 ≠ z := fun e => hz (e ▸ Finset.mem_insert_self 0 h.dom)
  let π := FinPerm.swap 1 z
  have c : Chain 0 (π • h) := by
    have d := chain_smul π hc
    rw [show π 0 = 0 from FinPerm.swap_apply_of_ne_of_ne Nat.zero_ne_one z0] at d
    exact d
  have free : 1 ∉ (π • h).dom := by
    rw [Heap.smul_dom, Finset.mem_map]
    rintro ⟨i, hi, e⟩
    have same : i = z := π.toEmbedding.injective (e.trans (FinPerm.swap_apply_right 1 z).symm)
    exact hz (Finset.mem_insert_of_mem (same ▸ hi))
  refine ⟨π • h, c, by simpa only [Heap.smul_dom, Finset.card_map] using hn, ?_⟩
  rw [input_eq, star_emp]
  refine ⟨⟨π • h, Heap.single 1 (.num 0), c, ?_, ?_, rfl⟩, rfl, rfl⟩
  · simp only [mem_pt, key, Std.val_var_z, val_numT, env]
  · rwa [Heap.single_dom, Finset.disjoint_singleton_right]

abbrev target (f : SEOp) (a : Tm sig .pure ctx (sig.esrc f)) (e : Tm sig .pure ctx (spec f).G) :
    LTyR (T).parts ctx (.arr (sig.etrg f)) :=
  .arr _ (liftA T ((spec f).postAt a e)) .none

theorem suffix (f : SEOp) (a : Tm sig .pure ctx (sig.esrc f)) (e : Tm sig .pure ctx (spec f).G) :
    D (.reg .part (target f a e).wk (response (sig.etrg f))
      ((liftA T ((spec f).postAt a e)).star .emp) Fx.none) := by
  rw [star_emp]
  have k := CDer.stoup (Sg := specs ℕ) (𝓔 := eff ℕ) (Ax := ax ℕ) (L := target f a e) .part
  refine .conseq .part (.app .part (k.wk_lab (CLaw.substClosed ax_substClosed) _) (.var .z)
    (Fx.le_refl _)) ?_
  rintro ⟨γ, b⟩ p hp
  simpa only [Assn.subst, Assn.map, Model.val, Model.var] using hp

/-- Both original programs type at the same split for each action and
every frame. The exit still demands the full postcondition and frame. -/
theorem both_orders (f : SEOp) (a : Tm sig .pure ctx (sig.esrc f)) (e : Tm sig .pure ctx (spec f).G)
    (F : CAssn T ctx) :
    let L := (target f a e).star F
    let P := input chain ((spec f).preAt a e) F
    D (.reg .part L (remove chain (.op f a (response _))) P Fx.none) ∧
      D (.reg .part L (.op f a (remove chain.wk (response _))) P Fx.none) := by
  have c := suffix f a e
  rw [star_emp] at c
  have t := CDer.frameReg .part c F.wk
  exact UnboundedRemoval.typed (L := (target f a e).star F) (F := F) precise t

/-- The only exit takes the actual scheduler response. -/
theorem choice :
    D (.eqReg true (target .ch .unit .unit)
      (remove chain (.op SEOp.ch .unit (response (.sum .unit .unit))))
      (.op SEOp.ch .unit (remove chain.wk (response (.sum .unit .unit)))) (liftA T chain)) := by
  have e := exchange (F := .emp) (f := SEOp.ch) (by intro h; cases h)
    precise (suffix .ch .unit .unit)
  change D (.eqReg true _ _ _ ((liftA T chain).star ((liftA T .emp).star .emp))) at e
  rwa [liftA_emp, star_emp, star_emp] at e

abbrev storeOne : Tm sig .pure ctx (sig.esrc SEOp.write) := .pair key (numT 1)

/-- Every input in `unbounded` makes this a genuine change from zero to one. -/
theorem changing :
    D (.eqReg true (target .write storeOne .unit)
      (remove chain (.op SEOp.write storeOne (response .unit)))
      (.op SEOp.write storeOne (remove chain.wk (response .unit)))
      (input chain (pt key (numT 0)) .emp)) := by
  have e := exchange (F := .emp) (f := SEOp.write) (by intro h; cases h)
    precise (suffix .write storeOne .unit)
  rw [write_preAt] at e
  apply CDer.eqConseq e
  rintro γ _ ⟨q, u, hq, ⟨p, f, ⟨hv, ht, ho⟩, hf, j⟩, k⟩
  exact ⟨q, u, hq, ⟨p, f, ⟨⟨_, hv⟩, ht, ho⟩, hf, j⟩, k⟩

/-- Neither flag proves deletion, even with no extra frame.
Both sides are typed and compare under the standard open observations. -/
theorem owned_removal (b : Bool) :
    let Q := HavocResponse.Free.footprint ℕ
    let L := LTyR.arr .unit (.emp : CAssn T (.unit :: HavocResponse.Free.ctx)) .none
    let s := remove Q (.app .stoup .unit)
    (∃ γ, ((liftA T Q).sat γ).Nonempty) ∧
      D (.reg .part L s (liftA T Q) Fx.none) ∧
      D (.reg .part L (CTm.havoc Q s) (liftA T Q) Fx.none) ∧
      TEqAt L (CTm.havoc Q s) s (liftA T Q) ∧ PoolEqAt (CTm.havoc Q s) s (liftA T Q) ∧
      ¬ D (.eqReg b L (CTm.havoc Q s) s (liftA T Q)) := by
  intro Q L s
  obtain ⟨γ, p, ⟨⟨w, _, hw, _, _⟩, _, _⟩⟩ := HavocResponse.Free.entry_inhabited ℕ
  have hd : PrecisePart Q := HavocResponse.Free.precise ℕ
  have suffix : D (.reg .part L (.app .stoup .unit) .emp Fx.none) :=
    .app .part (.stoup .part) .unit (Fx.le_refl _)
  have t := remove_type hd suffix
  have u := ContextsComparison.UpTo.typing (CLaw.substClosed ax_substClosed) hd t
  have a := erase_semantics hd suffix
  rw [star_emp] at t u a
  exact ⟨⟨γ, stPart T w, hw, rfl, rfl⟩, t, .subEffectReg .part u (Fx.le_none _),
    a.1, a.2, no_eraseTest b⟩

end SSA.UnboundedRemoval.Client
