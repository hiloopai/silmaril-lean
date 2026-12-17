module

import Silmaril.SSA.KrishnaswamiPoolLazySeen.Thms
import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thms

/-! Independent clients of Neel Krishnaswami's twelfth-pass SC interface.
See NOTICES/KrishnaswamiSSA. -/

universe u

namespace SSA.V2a3fbcd1.SC.Pool.Clients

open _root_.SSA.Pool
open _root_.SSA.SC.Pool (markHeld markHeld_empty markHeld_smul stripTok stripTok_empty stripTok_smul LibSt)
open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {Y Z : Type u}
  {sem : Fml → Set (Part 𝔸 W Fml)}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {M : Machine 𝔸 S W}

variable {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {fz : Z → Y}
  {own : W → Finset 𝔸} {G : Finset 𝔸}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {bs : List (𝔸 × 𝔸)}

omit [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] in
/-- Every permitted table for an own step was a historical extension.
The old proposition alone says nothing about the parked token. -/
theorem tableExtension {σ : Cfg 𝔸 S W Fml Y} {P : Finset 𝔸} {s : 𝔸}
    {T : Tbl 𝔸 W Fml} {k : Part 𝔸 W Fml} (h : OwnKind σ P s T k) :
    SSA.SC.Pool.PrivExt σ.toTbl T := by
  cases h with
  | plain | destroy | join | detach => exact Or.inl rfl
  | deferRel absent _ _ => exact Or.inr (Or.inl ⟨_, _, absent, rfl⟩)
  | deferStop absent _ _ _ => exact Or.inr (Or.inr ⟨_, _, absent, rfl⟩)

omit [MulAction (FinPerm 𝔸) E.Q] in
/-- A private publication names only keys already supporting the own pool.
Its prophecy therefore follows from the preceding state alone. -/
theorem publicationProphecy {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}
    (hp : LzPub sem E x l y) (hs : Supports (↑x.seen : Set 𝔸) x.pool) (h : PrAt bs x) :
    PrAt bs y := by
  obtain ⟨pre, eq, old⟩ := h
  have same : y.seen = x.seen ∧ y.wait = x.wait ∧ y.bound = x.bound := by
    cases hp with
    | rel hl _ _ =>
      obtain ⟨hk, _, hr⟩ := Tbl.supports_lk (Cfg.supports_tbl hs) hl
      exact ⟨Finset.union_eq_left.mpr
        (Finset.union_subset (Finset.singleton_subset_iff.mpr hk) (LockE.supp_of_free hr)), rfl, rfl⟩
    | stop ht _ _ _ _ _ =>
      obtain ⟨hk, _, hr⟩ := Tbl.supports_th (Cfg.supports_tbl hs) ht
      exact ⟨Finset.union_eq_left.mpr
        (Finset.union_subset (Finset.singleton_subset_iff.mpr hk) (ThrE.supp_of_stopped hr)), rfl, rfl⟩
  refine ⟨pre, by rw [same.2.2, eq], ?_, ?_, old.nodup⟩
  · rw [same.2.1]; exact old.wait
  · rw [same.1]; exact old.seen

/-- Discharge the successor prophecy in the author's publication case only. -/
theorem publish (hW : NomSepAlg.W1 𝔸 W) (hV : ValSwap own) (hown : ∀ h : W, own h ⊆ supp h)
    (hownJ : ∀ a b c : W, Join a b c → own a ⊆ own c) {gh : BkGh 𝔸}
    {D : Finset 𝔸} {σ σ₁ : Cfg 𝔸 S W Fml Z} {z : Part 𝔸 W Fml}
    {x x₁ : LzSt 𝔸 S W Fml Y (LibSt 𝔸 S W Fml Y E.Q)} {l : MvLbl 𝔸 W Fml Z}
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (hB : LzBack M sem E fz own G bs gh D σ x.shown x D' σ' x')
    (hF : FitsAt sem σ x.shown z)
    (hp : LzPub sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False) x l x₁)
    (hconf : Disjoint l.names x.wait) (hhid : Disjoint l.names x.env.free)
    (hmv : Move sem σ x.shown l σ₁ x₁.shown) :
    LzBack M sem E fz own G bs gh (D ∪ ∅ ∪ supp z.1) σ₁ x₁.shown x₁ D' σ' x' := by
  apply back_pub hW hV hown hownJ hB hF hp hconf hhid hmv
  obtain ⟨pre, he, hP, _, _, _, hi, _⟩ := hB
  exact publicationProphecy hp hi.seenPool ⟨pre, he, hP⟩

/-- Keep the two transition obligations and all per-state guards visible. -/
theorem transfer (hS : BackStepOk M sem E fz own G Rs bs)
    (hM : BackMoveOk M sem E fz own G Rs bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (hpr : ∀ i, PrAt bs (lzOf (f i).1.2.2))
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBack M sem E fz own G bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') :=
  back_inf_of hS hM htr hmk hout hsafe hpr h0

end SSA.V2a3fbcd1.SC.Pool.Clients
