module

public import Silmaril.Proofs.SSA.WitnessPackets.FreshCell
public import Silmaril.SSA.RecordSaturation.Names.Thms
public import Silmaril.SSA.WitnessViews.Keyed.Thms
import Silmaril.SSA.HandlerChains.Thms
import Silmaril.SSA.BasePreservation.Endpoints.Thms

/-! Select a fresh key while the proof still knows the exceptions.
Independent extension of Neel Krishnaswami's *ssa-v2*.
See `NOTICES/KrishnaswamiSSA`. -/

public noncomputable section
namespace SSA.WitnessPackets.Fresh.Proofs
open Ref SSA.Std Nom SepAlg HeapTypicality SSA.WitnessPackets.Proofs RecordSaturation BaseRuleRepair
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A Y Z : sig.Ty}
    {l : sig.LTy} {L : LTyR (model N) Γ l} {t u : RTm (model N) Γ l (.lab (.arr A))}

local notation "D" => Der (specs N) (effects N)
local notation "TE" => TypedEquation (specs N) (effects N)

private def avoid (P : Assn (model N) (A :: Y :: Γ)) (Z : sig.Ty) :
    Assn (model N) (Z :: A :: Γ) where
  sat δ := {w | ∀ k ∉ supp δ ∪ w.dom, ∃ y, k ∈ supp (𝔸 := N) y ∧ w ∈ P.sat ((δ.1.1, y), δ.1.2)}
  smul_mem π δ w h k e := by
    have fresh : π⁻¹ k ∉ supp δ ∪ w.dom := by
      rw [Heap.smul_dom, ← map_supp, ← Finset.map_union, mem_map_perm] at e
      exact e
    obtain ⟨y, s, p⟩ := h _ fresh
    exact ⟨π • y, mem_supp_smul.mpr s, P.smul_mem π _ _ p⟩

variable (c : Code N A) {P : Assn (model N) (A :: Y :: Γ)}

private def wrapped (P : Assn (model N) (A :: Y :: Γ)) :=
  (entry (insert (store c) Y) P).and (.pure (fun δ => δ.2 ∈ supp (𝔸 := N) δ.1.2)
    (fun π δ h => by
      change π (δ.2 : N) ∈ supp (π • δ.1.2)
      rw [← map_supp]
      exact Finset.mem_map.mpr ⟨_, h, rfl⟩))

private theorem sender (ok : Enough P Z) :
    D (.lab .part (.arr Loc (hidden (wrapped c P)) .none) (send c) (.arr A (hidden P) .none)) := by
  let K := LTyR.arr Loc (hidden (wrapped c P)) .none
  let body : RTm (model N) (A :: Γ) (.arr Loc) .reg :=
    .new (.inhale .unit (slot c) (.app .stoup (.var (.s .z))))
  let B := avoid P Z
  let R := (slot (Γ := Γ) c).ren (Ren.wk (A := Z)).lift.lift
  have call : D (.reg .part K.wk.wk.wk.wk (.app .stoup (.var (.s .z)))
      (R.star (B.wk.and Assn.fresh).wk) Fx.none) := by
    let T := shift (shift (shift (shift (hidden (wrapped c P)) A) Z) Loc) .unit
    apply (var_call T (.s .z)).conseq
    rintro ⟨⟨δ, k⟩, v⟩ w ⟨p, q, a, ⟨g, f⟩, j⟩
    change p ∈ (slot c).sat ((model N).renEnv (Ren.wk (A := Z)).lift.lift ((δ, k), v)) at a
    rw [Model.renEnv_lift, Model.renEnv_lift, Model.renEnv_wk] at a
    change p = Heap.single k (c.word δ.1.2) at a
    change Disjoint (supp (𝔸 := N) (k : N)) (supp δ) at f
    rw [supp_name, Finset.disjoint_singleton_left] at f
    have notOwned : k ∉ q.dom := by
      have d := j.1
      rw [a, Heap.single_dom, Finset.disjoint_singleton_left] at d
      exact d
    obtain ⟨y, s, h⟩ := g k (fun e => (Finset.mem_union.mp e).elim f notOwned)
    change w ∈ (hidden (wrapped c P)).sat (δ.1.1, (model N).val (Γ := .unit :: Loc :: Z :: A :: Γ)
      (.var (.s .z)) ((δ, k), v))
    rw [Model.val_var]
    exact ⟨y, ⟨δ.1.2, p, q, a, h, j⟩, s⟩
  have restricted : D (.reg .part K.wk.wk body.wk B Fx.none) :=
    place (L := K.wk.wk) call
  have rejoin : D (.reg .part K.wk body (hidden P) Fx.none) := by
    refine (Der.exReg (𝓔 := effects N) (ε := Fx.none) (r := body) (L := K.wk) restricted).conseq ?_
    rintro ⟨γ, x⟩ w h
    exact ok γ x w h
  exact Der.lam (𝓔 := effects N) (L := K) rejoin

private theorem key_unique (b : SBase) (y z : (model N).ty (.base b)) (a k : N)
    (s : a ∈ supp (𝔸 := N) y) (h : k ∈ supp (𝔸 := N) z) : a = k ↔ y = z := by
  cases b with
  | loc | tid | lck =>
    change a ∈ supp (𝔸 := N) (y : N) at s
    change k ∈ supp (𝔸 := N) (z : N) at h
    rw [supp_name, Finset.mem_singleton] at s h
    rw [s, h]
  | val =>
    have unique (y : Val N) (k : N) (hk : k ∈ supp (𝔸 := N) y) : y = .name k := by
      cases y with
      | num n => rw [Val.supp_num] at hk; simp at hk
      | name x => rw [Val.supp_name, Finset.mem_singleton] at hk; rw [hk]
    rw [unique y a s, unique z k h]
    exact ⟨congrArg Val.name, Val.name.inj⟩

open HandlerChains
variable (T : Specs (model N))
local notation "EE" => TypedEquation (extended T) (effects N)

-- Hide only the address of the temporary cell. With an additional
-- table use the witness itself as a reversible key for that address.
private theorem key_ex {s v : RTm (model N) Γ l (.lab (.arr Loc))}
    (hs : T = specs N ∨ ∃ b, Y = .base b)
    (d : EE L.wk s.wk v.wk (.arr Loc (wrapped c P) .none)) :
    EE L s v (.arr Loc (hidden (wrapped c P)) .none) := by
  rcases hs with rfl | ⟨b, rfl⟩
  · apply ex_of_visible d
    rintro ⟨γ, k⟩ w ⟨y, g⟩
    refine ⟨w, emp, ⟨y, g, ?_⟩, trivial, join_emp w⟩
    change supp (𝔸 := N) (k : N) ⊆ supp (γ, y)
    rw [supp_name, Finset.singleton_subset_iff, supp_prod]
    exact Finset.mem_union_right _ g.2
  · refine WitnessViews.exactKey T ?_ ?_ d
    · rintro ⟨γ, y⟩ _ _ _ _ _ a k _ _ p q
      exact (key_unique b y y a k p.2 q.2).mpr rfl
    · rintro ⟨γ, k⟩ _ _ _ _ _ y z _ _ p q
      exact (key_unique b y z k k p.2 q.2).mp rfl

theorem transfer (c : Code N A) (T : Specs (model N)) {φ : Fx}
    (hs : T = specs N ∨ ∃ b, Y = .base b) (ok : Enough P Z)
    (d : TypedEquation (extended T) (effects N) L.wk t.wk u.wk (.arr A P φ)) :
    TypedEquation (extended T) (effects N) L t u (.arr A (hidden P) φ) := by
  let r := receive (store (Γ := Γ) c)
  let W := wrapped c P
  have readerType : D (.lab .part (.arr A P .none) r.wk (.arr Loc W .none)) := by
    rw [show r.wk = receive (insert (store c) Y) from receive_wk _]
    exact (receive_type (Q := insert (store c) Y) (fun δ => determinate c (δ.1.1, δ.2)) P).subLab
      (.arr (fun _ _ p => p.1) (Fx.le_refl _))
  have h := extend T readerType
  have eq : TypedEquation (extended T) (effects N) L.wk
      (RTm.slet t r).wk (RTm.slet u r).wk (.arr Loc W .none) :=
    ⟨.sletLab d.left h, .sletLab d.right h,
      .congSletLab (M := .arr A P .none) (.effEqLab d.equation rfl rfl) h.reflLab⟩
  have lift := key_ex c T hs eq
  let K := LTyR.arr Loc (hidden W) .none
  let U := LTyR.arr A (hidden P) .none
  have a : D (.lab .part U r K) := by
    refine (receive_type (determinate c) (hidden P)).subLab (.arr ?_ (Fx.le_refl _))
    rintro ⟨γ, k⟩ w ⟨y, ⟨x, p, q, g, v, j⟩, _⟩
    exact ⟨x, p, q, g, ⟨y, v⟩, j⟩
  have b := sender c ok
  have ht := Der.exLab d.left
  have hu := Der.exLab d.right
  have identity := extend T (cancel c (hidden P) K a b)
  have result := BaseRecordEquality.cancel_encoding ht hu (.sletLab .stoup (extend T a))
    (extend T b) identity lift.left lift.right lift.equation
  exact ⟨ht, hu, result.effEqLab rfl rfl⟩

theorem ex_arrow (c : Code N A) {φ : Fx} (ok : Enough P Z)
    (d : TE L.wk t.wk u.wk (.arr A P φ)) :
    TE L t u (.arr A (hidden P) φ) :=
  transfer c (specs N) (.inl rfl) ok d

theorem equation (c : Code N A) {φ : Fx} (ok : Enough P Z) (d : D (.eqLab L.wk t.wk u.wk (.arr A P φ))) :
    D (.eqLab L t u (.arr A (hidden P) φ)) :=
  let a := BasePreservation.Endpoints.label (fun _ _ _ _ h => h) d
  (ex_arrow c ok ⟨a.1, a.2, d⟩).equation

end SSA.WitnessPackets.Fresh.Proofs
