module

public import Silmaril.SSA.LazyStopOrigin.Defs
public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBack.Defs

/- Independent Silmaril proof (2026-12-17) for the stop restriction in
   Neel Krishnaswami's ssa-v2, notes/concurrent/refinement.md §4.15 at
   acc83fbe422fbbfd473dd95b4902e70a8811e6bc. See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.Pool.StopOrigin

open Nom SepAlg
open scoped Pointwise ProdAlg
universe u

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {W Fml X : Type u} {S : ActSig.{u}}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {T T' : Tbl 𝔸 W Fml} {a : 𝔸} {Q : Fml}
  {σ σ' : Cfg 𝔸 S W Fml X} {g g' z z' p p' : Part 𝔸 W Fml}

open SSA.V2a3fbcd1.SC.Pool (LzSt LzThr LzBd lzOf)
open SSA.V2a3fbcd1.SC.Pool.Env (rest lazy)
variable {Y : Type u} {E : Env 𝔸 W Fml Y}
  {G D₀ D D' B N : Finset 𝔸} {hid : E.Q → Finset 𝔸}
  {Rs : X → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop} {F : E.Q → Prop}
  {x y : LzSt 𝔸 S W Fml Y E.Q} {acc : Bool} {l : MvLbl 𝔸 W Fml X}

namespace Proofs

structure Keys (D₀ D : Finset 𝔸) {α : Type u} (x : LzSt 𝔸 S W Fml Y α) : Prop where
  incl : D₀ ⊆ D
  priv : x.priv ⊆ D
  wait : x.wait ⊆ D
  fresh : Disjoint x.priv D₀
  apart : Disjoint x.priv x.wait

omit [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml] in
private theorem Keys.keep (k : Keys D₀ D x) (d : D ⊆ D') (h : y.priv = x.priv)
    (w : y.wait ⊆ x.wait) : Keys D₀ D' y :=
  ⟨k.incl.trans d, h ▸ k.priv.trans d, w.trans (k.wait.trans d), h ▸ k.fresh,
    h ▸ k.apart.mono_right w⟩

variable [∀ i, Nominal 𝔸 (S.Arg i)] [∀ i, Nominal 𝔸 (S.Ret i)] [Nominal 𝔸 Y]
  [MulAction (FinPerm 𝔸) E.Q]

private theorem Keys.bind (k : Keys D₀ D x) {w v : 𝔸} (hw : w ∈ x.wait)
    (hu : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x ∧ v ∉ s) :
    Keys D₀ D (x.bind w v) := by
  obtain ⟨s, hs, hn⟩ := hu
  have hv : v ∉ x.priv := fun e => hn ((LzSt.supports_iff.mp hs).2.2.2.2.1 e)
  have hp : (x.bind w v).priv = x.priv := by
    apply FinPerm.map_eq_of_fixes
    intro i hi
    exact FinPerm.swap_apply_of_ne_of_ne (fun e => Finset.disjoint_left.mp k.apart hi (e ▸ hw))
      (fun e => hv (e ▸ hi))
  exact k.keep subset_rfl hp (LzSt.bind_wait_subset hw)

variable [Nominal 𝔸 X] {M : Machine 𝔸 S W}

private theorem Keys.bindings (k : Keys D₀ D x) (h : LzBd x l y) : Keys D₀ D y := by
  induction h with
  | one w _ v _ => exact k.bind w v
  | more _ w _ v ih => exact ih.bind w v

private theorem Keys.rest (k : Keys D₀ D x) (h : (rest M sem E G hid Rs F).move x B N l acc y)
    (fresh : Disjoint B D) (old : D ⊆ D') (made : B ⊆ D') : Keys D₀ D' y := by
  obtain ⟨ht | hp | ⟨_, _, _, _, w, e, _⟩, _⟩ := h
  · cases ht.1 with
    | out => exact k.keep old rfl subset_rfl
    | own =>
      exact ⟨k.incl.trans old, Finset.union_subset (k.priv.trans old) made, k.wait.trans old,
        Finset.disjoint_union_left.mpr ⟨k.fresh, fresh.mono_right k.incl⟩,
        Finset.disjoint_union_left.mpr ⟨k.apart, fresh.mono_right k.wait⟩⟩
    | resume =>
      exact ⟨k.incl.trans old, k.priv.trans old, Finset.union_subset (k.wait.trans old) made,
        k.fresh, Finset.disjoint_union_right.mpr ⟨k.apart, fresh.symm.mono_left k.priv⟩⟩
  · cases hp.1 <;> exact k.keep old rfl subset_rfl
  · exact k.keep old e w.subset

variable {q q' : (lazy M sem E G hid Rs F).Q}
  {s s' : Finset 𝔸 × Cfg 𝔸 S W Fml X × (lazy M sem E G hid Rs F).Q}

private theorem Keys.permission (k : Keys D₀ D (lzOf q))
    (h : (lazy M sem E G hid Rs F).move q B N l acc q')
    (fresh : Disjoint B D) (old : D ⊆ D') (made : B ⊆ D') : Keys D₀ D' (lzOf q') := by
  rcases q with x | ⟨x, a⟩ <;> rcases q' with y | ⟨y, b⟩
  · exact k.rest h fresh old made
  · obtain ⟨_, bd, perm, _⟩ := h
    exact (k.bindings bd).rest perm fresh old made
  · obtain ⟨rfl, _⟩ := h
    exact k.keep old rfl subset_rfl
  · exact h.elim

theorem Keys.reach (k : Keys D₀ s.1 (lzOf s.2.2)) (named : (lazy M sem E G hid Rs F).Named D₀)
    (h : (sys M sem (lazy M sem E G hid Rs F)).Reach s s') : Keys D₀ s'.1 (lzOf s'.2.2) := by
  induction h with
  | refl => exact k
  | tail _ t ih =>
    rcases t with st | ⟨_, mv⟩
    · cases st with
      | mk => exact ih.keep (Finset.subset_union_left.trans Finset.subset_union_left) rfl subset_rfl
    · cases mv with
      | mk _ per _ _ fresh =>
        exact ih.permission per (fresh.mono_right Finset.subset_union_left)
          (Finset.subset_union_left.trans Finset.subset_union_left)
          ((named.known _ _ _ _ _ _ per).trans (Finset.subset_union_right.trans Finset.subset_union_left))

end Proofs

end SSA.Pool.StopOrigin
