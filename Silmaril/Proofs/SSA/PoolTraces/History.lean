module

public import Silmaril.SSA.PoolTraces.History.Defs
import Silmaril.SSA.PoolTraces.Thms

/-! Exact finite traces for Neel Krishnaswami's *ssa-v2*, concurrent model §5.10.
An event retains both endpoints and the names made by the environment. -/

public section

namespace SSA.Pool.PoolTraces.History.Proofs

universe u

open SSA Nom SepAlg SSA.Pool
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {X : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 X]

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {E : Env 𝔸 W Fml X}
  [MulAction (FinPerm 𝔸) E.Q] {D : Finset 𝔸}

private structure Log (E : Env 𝔸 W Fml X) where
  now : E.Q
  seen : List (Event E)

private def rename (π : FinPerm 𝔸) (e : Event E) : Event E :=
  ⟨π • e.src, e.made.map π.toEmbedding, π • e.label, e.mark, π • e.dst⟩

private instance : MulAction (FinPerm 𝔸) (Log E) where
  smul π v := ⟨π • v.now, v.seen.map (rename π)⟩
  one_smul v := by
    have h : rename (E := E) 1 = id := by
      funext e
      simp only [rename, one_smul, id_eq]
      rw [FinPerm.map_eq_of_fixes (fun _ _ => rfl)]
    change Log.mk (1 • v.now) (v.seen.map (rename 1)) = v
    rw [one_smul, h, List.map_id]
  mul_smul π ρ v := by
    have h : rename (E := E) (π * ρ) = rename π ∘ rename ρ := by
      funext e
      simp only [rename, Function.comp_apply, mul_smul, Finset.map_map]
      rfl
    change Log.mk ((π * ρ) • v.now) (v.seen.map (rename (π * ρ))) =
      Log.mk (π • ρ • v.now) ((v.seen.map (rename ρ)).map (rename π))
    rw [mul_smul, List.map_map, h]

/-- Keep past moves. No future names are in the state of this observer. -/
private def recorder (E : Env 𝔸 W Fml X) : Env 𝔸 W Fml X where
  Q := Log E
  part v := E.part v.now
  move v B N l b v' := E.move v.now B N l b v'.now ∧
    v'.seen = v.seen ++ [⟨v.now, B, l, b, v'.now⟩]

private instance : MulAction (FinPerm 𝔸) (recorder E).Q :=
  inferInstanceAs (MulAction (FinPerm 𝔸) (Log E))

private theorem namedLog (hn : E.Named D) : (recorder E).Named D where
  part π hπ v := hn.part π hπ v.now
  move π hπ v B N l b v' h := by
    refine ⟨hn.move π hπ _ _ _ _ _ _ h.1, ?_⟩
    change v'.seen.map (rename π) = _
    rw [h.2, List.map_append]
    rfl
  known _ _ _ _ _ _ h := hn.known _ _ _ _ _ _ h.1
  fresh _ _ _ _ _ _ h := hn.fresh _ _ _ _ _ _ h.1
  made s v B N l b v' hd hv h := by
    have hq : Supports (↑s : Set 𝔸) v.now := fun π hp => congrArg Log.now (hv π hp)
    obtain ⟨hnew, hl⟩ := hn.made _ _ _ _ _ _ _ hd hq h.1
    refine ⟨fun π hp => ?_, hl⟩
    have hs : s ⊆ s ∪ B ∪ l.given := Finset.subset_union_left.trans Finset.subset_union_left
    have hB : B ⊆ s ∪ B ∪ l.given := Finset.subset_union_right.trans Finset.subset_union_left
    have hold := hv π (fun a ha => hp a (hs ha))
    have hw : v.seen.map (rename π) = v.seen := congrArg Log.seen hold
    have hq' : π • v.now = v.now := congrArg Log.now hold
    change Log.mk (π • v'.now) (v'.seen.map (rename π)) = Log.mk v'.now v'.seen
    rw [h.2, List.map_append, hw, List.map_singleton]
    simp only [rename, hq', FinPerm.map_eq_of_fixes (fun a ha => hp a (hB ha)), hl π hp, hnew π hp]

end SSA.Pool.PoolTraces.History.Proofs
