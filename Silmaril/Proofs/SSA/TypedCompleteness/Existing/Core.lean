module

public import Silmaril.SSA.TypedCompleteness.Existing.Defs
public import Silmaril.Proofs.SSA.TypedCompleteness.Existing.Replacement

/- New results over Neel Krishnaswami's ssa-v2, lab-assertions.md §6.4.
   See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.TypedCompleteness.Existing.Proofs

open Nom SepAlg Ref SSA.Std HeapTypicality FootprintCompleteness
open Silmaril.SSA.AssertionCompleteness (realize fragment heapStraight)

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k : sig.LTy}
open scoped Pointwise

variable {A : sig.Ty} (r s : Reg sig Γ (.arr A)) (C : Assn (model N) Γ)
  (U : Assn (model N) (A :: Γ))

theorem perm_exit (π : FinPerm N) {γ : (model N).env Γ} {a : (model N).ty A} {w u : Heap N}
    (h : (model N).M.Exits ((realize (model N) r).den γ) w ∅ a u) :
    (model N).M.Exits ((realize (model N) r).den (π • γ)) (π • w) ∅ (π • a) (π • u) := by
  have e : π • (realize (model N) r).den γ = (realize (model N) r).den (π • γ) :=
    RTm.den_smul π (realize (model N) r) γ
  simpa only [e, Finset.map_empty] using Machine.Exits.smul (Machine.withGhost_equivariant equivariant) h π

-- Restrict the nominated small heap to those on which both programs
-- already have the *same* successful run result.
@[expose] noncomputable def core : Assn (model N) Γ where
  sat γ := {w | w ∈ C.sat γ ∧ ∃ a u, (model N).M.Exits ((realize (model N) r).den γ) w ∅ a u ∧
    (model N).M.Exits ((realize (model N) s).den γ) w ∅ a u}
  smul_mem π _ _ := fun ⟨hc, a, u, hr, hs⟩ =>
    ⟨C.smul_mem π _ _ hc, π • a, π • u, perm_exit r π hr, perm_exit s π hs⟩

@[expose] noncomputable def answer : Assn (model N) (A :: Γ) where
  sat δ := {u | ∃ w ∈ C.sat δ.1, (model N).M.Exits ((realize (model N) r).den δ.1) w ∅ δ.2 u}
  smul_mem π _ _ := fun ⟨w, hw, hx⟩ => ⟨π • w, C.smul_mem π _ _ hw, perm_exit r π hx⟩

private theorem answer_inj (hr : existing r) (hc : Exact C) {γ : (model N).env Γ}
    {a b : (model N).ty A} {u v : Heap N}
    (ha : u ∈ (answer r C).sat (γ, a)) (hb : v ∈ (answer r C).sat (γ, b)) :
    (a, u) = (b, v) := by
  obtain ⟨w, hw, hx⟩ := ha
  obtain ⟨w', hw', hx'⟩ := hb
  obtain rfl := hc γ hw hw'
  exact unique hr hx ⟨_, _, _, hx', rfl⟩

-- The original replace rule asks for one fresh parameter. The
-- concrete output is independent of it.
private noncomputable def withName : Assn (model N) (A :: .base .loc :: Γ) :=
  U.map (fun δ => (δ.1.1, δ.2)) fun _ _ => rfl

private theorem hide_name {γ : (model N).env Γ} {a : (model N).ty A} {w : Heap N}
    (h : w ∈ U.sat (γ, a)) : w ∈ (((withName U).ren Ren.swap).and Assn.fresh₂).ex.sat (γ, a) := by
  obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (supp (𝔸 := N) γ)
  refine ⟨y, ?_, ?_⟩
  · change w ∈ (withName U).sat ((model N).renEnv Ren.swap ((γ, a), y))
    rw [Model.renEnv_swap]
    exact h
  · change Disjoint (supp (𝔸 := N) y) (supp γ)
    rwa [supp_name, Finset.disjoint_singleton_left]

private theorem core_eq (hr : existing r) (hs : existing s) (hc : Exact C) :
    let H := core r s C
    Der (specs N) (effects N)
      (.eqReg (.arr A (answer r H) .one) (realize (model N) r) (realize (model N) s) H) := by
  let H := core r s C
  have hH : Exact H := fun γ _ h _ h' => hc γ h.1 h'.1
  let V := answer r H
  let Q := withName V
  have hn : NoChoice Q :=
    ⟨fun _ _ _ _ _ h h' => congrArg Prod.snd (answer_inj r H hr hH h h'),
      fun _ _ _ _ _ _ _ _ _ _ h h' => congrArg Prod.fst (answer_inj r H hr hH h h')⟩
  let L : LTyR (model N) Γ (.arr A) := .arr A ((Q.ren Ren.swap).and Assn.fresh₂).ex .one
  have both : ∀ γ w, w ∈ H.sat γ →
      Returns L γ ((realize (model N) r).den γ) w ∧ Returns L γ ((realize (model N) s).den γ) w := by
    intro γ w hw
    obtain ⟨a, u, hx, hy⟩ := hw.2
    have hv := hide_name V (γ := γ) (a := a) (w := u) ⟨w, hw, hx⟩
    exact ⟨⟨a, u, hx, hv⟩, ⟨a, u, hy, hv⟩⟩
  have dt := total_of_returns hr (fun γ w h => (both γ w h).1)
  have ds := total_of_returns hs (fun γ w h => (both γ w h).2)
  exact .transReg (replace_real (U := V) hH hn (fun _ _ _ _ h => h) trivial dt)
    (.symmReg (replace_real (U := V) hH hn (fun _ _ _ _ h => h) trivial ds))

-- Keep exactly the remainders that give the desired post when
-- rejoined with the unique core result. Upward closure is unnecessary.
@[expose] noncomputable def compatible (V U : Assn (model N) (A :: Γ)) : Assn (model N) Γ where
  sat γ := {g | ∃ a q u, q ∈ V.sat (γ, a) ∧ Join q g u ∧ u ∈ U.sat (γ, a)}
  smul_mem π _ _ := fun ⟨a, q, u, hq, hj, hu⟩ =>
    ⟨π • a, π • q, π • u, V.smul_mem π _ _ hq, NomSepAlg.join_smul π hj, U.smul_mem π _ _ hu⟩

theorem core_frame (hr : existing r) (hs : existing s) (hc : Exact C) :
    let H := core r s C
    Der (specs N) (effects N) (.eqReg (.arr A U .one) (realize (model N) r) (realize (model N) s)
      (H.star (compatible (answer r H) U))) := by
  let H := core r s C
  have hH : Exact H := fun γ _ h _ h' => hc γ h.1 h'.1
  refine .narrowEq ((core_eq r s C hr hs hc).frameEq _) (.arr ?_ (Fx.le_refl _))
  rintro ⟨γ, a⟩ w ⟨q, g, hq, ⟨b, v, u, hv, hj', hu⟩, hj⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (answer_inj r H hr hH hq hv)
  rwa [join_func hj hj']

end SSA.TypedCompleteness.Existing.Proofs
