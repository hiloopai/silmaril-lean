module

public import Silmaril.SSA.HeapTypicality.Blocks.Defs
import Silmaril.Proofs.SSA.HeapTypicality.Local

/-! A functional specification of a deterministic block with at most one live private name. -/

public section

namespace SSA.HeapTypicality.Proofs

open Nom SepAlg Ref SSA.Std

variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A : sig.Ty} {d n : ℕ}
  {P : Assn (model N) Γ} {U : Assn (model N) (A :: Γ)} {r : RTm (model N) Γ (.arr A) .reg}

theorem sound {j : Judg (model N) (effects N)} (h : Der (specs N) (effects N) j) : j.Valid :=
  h.sound equivariant noInvent Heap.w1 w2 specs_valid (fun _ _ _ _ h => h.elim)

/-- With at most one bound name there is no internal permutation of the binders. -/
private theorem singleton_inj {X : Type} [Nominal N X] {x x' : X} {y : N}
    (h : Res.mk {y} x = Res.mk {y} x') : x = x' := by
  obtain ⟨π, he, hf⟩ := Res.mk_eq_mk.mp h
  refine (smul_eq_of_fixes_supp ?_).symm.trans he
  intro b hb
  by_cases e : b = y
  · subst b
    exact Finset.mem_singleton.mp ((hf y hb).2.mp (Finset.mem_singleton_self y))
  · exact (hf b hb).1 (mt Finset.mem_singleton.mp e)

private theorem representative {X : Type} [Nominal N X] (x : X) {B D : Finset N}
    (hb : (B ∩ supp x).card ≤ 1) (hd : Disjoint B D) :
    ∃ y ∉ D, Res.mk {y} x = Res.mk B x := by
  rcases Finset.eq_empty_or_nonempty (B ∩ supp x) with he | ⟨y, hy⟩
  · obtain ⟨y, hy⟩ := Infinite.exists_notMem_finset (D ∪ supp x)
    refine ⟨y, fun h => hy (Finset.mem_union_left _ h), Res.mk_congr ?_⟩
    intro a ha
    exact iff_of_false (fun h => hy (Finset.mem_union_right _ (Finset.mem_singleton.mp h ▸ ha)))
      (fun h => Finset.notMem_empty a (he ▸ Finset.mem_inter.mpr ⟨h, ha⟩))
  · refine ⟨y, Finset.disjoint_left.mp hd (Finset.mem_inter.mp hy).1, Res.mk_congr ?_⟩
    intro a ha
    rw [Finset.mem_singleton]
    exact ⟨fun e => e ▸ (Finset.mem_inter.mp hy).1,
      fun h => Finset.card_le_one.mp hb a (Finset.mem_inter.mpr ⟨h, ha⟩) y hy⟩

private noncomputable def graph (r : RTm (model N) Γ (.arr A) .reg) (P : Assn (model N) Γ)
    (U : Assn (model N) (A :: Γ)) : Assn (model N) (A :: .base .loc :: Γ) where
  sat δ := {u | Graph r P U δ.1.1 δ.1.2 δ.2 u}
  smul_mem π := by
    rintro ⟨⟨γ, y⟩, a⟩ u ⟨⟨w, hw, hx⟩, hu⟩
    refine ⟨⟨π • w, P.smul_mem π _ _ hw, ?_⟩, U.smul_mem π (γ, a) u hu⟩
    have he := hx.smul' (Machine.withGhost_equivariant equivariant) π
    have hd : π • r.den γ = r.den (π • γ) := RTm.den_smul π r γ
    rw [hd, Res.smul_mk, Finset.map_singleton] at he
    exact he

private theorem graph_unique (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U) :
    NoChoice (graph r P U) := by
  have hc := sound (block_total hr hp ok)
  have unique : ∀ γ y a b u v, Graph r P U γ y a u → Graph r P U γ y b v → (a, u) = (b, v) := by
    rintro γ y a b u v ⟨⟨w, hw, hx⟩, _⟩ ⟨⟨w', hw', hx'⟩, _⟩
    obtain rfl := hp γ hw hw'
    have hdet : (model N).M.Det (r.den γ) (P.sat γ) := ((hc γ).2 .det trivial).1
    rcases (hdet w hw _ _ (join_emp w)).2 with ⟨_, hn⟩ | ⟨_, _, _, he⟩
    · exact (hn _ hx).elim
    · exact singleton_inj ((he _ hx).trans (he _ hx').symm)
  exact ⟨fun _ _ _ _ _ h h' => congrArg Prod.snd (unique _ _ _ _ _ _ h h'),
    fun _ _ _ _ _ _ _ _ _ _ h h' => congrArg Prod.fst (unique _ _ _ _ _ _ h h')⟩

theorem graph_exists (hr : Block A d n r) (hp : Exact P) (ok : LocalPost n r P U)
    (hb : OneLive n r P) :
    ∃ Q : Assn (model N) (A :: .base .loc :: Γ), NoChoice Q ∧
      (∀ γ y a u, u ∈ Q.sat ((γ, y), a) ↔ Graph r P U γ y a u) ∧
      LocalPost n r P ((Q.ren Ren.swap).and Assn.fresh₂).ex := by
  refine ⟨graph r P U, graph_unique hr hp ok, fun _ _ _ _ => Iff.rfl, ?_⟩
  intro γ w hw
  refine ⟨(ok γ w hw).1, fun B a u hx hd hc => ?_⟩
  obtain ⟨y, hy, he⟩ := representative (a, u) (hb γ w hw B a u hx hd hc) hd
  refine ⟨y, ?_, ?_⟩
  · change u ∈ (graph r P U).sat ((model N).renEnv Ren.swap ((γ, a), y))
    rw [Model.renEnv_swap]
    exact ⟨⟨w, hw, B, a, u, hx, he⟩, (ok γ w hw).2 B a u hx hd hc⟩
  · change Disjoint (supp (𝔸 := N) y) (supp γ)
    rw [supp_name, Finset.disjoint_singleton_left]
    exact hy

end SSA.HeapTypicality.Proofs
