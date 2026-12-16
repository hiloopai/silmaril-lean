module

public import Silmaril.SSA.ExecutionComparison.Exchange.Defs

public section

namespace SSA.ExecutionComparison.Exchange.Proofs

open Nom Ref PrimitiveExchange
variable {Γ Δ : Ctx sig} {l k : sig.LTy} {p : sig.CTy} {A : sig.Ty}

open SepAlg
open scoped Pointwise

private theorem support (w : State) : supp (𝔸 := ℕ) w = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => rfl)

private theorem closed (w : State) : supp (𝔸 := ℕ) (stop,w) = ∅ :=
  Finset.subset_empty.mp (supp_subset fun _ _ => rfl)

theorem valid (k : Op) : (shared.sp k).Valid (shared.fresh k) := by
  cases k <;> try exact specs_valid _
  intro a b h hh g w j
  refine ⟨_, rfl, (Set.singleton_nonempty _).ne_empty, ?_⟩
  intro o ho
  refine ⟨∅, stop, h, w, ho, Finset.disjoint_empty_left _, j, hh, ?_, by intro e; cases e⟩
  rw [closed]
  exact Finset.empty_subset _

theorem equiv : I.mach.Equivariant := by
  rintro π ⟨f,a⟩ w
  cases f <;> try exact equivariant π ⟨_,a⟩ w
  change some {Res.mk (∅ : Finset ℕ) (stop,w)} = some ((π • ·) '' {Res.mk (∅ : Finset ℕ) (stop,w)})
  rw [Set.image_singleton, Res.smul_mk, Finset.map_empty]
  rfl

theorem names : I.mach.NoInvent := by
  rintro ⟨f,a⟩ w O e o ho
  cases f <;> try exact noInvent ⟨_,a⟩ w O e o ho
  rw [← Option.some.inj e] at ho
  change o = Res.mk ∅ (stop,w) at ho
  erw [ho, Res.supp_mk, closed, Finset.sdiff_empty]
  exact Finset.empty_subset _

private theorem stable {f : Op} {w v : State} {B : Finset ℕ} {x : I.ty (sig.etrg f)}
    (ho : Res.mk B (x,v) ∈ returns f w) (hs : B ⊆ supp (x,v)) :
    v = w ∧ ∀ u, Res.mk B (x,u) ∈ returns f u := by
  cases f with
  | alloc =>
    obtain ⟨rfl, rfl, _⟩ := newSet_mk ho hs (by rw [support]; exact Finset.disjoint_empty_right _)
    refine ⟨rfl, fun u => ?_⟩
    change Res.mk {x} (x,u) ∈ newSet u
    rw [newSet_eq (l := x) (by rw [support]; simp)]
    rfl
  | ch =>
    rcases ho with h | h <;> obtain ⟨⟨rfl,rfl⟩,rfl⟩ := res_eq_empty h hs
    · exact ⟨rfl, fun _ => .inl rfl⟩
    · exact ⟨rfl, fun _ => .inr rfl⟩
  | cmd | read | write | free =>
    obtain ⟨⟨rfl,rfl⟩,rfl⟩ := res_eq_empty ho hs
    exact ⟨rfl, fun _ => rfl⟩

theorem localAct (a : actions.Act) : I.mach.LocalAct a where
  safe _ _ := Option.some_ne_none _
  frame _ j e ho hs _ _ := by
    rw [← Option.some.inj e] at ho
    obtain ⟨rfl, _⟩ := stable ho hs
    exact ⟨_, j⟩
  move _ j e ho hs _ _ j' t _ := by
    rw [← Option.some.inj e] at ho
    obtain ⟨rfl, hm⟩ := stable ho hs
    cases join_cancel j j'
    exact ⟨_, _, t, rfl, hm _⟩

theorem exactFrame : LocalOutcomes.I9 shared :=
  LocalOutcomes.i9_of_localAct equiv w1 valid localAct

end SSA.ExecutionComparison.Exchange.Proofs
