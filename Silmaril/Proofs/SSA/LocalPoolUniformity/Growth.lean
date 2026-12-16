module

public import Silmaril.SSA.LocalPoolUniformity.Machine.Defs
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridge.Thms

/-! A fresh allocation beside a counter is total in every compatible frame. -/

@[expose] public section

namespace SSA.LocalPoolUniformity.Proofs

open Nom SepAlg Pool.PoolTraces.Uniformity
open scoped ProdAlg

theorem suppLedger (w : World) : supp (𝔸 := ℤ) w = supp w.val.1 :=
  Finset.Subset.antisymm
    (supp_subset (fun π h => Subtype.ext (Prod.ext (supp_supports w.val.1 π h) rfl)))
    (supp_map_subset (fun z : World => z.val.1) (fun _ _ => rfl) w)

theorem w1 : NomSepAlg.W1 ℤ World := by
  intro x y z h
  rw [suppLedger, suppLedger, suppLedger]
  exact FMap.w1 _ _ _ h.1

theorem renameClock (π : FinPerm ℤ) (i : ℕ) : π • clock i = clock i :=
  Subtype.ext (Prod.ext (NomSepAlg.smul_emp π) rfl)

theorem renameTicket (π : FinPerm ℤ) (k : ℤ) (v : Credit) (n : Reg) :
    π • ticket k v n = ticket (π k) (π • v) n :=
  Subtype.ext (Prod.ext (FMap.smul_single π k (Excl.mk v)) rfl)

variable {w w' g : World} {i j : ℕ} {k : ℤ} {u : Credit} {n : Reg}

theorem splitIssue (k : ℤ) (u : Credit) :
    Join (ticket k u none) (clock (u.1 + 1)) (issued k u) :=
  ⟨join_emp _, rfl, rfl⟩

theorem clockIndex (h : Join (clock i) g w) : w.val.2.1 = some ⟨i⟩ :=
  (regFull h.2.1).2

theorem clockMap (h : Join (clock i) g w) : w.val.1 = g.val.1 :=
  join_func h.1 (join_comm (join_emp _))

theorem clockUnique {g' : World} (h : Join (clock i) g w) (h' : Join (clock j) g' w) :
    i = j ∧ g = g' := by
  obtain rfl := Excl.mk.inj (Option.some.inj ((clockIndex h).symm.trans (clockIndex h')))
  exact ⟨rfl, join_cancel (join_comm h) (join_comm h')⟩

theorem ticketIn (h : Join (ticket k u n) g w) : w.val.1.val k = some ⟨u⟩ :=
  extendsMap h.1 (FMap.val_single_self _ _)

theorem oldNames (h : Join (clock i) g w) : supp (𝔸 := ℤ) w = supp g := by
  rw [suppLedger, suppLedger, clockMap h]

theorem grow (h : Join (clock i) g w) (hk : k ∉ supp (𝔸 := ℤ) w) (v : Rank ⊕ ℤ) :
    ∃ w', Join (issued k (i, v)) g w' := by
  rw [oldNames h, suppLedger] at hk
  have hf := (regFull h.2.1).1
  let m := g.val.1.insert k ⟨(i, v)⟩
  have hm : Admissible (m, some ⟨i + 1⟩, g.val.2.2) := by
    intro j hj
    have hj' : w.val.2.2 = some ⟨j⟩ := h.2.2.trans hj
    have hle := (w.property _ hj').1 _ (clockIndex h)
    refine ⟨fun _ he => ?_, fun a b l x y hlt hx hy => ?_⟩
    · obtain rfl := Excl.mk.inj (Option.some.inj he)
      omega
    have old (a : ℤ) (t : ℕ) (x : Rank ⊕ ℤ) (ht : t < j)
        (he : m.val a = some ⟨(t, x)⟩) : g.val.1.val a = some ⟨(t, x)⟩ := by
      by_cases e : a = k
      · subst a
        rw [show m.val k = _ from FMap.val_insert_self _ _ _] at he
        have := (Prod.mk.inj (Excl.mk.inj (Option.some.inj he))).1
        omega
      · exact (FMap.val_insert_of_ne _ e _).symm.trans he
    exact (g.property _ hj).2 _ _ _ _ _ hlt (old _ l _ (by omega) hx) (old _ _ _ hlt hy)
  exact ⟨⟨_, hm⟩, join_comm (FMap.join_single_of_not_mem (fun h => hk (FMap.dom_subset_supp _ h))),
    hf.symm ▸ OJoin.none_right _, rfl⟩

end SSA.LocalPoolUniformity.Proofs
