module

public import Silmaril.SSA.KrishnaswamiB387.RA.ViewUpStd.Thms

/-! Partial order laws for Neel Krishnaswami's message views. -/

public section

namespace SSA.RAV.B387Proofs

variable {𝔸 : Type} {h i j : Hist 𝔸}

theorem histTrans (hi : h.Le i) (ij : i.Le j) : h.Le j := by
  refine ⟨fun t => (hi.1 t).trans (ij.1 t), fun t a c ha hc => ?_⟩
  cases hb : i.msg t with
  | none => exact (Option.some_ne_none _ (ha.symm.trans ((hi.1 t).2 hb))).elim
  | some b =>
    obtain ⟨e, v⟩ := hi.2 t a b ha hb
    obtain ⟨e', v'⟩ := ij.2 t b c hb hc
    exact ⟨e.trans e', le_trans v v'⟩

theorem histAntisymm (hi : h.Le i) (ih : i.Le h) : h = i := by
  apply Hist.ext_msg
  intro t
  cases ha : h.msg t with
  | none => exact ((hi.1 t).1 ha).symm
  | some a =>
    cases hb : i.msg t with
    | none => exact (Option.some_ne_none _ (ha.symm.trans ((hi.1 t).2 hb))).elim
    | some b =>
      obtain ⟨e, v⟩ := hi.2 t a b ha hb
      exact congrArg some (Prod.ext e (le_antisymm v (ih.2 t b a hb ha).2))

variable {m n p : Mem 𝔸}

theorem memTrans (mn : MLe m n) (np : MLe n p) : MLe m p := by
  intro l
  cases hm : m.val l with
  | none => exact cLe_none_left.2 ((np.none l).1 ((mn.none l).1 hm))
  | some a =>
    obtain ⟨b, hb, hab⟩ := mn.some hm
    obtain ⟨c, hc, hbc⟩ := np.some hb
    exact cLe_some_left.2 ⟨⟨c⟩, hc, histTrans hab hbc⟩

theorem memAntisymm (mn : MLe m n) (nm : MLe n m) : m = n := by
  apply FMap.ext_val
  funext l
  cases hm : m.val l with
  | none => exact ((mn.none l).1 hm).symm
  | some a =>
    obtain ⟨b, hb, hab⟩ := mn.some hm
    have hba := nm l
    rw [hm, hb] at hba
    rw [hb, ← histAntisymm hab hba]

end SSA.RAV.B387Proofs
