module

public import Silmaril.SSA.CASChoiceTyping.Defs

public section
namespace SSA.CASChoiceTyping.Proofs
open Nom SepAlg CASChoice Designated.RAV.Atomic RAV.Atomic
open Designated.Ref (CTm CAx CAssn OpSpec FmlIn obsAny handle subst_sat Interpretation)
open RunOrder.Ref (CDerOn)
open scoped ProdAlg
variable {A : Type} [DecidableEq A] [Infinite A] (P : Pure A)
noncomputable section

private abbrev Cells (A : Type) [DecidableEq A] [Infinite A] :=
  FMap A (ACell (Counting.IFam A))

private theorem occurrence {k : A} {c : ACell (Counting.IFam A)} {m : Cells A}
    (hs : Sub (FMap.single k c) m) :
    ∃ d, m.val k = some d ∧ c.t0 = d.t0 := by
  obtain ⟨f, h⟩ := hs
  have hl := FMap.join_iff.1 h k
  rw [FMap.val_single_self] at hl
  cases hf : f.val k with
  | none =>
    rw [hf] at hl
    exact ⟨c, hl, rfl⟩
  | some b =>
    rw [hf] at hl
    obtain ⟨d, hd, eq⟩ := OJoin.some_some_iff.1 hl
    exact ⟨d, eq, (ACell.cjoin_fam (Cell.cjoin_comm hd)).2⟩

theorem tok_precise (q : ℚ) (k : A) (Q : Counting.IFam A) :
    Precise isemW (.tok q k Q) := by
  rintro z _ _ ⟨c, hc, hQ, rfl⟩ ⟨d, hd, hR, rfl⟩ ⟨f, hf⟩ ⟨g, hg⟩
  obtain ⟨e, he, ht⟩ := occurrence ⟨f.1.2, hf.1.2⟩
  obtain ⟨e', he', ht'⟩ := occurrence ⟨g.1.2, hg.1.2⟩
  rw [Option.some.inj (he'.symm.trans he)] at ht'
  rw [ACell.ext (hc.trans hd.symm) (hQ.trans hR.symm) (ht.trans ht'.symm)]

private theorem cell_join {k : A} {a b c : ACell (Counting.IFam A)}
    (h : Cell.cjoin a b c) :
    Join (cellE (iThr A) k a) (cellE (iThr A) k b) (cellE (iThr A) k c) :=
  ⟨⟨⟨join_emp _, (acell_join (Fml := Counting.IFml A) (l := k) h).1.2⟩, join_emp _⟩, join_emp _⟩

theorem token_split (k : A) (Q : Counting.IFam A) :
    atE (iThr A) 1 k Q =
      SepAlg.star (atE (iThr A) (1/2) k Q) (atE (iThr A) (1/2) k Q) := by
  ext p
  constructor
  · rintro ⟨c, hq, hf, rfl⟩
    let d : ACell (Counting.IFam A) := ⟨1/2, Q, c.t0, by norm_num, by norm_num⟩
    have h : Cell.cjoin d d c := ⟨rfl, rfl, hf, rfl, by rw [hq]; norm_num [d]⟩
    exact ⟨_, _, ⟨d, rfl, rfl, rfl⟩, ⟨d, rfl, rfl, rfl⟩, cell_join h⟩
  · rintro ⟨_, _, ⟨a, ha, hf, rfl⟩, ⟨b, hb, -, rfl⟩, hj⟩
    have hl := FMap.join_iff.1 hj.1.1.2 k
    change OJoin ((FMap.single k a).val k) ((FMap.single k b).val k) _ at hl
    rw [FMap.val_single_self, FMap.val_single_self] at hl
    obtain ⟨c, hc, -⟩ := OJoin.some_some_iff.1 hl
    exact ⟨c, by rw [hc.2.2.2.2, ha, hb]; norm_num, hc.2.2.1.trans hf, join_func hj (cell_join hc)⟩

theorem tok_assn (q : ℚ) (k : A) (Q : Counting.IFam A) :
    liftP (isemW (.tok q k Q)) = atE (iThr A) q k Q := by
  ext p
  constructor
  · rintro ⟨⟨c, hq, hQ, hc⟩, ho⟩
    exact ⟨c, hq, hQ, Prod.ext hc ho⟩
  · rintro ⟨c, hq, hQ, rfl⟩
    exact ⟨⟨c, hq, hQ, rfl⟩, rfl⟩

end
end SSA.CASChoiceTyping.Proofs
