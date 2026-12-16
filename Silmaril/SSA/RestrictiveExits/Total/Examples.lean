module
public import Silmaril.SSA.RestrictiveExits.Total.Thms

open SSA SSA.Ref Silmaril.SSA.RestrictiveExits.Total
open scoped ProdAlg Silmaril.SSA.RestrictiveExits.Witness

example (i : Set ℕ) : ∃ w ∈ (input outer).sat (), w.1.1 = State.atom i :=
  at_atom outer i

example (b : Bool) :
    LEqv direct bound ∧
    CDer specs (effects outer) (noAx outer)
      (.reg .tot (tight outer) (direct.emb outer) (input outer) (effects outer).one) ∧
    CDer specs (effects outer) (noAx outer)
      (.reg .tot (tight outer) (bound.emb outer) (input outer) (effects outer).one) ∧
    ¬ CDer specs (effects outer) (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  ⟨unrefined, (both_total outer).1, (both_total outer).2, separate b _⟩

example (E : CEffAlg outer) (b : Bool) :
    CDer specs E (noAx outer)
      (.eqReg b (wide outer) (direct.emb outer) (bound.emb outer) (input outer)) ∧
    ¬ CDer specs E (noAx outer)
      (.eqReg b (tight outer) (direct.emb outer) (bound.emb outer) (input outer)) :=
  ⟨wide_eq outer b E, separate b E⟩

example (b : Bool) (E : CEffAlg outer) (h : E.pred .ro (readGrade E)) :
    CDer specs E (noAx outer)
      (.lab .tot (tight outer) ((block direct).emb outer) (entry outer (E.fx (readGrade E)))) ∧
    CDer specs E (noAx outer)
      (.lab .tot (tight outer) ((block bound).emb outer) (entry outer (E.fx (readGrade E)))) ∧
    ¬ CDer specs E (noAx outer)
      (.eqLab b (tight outer) ((block direct).emb outer) ((block bound).emb outer)
        (entry outer (E.fx (readGrade E)))) :=
  ⟨(blocks outer E h).1, (blocks outer E h).2, separate_lab b E _⟩
