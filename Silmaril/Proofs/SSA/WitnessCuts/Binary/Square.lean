module

public import Silmaril.Proofs.SSA.WitnessCuts.Binary.Ports

/-! Identity simulation between loops at different recursive invariants. -/

@[expose] public noncomputable section
namespace SSA.WitnessCuts.Proofs
open Ref SSA.Std BaseStructure BasePreservation.Escape RecordDerivations RecordSaturation
open Conservativity.Sequential (embed embed_ssubst)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L : LTyR (model N) Γ l} {B : LTyR (model N) Γ k} {C D : LTyR (model N) Γ j}
    {t u : RTm (model N) Γ l (.lab k)}
    {r s : RTm (model N) Γ (.prod k j) (.lab j)}

abbrev rewire (r : RTm (model N) Γ (.prod k j) (.lab j)) :=
  r.ssubst (.pair (.fst .stoup) (.snd .stoup))

theorem reassemble {Z : LTyR (model N) Γ (.prod k j)}
    (v : Lbl sig Γ (.prod k j) j) (a : Types Z (embed (model N) v) C) :
    Outer RecordRule (.eqLab Z (embed (model N) v) (rewire (embed (model N) v)) C) := by
  have e := (LEqv.refl v).ssubst (LEqv.pair_eta .stoup)
  rw [LTm.ssubst_stoup] at e
  have f := record_of_leqv e.symm a
  rw [embed_ssubst] at f
  exact f

/-- Compare different loop invariants at a common seed. No syntactic
substitution into the second body and no unfolding of either loop. -/
theorem simulate (i : Inc C D) (h : Nonallocating r)
    (a : Checks (.prod B C) r C) (b : Checks (.prod B D) s D)
    (f : Checks L (.fix u r) C) (g : Checks L (.fix u s) C)
    (e : Proven (.eqLab (anyExit N Γ (.prod k j)) r s C)) :
    Proven (.eqLab L (.fix u r) (.fix u s) C) := by
  obtain ⟨v, _, rfl⟩ := h
  have p := (a.output ((Inc.id B).prod i)).at_exit
  have eq := change_exits p (b.input i).at_exit e
  have sq := (reassemble v p).derive.symmLab.transLab eq
  let M := C.set .none
  let M' := D.set .none
  have round {x : RTm (model N) Γ (.prod k j) (.lab j)} {J : LTyR (model N) Γ j}
      (c : Checks (.prod B J) x J) :
      Proven (.lab .part ((B.prod (J.set .none)).set .one) x ((J.set .none).set .none)) := by
    simp only [LTyR.set, LTyR.set_set]
    exact c.at_exit.narrowLab (Inc.id (.prod B J)).sub
  have m : Proven (.lab .tot (M'.set .one) .stoup (M.set .one)) := by
    simp only [M, M', LTyR.set_set]
    exact Der.subLab .stoup (i.set .one)
  have z : Proven (.eqLab (.prod B M') (rewire (embed (model N) v)) s M) :=
    sq.effEqLab (by simp only [M', LTyR.set, LTyR.set_set]) (LTyR.set_set ..).symm
  have sim : Proven (.eqLab L (.fix u (embed (model N) v)) (.fix u s) M) :=
    .fixSim (h := .stoup) (φh := .one) (.inl trivial) (round a) (round b)
      m f.at_exit g.at_exit z
  exact sim.effEqLab rfl (LTyR.set_set ..)

end SSA.WitnessCuts.Proofs
