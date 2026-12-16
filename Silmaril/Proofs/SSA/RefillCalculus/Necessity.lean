module

public import Silmaril.SSA.RefillCalculus.Core.Thms

/-! Sharpness of the two refill tests in the sequential calculus
of Neel Krishnaswami. Probe with a unit exit in every frame. -/

public section

namespace SSA.RefillCalculus.Proofs

open Nom SepAlg Ref Machine FreshRefill

variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W]
  {S : Sig} {I : Model N S W} {Γ : Ctx S} {l : S.LTy}
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
  (h1 : NomSepAlg.W1 N W) (h2 : NomSepAlg.W2 N W)

include he in
private theorem room_of_exit {Q : Assn I Γ} {r : RTm I Γ l .reg} {γ : I.env Γ} {w : W}
    {o : Res N (I.lab l × W)} (ex : I.M.ExitsTo ((put Q r).den γ) w o) :
    ∃ a p, p ∈ (Q.wk (A := .unit)).sat (γ,a) ∧ ∃ v, Join w p v := by
  rw [put_den] at ex
  obtain ⟨B, y, v, step, _⟩ := ex
  obtain ⟨_, _, _, _, _, _, a, _⟩ :=
    step.of_bind (withGhost_equivariant he) (supports_inhale (Q.wk (A := .unit)) γ) ∅
  obtain ⟨O, st, hb, _⟩ := exits_op_iff.mp a
  have u : inhaleSet ((Q.wk (A := .unit)).fam γ) w = O := Option.some.inj st
  rw [← u] at hb
  obtain ⟨z, p, t, hp, j, _⟩ := hb
  exact ⟨z, p, hp, t, j⟩

include he hi h1 in
private theorem take_at (P : Assn I Γ) (hp : Silmaril.SSA.FixIgnores.Precise P)
    (γ : I.env Γ) {g p w : W} (p' : p ∈ P.sat γ) (j : Join g p w) (r : RTm I Γ l .reg) :
    I.M.out ((take P r).den γ) w = I.M.out (r.den γ) g := by
  rw [take_den]
  have st : I.M.step (exhA (actSigOf S I.base) (.unit : S.Ty) ((P.wk (A := .unit)).fam γ)) w =
      some {Res.mk ∅ ((PUnit.unit : I.ty .unit), g)} := by
    change orFault (exhaleSet ((P.wk (A := .unit)).fam γ) w) = _
    rw [exhaleSet_eq (e := .unit) (hp γ) j p' h1, orFault_singleton]
    rfl
  exact out_op_bind_uniq (withGhost_equivariant he) (withGhost_noInvent hi h1)
    (fun π h _ => r.supports_den γ π h) st

include he hi h1 h2 in
/-- Testing disposal just before a unit exit at the original part
and all frames is equivalent to room. -/
theorem room_iff_discard (P Q R : Assn I Γ)
    (hp : Silmaril.SSA.FixIgnores.Precise P) (hr : Silmaril.SSA.FixIgnores.Precise R)
    (sub : Q.Entails R) :
    P.Room (Q.wk (A := .unit)) ↔
      AgreeReg (take P (put Q (take R (RTm.exit .unit)))) (take P (RTm.exit .unit)) P := by
  constructor
  · intro h
    have pre : P.Entails (P.star .top) := fun _ p hp => ⟨p, emp, hp, Set.mem_univ _, join_emp _⟩
    exact agrees he hi h1 h2 (.vacated P Q R _ pre hp hr sub h)
  · intro e γ p h g w j
    have eq := e γ p h g w (join_comm j)
    rw [take_at he hi h1 P hp γ h j, take_at he hi h1 P hp γ h j, RTm.den_exit] at eq
    have ex := (outIs_ret (M := I.M) (PUnit.unit : I.ty .unit) g).of_out_eq eq
    exact room_of_exit he ((ex.2.2 _).mpr rfl)

include he hi h1 h2 in
/-- Testing disposal after generation just before a unit exit, with
arbitrary frames on emp, detects vector availability. -/
theorem available_iff_discard {n : ℕ} (Q R : Assn I (context I n Γ))
    (hr : Silmaril.SSA.FixIgnores.Precise R) (sub : Q.Entails R) :
    Available n (Q.wk (A := .unit)) ↔
      AgreeReg (generate n (put Q (take R (RTm.exit .unit)))) (generate n (RTm.exit .unit)) .emp := by
  constructor
  · intro h
    exact agrees he hi h1 h2 (.generated n Q R _ hr sub h)
  · intro e γ w δ B c
    let r : RTm I (context I n Γ) (.arr .unit) .reg := RTm.exit .unit
    have eq := e γ emp rfl w w (join_comm (join_emp w))
    obtain ⟨f, _, _, ex⟩ := behavior he hi h1 c r w (Finset.Subset.refl _)
    have ret : I.M.OutIs (r.den δ) w {Res.mk ∅ (PUnit.unit, w)} := outIs_ret _ _
    have ok := (out_eq_iff.mp eq.symm).2 (mt f.mp ret.1)
    have x := (ok.1 _).mp ((ex _).mpr ⟨_, (ret.2.2 _).mpr rfl, rfl⟩)
    obtain ⟨o, y, _⟩ := ((behavior he hi h1 c (put Q (take R r)) w (Finset.Subset.refl _)).2.2.2 _).mp x
    exact room_of_exit he y

end SSA.RefillCalculus.Proofs
