module

public import Silmaril.SSA.Krishnaswami.Run.Sys.Thms

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Run/SysFirst.lean
   Revision 418a92e2115fbe42c3517ba368f32d789c8cb00f. See docs/ssa/guides/ssa-krishnaswami-dec16.md. -/

/-!
# The first step of the second kind (theorems.md (A6), for a pool)

A system whose steps are of two kinds, `a` and `b` (`Sys3`).  A run of it has a first step of the second
kind, or it has none: then it is a run of the system in which the threads of the second kind do
not run.  This is the one use of the excluded middle in (A6): a thread that is local takes its
next step somewhere in the run, or never.

* `Sys.Fin Φ d s`: what a finite run shows: it comes to a state in `Φ`, which diverges if `d`.
  `Sys.Fin.of_reach`, `Sys.Sim.fin`: after a finite run, and along a relation that is kept.
* `Sys3.alone`: the steps of the first kind, and the moves.
* `Sys3.reach_first`, `Sys3.div_first`, `Sys3.inf_first`: a finite run, a divergence and an infinite run
  are those of `alone`, or they are a run of `alone`, a step of the second kind, and the rest.
* `Sys3.fin_first`: so for what a finite run shows.
-/

@[expose] public section

namespace SSA

namespace Sys

variable {St : Type*} (S : Sys St)

/-- What a finite run shows: it comes to a state in `Φ`, and the system diverges there if `d`. -/
def Fin (Φ : St → Prop) (d : Bool) (s : St) : Prop :=
  ∃ w, S.Reach s w ∧ Φ w ∧ (d = true → S.Div w)

variable {S}

theorem Fin.of_reach {Φ : St → Prop} {d : Bool} {s s' : St} (hr : S.Reach s s')
    (h : S.Fin Φ d s') : S.Fin Φ d s := by
  obtain ⟨w, hw, hΦ, hd⟩ := h
  exact ⟨w, hr.trans hw, hΦ, hd⟩

theorem Fin.mono {Φ Φ' : St → Prop} {d : Bool} {s : St} (hΦ : ∀ w, Φ w → Φ' w)
    (h : S.Fin Φ d s) : S.Fin Φ' d s := by
  obtain ⟨w, hw, h1, hd⟩ := h
  exact ⟨w, hw, hΦ w h1, hd⟩

/-- What a finite run shows, along a relation under which each step is a step and each move a
move. -/
theorem Sim.fin {St' : Type*} {U : Sys St} {V : Sys St'} {R : St → St' → Prop} (hS : Sim U V R)
    {Φ : St → Prop} {Φ' : St' → Prop} (hΦ : ∀ u v, R u v → Φ u → Φ' v) {d : Bool} {u : St}
    {v : St'} (hR : R u v) (h : U.Fin Φ d u) : V.Fin Φ' d v := by
  obtain ⟨w, hw, h1, hd⟩ := h
  obtain ⟨w', hw', hR'⟩ := hS.reach hR hw
  exact ⟨w', hw', hΦ w w' hR' h1, fun e => hS.div hR' (hd e)⟩

end Sys

namespace Sys3

variable {St : Type*} (W : Sys3 St)

/-- The steps of the first kind, and the moves: the threads of the second kind do not run. -/
def alone : Sys St where
  step := W.a
  move := W.m
  bot := W.bot₁

variable {W}

theorem alone_tr {s s' : St} (h : W.alone.tr s s') : W.joined.tr s s' :=
  h.elim (fun h => Or.inl (Or.inl h)) fun h => Or.inr h

theorem alone_reach {s s' : St} (h : W.alone.Reach s s') : W.joined.Reach s s' :=
  Sys.rtg_mono (fun _ _ h => alone_tr h) h

/-- The system in which the threads of the second kind do not run is simulated by the whole. -/
theorem alone_sim : Sys.Sim W.alone W.joined Eq where
  step := fun _ _ u' e hs => ⟨u', e ▸ Or.inl hs, rfl⟩
  move := fun _ _ b u' e hm => ⟨b, u', e ▸ hm, fun h => h, rfl⟩
  bot := fun _ _ e hb => e ▸ Or.inl hb

end Sys3

end SSA
