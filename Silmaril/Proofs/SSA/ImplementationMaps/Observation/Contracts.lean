module

public import Silmaril.SSA.ImplementationMaps.Observation.Defs
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Strict
import Silmaril.Proofs.SSA.ImplementationMaps.Observation.Expansion

/-!
Transfer framed triples and all effect predicates between machines.
The nonblocking argument adapts Neel Krishnaswami's `lean/SSA/Run/Behave.lean`.
-/

public section

namespace SSA.Ref.ImplementationMaps.Proofs

open Nom Machine

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S T : ActSig} {W X : Type}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)]
  [∀ k, Nominal 𝔸 (T.Arg k)] [∀ k, Nominal 𝔸 (T.Ret k)]
  [NomSepAlg 𝔸 W] [Nominal 𝔸 X] {N : Machine 𝔸 S W} {M : Machine 𝔸 T W}
  {c : Tree S.R X} {d : Tree T.R X} {P : Set W} {Q : Set (X × W)}
  {m : Mode} {D : Finset 𝔸} {ε : Fx} {φ : X → Fx}

private theorem move_triple (k : Preserves M N c d) (h : N.Triple c P Q) : M.Triple d P Q := by
  intro h₀ hp g w j
  obtain ⟨nf, good⟩ := h h₀ hp g w j
  obtain ⟨ok, ex, _⟩ := (out_iff nf).mp (k w nf)
  refine ⟨ok, fun B x v e => ?_⟩
  obtain ⟨B', x', w', e', ho⟩ := (ex _).mpr ⟨_, _, _, e, rfl⟩
  obtain ⟨A, y, h', u, ho', hg, hq, hj, q⟩ := good B' x' w' e'
  exact ⟨A, y, h', u, ho.trans ho', hg, hq, hj, q⟩

private theorem move_psi (he : N.Equivariant) (hw : NomSepAlg.W1 𝔸 W)
    (k : Preserves M N c d) {p : Pred} (h : N.Psi p D c P) : M.Psi p D d P := by
  cases p with
  | ro =>
    intro u hp g w hj
    obtain ⟨nf, good⟩ := h u hp g w hj
    obtain ⟨ok, ex, div⟩ := (out_iff nf).mp (k w nf)
    exact ⟨ok, by simpa only [ex, div] using good⟩
  | det =>
    intro u hp g w hj
    obtain ⟨nf, good⟩ := h u hp g w hj
    obtain ⟨ok, ex, div⟩ := (out_iff nf).mp (k w nf)
    exact ⟨ok, by simpa only [ex, div] using good⟩
  | nb =>
    intro u hp g w hj
    obtain ⟨nf, someOut, good⟩ := h u hp g w hj
    obtain ⟨ok, ex, div⟩ := (out_iff nf).mp (k w nf)
    refine ⟨ok, by simpa only [ex, div] using someOut, fun B x v e dis => ?_⟩
    obtain ⟨_, _, _, e', eq⟩ := (ex _).mpr ⟨_, _, _, e, rfl⟩
    obtain ⟨A, y, t, et, eq', dis'⟩ := e'.exists_rep_disjoint he (D ∪ supp u ∪ supp g)
    obtain ⟨u', j', s'⟩ := good A y t et dis'
    exact nb_rep hw (eq.trans eq') dis dis' j' s'

theorem move_holds (he : N.Equivariant) (hw : NomSepAlg.W1 𝔸 W)
    (k : Preserves M N c d) (b : m = .tot → Preserves (strict M) (strict N) c d)
    (h : N.HoldsL m ε D c P Q φ) : M.HoldsL m ε D d P Q φ := by
  refine ⟨?_, fun p hp => ⟨move_psi he hw k (h.2 p hp).1, move_triple k (h.2 p hp).2⟩⟩
  cases m with
  | part => exact move_triple k h.1
  | tot =>
    refine ⟨move_triple k h.1.1, fun u hp g w hj => ?_⟩
    have nf := (h.1.1 u hp g w hj).1
    obtain ⟨nd, nb⟩ := h.1.2 u hp g w hj
    have ns : ¬ (strict N).Faults c w := mt strict_faults.mp (not_or.mpr ⟨nf, nb⟩)
    have ms := ((out_iff ns).mp (b rfl w ns)).1
    exact ⟨mt ((out_iff nf).mp (k w nf)).2.2.mpr nd, (not_or.mp (mt strict_faults.mpr ms)).2⟩

variable {Sg : Sig} {I : Model 𝔸 Sg W} {F : Syntax I} (keep : F.body I.sched.ch.kind = none)
  (he : I.mach.Equivariant) (hi : I.mach.NoInvent) (hw : NomSepAlg.W1 𝔸 W)
  {e : I.T X} {s : Finset 𝔸}

include he hi hw in
theorem expand_holds (hu : m = .tot → Unblocked F) (hs : Supports (↑s : Set 𝔸) e)
    (h : (reduct F keep).M.HoldsL m ε D e P Q φ) :
    I.M.HoldsL m ε D (expand F.fullCode e) P Q φ :=
  move_holds (withGhost_equivariant (reduct_equivariant keep he)) hw
    (fun _ nf => reduct_out keep he hi hw hs nf) (fun hm => strict_forward keep he hi hw (hu hm) hs) h

include he hi hw in
theorem reflect_holds (hp : Progress F) (hs : Supports (↑s : Set 𝔸) e)
    (h : I.M.HoldsL m ε D (expand F.fullCode e) P Q φ) :
    (reduct F keep).M.HoldsL m ε D e P Q φ :=
  move_holds (withGhost_equivariant he) hw (reverse_out keep he hi hw hp hs)
    (fun _ => strict_reverse keep he hi hw hp hs) h

end SSA.Ref.ImplementationMaps.Proofs
