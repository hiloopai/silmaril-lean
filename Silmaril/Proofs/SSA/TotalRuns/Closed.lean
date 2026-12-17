module

public import Silmaril.SSA.KrishnaswamiDesignations.Conc.Closed.Thms
public import Silmaril.SSA.KrishnaswamiOpSpecs.Conc.MachBlock.Thms
public import Silmaril.SSA.RunCong.Closed.Thms
public import Silmaril.SSA.KrishnaswamiRevised.Thread.PartsTot.Thms
public import Silmaril.SSA.Krishnaswami.Thread.Total.Thms

/-! Proof of P1 in Neel Krishnaswami's *ssa-v2*, concurrent total runs §6.
The projection of the exit obligation follows his `CValidRegT.run_tripleTotal`. -/

public section
namespace SSA.TotalRuns.Proofs

section Tree

open Nom SepAlg Pool
open scoped Pointwise ProdAlg
universe u

variable {A W F X : Type u} [DecidableEq A] [Infinite A] [NomSepAlg A W]
  [Nominal A F] [Nominal A X] {S : ActSig.{u}} [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] {M : Machine A S W}

private theorem observe {c d : Tree S.R X} {w : W} (h : OutLe (M.out c w) (M.out d w)) :
    ¬ M.Faults c w ∧ (∀ r, M.ExitsTo c w r → M.ExitsTo d w r) ∧
      (M.Diverges c w → M.Diverges d w) := by
  obtain ⟨l, r, hl, hr, incl⟩ := h
  have lc : ¬ M.Faults c w := by intro hc; simp [Machine.out, hc] at hl
  have rd : ¬ M.Faults d w := by intro hd; simp [Machine.out, hd] at hr
  rw [Machine.out, ite_eq_right lc, Option.some.injEq] at hl
  rw [Machine.out, ite_eq_right rd, Option.some.injEq] at hr
  subst l
  subst r
  refine ⟨lc, ?_, ?_⟩
  · rintro o ⟨B, x, w', hx, rfl⟩
    rcases incl (Or.inl ⟨B, x, w', hx, rfl⟩) with ⟨B', y, v, hy, he⟩ | ⟨_, hbad⟩
    · exact ⟨B', y, v, hy, Option.some.inj he⟩
    · cases hbad
  · intro hd
    rcases incl (Or.inr ⟨hd, rfl⟩) with ⟨_, _, _, _, hbad⟩ | ⟨hdiv, _⟩
    · cases hbad
    · exact hdiv

variable {sem : F → Set (Part A W F)} {Pre : Set W} {Post : Set (X × W)}
  {c : Tree (thrSigF A F S).R X}

theorem closed_of_witnesses (hE : M.Equivariant) (hI : M.NoInvent)
    (h0 : ∀ a w, M.step a w ≠ some ∅)
    (witness : ∀ h ∈ Pre, ∃ D d, LeRet M sem D c d (h, emp) ∧
      M.withSched.TripleTotal (run (St.init d.forget)) {h} Post) :
    M.withSched.TripleTotal (run (St.init c.forget)) Pre Post := by
  constructor
  · intro h hp g w hj
    obtain ⟨D, d, hd, ht, _⟩ := witness h hp
    obtain ⟨hf, hx, _⟩ := observe (LeRet.out_closed_runs hE hI hd hj)
    refine ⟨hf, ?_⟩
    intro B x w' hex
    obtain ⟨B', y, v, hex', he⟩ := hx _ ⟨B, x, w', hex, rfl⟩
    obtain ⟨C, z, h', v', hr, rest⟩ := (ht h rfl g w hj).2 B' y v hex'
    exact ⟨C, z, h', v', he.trans hr, rest⟩
  · intro h hp g w hj
    obtain ⟨D, d, hd, _, ht⟩ := witness h hp
    obtain ⟨nd, nb⟩ := ht h rfl g w hj
    have le := LeRet.out_closed_runs hE hI hd hj
    have plus := LeRet.outPlus_closed_runs hE hI h0 hd hj
    exact ⟨fun h => nd ((observe le).2.2 h), fun h => nb (le.outPlus_iff.mp plus h)⟩

theorem closed [Nonempty F] (hE : M.Equivariant) (hI : M.NoInvent)
    (hW : NomSepAlg.W1 A W) (h0 : ∀ a w, M.step a w ≠ some ∅)
    {lvl : F → ℕ} {Q : Set (X × Part A W F)} {s : Finset A} (hQ : Supports (↑s : Set A) Q)
    (witness : ∀ h ∈ Pre, ∃ D d D', LeRet M sem D c d (h, emp) ∧ supp h ⊆ D' ∧
      M.SafeDTotRev True sem lvl (retPost True Q) (fun _ _ => ∅) D' d (h, emp) ⊤ ∅) :
    M.withSched.TripleTotal (run (St.init c.forget)) Pre (Machine.plus Q) := by
  apply closed_of_witnesses (sem := sem) hE hI h0
  intro h hp
  obtain ⟨D, d, D', le, hs, ht⟩ := witness h hp
  refine ⟨D, d, le, Machine.run_tripleTotal (sem := sem) (lvl := lvl) (tot := True) trivial hE hW hQ ?_⟩
  rintro h' rfl
  exact ⟨D', hs, ht.safeTot⟩

end Tree

section Region
open Designated Designated.SC Designated.Ref Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W : Type} [DecidableEq A] [Infinite A] [NomSepAlg A W] {S : Sig}
  {B : S.BaseDes} {H : S.ThrDes} {I : Model A B W} {T : ThrModel I.toInterpretation H}
  {a : S.Ty} {Q : CAssn T [a]} {φ : Fx} {Pre : Set W} {c : T.Tr (I.ty a)}

-- As in Krishnaswami's CValidRegT.run_tripleTotal, splitting off the
-- initial obligation in the exit assertion forces the final lockset empty.
theorem closed_at [Nonempty T.Fml] (hE : I.mach.Equivariant) (hI : I.mach.NoInvent)
    (hW : NomSepAlg.W1 A W) (h0 : ∀ k w, I.mach.step k w ≠ some ∅)
    (witness : ∀ h ∈ Pre, ∃ D d D', Pool.LeRet I.Mt T.sem D c d (h, emp) ∧ supp h ⊆ D' ∧
      SafeAtT (.arr a ((Designated.Ref.obsA T [a] ⊤ ∅).star Q) φ) (PUnit.unit : I.env []) D' d
        ((h, emp), .obs ⊤ ∅) ⊤ ∅) :
    I.Mt.withSched.TripleTotal (run (St.init c.forget)) Pre (Machine.plus (exitPostT Q)) := by
  apply closed (sem := T.sem) (lvl := T.lvl) (Model.mt_equivariant hE)
    (Model.mt_noInvent hI hW) hW (Model.mt_not_blocked h0) (supports_exitPostT Q)
  intro h hh
  obtain ⟨D, d, D', le, sh, ht⟩ := witness h hh
  refine ⟨D, d, D', le, sh, Machine.SafeDTotRev.conseq ht ?_ (fun _ _ => subset_rfl)⟩
  rintro O _ y ⟨⟨o, q, ⟨ho, he⟩, hq, hj⟩, _⟩
  have ob : Join (Obs.obs ⊤ ∅) q.2 (Obs.obs ⊤ O) := he ▸ hj.2
  rcases Obs.join_iff.mp ob with ⟨bad, _⟩ | ⟨hn, eq⟩
  · cases bad
  · have hp : y.2 = q.1 := join_func (show Join emp q.1 y.2 from ho ▸ hj.1)
      (join_comm (join_emp _))
    refine ⟨?_, fun _ => ?_⟩
    · change (y.2, Obs.none) ∈ Q.sat (PUnit.unit, y.1)
      rw [hp, ← hn]
      exact hq
    · exact (Obs.obs.inj eq).2

end Region
end SSA.TotalRuns.Proofs
