module

public import Silmaril.SSA.LawsAudit.Tokens.Defs
public import Silmaril.SSA.ClosedPoolSafety.Standard.Thms
public import Silmaril.SSA.Krishnaswami.Conc.MetaDerived.Thms

/-!
# Token entailments and the limits of exclusivity

New results for Neel Krishnaswami's *ssa-v2*, `notes/concurrent/syntax.md`
§§1.6, 3.11–12, `proofs-syntax.md` S5 and `equations.md` §4.12.
The splitting proof generalizes his `Std.cellA_split`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

namespace SSA.LawsAudit.Tokens.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {S : Sig} {W : Type} [NomSepAlg 𝔸 W]
  {I : Model 𝔸 S W} {T : ThrModel I} {Γ : Ctx S}

/-- Two framed assertions that each require an obligation token have empty product. -/
theorem obligations {P F : CAssn T Γ}
    (hp : ∀ γ z, z ∈ P.sat γ → z.2 ≠ Obs.none)
    (hf : ∀ γ z, z ∈ F.sat γ → z.2 ≠ Obs.none) : P.star F = .bot := by
  refine Assn.ext fun γ => Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro _ ⟨p, f, h1, h2, hj⟩
  exact (Obs.eq_none_or_of_join hj.2).elim (hp γ p h1) (hf γ f h2)

/-- Even handles carrying different formulas cannot name the same thread twice. -/
theorem handles (x : Tm S .pure Γ (.base T.tid)) (P Q : FmlIn T Γ) :
    (handle x P).star (handle x Q) = .bot := by
  refine Assn.ext fun γ => Set.eq_empty_iff_forall_notMem.mpr ?_
  rintro z ⟨p, f, hp, hf, hj⟩
  let a := T.tidN.nm (I.val x γ)
  have h : Join p.1 f.1 z.1 := hj.1
  rw [hp.1, hf.1] at h
  have hu := h.2.1 a
  simp only [hdl, a, FMap.val_single_self] at hu
  obtain ⟨_, hc, _⟩ := OJoin.some_some_iff.mp hu
  exact Excl.not_cjoin hc

variable {q r : ℚ} {hq : 0 < q} {hr : 0 < r} {uq : q ≤ 1} {ur : r ≤ 1}
  {v : Tm S .pure Γ (.base T.lck)} {A B : FmlIn T Γ}

/-- Compatible shares agree on the closed formula, respect the unit bound
and cannot both be held. -/
theorem shares {s t : Bool} {γ : I.env Γ} {z : LPart 𝔸 W T.Fml}
    (h : z ∈ ((cellA q hq uq s v A).star (cellA r hr ur t v B)).sat γ) :
    A.at γ = B.at γ ∧ q + r ≤ 1 ∧ ¬ (s = true ∧ t = true) := by
  obtain ⟨p, f, hp, hf, hj⟩ := h
  have h' : Join p.1 f.1 z.1 := hj.1
  rw [hp.1, hf.1] at h'
  have hu := h'.2.2.1 (T.lckN.nm (I.val v γ))
  simp only [cellAt, cell, FMap.val_single_self] at hu
  obtain ⟨c, hc, _⟩ := OJoin.some_some_iff.mp hu
  obtain ⟨he, _, eq, hn, _⟩ := LCell.cjoin_iff.mp hc
  exact ⟨he, eq.symm.trans_le c.le, hn⟩

/-- Split a plain or held share. The second share is plain. -/
theorem split (s : Bool) (u : q + r ≤ 1) :
    (cellA q hq uq s v A).star (lockA r hr ur v A) =
      cellA (q + r) (add_pos hq hr) u s v A := by
  refine Assn.ext fun γ => Set.ext fun z => ?_
  have hj : Join (cellAt q hq uq s v A γ) (cellAt r hr ur false v A γ)
      (cellAt (q + r) (add_pos hq hr) u s v A γ) :=
    Std.join_cell ⟨rfl, rfl, rfl, fun h => Bool.false_ne_true h.2, (Bool.or_false s).symm⟩
  constructor
  · rintro ⟨p, f, hp, hf, h⟩
    have h1 : Join p.1 f.1 z.1 := h.1
    have h2 : Join p.2 f.2 z.2 := h.2
    rw [hp.1, hf.1] at h1
    rw [hp.2, hf.2] at h2
    exact ⟨join_func h1 hj, join_func h2 (Obs.join_none_left _)⟩
  · rintro ⟨h1, h2⟩
    refine ⟨(_, Obs.none), (_, Obs.none), ⟨rfl, rfl⟩, ⟨rfl, rfl⟩, ?_, ?_⟩
    · rwa [h1]
    · change Join Obs.none Obs.none z.2
      rw [h2]
      exact Obs.join_none_left _

/-- In opposite orders the second total acquire would require opposite
strict inequalities, even for different initial obligations. -/
theorem incompatible_orders {i j : ℕ} {m n : WithTop ℕ} {U V : Finset ℕ}
    (h : Below j m (insert i U)) : ¬ Below i n (insert j V) := by
  exact fun k => Nat.lt_asymm (h.2 i (Finset.mem_insert_self ..))
    (k.2 j (Finset.mem_insert_self ..))

open SSA.Std ThreadCounterexamples ClosedPoolSafety

/-- A genuine total typing. Neither the parent nor the child joins or detaches. -/
theorem keep_total :
    CDer (specs 𝔸) (eff 𝔸) (ax 𝔸) (.reg .tot (kept 𝔸) (keep 𝔸) (root 𝔸 [])
      (Fx.both Fx.nbOnly (Fx.both Fx.one Fx.one))) := by
  unfold keep
  refine CDer.conseq .tot (CDer.forkBoth (𝓔 := eff 𝔸) .tot (P := emptyF 0) (Q := emptyF 0)
    (F := root 𝔸 []) (φ := Fx.one) (εc := Fx.one) (ε := Fx.one)
    (fun _ => thr_precise _) (fun _ _ => thr_noHeld _) ?_ ?_) ?_
  · exact Std.CDer.exit .tot .unit (Fx.le_refl _) (fun _ _ h => h)
  · unfold kept
    refine Std.CDer.exit .tot (.var .z) (Fx.le_refl _) ?_
    rw [Std.star_comm]
    intro γ z h
    rw [Model.val_var]
    exact h
  · rw [emptyF, fml_emp_assn, Std.emp_star]
    exact fun _ _ h => h

/-- A finite scheduler exit exists from the empty heap beside every heap frame. -/
theorem keep_exits (g : Heap 𝔸) :
    ∃ B a w, (model 𝔸).M.PoolExits (closedPool (keep 𝔸)) g B a w := by
  exact (standard_total_progress keep_total ⟨rfl, rfl⟩ (join_comm (join_emp g))
    (.refl _ _)).2.2.2.2

end SSA.LawsAudit.Tokens.Proofs
