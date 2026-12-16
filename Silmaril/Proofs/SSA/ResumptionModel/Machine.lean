module

public import Silmaril.SSA.ResumptionModel.Machine.Defs

public section

namespace Silmaril.SSA.ResumptionModel.Proofs

open _root_.SSA _root_.SSA.Nom
universe u
variable {𝔸 W : Type u} [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W]
  {S : ActSig.{u}} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] {M : Machine 𝔸 S W}
  (Fml X : Type u) [Nominal 𝔸 Fml] [Nominal 𝔸 X]
  (hE : M.Equivariant) (hI : M.NoInvent) (hW : NomSepAlg.W1 𝔸 W)
  {E : Env 𝔸 W} [MulAction (FinPerm 𝔸) E.Q] {G : Finset 𝔸} (hN : E.Named G)

theorem treeTransition_covariant : Covariant (E.nenv hN) (treeTransition Fml X hE hI hW hN) := by
  have hs := Machine.nsupp_segFam hE hI hW hN (s := ∅) (f := cutTree (Fml := Fml) (X := X))
    (fun π _ t => Tree.smul_cut π t.1)
  rw [Finset.union_empty] at hs
  intro π fix t p
  change Renames π (M.segFam E G (mapTree project (cutTree t)) p)
    (M.segFam E G (mapTree project (cutTree (π • t))) (π • p))
  rw [segFam_map hE hI hW hN, segFam_map hE hI hW hN]
  exact renames_map _ ⟨hs.ex π fix t p, hs.dead π fix t p, hs.inf π fix t p⟩

theorem treeTransition_fitting (i : Test 𝔸 W) (t : Threads 𝔸 Fml S X) :
    (treeTransition Fml X hE hI hW i.named t).1.1 i.pos = first M t i := by
  exact segFam_map hE hI hW i.named _ _ _

theorem treeTransition_bound :
    EndBound (ExitCode 𝔸 S (W × E.FsQ)) (E.nenv hN) (treeTransition Fml X hE hI hW hN) := by
  exact fun t p => bounded_segFam M E G (mapTree project (cutTree t)) p

/-- In a single named environment, the actual trees have a unique interpretation. -/
theorem tree_denotation :
    ∃ (Z : Type u) (_ : Nominal 𝔸 Z) (b : Transition Fml X Z (E.nenv hN)),
      Covariant (E.nenv hN) b ∧ EndBound (ExitCode 𝔸 S (W × E.FsQ)) (E.nenv hN) b ∧
      (∀ (Y : Type u) [Nominal 𝔸 Y] (a : Transition Fml X Y (E.nenv hN)),
        Covariant (E.nenv hN) a → EndBound (ExitCode 𝔸 S (W × E.FsQ)) (E.nenv hN) a →
        ∃! f : Arrow 𝔸 Y Z, SegmentHom (E.nenv hN) a b f) ∧
      ∃! f : Arrow 𝔸 (Threads 𝔸 Fml S X) Z, SegmentHom (E.nenv hN)
        (treeTransition Fml X hE hI hW hN) b f := by
  obtain ⟨Z, inst, b, hc, hb, hf⟩ := segment_final Fml X (E.nenv hN) (ExitCode 𝔸 S (W × E.FsQ))
  exact ⟨Z, inst, b, hc, hb, hf, hf _ _ (treeTransition_covariant Fml X hE hI hW hN)
    (treeTransition_bound Fml X hE hI hW hN)⟩

theorem waitBound_exitCode (S : ActSig.{u}) :
    WaitBound (ExitCode 𝔸 S (W × E.FsQ)) (E.nenv hN) := by
  intro p
  refine ⟨fun i => some (i.1, Res.mk i.2.1 (Seg.Pt.pt, i.2.2.2)), ?_⟩
  rintro ⟨m, o⟩ ⟨N, p', _, rfl⟩
  exact ⟨(m, N, [], p'), rfl⟩

/-- A countable path alphabet, name set and position space suffice. -/
theorem countable_treeTransition [Countable 𝔸] [Countable (Σ a, S.R a)]
    [Countable W] [Countable E.FsQ] :
    WaitBound ℕ (E.nenv hN) ∧ EndBound ℕ (E.nenv hN) (treeTransition Fml X hE hI hW hN) := by
  let _ : Countable Seg.Mark := Function.Injective.countable
    (f := fun m : Seg.Mark => (m.moved, m.marked)) (fun _ _ e =>
      Seg.Mark.ext (congrArg Prod.fst e) (congrArg Prod.snd e))
  obtain ⟨i⟩ := nonempty_embedding_nat (ExitCode 𝔸 S (W × E.FsQ))
  exact ⟨fun p => bounded_mono (waitBound_exitCode hN S p) i,
    fun y p => bounded_mono (treeTransition_bound Fml X hE hI hW hN y p) i⟩

variable (𝔸 W)

/-- Even with a constant empty frame, a single name-free move can distinguish
more positions than any proposed machine-only bound. -/
theorem no_uniform_wait_bound (K : Type u) :
    ∃ (E : Env 𝔸 W) (_ : MulAction (FinPerm 𝔸) E.Q) (h : E.Named ∅),
      ¬ WaitBound K (E.nenv h) := by
  let E : Env 𝔸 W := ⟨Set K, fun _ => SepAlg.emp, fun _ N _ _ => N = ∅⟩
  let _ : MulAction (FinPerm 𝔸) E.Q := (Nominal.discrete 𝔸 E.Q).toMulAction
  have h : E.Named ∅ := by
    refine ⟨fun π _ _ => (NomSepAlg.smul_emp π).symm, ?_, fun _ _ _ _ _ _ _ _ _ _ => rfl⟩
    intro π _ q N acc q' eq
    change N = ∅ at eq
    change N.map π.toEmbedding = ∅
    rw [eq, Finset.map_empty]
  refine ⟨E, inferInstance, h, fun hb => ?_⟩
  let p (A : Set K) : W × E.FsQ := (SepAlg.emp, ⟨A, ∅, fun _ _ => rfl⟩)
  let m : Seg.Mark := ⟨true, false⟩
  let obs := Seg.waitN.{u,u} (E.nenv h) (p ∅)
  have moves (A : Set K) : Seg.NMoves (E.nenv h) m (p ∅) ∅ (p A) := by
    have hm : (E.nenv h).move (p ∅) ∅ false (p A) :=
      ⟨rfl, rfl, ⟨_, SepAlg.join_emp _⟩, Finset.disjoint_empty_left _⟩
    simpa only [Finset.empty_union, mul_one] using Seg.NMoves.head hm (.refl _)
  let f (A : Set K) : obs.ex := ⟨(m, Res.mk ∅ (Seg.Pt.pt, p A)), ∅, p A, moves A, rfl⟩
  have hi : Function.Injective f := by
    intro A B he
    obtain ⟨π, eq, _⟩ := Res.mk_eq_mk.mp (congrArg (fun z => z.1.2) he)
    exact congrArg (fun z => z.2.2.1) eq
  obtain ⟨j⟩ := (bounded_iff obs.ex).mp (hb (p ∅))
  exact Function.cantor_injective (j ∘ f) (j.injective.comp hi)

end Silmaril.SSA.ResumptionModel.Proofs
