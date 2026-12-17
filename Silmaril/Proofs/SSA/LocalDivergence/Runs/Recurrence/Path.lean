module

public import Silmaril.SSA.LocalDivergence.Runs.Recurrence.Defs
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Recurrence.Orbits
import Silmaril.Proofs.SSA.LocalDivergence.Runs.Successor

/-!
# An autonomous escape in a sound pool

Independent results for **Neel Krishnaswami**, *ssa-v2*,
`notes/concurrent/refinement.md` §4.15 (O), revision
`e4bd9661e941d1788c6ad5e4a84aba8863290c72`. See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.RunLimit

open Nom PoolTraces SepAlg Sys.MarkBudget
open scoped Pointwise ProdAlg

variable {A : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}} {W F Y : Type u}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)] [Nominal A Y]
  {M : Machine A S W} {sem : F → Set (Part A W F)} {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {D : Finset A} {σ ρ : Cfg A S W F Y} {q : E.Q}

variable (hw : NomSepAlg.W1 A W) (hp : ∀ a, M.PersAct a) (he : M.Equivariant)
  (hs : ∀ (π : FinPerm A) φ p, p ∈ sem φ → π • p ∈ sem (π • φ))
  (hf : FiniteOutcomes M)

namespace Proofs

include hw hp he hs hf in
private theorem step_reps (k : Known E D σ q) (ok : Ok M sem E (D, σ, q)) :
    FiniteReps (sys M sem E) ((sys M sem E).step (D, σ, q)) := by
  classical
  have g := k.env.supp_part subset_rfl k.state
  choose reps cover using fun t => node_representatives hw hp he hs hf k.pool g ok.fits t
    (fun _ _ _ _ ht => not_thrFault_step (fun bad => ok.nofault ⟨_, _, _, ht, bad⟩))
  refine ⟨(σ.pool.dom.biUnion reps).image (fun x => (x.1, x.2, q)), fun v h => ?_⟩
  cases h with
  | @mk _ _ _ _ t B N z fit st fresh =>
    obtain ⟨π, fix, mem⟩ := cover t B N _ st (fresh.mono_right Finset.subset_union_left)
    have start : stSmul π (D, σ, q) = (D, σ, q) :=
      Prod.ext (FinPerm.map_eq_of_fixes fix) (Prod.ext (k.pool π fix) (k.state π fix))
    have sim := sys_smul he hs k.env fix
    obtain ⟨y, edge, rfl⟩ := sim.step _ _ _ start.symm (EStep.mk fit st fresh)
    refine ⟨_, ?_, edge, _, sim, rfl⟩
    rw [Finset.union_eq_left.mpr ((k.supp_whole fit).trans (Finset.subset_union_left (s₂ := N)))]
    exact Finset.mem_image.mpr ⟨_, Finset.mem_biUnion.mpr ⟨t, st.mem_pool, mem⟩,
      Prod.ext rfl (Prod.ext rfl (k.state π fix).symm)⟩

include hw he hs in
/-- First enlarge and rename jointly, then drop excess reservations.
The permutation is allowed to move names learned by the pool. -/
theorem rename_delay {G V : Finset A} (named : E.Named G) (sub : G ⊆ D) (known : Known E D σ q)
    (π : FinPerm A) (fix : ∀ a ∈ G, π a = a) {n k : ℕ}
    (d : Delay (sys M sem E) n k (D, σ, q)) :
    Delay (sys M sem E) n k (V, π • σ, π • q) := by
  have rel : MoreRel E G V (D, σ, q) (D.map π.toEmbedding ∪ V, π • σ, π • q) :=
    ⟨sub, known, π, fix, rfl⟩
  have a := Delay.sim (more_sim hw he hs named V) rel d
  exact Delay.sim (s := (D.map π.toEmbedding ∪ V, π • σ, π • q)) fewer_sim ⟨Finset.subset_union_right, rfl⟩ a

variable {w : List (Letter E)} {more : Tail E}

theorem sound_along (hn : E.Named D) (ok : Sound M sem E (D, σ, q)) :
    Sound M sem (along D more) (D, σ, ⟨q, w, 0⟩) := by
  rintro ⟨U, η, v⟩ r
  obtain ⟨_, walk, rfl⟩ := (replay hn more).reach rfl r
  obtain ⟨fit, safe, sup⟩ := (ok.reach walk).here
  exact ⟨fit, safe, sup⟩

theorem known_along (k : Known E D σ q) : Known (along D more) D σ ⟨q, w, 0⟩ :=
  ⟨named k.env more, k.pool, fun π fix => congrArg (fun z => Cursor.mk z w 0) (k.state π fix)⟩

include hw hp he hs hf in
theorem trace_escape (k : Known E D σ q) (ok : Sound M sem E (D, σ, q))
    (many : Many (sys M sem (along D more)) (D, σ, ⟨q, w, 0⟩))
    (no : ¬ Infs M sem (along D more) D σ ⟨q, w, 0⟩) :
    ∃ v K x, EscapeAt M sem E D σ q w more v K x := by
  let U := sys M sem (along D more)
  have kn := known_along (w := w) (more := more) k
  have sound := sound_along (w := w) (more := more) k.env ok
  obtain ⟨path, esc⟩ := escape_of_failure many no (by
    rintro ⟨_, _, _⟩ r
    have known := Known.reach hw r kn
    exact ⟨step_reps hw hp he hs hf known (sound.reach r).here, PoolTraces.MarkBudget.move_reps he hs known⟩)
    (fun s => s.2.2.pending.length) (by rintro _ _ ⟨_, _, _⟩; exact le_rfl) (by
      rintro _ _ ⟨_, mv, _, _, _⟩
      rcases consumes mv with ⟨_, e, _⟩ | ⟨_, _, _, impossible, _⟩
      · dsimp only; rw [e, List.length_cons]; exact Nat.lt_succ_self _
      · cases impossible)
  let v : Cursor E := (path 0).2.2
  let K := fun i => (path i).1
  let x := fun i => (path i).2.1
  have frozen : ∀ i, (path i).2.2 = v := by
    have stay : ∀ a b, U.step a b → a.2.2 = b.2.2 := by rintro _ _ ⟨_, _, _⟩; rfl
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (stay _ _ (esc.step i)).symm.trans ih
  have eq : path = fun i => (K i, x i, v) := funext fun i => Prod.ext rfl (Prod.ext rfl (frozen i))
  rw [eq] at esc
  have walk : ∀ i, U.Reach (D, σ, ⟨q, w, 0⟩) (K i, x i, v) := by
    intro i
    induction i with
    | zero => exact esc.reach
    | succ i ih => exact ih.trans (.step (esc.step i))
  have ki := fun i => Known.reach hw (walk i) kn
  have sep : ∀ i j, i < j → ∀ π : FinPerm A,
      (∀ a ∈ D, π a = a) → π • v.state = v.state → π • x j ≠ x i := by
    intro i j lt π fix state same
    obtain ⟨_, _, _, d, bad⟩ := esc.no_shortcut lt 0
    have id : π • v = v := congrArg (fun q => Cursor.mk q v.pending v.block) state
    have b := rename_delay hw he hs (V := K i) kn.env (reach_names (walk j)) (ki j) π fix d
    change Delay U _ _ (K i, π • x j, π • v) at b
    rw [same, id] at b
    exact bad b
  have sim := replay (M := M) (sem := sem) k.env more
  refine ⟨v, K, x, esc, ?_, ?_, sep, ?_⟩
  · obtain ⟨_, r, rfl⟩ := sim.reach rfl esc.reach
    exact r
  · intro i
    obtain ⟨_, a, rfl⟩ := sim.step _ _ _ rfl (esc.step i)
    exact a
  · intro i
    by_contra! many
    obtain ⟨j, hits⟩ := repeat_fixing x i (ki i).pool (K 0) many
    obtain ⟨l, gt, π, fix, same⟩ := hits (j + 1)
    exact sep j l gt π (fun a ha => fix a (reach_names esc.reach ha))
      (congrArg Cursor.state ((ki 0).state π fix)) same

end Proofs
end SSA.Pool.RunLimit
