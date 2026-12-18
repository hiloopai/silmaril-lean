module

public import Silmaril.SSA.StageObservers.Defs
import Silmaril.SSA.KrishnaswamiUnifLeft.Thread.PoolUnifLeft.Thms
import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/-! Extending a tree at bottom preserves possible infinite marks in
Neel Krishnaswami's pools. Step-only divergence can change. -/

public section

universe u

namespace SSA.Pool.StageObservers
open Nom SepAlg
open scoped Pointwise ProdAlg
open StageForward (Full Compare)

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W Fml Y : Type u}
  [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)}
  {E : Env 𝔸 W Fml Y} {t : 𝔸} {s : Full S E}

namespace Proofs

private theorem head_le {𝔸 Fml Y : Type u} {S : ActSig.{u}}
    {a b : Tree (thrSigF 𝔸 Fml S).R Y} (h : a ≤ b) (hb : a ≠ ⊥) :
    Head (· ≤ ·) Eq a b := by
  rcases Tree.cases b with rfl | ⟨y, rfl⟩ | ⟨k, f, rfl⟩
  · exact (hb (le_bot_iff.mp h)).elim
  · rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨j, g, rfl⟩
    · exact (hb rfl).elim
    · exact .ret (Sum.inl.inj (Part.mem_some_iff.mp (h [] _ (Part.mem_some _))))
    · cases Part.mem_some_iff.mp (h [] _ (Part.mem_some _))
  · rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨j, g, rfl⟩
    · exact (hb rfl).elim
    · cases Part.mem_some_iff.mp (h [] _ (Part.mem_some _))
    · have eq : j = k := Sum.inr.inj (Part.mem_some_iff.mp (h [] _ (Part.mem_some _)))
      subst j
      refine .node fun r => ?_
      rw [← Tree.node_sub k g r, ← Tree.node_sub k f r]
      exact fun path => h (⟨k, r⟩ :: path)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- Pointwise extension of each thread tree at bottom preserves the
existence of infinitely many marks, with equal pending results and the same observer. -/
theorem infs_mono {σ σ' : Cfg 𝔸 S W Fml Y} {D : Finset 𝔸} {q : E.Q}
    (pair : PRel (· ≤ ·) Eq σ σ') (run : Infs M sem E D σ q) :
    Infs M sem E D σ' q := by
  let V := sys M sem E
  let R := fun (v w : Full S E) => v.1 = w.1 ∧ v.2.2 = w.2.2 ∧ PRel (· ≤ ·) Eq v.2.1 w.2.1
  have sim : Sys.Sim { V with bot := fun _ => False } V R := by
    refine ⟨?_, ?_, fun _ _ _ e => e.elim⟩
    · rintro ⟨K, τ, o⟩ ⟨_, τ', _⟩ _ ⟨rfl, rfl, rel⟩ step
      cases step with
      | mk fit act fresh =>
        obtain ⟨_, edge, next⟩ := act.rel rel (fun a b p left right hb => by
          obtain ⟨b', val, le⟩ := rel.thr left
          have eq : b' = b := congrArg Prod.fst (Option.some.inj (val.symm.trans right))
          exact head_le (eq ▸ le) hb)
        exact ⟨_, EStep.mk (rel.fitsAt fit) edge fresh, rfl, rfl, next⟩
    · rintro ⟨K, τ, o⟩ ⟨_, τ', _⟩ b _ ⟨rfl, rfl, rel⟩ move
      cases move with
      | mk fit obs acts fits fresh =>
        obtain ⟨_, _, edge, next, label⟩ := acts.rel rel
        rw [label.eq] at edge
        exact ⟨b, _, EMove.mk (rel.fitsAt fit) obs edge (next.fits_iff.mpr fits) fresh, id, rfl, rfl, next⟩
  exact sim.inf (show R (D, σ, q) (D, σ', q) from ⟨rfl, rfl, pair⟩) run

-- Widths add when the tail of one finite unrolling is another.
private theorem cutoff_add {Act : Type u} {R : Act → Type u} {Z V : Type u}
    (c : Z → Tree R (V ⊕ Z)) (d : Z → Tree R V) (n m : ℕ) :
    Tree.cutOff c d (n + m) = Tree.cutOff c (Tree.cutOff c d m) n := by
  induction n with
  | zero =>
    funext a
    rw [Nat.zero_add]
    exact (Tree.ret_bind (Sum.inr a) (Sum.elim Tree.ret (Tree.cutOff c d m))).symm
  | succ n ih =>
    funext a
    rw [Nat.succ_add, Tree.cutOff_succ, Tree.cutOff_succ, ih]

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] in
/-- One bottom cutoff succeeds exactly when, from one positive width
onward, all feedback continuations allow infinitely many marks. -/
theorem marksAtCutoff_iff {A : Type u} {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
    {K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {a : A} {p : Part 𝔸 W Fml} {tk : Option Fml} {q : E.Q} :
    MarksAtCutoff M sem E K T t c a p tk q ↔
      ∃ k : ℕ, 0 < k ∧ ∀ n ≥ k, ∀ d : A → Tree (thrSigF 𝔸 Fml S).R Y,
        Infs M sem E K (Cfg.one T t (Tree.cutOff c d n a) p tk) q := by
  constructor
  · rintro ⟨n, run⟩
    refine ⟨n + 1, Nat.zero_lt_succ _, ?_⟩
    intro width large d
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_trans (Nat.le_succ n) large)
    rw [cutoff_add]
    have le : Tree.cutOff c (fun _ => ⊥) n a ≤ Tree.cutOff c (Tree.cutOff c d m) n a :=
      Tree.bind_mono_right _ (by
        rintro (exit | next)
        · exact le_rfl
        · exact bot_le)
    exact infs_mono (prel_singleD16 T t p tk le) run
  · rintro ⟨k, _, all⟩
    exact ⟨k, all k le_rfl _⟩

variable [MulAction (FinPerm 𝔸) E.Q] {A X : Type u} [Nominal 𝔸 A] [Nominal 𝔸 X]
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)} {b : X → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ X)} {τ : A → X}
  {J : Finset 𝔸 → Set (A × Part 𝔸 W Fml)} {J' : Finset 𝔸 → Set (X × Part 𝔸 W Fml)}
  {sd D K : Finset 𝔸} {T : Tbl 𝔸 W Fml} {tk : Option Fml} {p : Part 𝔸 W Fml} {q : E.Q} {a : A}

/-- Forward marked transfer if a single bottom cutoff already marks infinitely. -/
theorem infs_of_cutoff
    (h : UnifHypR M sem J J' sd c b τ) (cmp : Compare M sem J sd c b τ)
    (sub : sd ⊆ D) (larger : D ⊆ K) (ha : Supports (↑D : Set 𝔸) a) (mem : (a, p) ∈ J D)
    (st : Start E K T t p tk q) (fit : Fits sem (Cfg.one T t (Tree.dagger c a) p tk) (E.part q))
    (finite : MarksAtCutoff M sem E K T t c a p tk q) :
    Infs M sem E K (Cfg.one T t (Tree.dagger b (τ a)) p tk) q := by
  obtain ⟨n, _, all⟩ := marksAtCutoff_iff.mp finite
  exact (LeRet.unif_cutOff_runs h cmp n sub (Tree.supports_ret_iff.mpr ha) mem).shows.infs
    E K q t T tk larger st (stopOk_empty tk) (fits_one_iff.mp fit) (all n le_rfl _)

end Proofs
end SSA.Pool.StageObservers
