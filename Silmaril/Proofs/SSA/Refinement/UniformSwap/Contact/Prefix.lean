module

public import Silmaril.Proofs.SSA.Refinement.UniformSwap.Contact.Project

/-!
# Observer support before a batch consumes its only result

Extends **Neel Krishnaswami**, *ssa-v2*, concurrent refinement §4.15,
and his loop rule at `e71045f52a7cb656dc32970dc2fde64ac5a110ec`.
See `NOTICES/KrishnaswamiSSA`.
-/

public section

universe u

namespace SSA.Pool.UniformSwap.Contact

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A A' Y : Type u} [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A]
  [Nominal 𝔸 A'] [Nominal 𝔸 Y] {M : Machine 𝔸 S W}

variable {J : Set (A × Part 𝔸 W Fml)}
  {J' : Finset 𝔸 → Set (A' × Part 𝔸 W Fml)} {sd : Finset 𝔸}
  {c : A → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A)}
  {c' : A' → Tree (thrSigF 𝔸 Fml S).R (Y ⊕ A')} {τ : A → A'}

variable {E : Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q] {F : E.Q → Prop}
  {t : 𝔸} {D_R D : Finset 𝔸} {σ : Cfg 𝔸 S W Fml Y} {q : E.Q}
  {a : A} {b : A'} {p g₁ : Part 𝔸 W Fml}

namespace Proofs
open UniformSwap.Proofs

theorem log_support (en : E.Named D) {Q : Finset 𝔸 → Set (Y × Part 𝔸 W Fml)}
    {s w : State S (record E)} (init : Valid M sem (record E) Q (fun _ => ∅) t s)
    (tid : t ∈ s.1) (sub : D ⊆ s.2.2.1) (hs : Supports (↑s.2.2.1 : Set 𝔸) s.2.2.2)
    (r : (sys M sem (record E)).Reach s w) :
    (D ⊆ w.2.2.1 ∧ Supports (↑w.2.2.1 : Set 𝔸) w.2.2.2) ∨
      Gone t w := by
  induction r with
  | refl => exact .inl ⟨sub, hs⟩
  | @tail v w path e ih =>
    rcases ih with ⟨sub, hs⟩ | gone
    swap
    · exact .inr (gone.reach (.single e))
    have kept := init.reach path
    have id := reach_names (path.tail e) tid
    rcases e with h | ⟨b, h⟩
    · cases h
      exact .inl ⟨sub, hs⟩
    cases h with
    | @mk U σ σ' x y B N l z hf m mv fit disj =>
      cases mv with
      | quiet =>
        left
        have h := (en.made x.1 _ _ _ _ _ _ sub hs m.1).1
        change D ⊆ y.1 ∧ Supports (↑y.1 : Set 𝔸) y.2
        rw [m.2]
        exact ⟨sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), h⟩
      | node =>
        left
        have h := (en.made x.1 _ _ _ _ _ _ sub hs m.1).1
        change D ⊆ y.1 ∧ Supports (↑y.1 : Set 𝔸) y.2
        rw [m.2]
        exact ⟨sub.trans (Finset.subset_union_left.trans Finset.subset_union_left), h⟩
      | @cont _ i x p _ out _ _ =>
        right
        obtain ⟨rfl, _⟩ := kept.here.2.out i _ _ out
        have no : σ.pool.val i = none := FMap.not_mem_dom_iff.mp fun h =>
          Finset.disjoint_left.mp hf.out h (FMap.mem_dom_of_eq_some out)
        exact ⟨id, no, FMap.val_erase_self _ _⟩

variable (H : RunSquare M sem J J' sd c c' τ)
  (hB : BdrySound M sem E (Machine.namesPost J) J' sd c' τ id t D_R D σ q a b p)

include H hB in
/-- Change the allowed guesses only at the cut. Keep exactly the
same prefix while reserving the chosen, disjoint fresh probes. -/
theorem project_after {v : GState S E A} {V R : Finset 𝔸} {m : ℕ}
    (log : (sys M sem (record (Choose M sem E ∅ c τ fun _ => False))).Reach
      (logAt D (here E D σ t (Tree.rounds c m a) p g₁ q)) (logAt V v))
    (apart : Disjoint R v.1)
    (side : BigJoin ((σ.sansD16 t).part (E.part q)) (σ.sansD16 t).slots g₁)
    {w' : GState S E A}
    (after : (sys M sem (Choose M sem E (Allowed J (V ∪ R) τ) c τ fun _ => False)).Reach (pad R v) w')
    (gone : Gone t w') (yes : (sys M sem (E.loop M sem c fun _ => False)).Inf w') :
    Infs M sem (cache M sem E J c τ) (D ∪ R)
      (Cfg.one σ.toTbl t (Tree.bind (Tree.rounds c m a) (Tree.rmap τ)) p (σ.tok.val t))
      (D ∪ R, (σ.sansD16 t, g₁, q), false) := by
  have en := paused_named (F := fun _ => False) H hB (fun _ _ _ h => h)
  have path := pad_reach (named_record en) log apart
  let w : State S (cache M sem E J c τ) :=
    (D ∪ R, Cfg.one σ.toTbl t (Tree.bind (Tree.rounds c m a) (Tree.rmap τ)) p (σ.tok.val t),
      (D ∪ R, (σ.sansD16 t, g₁, q), false))
  have sim := project_log (M := M) (sem := sem) (E := E) (c := c) (τ := τ) (J := J) R ∅
  obtain ⟨z, r, eq, rel, ⟨reg, _⟩, _⟩ := sim.reach (u := pad R (logAt D (here E D σ t (Tree.rounds c m a) p g₁ q))) (v := w)
    ⟨rfl, prel_singleD16 _ _ _ _ rfl, ⟨rfl, Set.empty_subset _⟩, trivial⟩ path
  let K := Allowed J (V ∪ R) τ
  have sub : K ⊆ Allowed J z.2.2.1 τ := by rw [reg]
  -- Project each prefix of the new continuation into the valid
  -- cache execution. A second return there is impossible.
  have bd := enlarged H hB (U := D ∪ R) Finset.subset_union_left
  have st : Start (cache M sem E J c τ) (D ∪ R) σ.toTbl t p (σ.tok.val t) w.2.2 :=
    bd.start_of (named_cache H bd) fun π hp =>
      Prod.ext (reg_sup (Finset.Subset.refl _) π hp) (Prod.ext (bd.sup_state side π hp) rfl)
  have valid := (H.toUnifHypR.valid_rounds_rmap m bd.base bd.supL bd.memL).valid H.hW
    (Finset.Subset.refl _) st (stopOk_empty _) (split_fitsD16 bd.thr bd.fits side _)
  have bridge := log_sim (M := M) (sem := sem) (E := Choose M sem E K c τ fun _ => False) V
  have inf : (sys M sem (Choose M sem E K c τ fun _ => False)).Inf (pad R v) := by
    apply Sys.Inf.of_reach after
    rcases (pause (J := K) (τ := τ)).inf yes with same | ⟨u, _, _, pre, _, cut, _⟩
    · exact same
    obtain ⟨i, x, r', _, out, _⟩ := cut
    obtain ⟨_, r₁, U, _, rfl⟩ := bridge.reach (v := logAt V (pad R v))
      ⟨V, Finset.Subset.refl _, rfl⟩ (after.trans pre)
    obtain ⟨y, r₂, _, rr, _⟩ := (project_log R K).reach (v := z) ⟨eq, rel, ⟨reg, sub⟩, trivial⟩ r₁
    obtain ⟨⟨a, p⟩, ho, _⟩ := rr.out.left out
    have id := ((valid.reach (r.trans r₂)).here.2.out i a p ho).1
    subst i
    exact (Option.some_ne_none _ (out.symm.trans (gone.reach pre).2.2)).elim
  have tail := bridge.inf (v := logAt V (pad R v)) ⟨V, Finset.Subset.refl _, rfl⟩ inf
  exact Sys.Inf.of_reach r ((project_log R K).inf ⟨eq, rel, ⟨reg, sub⟩, trivial⟩ tail)

omit [Infinite 𝔸] [Nominal 𝔸 Fml] in
private theorem erase_choice (m : FMap 𝔸 Fml) (i t : 𝔸) :
    (m.erase i).val t = none ∨ (m.erase i).val t = m.val t := by
  by_cases e : t = i
  · subst t
    exact .inl (FMap.val_erase_self _ _)
  · exact .inr (FMap.val_erase_of_ne _ e)

omit [∀ k, Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 Y] [MulAction (FinPerm 𝔸) E.Q] in
theorem tok_at {s w : State S E} (h : (sys M sem E).Reach s w) (known : t ∈ s.1) :
    w.2.1.tok.val t = none ∨ w.2.1.tok.val t = s.2.1.tok.val t := by
  induction h with
  | refl => exact .inr rfl
  | @tail v w r e ih =>
    have now := reach_names r known
    have hh : w.2.1.tok.val t = none ∨ w.2.1.tok.val t = v.2.1.tok.val t := by
      rcases e with h | ⟨_, h⟩
      · cases h with
        | @mk D σ _ _ _ B _ _ _ step apart =>
          have fresh : t ∉ B := fun ht => Finset.disjoint_left.mp apart ht (Finset.mem_union_left _ now)
          cases step <;> first
            | exact .inr rfl
            | exact erase_choice _ _ t
            | exact .inr (FMap.val_insert_of_ne _ (by simpa only [Finset.mem_singleton] using fresh) _)
      · cases h with
        | mk _ _ mv _ _ => cases mv <;> first | exact .inr rfl | exact erase_choice _ _ t
    exact hh.elim Or.inl fun eq => eq.symm ▸ ih

end Proofs
end SSA.Pool.UniformSwap.Contact
