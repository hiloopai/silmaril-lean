module

public import Silmaril.SSA.DeterministicDoneBind.Depth.Defs
public import Silmaril.SSA.KrishnaswamiGuarded.Thread.PoolValidSeq.Thms
public import Silmaril.SSA.Krishnaswami.Thread.PoolBridgeFin.Thms

/-! Independent proof for Neel Krishnaswami's *ssa-v2*,
`notes/concurrent/invariant-safety.md` §7.14 (H7)
at `eeb02c8ddbaf9f1044e4d16e05d08fde39321044`.
See `NOTICES/KrishnaswamiSSA`. -/

public section

universe u

namespace SSA.Pool.DoneBind.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

variable {A W F Y Z : Type u} [DecidableEq A] [Infinite A] {S : ActSig.{u}}
  [NomSepAlg A W] [Nominal A F] [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  [Nominal A Y] [Nominal A Z]
  {M : Machine A S W} {sem : F → Set (Part A W F)}
  {E : Env A W F Y} [MulAction (FinPerm A) E.Q]
  {d : Z → Tree (thrSigF A F S).R Y} {G : Finset A}

variable {T : Tbl A W F} {t : A} {o : Option F} {q : E.Q}
  {p : Part A W F} {c : Tree (thrSigF A F S).R Z}

section Tree

variable {Act : Type u} {R : Act → Type u} {X : Type u}

theorem take_bot (n : ℕ) : takeActions n (⊥ : Tree R X) = ⊥ := by
  cases n with
  | zero => rfl
  | succ n => rw [takeActions, Tree.elim_bot]

theorem take_ret (n : ℕ) (x : X) : takeActions (n + 1) (Tree.ret x : Tree R X) = Tree.ret x := by
  rw [takeActions, Tree.elim_ret]

theorem take_node (n : ℕ) (s : Act) (k : R s → Tree R X) :
    takeActions (n + 1) (Tree.node s k) = Tree.node s (fun r => takeActions n (k r)) := by
  rw [takeActions, Tree.elim_node]

end Tree

omit [DecidableEq A] [Infinite A] in
theorem smul_take (π : FinPerm A) (n : ℕ) (a : Tree S.R Y) :
    π • takeActions n a = takeActions n (π • a) := by
  induction n generalizing a with
  | zero => exact Tree.smul_bot π
  | succ n ih =>
    rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨s, k, rfl⟩
    · simp only [take_bot, Tree.smul_bot]
    · simp only [take_ret, Tree.smul_ret]
    · rw [take_node, Tree.smul_node, Tree.smul_node, take_node]
      exact congrArg (Tree.node _) (funext fun _ => ih _)

-- Forward simulation between two ways to impose a depth bound.
private inductive View {Act : Type u} {R : Act → Type u} {X : Type u} : Tree R X → Tree R X → Prop
  | take (n : ℕ) (a : Tree R X) : View (takeActions n a) a
  | more (n m : ℕ) (a : Tree R X) : n ≤ m → View (takeActions n a) (takeActions m a)
  | after {U : Type u} (n : ℕ) (a : Tree R U) (k : U → Tree R X) :
      View (Tree.bind a (fun z => takeActions n (k z))) (Tree.bind a k)
  | inside {U : Type u} (n m : ℕ) (a : Tree R U) (k : U → Tree R X) :
      n ≤ m ∨ (n ≤ m + 1 ∧ ∀ z, a ≠ Tree.ret z) →
      View (takeActions n (Tree.bind a k)) (Tree.bind a (fun z => takeActions m (k z)))

omit [DecidableEq A] [Infinite A] [Nominal A F] [∀ k, Nominal A (S.Arg k)]
  [∀ k, Nominal A (S.Ret k)] [Nominal A Y] in
private theorem head_view {a b : Tree (thrSigF A F S).R Y} (h : View a b)
    (ha : a ≠ ⊥) : Head View Eq a b := by
  have take (n : ℕ) (a : Tree (thrSigF A F S).R Y) (hn : takeActions n a ≠ ⊥) :
      Head View Eq (takeActions n a) a := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨s, k, rfl⟩
      · exact (hn (take_bot _)).elim
      · rw [take_ret]; exact .ret rfl
      · rw [take_node]; exact .node fun j => .take n (k j)
  have more (n m : ℕ) (a : Tree (thrSigF A F S).R Y) (h : n ≤ m) (hn : takeActions n a ≠ ⊥) :
      Head View Eq (takeActions n a) (takeActions m a) := by
    cases n with
    | zero => exact (hn rfl).elim
    | succ n =>
      obtain ⟨l, rfl⟩ : ∃ l, m = l + 1 := ⟨m - 1, by omega⟩
      rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨s, k, rfl⟩
      · exact (hn (take_bot _)).elim
      · rw [take_ret, take_ret]; exact .ret rfl
      · rw [take_node, take_node]; exact .node fun j => .more n l (k j) (Nat.le_of_succ_le_succ h)
  cases h with
  | take n _ => exact take n _ ha
  | more n m a le => exact more n m a le ha
  | after n a k =>
    rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨s, f, rfl⟩
    · exact (ha (Tree.bot_bind _)).elim
    · simp only [Tree.ret_bind] at ha ⊢
      exact take n _ ha
    · rw [Tree.bind_node, Tree.bind_node]
      exact .node fun j => .after n (f j) k
  | inside n m a k le =>
    cases n with
    | zero => exact (ha rfl).elim
    | succ n =>
      rcases Tree.cases a with rfl | ⟨x, rfl⟩ | ⟨s, f, rfl⟩
      · exact (ha (by rw [Tree.bot_bind, take_bot])).elim
      · simp only [Tree.ret_bind] at ha ⊢
        exact more (n + 1) m _ (le.resolve_right fun h => h.2 x rfl) ha
      · rw [Tree.bind_node, Tree.bind_node, take_node]
        have nm : n ≤ m := by rcases le with le | ⟨le, _⟩ <;> omega
        exact .node fun j => .inside n m (f j) k (.inl nm)

variable {x y : Tree (thrSigF A F S).R Y}
  {v w : Finset A × Cfg A S W F Y × E.Q}

-- Generalize Krishnaswami’s reach_trunc (PoolBridgeFin) to a family of relations.
-- Counting transitions bounds the depth needed by any one thread, including
-- children. Use the same step transfer at constant depth for a forward view.
omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
private theorem transfer_run
    (U : ℕ → Tree (thrSigF A F S).R Y → Tree (thrSigF A F S).R Y → Prop)
    (drop : ∀ j x y, U (j + 1) x y → U j x y)
    (head : ∀ j x y, U (j + 1) x y → x ≠ ⊥ → Head (U j) Eq x y)
    (run : (sys M sem E).Reach v w) :
    ∃ n : ℕ, ∀ j τ, PRel (U (j + n)) Eq v.2.1 τ →
      ∃ τ', (sys M sem E).Reach (v.1, τ, v.2.2) (w.1, τ', w.2.2) ∧ PRel (U j) Eq w.2.1 τ' := by
  induction run with
  | refl => exact ⟨0, fun _ τ r => ⟨τ, .refl _, r⟩⟩
  | @tail mid _ _ hstep ih =>
    obtain ⟨n, sim⟩ := ih
    refine ⟨n + 1, fun j τ h => ?_⟩
    obtain ⟨τ₁, r, h₁⟩ := sim (j + 1) τ (by rwa [Nat.add_right_comm, Nat.add_assoc])
    have h₂ := h₁.mono (drop j) (fun _ _ e => e)
    obtain ⟨τ₂, step, rel⟩ := tr_rel (D := mid.1) (q := mid.2.2) h₂ (by
      intro _ a b _ val val' ne
      obtain ⟨c, eq, u⟩ := h₁.thr val
      obtain rfl : c = b := (Prod.mk.inj (Option.some.inj (eq.symm.trans val'))).1
      exact head _ _ _ u ne) hstep
    exact ⟨τ₂, r.tail step, rel⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
theorem finite_depth {σ : Cfg A S W F Y} {q' : E.Q}
    (endRun : Ends M sem E G (Cfg.one T t x p o) q σ q') :
    ∃ n, Ends M sem E G (Cfg.one T t (takeActions n x) p o) q σ q' := by
  obtain ⟨empty, L, hr⟩ := endRun
  let U (n : ℕ) (a b : Tree (thrSigF A F S).R Y) := ∃ i, n ≤ i ∧ b = takeActions i a
  have drop : ∀ j a b, U (j + 1) a b → U j a b := by
    rintro j _ _ ⟨i, hi, h⟩
    exact ⟨i, by omega, h⟩
  have head : ∀ j a b, U (j + 1) a b → a ≠ ⊥ → Head (U j) Eq a b := by
    rintro j a _ ⟨i, hi, rfl⟩ ha
    cases i with
    | zero => omega
    | succ m =>
      rcases Tree.cases a with rfl | ⟨z, rfl⟩ | ⟨s, k, rfl⟩
      · exact (ha rfl).elim
      · rw [take_ret]; exact .ret rfl
      · rw [take_node]; exact .node fun _ => ⟨m, by omega, rfl⟩
  obtain ⟨n, sim⟩ := transfer_run U drop head hr
  obtain ⟨_, hr', rel⟩ := sim 0 _ (prel_one_of T t (show U (0 + n) x (takeActions n x) from
    ⟨n, by omega, rfl⟩) p o)
  rw [rel.eq_of_dom_empty empty] at hr'
  exact ⟨n, empty, L, hr'⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
private theorem view_run (rel : View x y)
    (run : (sys M sem E).Reach (G, Cfg.one T t x p o, q) w) :
    ∃ τ, (sys M sem E).Reach (G, Cfg.one T t y p o, q) (w.1, τ, w.2.2) ∧ PRel View Eq w.2.1 τ := by
  obtain ⟨_, sim⟩ := transfer_run (fun _ => View) (fun _ _ _ h => h) (fun _ _ _ => head_view) run
  exact sim 0 _ (prel_one_of T t rel p o)

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
private theorem view_end (h : View x y) (he : ∃ σ q', Ends M sem E G (Cfg.one T t x p o) q σ q') :
    ∃ σ q', Ends M sem E G (Cfg.one T t y p o) q σ q' := by
  obtain ⟨_, _, empty, _, run⟩ := he
  obtain ⟨_, run', rel⟩ := view_run h run
  exact ⟨_, _, rel.pool.dom_eq.trans empty, _, run'⟩

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [MulAction (FinPerm A) E.Q] in
theorem end_of_depth {n : ℕ} (he : ∃ σ q', Ends M sem E G (Cfg.one T t (takeActions n x) p o) q σ q') :
    ∃ σ q', Ends M sem E G (Cfg.one T t x p o) q σ q' :=
  view_end (.take n x) he

omit [∀ k, Nominal A (S.Arg k)] [Nominal A Y] [Nominal A Z] [MulAction (FinPerm A) E.Q] in
theorem end_bounded_tail {n : ℕ} (hc : ∀ z, c ≠ Tree.ret z)
    (he : ∃ σ q', Ends M sem E G (Cfg.one T t (takeActions (n + 1) (Tree.bind c d)) p o) q σ q') :
    ∃ σ q', Ends M sem E G (Cfg.one T t (Tree.bind c (fun z => takeActions n (d z))) p o) q σ q' :=
  view_end (.inside (n + 1) n c d (.inr ⟨le_rfl, hc⟩)) he

theorem sound_bounded_tail (hW : NomSepAlg.W1 A W) (n : ℕ)
    (hc : Supports (↑G : Set A) c) (hd : FunSupports (↑G : Set A) d)
    (st : Start E G T t p o q) (hs : Sound M sem E (G, Cfg.one T t (Tree.bind c d) p o, q)) :
    Sound M sem E (G, Cfg.one T t (Tree.bind c (fun z => takeActions n (d z))) p o, q) := by
  intro w run
  have sup : Supports (↑G : Set A) (Tree.bind c (fun z => takeActions n (d z))) := by
    intro π hp
    rw [Tree.smul_bind, hc π hp]
    congr 1
    funext z
    rw [smul_take, hd π hp, smul_inv_smul]
  have kn := Known.reach hW run (st.known sup)
  obtain ⟨τ, path, rel⟩ := view_run (.after n c d) run
  have hv := (hs.reach path).here
  refine ⟨rel.fits_iff.mp hv.fits, ?_, fun _ _ _ ht => (Cfg.supports_thr kn.pool ht).2.1⟩
  rintro ⟨s, a, r, val, fault⟩
  obtain ⟨b, eq, h⟩ := rel.thr val
  apply hv.nofault
  refine ⟨s, b, r, eq, ?_⟩
  rw [rel.tok]
  cases head_view h (fun e => not_thrFault_bot (e ▸ fault)) with
  | ret e => cases e; exact fault
  | node _ => exact fault.of_root _

end SSA.Pool.DoneBind.Proofs
