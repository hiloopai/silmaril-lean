module

public import Silmaril.SSA.LazyProphecy.Defs
public import Silmaril.SSA.KrishnaswamiPoolLazyBack13.Thread.PoolLazyProph.Thms
public import Silmaril.SSA.KrishnaswamiPoolLazyBack.Thread.PoolLazyBackRun.Thms

/- Independent Silmaril proofs (2026-12-17) for Neel Krishnaswami's
   ssa-v2 §4.15 at 2a3fbcd13e38ad185ed8acbcb285670799c42afa and
   35c1ddb8d54016a819c931eaf954b576c48e3f1d, using his backward move lemmas.
   See NOTICES/KrishnaswamiSSA. -/

public section

universe u

namespace SSA.V35c1ddb8.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} {S : ActSig.{u}} {W Fml Y Z Q : Type u}

private theorem self {x : LzSt 𝔸 S W Fml Y Q} (h : x.boundApart) : PrAt x.bound x :=
  ⟨[], rfl, by simp, by simp, by simp, by simp, h⟩

private structure Progress (x y : LzSt 𝔸 S W Fml Y Q) : Prop where
  apart : y.boundApart
  count : y.wait.card + y.bound.length = x.wait.card + x.bound.length
  back : ∀ bs, PrAt bs y → PrAt bs x

private theorem Progress.trans {x y z : LzSt 𝔸 S W Fml Y Q}
    (a : Progress x y) (b : Progress y z) : Progress x z :=
  ⟨b.apart, b.count.trans a.count, fun bs h => a.back bs (b.back bs h)⟩

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {G B N : Finset 𝔸}
  {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {acc : Bool}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

private theorem countBind {w u : 𝔸} (hx : x.boundApart) (hw : w ∈ x.wait)
    (hf : ∃ s : Finset 𝔸, Supports (↑s : Set 𝔸) x ∧ u ∉ s) :
    (x.bind w u).wait.card + (x.bind w u).bound.length = x.wait.card + x.bound.length := by
  rw [LzSt.bind_bound hw hf hx, SSA.V2a3fbcd1.SC.Pool.LzSt.bind_wait hw (LzSt.fresh_of_supp hf).1,
    List.length_cons]
  have := Finset.card_erase_add_one hw
  omega

private theorem countBindings (h : LzBd x l y) (hx : x.boundApart) :
    y.wait.card + y.bound.length = x.wait.card + x.bound.length := by
  induction h with
  | one w _ fresh _ => exact countBind hx w fresh
  | more chain w _ fresh ih => exact (countBind (LzBd.made_keeps chain hx) w fresh).trans ih

private theorem Progress.move {a b : (Env.lazy M sem E G hid Rs F).Q}
    (h : (Env.lazy M sem E G hid Rs F).move a B N l acc b)
    (hl : ∀ t z r o, l ≠ .cont t z r o)
    (hx : (lzOf a).boundApart) : Progress (lzOf a) (lzOf b) := by
  refine ⟨(lazy_move_made h hl hx).1, ?_, fun _ hp => PrAt.of_move h hl hx hp⟩
  rcases a with x | ⟨x, p⟩ <;> rcases b with y | ⟨y, p'⟩
  · obtain ⟨hb, hw, _⟩ := rest_move_keeps h hl
    change y.wait.card + y.bound.length = x.wait.card + x.bound.length
    rw [hw, hb]
  · obtain ⟨z, bd, step, _⟩ := h
    obtain ⟨hb, hw, _⟩ := rest_move_keeps step hl
    change y.wait.card + y.bound.length = x.wait.card + x.bound.length
    rw [hw, hb]
    exact countBindings bd hx
  · obtain ⟨rfl, _⟩ := h
    rfl
  · exact h.elim

variable {q : ℕ → (Env.lazy M sem E G hid Rs F).Q}

theorem PrAt.proof_of_moves
    (moves : ∀ i, q (i + 1) = q i ∨ ∃ B N l acc, (Env.lazy M sem E G hid Rs F).move
      (q i) B N l acc (q (i + 1)) ∧ ∀ t z r o, l ≠ .cont t z r o)
    (h0 : (lzOf (q 0)).boundApart) :
    (∀ i, (lzOf (q i)).wait.card + (lzOf (q i)).bound.length =
      (lzOf (q 0)).wait.card + (lzOf (q 0)).bound.length) ∧
    ∃ bs : List (𝔸 × 𝔸), (∃ n, ∀ j, n ≤ j → (lzOf (q j)).bound = bs) ∧
      bs.length ≤ (lzOf (q 0)).wait.card + (lzOf (q 0)).bound.length ∧
      ∀ i, PrAt bs (lzOf (q i)) := by
  classical
  let a := fun i => lzOf (q i)
  have step (i) (h : (a i).boundApart) : Progress (a i) (a (i + 1)) := by
    rcases moves i with eq | ⟨_, _, _, _, hm, hl⟩
    · simp only [a, eq]
      exact ⟨h, rfl, fun _ hp => hp⟩
    · exact .move hm hl h
  have apart (i) : (a i).boundApart := by
    induction i with
    | zero => exact h0
    | succ i ih => exact (step i ih).apart
  have hseg (i j) (hij : i ≤ j) : Progress (a i) (a j) := by
    induction j, hij using Nat.le_induction with
    | base => exact ⟨apart i, rfl, fun _ hp => hp⟩
    | succ j _ ih => exact ih.trans (step j ih.apart)
  -- At a minimum waiting cardinality no prefix can still be added.
  have ex : ∃ k, ∃ i, (a i).wait.card = k := ⟨_, 0, rfl⟩
  obtain ⟨n, hn⟩ := Nat.find_spec ex
  have fixed : ∀ j, n ≤ j → (a j).bound = (a n).bound := by
    intro j hj
    have hj' := Nat.find_min' ex (show ∃ i, (a i).wait.card = (a j).wait.card from ⟨j, rfl⟩)
    have p := hseg n j hj
    obtain ⟨pre, eq, _⟩ := p.back _ (self (apart j))
    have count := p.count
    rw [eq, List.length_append] at count
    have emp : pre.length = 0 := by omega
    rw [List.length_eq_zero_iff.mp emp, List.nil_append] at eq
    exact eq
  have length := (hseg 0 n (Nat.zero_le _)).count
  refine ⟨fun i => (hseg 0 i (Nat.zero_le _)).count, (a n).bound, ⟨n, fixed⟩, ?_, ?_⟩
  · exact (Nat.le_add_left _ _).trans_eq length
  · intro i
    rcases le_total i n with hin | hni
    · exact (hseg i n hin).back _ (self (apart n))
    · rw [← fixed i hni]
      exact self (apart i)

theorem PrAt.proof_exists_iff
    (moves : ∀ i, q (i + 1) = q i ∨ ∃ B N l acc, (Env.lazy M sem E G hid Rs F).move
      (q i) B N l acc (q (i + 1)) ∧ ∀ t z r o, l ≠ .cont t z r o) :
    (∃ bs, ∀ i, PrAt bs (lzOf (q i))) ↔ (lzOf (q 0)).boundApart := by
  constructor
  · rintro ⟨_, h⟩
    obtain ⟨_, _, hp⟩ := h 0
    exact hp.made
  · intro h
    obtain ⟨_, bs, _, _, hp⟩ := PrAt.proof_of_moves moves h
    exact ⟨bs, hp⟩

end SSA.V35c1ddb8.SC.Pool

namespace SSA.V2a3fbcd1.SC.Pool

open _root_.SSA.Pool Nom SepAlg
open scoped Pointwise ProdAlg

variable {𝔸 : Type u} {S : ActSig.{u}} {W Fml Y Z Q : Type u}

variable [DecidableEq 𝔸] [Infinite 𝔸] [NomSepAlg 𝔸 W] [Nominal 𝔸 Fml]
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 Y] [Nominal 𝔸 Z]
  {E : SSA.Pool.Env 𝔸 W Fml Y} [MulAction (FinPerm 𝔸) E.Q]
  {x y : LzSt 𝔸 S W Fml Y E.Q} {l : MvLbl 𝔸 W Fml Z}

variable {M : Machine 𝔸 S W} {sem : Fml → Set (Part 𝔸 W Fml)} {G B N : Finset 𝔸}
  {hid : E.Q → Finset 𝔸} {F : E.Q → Prop} {acc : Bool}
  {Rs : Z → Part 𝔸 W Fml → Tree (thrSigF 𝔸 Fml S).R Y → Prop}

theorem Env.proof_bound_eq_of_wait_empty {B N : Finset 𝔸} {l : MvLbl 𝔸 W Fml Z} {acc : Bool}
    {a b : (Env.lazy M sem E G hid Rs F).Q}
    (h : (Env.lazy M sem E G hid Rs F).move a B N l acc b) (hw : (lzOf a).wait = ∅) :
    (lzOf b).bound = (lzOf a).bound := by
  have need : ∀ x y : LzSt 𝔸 S W Fml Y E.Q, LzBd x l y → x.wait.Nonempty := by
    clear h
    intro x y bd
    induction bd with
    | one mem _ _ _ => exact ⟨_, mem⟩
    | more _ _ _ _ ih => exact ih
  rcases a with x | ⟨x, p⟩ <;> rcases b with y | ⟨y, p'⟩
  · rcases h.1 with ⟨ht, _⟩ | ⟨hp, _⟩ | ⟨_, _, _, _, _, _, hb, _⟩
    · cases ht <;> rfl
    · cases hp <;> rfl
    · exact hb
  · obtain ⟨z, bd, _⟩ := h
    exact ((need x z bd).ne_empty hw).elim
  · obtain ⟨rfl, _⟩ := h
    rfl
  · exact h.elim

variable {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazy M sem E G hid Rs F).Q) × BkGh 𝔸}

theorem PrAt.proof_of_sequence
    (htr : ∀ i, (bkSys M sem (Env.lazy M sem E G hid Rs F)).tr (f i) (f (i + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (h0 : (lzOf (f 0).1.2.2).boundApart) :
    ∃ bs : List (𝔸 × 𝔸), (∃ n, ∀ j, n ≤ j → (lzOf (f j).1.2.2).bound = bs) ∧
      bs.length ≤ (lzOf (f 0).1.2.2).wait.card + (lzOf (f 0).1.2.2).bound.length ∧
      ∀ i, PrAt bs (lzOf (f i).1.2.2) := by
  let q := fun i => (f i).1.2.2
  have moves : ∀ i, q (i + 1) = q i ∨ ∃ B N l acc, (Env.lazy M sem E G hid Rs F).move
      (q i) B N l acc (q (i + 1)) ∧ ∀ t z r o, l ≠ .cont t z r o := by
    intro i
    have h := htr i
    have he := hout i
    unfold q
    generalize f i = v, f (i + 1) = w at *
    rcases h with st | ⟨acc, mv, _⟩
    · cases st; exact Or.inl rfl
    · obtain ⟨u, gh⟩ := v
      obtain ⟨u', gh'⟩ := w
      cases mv with
      | mk _ perm act _ _ =>
        refine Or.inr ⟨_, _, _, acc, perm, ?_⟩
        cases act with
        | quiet | node => intros; simp
        | cont entry _ _ =>
          change _ = FMap.empty at he
          rw [he] at entry
          cases entry
  obtain ⟨_, bs, stable, size, hp⟩ := SSA.V35c1ddb8.SC.Pool.PrAt.proof_of_moves moves h0
  refine ⟨bs, stable, size, ?_⟩
  intro i
  obtain ⟨pre, eq, h⟩ := hp i
  exact ⟨pre, eq, h.wait, h.seen, h.nodup⟩

variable {own : W → Finset 𝔸} {fz : Z → Y} {bs : List (𝔸 × 𝔸)}

open _root_.SSA.SC.Pool (LibSt)

theorem proof_back_inf_of_stable (hS : BackStepOk M sem E fz own G Rs bs)
    (hM : BackMoveOk M sem E fz own G Rs bs)
    {f : ℕ → (Finset 𝔸 × Cfg 𝔸 S W Fml Z × (Env.lazyOf M sem E G Rs).Q) × BkGh 𝔸}
    (htr : ∀ i, (bkSys M sem (Env.lazyOf M sem E G Rs)).tr (f i) (f (i + 1)))
    (hmk : ∀ i, ∃ j, i ≤ j ∧ (bkSys M sem (Env.lazyOf M sem E G Rs)).move (f j) true (f (j + 1)))
    (hout : ∀ i, (f i).1.2.1.out = FMap.empty) (hsafe : ∀ i, SafeActs M (f i).1.2.1)
    (ha : (lzOf (f 0).1.2.2).boundApart)
    (hbs : ∃ n, ∀ i, n ≤ i → (lzOf (f i).1.2.2).bound = bs)
    {D' : Finset 𝔸} {σ' : Cfg 𝔸 S W Fml Y} {x' : LibSt 𝔸 S W Fml Y E.Q}
    (h0 : LzBack M sem E fz own G bs (f 0).2 (f 0).1.1 (f 0).1.2.1
      ((Env.lazyOf M sem E G Rs).part (f 0).1.2.2) (lzOf (f 0).1.2.2) D' σ' x') :
    (sys M sem (SSA.SC.Pool.Env.liberal M sem E fun _ => False)).Inf (D', σ', x') := by
  obtain ⟨cs, ⟨n, hn⟩, _, hp⟩ := PrAt.proof_of_sequence htr hout ha
  obtain ⟨m, hm⟩ := hbs
  have eq : cs = bs := (hn (max n m) (le_max_left ..)).symm.trans (hm _ (le_max_right ..))
  rw [eq] at hp
  exact back_inf_of hS hM htr hmk hout hsafe hp h0

end SSA.V2a3fbcd1.SC.Pool
