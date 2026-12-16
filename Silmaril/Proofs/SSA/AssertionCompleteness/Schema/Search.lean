module

public import Silmaril.Proofs.SSA.AssertionCompleteness.Schema.Arithmetic
import Silmaril.Proofs.SSA.AssertionCompleteness.Search

/-! Search for a finite halting witness using the checked arithmetic
program. Even arbitrary interpretations cannot create false witnesses. -/

@[expose] public section
noncomputable section

namespace Silmaril.SSA.AssertionCompleteness.Schema.Proofs

open _root_.SSA Prog
open Nat.Partrec (Code)

def found (m k : ℕ) := ((Denumerable.ofNat Code m).evaln k 0).isSome

private theorem test_prim : Primrec₂ (fun m k => cond (found m k) 0 1) :=
  Primrec.cond (Primrec.option_isSome.comp (Code.primrec_evaln.comp
    ((Primrec.snd.pair ((Primrec.ofNat Code).comp Primrec.fst)).pair (Primrec.const 0))))
    (Primrec.const _) (Primrec.const _)

def round (p : Prog VV V) : Prog VV (.sum .unit VV) :=
  (p.seq (call .view)).branch (unit.seq inl)
    (fst.seq ((fst.pair (snd.seq inc)).seq inr))

def Result (w : World) (m k : ℕ) (x : D w V) : PUnit ⊕ D w VV → Prop
  | .inl _ => found m k = true
  | .inr a => found m k = false ∧ a.1 = x ∧ Depth w (k + 1) a.2

private theorem exists_round : ∃ r : Prog VV (.sum .unit VV),
    ∀ w m k x y, Depth w m x → Depth w k y →
      Good w (r.run w (x, y)) (Result w m k x) := by
  obtain ⟨p, hp⟩ := binary test_prim
  refine ⟨round p, fun w m k x y hx hy => ?_⟩
  simp only [round, branch, seq, Tree.bind_assoc, run_view, Tree.ret_bind]
  apply (hp w m k x y hx hy).bind
  intro a ha
  cases h : found m k with
  | true =>
    rw [h] at ha
    change view w a = .inl .unit at ha
    simp only [ha, Sum.elim_inl, unit, inl, pureVal, Tree.ret_bind]
    exact Good.ret (p := Result w m k x) h
  | false =>
    rw [h] at ha
    obtain ⟨b, hb, _⟩ := ha
    simp only [hb, Sum.elim_inr, fst, snd, pair, inr, pureVal, Tree.bind_assoc, Tree.ret_bind]
    exact (inc_good w k y hy).bind fun y' hy' => Good.ret ⟨h, rfl, hy'⟩

variable {r : Prog VV (.sum .unit VV)} {w : World} {m : ℕ} {x : D w V}
    (hr : ∀ k y, Depth w k y → Good w (r.run w (x, y)) (Result w m k x))

include hr in
private theorem reaches {k : ℕ} (h : found m k) (y : D w V) (hy : Depth w 0 y) :
    Good w (r.loop.run w (x, y)) (fun _ => True) := by
  have aux : ∀ d n z, n + d = k → Depth w n z →
      Good w (Tree.dagger (r.run w) (x, z)) (fun _ => True) := by
    intro d
    induction d with
    | zero =>
      intro n z hk hz
      rw [Tree.dagger_fix]
      apply (hr n z hz).bind
      rintro (u | a) ha
      · exact Good.ret trivial
      · have : n = k := hk
        exact (Bool.false_ne_true (ha.1.symm.trans (this ▸ h))).elim
    | succ d ih =>
      intro n z hk hz
      rw [Tree.dagger_fix]
      apply (hr n z hz).bind
      rintro (u | ⟨x', y'⟩) ha
      · exact Good.ret trivial
      · obtain ⟨_, rfl, hy'⟩ := ha
        exact ih (n+1) y' (by omega) hy'
  exact aux k 0 y (by omega) hy

include hr in
private theorem misses (h : ∀ k, ¬ found m k) (y : D w V) (hy : Depth w 0 y) :
    r.loop.run w (x, y) = ⊥ := by
  classical
  let inv (a : D w VV) := a.1 = x ∧ ∃ k, Depth w k a.2
  let f (a : D w VV) := if inv a then ⊥ else Tree.dagger (r.run w) a
  have pre (a : D w VV) : Tree.dagF (r.run w) f a ≤ f a := by
    by_cases ha : inv a
    · obtain ⟨z, t⟩ := a
      obtain ⟨hz, k, ht⟩ := ha
      change z = x at hz
      subst z
      rcases hr k t ht with ⟨_, hb⟩ | ⟨u | b, he, hu⟩
      · simp [Tree.dagF, hb, Tree.bot_bind]
      · exact (h k hu).elim
      · have hi : inv b := ⟨hu.2.1, _, hu.2.2⟩
        simp [Tree.dagF, he, Tree.ret_bind, f, hi]
    · change _ ≤ if inv a then _ else _
      rw [ite_eq_right ha, Tree.dagger_fix]
      apply Tree.bind_mono_right
      rintro (u | b)
      · exact le_rfl
      · change f b ≤ _
        unfold f
        split
        · exact bot_le
        · exact le_rfl
  have hi : inv (x, y) := ⟨rfl, 0, hy⟩
  exact bot_unique ((Tree.dagger_le (r.run w) pre (x, y)).trans_eq (ite_eq_left hi))

theorem Good.bind_bot {X Y : Type} {p : X → Prop} {u : T w X} {f : X → T w Y}
    (h : Good w u p) (hf : ∀ x, p x → f x = ⊥) : Tree.bind u f = ⊥ := by
  rcases h with ⟨_, rfl⟩ | ⟨x, rfl, hx⟩
  · exact Tree.bot_bind _
  · rw [Tree.ret_bind, hf x hx]

theorem exists_search : ∃ p : Prog V .unit,
    ∀ w m x, Depth w m x →
      (((Denumerable.ofNat Code m).eval 0).Dom → Good w (p.run w x) (fun _ => True)) ∧
      (¬ ((Denumerable.ofNat Code m).eval 0).Dom → p.run w x = ⊥) := by
  obtain ⟨r, h⟩ := exists_round
  refine ⟨(ident.pair (unit.seq zero)).seq r.loop, fun w m x hx => ?_⟩
  simp only [seq, pair, ident, unit, pureVal, Tree.ret_bind, Tree.bind_assoc]
  constructor
  · intro hd
    obtain ⟨k, hk⟩ := (AssertionCompleteness.Proofs.bounded_iff ..).mp hd
    exact (zero_good w).bind fun y hy => reaches (fun n t => h w m n x t hx) hk y hy
  · intro hd
    have hm : ∀ k, ¬ found m k := fun k hk =>
      hd ((AssertionCompleteness.Proofs.bounded_iff ..).mpr ⟨k, hk⟩)
    exact (zero_good w).bind_bot fun y hy => misses (fun n t => h w m n x t hx) hm y hy

end Silmaril.SSA.AssertionCompleteness.Schema.Proofs
