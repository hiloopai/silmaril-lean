module

public import Silmaril.SSA.BorrowedCell.Defs
public import Silmaril.SSA.WitnessPackets.Fresh.Defs

/-! # Storing several words at indirectly identified addresses

Independent proofs about Neel Krishnaswami's SSA-v2 base label equations,
§4.11. Based on the Silmaril contributors' heap rules, argument recovery
and witness elimination. Developed with OpenAI Codex.
See `NOTICES/KrishnaswamiSSA` and `docs/ssa/ssa-v2/borrowed-cell.md`. -/

@[expose] public noncomputable section

namespace SSA.BorrowedCell.Proofs

open Ref SSA.Std Nom SepAlg RuleCorrespondence HeapTypicality BaseRuleRepair
open WitnessViews (Reads look)
open RecordSaturation (hidden)
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {A B Y : sig.Ty} {l : sig.LTy}

local notation "D" => Der (baseSpecs N) (effects N)
local notation "I" => model N

section

variable {n : ℕ} (c : Columns N Γ A n)

def probe (i : Fin n) (undo : Bool) : Assn I (Operand :: A :: Γ) where
  sat δ := {p | ∃ (r s : Heap N) (k : N) (v : Val N), Join r s p ∧
    r ∈ (c.guide i).sat (δ.1.1, (k, v)) ∧ δ.2 = (k, if undo then v else c.word i δ.1.2)}
  smul_mem π δ _ h := by
    obtain ⟨r, s, k, v, j, m, e⟩ := h
    refine ⟨π • r, π • s, π k, π • v, NomSepAlg.join_smul π j, (c.guide i).smul_mem π _ _ m, ?_⟩
    change π • δ.2 = (π k, if undo then π • v else c.word i (π • δ.1.2))
    rw [c.perm, e]
    cases undo <;> rfl

theorem agree {γ : (model N).env Γ} {w t p f u q h a b : Heap N}
    {v z : N × Val N} (i : Fin n) (jp : Join t p w) (jf : Join f a p)
    (jq : Join u q w) (jh : Join h b q)
    (m : f ∈ (c.guide i).sat (γ, v)) (l : h ∈ (c.guide i).sat (γ, z)) : v = z := by
  obtain ⟨_, _, d⟩ := join_assoc jf (join_comm jp)
  obtain ⟨_, _, e⟩ := join_assoc jh (join_comm jq)
  exact c.read i γ (join_comm d) (join_comm e) m l

theorem reads_probe (i : Fin n) (u : Bool) : Reads (probe c i u) := by
  rintro ⟨γ, x⟩ _ _ _ _ _ _ _ p q ⟨_, _, _, _, j, m, t⟩ ⟨_, _, _, _, k, h, s⟩
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (agree c i p j q k m h)
  exact t.trans s.symm

def visit (i : Fin n) : Edit N (A :: Γ) :=
  ⟨probe c i false, probe c i true, reads_probe c i false, reads_probe c i true⟩

-- Any admissible turn with a given forward operand updates exactly its key.
theorem force {e : Edit N Γ} {δ : (model N).env Γ} {p q : Heap N} {k : N} {b : Val N}
    (t : Turn e.put e.undo δ p q) (m : p ∈ e.put.sat (δ, (k, b))) : q = p.set k b := by
  obtain ⟨l, a, d, f, u, v, h, _⟩ := t
  have same := e.readPut δ (join_comm (join_emp p)) (join_comm (join_emp p)) h m
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj same
  rw [(of_join_single (join_comm u)).2.2.1, set_set]
  exact (of_join_single (join_comm v)).2.2.1

def readyAt (b : ℕ) (δ : (model N).env (A :: Γ)) (p : Heap N) : Prop :=
  ∃ (r s : Heap N) (k : Fin n → N) (v : Fin n → Val N),
    Join r s p ∧ Function.Injective k ∧ ∀ i, r ∈ (c.guide i).sat (δ.1, (k i, v i)) ∧
      k i ∉ r.dom ∧ p.val (k i) = some (if i.val < b then c.word i δ.2 else v i)

theorem advance (i : Fin n) {δ : (model N).env (A :: Γ)} {p : Heap N}
    (t : readyAt c i.val δ p) :
    (∃ q, Turn (visit c i).put (visit c i).undo δ p q) ∧
      ∀ q, Turn (visit c i).put (visit c i).undo δ p q → readyAt c (i.val + 1) δ q := by
  obtain ⟨r, s, k, v, j, inj, h⟩ := t
  obtain ⟨read, free, old⟩ := h i
  simp only [lt_self_iff_false, ↓reduceIte] at old
  let z := c.word i δ.2
  have w := join_comm (Heap.join_set (join_comm j) free z)
  have a : p ∈ (visit c i).put.sat (δ, (k i, z)) := ⟨r, s, k i, v i, j, read, rfl⟩
  constructor
  · have h' := join_comm (join_erase_single old)
    have fresh := (of_join_single (join_comm h')).2.1
    have u := join_comm (Heap.join_single fresh z)
    have eq : (p.erase (k i)).set (k i) z = p.set (k i) z := by
      rw [← set_set _ _ (v i) z, set_erase old]
    rw [eq] at u
    exact ⟨_, k i, v i, z, _, h', u, a, r, _, k i, v i, w, read, rfl⟩
  · intro q t
    rw [force t a]
    refine ⟨r, _, k, v, w, inj, fun l => ⟨(h l).1, (h l).2.1, ?_⟩⟩
    rw [Heap.set_val]
    by_cases same : l = i
    · subst l
      simp [z]
    · have ne : k l ≠ k i := fun eq => same (inj eq)
      have nl : l.val ≠ i.val := fun eq => same (Fin.ext eq)
      have eq : l.val < i.val + 1 ↔ l.val < i.val := by omega
      simp only [ne, ↓reduceIte, eq]
      exact (h l).2.2

theorem iterate (m b : ℕ) (len : b + m = n) {V : Assn I (A :: Γ)}
    (h : ∀ δ p, p ∈ V.sat δ → readyAt c b δ p) : Encodable V := by
  induction m generalizing b V with
  | zero =>
    apply Encodable.done
    intro γ w t p u q x y j k a d
    obtain ⟨_, _, l, _, f, _, g⟩ := h (γ, x) p a
    obtain ⟨_, _, s, _, e, _, r⟩ := h (γ, y) q d
    apply c.inj x y
    intro i
    have key : l i = s i := congrArg Prod.fst (agree c i j f k e (g i).1 (r i).1)
    have v := Heap.join_val (join_comm j) (g i).2.2
    have z := Heap.join_val (join_comm k) (r i).2.2
    rw [key] at v
    have lt : i.val < b := by omega
    simp only [lt, ↓reduceIte] at v z
    exact Option.some.inj (v.symm.trans z)
  | succ m ih =>
    let i : Fin n := ⟨b, by omega⟩
    refine .step (visit c i) (fun δ p t => (advance c i (h δ p t)).1) ?_
    refine ih (b + 1) (by omega) ?_
    rintro δ q ⟨p, t, y⟩
    exact (advance c i (h δ p t)).2 q y

theorem columns {V : Assn I (A :: Γ)} (h : c.available V) : Encodable V :=
  iterate c n 0 (by omega) (fun δ p t => h δ.1 δ.2 p t)

theorem guide (d : WitnessPackets.Fresh.Code N A) {R : Assn I (Operand :: Γ)}
    {P : Assn I (A :: Γ)} (g : Reads R)
    (h : ∀ γ x p, p ∈ P.sat (γ, x) → ∃ (k : N) (v : Val N) (f : Heap N),
      f ∈ R.sat (γ, (k, v)) ∧ Join (Heap.single k v) f p) : Encodable P := by
  let c : Columns N Γ A 1 := ⟨fun _ => R, fun _ => g, fun _ => d.word, fun _ => d.perm,
    fun _ _ eq => d.inj (eq 0)⟩
  apply columns c
  intro γ x p t
  obtain ⟨k, v, f, m, j⟩ := h γ x p t
  have a := of_join_single (join_comm j)
  exact ⟨f, _, fun _ => k, fun _ => v, join_comm j, fun _ _ _ => Subsingleton.elim _ _,
    fun _ => ⟨m, a.2.1, a.1⟩⟩

end

/-! ## A sufficient number of words for every standard sort -/

section

-- The sorts of the signature have finite width. Use a numeric tag
-- for a sum, and concatenate the words of the two factors of a product.
structure Words (N : Type) [DecidableEq N] [Infinite N] (A : sig.Ty) where
  word : (model N).ty A → ℕ → Val N
  perm : ∀ (π : FinPerm N) x i, word (π • x) i = π • word x i
  inj : ∀ x y, (∀ i, i < width A → word x i = word y i) → x = y

theorem hasWords (A : sig.Ty) : Nonempty (Words N A) := by
  induction A with
  | unit => exact ⟨fun _ _ => .num 0, fun _ _ _ => rfl, fun _ _ _ => rfl⟩
  | zero => exact ⟨fun _ _ => .num 0, fun _ _ _ => rfl, fun x => nomatch x⟩
  | base b =>
    let c := WitnessPackets.Fresh.baseCode (N := N) b
    exact ⟨fun x _ => c.word x, fun π x _ => c.perm π x, fun _ _ h => c.inj (h 0 (Nat.zero_lt_succ 0))⟩
  | prod A B ha hb =>
    obtain ⟨a⟩ := ha
    obtain ⟨b⟩ := hb
    let f (x : (model N).ty (.prod A B)) (i : ℕ) :=
      if i < width A then a.word x.1 i else b.word x.2 (i - width A)
    refine ⟨f, ?_, ?_⟩
    · intro π x i
      dsimp only [f]
      split <;> first | exact a.perm .. | exact b.perm ..
    · intro x y h
      apply Prod.ext
      · apply a.inj
        intro i lt
        have e := h i (by change i < width A + width B; omega)
        simpa only [f, lt, ↓reduceIte] using e
      · apply b.inj
        intro i lt
        have e := h (width A + i) (by change width A + i < width A + width B; omega)
        have ge : ¬ width A + i < width A := by omega
        simpa only [f, ge, ↓reduceIte, Nat.add_sub_cancel_left] using e
  | sum A B ha hb =>
    obtain ⟨a⟩ := ha
    obtain ⟨b⟩ := hb
    let f : (model N).ty (.sum A B) → ℕ → Val N
      | .inl _, 0 => .num 0
      | .inr _, 0 => .num 1
      | .inl x, i + 1 => a.word x i
      | .inr y, i + 1 => b.word y i
    refine ⟨f, ?_, ?_⟩
    · intro π x i
      cases x <;> cases i <;> first | rfl | exact a.perm .. | exact b.perm ..
    · intro x y h
      have tag := h 0 (by change 0 < max (width A) (width B) + 1; omega)
      rcases x with x|x <;> rcases y with y|y
      · exact congrArg Sum.inl (a.inj x y fun i lt => h (i + 1)
          (by change i + 1 < max (width A) (width B) + 1; omega))
      · cases tag
      · cases tag
      · exact congrArg Sum.inr (b.inj x y fun i lt => h (i + 1)
          (by change i + 1 < max (width A) (width B) + 1; omega))

theorem enoughColumns (R : Fin (width A) → Assn I (Operand :: Γ)) (g : ∀ i, Reads (R i)) :
    ∃ c : Columns N Γ A (width A), c.guide = R := by
  obtain ⟨w⟩ := hasWords (N := N) A
  exact ⟨⟨R, g, fun i x => w.word x i, fun i π x => w.perm π x i,
    fun x y h => w.inj x y (fun i z => h ⟨i, z⟩)⟩, rfl⟩

end

end SSA.BorrowedCell.Proofs
