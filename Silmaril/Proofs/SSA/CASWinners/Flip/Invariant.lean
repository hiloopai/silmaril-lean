module

public import Silmaril.SSA.CASWinners.Flip.Defs
public import Silmaril.SSA.Krishnaswami9BA.Thread.PoolErase.Thms

@[expose] public section
namespace SSA.CASWinners.Flip.Proofs

open Nom RAV
variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X]
    {l : A} {out : Val A → X} {m n : Mem A}

omit [DecidableEq A] [Infinite A] in
theorem writes_zero (pres : ∀ k H, n.val k = some ⟨H⟩ →
    m.val k = some ⟨H⟩ ∨ H.firstTs = H.lastTs) : writes m n = 0 := by
  unfold writes
  apply ite_eq_right
  rintro ⟨k, h, H, e, f, start, growth⟩
  cases pres k H f with
  | inl eq =>
    have same : h = H := congrArg Excl.val (Option.some.inj (e.symm.trans eq))
    subst H
    exact lt_irrefl _ growth
  | inr eq => exact (h.firstTs_le_lastTs.not_gt (by rwa [start, eq]))

omit [Infinite A] in
theorem writes_wr (m : Mem A) (l : A) (t : ℕ) (ht : 0 < t) (w : Val A) (V : RA.View A) :
    writes m (wr m l t ht w V) = 0 := by
  apply writes_zero
  intro k H e
  by_cases eq : k = l
  · subst k
    simp only [wr, FMap.val_insert_self, Option.some.injEq, Excl.mk.injEq] at e
    right; rw [← e, Hist.firstTs_one, Hist.lastTs_one]
  · left; simpa only [wr, FMap.val_insert_of_ne _ eq] using e

omit [Infinite A] in
theorem writes_erase (m : Mem A) (l : A) : writes m (m.erase l) = 0 := by
  apply writes_zero
  intro k H e
  by_cases eq : k = l
  · subst k; simp at e
  · left; simpa only [FMap.val_erase_of_ne _ eq] using e

def Candidate (d : Val A) : Prop := d = .num 1 ∨ d = .num 2

-- A singleton zero until the first contender runs. After that, the last
-- value never changes, up to removal. Unshare resets the history.
def Stored (l : A) (m : Mem A) : Option (Val A) → Prop
  | none => ∃ t ht P, m.val l = some ⟨Hist.one t ht (.num 0, P)⟩
  | some w => Candidate w ∧ (m.val l = none ∨ ∃ h, m.val l = some ⟨h⟩ ∧ h.Chain ∧ h.lastVal = w)

-- Before election no thread can have stopped, so no join can have
-- succeeded. This avoids assuming a particular interleaving of the forks.
inductive Code (l : A) (out : Val A → X) : Option (Val A) → Program A X → Prop where
  | contender {z d} (hd : Candidate d) : Code l out z (child l d)
  | fork {z κ} (sub : ∀ b, Code l out z (κ b)) :
    Code l out z (Tree.node ⟨.inr .fork, PUnit.unit⟩ κ)
  | join {z a κ} (sub : ∀ w, Code l out (some w) (κ .unit)) :
    Code l out z (Tree.node ⟨.inr .join, a⟩ κ)
  | stop {w} : Code l out (some w) (Tree.node ⟨.inr .stop, PUnit.unit⟩ PEmpty.elim)
  | unshare {w κ} (sub : Code l out (some w) (κ w)) :
    Code l out (some w) (Tree.node ⟨.inl (.inr .unshare), l⟩ κ)
  | free {w κ} (sub : Code l out (some w) (κ .unit)) :
    Code l out (some w) (Tree.node ⟨.inl (.inl Std.SEOpD16.free), l⟩ κ)
  | ret {w} : Code l out (some w) (Tree.ret (out w))

variable {z : Option (Val A)} {u : Program A X}

omit [DecidableEq A] [Infinite A] [Nominal A X] in
theorem Code.elect (hu : Code l out z u) (fresh : z = none) (w : Val A) :
    Code l out (some w) u := by
  induction hu with
  | contender h => exact .contender h
  | fork _ ih => exact .fork fun b => ih b fresh
  | join h => exact .join h
  | stop | unshare | free | ret => cases fresh

omit [DecidableEq A] [Infinite A] [Nominal A X] in
theorem Code.initial : Code l out none (race out l) := by
  apply Code.fork
  rintro (a | _)
  · apply Code.fork
    rintro (b | _)
    · exact .join fun _ => .join fun _ => .unshare (.free .ret)
    · exact .contender (.inr rfl)
  · exact .contender (.inl rfl)

omit [DecidableEq A] [Nominal A X] [Infinite A] in
theorem Code.ended (hu : Code l out z u) (he : Ended u) : z ≠ none := by
  intro hz
  subst z
  cases hu <;> rcases he with ⟨x, eq⟩ | ⟨κ, eq⟩
  all_goals first
    | exact Tree.ret_ne_node _ _ _ eq.symm
    | have kinds := congrArg ActSig.Act.kind (Tree.node_act_inj eq); cases kinds

def Tracks (l : A) (out : Val A → X) (z : Option (Val A)) (σ : St A (Atomic.asig A) X) : Prop :=
  ∀ i t, σ.tree i = some t → Code l out z t

variable {σ : St A (Atomic.asig A) X} {i : Thr A}

omit [Infinite A] in
theorem Tracks.set (all : Tracks l out z σ) (hi : i ∈ σ.threads) (hs : HasSupp u)
    (hu : Code l out z u) : Tracks l out z (σ.setTree i u) := by
  intro j t hj
  by_cases eq : j = i
  · subst j; rw [St.tree_setTree_self hi hs, Option.some.injEq] at hj; exact hj ▸ hu
  · rw [St.tree_setTree_of_ne eq] at hj; exact all _ _ hj

omit [Infinite A] in
theorem Tracks.add (all : Tracks l out z σ) (a : A) (hs : HasSupp u)
    (hu : Code l out z u) : Tracks l out z (σ.addThr a u) := by
  intro j t hj
  by_cases eq : j = .inl a
  · subst j; rw [St.tree_addThr_self _ _ hs, Option.some.injEq] at hj; exact hj ▸ hu
  · rw [St.tree_addThr_of_ne eq] at hj; exact all _ _ hj

omit [Infinite A] in
theorem Tracks.drop (all : Tracks l out z σ) (a : A) : Tracks l out z (σ.dropThr a) := by
  intro j t hj
  by_cases eq : j = .inl a
  · subst j; rw [St.tree_dropThr_self] at hj; cases hj
  · rw [St.tree_dropThr_of_ne eq] at hj; exact all _ _ hj

end SSA.CASWinners.Flip.Proofs
