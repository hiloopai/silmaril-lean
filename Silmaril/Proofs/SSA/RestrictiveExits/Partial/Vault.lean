module

public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Structural

/-!
# A reserve for Krishnaswami's locks

The heap test can leave the invariant's physical cells in place when creating
a lock. The token replaces the invariant in the owned part. Store the latter
beside the frame until destruction. It may contain other lock tokens.
-/

@[expose] public section
noncomputable section
namespace SSA.HeapTest.Locks
open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸
local notation "W" => Heap 𝔸
local notation "K" => Tok 𝔸 (ThrModel.Fml (thr 𝔸))
local notation "V" => Owned 𝔸

def key (a : 𝔸) (R : (T).Fml) : V := (cell W a (LCell.full false R), .none)

/-- The stored parts join to v. Each issued full token has one such deposit.
The token aggregate includes the tokens in the deposits themselves. -/
inductive Vault : V → K → Prop
  | nil : Vault emp emp
  | add {v v' p : V} {u u' : K} {a : 𝔸} {R : (T).Fml} :
      Vault v u → p ∈ liftP ((T).sem R) → Join v p v' → Join u (key a R).1.2 u' → Vault v' u'

theorem Vault.remove {v : V} {u : K} (h : Vault v u) {a : 𝔸} {R : (T).Fml}
    (e : u.2.1.val a = some (LCell.full false R)) :
    ∃ v' u' p, Vault v' u' ∧ p ∈ liftP ((T).sem R) ∧ Join v' p v ∧ Join u' (key a R).1.2 u := by
  induction h with
  | nil => cases e
  | @add v v' p u u' b S h hp j k ih =>
    have l : Join (emp, u) (key b S).1 ((emp, u') : Part 𝔸 W (T).Fml) := ⟨join_emp _, k⟩
    by_cases ab : a = b
    · subst b
      have t := cell_full_sub (Sub.of_join_right l)
      have : S = R := congrArg LCell.fml (Option.some.inj (t.symm.trans e))
      subst S
      exact ⟨v, u, p, h, hp, j, k⟩
    · have t := join_cell_val_of_ne l ab
      obtain ⟨y, z, q, m, n, x, w⟩ := ih (t.symm.trans e)
      obtain ⟨d, i, f⟩ := join_assoc (join_comm x) j
      obtain ⟨c, g, u⟩ := join_assoc (join_comm w) k
      exact ⟨d, c, q, .add m hp i g, n, join_comm f, join_comm u⟩

def Covers (f : V) (z : Box 𝔸) : Prop :=
  z.obs = .none ∧ ∃ v, Vault v z.tok ∧ Join f v z.frame

def At (γ : (I).env Γ) (f : V) (P : Set V) (s : State 𝔸) :=
  ∃ z, Covers f z ∧ Here γ z P s

variable {γ : (model 𝔸).env Γ} {f : Owned 𝔸} {s : State 𝔸} {U : Set (Owned 𝔸)}
  {R : (thr 𝔸).Fml} {a : 𝔸}

theorem At.redeem (h : At γ f (star {key a R} U) s) :
    At γ f (star (liftP ((T).sem R)) U) s := by
  obtain ⟨z, ⟨o, v, hv, j⟩, g, w, _, ⟨_, x, rfl, hx, i⟩, l⟩ := h
  obtain ⟨d, r, t⟩ := join_assoc i l
  have b := cell_full_sub (Sub.of_join_left t.1)
  obtain ⟨v', u', p, m, n, xj, wj⟩ := hv.remove b
  have tok : d.1.2 = u' := join_cancel (join_comm t.1.2) wj
  have state : d.1.1 = s.2 := (join_func (join_comm (join_emp d.1.1)) t.1.1)
  have obs : d.2 = .none := (join_func (Obs.join_none_left d.2) t.2).trans o
  obtain ⟨v₁, e, k⟩ := join_assoc' j xj
  obtain ⟨v₂, m₂, n₂⟩ := join_assoc' r (join_comm k)
  let y : Box 𝔸 := ⟨u', .none, v₁⟩
  have eq : y.full s = d := Prod.ext (Prod.ext state.symm tok.symm) obs.symm
  refine ⟨y, ⟨rfl, v', m, e⟩, g, eq.symm ▸ known_part (join_comm t) w, v₂, ?_, eq.symm ▸ n₂⟩
  exact ⟨p, x, n, hx, join_comm m₂⟩

theorem At.deposit (h : At γ f (star (liftP ((T).sem R)) U) s)
    (hk : s.1.Knows R) {E : World 𝔸} (g : s.1.Grows E) (n : s.1.Binds E {a}) :
    At γ f (star {key a R} U) (E, s.2) := by
  obtain ⟨z, ⟨o, v, hv, j⟩, u, w, _, ⟨p, x, hp, hx, i⟩, l⟩ := h
  have fresh := n (Finset.mem_singleton_self a)
  have known : s.1.Knows z.tok.2.1 := by
    have d := w
    simp only [Box.full, knows_pair] at d
    exact ((knows_pair ..).mp ((knows_pair ..).mp d.1.2).2).1
  let c := LCell.full false R
  have insert := join_cell_of_not_mem (z := (z.full s).1) (ℓ := a) c
    (fun e => fresh.2 (known (FMap.dom_subset_supp _ e)))
  obtain ⟨b, t, k⟩ := join_assoc (join_comm i) l
  obtain ⟨v', m, e⟩ := join_assoc j (join_comm t)
  let y : Box 𝔸 := ⟨(z.tok.1, z.tok.2.1.insert a c, z.tok.2.2), z.obs, b⟩
  have a' : Join (z.full s) (key a R) (y.full (E, s.2)) := ⟨insert, join_emp _⟩
  have keyKnown : E.Knows (key a R) := by
    rw [key, knows_pair]
    refine ⟨?_, ?_⟩
    · rw [World.Knows, supp_cell]
      exact fun _ d => (Finset.mem_insert.mp d).elim (fun h => h.symm ▸ fresh.1) (hk.up g ·)
    · exact ((knows_pair ..).mp (w.up g)).2 |> fun h => o ▸ h
  have wk : E.Knows (y.full (E, s.2)) := by
    rw [World.Knows, lpart_W1 Heap.w1 _ _ _ a']
    exact fun _ d => (Finset.mem_union.mp d).elim (w.up g ·) (keyKnown ·)
  obtain ⟨a'', r, q⟩ := join_assoc (join_comm k) a'
  exact ⟨y, ⟨o, v', .add hv hp m insert.2, e⟩, u.up g, wk,
    a'', ⟨_, _, rfl, hx, join_comm r⟩, join_comm q⟩

end SSA.HeapTest.Locks
