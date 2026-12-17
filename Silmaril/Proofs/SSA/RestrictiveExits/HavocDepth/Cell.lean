module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Transfers

/-! Single-cell laws use the old physical steps. Only allocation and removal change the meter. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸


variable {X Z : Type} [Nominal 𝔸 X] {P : Fam 𝔸 X (Heap 𝔸)} {D : Finset 𝔸}
  {s : State 𝔸} {n : Meter 𝔸}

theorem deposit_at (dom : ∀ x u, u ∈ P.sat x → u.dom = D) (k : X → Meter 𝔸 → Cmd 𝔸 Z) :
    deposit P k n = seq (run false (takeIn P)) (fun y => k y (push D n)) := by
  funext s
  rw [← forget_add, tag]
  apply Ans.congrBind
  rintro _ ⟨⟨x, u⟩, _⟩ ⟨_, _, _, _, h, _⟩
  simp only [dom x u h]

omit [Infinite 𝔸] in
theorem withdraw_at (dom : ∀ x u, u ∈ P.sat x → u.dom = D) (k : X → Meter 𝔸 → Cmd 𝔸 Z) :
    withdraw P k n = seq (run false (giveOut P)) (fun y => k y (pop D n)) := by
  funext s
  rw [← forget_remove, tag]
  apply Ans.congrBind
  rintro _ ⟨⟨x, u⟩, _⟩ ⟨_, _, _, _, _, h, _⟩
  simp only [dom x u h]

theorem put_cell (x : 𝔸) (v : Val 𝔸) (k : Meter 𝔸 → Cmd 𝔸 Z) :
    deposit (ptF x v) (fun _ => k) n = seq (run false (takeIn (ptF x v))) (fun _ => k (push {x} n)) :=
  deposit_at (by rintro _ _ rfl; simp) _

theorem drop_cell (x : 𝔸) (k : Unit → Meter 𝔸 → Cmd 𝔸 Z) :
    withdraw (ptAnyF x) k n = seq (run false (fr x)) (fun y => k y (pop {x} n)) := by
  rw [free_eq]
  exact withdraw_at (by rintro _ _ ⟨_, rfl⟩; simp) k

theorem cell_reset (x : 𝔸) (k : Meter 𝔸 → Cmd 𝔸 Z) :
    reset (ptAnyF x) k n = havoc (ptAnyF x) (k (push {x} (pop {x} n))) := by
  have h : ∀ y u, u ∈ (ptAnyF x).sat y → u.dom = {x} := by rintro _ _ ⟨_, rfl⟩; simp
  simp only [reset, withdraw_at h, deposit_at h, havoc]

variable {o q : SEOp} {a : (model 𝔸).ty (sig.esrc o)} {b : (model 𝔸).ty (sig.esrc q)}
  {x : (model 𝔸).ty (sig.etrg o)} {y : (model 𝔸).ty (sig.etrg q)}

private def outside (D : World 𝔸) : (o : SEOp) → (I).ty (sig.etrg o) → Prop
  | .alloc, x => x ∉ D.names
  | _, _ => True

private theorem outside_of {t u : State 𝔸} {c} (i : s.1.names ⊆ t.1.names)
    (h : (run (tick o) (act o a) t).out c (x, u)) : outside s.1 o x := by
  cases o <;> try exact trivial
  obtain ⟨_, _, _, j, rfl, _⟩ := h
  exact fun k => (j (Finset.mem_singleton_self x)).2 (i k)

private theorem updates (ha : s.1.Knows a) (hb : s.1.Knows b)
    (hx : outside s.1 o x) (hy : outside s.1 q y) :
    update q b y (update o a x n) = update o a x (update q b y n) := by
  cases o <;> cases q <;> try rfl
  case alloc.alloc => exact push_swap _ _ _
  case free.free => exact pop_swap _ _ _
  case alloc.free => exact separate_keys _ (fun e => hx (e ▸ (knows_name b).mp hb))
  case free.alloc => exact (separate_keys (x := a) (y := y) _ (fun e => hy (e ▸ (knows_name a).mp ha))).symm

theorem exchange_updates (ha : s.1.Knows a) (hb : s.1.Knows b)
    (h : CanSwap s (act o a) (act q b)) (i : CanSwap s (act q b) (act o a))
    (k : (I).ty (sig.etrg o) → (I).ty (sig.etrg q) → Meter 𝔸 → Cmd 𝔸 Z) :
    seq (run (tick o) (act o a)) (fun x => seq (run (tick q) (act q b))
      (fun y => k x y (update q b y (update o a x n)))) s =
    seq (run (tick q) (act q b)) (fun y => seq (run (tick o) (act o a))
      (fun x => k x y (update o a x (update q b y n)))) s := by
  rw [swapSteps h i]
  apply Ans.congrBind
  rintro _ ⟨y, t⟩ hy
  apply Ans.congrBind
  rintro _ ⟨x, u⟩ hx
  have e := updates (n := n) ha hb (outside_of hy.2.1.1 hx) (outside_of Set.Subset.rfl hy)
  simp only [e]

end SSA.HeapTest.Depth
