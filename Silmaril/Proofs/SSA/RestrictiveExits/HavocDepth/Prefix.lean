module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Judgments
public import Silmaril.Proofs.SSA.RestrictiveExits.Cycles.Pairs

/-! Carry a transfer witness through the original framed prefix proof. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k m : sig.LTy} {p : sig.CTy}
local notation "I" => model 𝔸
local notation "T" => thr 𝔸


variable {X Y : Type} [Nominal 𝔸 X] {P : Fam 𝔸 X (Heap 𝔸)}

theorem forget_add : tagged (addPart P) Prod.fst = takeIn P := by
  ext
  simp [tagged, addPart, takeIn, Prod.exists]

omit [Infinite 𝔸] in
theorem forget_remove : tagged (removePart P) Prod.fst = giveOut P := by
  ext
  simp [tagged, removePart, giveOut, Prod.exists, and_assoc]

variable {γ : (model 𝔸).env Γ} {z : Box 𝔸} {s : State 𝔸} {A : sig.Ty}
  {L : LTyR (thr 𝔸).parts Γ l} {R : CAssn (thr 𝔸) (A :: Γ)}
  {r r' : CTm (thr 𝔸) (A :: Γ) l .reg} {μ : Mode} {ε : Fx} {a b : Prop} {n : Meter 𝔸}

theorem retain {u : Step 𝔸 Y} {v : Step 𝔸 ((I).ty A)} {π : Y → (model 𝔸).ty A}
    (e : tagged u π = v) (h : Prefix R γ z a False s (run false v)) :
    Good a False (fun y => Pre R γ z (π y)) (fun _ => True) s (run false u) := by
  rw [← e] at h
  apply nonread
  · rintro c y t ⟨k, i, B, j, m⟩
    exact h.safe c (π y) t ⟨k, i, B, j, y, m, rfl⟩
  · intro i
    rcases h.has i with k | ⟨c, ⟨_, t⟩, k, g, B, j, y, m, _⟩
    · exact k.elim
    exact .inr ⟨c, (y, t), k, g, B, j, m⟩

variable {u : Cmd 𝔸 Y} {π : Y → (model 𝔸).ty A} {δ : Y → Meter 𝔸}

theorem prefix_type (h : Good (total μ) b (fun y => Pre R γ z (π y)) (fun _ => True) s u)
    (ro : b → ∀ y, δ y = n) (i : Holds (.reg μ L.wk r R ε)) :
    Valid L γ z n (total μ) (b ∧ ε.ro) s (seq u fun y => test r (γ, π y) (δ y)) :=
  Good.seq (h.mono id And.left (fun _ _ => id) (fun y k _ => ⟨k.2, ro k.1 y⟩))
    (fun y t p => (i (γ, π y) z (δ y) t p).drop.rebase n)

theorem prefix_eq (h : Good a b (fun y => Pre R γ z (π y)) (fun _ => True) s u)
    (i : Holds (.eqReg false L.wk r r' R)) :
    Equal L γ z s (seq u fun y => test r (γ, π y) (δ y)) (seq u fun y => test r' (γ, π y) (δ y)) :=
  ⟨h.safe.seq (fun y t p => (i rfl (γ, π y) z (δ y) t p).drop.1),
    h.safe.cong (fun y t p => (i rfl (γ, π y) z (δ y) t p).2)⟩

theorem update_ro {o : SEOp} {v : (model 𝔸).ty (sig.esrc o)} (h : (actFx o).ro) :
    ∀ y, update o v y n = n := by
  cases o <;> first | exact fun _ => rfl | exact h.elim

end SSA.HeapTest.Depth
