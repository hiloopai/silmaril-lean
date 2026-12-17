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
variable {σ : Schedule}


variable {X Y : Type} [Nominal 𝔸 X] {P : Fam 𝔸 X (Heap 𝔸)}

theorem forget_add : tagged (addPart P) Prod.fst = takeIn P := by
  ext
  simp [tagged, addPart, takeIn, Prod.exists]

omit [Infinite 𝔸] in
theorem forget_remove : tagged (removePart P) Prod.fst = giveOut P := by
  ext
  simp [tagged, removePart, giveOut, Prod.exists, and_assoc]

variable {γ : (model 𝔸).env Γ} {z : Frame 𝔸 σ} {s : State 𝔸} {A : sig.Ty}
  {L : LTyR (thr 𝔸).parts Γ l} {R : CAssn (thr 𝔸) (A :: Γ)}
  {r r' : CTm (thr 𝔸) (A :: Γ) l .reg} {μ : Mode} {ε : Fx} {a b : Prop} {n : Meter 𝔸}

def Pre (R : CAssn T (A :: Γ)) (γ : (I).env Γ) (z : Frame 𝔸 σ) (x : (I).ty A) :=
  Start (Γ := A :: Γ) (γ, x) z (R.sat (γ, x))

def Prefix (R : CAssn T (A :: Γ)) (γ : (I).env Γ) (z : Frame 𝔸 σ) (a b : Prop) :=
  Good a b (Pre R γ z) (fun _ => True)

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
    (ro : b → ∀ y, δ y = n) (i : Holds σ (.reg μ L.wk r R ε)) :
    Valid L γ z n (total μ) (b ∧ ε.ro) s (seq u fun y => test σ r (γ, π y) (δ y)) :=
  Good.seq (h.mono id And.left (fun _ _ => id) (fun y k _ => ⟨k.2, ro k.1 y⟩))
    (fun y t p => (i (γ, π y) z (δ y) t p).drop.rebase n)

theorem prefix_eq (h : Good a b (fun y => Pre R γ z (π y)) (fun _ => True) s u)
    (i : Holds σ (.eqReg false L.wk r r' R)) :
    Equal L γ z s (seq u fun y => test σ r (γ, π y) (δ y)) (seq u fun y => test σ r' (γ, π y) (δ y)) :=
  ⟨h.safe.seq (fun y t p => (i rfl (γ, π y) z (δ y) t p).drop.1),
    h.safe.cong (fun y t p => (i rfl (γ, π y) z (δ y) t p).2)⟩

theorem update_ro {o : SEOp} {v : (model 𝔸).ty (sig.esrc o)} (h : (actFx o).ro) :
    ∀ y, update o v y n = n := by
  cases o <;> first | exact fun _ => rfl | exact h.elim

variable {F : CAssn (thr 𝔸) Γ}
local notation "Sg" => specs 𝔸
variable {H : Assn (model 𝔸) (A :: Γ)} {v : Tm sig .pure Γ A}

theorem Start.bindVal (v : Tm sig .pure Γ A) (h : Start γ z (F.sat γ) s) :
    Start (Γ := A :: Γ) (γ, (I).val v γ) z ((F.wk.and (Assn.eqTop v)).sat (γ, (I).val v γ)) s := by
  cases σ <;> first | exact HeapTest.Here.bindVal v h | exact Locks.At.bindVal v h

theorem Start.pair {B} (v : Tm sig .pure Γ (.prod A B)) (h : Start γ z (F.sat γ) s) :
    Pre (F.wk.wk.and (Assn.pairTop v)) (γ, ((I).val v γ).1) z ((I).val v γ).2 s := by
  cases σ <;> first | exact HeapTest.Here.pair v h | exact Locks.At.pair v h

theorem Start.left {B} {v : Tm sig .pure Γ (.sum A B)} {y}
    (h : Start γ z (F.sat γ) s) (e : (I).val v γ = .inl y) : Pre (F.wk.and (Assn.inlTop v)) γ z y s := by
  cases σ <;> first | exact HeapTest.Here.left h e | exact Locks.At.left h e

theorem Start.right {B} {v : Tm sig .pure Γ (.sum A B)} {y}
    (h : Start γ z (F.sat γ) s) (e : (I).val v γ = .inr y) : Pre (F.wk.and (Assn.inrTop v)) γ z y s := by
  cases σ <;> first | exact HeapTest.Here.right h e | exact Locks.At.right h e

theorem Start.jump {U : CAssn T (A :: Γ)} {φ} {v : Tm sig .pure Γ A} (h : Start γ z ((U.subst v).sat γ) s) :
    arrive (.arr A U φ) γ z ((I).val v γ) s := by
  cases σ <;> first | exact HeapTest.Here.jump h | exact Locks.At.jump h

theorem action {o : SEOp} (v : Tm sig .pure Γ (sig.esrc o)) (e : Tm sig .pure Γ ((Sg).sp o).G)
    (h : Start γ z (((liftA T (((Sg).sp o).preAt v e)).star F).sat γ) s) :
    Prefix ((liftA T (((Sg).sp o).postAt v e)).star F.wk) γ z a (actFx o).ro s
      (run (tick o) (act o ((I).val v γ))) := by
  cases σ <;> first | exact HeapTest.action v e h | exact Locks.action v e h

theorem actionFresh {o : SEOp} (v : Tm sig .pure Γ (sig.esrc o)) (e : Tm sig .pure Γ ((Sg).sp o).G)
    (f : (Sg).fresh o) (h : Start γ z (((liftA T (((Sg).sp o).preAt v e)).star F).sat γ) s) :
    Prefix (((liftA T (((Sg).sp o).postAt v e)).star F.wk).and Assn.fresh) γ z a (actFx o).ro s
      (run (tick o) (act o ((I).val v γ))) := by
  cases σ <;> first | exact HeapTest.actionFresh v e f h | exact Locks.actionFresh v e f h

theorem inhale (h : Start γ z (F.sat γ) s) (k : a → H.Avail) :
    Prefix ((liftA T H).star F.wk) γ z a False s (run false (takeIn (H.fam γ))) := by
  cases σ <;> first | exact HeapTest.inhale h k | exact Locks.inhale h k

theorem exhale (h : Start γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Determinate) :
    Prefix (F.wk.and (Assn.eqTop v)) γ z a False s (run false (giveOut (H.fam γ))) := by
  cases σ <;> first | exact HeapTest.exhale h d | exact Locks.exhale h d

theorem observe (h : Start γ z (((liftA T (H.subst v)).star F).sat γ) s)
    (d : (H.fam γ).Functional) :
    Prefix (((liftA T (H.subst v)).star F).wk.and (Assn.eqTop v)) γ z a True s (run false (see (H.fam γ))) := by
  cases σ <;> first | exact HeapTest.observe h d | exact Locks.observe h d

theorem new (h : Start γ z (F.sat γ) s) :
    Prefix (A := .base .loc) (F.wk.and Assn.fresh) γ z a False s (run false fresh) := by
  cases σ <;> first | exact HeapTest.new h | exact Locks.new h

end SSA.HeapTest.Depth
