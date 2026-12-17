module

public import Silmaril.Proofs.SSA.RestrictiveExits.HavocDepth.Evaluation
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Fix
public import Silmaril.Proofs.SSA.RestrictiveExits.Partial.Prefix

/-! The same typing and feedback arguments work in two kinds of frame.
The stopped test fixes a full box. A live test can change the tokens in
the box, provided the reserve still backs them and the caller keeps its frame. -/

@[expose] public section

namespace SSA.HeapTest.Depth

open Ref SSA.Std Nom SepAlg
open scoped ProdAlg
variable {𝔸 : Type} [DecidableEq 𝔸] [Infinite 𝔸] {Γ : Ctx sig} {l k : sig.LTy} {σ : Schedule}

abbrev Frame (𝔸 : Type) [DecidableEq 𝔸] [Infinite 𝔸] : Schedule → Type
  | .stopped => Box 𝔸
  | .live _ => Owned 𝔸

def Start (γ : (model 𝔸).env Γ) (z : Frame 𝔸 σ) (P : Set (Owned 𝔸)) (s : State 𝔸) : Prop :=
  match σ, z with
  | .stopped, u => Here γ u P s
  | .live _, v => Locks.At γ v P s

def arrive (L : LTyR (thr 𝔸).parts Γ l) (γ : (model 𝔸).env Γ) (z : Frame 𝔸 σ) (e : (model 𝔸).lab l) (s : State 𝔸) :=
  s.1.Knows e ∧ Start γ z (L.at γ e) s

def Framed (F : CAssn (thr 𝔸) Γ) (γ : (model 𝔸).env Γ) (z z' : Frame 𝔸 σ) : Prop :=
  match σ, z, z' with
  | .stopped, u, u' => HeapTest.Framed F γ u u'
  | .live _, v, v' => Locks.Framed F γ v v'

variable {γ : (model 𝔸).env Γ} {z : Frame 𝔸 σ} {s t : State 𝔸} {A : sig.Ty}
  {P Q : Set (Owned 𝔸)} {L N : LTyR (thr 𝔸).parts Γ l} {K : LTyR (thr 𝔸).parts Γ k}
  {x : (model 𝔸).lab l} {F : CAssn (thr 𝔸) Γ}

theorem Start.box (h : Start γ z P s) : ∃ u, Here γ u P s := by
  cases σ
  · exact ⟨z, h⟩
  · exact ⟨h.choose, h.choose_spec.2⟩

theorem Start.up (h : Start γ z P s) (i : Above s t) : Start γ z P t := by
  cases σ <;> first | exact Here.up h i | exact Locks.At.up h i

theorem Start.map (h : Start γ z P s) (i : P ⊆ Q) : Start γ z Q s := by
  cases σ <;> first | exact Here.map h i | exact Locks.At.map h i

theorem Start.push (h : Start γ z P s) {x : (model 𝔸).ty A} (i : s.1.Knows x) :
    Start (Γ := A :: Γ) (γ, x) z P s := by
  cases σ <;> first | exact Here.push h i | exact Locks.At.push h i

theorem Start.ex {P : CAssn (thr 𝔸) (A :: Γ)} (h : Start γ z (P.ex.sat γ) s) :
    ∃ x, Start (Γ := A :: Γ) (γ, x) z (P.sat (γ, x)) s := by
  cases σ <;> first | exact Here.ex h | exact Locks.At.ex h

theorem Start.or (h : Start γ z (P ∪ Q) s) : Start γ z P s ∨ Start γ z Q s := by
  cases σ <;> first | exact Here.or h | exact Locks.At.or h

theorem Start.bot (h : Start γ z ∅ s) : False := h.box.choose_spec.bot

theorem arrive.ex {M : LTyR (thr 𝔸).parts (A :: Γ) l} (h : arrive M.ex γ z x s) :
    ∃ i, arrive M (γ, i) z x s := by
  cases σ <;> first | exact HeapTest.arrive.ex h | exact Locks.arrive.ex h

theorem arrive.up (p : arrive L γ z x s) (h : Above s t) : arrive L γ z x t :=
  ⟨p.1.trans h.1, p.2.up h⟩

theorem arrive.pop {x : (model 𝔸).ty A} {y} (h : arrive L.wk (γ, x) z y s) : arrive L γ z y s := by
  cases σ <;> first | exact HeapTest.arrive.pop h | exact Locks.arrive.pop h

theorem arrive_prod : arrive (.prod L K) γ z = Sum.elim (arrive L γ z) (arrive K γ z) := by
  cases σ <;> first | exact HeapTest.arrive_prod | exact Locks.arrive_prod

theorem arrive.cast (h : arrive L γ z x s) (i : L.set Fx.none = N.set Fx.none) : arrive N γ z x s := by
  unfold arrive at *
  rwa [← LTyR.at_eq_of_set_eq i]

theorem arrive.sub (h : arrive L γ z x s) (i : SubD N L) : arrive N γ z x s :=
  ⟨h.1, h.2.map (i.sound.1 γ x)⟩

theorem Start.unframe (h : Start γ z (star P (F.sat γ)) s) :
    ∃ z', Framed F γ z z' ∧ Start γ z' P s := by
  cases σ <;> first | exact Here.unframe h | exact Locks.At.unframe h

theorem Framed.restore {z'} (i : Framed F γ z z') (h : arrive L γ z' x s) :
    arrive (L.star F) γ z x s := by
  cases σ <;> first | exact HeapTest.Framed.restore i h | exact Locks.Framed.restore i h

theorem arrive.unframe (h : arrive (L.star F) γ z x s) :
    ∃ z', Framed F γ z z' ∧ arrive L γ z' x s := by
  cases σ <;> first | exact HeapTest.arrive.unframe h | exact Locks.arrive.unframe h

variable {M : LTyR (thr 𝔸).parts (A :: Γ) l} {ρ : (thr 𝔸).parts.ty A → (thr 𝔸).parts.ty A → Prop}
  {eqv : ∀ (π : FinPerm 𝔸) i j, ρ i j → ρ (π • i) (π • j)} {n : (model 𝔸).ty A}

theorem arrive.lower (h : arrive (M.lower ρ eqv) (γ, n) z x s) :
    ∃ i, ρ i n ∧ arrive M (γ, i) z x s := by
  cases σ <;> first | exact HeapTest.arrive.lower h | exact Locks.arrive.lower h

theorem arrive.pack (h : arrive M (γ, n) z x s) : arrive M.ex γ z x s := by
  cases σ <;> first | exact HeapTest.arrive.pack h | exact Locks.arrive.pack h

end SSA.HeapTest.Depth
