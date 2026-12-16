module

public import Silmaril.SSA.Krishnaswami.Seg.NamesMonad.Thms
public import Silmaril.SSA.Krishnaswami.Run.Compose.Thms

/-!
# Restriction with partiality

New proofs for Neel Krishnaswami, *ssa-v2*, `notes/heap-monad.md` §§3–5.
The binder and its equality are the original `SSA.Nom.Res`.
-/

@[expose] public section

namespace Silmaril.SSA.HeapLocal

open _root_.SSA _root_.SSA.Nom

/-- A restricted result or no result. The local total monad excludes the latter. -/
abbrev Out (𝔸 X : Type*) [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] :=
  Res 𝔸 X ⊕ Seg.Pt.{0}

namespace Out

variable {𝔸 X Y : Type*} [DecidableEq 𝔸] [Infinite 𝔸] [Nominal 𝔸 X] [Nominal 𝔸 Y]

def ok (B : Finset 𝔸) (x : X) : Out 𝔸 X := .inl (Res.mk B x)

def fail : Out 𝔸 X := .inr .pt

def hide (B : Finset 𝔸) : Out 𝔸 X → Out 𝔸 X
  | .inl o => .inl (Res.nu B o)
  | .inr _ => fail

/-- Choose a representative outside a proposed support of the continuation. -/
noncomputable def atSupport (s : Finset 𝔸) (o : Res 𝔸 X) (f : X → Out 𝔸 Y) : Out 𝔸 Y :=
  let h := o.exists_rep_disjoint s
  hide h.choose (f h.choose_spec.choose)

/-- Strict bind. Its laws concern finitely supported continuations. -/
noncomputable def bind (o : Out 𝔸 X) (f : X → Out 𝔸 Y) : Out 𝔸 Y :=
  open Classical in
  match o with
  | .inl r => if h : FsFun 𝔸 f then atSupport h.choose r f else fail
  | .inr _ => fail

@[simp] theorem hide_ok (B C : Finset 𝔸) (x : X) : hide B (ok C x) = ok (B ∪ C) x := rfl
@[simp] theorem hide_fail (B : Finset 𝔸) : hide B (fail : Out 𝔸 X) = fail := rfl
@[simp] theorem fail_bind (f : X → Out 𝔸 Y) : bind fail f = fail := rfl
@[simp] theorem smul_fail (π : FinPerm 𝔸) : π • (fail : Out 𝔸 X) = fail := rfl

@[simp] theorem smul_ok (π : FinPerm 𝔸) (B : Finset 𝔸) (x : X) :
    π • ok B x = ok (B.map π.toEmbedding) (π • x) := rfl

theorem fresh (o : Out 𝔸 X) (s : Finset 𝔸) :
    o = fail ∨ ∃ B x, o = ok B x ∧ Disjoint B s := by
  rcases o with o | ⟨⟩
  · obtain ⟨B, x, rfl, hb⟩ := o.exists_rep_disjoint s; exact Or.inr ⟨B, x, rfl, hb⟩
  · exact Or.inl rfl

@[simp] theorem hide_empty (o : Out 𝔸 X) : hide ∅ o = o := by
  rcases fresh o ∅ with rfl | ⟨B, x, rfl, _⟩ <;> simp

theorem hide_union (B C : Finset 𝔸) (o : Out 𝔸 X) : hide (B ∪ C) o = hide B (hide C o) := by
  rcases fresh o ∅ with rfl | ⟨D, x, rfl, _⟩ <;> simp [Finset.union_assoc]

theorem smul_hide (π : FinPerm 𝔸) (B : Finset 𝔸) (o : Out 𝔸 X) :
    π • hide B o = hide (B.map π.toEmbedding) (π • o) := by
  rcases fresh o ∅ with rfl | ⟨C, x, rfl, _⟩ <;> simp [Finset.map_union]

end Out
end Silmaril.SSA.HeapLocal
