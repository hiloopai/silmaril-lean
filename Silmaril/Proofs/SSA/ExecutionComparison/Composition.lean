module

public import Silmaril.SSA.ExecutionComparison.Defs

public section

namespace SSA.ExecutionComparison.Proofs

universe u

open Nom Machine SepAlg
open scoped Pointwise

variable {𝔸 : Type*} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [NomSepAlg 𝔸 W]
  {M : Machine 𝔸 S W} {X Y : Type u} [Nominal 𝔸 X] [Nominal 𝔸 Y]

variable {c : Tree S.R X} {w : W} {Q : Set (Option (Res 𝔸 (X × W)))}

theorem fault_iff : M.out c w = none ↔ M.Faults c w := by simp [Machine.out]

theorem members (e : M.out c w = some Q) :
    (none ∈ Q ↔ M.Diverges c w) ∧ (∀ o, some o ∈ Q ↔ M.ExitsTo c w o) := by
  unfold Machine.out at e
  split at e
  · contradiction
  cases Option.some.inj e
  simp [ExitsTo, eq_comm]

variable {d : X → Tree S.R Y} {C D : Finset 𝔸} (he : M.Equivariant)
  (hc : Supports (↑C : Set 𝔸) c) (hd : FunSupports (↑D : Set 𝔸) d)

include he hc hd in
theorem halts_bind {P : S.Act → W → Prop}
    (hp : ∀ (π : FinPerm 𝔸) a w, P a w → P (π • a) (π • w)) :
    M.Halts P (c.bind d) w ↔ M.Halts P c w ∨
      ∃ B x v, M.ExitsTo c w (Res.mk B (x, v)) ∧ Disjoint B D ∧ M.Halts P (d x) v := by
  constructor
  · intro h
    rcases h.of_bind he hp hc D with f | ⟨B, x, v, e, b, j⟩
    · exact .inl f
    · exact .inr ⟨B, x, v, ⟨_,_,_,e,rfl⟩, b, j⟩
  · rintro (h | ⟨_,_,_,e,b,h⟩)
    · exact h.bind_left he hp hd
    · exact e.halts_bind he hp hd b h

include he hc hd in
theorem out_bind (hi : M.NoInvent) :
    M.out (c.bind d) w = seqOut D (M.out c w) (fun x v => M.out (d x) v) := by
  classical
  have hf := halts_bind (w := w) he hc hd he.fault
  cases eq : M.out c w with
  | none => exact fault_iff.mpr (hf.mpr (.inl (fault_iff.mp eq)))
  | some Q =>
    obtain ⟨dv, ex⟩ := members eq
    simp only [seqOut, Option.bind_some]
    split
    · rename_i h
      obtain ⟨B, x, v, a, b, f⟩ := h
      exact fault_iff.mpr (hf.mpr (.inr ⟨B, x, v, (ex _).mp a, b, fault_iff.mp f⟩))
    · rename_i h
      have ok {B x v} (a : M.ExitsTo c w (Res.mk B (x,v))) (b : Disjoint B D) :
          ∃ R, M.out (d x) v = some R := by
        cases f : M.out (d x) v with
        | none => exact (h ⟨B,x,v,(ex _).mpr a,b,f⟩).elim
        | some R => exact ⟨R,rfl⟩
      cases ep : M.out (c.bind d) w with
      | none =>
        rcases hf.mp (fault_iff.mp ep) with f | ⟨B,x,v,a,b,f⟩
        · cases eq.symm.trans (fault_iff.mpr f)
        · exact (h ⟨B,x,v,(ex _).mpr a,b,fault_iff.mpr f⟩).elim
      | some T =>
        obtain ⟨dv', ex'⟩ := members ep
        congr 1
        ext o
        constructor
        · intro ho
          cases o with
          | none =>
            rcases (dv'.mp ho).of_bind he hc D with f | ⟨B,x,v,a,b,j⟩
            · exact .inl ⟨dv.mpr f,rfl⟩
            have e : M.ExitsTo c w (Res.mk B (x,v)) := ⟨_,_,_,a,rfl⟩
            obtain ⟨R,f⟩ := ok e b
            exact .inr ⟨B,x,v,R,none,(ex _).mpr e,b,f,(members f).1.mpr j,rfl⟩
          | some t =>
            obtain ⟨_,_,_,a,rfl⟩ := (ex' t).mp ho
            obtain ⟨B,x,v,F,y,u,e,j,b,k⟩ := a.of_bind he hc D
            have h₁ : M.ExitsTo c w (Res.mk B (x,v)) := ⟨_,_,_,e,rfl⟩
            have h₂ : M.ExitsTo (d x) v (Res.mk F (y,u)) := ⟨_,_,_,j,rfl⟩
            have b' := b.mono_left Finset.subset_union_left
            obtain ⟨R,f⟩ := ok h₁ b'
            exact .inr ⟨B,x,v,R,some _,(ex _).mpr h₁,b',f,((members f).2 _).mpr h₂,congrArg some k⟩
        · rintro (⟨p,rfl⟩ | ⟨B,x,v,R,r,a,b,f,j,rfl⟩)
          · exact dv'.mpr ((dv.mp p).bind_left he hd)
          have e := (ex _).mp a
          cases r with
          | none => exact dv'.mpr (e.diverges_bind he hd b ((members f).1.mp j))
          | some t => exact (ex' _).mpr (e.bind he hi hd b (((members f).2 _).mp j))

end SSA.ExecutionComparison.Proofs
