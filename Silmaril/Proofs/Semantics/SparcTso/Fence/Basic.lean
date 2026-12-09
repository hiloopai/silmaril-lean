module

public import Silmaril.Semantics.SparcTso.Fence.Defs
public import Silmaril.Proofs.Semantics.SparcTso.Laws.Basic

/-!
# SPARC TSO fences: proofs
-/

@[expose] public section

namespace Silmaril.Proofs.Semantics.SparcTso.Fence

open Silmaril.Semantics Silmaril.Semantics.SparcTso Silmaril.Semantics.Pomset
open Silmaril.Proofs.Semantics.SparcTso.Laws

universe v w

variable {Loc : Type v} {Val : Type w} [DecidableEq Loc]

theorem ofCmd_pb : ∀ c : Cmd Loc Val, (FCmd.ofCmd c).pb = c.pb
  | .skip => rfl
  | .assign _ _ => rfl
  | .seq c₁ c₂ => by
      funext L; simp only [FCmd.ofCmd, FCmd.pb, Cmd.pb, ofCmd_pb c₁, ofCmd_pb c₂]
  | .par c₁ c₂ => by
      funext L; simp only [FCmd.ofCmd, FCmd.pb, Cmd.pb, ofCmd_pb c₁, ofCmd_pb c₂]
  | .ite b c₁ c₂ => by
      funext L; simp only [FCmd.ofCmd, FCmd.pb, Cmd.pb, ofCmd_pb c₁, ofCmd_pb c₂]
  | .whileDo b c => by
      funext L; simp only [FCmd.ofCmd, FCmd.pb, Cmd.pb, ofCmd_pb c]

theorem ofCmd_pt (c : Cmd Loc Val) : (FCmd.ofCmd c).pt = c.pt := by
  funext L; simp only [FCmd.pt, Cmd.pt, ofCmd_pb c]

/-- `[] ; X ; [] ≅ X` and friends for the fence pomset. -/
noncomputable def fenceIso (A B : Buf Loc Val) :
    Iso (seq (seq (Buf.pomset A) (seq (Buf.pomset B) (single .skip))) (Buf.pomset []))
      (seq (Buf.pomset (A ++ B)) (single .skip)) :=
  (seqBufNil _).symm.trans ((seqAssoc _ _ _).symm.trans (seqCongr (seqBufPomset A B) (Iso.refl _)))

theorem pt_fence (L : Buf Loc Val) : SetEquiv ((FCmd.fence : FCmd Loc Val).pt L) (fencePt L) := by
  constructor
  · rintro ⟨P, L'⟩ h
    obtain ⟨A, B, Q, L₃, L₄, rfl, hQ, hL₃, rfl⟩ := mem_flushAroundCmd.mp h
    simp only [FCmd.pb, fencePt, Set.mem_singleton_iff, Prod.mk.injEq] at hQ
    obtain ⟨rfl, rfl⟩ := hQ
    obtain ⟨rfl, rfl⟩ := List.append_eq_nil_iff.mp hL₃.symm
    exact ⟨_, rfl, ⟨fenceIso A B⟩, rfl⟩
  · rintro _ rfl
    refine ⟨_, mem_flushAroundCmd.mpr ⟨[], L, _, [], [], rfl, rfl, rfl, rfl⟩, ⟨?_⟩, rfl⟩
    exact (fenceIso [] L).symm

theorem pt_fence_buf {L : Buf Loc Val} {q : TPomset Loc Val × Buf Loc Val}
    (h : q ∈ (FCmd.fence : FCmd Loc Val).pt L) : q.2 = [] := by
  obtain ⟨P, L'⟩ := q
  obtain ⟨A, B, Q, L₃, L₄, -, hQ, hL₃, -⟩ := mem_flushAroundCmd.mp h
  simp only [FCmd.pb, fencePt, Set.mem_singleton_iff, Prod.mk.injEq] at hQ
  obtain ⟨-, rfl⟩ := hQ
  exact (List.append_eq_nil_iff.mp hL₃.symm).2

/-- After `c; fence` the buffer is empty. -/
theorem pt_seq_fence_buf (c : FCmd Loc Val) {L : Buf Loc Val} {q : TPomset Loc Val × Buf Loc Val}
    (h : q ∈ (FCmd.seq c .fence).pt L) : q.2 = [] := by
  obtain ⟨P, L'⟩ := q
  obtain ⟨A, B, Q, L₃, L₄, -, ⟨_, a, _, b, -, hF, he⟩, hL₃, -⟩ := mem_flushAroundCmd.mp h
  simp only [Prod.mk.injEq] at he
  obtain ⟨-, rfl⟩ := he
  have := pt_fence_buf hF
  simp only at this
  subst this
  exact (List.append_eq_nil_iff.mp hL₃.symm).2

/-- Without the fence, `x := v; skip` may end with `x := v` still buffered. -/
theorem assign_skip_buffered (x : Loc) (v : Val) :
    ∃ P, (P, [(x, v)]) ∈ (FCmd.seq (.assign x (.val v)) .skip : FCmd Loc Val).pt [] := by
  obtain ⟨P₁, h₁⟩ : ∃ P₁, (P₁, [(x, v)]) ∈ (FCmd.assign x (.val v) : FCmd Loc Val).pt [] :=
    ⟨_, mem_flushAroundCmd.mpr ⟨[], [], _, [(x, v)], [], rfl,
      ⟨_, v, [], mem_flushAround.mpr ⟨[], [], _, [], [], rfl, rfl, rfl, rfl⟩, rfl⟩, rfl, rfl⟩⟩
  obtain ⟨P₂, h₂⟩ : ∃ P₂, (P₂, [(x, v)]) ∈ (FCmd.skip : FCmd Loc Val).pt [(x, v)] :=
    ⟨_, mem_flushAroundCmd.mpr ⟨[], [(x, v)], _, [(x, v)], [], rfl, rfl, rfl, rfl⟩⟩
  exact ⟨_, mem_flushAroundCmd.mpr ⟨[], [], _, [(x, v)], [], rfl,
    ⟨P₁, [(x, v)], P₂, [(x, v)], h₁, h₂, rfl⟩, rfl, rfl⟩⟩

end Silmaril.Proofs.Semantics.SparcTso.Fence
