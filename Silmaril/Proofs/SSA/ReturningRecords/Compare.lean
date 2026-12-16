module

public import Silmaril.Proofs.SSA.ReturningRecords.Normalize
public import Silmaril.Proofs.SSA.ReturningRecords.Shapes
public import Silmaril.SSA.RestrictiveExits.Sequential.Thms
public import Silmaril.SSA.HeapTypicality.Blocks.Thms
import Silmaril.SSA.TypedCompleteness.Complete.Thms

/-! Recheck the two loop-free representatives at the requested stoup.
The only comparison of different programs is typed C2 at that stoup. -/

@[expose] public section
namespace SSA.ReturningRecords.Proofs

open Ref SSA.Std Nom RecordSaturation HeapTypicality Conservativity.Sequential
open Silmaril.SSA.AssertionCompleteness (realize)
open Silmaril.SSA.RestrictiveExits.Sequential

variable {N : Type} [DecidableEq N] [Infinite N] {Γ Δ : Ctx sig} {l k : sig.LTy}
  {p : sig.CTy} {r s : Reg sig Γ l} {L : LTyR (model N) Γ l} {P : Assn (model N) Γ}

abbrev D (N : Type) [DecidableEq N] [Infinite N] := Der (specs N) (effects N)

theorem sound {j} (d : D N j) : j.Valid :=
  Der.sound equivariant noInvent Heap.w1 SSA.Std.w2 specs_valid (fun _ _ _ _ h => h.elim) d

theorem embedded (u : LTm sig Γ l p) : embed (model N) u = realize (model N) u := by
  induction u <;> simp only [realize, embed, *]

theorem subst_real (u : LTm sig Γ l p) (σ : Subst Γ Δ) :
    realize (model N) (u.subst σ) = (realize (model N) u).subst σ := by
  rw [← embedded, ← embedded, embed_subst]

theorem ren_real (u : LTm sig Γ l p) (ρ : Ren Γ Δ) :
    realize (model N) (u.ren ρ) = (realize (model N) u).ren ρ := by
  rw [← embedded, ← embedded, embed_ren]

def Agrees (r s : Reg sig Γ l) (P : Assn (model N) Γ) :=
  ∀ γ w, w ∈ P.sat γ →
    (model N).M.out ((realize (model N) r).den γ) w = (model N).M.out ((realize (model N) s).den γ) w

def Decides (N : Type) [DecidableEq N] [Infinite N] (r s : Reg sig Γ l) :=
  ∀ ⦃L P⦄, D N (.reg .part L (realize (model N) r) P Fx.none) →
    D N (.reg .part L (realize (model N) s) P Fx.none) → ReturnsFrom r P → Agrees r s P →
    D N (.eqReg L (realize (model N) r) (realize (model N) s) P)

theorem agree {r s : Reg sig Γ l} (d : D N (.eqReg L (realize (model N) r) (realize (model N) s) P)) :
    Agrees r s P :=
  fun γ w hw => (sound d).2.2 γ w hw _ w (SepAlg.join_emp w)

private theorem step (e : LEqv r s) (h : D N (.reg .part L (realize (model N) r) P Fx.none)) :
    D N (.eqReg L (realize (model N) r) (realize (model N) s) P) ∧
    D N (.reg .part L (realize (model N) s) P Fx.none) := by
  simp only [← embedded] at h ⊢
  exact ⟨lift_heap e (show Typed (specs N) (effects N) .part L r P from ⟨_, h⟩), rewrite_partial e h⟩

private theorem compare (hr : Normalizes r) (hs : Normalizes s)
    (a : D N (.reg .part L (realize (model N) r) P Fx.none))
    (b : D N (.reg .part L (realize (model N) s) P Fx.none)) (e : Agrees r s P) :
    D N (.eqReg L (realize (model N) r) (realize (model N) s) P) := by
  obtain ⟨t, ht, f⟩ := hr
  obtain ⟨u, hu, g⟩ := hs
  obtain ⟨f, a⟩ := step f a
  obtain ⟨g, b⟩ := step g b
  have h := (TypedCompleteness.Complete.bare_iff ht hu a b).mpr (fun γ w hw =>
    (agree f γ w hw).symm.trans ((e γ w hw).trans (agree g γ w hw)))
  exact f.transReg (h.transReg g.symmReg)

theorem canonical (hr : HeapProgram r) (hs : HeapProgram s) {σ : Subst Γ Δ} (c : Canonical N σ) :
    Decides N (r.subst σ) (s.subst σ) := by
  intro K Q a b ret eq
  by_cases h : ∃ γ, (Q.sat γ).Nonempty
  · obtain ⟨γ, h⟩ := h
    obtain ⟨w, hw, B, y, q, run⟩ := ret γ h
    have safe := ((sound a γ).1 w hw _ w (SepAlg.join_emp w)).1
    have transfer := ((Machine.out_eq_iff.mp (eq γ w hw)).2 safe).1 (Res.mk B (y, q))
    obtain ⟨C, z, p, run', _⟩ := transfer.mp ⟨B, y, q, run, rfl⟩
    rw [subst_real, RTm.den_subst] at run run'
    exact compare (normalize hr (c.fits γ) run) (normalize hs (c.fits γ) run') a b eq
  · exact .conseqEq (.botEq _ _) (fun γ w hw => (h ⟨γ, w, hw⟩).elim)

end SSA.ReturningRecords.Proofs
