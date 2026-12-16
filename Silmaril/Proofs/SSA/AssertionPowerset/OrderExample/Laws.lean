module

public import Silmaril.SSA.AssertionPowerset.OrderExample.Defs

public section

namespace Silmaril.SSA.AssertionPowerset.OrderExample.Proofs

open _root_.SSA SSA.SepAlg

theorem valid : spec.Valid := by
  intro f a e
  exact triple_mono (triple_ret ((contract f).post e) 0) (fun _ h => ⟨h, Or.inr (Or.inl rfl)⟩)
    (fun _ => le_rfl)

theorem independent (f g : Bool) (a b : PUnit) :
    Commutes Set.univ (spec.impl.eop f a) (spec.impl.eop g b) := by
  intro Z k h _ r w _
  change seq (ret 0) (fun x => seq (ret 0) (k x)) w =
    seq (ret 0) (fun y => seq (ret 0) (fun x => k x y)) w
  simp only [ret_seq]

private theorem test (f : Bool) (Q : Post State Nat) (h : State) :
    h ∈ (contract f).req Q ↔ ∃ e, ∀ x, permits f e x → h ∈ Q x := by
  constructor
  · rintro ⟨e, F, ⟨_, b, rfl, hb, j⟩, q⟩
    exact ⟨e, fun x p => q x ⟨emp, b, ⟨rfl, p⟩, hb, j⟩⟩
  · rintro ⟨e, q⟩
    refine ⟨e, {h}, ⟨_, _, rfl, rfl, join_comm (join_emp h)⟩, ?_⟩
    rintro x w ⟨_, z, ⟨rfl, hp⟩, hz, j⟩
    change z = h at hz
    subst z
    rw [join_func j (join_comm (join_emp h))]
    exact q x hp

theorem exchange_typing_fails : spec.Typed fg pre post ∧ ¬ spec.Typed gf pre post := by
  constructor
  · intro γ x
    apply Spec.der_iff.mpr
    rintro h ⟨_, _, rfl, rfl, j⟩
    have hh := join_func j (join_emp emp)
    change h ∈ (contract false).req (fun a => (contract true).req (fun b =>
      post γ (spec.interp.interpP (Γ := [.base (), .base ()]) (.pair (.var (.s .z)) (.var .z)) ((γ, a), b))))
    simp only [Interp.interpP, Interp.var]
    refine (test ..).mpr ⟨0, fun a _ => (test ..).mpr ⟨a, fun b p => ?_⟩⟩
    exact ⟨hh, p.resolve_left Bool.noConfusion⟩
  · intro d
    have h := Spec.der_need (d PUnit.unit PUnit.unit)
      (show emp ∈ pre .unit .unit from ⟨emp, emp, rfl, rfl, join_emp emp⟩)
    change emp ∈ (contract true).req (fun b => (contract false).req (fun a =>
      post .unit (spec.interp.interpP (Γ := [.base (), .base ()]) (.pair (.var .z) (.var (.s .z))) ((PUnit.unit, b), a)))) at h
    simp only [Interp.interpP, Interp.var] at h
    obtain ⟨e, he⟩ := (test ..).mp h
    obtain ⟨_, hg⟩ := (test ..).mp (he (e + 1) (.inr (.inr rfl)))
    have bad := (hg (e + 1) (.inl rfl)).2
    change e + 1 = 0 ∨ e + 1 = e + 1 + 1 at bad
    omega

theorem both_return (γ : spec.Env []) :
    spec.run fg γ .unit = ret (0, 0) ∧ spec.run gf γ .unit = ret (0, 0) := by
  constructor
  · change seq (ret 0) (fun a => seq (ret 0) (fun b =>
      ret (spec.interp.interpP (Γ := [.base (), .base ()]) (.pair (.var (.s .z)) (.var .z)) ((γ, a), b)))) = _
    simp only [ret_seq, Interp.interpP, Interp.var]
    rfl
  · change seq (ret 0) (fun b => seq (ret 0) (fun a =>
      ret (spec.interp.interpP (Γ := [.base (), .base ()]) (.pair (.var .z) (.var (.s .z))) ((γ, b), a)))) = _
    simp only [ret_seq, Interp.interpP, Interp.var]
    rfl

end Silmaril.SSA.AssertionPowerset.OrderExample.Proofs
