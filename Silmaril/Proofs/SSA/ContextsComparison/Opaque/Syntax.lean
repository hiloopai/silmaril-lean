module

public import Silmaril.SSA.ContextsComparison.Opaque.Defs

/-! # Typings and denotations of the two-round context -/

public section

noncomputable section

namespace SSA.ContextsComparison.Opaque.Proofs

open Nom Ref SepAlg
open scoped ProdAlg

variable (Sg : Specs I) (E : CEffAlg threads) (Ax : CAx threads)

theorem typed_on {R : CRule → Prop} (h : R .stoup) :
    CCtxDer Sg E Ax R label (input args) (.reg done loop (input [])) :=
  .conseq (.app (.fixR (.stoup h .part) (.lam Fx.one .hole)) (.inl .unit))
    (fun _ _ h => h)

theorem typed_region (a b : Bool) :
    CDer Sg E Ax (.reg .part label (region a b) (input args) (E.join E.one E.one)) := by
  refine CDer.case .part ?_ ?_
  · exact .conseq .part (.app .part (.snd .part (.stoup .part)) _ (Fx.one_le _))
      (fun _ _ h => h.1)
  · cases b
    · exact .conseq .part (.app .part (.snd .part (.stoup .part)) _ (Fx.one_le _))
        (fun _ _ h => h.1)
    · exact .conseq .part (.app .part (.fst .part (.stoup .part)) _ (Fx.one_le _))
        (fun _ _ _ => trivial)

abbrev Bit := Unit ⊕ Unit
abbrev Result := Unit ⊕ Bit

@[expose] def answer (a b : Bool) : Bit → Result
  | .inl _ => .inr (if a then .inr () else .inl ())
  | .inr _ => if b then .inl () else .inr (.inr ())

theorem den (a b : Bool) (v : Bit) :
    (region a b).den ((), v) = Tree.ret (answer a b v) := by
  cases v <;> cases a <;> cases b <;> simp [region, answer, CTm.den, Model.val, Model.var]

theorem posted (γ : I.env args) (x : Result) (U : Finset ℕ) :
    (x, piece red) ∈ postD label γ (.obs ⊤ U) ∧
    (x, piece blue) ∈ postD label γ (.obs ⊤ U) := by
  rw [label, postD_wk]
  cases x with
  | inl => exact ⟨⟨∅, trivial⟩, ⟨∅, trivial⟩⟩
  | inr => exact ⟨⟨∅, .inl rfl⟩, ⟨{0}, .inr rfl⟩⟩

theorem valid (a b : Bool) : CValidReg label (region a b) (input args) := by
  rintro ⟨u, v⟩ _ (rfl | rfl) D _ _ <;> cases u <;> rw [den]
  · exact Machine.safeD_ret (fun π _ => by rw [Tree.smul_ret]; cases v <;> cases a <;> cases b <;> rfl)
      (posted _ _ _).1
  · exact Machine.safeD_ret (fun π _ => by rw [Tree.smul_ret]; cases v <;> cases a <;> cases b <;> rfl)
      (posted _ _ _).2

private theorem stuck {f : Bit → threads.Tr Result} {v : Bit}
    (h : f v = Tree.ret (.inr v)) : Tree.dagger f v = ⊥ := by
  by_contra hn
  obtain ⟨z, hs, hz, hd⟩ := Tree.dagger_ne_bot hn
  have eq : v = z := by
    clear hn hz hd
    induction hs with
    | refl => rfl
    | step e _ ih =>
      cases Sum.inr.inj (Tree.ret_inj (h.symm.trans e))
      exact ih h
  exact hz v (eq ▸ h)

theorem den_loop (a b : Bool) : (loop.plug (region a b)).den () =
    if a && b then Tree.ret () else ⊥ := by
  let f : Bit → threads.Tr Result := fun v => (region a b).den ((), v)
  change Tree.bind (Tree.dagger f (I.val (.inl .unit : Tm Std.sig .pure [] flag) ())) Tree.ret = _
  simp only [Model.val]
  rw [Tree.bind_ret]
  cases a
  · exact stuck (den false b (.inl ()))
  · rw [Tree.dagger_of_silent_step (c := f) (x₁ := .inr ()) (den true b (.inl ()))]
    cases b
    · exact stuck (den true false (.inr ()))
    · rw [Tree.dagger_fix, show f (.inr ()) = Tree.ret (.inl ()) from den true true (.inr ()),
        Tree.ret_bind]
      rfl

end SSA.ContextsComparison.Opaque.Proofs
