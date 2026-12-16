module

public import Silmaril.Proofs.SSA.RegionExchange.Induction

@[expose] public section

namespace Silmaril.SSA.RegionExchange.Proofs

open _root_.SSA AssertionPowerset AssertionPowerset.Spec SSA.SepAlg
universe u
variable {H : Type u} [SepAlg H] {S : Sig} {C : Spec H S} {G : C.Schemas}
    {Γ Δ : Ctx S} {L M N : S.LTy} {P : S.CTy} {A B : S.Ty}
    {γ : C.Env Γ} {x : C.Arg P} {U V : Set H}
    {Q : Post H (C.Exit L)} {K : Post H (C.Exit M)}

theorem env_swap (γ : C.Env Γ) (a : C.Exit (.arr A)) (b : C.Exit (.arr B)) :
    C.interp.ren (Ren.swap (A := A) (B := B)) ((γ, b), a) = ((γ, a), b) := by
  change (((C.interp.ren (Ren.wk.comp Ren.wk : Ren Γ (A :: B :: Γ)) ((γ, b), a)), a), b) = _
  rw [Interp.ren_wk_wk]
  rfl

variable {r : Reg S Γ (.arr A)} {s : Reg S Γ (.arr B)} {k : Reg S (B :: A :: Γ) L}

theorem at_first (r : Reg S Γ (.arr A)) (s : Reg S Γ (.arr B))
    (k : Reg S (B :: A :: Γ) L) (γ : C.Env Γ) :
    atC (first r s k) γ .unit =
      bind (atC r γ .unit) (fun a => bind (atC s γ .unit) (fun b => atC k ((γ, a), b) .unit)) := by
  simp only [first, at_slet, at_lambda, at_wk]

theorem exchange_at {F : Set H} {J : Post H (C.Exit (.arr A))} {D : Post H (C.Exit (.arr B))}
    (ind : ∀ f ∈ uses r, ∀ g ∈ uses s, Primitive C G f g)
    (dr : C.Der true r γ .unit U J) (ds : C.Der true s γ .unit V D)
    (dk : ∀ a b, C.Der true k ((γ, a), b) .unit (star (star (J a) (D b)) F) Q) :
    C.EqDer G false true ⟨first r s k, γ, .unit⟩ ⟨second r s k, γ, .unit⟩
      (star (star U V) F) Q := by
  apply eq_cls.mp
  change E G (atC (first r s k) γ .unit) (atC (second r s k) γ .unit) _ _
  rw [second, at_first, at_first, star_assoc]
  have swap (b : C.Exit (.arr B)) (a : C.Exit (.arr A)) :
      atC (C := C) (k.ren Ren.swap) ((γ, b), a) .unit = atC (C := C) k ((γ, a), b) .unit :=
    congrFun (at_rename _ (env_swap γ a b) k) .unit
  simp only [swap]
  have h := move_both (remove_frame dr) (frame_free (remove_frame ds) F) ind
  have w := (binary (.lam k) γ).swap
  simp only [at_lam] at w
  exact h.eqn _ w (fun b a => by rw [← star_assoc]; exact typed_cls.mpr (remove_frame (dk a b)))

end Silmaril.SSA.RegionExchange.Proofs
