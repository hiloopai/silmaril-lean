module

public import Silmaril.SSA.Krishnaswami.Thread.PoolLoopCong2.Defs
import Silmaril.Proofs.SSA.Krishnaswami.Thread.PoolLoopCong2

/- Neel Krishnaswami · ssa-v2 · lean/SSA/Thread/PoolLoopCong2.lean
   See NOTICES/KrishnaswamiSSA for attribution and source revision. -/

@[expose] public section

universe u

namespace SSA

open Nom SepAlg

open scoped Pointwise ProdAlg

namespace Sys

variable {St : Type*}

namespace Agree

variable {U V : Sys St} {Tk : St → Prop}

/-- A finite run of `U` is a run of `V`, or it comes to a state in `Tk` by a run of both. -/
theorem reach (h : Agree U V Tk) {u u' : St} (hr : U.Reach u u') :
    V.Reach u u' ∨ ∃ w, U.Reach u w ∧ V.Reach u w ∧ Tk w ∧ U.Reach w u' :=
  proof_reach h hr

/-- A finite run of steps of `U` is one of `V`, or it comes to a state in `Tk` by steps of both. -/
theorem sreach (h : Agree U V Tk) {u u' : St} (hr : U.SReach u u') :
    V.SReach u u' ∨ ∃ w, U.SReach u w ∧ V.SReach u w ∧ Tk w ∧ U.SReach w u' :=
  proof_sreach h hr

/-- An infinite run of `U` is one of `V`, or both come to a state in `Tk` from which `U` has an
infinite run. -/
theorem inf (h : Agree U V Tk) {u : St} (hi : U.Inf u) :
    V.Inf u ∨ ∃ w, U.Reach u w ∧ V.Reach u w ∧ Tk w ∧ U.Inf w :=
  proof_inf h hi

/-- A divergence of `U` is one of `V`, or both come by steps to a state in `Tk` from which `U`
diverges. -/
theorem div (h : Agree U V Tk) {u : St} (hd : U.Div u) :
    V.Div u ∨ ∃ w, U.SReach u w ∧ V.SReach u w ∧ Tk w ∧ U.Div w :=
  proof_div h hd

end Agree

end Sys

namespace Pool

variable {𝔸 : Type u} [DecidableEq 𝔸] [Infinite 𝔸] {S : ActSig.{u}} {W : Type u}
  [NomSepAlg 𝔸 W] {Fml : Type u} [Nominal 𝔸 Fml] {sem : Fml → Set (Part 𝔸 W Fml)}
  {A Y : Type u}

variable [∀ k, Nominal 𝔸 (S.Arg k)] [∀ k, Nominal 𝔸 (S.Ret k)] [Nominal 𝔸 A] [Nominal 𝔸 Y]
  {M : Machine 𝔸 S W}

section Gate

variable {E₀ : Env 𝔸 W Fml (Y ⊕ A)}

/-- **`E₀.gate ok` has names**, if `E₀` has, and the permutations that fix them keep `ok`. -/
theorem Env.Named.gate [MulAction (FinPerm 𝔸) E₀.Q] {G : Finset 𝔸} {ok : E₀.Q → Prop}
    (hN : E₀.Named G) (hok : ∀ π : FinPerm 𝔸, (∀ a ∈ G, π a = a) → ∀ q, ok q → ok (π • q)) :
    (E₀.gate ok).Named G :=
  Env.Named.proof_gate hN hok

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- The runs beside `E₀.gate ok` are runs beside `E₀`. -/
theorem gate_sim (ok : E₀.Q → Prop) :
    Sys.Sim (sys M sem (E₀.gate ok)) (sys M sem E₀) (fun v u => u = (v.1, v.2.1, v.2.2.1)) :=
  proof_gate_sim ok

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- The runs beside `E₀` are runs beside `E₀.gate ok`, from a state whose flag is set. -/
theorem gate_open (ok : E₀.Q → Prop) :
    Sys.Sim (sys M sem E₀) (sys M sem (E₀.gate ok))
      (fun u v => v = (u.1, u.2.1, (u.2.2, true))) :=
  proof_gate_open ok

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- The runs beside `E₀` of the pools in `I`, which the steps and the moves keep and which have no
result on the right in the outbox, are runs beside `E₀.gate ok`, from any flag. -/
theorem gate_of_inv (ok : E₀.Q → Prop)
    {I : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × E₀.Q → Prop}
    (hstep : ∀ u u', I u → (sys M sem E₀).step u u' → I u')
    (hmove : ∀ u acc u', I u → (sys M sem E₀).move u acc u' → I u')
    (hout : ∀ u, I u → ∀ s a r, u.2.1.out.val s ≠ some (Sum.inr a, r)) :
    Sys.Sim (sys M sem E₀) (sys M sem (E₀.gate ok))
      (fun u v => I u ∧ ∃ b, v = (u.1, u.2.1, (u.2.2, b))) :=
  proof_gate_of_inv ok hstep hmove hout

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- A move sets the flag if it is marked. -/
theorem gate_move_flag {ok : E₀.Q → Prop} {acc : Bool}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).move u acc u') : u'.2.2.2 = (u.2.2.2 || acc) :=
  proof_gate_move_flag h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- A step keeps the flag. -/
theorem gate_step_flag {ok : E₀.Q → Prop}
    {u u' : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).step u u') : u'.2.2.2 = u.2.2.2 :=
  proof_gate_step_flag h

omit [(k : S.Kind) → Nominal 𝔸 (S.Arg k)] [Nominal 𝔸 A] [Nominal 𝔸 Y] in
/-- **A run that sets the flag has a marked move.** -/
theorem gate_marked {ok : E₀.Q → Prop}
    {u w : Finset 𝔸 × Cfg 𝔸 S W Fml (Y ⊕ A) × (E₀.gate ok).Q}
    (h : (sys M sem (E₀.gate ok)).Reach u w) (hu : u.2.2.2 = false) (hw : w.2.2.2 = true) :
    ∃ v₁ v₂, (sys M sem E₀).Reach (u.1, u.2.1, u.2.2.1) v₁ ∧ (sys M sem E₀).move v₁ true v₂ ∧
      (sys M sem E₀).Reach v₂ (w.1, w.2.1, w.2.2.1) :=
  proof_gate_marked h hu hw

end Gate

end Pool

end SSA
