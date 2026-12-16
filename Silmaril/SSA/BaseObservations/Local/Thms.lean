module

public import Silmaril.SSA.BaseObservations.Local.Defs
public import Silmaril.SSA.Krishnaswami.Std.Specs.Thms
import Silmaril.Proofs.SSA.BaseObservations.Local

/-! Silmaril proofs for Neel Krishnaswami's λ_lab with assertions.
See NOTICES/KrishnaswamiSSA. -/

public section

namespace SSA.BaseObservations.Local

open Nom SepAlg Ref LocalOutcomes Silmaril.SSA.HeapLocal
open scoped Pointwise

variable {A X : Type} [DecidableEq A] [Infinite A] [Nominal A X] {h : Heap A}
  {S : ActSig} [∀ k, Nominal A (S.Arg k)] [∀ k, Nominal A (S.Ret k)]
  {M : Machine A S (Heap A)} {c : Tree S.R X}

/-- A restricted exit is allowed by the total heap monad exactly when it fits every possible frame. -/
theorem outcome_iff (o : Res A (X × Heap A)) :
    Outcome false (result A X) h (.inl o) ↔
      ∀ g w, Join h g w → Fits {some o} g :=
  Proofs.outcome_iff o

/-- M12 with one successful outcome at the input is equivalent to
representation by a unique total heap computation. -/
theorem represents_iff :
    (∃! a : T false (result A X), Represents M c h a) ↔
      Framed M c h ∧ ∃ o, M.out c h = some {some o} :=
  Proofs.represents_iff

/-- Theory §6.4 for typed regions on standard finite heaps. The realiser can
depend on the environment and owned input. It works in every frame. -/
theorem typed {G : Sig} {I : Model A G (Heap A)} {Sg : Specs I} {𝓔 : EffAlg I}
    (he : I.mach.Equivariant) (hi : I.mach.NoInvent)
    (hs : ∀ f, (Sg.sp f).Valid (Sg.fresh f))
    (ha : ∀ {Δ : Ctx G} {z : G.LTy} (L : LTyR I Δ z) (r s : RTm I Δ z .reg) (P : Assn I Δ),
      Sg.ax L r s P → EqReg L r s P)
    (h9 : I9 Sg) {Γ : Ctx G} {l : G.LTy} {L : LTyR I Γ l}
    {r : RTm I Γ l .reg} {P : Assn I Γ} {ε : 𝓔.E Γ}
    (hr : Der Sg 𝓔 (.reg .tot L r P ε)) (hn : 𝓔.pred .nb ε) (hd : 𝓔.pred .det ε)
    (γ : I.env Γ) (hh : h ∈ P.sat γ) :
    ∃! a : T false (result A (I.lab l)), Represents I.M (r.den γ) h a :=
  Proofs.typed he hi hs ha h9 hr hn hd γ hh

/-- The pinned heap contracts discharge all the machine premises, including I9. -/
theorem standard {𝓔 : EffAlg (Std.model A)} {Γ : Ctx Std.sig} {l : Std.sig.LTy}
    {L : LTyR (Std.model A) Γ l} {r : RTm (Std.model A) Γ l .reg}
    {P : Assn (Std.model A) Γ} {ε : 𝓔.E Γ}
    (hr : Der (Std.specs A) 𝓔 (.reg .tot L r P ε))
    (hn : 𝓔.pred .nb ε) (hd : 𝓔.pred .det ε) (γ : (Std.model A).env Γ) (hh : h ∈ P.sat γ) :
    ∃! a : T false (result A ((Std.model A).lab l)), Represents (Std.model A).M (r.den γ) h a :=
  typed Std.equivariant Std.noInvent Std.specs_valid (fun _ _ _ _ k => k.elim)
    (i9_of_localAct Std.equivariant Heap.w1 Std.specs_valid Std.localAct) hr hn hd γ hh

end SSA.BaseObservations.Local
