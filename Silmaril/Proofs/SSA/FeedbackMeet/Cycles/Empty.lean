module

public import Silmaril.SSA.FeedbackMeet.Cycles.Defs

/-! # Discard entries outside the recurrent component

Neel Krishnaswami wrote the *ssa-v2* calculus and proposed binary label meet.
Independent Silmaril proofs. See `NOTICES/KrishnaswamiSSA` and
`docs/ssa/ssa-v2/comparisons/feedback-meet.md`.
-/

public section
namespace SSA.FeedbackMeet.Cycles.Proofs

open Ref BaseRuleRepair
variable {N W : Type} [DecidableEq N] [Infinite N] [NomSepAlg N W] {S : Sig}
    {I : Model N S W} {Γ : Ctx S} {l j k : S.LTy} {Sg : Specs I} {E : EffAlg I}

theorem vacant (γ : I.env Γ) (x : I.lab k) : (empty I Γ k).at γ x = ∅ := by
  induction k with
  | top => exact x.elim
  | arr => rfl
  | prod _ _ a b => cases x <;> first | apply a | apply b

theorem erased (k : S.LTy) : (empty I Γ k).set .none = empty I Γ k := by
  induction k with
  | top | arr => rfl
  | prod _ _ a b => exact congrArg₂ LTyR.prod a b

theorem forget (K : LTyR I Γ k) : SubD K (empty I Γ k) := by
  induction K with
  | top => exact .top
  | arr => exact .arr (fun _ _ h => h.elim) (Fx.le_none _)
  | prod _ _ a b => exact .prod a b

private def Types {P : S.CTy} (x : RTm I Γ l P) : Prop :=
  match P, x with
  | .reg, _ => True
  | .lab k, t => ∀ L, Der Sg E (.lab .part L t (empty I Γ k))

private theorem types {P : S.CTy} (x : RTm I Γ l P) : Types (Sg := Sg) (E := E) x := by
  induction x with
  | stoup => exact fun L => .subLab .stoup (forget L)
  | fst _ h => exact fun L => .fst (h L)
  | snd _ h => exact fun L => .snd (h L)
  | pair _ _ h g => exact fun L => .pair (h L) (g L)
  | top => exact fun _ => .top
  | lam => exact fun _ => .subLab (.lam .bot) (forget _)
  | fix _ _ h g => exact fun L => .fix (h L) (g _)
  | @slet _ _ _ P _ _ h g =>
    cases P with
    | lab => exact fun L => .sletLab (h L) (g _)
    | reg => trivial
  | _ => trivial

theorem unused (L : LTyR I Γ l) (x : RTm I Γ l (.lab k)) :
    Der Sg E (.lab .part L x (empty I Γ k)) :=
  types x L

theorem silent (L : LTyR I Γ l) (x y : RTm I Γ l (.lab k)) :
    Der Sg E (.eqLab L x y (empty I Γ k)) := by
  have typed {z} (u : RTm I Γ l (.lab z)) : Der Sg E (.lab .part L u (empty I Γ z)) := types u L
  induction k with
  | top => exact (Der.topEta (typed x) .top).transLab (Der.topEta (typed y) .top).symmLab
  | arr A =>
    have a := Der.arrEta (typed (.lam (.app x.wk (.var .z)))) (typed x)
    have b := Der.arrEta (typed (.lam (.app y.wk (.var .z)))) (typed y)
    exact a.symmLab.transLab ((Der.congLam (.botEq _ _)).transLab b)
  | prod _ _ a b =>
    have left := Der.andEta (typed (.pair (.fst x) (.snd x))) (typed x)
    have right := Der.andEta (typed (.pair (.fst y) (.snd y))) (typed y)
    exact left.symmLab.transLab (((a (.fst x) (.fst y)).congPair (b (.snd x) (.snd y))).transLab right)

end SSA.FeedbackMeet.Cycles.Proofs
