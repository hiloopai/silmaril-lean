module

public import Silmaril.Proofs.SSA.RecordDerivations.Inputs

@[expose] public section
namespace SSA.RecordDerivations.Proofs
open SSA.Std Ref BasePreservation.Escape BaseStructure RecordSaturation
variable {N : Type} [DecidableEq N] [Infinite N] {Γ : Ctx sig} {l k j : sig.LTy}
    {L K : LTyR (model N) Γ l} {M V W : LTyR (model N) Γ k}
    {t u : RTm (model N) Γ l (.lab k)}

/-- Paths through structural label rules keep both real typings. The
remaining bound on the input is independent of the stoup and grades. -/
structure Tail (L : LTyR (model N) Γ l) (t u : RTm (model N) Γ l (.lab k))
    (M V : LTyR (model N) Γ k) : Prop where
  eqn : Holds L t u M
  small : Below M V

theorem stop (e : Holds L t u M) : Tail L t u M M :=
  ⟨e, below (fun _ _ _ a => a)⟩

theorem Tail.swap (d : Tail L t u M V) : Tail L u t M V :=
  ⟨d.eqn.symmLab, d.small⟩

theorem Tail.comp (d : Tail L t u M V) (e : Tail K t u W M) : Tail K t u W V :=
  ⟨e.eqn, below_trans e.small d.small⟩

theorem Tail.combine {U : LTyR (model N) Γ k} {X : LTyR (model N) Γ l}
    (d : Tail L t u M V) (e : Tail K t u W U) (h : Holds X t u (V.meet U)) :
    Holds (L.meet K) t u (M.meet W) :=
  let a := both d.eqn e.eqn
  of_framed a.1 a.2 h (below_meet d.small e.small)

/-- The structural β, η and unfolding equations have this stronger property. -/
def Anywhere (t u : RTm (model N) Γ l (.lab k)) : Prop :=
  ∀ {L M}, Typed L t M → Typed L u M → Holds L t u M

/-- Congruences expose the same subterms in two independent derivations.
Each node keeps its own stoup, grades and arbitrary structural tail. -/
inductive Form : {l k : sig.LTy} → LTyR (model N) Γ l →
    RTm (model N) Γ l (.lab k) → RTm (model N) Γ l (.lab k) → LTyR (model N) Γ k → Prop
  | any {l k : sig.LTy} {L : LTyR (model N) Γ l} {M : LTyR (model N) Γ k} {t u : _} :
      Anywhere t u → Holds L t u M → Form L t u M
  | lam {l : sig.LTy} {A : sig.Ty} {K L : LTyR (model N) Γ l} {r s P φ M : _} : Proven (.eqReg K.wk r s P) →
      Tail L (.lam r) (.lam s) M (.arr A P φ) → Form L (.lam r) (.lam s) M
  | fst {l k j : sig.LTy} {K L : LTyR (model N) Γ l} {B : LTyR (model N) Γ k}
      {C : LTyR (model N) Γ j} {t u M : _} : Form K t u (.prod B C) →
      Tail L (.fst t) (.fst u) M B → Form L (.fst t) (.fst u) M
  | snd {l k j : sig.LTy} {K L : LTyR (model N) Γ l} {B : LTyR (model N) Γ k}
      {C : LTyR (model N) Γ j} {t u M : _} : Form K t u (.prod B C) →
      Tail L (.snd t) (.snd u) M C → Form L (.snd t) (.snd u) M
  | pair {l k j : sig.LTy} {K L : LTyR (model N) Γ l} {B : LTyR (model N) Γ k}
      {C : LTyR (model N) Γ j} {t u s v M : _} : Form K t u B → Form K s v C →
      Tail L (.pair t s) (.pair u v) M (.prod B C) → Form L (.pair t s) (.pair u v) M
  | slet {l k j : sig.LTy} {K L : LTyR (model N) Γ l} {B : LTyR (model N) Γ k}
      {C : LTyR (model N) Γ j} {t u s v M : _} : Form K t u B → Form B s v C →
      Tail L (.slet t s) (.slet u v) M C → Form L (.slet t s) (.slet u v) M
  | fix {l k j : sig.LTy} {K L : LTyR (model N) Γ l} {B : LTyR (model N) Γ k}
      {C : LTyR (model N) Γ j} {t u s v M : _} : Form K t u B → Form (.prod B C) s v C →
      Tail L (.fix t s) (.fix u v) M C → Form L (.fix t s) (.fix u v) M

theorem Form.eqn (d : Form L t u M) : Holds L t u M := by
  cases d with
  | any _ e => exact e
  | lam _ h | fst _ h | snd _ h | pair _ _ h | slet _ _ h | fix _ _ h => exact h.eqn

theorem Form.wrap (d : Form L t u M) (e : Tail K t u W M) : Form K t u W := by
  cases d with
  | any a _ => exact .any a e.eqn
  | lam a h => exact .lam a (h.comp e)
  | fst a h => exact .fst a (h.comp e)
  | snd a h => exact .snd a (h.comp e)
  | pair a b h => exact .pair a b (h.comp e)
  | slet a b h => exact .slet a b (h.comp e)
  | fix a b h => exact .fix a b (h.comp e)

theorem Form.swap (d : Form L t u M) : Form L u t M := by
  induction d with
  | any a e => exact .any (fun x y => (a y x).symmLab) e.symmLab
  | lam a h => exact .lam a.symmReg h.swap
  | fst _ h a => exact .fst a h.swap
  | snd _ h a => exact .snd a h.swap
  | pair _ _ h a b => exact .pair a b h.swap
  | slet _ _ h a b => exact .slet a b h.swap
  | fix _ _ h a b => exact .fix a b h.swap

end SSA.RecordDerivations.Proofs
