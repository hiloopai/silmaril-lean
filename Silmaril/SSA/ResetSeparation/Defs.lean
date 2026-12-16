module

public import Silmaril.SSA.BaseStructure.Defs
public import Silmaril.SSA.FixIgnores.Defs

/-!
# A separating signature for defined M9

Neel Krishnaswami, ssa-v2 (80df7eaef18731316a51ccf036a32b6eb662b033),
base §4.9 and theory §5.5. See NOTICES/KrishnaswamiSSA.
New construction. The extra equation concerns only a single finite round.
-/

@[expose] public section

namespace SSA.ResetSeparation
open Ref Nom SepAlg Silmaril.SSA.FixIgnores
open scoped Pointwise

/-- An exclusive cell. Either occupied state has only the empty frame. -/
inductive Token | empty | red | blue
deriving DecidableEq, Repr

instance : NomSepAlg ℕ Token where
  toNominal := Nominal.discrete ℕ Token
  emp := .empty
  Join x y z := (x = .empty ∧ y = z) ∨ (y = .empty ∧ x = z)
  join_emp _ := .inr ⟨rfl, rfl⟩
  join_comm := Or.symm
  join_func := by grind
  join_cancel := by grind
  join_assoc := by
    rintro a b c ab abc (⟨rfl, rfl⟩|⟨rfl, rfl⟩) h
    · exact ⟨abc, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, .inl ⟨rfl, rfl⟩, h⟩
  join_smul := fun _ _ _ _ h => h

theorem occupied {x y z : Token} (h : Join x y z) (hy : y ≠ .empty) :
    x = .empty ∧ y = z := h.resolve_right (fun w => hy w.1)

/-- The only real operation is the binary scheduler. Locations are names. -/
abbrev sig : Sig :=
  { Std.sig with
    POp := Empty, psrc := Empty.elim, ptrg := Empty.elim
    EOp := Unit, esrc := fun _ => .unit, etrg := fun _ => .sum .unit .unit }

abbrev base : sig.Base → Type := fun _ => ℕ

noncomputable section

abbrev machine : Machine ℕ (actSigOf sig base) Token where
  step _ w := some {Res.mk ∅ (.inl .unit, w), Res.mk ∅ (.inr .unit, w)}

abbrev I : Model ℕ sig Token where
  base := base
  pop := fun f => f.elim
  pop_smul := fun f => f.elim
  mach := machine
  sched :=
    { ch := ⟨(), .unit⟩
      l := .inl .unit
      r := .inr .unit
      ne := Sum.inl_ne_inr
      fix_ch := fun _ => rfl
      fix_res := fun _ b => by cases b <;> rfl
      step_eq := fun _ => rfl }
  loc := .loc
  ofName := id
  ofName_smul := fun _ _ => rfl

abbrev L : sig.LTy := .arr .unit
abbrev Bit : sig.Ty := .sum .unit .unit
variable {Γ : Ctx sig}

/-- The cell is owned, with its color unspecified. -/
def Q : Assn I Γ := ⟨fun _ => {w | w ≠ .empty}, fun _ _ _ h => h⟩

abbrev M : LTyR I Γ L := inv .emp Q
abbrev R : LTyR I Γ (.prod L L) := .prod M M

/-- The refill returns left to exit or right to recur. -/
def code : RTm I Γ (.prod L L) .reg :=
  .exhale .unit Q (.inhale Bit Q (.case (.var .z)
    (.app (.fst .stoup) .unit) (.app (.snd .stoup) .unit)))

def t : RTm I Γ (.prod L L) (.lab L) := .lam code

def loop : RTm I Γ L (.lab L) := .fix .stoup t

/-- Literal body of t_Q. -/
def after : RTm I [.unit] (.prod L L) .reg :=
  code.ssubst (RTm.pair (.fst .stoup) (hv Q (.snd .stoup)) :
    RTm I [] (.prod L L) (.lab (.prod L L))).wk

/-- The signature has precisely one loop-free equation. -/
inductive Schema : {Γ : Ctx sig} → {l : sig.LTy} → LTyR I Γ l →
    RTm I Γ l .reg → RTm I Γ l .reg → Assn I Γ → Prop
  | round : Schema R.wk after (RTm.havoc Q (.app (onBack Q t).wk (.var .z))) (Assn.emp.star Q)

/-- The sole equation is the body of the round premise. Real calls have empty domains. -/
def sg : Specs I where
  sp _ :=
    { G := .unit
      pre := fun _ _ => ∅
      post := fun _ _ _ => ∅
      pre_smul := fun _ _ _ _ h => h
      post_smul := fun _ _ _ _ _ h => h }
  fresh _ := False
  ax := Schema

/-- Predicates combine by conjunction. Inhaling promises none of the three predicates. -/
def E : EffAlg I where
  E _ := Fx
  one := .one
  seq := Fx.both
  join := Fx.both
  star := id
  act _ _ := ⟨False, False, True⟩
  inhale := .none
  exhale := .detNb
  observe := .one
  new := .detNb
  par := .none
  wk := id
  le _ := Fx.le
  pred π ε := ε.has π
  pred_seq _ _ _ := Fx.has_both.mp
  pred_join _ _ _ := Fx.has_both.mp
  pred_star _ _ := id
  pred_wk _ _ := id
  pred_le _ _ _ _ h := h.has
  ro_act _ _ h := h.elim
  det_act _ _ h := h.elim
  not_inhale := Fx.not_has_none
  not_ro_exhale := id
  not_ro_new := id
  not_par := Fx.not_has_none

def substEff : BaseStructure.EffectSubst E where
  map _ a := a
  map_id _ := rfl
  map_comp _ _ _ := rfl
  of_wk _ := rfl
  wk _ _ := rfl
  fx _ _ := rfl
  le_subst _ := fun h => h
  act _ _ _ := rfl
  seq _ _ _ := rfl
  join _ _ _ := rfl
  one _ := rfl
  inhale _ := rfl
  exhale _ := rfl
  observe _ := rfl
  new _ := rfl
  par _ := rfl

/-- Use a separate, equation-free signature for the validity check. -/
def bare : Specs I := { sg with ax := fun _ _ _ _ => False }

/-! ## Auxiliary machine and framed test -/

/-- None permits arbitrarily many recursive calls. -/
abbrev Clock := Option ℕ

/-- A whole visible heap and clock form a single exclusive resource. -/
inductive World
  | emp
  | at (token : Token) (clock : Clock)
deriving DecidableEq

instance : NomSepAlg ℕ World where
  toNominal := Nominal.discrete ℕ World
  emp := .emp
  Join x y z := (x = .emp ∧ y = z) ∨ (y = .emp ∧ x = z)
  join_emp _ := .inr ⟨rfl, rfl⟩
  join_comm := Or.symm
  join_func := by grind
  join_cancel := by grind
  join_assoc := by
    rintro a b c ab abc (⟨rfl, rfl⟩|⟨rfl, rfl⟩) h
    · exact ⟨abc, h, .inl ⟨rfl, rfl⟩⟩
    · exact ⟨c, .inl ⟨rfl, rfl⟩, h⟩
  join_smul := fun _ _ _ _ h => h

abbrev U : sig.Ty := .unit
abbrev B := I.ty Bit
abbrev A := I.sig.Act

def erase : A := ⟨.inr (.exhale U), (Q (Γ := [U])).fam .unit⟩
def fill : A := ⟨.inr (.inhale U), (Q (Γ := [U])).fam .unit⟩
def select : A := ⟨.inr (.inhale Bit), (Q (Γ := [Bit])).fam .unit⟩

/-- Replace an unbounded clock by any finite bound. Keep an existing bound. -/
def reset : Clock → Clock → Prop
  | none, some _ => True
  | some n, some m => n = m
  | _, none => False

/-- A recursive jump spends one tick if the clock is finite. -/
def back : Clock → Clock → Prop
  | none, none => True
  | some n, some m => n = m + 1
  | _, _ => False

/-- An exit forgets the budget. A recursive jump follows `back`. -/
def tick : Clock → B → Clock → Prop
  | _, .inl _, j => j = some 0
  | i, .inr _, j => back i j

def act (a : A) (w : Token) (i : Clock) (x : I.sig.R a) (r : Token) (j : Clock) : Prop :=
  (a = erase ∧ w ≠ .empty ∧ r = .empty ∧ j = i) ∨
  (a = fill ∧ w = .empty ∧ r ≠ .empty ∧ reset i j) ∨
  (a = select ∧ w = .empty ∧ r ≠ .empty ∧ ∃ b : B, HEq x b ∧ tick i b j)

/-- All other ghost steps preserve the clock and use the nominal outcomes.
Missing matches block in this test. -/
def aux : Machine ℕ I.sig World where
  step a v := some {o | ∃ w i x r j, v = .at w i ∧
    ((act a w i x r j ∧ o = Res.mk ∅ (x, World.at r j)) ∨
      (a ≠ erase ∧ a ≠ fill ∧ a ≠ select ∧ i = j ∧
        ∃ D O, I.M.step a w = some O ∧ Res.mk D (x,r) ∈ O ∧ o = Res.mk D (x,World.at r j)))}

variable {X : Type} [Nominal ℕ X]

/-- Lift an owned part against a fixed external visible frame. -/
def pre (g : Token) (P : Set Token) : Set World :=
  {v | ∃ h w i, h ∈ P ∧ Join h g w ∧ v = .at w i}

/-- Outcomes use the same frame, even when the clock changes. -/
def post (g : Token) (J : Set (X × Token)) : Set (X × World) :=
  {z | z.2 ∈ pre g {h | (z.1,h) ∈ J}}

/-- Extra nonblocking invariant needed to transport the replacement law. -/
def keep (c : I.T X) (P : Set World) : Prop :=
  ∀ w i, World.at w i ∈ P → ∀ D x v, aux.Exits c (.at w i) D x v → ∃ r, v = .at r i

def valid (m : Mode) (e : Fx) (D : Finset ℕ) (c : I.T X)
    (P : Set Token) (J : Set (X × Token)) (f : X → Fx) : Prop :=
  ∀ g, aux.HoldsL m e D c (pre g P) (post g J) f ∧ (e.nb → keep c (pre g P))

/-- Equality of auxiliary observations for every frame of the visible heap. -/
def agrees (c k : I.T X) (P : Set Token) : Prop :=
  ∀ g, aux.Agree c k (pre g P)

/-- Interpret a base judgment on the same tree, with lifted preconditions and posts. -/
def Test (j : Judg I E) : Prop :=
  match j with
  | .reg m J r P ε => ∀ γ, valid m (E.fx ε) (supp γ) (r.den γ) (P.sat γ) (J.post γ) J.fx
  | .lab m J u N => ∀ γ x, valid m (N.fx x) (supp γ ∪ supp x) (u.den γ x)
      (N.at γ x) (J.post γ) J.fx
  | .eqReg _ r s P => ∀ γ, agrees (r.den γ) (s.den γ) (P.sat γ)
  | .eqLab _ u v N => ∀ γ x, agrees (u.den γ x) (v.den γ x) (N.at γ x)

end
end SSA.ResetSeparation
