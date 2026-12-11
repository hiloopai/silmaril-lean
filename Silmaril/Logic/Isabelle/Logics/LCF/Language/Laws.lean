module

public import Silmaril.Logic.Isabelle.Logics.LCF.Language.Defs

/-! # The axiom schemas of Isabelle2026 LCF.thy -/

@[expose] public section
namespace Silmaril.Logic.Isabelle.Logics.LCF

/-- A law is universally closed in its input environment. Pure premises are
internalized as implications. `up` enforces independence of a bound variable. -/
inductive Law {g : Ty} : Form g → Prop where
  | eq_def {a} (x y : Tm g a) : Law ((Form.eq x y).iff (.conj (.less x y) (.less y x)))
  | less_trans {a} (x y z : Tm g a) :
      Law (.imp (.less x y) (.imp (.less y z) (.less x z)))
  | less_ext {a b} (f h : Tm g (.arr a b)) :
      Law (.imp (.all (.less (.app f.up .arg) (.app h.up .arg))) (.less f h))
  | mono {a b} (f h : Tm g (.arr a b)) (x y : Tm g a) :
      Law (.imp (.less f h) (.imp (.less x y) (.less (.app f x) (.app h y))))
  | minimal {a} (x : Tm g a) : Law (.less .uu x)
  | fix_eq {a} (f : Tm g (.arr a a)) : Law (.eq (.app f (.fix f)) (.fix f))
  | tr_cases (p : Tm g .tr) :
      Law (.disj (.eq p .uu) (.disj (.eq p (.bit true)) (.eq p (.bit false))))
  | not_less_other (b : Bool) : Law (.neg (.less (.bit b) (.bit (!b))))
  | not_less_uu (b : Bool) : Law (.neg (.less (.bit b) .uu))
  | cond_uu {a} (x y : Tm g a) : Law (.eq (.cond .uu x y) .uu)
  | cond_tt {a} (x y : Tm g a) : Law (.eq (.cond (.bit true) x y) x)
  | cond_ff {a} (x y : Tm g a) : Law (.eq (.cond (.bit false) x y) y)
  | surj_pairing {a b} (z : Tm g (.prod a b)) : Law (.eq (.pair (.fst z) (.snd z)) z)
  | fst {a b} (x : Tm g a) (y : Tm g b) : Law (.eq (.fst (.pair x y)) x)
  | snd {a b} (x : Tm g a) (y : Tm g b) : Law (.eq (.snd (.pair x y)) y)
  | inl_def {a b} (x : Tm g a) : Law (.imp (.neg (.eq x .uu)) (.neg (.eq (.inl (b := b) x) .uu)))
  | inr_def {a b} (y : Tm g b) : Law (.imp (.neg (.eq y .uu)) (.neg (.eq (.inr (a := a) y) .uu)))
  | inl_strict (a b : Ty) : Law (.eq (.inl .uu : Tm g (.sum a b)) .uu)
  | inr_strict (a b : Ty) : Law (.eq (.inr .uu : Tm g (.sum a b)) .uu)
  | when_uu {a b c} (f : Tm g (.arr a c)) (h : Tm g (.arr b c)) : Law (.eq (.when f h .uu) .uu)
  | when_inl {a b c} (f : Tm g (.arr a c)) (h : Tm g (.arr b c)) (x : Tm g a) :
      Law (.imp (.neg (.eq x .uu)) (.eq (.when f h (.inl x)) (.app f x)))
  | when_inr {a b c} (f : Tm g (.arr a c)) (h : Tm g (.arr b c)) (y : Tm g b) :
      Law (.imp (.neg (.eq y .uu)) (.eq (.when f h (.inr y)) (.app h y)))
  | exhaustion {a b} (z : Tm g (.sum a b)) :
      Law (.disj (.eq z .uu) (.disj
        (.ex (.conj (.neg (.eq .arg .uu)) (.eq z.up (.inl .arg))))
        (.ex (.conj (.neg (.eq .arg .uu)) (.eq z.up (.inr .arg))))))
  | void_cases (x : Tm g .void) : Law (.eq x .uu)
  | induct {a} (p : Form (.prod g a)) (f : Tm g (.arr a a)) :
      Law (.imp (.adm p) (.imp (p.inst .uu)
        (.imp (.all (.imp p (p.pull (.app f.up .arg)))) (p.inst (.fix f)))))
  | adm_less {a b} (t u : Tm (.prod g a) b) : Law (.adm (.less t u))
  | adm_not_less {a b} (t : Tm (.prod g a) b) (u : Tm g b) : Law (.adm (.neg (.less t u.up)))
  | adm_not_free (a : Ty) (p : Form g) : Law (.adm (a := a) (p.sub (.fst .input)))
  | adm_subst {a b} (p : Form (.prod g a)) (t : Tm (.prod g b) a) :
      Law (.imp (.adm p) (.adm (p.pull t)))
  | adm_conj {a} (p q : Form (.prod g a)) :
      Law (.imp (.adm p) (.imp (.adm q) (.adm (.conj p q))))
  | adm_disj {a} (p q : Form (.prod g a)) :
      Law (.imp (.adm p) (.imp (.adm q) (.adm (.disj p q))))
  | adm_imp {a} (p q : Form (.prod g a)) :
      Law (.imp (.adm p.neg) (.imp (.adm q) (.adm (.imp p q))))
  | adm_all {a b} (p : Form (.prod (.prod g a) b)) :
      Law (.imp (.all (.adm p.swap)) (.adm (.all p)))
  -- Conversion of explicit environment substitutions (identity on either side).
  | input_sub {a} (t : Tm g a) : Law (.eq (Tm.input.sub t) t)
  | sub_input {a} (t : Tm g a) : Law (.eq (t.sub .input) t)
  | beta {a b} (t : Tm (.prod g a) b) (x : Tm g a) :
      Law (.eq (.app (.lam t) x) (t.sub (.pair .input x)))
  | eta {a b} (f : Tm g (.arr a b)) : Law (.eq (.lam (.app f.up .arg)) f)

end Silmaril.Logic.Isabelle.Logics.LCF
