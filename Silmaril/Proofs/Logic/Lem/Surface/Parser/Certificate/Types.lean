module
public import Silmaril.Logic.Lem.Surface.Parser.Certificate.Defs
public import Silmaril.Logic.Lem.Surface.Parser.Types.Thms
import Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate.Compose

/-! # From Lem type and length syntax to numbered productions -/

public section
namespace Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
open Silmaril.Logic.Lem.Surface Lexer Parser Parser.Certificate

variable {ts : Array Token} {i j : Nat}

private theorem decimal_tag {raw : String} {n} (h : raw.toList.all Char.isDigit = true) :
    tag (.literal (.num raw n)) = some "Num" := by
  unfold tag
  simp only
  split <;> first | rfl | simp_all [Char.isDigit]

private theorem length_extent {l x} (h : LengthSyntax (At ts) l i x j) :
    extent ts i j = x.span := extent_eq ⟨h.progress,h.endpoints⟩

set_option maxRecDepth 5000

theorem length {l x} (h : LengthSyntax (At ts) l i x j) :
    Builds grammar ts [lengthSymbol l] i [.len x] j := by
  induction h with
  | var ht =>
    have e := length_extent (.var ht)
    obtain ⟨_,a⟩ := ht
    exact build 41 (.shift (sym := "Nvar") a rfl .nil) rfl (by rw [e]; rfl)
  | const ht hn =>
    have e := length_extent (.const ht hn)
    obtain ⟨_,a⟩ := ht
    exact build 42 (.shift a (decimal_tag hn) .nil) rfl (by rw [e]; rfl)
  | paren hl hx hr ih =>
    have e := length_extent (.paren hl hx hr)
    obtain ⟨_,a⟩ := hl
    obtain ⟨_,b⟩ := hr
    exact build 43 (.shift (sym := "Lparen") a rfl (cons ih (.shift (sym := "Rparen") b rfl .nil)))
      rfl (by rw [e]; rfl)
  | product _ ih => exact build 44 ih rfl rfl
  | sum _ ih => exact build 46 ih rfl rfl
  | times hx ht hy a b =>
    have e := length_extent (.times hx ht hy)
    obtain ⟨_,op⟩ := ht
    exact build 45 (cons a (.shift (sym := "Star") op rfl b)) rfl (by rw [e]; rfl)
  | plus hx ht hy a b =>
    have e := length_extent (.plus hx ht hy)
    obtain ⟨_,op⟩ := ht
    exact build 47 (cons a (.shift (sym := "Plus") op rfl b)) rfl (by rw [e]; rfl)

private theorem type_extent {l x} (h : TypeSyntax ts l i x j) :
    extent ts i j = x.span := extent_eq h.covers

theorem types {l x} (h : TypeSyntax ts l i x j) :
    Builds grammar ts [typeSymbol l] i [.ty x] j := by
  induction h using TypeSyntax.rec
    (motive_2 := fun i xs j _ => xs ≠ [] → Builds grammar ts ["atomic_typs"] i [.tys xs] j)
    (motive_3 := fun j xs k _ => ∀ {i t}, Builds grammar ts ["app_typ"] i [.ty t] j →
      Builds grammar ts ["star_typ_list"] i [.tys (t :: xs)] k) with
  | wild ht =>
    have e := type_extent (.wild ht)
    obtain ⟨_,a⟩ := ht
    exact build 24 (.shift (sym := "Under") a rfl .nil) rfl (by rw [e]; rfl)
  | var ht =>
    have e := type_extent (.var ht)
    obtain ⟨_,a⟩ := ht
    exact build 25 (.shift (sym := "Tyvar") a rfl .nil) rfl (by rw [e]; rfl)
  | named hp hc => exact build 26 (path hp) rfl (by rw [extent_eq hc]; rfl)
  | backend ht =>
    have e := type_extent (.backend ht)
    obtain ⟨_,a⟩ := ht
    exact build 27 (.shift (sym := "BacktickString") a rfl .nil) rfl (by rw [e]; rfl)
  | paren hl hx hr ih =>
    have e := type_extent (.paren hl hx hr)
    obtain ⟨_,a⟩ := hl
    obtain ⟨_,b⟩ := hr
    exact build 28 (.shift (sym := "Lparen") a rfl (cons ih (.shift (sym := "Rparen") b rfl .nil)))
      rfl (by rw [e]; rfl)
  | typeArg _ ih => exact build 29 ih rfl rfl
  | lengthArg h => exact build 30 (length h) rfl (by rw [length_extent h]; rfl)
  | simple _ ih => exact build 33 ih rfl rfl
  | applyName hp hs hc ih =>
    cases hs with
    | nil =>
      refine build 33 (sym := "app_typ") (syms := ["atomic_typ"]) (vs := [.ty _]) ?_ rfl rfl
      exact build 26 (path hp) rfl (by rw [extent_eq hc]; rfl)
    | cons => exact build 34 (cons (path hp) (ih (by simp))) rfl (by rw [extent_eq hc]; rfl)
  | applyBackend ht hs hc ih =>
    obtain ⟨_,a⟩ := ht
    cases hs with
    | nil =>
      refine build 33 (syms := ["atomic_typ"]) (vs := [.ty _]) ?_ rfl rfl
      exact build 27 (.shift (sym := "BacktickString") a rfl .nil) rfl (by rw [extent_eq hc]; rfl)
    | cons =>
      exact build 35 (.shift (sym := "BacktickString") a rfl (ih (by simp))) rfl (by rw [extent_eq hc]; rfl)
  | @product _ t _ _ ih =>
    exact build 38 (build 36 (sym := "star_typ_list") (v := .tys [t]) ih rfl rfl) rfl rfl
  | @tuple _ _ _ _ _ rest _ hn _ hc a b =>
    cases rest with
    | nil => contradiction
    | cons => exact build 38 (b a) rfl (by rw [extent_eq hc]; rfl)
  | ty _ ih => exact build 39 ih rfl rfl
  | arrow hx ht hy a b =>
    have e := type_extent (.arrow hx ht hy)
    obtain ⟨_,_,op⟩ := ht
    exact build 40 (cons a (.shift (sym := "Arrow") op rfl b)) rfl (by rw [e]; rfl)
  | nil => contradiction
  | cons eq _ hs a b =>
    cases eq
    cases hs with
    | nil => exact build 31 a rfl rfl
    | cons => exact build 32 (cons a (b (by simp))) rfl rfl
  | _ =>
    intro t head
    first
    | exact build 36 head rfl rfl
    | rename_i hs _ _ a b _
      obtain ⟨⟨_,_,op⟩,rfl⟩ := hs
      exact build 37 (cons head (.shift (sym := "Star") op rfl (b a))) rfl rfl

end Silmaril.Proofs.Logic.Lem.Surface.Parser.Certificate
