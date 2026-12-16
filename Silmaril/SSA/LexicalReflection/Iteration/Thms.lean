module

public import Silmaril.SSA.LexicalReflection.Feedback.Thms
import Silmaril.Proofs.SSA.LexicalReflection.Iteration

/-! Translate every feedback equation of λ_iter into the independent lexical theory. -/

public section

namespace SSA.LexicalReflection

open Rgn LexEquations Tm

variable {S : Sig} {Γ Δ L : Ctx S} {A B C : S.Ty}

theorem quote_case (a : Tm S .imp Γ (.sum A B))
    (b : Tm S .imp (A :: Γ) C) (c : Tm S .imp (B :: Γ) C) :
    quote (.case a b c) = bindR (quote a) (branch (quote b) (quote c)) :=
  Proofs.quote_case a b c

theorem quote_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    quote (.iter a b) = loop (quote a) (bindR (quote b) (route B A)) :=
  Proofs.quote_iter a b

theorem bind_jump (r : Rgn S Γ [A]) (κ : Ren [A] L) :
    bindR r (jump (κ .z)) = r.lren κ :=
  Proofs.bind_jump r κ

theorem quote_iter_bind (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    RegionEq (quote (iter a b)) (quote (Tm.let_ a (iter (var .z) b.wk₁))) :=
  Proofs.quote_iter_bind a b

theorem quote_iter_beta (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A)) :
    RegionEq (quote (iter a b))
      (quote (Tm.let_ a (.case b (var .z) (iter (var .z) b.wk₁₂)))) :=
  Proofs.quote_iter_beta a b

theorem quote_let_iter (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum B A))
    (c : Tm S .imp (B :: Γ) C) :
    RegionEq (quote (Tm.let_ (iter a b) c))
      (quote (iter a (.case b (.inl c.wk₁) (.inr (var .z))))) :=
  Proofs.quote_let_iter a b c

theorem quote_codiag (a : Tm S .imp Γ A) (b : Tm S .imp (A :: Γ) (.sum (.sum B A) A)) :
    RegionEq (quote (iter a (iter (var .z) b.wk₁)))
      (quote (iter a (.case b (var .z) (.inr (var .z))))) :=
  Proofs.quote_codiag a b

/-- Uniformity in λ_iter translates with its premise quoted recursively.
The state map is a value, exactly as required by lexical uniformity. -/
theorem quote_uniform (a : Tm S .imp Γ A) (v : Tm S .pure (A :: Γ) C)
    (b : Tm S .imp (A :: Γ) (.sum B A)) (c : Tm S .imp (C :: Γ) (.sum B C))
    (h : RegionEq (quote (.case b (.inl (.var .z)) (.inr v.up.wk₁))) (quote (c.substTop v))) :
    RegionEq (quote (iter a b)) (quote (iter (Tm.let_ a v.up) c)) :=
  Proofs.quote_uniform a v b c h

end SSA.LexicalReflection
