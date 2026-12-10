module

public import Silmaril.Logic.Lem.Recursion.Reify.Thms

/-! # Preserving conditional demand when reifying a Core expression -/

@[expose] public section

namespace Silmaril.Logic.Lem.Recursion

open Core

variable {F : Fragment} {n k d : Nat} {S : Signature n k} {Γ : Ctx n d} {b : Ty n}

def conditional (data : Hom Data.fragment F) (test : Term F Γ .bool)
    (yes no : Term (F.sum S.fragment) Γ b) : Term (F.sum S.fragment) Γ b :=
  .app (.app (.app ((Data.cond b).map (data.comp Hom.left)) (test.map Hom.left)) yes) no

/-- Only a conditional linked to the supplied data primitive may split
demand. An ordinary call still demands its result before the continuation. -/
inductive Demand (data : Hom Data.fragment F) (S : Signature n k) :
    {d : Nat} → {Γ : Ctx n d} → {b : Ty n} →
    Term (F.sum S.fragment) Γ b → Body F S Γ b → Prop where
  | ordinary {d : Nat} {Γ : Ctx n d} {b : Ty n} {t : Term (F.sum S.fragment) Γ b} {r} :
      Reifies F S t r → Demand data S t r
  | branch {d : Nat} {Γ : Ctx n d} {b : Ty n} (test : Term F Γ .bool)
      {yes no : Term (F.sum S.fragment) Γ b} {r s} :
      Demand data S yes r → Demand data S no s →
      Demand data S (conditional data test yes no) (.branch test r s)
  | call {d : Nat} {Γ : Ctx n d} {b : Ty n} (i : Fin k) (arg : Term F Γ (S.dom i))
      {next : Term (F.sum S.fragment) (Γ.push (S.cod i)) b} {r} :
      Demand data S next r → Demand data S ((S.apply i arg).letIn next) (.call i arg r)

end Silmaril.Logic.Lem.Recursion
