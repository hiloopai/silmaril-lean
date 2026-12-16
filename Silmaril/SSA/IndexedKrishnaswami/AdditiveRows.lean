module

public import Silmaril.SSA.IndexedKrishnaswami.Rows

/-! # Regrouping label records and EEC† data and additive alternatives -/

@[expose] public section

namespace SSA.Indexed

variable {n m : Nat} {w : Fin m → Nat}

variable {S : Sig}

namespace Lab

variable {Γ : Ctx S} {L : S.LTy} (A : Fin n → S.LTy) (e : (Σ i, Fin (w i)) ≃ Fin n)

def nest (v : Lbl S Γ L (labels.fold A)) : Lbl S Γ L (labels.fold (labels.rows A e)) :=
  labels.nest (P := Lbl S Γ L) tuple get A e v

def flatten (v : Lbl S Γ L (labels.fold (labels.rows A e))) : Lbl S Γ L (labels.fold A) :=
  labels.flatten (P := Lbl S Γ L) tuple get A e v

end Lab

namespace EEC

open SSA.EEC (VTy Val Cmp Stoup)

variable {Ξ : SSA.EEC.Ctx S} {Δ : Stoup S} (A : Fin n → VTy S.Base)
  (B : Fin n → SSA.EEC.CTy S.Base) (e : (Σ i, Fin (w i)) ≃ Fin n)

def nestProd (v : Val S Ξ (product.fold A)) : Val S Ξ (product.fold (product.rows A e)) :=
  product.nest (P := Val S Ξ) tuple get A e v

def flattenProd (v : Val S Ξ (product.fold (product.rows A e))) : Val S Ξ (product.fold A) :=
  product.flatten (P := Val S Ξ) tuple get A e v

def nestRecord (t : Cmp S Ξ Δ (withs.fold B)) : Cmp S Ξ Δ (withs.fold (withs.rows B e)) :=
  withs.nest (P := Cmp S Ξ Δ) record proj B e t

def flattenRecord (t : Cmp S Ξ Δ (withs.fold (withs.rows B e))) : Cmp S Ξ Δ (withs.fold B) :=
  withs.flatten (P := Cmp S Ξ Δ) record proj B e t

def nestArm : (a : Fin n) → Val S (A a :: Ξ) (sum.fold (sum.rows A e)) :=
  Equiv.piCongrLeft (fun a => Val S (A a :: Ξ) (sum.fold (sum.rows A e))) e
    (fun p => inj (sum.rows A e) p.1 (inj (fun j => A (e ⟨p.1, j⟩)) p.2 (.var .z)))

def nestSum (v : Val S Ξ (sum.fold A)) : Val S Ξ (sum.fold (sum.rows A e)) :=
  vcases A v (nestArm A e)

def flattenSum (v : Val S Ξ (sum.fold (sum.rows A e))) : Val S Ξ (sum.fold A) :=
  vcases (sum.rows A e) v (fun i => vcases (fun j => A (e ⟨i, j⟩)) (.var .z)
    (fun j => inj A (e ⟨i, j⟩) (.var .z)))

def nestMatchArm : (a : Fin n) → Cmp S Ξ (some (B a)) (oplus.fold (oplus.rows B e)) :=
  Equiv.piCongrLeft (fun a => Cmp S Ξ (some (B a)) (oplus.fold (oplus.rows B e))) e
    (fun p => inject (oplus.rows B e) p.1 (inject (fun j => B (e ⟨p.1, j⟩)) p.2 .stoup))

def nestChoice (t : Cmp S Ξ Δ (oplus.fold B)) : Cmp S Ξ Δ (oplus.fold (oplus.rows B e)) :=
  matchSum B t (nestMatchArm B e)

def flattenChoice (t : Cmp S Ξ Δ (oplus.fold (oplus.rows B e))) : Cmp S Ξ Δ (oplus.fold B) :=
  matchSum (oplus.rows B e) t (fun i => matchSum (fun j => B (e ⟨i, j⟩)) .stoup
    (fun j => inject B (e ⟨i, j⟩) .stoup))

end EEC
end SSA.Indexed
