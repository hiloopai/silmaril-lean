module

public import Silmaril.SSA.SSASharing.Defs
import Silmaril.Proofs.SSA.SSASharing.Normalize
import Silmaril.Proofs.SSA.SSASharing.RoundTrip
import Silmaril.Proofs.SSA.SSASharing.Size

/-! # Correctness of the sharing variants of Neel Krishnaswami's SSA translations -/

public section

namespace SSA.Sharing

open SSA.Ord

variable {S : Sig} {Γ Δ K : Ctx S} {A : S.Ty} {ε : Eff}

/-- The join is Krishnaswami's nonrecursive singleton where-block. -/
theorem join_rgn (r : ARgn S (A :: Γ) K) (b : ARgn S Γ [A]) :
    (join r b).rgn = Rgn.sletWh [A] (Rgn.single r.rgn) b.rgn :=
  Proofs.join_rgn r b

/-- Correct with any continuation, renaming and effect. -/
theorem tr_bind (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : ARgn S (A :: Δ) K) :
    LEqv (bind a ρ r).rgn.tr (a.Cren ρ r.rgn.tr) :=
  Proofs.tr_bind a ρ r

/-- The sharing and copying ANF translations agree in lexical SSA. -/
theorem bind_eqv (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : ARgn S (A :: Δ) K) :
    Rgn.Eqv (bind a ρ r).rgn (ANFren a ρ r).rgn :=
  (tr_bind a ρ r).trans (tr_ANFren a ρ r).symm

/-- Normalization also respects recursive groups in existing regions. -/
theorem normalize_eqv (r : Rgn S Γ K) : Rgn.Eqv (normalize r).rgn r :=
  Proofs.normalize_eqv r

variable {L M : S.LTy} {P : S.CTy}

/-- Naming tags and arguments implements the original erasure. -/
theorem lower_eqv (u : LTm S Γ L P) : Eqv (lower u) u.D :=
  Proofs.lower_eqv u

/-- Exit routing implements the label calculus dispatcher. -/
theorem tr_route (L : S.LTy) :
    LEqv ((route (Γ := Γ) L (Ren.id _)).rgn.tr.ssubst (LTm.flat L))
      (LTm.dispatch L (.var .z) .stoup) :=
  Proofs.tr_route L

/-- (B2), regions. -/
theorem tr_back (r : Reg S Γ L) : LEqv ((back r).rgn.tr.ssubst (LTm.flat L)) r :=
  Proofs.tr_back r

/-- (B2), all entries of a family at once, with a free tag. -/
theorem tr_back_lab (t : Lbl S Γ L M) :
    LEqv ((back t).rgn.tr.ssubst (LTm.flat L)) (LTm.dispatch M (.var .z) t.wk) :=
  Proofs.tr_back_lab t

/-- Observing the shared body as an entire record recovers the original label term. -/
theorem tab_back (t : Lbl S Γ L M) :
    LEqv (LTm.tab M ((back t).rgn.tr.ssubst (LTm.flat L))) t :=
  (LEqv.tab_congr M (tr_back_lab t)).trans (LEqv.tab_dispatch M t)

/-- Agreement with Krishnaswami's back-translation before changing interfaces. -/
theorem back_eqv (r : Reg S Γ L) : Rgn.Eqv (back r).rgn r.backRgn :=
  Proofs.cancel_flat ((tr_back r).trans (LTm.tr_back r).symm)

/-- (B3), identifying exits with the corresponding leaves. -/
theorem back_tr (r : Rgn S Γ K) : Rgn.Eqv ((back r.tr).rgn.lren (Ren.ofLty K)) r :=
  Proofs.back_tr r

/-! ## Size of expanded lexical syntax -/

theorem join_size (r : ARgn S (A :: Γ) K) (b : ARgn S Γ [A]) :
    rgnSize (join r b).rgn = 2 + rgnSize b.rgn + rgnSize r.rgn :=
  Proofs.join_size r b

/-- The continuation has coefficient one, even under nested cases and loops. -/
theorem bind_size (a : Tm S ε Γ A) (ρ : Ren Γ Δ) (r : ARgn S (A :: Δ) K) :
    rgnSize (bind a ρ r).rgn = bindCost a + rgnSize r.rgn :=
  Proofs.bind_size a ρ r

theorem bindCost_le (a : Tm S ε Γ A) : bindCost a ≤ 8 * tmSize a :=
  Proofs.bindCost_le a

theorem normalize_size (r : Rgn S Γ K) : rgnSize (normalize r).rgn ≤ 8 * rgnSize r :=
  Proofs.normalize_size r

theorem lower_size (u : LTm S Γ L P) : tmSize (lower u) ≤ 3 * labSize u :=
  Proofs.lower_size u

theorem route_size (L : S.LTy) (κ : Ren (leaves L) K) :
    rgnSize (route (Γ := Γ) L κ).rgn ≤ 6 * interfaceSize L :=
  Proofs.route_size L κ

/-- Linear in the input term and exit interface. No multiplier for the
number of entries of a label term appears here. -/
theorem back_size (u : LTm S Γ L P) :
    rgnSize (back u).rgn ≤ 24 * labSize u + 6 * interfaceSize L :=
  Proofs.back_size u

end SSA.Sharing
