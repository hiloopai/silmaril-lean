module

public import Silmaril.SSA.SSASharing.Defs
import Silmaril.Proofs.SSA.SSASharing.Copying
import Silmaril.Proofs.SSA.SSASharing.Normalize
import Silmaril.Proofs.SSA.SSASharing.Entries
import Silmaril.Proofs.SSA.SSASharing.RoundTrip
import Silmaril.Proofs.SSA.SSASharing.Size
import Silmaril.Proofs.SSA.SSASharing.Strict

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

/-- The original fix clause copies both block groups at every entry. -/
theorem fam_fix_size {L' : S.LTy} (s : Lbl S Γ L L') (t : Lbl S Γ (.prod L' M) M) :
    groupSize (LTm.fix s t).fam =
      (leaves M).length * (5 + groupSize t.fam + groupSize s.fam) :=
  Proofs.fam_fix_size s t

/-- The original label-valued stoup let copies its defining group at every entry. -/
theorem fam_slet_size {L' : S.LTy} (s : Lbl S Γ L L') (t : Lbl S Γ L' M) :
    groupSize (LTm.slet s t).fam =
      groupSize t.fam + (leaves M).length * (1 + groupSize s.fam) :=
  Proofs.fam_slet_size s t

/-! ## Linking one body at multiple lexical entries -/

/-- Any implementation of packed dispatch works behind the lexical entries. -/
theorem tr_link {T : S.LTy} (q : ARgn S (M.erase :: Γ) K) (b : ARgn S Γ (leaves M))
    (θ : Lbl S Γ T (lty K)) (t : Lbl S Γ T M)
    (h : LEqv (q.rgn.tr.ssubst θ.wk) (LTm.dispatch M (.var .z) t.wk)) :
    LEqv ((link (M := M) q b).rgn.tr.ssubst θ) (b.rgn.tr.ssubst ((LTm.flat M).ssubst t)) :=
  Proofs.tr_link q b θ t h

/-- For compiled bodies the dispatch hypothesis is discharged. -/
theorem tr_link_back (t : Lbl S Γ L M) (b : ARgn S Γ (leaves M)) :
    LEqv ((link (M := M) (back t) b).rgn.tr.ssubst (LTm.flat L))
      (b.rgn.tr.ssubst ((LTm.flat M).ssubst t)) :=
  Proofs.tr_link_back t b

/-- Agreement with the entire original where-group, for arbitrary ANF callers. -/
theorem link_eqv (t : Lbl S Γ L M) (b : ARgn S Γ (leaves M)) :
    Rgn.Eqv (link (M := M) (back t) b).rgn (Rgn.sletWh (leaves M) t.fam b.rgn) :=
  Proofs.link_eqv t b

/-- Agreement also for lexical callers containing arbitrary expressions. -/
theorem link_normalize_eqv (t : Lbl S Γ L M) (b : Rgn S Γ (leaves M)) :
    Rgn.Eqv (link (M := M) (back t) (normalize b)).rgn (Rgn.sletWh (leaves M) t.fam b) :=
  Proofs.link_normalize_eqv t b

/-- The pointwise form of (B2). -/
theorem tr_enter (t : Lbl S Γ L M) (m : Var (leaves M) A) :
    LEqv (.lam ((enter (M := M) (back t) m).rgn.tr.ssubst (LTm.flat L))) (LTm.leaf m t) :=
  Proofs.tr_enter t m

theorem enter_eqv (t : Lbl S Γ L M) (m : Var (leaves M) A) :
    Rgn.Eqv (enter (M := M) (back t) m).rgn (t.fam m) :=
  Proofs.enter_eqv t m

/-- One copy of the caller and one of the body. Each product of the entry
interface costs nine constructors including both block declarations. -/
theorem link_size (q : ARgn S (M.erase :: Γ) K) (b : ARgn S Γ (leaves M)) :
    rgnSize (link (M := M) q b).rgn = 2 + 9 * forks M + rgnSize b.rgn + rgnSize q.rgn :=
  Proofs.link_size q b

theorem enter_size (q : ARgn S (M.erase :: Γ) K) (m : Var (leaves M) A) :
    rgnSize (enter (M := M) q m).rgn = 4 + 9 * forks M + rgnSize q.rgn :=
  Proofs.enter_size q m

/-- End-to-end linear bound for both kinds of sharing in a single program. -/
theorem link_normalize_size (t : Lbl S Γ L M) (b : Rgn S Γ (leaves M)) :
    rgnSize (link (M := M) (back t) (normalize b)).rgn ≤
      2 + 9 * forks M + 8 * rgnSize b + (24 * labSize t + 6 * interfaceSize L) := by
  rw [link_size]
  exact Nat.add_le_add (Nat.add_le_add_left (normalize_size b) _) (back_size t)

/-! ## Strict SSA -/

/-- Moving a group down to the terminator adds just the sizes of its declarations. -/
theorem whS_size (N : Ctx S) (b : SRgn S Γ (N ++ K))
    (W : ∀ ⦃B⦄, Var N B → SRgn S (B :: Γ) (N ++ K)) :
    rgnSize (b.whS N W).rgn = rgnSize b.rgn + blockSum N (fun _ x => 1 + rgnSize (W x).rgn) :=
  Proofs.whS_size N b W

/-- The port's strict conversion preserves linear size on any ANF input. -/
theorem ssa_size (r : ARgn S Γ K) : rgnSize r.ssa.rgn ≤ 8 * rgnSize r.rgn :=
  Proofs.ssa_size r

/-- (R2) with sharing. Apply `ARgn.ssa` directly to avoid a second ANF pass. -/
theorem strict_eqv (r : Rgn S Γ K) : Rgn.Eqv (normalize r).ssa.rgn r :=
  ((normalize r).ssa_eqv).trans (normalize_eqv r)

theorem strict_size (r : Rgn S Γ K) : rgnSize (normalize r).ssa.rgn ≤ 64 * rgnSize r := by
  have h := (ssa_size (normalize r)).trans (Nat.mul_le_mul_left 8 (normalize_size r))
  simpa only [← Nat.mul_assoc] using h

theorem strict_link_eqv (t : Lbl S Γ L M) (b : Rgn S Γ (leaves M)) :
    Rgn.Eqv (link (M := M) (back t) (normalize b)).ssa.rgn (Rgn.sletWh (leaves M) t.fam b) :=
  (ARgn.ssa_eqv _).trans (link_normalize_eqv t b)

theorem strict_link_size (t : Lbl S Γ L M) (b : Rgn S Γ (leaves M)) :
    rgnSize (link (M := M) (back t) (normalize b)).ssa.rgn ≤
      8 * (2 + 9 * forks M + 8 * rgnSize b + (24 * labSize t + 6 * interfaceSize L)) :=
  (ssa_size _).trans (Nat.mul_le_mul_left 8 (link_normalize_size t b))

end SSA.Sharing
