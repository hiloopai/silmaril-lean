module

public import Silmaril.Proofs.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Typing
import Silmaril.SSA.MemoryDialects.Typed.Thms

public section
namespace Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs

open _root_.SSA _root_.SSA.Std _root_.SSA.Ref _root_.SSA.Nom _root_.SSA.SepAlg
open Silmaril.X86.MemoryModel.Tso (Byte)
open scoped ProdAlg
noncomputable section

variable {Γ : Ctx sig} {l : Vars Γ} {j : Job} {n : Nat}

open Silmaril.SSA.SeparationInstitution.ReleaseAcquire (Start)
open Silmaril.X86.MemoryModel.Tso (Mem)
open Silmaril.SSA.RangeCSL (In)
variable {γ : (model Nat).env Γ} {s : Start Nat} {m : Mem}

open Silmaril.SSA.SeparationInstitution
open ReleaseAcquire (entry Discharged)

private theorem cells (a : Layout l j n γ) (v : Nat → Byte) (b : Byte)
    (p : LPart Nat (Heap Nat) (thr Nat).Fml) :
    p ∈ (((ranges l j v n).assn.star (cellF (l j.peer) b.toNat).assn).star
      (Ref.obsA (thr Nat) Γ ⊤ ∅)).sat γ ↔
      ∃ h, Split j n v b h ∧ p = (statePart h, Obs.obs ⊤ ∅) := by
  rw [ranges, fml_star_assn _ _ 0 0 0, cellF_assn]
  let _ : SepAlg Piece := (inferInstance : NomSepAlg Nat Piece).toSepAlg
  let _ : SepAlg (Tok Nat (thr Nat).Fml) := (inferInstance : NomSepAlg Nat (Tok Nat (Fml Nat))).toSepAlg
  constructor
  · rintro ⟨z, o, ⟨q, t, ⟨x, y, ⟨hx, ox⟩, ⟨hy, oy⟩, xy⟩, ⟨ht, et, ot⟩, qt⟩, ⟨eo, oo⟩, zo⟩
    have xs := (Bytes.meaning a.src _).mp hx
    have ys := (Bytes.meaning a.dst _).mp hy
    rw [mem_pt, a.peer, val_numT] at ht
    have eq := xy.1
    rw [xs, ys] at eq
    have ej := qt.1.1
    rw [ht] at ej
    refine ⟨z.1.1, ⟨q.1.1, eq.1, ej⟩, ?_⟩
    have tq : q.1.2 = emp := join_func eq.2 (join_emp _)
    have tz := qt.1.2
    rw [tq, et] at tz
    have oq := xy.2
    rw [ox, oy] at oq
    have oz := qt.2
    rw [join_func oq (join_emp _), ot] at oz
    have zp := zo.1
    rw [eo] at zp
    have op := zo.2
    rw [join_func oz (join_emp _), oo] at op
    exact Prod.ext ((join_func zp (join_emp _)).trans (Prod.ext rfl (join_func tz (join_emp _))))
      (join_func op (join_comm (join_emp _)))
  · rintro ⟨h, ⟨c, hj, jk⟩, rfl⟩
    refine ⟨(statePart h, emp), (emp, Obs.obs ⊤ ∅), ?_, ⟨rfl, rfl⟩, ⟨join_emp _, join_comm (join_emp _)⟩⟩
    refine ⟨(statePart c, emp), (statePart (Heap.single j.peer (SchedulerRA.value b)), emp),
      ?_, ⟨?_, rfl, rfl⟩, ⟨⟨jk, join_emp _⟩, join_emp _⟩⟩
    · exact ⟨(statePart _, emp), (statePart _, emp), ⟨(Bytes.meaning a.src _).mpr rfl, rfl⟩,
        ⟨(Bytes.meaning a.dst _).mpr rfl, rfl⟩, ⟨⟨hj, join_emp _⟩, join_emp _⟩⟩
    · rw [mem_pt, a.peer, val_numT]; rfl

theorem pre_iff (a : Layout l j n γ) (h : Heap Nat) :
    h ∈ entry ((pre l j n).sat γ) ↔ Split j n j.before (j.before j.peer) h := by
  rw [pre, ← star_assoc]
  unfold entry
  rw [Set.mem_ofPred_eq, cells a]
  constructor
  · rintro ⟨g, hg, e⟩
    have : h = g := congrArg (fun p => p.1.1) e
    rwa [this]
  · exact fun hh => ⟨h, hh, rfl⟩

theorem post_iff (a : Layout l j n γ) (p : LPart Nat (Heap Nat) (thr Nat).Fml) :
    p ∈ (post l j n).sat (γ, .unit) ↔
      ∃ h, Split j n (copied j) j.put h ∧ p = (statePart h, Obs.obs ⊤ ∅) := by
  rw [post, star_assoc, star_comm (Ref.obsA ..)]
  exact cells a _ _ p

theorem total (i : Input l j n γ s m) :
    RAModelBridge.Total s.root (source l j n γ s) s.frame
      (SSA.Machine.plus (postD (.arr .unit (post l j n) Fx.one) γ (Obs.obs ⊤ ∅))) := by
  obtain ⟨h, sp, adm⟩ := i.owned
  have valid := Concurrent.region_tot.mpr
    (Silmaril.SSA.MemoryDialects.Typed.standard_valid (derived .tot l j n).toCDer)
  have hd : Discharged (.arr .unit (post l j n) Fx.one) γ := by
    intro x p O hp
    obtain ⟨_, _, eq⟩ := (post_iff i.layout _).mp hp
    exact (Obs.obs.inj (congrArg Prod.snd eq)).2
  exact ReleaseAcquire.runs_iff.mp (ReleaseAcquire.region valid γ (fun _ => hd)) s h ((pre_iff i.layout h).mpr sp) adm

end
end Silmaril.Machine.MemInterface.V2.Sail.RangeOwnership.Copy.Proofs
