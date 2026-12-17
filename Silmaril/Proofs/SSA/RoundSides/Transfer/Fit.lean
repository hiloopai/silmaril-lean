module

public import Silmaril.SSA.RoundSides.Transfer.Defs
import Silmaril.SSA.Krishnaswami.Thread.PoolFit.Thms

/-! Fitting configurations in Krishnaswami's SC model. -/

namespace SSA.Pool.RoundSides.Transfer.Proofs

open Nom SepAlg
open scoped Pointwise ProdAlg

local instance : SepAlg Resource := NomSepAlg.toSepAlg Nat
local instance : SepAlg (Tok Nat Formula) := NomSepAlg.toSepAlg Nat
local instance : SepAlg (FMap Nat (LCell Formula) × FMap Nat (Excl Formula)) := NomSepAlg.toSepAlg Nat

@[expose] public section

abbrev Config := Cfg Nat sig (Heap Nat) Formula PUnit
abbrev locks : Tbl Nat (Heap Nat) Formula := Tbl.nil.lkIns 2 (emptyPost, .free (@emp Resource (NomSepAlg.toSepAlg Nat)))
abbrev withId (t : Nat) (Q : Formula) (e : ThrE Resource) : Tbl Nat (Heap Nat) Formula :=
  locks.thIns t (Q, e)
noncomputable abbrev waiting (c : Code) (t : Nat) (Q : Formula) (e : ThrE Resource) :=
  Cfg.one (withId t Q e) 0 c (hdl (Heap Nat) t Q) none

abbrev collected : Resource := (dataPart.1, keyPart.2)
abbrev issued (t : Nat) (Q : Formula) (r : Resource) : Resource :=
  (r.1, (hdl (Heap Nat) t Q).2.1, r.2.2)

theorem combined : @Join Resource (NomSepAlg.toSepAlg Nat) dataPart keyPart collected :=
  ⟨join_emp _, join_comm (join_emp _)⟩

theorem addRun (t : Nat) (Q : Formula) :
    @Join Resource (NomSepAlg.toSepAlg Nat) collected (runTok (Heap Nat) t Q) (frame dataPart.1 t Q) :=
  ⟨join_emp _, join_emp _, join_emp _, join_comm (join_emp _)⟩

private theorem nil_agree : (Tbl.nil : Tbl Nat (Heap Nat) Formula).Agree emp := by
  constructor <;> simp [Tbl.nil, emp]

private theorem nil_good : (Tbl.nil : Tbl Nat (Heap Nat) Formula).Good Std.Fml.sem := by
  constructor <;> simp [Tbl.nil]

private theorem lock_good : locks.Good Std.Fml.sem := by
  refine nil_good.lkIns _ _ (Std.precise _) ?_
  intro r eq
  cases eq
  rfl

private theorem insert_empty {β : Type} (a : Nat) (v : β) :
    FMap.empty.insert a v = FMap.single a v := by
  apply FMap.ext_val
  funext b
  by_cases eq : b = a <;> simp [eq]

theorem initial_fit : FitsAt Std.Fml.sem start (script.frame 0) (issued 1 dataPost (script.frame 0)) := by
  have ha := nil_agree.thIns 1 dataPost
  have ag : start.toTbl.Agree (issued 1 dataPost (script.frame 0)) := by
    change start.toTbl.Agree (emp, FMap.empty.insert 1 ⟨dataPost⟩, FMap.empty,
      FMap.empty.insert 1 ⟨dataPost⟩) at ha
    rw [insert_empty] at ha
    exact ha
  refine ⟨?_, ag, nil_good.thIns _ _ (by simp), Finset.disjoint_empty_right _⟩
  have slots : start.slots = {.rest, .thr 0, .env, .ent 1} := by
    simp [Cfg.slots, start, Cfg.one, tokOne, Tbl.nil, Tbl.thIns]
    decide
  have j : Join donor (script.frame 0) (issued 1 dataPost (script.frame 0)) :=
    ⟨join_emp _, join_emp _, join_comm (join_emp _)⟩
  rw [slots]
  refine .insert (by decide) ?_ (join_comm (join_emp _))
  refine .insert (by decide) ?_ j
  refine .insert (by decide) ?_ (join_emp _)
  exact .insert (by decide) .empty (join_emp _)

private theorem product (c : Code) (a : Nat) (Q : Formula) (e : ThrE Resource) {g r : Resource}
    (j : Join g e.part r) (empty : r.2.1 = emp) :
    BigJoin ((waiting c a Q e).part g) (waiting c a Q e).slots (issued a Q r) := by
  have slots : (waiting c a Q e).slots = {.rest, .lock 2, .thr 0, .env, .ent a} := by
    simp [Cfg.slots, waiting, Cfg.one, tokOne, withId, locks, Tbl.nil, Tbl.thIns, Tbl.lkIns]
    ext; simp; tauto
  have k : Join (hdl (Heap Nat) a Q) r (issued a Q r) :=
    ⟨join_comm (join_emp _), by rw [empty]; exact join_emp _, join_comm (join_emp _)⟩
  rw [slots]
  refine .insert (by simp) ?_ (join_comm (join_emp _))
  refine .insert (by simp) ?_ (join_comm (join_emp _))
  refine .insert (by simp) ?_ k
  refine .insert (by simp) ?_ j
  have eq : (waiting c a Q e).part g (.ent a) = e.part := by
    simp [Cfg.part, waiting, Cfg.one, withId, Tbl.thIns]
  exact .insert (by simp) .empty (by rw [eq]; exact join_emp _)

theorem running_fit (h : Heap Nat) (c : Code) (a : Nat) (Q : Formula) :
    FitsAt Std.Fml.sem (waiting c a Q .running) (frame h a Q) (issued a Q (frame h a Q)) := by
  refine ⟨product c a Q .running (join_emp _) rfl, ?_, lock_good.thIns _ _ (by simp),
    Finset.disjoint_empty_right _⟩
  constructor
  · intro b
    by_cases eq : b = a <;> simp [hdl, waiting, Cfg.one, withId, locks, Tbl.nil, Tbl.thIns, Tbl.lkIns, eq]
  · intro b
    by_cases eq : b = 2 <;>
      simp [frame, keyPart, cell, waiting, Cfg.one, withId, locks, Tbl.nil, Tbl.thIns, Tbl.lkIns,
        LockE.isHeld, eq]
  · intro b R hb
    by_cases eq : b = a <;> simp [waiting, Cfg.one, withId, locks, Tbl.nil, Tbl.thIns, Tbl.lkIns, eq] at hb
    subst b
    subst R
    exact FMap.val_single_self _ _
  · intro b R p hb
    by_cases eq : b = a <;> simp [waiting, Cfg.one, withId, locks, Tbl.nil, Tbl.thIns, Tbl.lkIns, eq] at hb

theorem stopped_fit (c : Code) (a : Nat) (Q : Formula) {g r : Resource}
    (j : @Join Resource (NomSepAlg.toSepAlg Nat) g r collected) (sat : r ∈ Std.Fml.sem Q) :
    FitsAt Std.Fml.sem (waiting c a Q (.stopped r)) g (issued a Q collected) := by
  refine ⟨product c a Q (.stopped r) j rfl, ?_, lock_good.thIns _ _ (by simpa using sat),
    Finset.disjoint_empty_right _⟩
  have ag := (running_fit dataPart.1 c a Q).agree.thStop (FMap.val_insert_self _ _ _) r
  have erase : (FMap.single a (⟨Q⟩ : Excl Formula)).erase a = FMap.empty := by
    apply FMap.ext_val
    funext b
    by_cases eq : b = a <;> simp [eq]
  simpa [issued, collected, frame, keyPart, cell, runTok, waiting, Cfg.one, withId, Tbl.thIns,
    FMap.insert_insert, erase] using ag

end
end SSA.Pool.RoundSides.Transfer.Proofs
