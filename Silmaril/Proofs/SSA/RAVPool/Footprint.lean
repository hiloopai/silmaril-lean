module

public import Silmaril.Proofs.SSA.RAVPool.Transfer

public section

namespace SSA.RAV.OpenPool.Proofs

open Pool Nom SepAlg
open scoped ProdAlg

variable {A : Type} [DecidableEq A] [Infinite A] {S : ActSig.{0}}
  {W U F X : Type} [NomSepAlg A W] [NomSepAlg A U] [Nominal A F]
  {s : Cfg A S W F X} {g : Part A W F} {a : A}

/-- A slot update on parts is a point update on their memory coordinates. -/
private theorem update {s' : Cfg A S W F X} {g' : Part A W F} {i : Slot A} {p : Part A W F}
    (he : s'.part g' = Function.update (s.part g) i p) :
    footprint s' g' = Function.update (footprint s g) i p.1 := by
  funext j
  by_cases e : j = i <;> simp [footprint, he, e]

theorem tok (s : Cfg A S W F X) (t : A) : (s.tokPart t).1 = emp := by
  unfold Cfg.tokPart
  cases s.tok.val t <;> rfl

theorem setThr (c : Tree (thrSigF A F S).R X) (p : Part A W F) :
    footprint (s.setThr a c p) g = Function.update (footprint s g) (.thr a) p.1 :=
  update (Cfg.part_setThr s g a c p)

theorem dropThr :
    footprint (s.dropThr a) g = Function.update (footprint s g) (.thr a) emp :=
  update (Cfg.part_dropThr s g a)

theorem putOut (x : X) (p : Part A W F) :
    footprint (s.putOut a x p) g = Function.update (footprint s g) (.out a) p.1 :=
  update (Cfg.part_putOut s g a x p)

theorem dropOut :
    footprint (s.dropOut a) g = Function.update (footprint s g) (.out a) emp :=
  update (Cfg.part_dropOut s g a)

theorem setRest (r : Part A W F) :
    footprint (s.setRest r) g = Function.update (footprint s g) (.rest) r.1 :=
  update (Cfg.part_setRest s g r)

theorem thIns (e : F × ThrE (Part A W F)) :
    footprint (s.withTbl (s.toTbl.thIns a e)) g = Function.update (footprint s g) (.ent a) e.2.part.1 :=
  update (Cfg.part_thIns s g a e)

theorem lkIns (e : F × LockE (Part A W F)) :
    footprint (s.withTbl (s.toTbl.lkIns a e)) g = Function.update (footprint s g) (.lock a) e.2.part.1 :=
  update (Cfg.part_lkIns s g a e)

theorem thDel :
    footprint (s.withTbl (s.toTbl.thDel a)) g = Function.update (footprint s g) (.ent a) emp :=
  update (Cfg.part_thDel s g a)

theorem lkDel :
    footprint (s.withTbl (s.toTbl.lkDel a)) g = Function.update (footprint s g) (.lock a) emp :=
  update (Cfg.part_lkDel s g a)

theorem setTok (Q : F) :
    footprint (s.setTok a Q) g = footprint s g := by
  rw [update (Cfg.part_setTok s g a Q)]
  apply Function.update_eq_self_iff.mpr
  exact (tok s a).symm

theorem dropTok :
    footprint (s.dropTok a) g = footprint s g := by
  rw [update (Cfg.part_dropTok s g a)]
  apply Function.update_eq_self_iff.mpr
  exact (tok s a).symm

theorem changeEnv (s : Cfg A S W F X) (g g' : Part A W F) :
    footprint s g' = Function.update (footprint s g) .env g'.1 :=
  update (Cfg.part_env s g g')

end SSA.RAV.OpenPool.Proofs
