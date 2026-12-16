module

public import Silmaril.SSA.RARelease.Sequence.Readback.Defs
public import Silmaril.Proofs.SSA.RARelease.Sequence.Reflection

/-! The written message itself is always readable. A hole before a
later message is exactly the obstruction to the reverse law. -/

@[expose] public section

namespace SSA.RARelease.Sequence.Proofs

open RADKL RARelease.Proofs Nom Silmaril.SSA.RAMovingFrame
variable {n : ℕ} {V X : Type} [Nominal ℕ V] {h k l : RA.WStore ℕ V} {i : Fin n} {v : V}
  {e : Event n V}

private theorem own_message (add : Adds h e k) : Acquires e.loc k e.value k := by
  obtain ⟨H, hist, msg⟩ := (has_add add).mpr (.inr rfl)
  have rd := reader add
  refine ⟨(ne_of_lt e.loc.isLt).symm, _, _, _, _, rd, hist,
    ⟨_, _, e.time, _, rfl, rfl, le_rfl, msg, rfl, rfl⟩, ?_⟩
  have sup : e.view ⊔ e.view = e.view := RA.View.ext_ts (funext fun _ => max_self _)
  rw [sup]
  apply RA.Store.ext_val
  funext j
  by_cases eq : j = n
  · subst j; rw [RA.Store.put_val_self, rd]
  · rw [RA.Store.put_val_ne _ _ eq]
    by_cases key : j = e.loc.val
    · subst j; rw [RA.Store.put_val_self, hist]
    · rw [RA.Store.put_val_ne _ _ key]

theorem eliminate [Finite V] [Nominal ℕ X] (i : Fin n) (v : V) (f : V → Prog n V X) :
    (raW ℕ V).Refines (Prog.put i v (f v)).tree (Prog.put i v (.get i f)).tree (compatible n V) := by
  rintro _ ⟨_, _, _, rep⟩ _ _ j
  apply (at_iff (owns (rep.frame j))).mpr
  rintro _ _ ⟨M, k, add, tail⟩
  exact ⟨M, k, add, v, k, own_message add, tail⟩

private theorem only_read [Finite V] (app : Appends h.val n e.loc.val) (add : Adds h e k)
    (rd : Acquires e.loc k v l) : v = e.value ∧ l = k := by
  obtain ⟨_, _, key, hist, last⟩ := (appends_step app (put_step add (.ret v))).1
  have pre := reader add
  cases key.symm.trans pre
  obtain ⟨_, hk, msg⟩ := (has_add add).mpr (.inr rfl)
  cases hist.symm.trans hk
  have keep := (read_keeps rd).2
  obtain ⟨_, _, _, _, _, key', hist', ⟨_, _, t, _, rfl, rfl, le, hit, rfl, rfl⟩, post⟩ := rd
  cases key'.symm.trans pre
  cases hist'.symm.trans hist
  have eq : t = e.time := le_antisymm (last.2 t (by simp [hit])) le
  rw [eq, msg] at hit
  cases Option.some.inj hit
  refine ⟨rfl, Subtype.ext (RA.Store.ext_val (funext fun j => ?_))⟩
  by_cases same : j = n
  · subst j
    have sup : e.view ⊔ e.view = e.view := RA.View.ext_ts (funext fun _ => max_self _)
    rw [post, RA.Store.put_val_self, sup, pre]
  · exact keep _ same

theorem introduce [Finite V] [Nominal ℕ X] (i : Fin n) (v : V) (f : V → Prog n V X)
    (owns : Owns n h) (app : Appends h.val n i.val) :
    (raW ℕ V).RefAt (Prog.put i v (.get i f)).tree (Prog.put i v (f v)).tree h := by
  apply (at_iff owns).mpr
  rintro x l ⟨M, k, add, u, w, rd, tail⟩
  obtain ⟨eq, rfl⟩ := only_read app add rd
  change u = v at eq
  exact ⟨M, w, add, eq ▸ tail⟩

private theorem unchanged_reader [Finite V] (pre : Owns n h)
    (ref : (raW ℕ V).RefAt (readback i v).tree (forward i v).tree h)
    {M u} (add : Adds h ⟨i, v, M⟩ k) (rd : Acquires i k u l) : l.val.val n = some (.view M) := by
  obtain ⟨N, _, wr, _, rfl⟩ := (at_iff pre).mp ref _ _ ⟨M, k, add, u, l, rd, rfl, rfl⟩
  have same := unique_hist (.cons add .nil) (.cons wr .nil) (fun _ _ => rfl) (read_keeps rd).2
  have eq := congrArg Event.view (List.cons.inj same).1
  change M = N at eq
  subst M
  exact reader wr

theorem necessary [Finite V] {c μ a} (rep : Represents (n := n) c μ a h)
    (ref : (raW ℕ V).RefAt (readback i v).tree (forward i v).tree h) : Appends h.val n i.val := by
  obtain ⟨H, key, data⟩ := rep.cells i
  refine ⟨_, H, rep.reader, key, fun t gt vacant s present => ?_⟩
  by_contra! le
  have lt : t < s := lt_of_le_of_ne le (fun eq => present (eq ▸ vacant))
  obtain ⟨⟨u, U⟩, msg⟩ := Option.ne_none_iff_exists'.mp present
  obtain ⟨m, _, loc, tm, _, pub⟩ := (data _ _ _).mp msg
  have stamp' : U.ts i.val = s := by rw [← pub, at_key]; simpa [Msg.time, loc] using tm
  let M := (encodeView c a).set i.val t
  obtain ⟨k, add⟩ := issue rep.reader key gt vacant v
  have hit : Has h (⟨i, u, U⟩ : Event n V) := ⟨H, key, by simpa [Event.time, stamp']⟩
  obtain ⟨K, hist, old⟩ := (has_add add).mpr (.inl hit)
  let w := (k.val.put i.val (some (.hist K))).put n (some (.view (M ⊔ U)))
  have rd : RA.Out n i.val (RA.readF i.val) k.val u w :=
    ⟨(ne_of_lt i.isLt).symm, _, _, _, _, reader add, hist,
      ⟨M, K, s, U, rfl, rfl, by simpa [M], by simpa [Event.time, stamp'] using old, rfl, rfl⟩, rfl⟩
  have same := unchanged_reader (owns rep) ref add (l := ⟨w, k.wf.read rd⟩) rd
  change w.val n = some (.view M) at same
  rw [show w.val n = some (.view (M ⊔ U)) from RA.Store.put_val_self ..] at same
  have eq := congrArg (fun W : RA.View ℕ => W.ts i.val) (RA.Cell.view.inj (Option.some.inj same))
  simp [M, stamp', max_eq_right le, lt.ne'] at eq

end SSA.RARelease.Sequence.Proofs
