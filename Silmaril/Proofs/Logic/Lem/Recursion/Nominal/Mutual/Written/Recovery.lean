module

public import Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Recovery
import Silmaril.Proofs.Logic.Lem.Recursion.Nominal.Mutual.Recovery

public section
namespace Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Proofs
open Core Elaboration
variable {P : Datatype.Adapter.Prepared} {r q : Elaboration.Rules} {t : Surface.Target} {want : Elaboration.Key → Bool}

theorem origin {a : Family} {s bs} (rows : Rows a s bs) (i : a.Id) (c : a.G.Tag i) :
    ∃ j : Fin bs.length, RHSAt (a.fn i) (bs.get j) (rows.rhs i c) := by
  cases rows with
  | matched m _ =>
    let z := m i
    obtain ⟨loc, e, written, _⟩ := z.form.written
    refine ⟨z.index, ?_⟩
    rw [written, ← z.name]
    exact .matched (List.get_mem ..)
  | split _ eqs _ _ =>
    let z := eqs i c
    refine ⟨z.index, ?_⟩
    rw [z.written, ← z.name]
    exact .split

theorem union (l : Owns P r want) (h : Owns P q want) (eq : r.target = q.target) : Owns P (r.union q eq) want := by
  intro w s loc ts bs p v ne
  obtain ⟨dl, sl⟩ := l w s loc ts bs p v ne
  obtain ⟨dh, sh⟩ := h w s loc ts bs p v ne
  exact ⟨fun a => a.elim dl dh, fun cs a => a.elim (sl cs) (eq.symm ▸ sh cs)⟩

theorem standard (p : Lem.Standard.Prepared t) : Owns p.groups p.rules want := by
  intro w s loc ts bs u v ne
  obtain ⟨dir, st⟩ := Mutual.Proofs.standard_excludes p w s loc ts bs u v ne
  exact ⟨dir, fun cs h => (st cs h).elim⟩

private theorem exact_rhs {s d} {x : Layout P t s d} {w : Elaboration.Frame} {b : x.Terms w.frag}
    (e : Retained x w b) (h : x.family.G.Realizes w.types) :
    ∃ trees : Trees x.rows w.lookup (Labels.Form s.visible), ∀ δ f,
      Equations trees w.runtime δ (Labels.meaning δ) h f ↔ f = (x.code b).run δ w.runtime h := by
  cases e with
  | read u on v _ _ map _ cert =>
    refine ⟨cert.trees, fun δ f => ?_⟩
    exact cert.equations_iff (u.dataLaw on) (u.listsLaw on) map (Labels.realizes _ (u.dataLaw on) δ) h f

theorem linked {D fs k} {b : DevelopmentWith r D fs} (l : Mutual.Site b k) (ok : Owns P r want) (selected : want k) :
    Nonempty (Solution l P) := by
  obtain ⟨w, job, ext, _⟩ := b.installed l.job
  obtain ⟨u, hu, rules⟩ := job.justified
  have same := Option.some.inj (hu.symm.trans ((job.extension.comp ext).rules_eq.symm.trans b.files.extension.rules_eq))
  subst u
  obtain ⟨no, step⟩ := ok w.frame l.scope l.loc l.ts l.bs l.pub job.world.frame l.keys
  obtain ⟨cs, proof, lowered⟩ := rules.resolve_left no
  obtain ⟨x, terms, h, pub, rfl, _, imp, lib, ⟨exports⟩, cert⟩ := step _ proof
  have mem := l.member
  rw [pub] at mem
  obtain ⟨name, nameIn, key⟩ := List.mem_map.mp mem
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp nameIn
  let g : Mutual.Linked l P :=
    ⟨x, i, key, pub, w, job.extension.comp ext, terms, (x.all_iff terms).mp lowered, h, imp, lib, exports.after ext⟩
  obtain ⟨trees, rhs⟩ := exact_rhs (cert (List.any_eq_true.mpr ⟨_, l.member, selected⟩)) h
  exact ⟨⟨g, trees, fun δ f => (rhs δ f).trans (by erw [g.exports.unique δ]; rfl)⟩⟩

end Silmaril.Logic.Lem.Recursion.Nominal.Mutual.Written.Proofs
