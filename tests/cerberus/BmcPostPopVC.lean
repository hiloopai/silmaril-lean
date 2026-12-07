module

import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Defs
meta import Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC.Defs

open Silmaril.Cerberus.Bmc.GlobalScalarInit.TypedBranch.Skeleton.PostPopVC

private def captured := decode (include_str "fixtures/global-reader-branch-post-pop-vc-slice-v1.sexp")

#guard (captured.map fun c => (check c, c.slot, c.body.length, c.memory.length)) ==
  some (true, 1315, 25, 0)

private def changed (f : Capture → Capture) := captured.map (check ∘ f)

private def onInstalled (c : Capture) (root : BoolTerm) : Capture :=
  {c with terms := c.terms.mapIdx (fun i t => if i == c.installed then root else t)}

-- Synthetically substitute another Boolean reference for the tracker or payload.
#guard changed (fun c => {c with tracker := c.payload}) == some false
#guard changed (fun c => {c with payload := c.body.headD c.payload}) == some false
#guard changed (fun c => onInstalled c (.implies c.payload c.tracker)) == some false

-- Change one restored slot without changing the queue length.
#guard changed (fun c => {c with postPop := c.payload :: c.postPop.drop 1}) == some false
#guard changed (fun c => {c with slot := c.slot - 1}) == some false
