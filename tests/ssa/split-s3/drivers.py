"""Specialize the earlier SSA compiler and kernel checks in temporary storage."""

from split import STEMS, prior


def driver(key, expected):
    data = (prior.HERE / (key + ".lean")).read_bytes()
    prior.require(prior.digest(data) == expected, "Changed free-shown " + key)
    return data.decode().replace("KrishnaswamiFreeShown", "KrishnaswamiSplitS3")


def audit():
    code = driver("Audit", "4827c850e7b5152c65b0dae228a078f9eec7ab83fb3dd53331eb6b890836716d")
    code = code.replace("#[`SSA.SC.Pool.LzSt.shown]", "#[`SSA.SC.Pool.FwdAtW]")
    code = code.replace("360 && expected.size == 242", "262 && expected.size == 75")
    code = code.replace("(`SSA.Ve2a996fe)", "(`SSA.Vf590ad4c)")
    # Compute dependency impact across the entire project. Test exact coverage
    # only in the eight original stems for which this edition supplies owners.
    stems = ", ".join("`SSA.SC.Thread." + m for m in STEMS)
    code = code.replace("  for n in located.toList do", f"""  for n in located.toList do
    let some owner := env.getModuleIdxFor? n | throw <| IO.userError s!"No owner for {{n}}"
    unless [{stems}].contains env.header.moduleNames[owner.toNat]! do continue""")
    # Compare uses of all named SSA theorems, including projections. As in
    # the earlier checker, count each header and its hidden proof just once.
    return code.replace("  for s in ← IO.FS.lines lemmas do", """  for data in env.header.moduleData do
    for c in data.constants do
      if c.isTheorem && c.name.getRoot == `SSA && !c.name.isInternal then
        keys := keys.insert c.name (f c.name)
  for s in ← IO.FS.lines lemmas do""")


def replay():
    code = driver("Replay", "fb55a3882b6952d61b9593d8a1b5719d7b759ce7f884aa6b4a847303d026c6fd")
    code = code.replace("ns := `SSA.Ve2a996fe", "ns := `SSA.Vf590ad4c")
    code = code.replace("«free-shown»", "«split-s3»")
    # Replay the two released observer clients alongside the new witnesses.
    code = code.replace("private def cases :=", """private def oldCases := `tests.ssa.«free-shown».Cases
private def oldClients := `tests.ssa.«free-shown».Clients
private def cases :=""")
    code = code.replace("{module := clients}]", "{module := clients}, {module := oldCases}, {module := oldClients}]")
    code = code.replace("[cases, clients].contains", "[cases, clients, oldCases, oldClients].contains")
    code = code.replace("97 && expected.toList.length == 358", "9 && expected.toList.length == 92")
    start, end = code.index("  for (s, owner)"), code.index("    unless roots.toList.any")
    code = code[:start] + """  for (s, owner) in [(`Tests.entryStrong, cases), (`Tests.entryWeak, cases),
      (`Tests.returnsHere, cases), (`Tests.fixedKey, cases), (`Tests.historicalDuplicate, cases),
      (`Tests.noWeak, cases), (`Clients.entryPrivate, clients), (`Clients.noForeignCopy, clients),
      (`Clients.weakTarget, clients), (`Clients.moveIffWeak, clients)] do
""" + code[end:]
    start, end = code.index("  for n in [`SSA.V2a3fbcd1"), code.index("    unless all.contains n")
    return code[:start] + """  for n in [`SSA.Ve2a996fe.SC.Pool.FwdAt, `SSA.Ve2a996fe.SC.Pool.LzSt.shown,
      `SSA.Ve2a996fe.SC.Pool.BackInv, `SSA.Ve2a996fe.SC.Pool.PreStart, `SSA.Vc314fd3e.SC.Pool.FwdHyp,
      `SSA.V79f482db.SC.Pool.CopyKept, `SSA.Ve4af7af9.SC.Pool.TakesOut] do
""" + code[end:]
