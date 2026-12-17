"""Check a complete, injective comparison against a frozen SSA-v2 inventory."""

import argparse
from collections import defaultdict, deque
from hashlib import sha256
from pathlib import Path
import sys
from typing import NamedTuple


HELPERS = "b5eb0852210541e12603a8a1b15216a9d6053f2d950986d90223aebb80069852"


class Inventory(NamedTuple):
    names: int
    definitions: int
    constants: int
    occurrences: str
    dependencies: str
    tags: int = 112
    helpers: str = HELPERS


PINS = {
    "1d6c8bd4": Inventory(
        20216, 3206, 35941,
        "55c66638bfd4d3dfdcac24e2fd3d560654d4300a0ada5f29e1faacb45358528c",
        "9bc8cd7bffc823969620e27b4c17969140478471aa1f456a66a479219751b367",
    ),
    "2cf150ea": Inventory(
        20301, 3211, 36052,
        "2efe45782d5ca243c780eed431e1f417f48ed0c4115dcb5c9014cd5e3370b788",
        "c6bc60d7be2a044fd9ca474436c916418b8b0524f8744a2cda5f472e02ba3d2a",
    ),
    "a743ddf4": Inventory(
        20308, 3214, 36059,
        "f39baa84b594fef821c27a883cf2b77ddcceccc109a0310d3faa07bfa25d62ec",
        "526ac4b0e775e0a1ff1cd636ef28de20149dc050b694921d2008bfbddadb638b",
    ),
    "48b69ab8": Inventory(
        20308, 3214, 36059,
        "941af164c5ac89e0dc9c0979e6cf37f5ed0950a84f89ceeda70052307d9d553d",
        "df88e4e6afa2828c303ceec1166805d2b0990efee2cd0db06c49d8f5032ae011",
    ),
    "f103e7f4": Inventory(
        20386, 3226, 36143,
        "278211948295368335e577468b79fd4da32761f091379a4b2369e81823cbe46d",
        "1d88807aac19a1aee9db8422677b7ecaa39f14b5dc049117e5963c11a3718665",
    ),
    "dc3d3179": Inventory(
        20625, 3276, 36551,
        "e55cc417c0c11ee51a17cfadffe738a2a5cefd5e4dc3e94826b54d599cd67193",
        "96741feb4cd92596e6a7641609797315c754441f47cdf68ad00bc1925ed3f6ca",
        tags=113, helpers="1743a14ae90f9db749ced08c3271863e6db7ae3062d2c225a94304f87fbe8ed2",
    ),
    "1eb1e67f": Inventory(
        20637, 3277, 36563,
        "80db3d1b41ed6445ec3e1a527cf783bed5e03712809a38a8bf7ce8a83b47f239",
        "78cd522e745e84e533fbb2ca3f97d456cce4b355389913eb700de19485265f99",
        tags=113, helpers="1743a14ae90f9db749ced08c3271863e6db7ae3062d2c225a94304f87fbe8ed2",
    ),
    "93091d3d": Inventory(
        20640, 3278, 36566,
        "ce87c1c087c3c7bdd1c045e5b9d631f4b131e041d62ca3c2376c3f1c4ff74b97",
        "9f1ba06158d0a5247436838e292146140b2b14072590a51d4de72d38e02968cf",
        tags=113, helpers="1743a14ae90f9db749ced08c3271863e6db7ae3062d2c225a94304f87fbe8ed2",
    ),
    "c89fc0e2": Inventory(
        20648, 3278, 36574,
        "85f3b003fadce8907b7151bb4721a30ce8d7fe432309bdef76867c71b7398f8a",
        "0d494dd41e9c2988d8eaa60c383c32166df1dc2cfd3be70bb39efd18ca397057",
        tags=113, helpers="1743a14ae90f9db749ced08c3271863e6db7ae3062d2c225a94304f87fbe8ed2",
    ),
    "75aa5910": Inventory(
        20651, 3278, 36577,
        "265a2e507dab9b164849afae3144d26c7737642333d83708feaa843fb27b9af8",
        "47b3b2e7d1ab79613981eef7b5a37930670799a2e4eacc754995c3a8bc880360",
        tags=113, helpers="1743a14ae90f9db749ced08c3271863e6db7ae3062d2c225a94304f87fbe8ed2",
    ),
    "2a3fbcd1": Inventory(
        20753, 3291, 36734,
        "fc9fc265e9cf4268e81352d30b38493aca978a6193799f909ff78ac975798e0c",
        "7e7cee27a5e1179c8c36de75c1cb6108a93d4e33a14ff63e0dacbf22e0585039",
        tags=113, helpers="1743a14ae90f9db749ced08c3271863e6db7ae3062d2c225a94304f87fbe8ed2",
    ),
    "35c1ddb8": Inventory(
        20836, 3300, 37009,
        "90bb37e6a3bce4df04533775c95eea0f913645a8e6fbdc38d287e6773f317f7e",
        "d26e752ace5ee23af88a1ab77e275732e5440eb38cc3ef4044dce8a6038d44c2",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "4648594c": Inventory(
        20837, 3302, 37012,
        "3dbc233c59fa7b765c756bd924bc505863f523e1734856b824e1217e047c615c",
        "4872b07b9be406add633c0e7e28703bfc129f6f2a790998fd7f944ffa35adf90",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "292a0645": Inventory(
        20905, 3308, 38193,
        "e365e0d13a6790dab75bf8c13767dca70ac98a14f8c19c3276e068bcc0867d82",
        "529918b6efd51c168f389119bebcf67a57c6df6679d72e84bd796d06519d0a11",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "2e3b0cdc": Inventory(
        20959, 3309, 38291,
        "06417d4788099e07840a8d6c26e6255d08733e8466c616410269faea18381f8c",
        "b508d4fd5221d4a421b8f748abdb051d95647864e8f112c4a931554baf9ef429",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "dd41cec8": Inventory(
        21075, 3316, 38057,
        "e79d1bc623e5783cbfd91cceeaa3fbfad180ebedea41fb8f1d6293a48417d9da",
        "055bcf18042f41b7d46031efaccc8ba1463923d67937da56b77730cc8c4d4153",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "6807f849": Inventory(
        21141, 3318, 38154,
        "213651acd9d0ce42485d24e1aebd229d1e4d1a4aa17cb6058059d8042d7ac0ef",
        "c03948867bd159ecb558d7595c21beb599d5ff7750b5de43f0405c3a3f27d1eb",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "710257e1": Inventory(
        21146, 3319, 38166,
        "a60f00997bbeb4081580fe3a038a893e2630c9b4643900a3d95ccfb40bf1529b",
        "00124083c2f2abf9c543f53a05c626db67386e6d634e34eda28169caaab77285",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "9a240ab8": Inventory(
        21212, 3332, 38255,
        "ef036a75171fcf41b49b892e804c5a1da173845eb67428711e9f354ad88501e3",
        "ded17fb82b4e5372fd1b12e8fed3d634bbd43446dc17c1f94a8238f89ec9269b",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "c5ae4fbf": Inventory(
        21230, 3337, 38278,
        "7540d9119e39b5cbb874dc04727eec39240e7f7562d3e85d26898d50039692eb",
        "9990dcb55c651204185c58b4d88a2fb7de05852773a8700312cb39d4022c7578",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "5da8f37b": Inventory(
        21232, 3337, 38281,
        "3b16fef4c537efe7feb8b95eb6ba61c18499368c86118f4ce15535c055cbe579",
        "fcf525cdf1e2759962f2aef1403d67935b934892e4c2f566cf3fcd8c0d1a329d",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "c314fd3e": Inventory(
        21239, 3338, 38333,
        "c47103ed50f53a86c55620f600910e438259f7a0dec8fc769ef56ffaed017df8",
        "877cb9213a8b1ee5aa7e71c0dff37f2c8e2901c7fcec68dd4061f6b11c96efcd",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "e4af7af9": Inventory(
        21312, 3342, 38450,
        "9882c2368feffdb5cc4a73e5909e1e4022f47e00c6ef97e1d2dc7146aeecc8dc",
        "dc0212fa8fc380256bd721348e511f74f6fb5a29662063e39dbe23010eb6ce1f",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "eacde6ef": Inventory(
        21337, 3343, 38502,
        "b795a7cb851d32c5d837abd07ebbbf5a4b92d9632a17496d5d4a2d75b03653c9",
        "74f5cb24fbdf3dd8a622292b6ff2cfd7bfcdb26c9a179d176d4df7cbb1d17bcb",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "79f482db": Inventory(
        21353, 3349, 38534,
        "6f09ac038725b219e11615e21a294857a652c31c87fcf29c6430bf07a2432a6b",
        "262114ed1612de849141bc6c47637125e43adbec5eb6af2f5a6805c84a8dc1ac",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "85664de6": Inventory(
        21358, 3353, 38539,
        "404aaf2856097f8dcfd97dc8a9a262116113ac73a199da248b7d27960e29ea1b",
        "71a26ba513f1fd90005134d5285257b9e1e433e42b51e1213f19513abf1baf80",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "12a1dcfa": Inventory(
        21367, 3353, 38550,
        "8429c4e8bcaeb136fe237813da83d178766dd5f029e043ab7a7c3a6bc48179e9",
        "36183180a3d16528cbad1d2157c481eec413cbffbea720683abaf5c02f7e3eca",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "e0e5f17e": Inventory(
        21368, 3353, 38551,
        "94930bd39a8034651375936ea6b16bfe86b24e03023d03b2060a69603ebd0939",
        "936438e987025a0b3a0db916ff5dcbc155ec27915175deac9820daa24267ec75",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "c44d1a9d": Inventory(
        21369, 3353, 38552,
        "33dcb556057d3bf0bcd5cb82c30b7cbe30217c510018b3a5deba0af9f57f3e00",
        "c1c29720d19714c4b6a6254262acbca535a33d491de7553bb33a5a78ad17a869",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "2d0080c6": Inventory(
        21551, 3359, 38790,
        "cdf1131fa127ae8571a0f1639cb8f972344d78e71b3971840f7a57862351439d",
        "7deb99e57cc934fbb18944e8d1049efeae258d6a242eb506a2f2d4d6f2aaa978",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "77bedd6d": Inventory(
        21552, 3359, 38791,
        "3452a5a13842fb46f927c09b8969dbacafd406b11434f67372fcfe6d1cf5013e",
        "ad80c3ec57a6aac2185ec3348016830457fe017df0df56327bf18078007789be",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
    "4e6bef02": Inventory(
        21570, 3360, 38826,
        "08420014ea8500af64b07c86e0c602e78c063542eb0f3b263746c43e97e919ca",
        "01d3188f95467fa1822924eaefe5b2b4f292380237ec72a5b3c77b8688b25cf9",
        tags=113, helpers="df3a6c8117b3aed84e91baf79fb9471171d103e38a4a5dd3a9f43322cb4087b2",
    ),
}
EQUAL = {"same", "defeq"}
PROOF_HELPERS = {"SSA.Alg.presAct.eq_1", "SSA.Tm.up.eq_1", "SSA.Tm.up.eq_7", "SSA.Tm.up.eq_8"}


def rows(path):
    with path.open(encoding="utf-8") as data:
        for line in data:
            yield tuple(line.rstrip("\n").split("\t"))


def fingerprint(lines):
    return sha256("".join(sorted(lines)).encode()).hexdigest()


def trace_dependents(root, report, users):
    """Print one shortest source path from each affected declaration to root."""
    if root not in {row[2] for row in report}:
        raise ValueError(f"Not a compared source name: {root}")
    # Traverse through unpositioned names as well as the reported names.
    paths = {root: (root,)}
    todo = deque([root])
    while todo:
        dep = todo.popleft()
        for name in sorted(users[dep]):
            if name not in paths:
                paths[name] = (name, *paths[dep])
                todo.append(name)
    print("source_module", "line", "source", "public_module", "target",
          "type", "value", "path", sep="\t")
    for row in report:
        if row[2] in paths:
            print(*row, " -> ".join(paths[row[2]]), sep="\t")


def check(report_path, dependencies_path, pin, trace=None):
    report, generated = [], []
    for row in rows(report_path):
        (generated if row[1] == "0" else report).append(row)
    locs = ("\t".join(row[:3]) + "\n" for row in report)
    if fingerprint(locs) != pin.occurrences:
        raise ValueError("Source declarations or locations changed")
    targets, definitions, parsers = {}, set(), set()
    for _, _, name, mod, dst, sig, val in report:
        if not mod.startswith("Silmaril.SSA.") or sig not in EQUAL:
            raise ValueError(f"{name} does not match a public declaration ({sig})")
        if targets.setdefault(name, dst) != dst:
            raise ValueError(f"Ambiguous mapping for {name}")
        if val == "-":
            continue
        definitions.add(name)
        if val == "parser":
            parsers.add(name)
        elif val not in EQUAL:
            raise ValueError(f"Definition mismatch at {name} ({val})")
    if len(targets) != pin.names or len(set(targets.values())) != len(targets):
        raise ValueError("A public name is missing or reused")
    if len(definitions) != pin.definitions or parsers != {"SSA.SC.Std.tacticLg_simp_"}:
        raise ValueError("Incomplete definition comparison or unexpected parser translation")

    # Include generated constants on dependency paths and the constructors
    # of each inductive, even when the inductive's own type is unchanged.
    names, edges = set(), []
    tags = set()
    users = defaultdict(set)
    for name, *refs in rows(dependencies_path):
        names.add(name)
        if trace is not None:
            for ref in refs:
                users[ref].add(name)
        if name == "SSA.Ref.CRule":
            tags.update(ref.removeprefix("SSA.Ref.CRule.") for ref in refs
                        if ref.startswith("SSA.Ref.CRule."))
        edges.append("\t".join([name, *sorted(set(refs))]) + "\n")
    if len(names) != pin.constants or targets.keys() - names:
        raise ValueError("Incomplete source dependency graph")
    if fingerprint(edges) != pin.dependencies:
        raise ValueError("Source dependency edges changed")

    # Check the generated tables against the source rule enumeration.
    # They have no source ranges and must map to additional public names.
    roots = {"SSA.Ref.CDerOn", "SSA.Ref.CStep"}
    expected = roots | {family + "." + tag for family in roots for tag in tags}
    rules = [row for row in generated if row[2] in expected]
    actual = {row[2] for row in rules}
    if len(tags) != pin.tags or actual != expected or len(rules) != len(expected):
        raise ValueError("Generated constructors do not match the rule enumeration")
    if actual & targets.keys() or actual - names:
        raise ValueError("Expected additional declarations in the source dependency graph")
    for src, line, name, mod, dst, sig, val in rules:
        if (src != "SSA.Generic.Calculus.Conc.MetaRules" or line != "0"
                or not mod.startswith("Silmaril.SSA.") or sig not in EQUAL or val != "-"):
            raise ValueError(f"Rule mismatch at {name}")
        targets[name] = dst
    # Lean compares these recursively, including recursor reduction rules.
    # Pin the resulting inventory separately from the raw source graph.
    helpers = []
    for src, _, name, mod, dst, sig, val in generated:
        if name in expected:
            continue
        prefix = "Silmaril.Proofs.SSA." if name in PROOF_HELPERS else "Silmaril.SSA."
        if (name in targets or name not in names or not mod.startswith(prefix)
                or sig not in EQUAL or val not in EQUAL | {"-", "recursor"}):
            raise ValueError(f"Helper mismatch at {name} ({sig}, {val})")
        kind = "definition" if val in EQUAL else ("theoremDecl" if val == "-" else val)
        helpers.append(f"{src}\t{name}\t{kind}\n")
        targets[name] = dst
    if fingerprint(helpers) != pin.helpers:
        raise ValueError("Incomplete or changed transitive helper comparison")
    if len(set(targets.values())) != len(targets):
        raise ValueError("Reused kernel name in generated declarations")
    if trace is not None:
        trace_dependents(trace, report + generated, users)
    print(f"{len(report)} occurrences, {pin.names} public names, "
          f"{len(definitions)} definition values, {len(rules)} generated rule declarations, "
          f"{len(helpers)} further helpers, no mismatches",
          file=sys.stderr if trace is not None else sys.stdout)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("report", type=Path)
    parser.add_argument("dependencies", type=Path)
    parser.add_argument("--pin", choices=PINS, default="2cf150ea")
    parser.add_argument("--trace", metavar="NAME",
                        help="after the full check, write a TSV of dependents of this source name")
    args = parser.parse_args()
    check(args.report, args.dependencies, PINS[args.pin], args.trace)
