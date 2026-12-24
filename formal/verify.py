#!/usr/bin/env python3
"""Check all named results, then perturb every independent signature."""
from collections import Counter
import json
from pathlib import Path
import re
import subprocess as sp
import tempfile

ROOT = Path(__file__).resolve().parent
STANDARD = {"propext", "Classical.choice", "Quot.sound"}
MODULES = "Triple Columns Rectangles Charge Labels Deletion Variance Endpoints Missing Audit".split()
CHANGES = [
    ("fullGrid","≤ 2)", "≤ 3)"),
    ("fullGrid","≤ 4)", "≤ 5)"),
    ("fullGrid","42 *", "41 *"),
    ("fullGrid","#T)^2", "#T)^3"),
    ("fullGrid","u.1 = x * u.2} - 1", "u.1 = x * u.2} - 0"),
    ("integers","i < b +", "i ≤ b +"),
    ("integers","x + y = u + v", "x + y = u + v + 1"),
    ("integers","42 *", "41 *"),
    ("integers","z ≠ 0 ∧ z ≠ 1", "z ≠ 0 ∨ z ≠ 1"),
    ("conditional","3 * (#A:ℝ)", "2 * (#A:ℝ)"),
    ("conditional","42*d^2", "41*d^2"),
    ("conditional","= 0} : ℝ", "= 1} : ℝ"),
    ("conditional","d ≤ ((", "d < (("),
    ("conditional","+ 4) :", "+ 5) :"),
    ("centered","- 2*m*#I", "- 3*m*#I"),
    ("centered","(#I:ℝ) - 1", "(#I:ℝ) - 2"),
    ("centered","+ #J*m^2", "+ #J*m^3"),
    ("ends","*#T - #B", "*#T + #B"),
    ("ends","max 0", "max 1"),
    ("ends","(#B:ℝ) *", "(#T:ℝ) *"),
    ("ends","- 2*m*#I", "- 3*m*#I"),
    ("constant","w ≤ 2*c", "w ≤ 3*c"),
    ("constant","1 - r/2", "1 - r/3"),
    ("constant","s^2 = c*w", "s^2 = 2*c*w")
]

def require(ok, why):
    if not ok:
        raise RuntimeError(why)


def names():
    for mod in MODULES:
        text = (ROOT / (mod + ".lean")).read_text()
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|native_decide|run_cmd|sorryAx)\b", text), mod)
        stack = []
        for s in text.splitlines():
            if s.startswith("namespace "):
                stack.append(s.split()[1])
            if s.startswith("end "):
                require(stack.pop() == s.split()[1], s)
            if s.startswith("theorem "):
                yield ".".join(stack + [s.split()[1]])
        require(not stack, mod)


def run(file, negative=False):
    args = ["lean", "-j1", "-s65536", "-DwarningAsError=true", "-Dformat.width=1000000"]
    if negative:
        args.append("--json")
    p = sp.run(args + [str(file.relative_to(ROOT))], cwd=ROOT, text=True, timeout=600,
               stdout=sp.PIPE, stderr=sp.STDOUT)
    (ROOT / "logs" / ("negative.txt" if negative else "axioms.txt")).write_text(p.stdout)
    if not negative:
        print(p.stdout, end="")
    require(p.returncode == int(negative), p.stdout[-1200:])
    return p.stdout


def check(directory):
    expected = list(names())
    require(len(set(expected)) == len(expected) == 66, "Incorrect declaration count")
    pos = directory / "Reports.lean"
    pos.write_text("import Audit\n" + "".join("#print axioms " + n + "\n" for n in expected))
    data = run(pos)
    rows = re.findall(r"'([^']+)' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", data)
    require([key for key, _ in rows] == expected, "Axiom reports missing or repeated")
    for key, values in rows:
        deps = {s.strip() for s in values.split(",") if s}
        require(deps <= STANDARD, (key, deps))
    print("All 66 axiom reports passed, including six independent signatures.")

    text = (ROOT / "Audit.lean").read_text()
    out = text[:text.index("theorem fullGrid")]
    changed = {}
    for i, (name, old, new) in enumerate(CHANGES):
        stmt = text.split("theorem " + name + " ", 1)[1].split("\n\n", 1)[0]
        decl, term = stmt.split(" :=\n")
        require(decl.count(old) == 1 and old != new and "\n" not in term, (name, old))
        out += f"theorem wrong{i} " + decl.replace(old, new) + " :=\n"
        changed[out.count("\n") + 1] = (name,old,new)
        out += term + "\n\n"
    out += "end Check\nend\nend BinarySidon\n"
    neg = directory / "Perturbed.lean"
    neg.write_text(out)
    log = run(neg, negative=True)
    records = [json.loads(x) for x in log.splitlines() if x.strip()]
    require(len(records) == len(CHANGES) == len(changed) == 24 and
            Counter(m["pos"]["line"] for m in records) == Counter(changed.keys()) and
            all(m["severity"]=="error" and "type mismatch" in m["data"].lower() for m in records),
            [(m["pos"]["line"],changed.get(m["pos"]["line"]),m["data"][:120]) for m in records])
    for key, old, new in changed.values():
        print(f"Rejected {key} with {old!r} changed to {new!r}")
    print("All 24 altered targets rejected on their original proof lines.")


if __name__ == "__main__":
    (ROOT / "logs").mkdir(exist_ok=True)
    with tempfile.TemporaryDirectory(dir=ROOT) as folder:
        check(Path(folder))
