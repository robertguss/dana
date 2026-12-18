from pathlib import Path
import re

root = Path("formal")
sources = [root / "DanaCore.lean", root / "Main.lean", *root.glob("DanaCore/**/*.lean")]
for path in sources:
    source = path.read_text()
    if len(source.splitlines()) > 800 or re.search(r"\b(sorry|admit|axiom|unsafe)\b|--|/-", source):
        raise SystemExit(f"Review {path}")

expected = set(re.findall(r"^#print axioms (\S+)$", (root / "DanaCore/Tests.lean").read_text(), re.M))
seen = set()
for line in (root / ".lake/axioms.txt").read_text().splitlines():
    match = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line)
    if not match:
        raise SystemExit(f"Unexpected Lean output {line}")
    name, axioms = match.groups()
    if axioms and set(axioms.split(", ")) - {"propext", "Classical.choice", "Quot.sound"}:
        raise SystemExit(line)
    seen.add(name)
if not expected or expected != seen:
    raise SystemExit("Missing theorem audit output")

required = {
    "DanaCore.schema_soundness",
    "DanaCore.confidentiality",
    "DanaCore.released_observer_noninterference",
    "DanaCore.bag_independent_of_non_ancestor_perms",
    "DanaCore.coupled_released_observer_noninterference",
    "DanaCore.integrity",
    "DanaCore.grain_soundness",
    "DanaCore.ternary_sound",
}
if required - seen:
    raise SystemExit("Missing Phase 1 proofs " + ", ".join(sorted(required - seen)))
