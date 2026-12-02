"""Build the manuscript from the accompanying mathematical notes."""
from pathlib import Path
import re
import subprocess
import unicodedata

root = Path(__file__).resolve().parents[1]
out = root / "manuscript" / "build"
out.mkdir(exist_ok=True)

def note(path):
    return (root / path).read_text().strip()

def section(path, title):
    text = note(path).split("\n", 1)[1].strip()
    text = re.sub(r"^(#+) ", r"#\1 ", text, flags=re.M)
    text = re.sub(r"\[([^\]]+)\]\((?:[a-z0-9.-]+\.md|[a-z0-9.-]+\.json)(?:#[^)]+)?\)", r"\1", text)
    return f"# {title}\n\n{text}"

parts = [
    note("manuscript/paper.md"),
    section("proof/arbitrary-inventory.md", "Case analysis"),
    section("proof/sharpness.md", "Sharpness"),
    note("manuscript/verification.md"),
    note("manuscript/references.md"),
    "# Appendix: detailed arguments",
    section("proof/foundations.md", "Foundations and the singleton reduction"),
    section("proof/same-partition.md", "Two assignments of the same partition"),
    section("proof/double-attainment.md", "The double-attainment exclusion"),
    section("proof/rotating.md", "A common bundle that changes owner"),
    section("proof/stationary-exact.md", "A stationary owner at its exact maximum"),
    section("proof/stationary-exact-straight.md", "Exact stationary straight path"),
    section("proof/stationary-strict.md", "A stationary owner above its maximum"),
    section("proof/stationary-strict-straight.md", "Strict stationary straight path"),
    section("examples/finite-cases.md", "Finite specialisations"),
]
draft = unicodedata.normalize("NFC", "\n\n".join(parts) + "\n")
path = out / "paper-assembled.md"
draft = draft.replace('∅', r'\(\varnothing\)')
# Give long formal identifiers breakpoints without inserting visible punctuation.
def break_identifier(match):
    name = match.group(1)
    fields = re.findall(r"[A-Za-z0-9]+[./_]?|[./_]", name)
    return r"\texttt{" + r"\allowbreak{}".join(
        field.replace("_", r"\_") for field in fields
    ) + "}"

draft = re.sub(r"`([A-Za-z][A-Za-z0-9._/]{22,})`", break_identifier, draft)
path.write_text(draft)
subprocess.run(["pandoc", str(path), "--from=markdown+tex_math_single_backslash",
                "--pdf-engine=xelatex", "--toc", "--toc-depth=2", "--variable", "mainfont=DejaVu Serif",
                "--variable", "monofont=DejaVu Sans Mono",
                "-o", str(out / "exact-multiplicity-three-agents.pdf")], check=True)
