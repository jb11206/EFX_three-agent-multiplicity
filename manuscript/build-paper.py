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
    if path == "proof/double-attainment.md":
        text = text.split("## 4. Concordance with the formal proof", 1)[0].rstrip()
    text = re.sub(r"^(#{2,6}) \d+\. ", r"\1 ", text, flags=re.M)
    text = re.sub(r"\[([^\]]+)\]\((?:[a-z0-9.-]+\.md|[a-z0-9.-]+\.json)(?:#[^)]+)?\)", r"\1", text)
    if path == "proof/arbitrary-inventory.md":
        text = text.replace("a matched maximum by Section 2", "a matched maximum by the reallocation argument above")
    return f"# {title}\n\n{text}"

parts = [
    "---\n" + note("manuscript/front-matter.yml") + "\n---\n\n" + note("manuscript/paper.md"),
    section("proof/arbitrary-inventory.md", "Case analysis"),
    section("proof/sharpness.md", "Sharpness"),
    note("manuscript/verification.md"),
    r"\clearpage" + "\n" + r"\appendix",
    section("proof/foundations.md", "Foundations and the singleton reduction"),
    section("proof/same-partition.md", "Two assignments of the same partition"),
    section("proof/double-attainment.md", "The double-attainment exclusion"),
    section("proof/rotating.md", "A common bundle that changes owner"),
    section("proof/stationary-exact.md", "A stationary owner at its exact maximum"),
    section("proof/stationary-exact-straight.md", "Exact stationary straight path"),
    section("proof/stationary-strict.md", "A stationary owner above its maximum"),
    section("proof/stationary-strict-straight.md", "Strict stationary straight path"),
    section("examples/finite-cases.md", "Finite specialisations"),
    note("manuscript/references.md").replace("# References", "# References {.unnumbered}", 1),
]
draft = unicodedata.normalize("NFC", "\n\n".join(parts) + "\n")
path = out / "paper-assembled.md"
draft = draft.replace('∅', r'\(\varnothing\)')
draft = draft.replace("\n## Concordance with the formal proof",
                      "\n" + r"\clearpage" + "\n\n## Concordance with the formal proof", 1)
# Give long formal identifiers breakpoints without inserting visible punctuation.
def break_identifier(match):
    name = match.group(1)
    fields = re.findall(r"[A-Za-z0-9]+[./_]?|[./_]", name)
    return r"\texttt{" + r"\allowbreak{}".join(
        field.replace("_", r"\_") for field in fields
    ) + "}"

draft = re.sub(r"`([A-Za-z][A-Za-z0-9._/]{22,})`", break_identifier, draft)
path.write_text(draft)
preamble = out / "layout.tex"
preamble.write_text(r"""\usepackage{needspace}
\emergencystretch=3em
\clubpenalty=10000
\widowpenalty=10000
\displaywidowpenalty=3000
\raggedbottom
\AtBeginDocument{\title{Exact Multiplicity of EFX Allocations\\for Three Agents with Additive Valuations}}
\AddToHook{cmd/section/before}{\Needspace{5\baselineskip}}
\AddToHook{cmd/subsection/before}{\Needspace{4\baselineskip}}
""")
front = out / "contents.tex"
front.write_text(r"""\clearpage
\pdfbookmark[1]{Contents}{manuscript-contents}
\setcounter{tocdepth}{1}
\tableofcontents
\clearpage
""")
# Preserve mathematical symbols that occur as plain text in the source notes.
symbol_filter = out / "math-symbols.lua"
symbol_filter.write_text(r"""local symbols = {
  ["α"]="alpha", ["β"]="beta", ["′"]="prime",
  ["∈"]="in", ["∩"]="cap", ["≠"]="ne",
  ["≤"]="le", ["≥"]="ge", ["⊆"]="subseteq"
}
function Str(item)
  local result = pandoc.List()
  local pending = ""
  for _, point in utf8.codes(item.text) do
    local char = utf8.char(point)
    if symbols[char] then
      if pending ~= "" then result:insert(pandoc.Str(pending)); pending = "" end
      result:insert(pandoc.RawInline("latex", "\\ensuremath{\\" .. symbols[char] .. "}"))
    else
      pending = pending .. char
    end
  end
  if #result == 0 then return nil end
  if pending ~= "" then result:insert(pandoc.Str(pending)) end
  return result
end
function Table(tbl)
  if #tbl.colspecs == 2 then
    local first = pandoc.utils.stringify(tbl.head.rows[1].cells[1].contents)
    local fraction = first == "Goods" and 0.16 or 0.33
    tbl.colspecs = {{tbl.colspecs[1][1], fraction}, {tbl.colspecs[2][1], 1 - fraction}}
    if first == "Mathematical ingredient" then
      return {pandoc.RawBlock("latex", "\\begingroup\\small"), tbl,
              pandoc.RawBlock("latex", "\\endgroup")}
    end
  end
  return tbl
end
""")
subprocess.run(["pandoc", str(path), "--from=markdown+tex_math_single_backslash",
                "--pdf-engine=xelatex", "--number-sections", "--fail-if-warnings", "--lua-filter", str(symbol_filter),
                "--include-in-header", str(preamble), "--include-before-body", str(front),
                "--variable", "mainfont=Latin Modern Roman",
                "--variable", "monofont=DejaVu Sans Mono",
                "-o", str(out / "exact-multiplicity-three-agents.pdf")], check=True)
