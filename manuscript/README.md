# Manuscripts

**Exact Multiplicity of EFX Allocations for Three Agents with Additive Valuations**  
J. Bratby

| Edition | Contents |
|:---|:---|
| [Shorter research paper (PDF)](exact-multiplicity-three-agents.pdf) | The theorem, construction, proof strategy and main exchange arguments. Some supporting proofs are supplied in the companion Lean source. |
| [Complete hand proof (PDF)](exact-multiplicity-three-agents-complete-hand-proof.pdf) | All mathematical arguments are in the document, including the finite arithmetic table for two singleton bundles. Lean is not a premise. |

The two editions prove the same result and refer to the same [Lean verification](../lean/README.md). See the [source concordance](../proof/lemmas.md) for individual checked statements.

## Rebuild the PDFs

For the shorter paper, the editable text is [paper.md](paper.md), [verification.md](verification.md) and [references.md](references.md), with the mathematical notes under [proof](../proof/arbitrary-inventory.md). Run `python3 manuscript/build-paper.py` from the repository root with Python 3, Pandoc, XeLaTeX, Latin Modern Roman and DejaVu Sans Mono. The PDF is written to `manuscript/build/`.

For the longer paper, the complete editable source is [exact-multiplicity-three-agents-complete-hand-proof.tex](exact-multiplicity-three-agents-complete-hand-proof.tex). Run XeLaTeX on that file twice to resolve the contents and page references. The only dependencies are the standard LaTeX packages named in its preamble and the same fonts.
