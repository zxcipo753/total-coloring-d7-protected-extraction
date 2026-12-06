# Protected matchings and labeled edge-coloring at maximum degree seven

Qian Peng and Peiwei Wu · December 7, 2026

[Read the preprint](protected-extraction.pdf) · [Download the versioned release](https://github.com/zxcipo753/total-coloring-d7-protected-extraction/releases/tag/v1.0.0)

Four edge-disjoint matchings reduce the residual degree to at most $d-3$ for every $d\ge6$. Each vertex attaining this degree receives a missing matching color, and equal marks are independent in the host. The labeled extension problem holds at widths through three and fails at every width from five onward. Width four remains open. The paper proves subcubic and quartic extension theorems, including extension of any prescribed subcubic five-coloring with a color class of size at most three. Extendible families exhibit unbounded deficiencies for all five matching tests and unbounded cyclic dependency components over all choices of color and perfect matching.

The general degree-seven nine-total-coloring problem, its four- and five-colorable cases, residual Conjectures 1A/1B and Hind’s Problem 4.1 remain open.

## Verify

From the repository root, use Python 3.12 on macOS or Linux. The eight finite checks use only the standard library and run without network access.

```sh
shasum -a 256 -c SHA256SUMS
python3 verify.py
```

The release measurements sum to 3.604 seconds of child wall time, with a maximum child RSS of 28,295,168 bytes. The runner prints the time and resident bytes observed on your machine. [Exact measurements and verification-input digests](verification/measurements.json)

| Checker | Evidence |
| --- | --- |
| [Marking](verification/marking.py) | Contact masks, six-site windows and spoke recolorings |
| [Hosts](verification/hosts.py) · [Class-two construction](verification/class_two.py) | Regular hosts, protected classes, residual matchings and total colorings |
| [Quartic residuals](verification/residual.py) · [Maximal color classes](verification/maximal_classes.py) | Defect repair, grouped neighbors and exchanges in complete edge-colorings |
| [Three-center interfaces](verification/interfaces.py) | Socket partitions, list assignments and closure of ordinary path relations |
| [Dependency components](verification/dependencies.py) | Perfect matchings, regenerated structural formulas and unit-propagation proofs, kernels and pinned shores |
| [Finite examples](verification/finite_examples.py) | Width obstructions, matching/cut equalities, cyclic covers, exact local repair and fixed-matching colorings |

The archived exhaustive runs recorded 212,238,512 unrooted label trials through order thirteen and 290,241,221 single-port trials through order ten. The larger-order dual-solver experiments recorded 8,224 successful extensions, including 6,304 inputs with cut certificates for all five matching obstructions. These searches were checked against their recorded counts and hashes. The release suite replays the compact certificates. [Archived census counts and fingerprints](verification/census_summary.json)

## Build the paper

```sh
mkdir -p build
tectonic --outdir build paper/protected-extraction.tex
```

The release archive contains the manuscript, PDF, verifiers, compact witnesses, citation metadata and checksum manifest. Section 8 specifies which results use finite enumeration and which follow by mathematical argument.
