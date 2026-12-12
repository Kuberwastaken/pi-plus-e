# Reproducibility and provenance

## What is in this release

The archive was assembled December 13, 2026 from the user's recoverable Library files and the conversation reports. It includes the latest cumulative project `pi-plus-e (12).tar.gz` through Round22, all 13 numbered/un-numbered cumulative archive versions plus the duplicate `(10).tar(1).gz`, three early standalone ZIPs, six independent round tarballs (13, 15, 18, 21, 22, 24), and the recoverable separately saved notes. Original compressed files are preserved verbatim. The duplicate snapshots are intentional archival history; the current source is extracted once into `lean/pi-plus-e/`. No original source has been modified; generated Python caches were removed from the browsable tree only. The round-23 note was retrieved individually, not from a complete round archive.

The later round25–33 generated attachments were visible as filenames in the conversation but returned no downloadable backing files on materialization. A direct text-read attempt for the Round33 note also returned no readable content. Their status reports are paraphrased into `research/round25/` through `research/round33/`. This release does not include the original proofs, scripts, or actual logs for those nine rounds. No missing file was fabricated. Recovering those attachments would permit a more complete release. Other unrecorded internal attempts cannot be inventoried from the visible records.

## Lean project

Pinned toolchain: `leanprover/lean4:v4.33.1`.

Pinned mathlib commit: `0df444a360eaa60ab8c11dca51a86af692955474`.

These are read directly from the original `lean-toolchain` and `lakefile.toml`. With the toolchain and dependency sources available:

```sh
cd lean/pi-plus-e
lake update
lake build
lake env lean Round19/HeightIndep_500.lean
lake env lean Hunt/R5_Liouville.lean
lake env lean Round13/PositiveKernel.lean
lake env lean Round15/lift/TwoKernelLift.lean
lake env lean Round22/ZeroOne.lean
```

These are suggested replay commands, **not** commands executed successfully in the archival pass. Some historical standalone files may have independent imports or depend on prior working-directory conventions. Check the original notes and source before replaying. `lake build` only builds its default target and is not an audit of all historical round files. Run `#print axioms` on each fully qualified theorem in a scratch file after importing or loading the relevant source, and inspect transitive dependencies. The historical `Hunt/check.sh` is preserved as a record of the original guardrails, not a new certification tool.

The archival environment did not expose a Lean executable; no new kernel or transitive axiom check occurred. Historical claims about compilation and axiom sets are attributed to the original notes. Exact arithmetic outputs are preserved where available and not regenerated merely to create the impression of validation. Some computations require Python packages (e.g. python-flint/Arb, mpmath, sympy) or a C compiler; check each script's imports. Do not execute historical programs indiscriminately: some searches are long-running or write data files.

## Integrity checks

`archive/snapshot-inventory.csv` indexes all original compressed members. `SHA256SUMS` covers files in the delivered repository except itself. From the repository root, use `sha256sum -c SHA256SUMS` to validate the bytes, or use Python's hashlib on systems without that command. Integrity is not mathematical correctness.

## Attribution and publication

Original research notes credit Kuber Mehta with Claude (Anthropic); independent ChatGPT runs and comparisons are explicitly identified in the notes. Editorial organization and the postmortem were prepared with ChatGPT. The archive includes unrefereed AI-generated reasoning, corrections and negative experiments. Review before publication, and do not infer novelty from the absence of a citation. No license has been chosen on the user's behalf. The external OpenAI result is linked, not vendored. The independent work predates the announcement in the recovered records, but no contribution or priority claim is made for the full theorem.
