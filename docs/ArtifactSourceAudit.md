# Artifact source identity audit

The export preserves every production Lean file from the fully audited development
snapshot: **80 files, including [TimeUniformSGD.lean](../TimeUniformSGD.lean), byte-identical**. Both the
relative-path sets and SHA-256 values were compared against the original copy.
There are no missing, added, renamed or modified production Lean files. All
mathematical declarations, proof terms, constants and imports are unchanged.

[ProductionSources.sha256](ProductionSources.sha256) records the complete comparison
manifest with artifact-relative paths. [FrozenSourceInventory.json](FrozenSourceInventory.json)
preserves the audited theorem inventory, target proof mapping, import graph and
27 original normalized proposition hashes. [scripts/audit_sources.py](../scripts/audit_sources.py) checks the
manifest against all current production files and rejects differences in either
the file set or content. Hashes establish snapshot integrity, not mathematical truth.

The toolchain, Lake configuration, dependency lock file, and six Lean audit entry
points were copied unchanged. Production imports neither scratch material nor
reconnaissance modules, and all 80 production modules are reachable from the default
root. The independent necessity and pure Appendix A dependency closures are checked.

Intentional export changes concern documentation and non-mathematical tooling only:

- The README was written as a reviewer verification entry point.
- Correspondence and certificate documents retain their technical content, with
  portable links, submitted-manuscript references and current proof status.
- Source and model scripts use the final frozen manifest instead of development
  snapshots or paths into an absent manuscript tree.
- The manuscript coverage script validates the preserved complete inventory and
  proof names. It does not claim to reparse the unbundled manuscript.
- Verification, package scanning and report orchestration use Python's standard
  library. Final logs are regenerated from the export, not copied from development.

The [synchronized manuscript manifest](../logs/ManuscriptSources.synchronized.sha256)
is preserved byte for byte. Its logical source paths identify the revision of the
submitted paper; the manuscript and its build products are intentionally omitted.

For portability verification, public dependencies at the locked commits were copied
into the tested copy's own `.lake/packages` directory. No production build outputs
were copied. Lean compiled the project in that directory, and verification was
repeated from a fresh extraction of the final ZIP with a fresh production build.
Only the installed Lean runtime may resolve outside that directory. The dependency
tree and all generated build caches are excluded from the distributed package.

See [VerificationSummary.json](../logs/VerificationSummary.json) for the export
verification. The final ZIP is independently inspected and verified from a fresh
extraction before delivery; its checksum and execution result are recorded in the
delivery report alongside the ZIP. The bundled reports concern the exported source
copy. These execution reports are not additional proof systems.
