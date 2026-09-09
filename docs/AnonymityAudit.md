# Anonymous distribution audit

**Distribution scan: passed.** All 127 distributed files were scanned, with no
remaining identifying findings, forbidden metadata, or broken Markdown links.

The distributed tree and ZIP member names are checked recursively, including all
Lean sources, comments, Markdown, JSON, manifests, Lake configuration, scripts and
logs. The scan covers absolute Windows paths, Unix home and mount paths, email
addresses, SSH remotes, ORCID-shaped identifiers, GitHub URLs, version-control
metadata, editor metadata, caches, backups and temporary files. Known personal
names, usernames, institutional identifiers and development path fragments were
also checked using a private term list that is not distributed.

No author-identifying values are recorded in this document or the scan report.
Manuscript-path references are logical identifiers in the source manifest and
the preserved target inventory; they do not resolve to a development machine.

Changes made for distribution:

- Omitted repository history, editor settings, development logs, manuscript source,
  drafts, work diaries, one-time migration scripts and unrelated material.
- Replaced machine-specific runtime instructions and parent-manuscript references
  with portable commands and references to the submitted manuscript.
- Regenerated final audit reports in the exported copy. The build report records
  its actual exit status and completion line; routine progress and warnings are
  omitted explicitly, rather than represented as an unedited full transcript.
- Preserved all production Lean files without any textual modification.
- Used relative ZIP member names, uniform archive timestamps and generic file
  permissions, with no ZIP comments or extra metadata fields.

Every scan finding was reviewed. Public dependency URLs retained in Lake's pinned
configuration point only to the Lean and Mathlib community repositories needed
for reproducibility. They identify third-party dependencies, not the paper's
authors. Mathematical expressions resembling path syntax are classified as
mathematics after inspection. No personal URL or private repository is included.

Internal Markdown links are checked for existence and containment in the artifact.
The only external documentation link is the public Lean installation page.
The strict distribution scan includes the entire cache-free tree. The optional
`--working-tree` mode excludes the temporary `.lake` directory created by Lake;
it is not a substitute for the strict pre-submission scan.

See [AnonymityScan.json](../logs/AnonymityScan.json) for the strict scan.
Every archived path is listed in [ArchiveContents.txt](../logs/ArchiveContents.txt).
The final ZIP is checked again by extraction and verification before delivery;
the delivery report records that independent check. Automated matching is
supplemented by manual review; regexes cannot prove anonymity in all contexts.
