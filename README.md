# Playlist manifest migration and cursor verification (Lean 4)

At the end of a playlist a manifest switch replaces the queue. Two entries with the
same display name but different stable ids trade places at the end of the list, and
the next version deletes the id the cursor is on. If playback resumes by title or by
position it can continue on the wrong track. This project models the switch, proves
the migration policy, and runs executable checks on the same definitions.

## Policy

Given an old manifest, a new manifest, and a cursor (`before`, `at id`, `after`):

* a stable id that still exists in the new manifest is resumed **exactly** — same
  id, not the same title, not the same position;
* an id that is gone falls back to the **first still-valid successor in the old
  order** (the first entry after the cursor's old position whose id survives); if
  nothing survives, the cursor becomes `after`;
* a switch is accepted only when the new version number is strictly greater and the
  new track list is legal (non-empty, unique ids). A rejected or stale switch leaves
  the old manifest and cursor untouched, so the old version stays usable;
* a completion receipt advances the cursor only if its `version` equals the current
  manifest version **and** its `trackId` equals the id the cursor is on. Receipts
  from the old version, including ones that name the new current id, are ignored.

## Layout

| File | Role |
| --- | --- |
| `Playlist/Model.lean` | Tracks, cursors, `migrate`, `switch`, `onReceipt`, `nextCursor`, `lap`. No proofs, no IO. |
| `Playlist/Input.lean` | **The single input definition**: `Cfg` (20 000 items, 100 000 updates), the generated manifests v0–v3, the deterministic update, and the legality lemmas. Imported by the theorems *and* by every executable. |
| `Playlist/Theorems.lean` | Machine-checked specification (see below). |
| `Playlist/Check.lean` | Executable checks: small swap/resume/stale-receipt replay, two consecutive updates, lost-current cases, one-lap coverage on all long manifests, persona scenarios. |
| `Playlist/Persona.lean` | Recorded walking-skeleton scenario and the deterministic long-race/two-update loops used by both the checks and the benchmark. |
| `Playlist/Replay.lean` | Reads `fixtures/switch-race.json` as untrusted data, validates it, and replays it through the same model; it also asserts the JSON rows equal `Check.smallFixture`. |
| `Playlist/Bench.lean` | Stress run with the peak-RSS meter. |
| `Playlist/Main.lean` | CLI: `check`, `replay <file>`, `bench [n] [updates]`. |
| `c/peak_rss.c` | Peak RSS via `VmHWM` (Linux), `PeakWorkingSetSize` (Windows), `ru_maxrss` (macOS). |
| `fixtures/switch-race.json` | In-project manifest record: v0 lists the same-title pair as `104, 103`; v1 swaps them to `103, 104`; v2 deletes `103`. Replay steps park on `103`, switch to v2 (lands on the surviving successor `104`), deliver a stale v1 receipt for `103` (ignored), then a current v2 receipt for `104` (advances to `101`). |

## One input, two consumers

`Playlist/Input.lean` is imported by `Playlist/Theorems.lean` (so the fixture
lemmas `ids_fixtureV0/V1/V2/V3`, `ids_fixtureV1_nodup`, `fixtureV1_legal`, … are
checked in the same build as the generic theorems) and used at runtime by
`Playlist/Check.lean` / `Playlist/Persona.lean` / `Playlist/Bench.lean`. The checks
call `validTracks`, `migrate`, `switch`, `onReceipt`, `nextCursor` on the same
`fixtureV0/V1/V2/V3` and `updateManifest` values those lemmas are stated about.
Generation is deterministic: `List.range`, integer arithmetic and a rotation — no
random seed, no clock, no audio files. Identity is always `Track.id`.

The small JSON fixture is not a separate truth: `Replay.run` compares the parsed
rows against `Playlist.Check.smallFixture` and exits non-zero if they differ.

## Theorems (`Playlist/Theorems.lean`)

| Theorem | Statement |
| --- | --- |
| `migrate_same_id` | a surviving id is resumed exactly |
| `migrate_removed` | a removed id either lands on a surviving successor or becomes `after` |
| `successor?_split` / `successor?_mem` / `successor?_none` | the fallback is the first entry after the old position that survives, and everything before it is gone |
| `switch_stale` / `switch_rejected` / `switch_accepted` | stale versions and illegal manifests are no-ops; acceptance migrates the cursor |
| `onReceipt_stale` / `onReceipt_wrong_track` / `onReceipt_current` | receipts are gated on version and current id |
| `lap_complete` | for a legal playlist, a lap from any position is duplicate-free, has the same length, and has exactly the same ids: **no repeats, no misses** |
| `nextCursor_legal` | in a legal playlist the cursor never falls off the end |
| `Input.fixtureV1_legal` / `fixtureV2_legal` / `fixtureV3_legal` | the generated long manifests are legal (`≥ 2`, `≥ 2`, `> 0` items respectively), so `lap_complete` and `nextCursor_legal` apply to them |
| `Input.legal_stepTracks` | a generated update preserves legality |

`lap_complete` is stated and proved for `Playlist.lap` (the rotation of the list at
the start position). `Check.visitLap` computes the same rotation step by step with
`nextCursor` and `lapOk` asserts the same three properties (length, membership,
`eraseDups`) at runtime, so the executable coverage checks exercise the object of
the theorem.

No `sorry` anywhere. `#print axioms` on the main results shows only
`propext` / `Quot.sound` (plus `Classical.choice` for the arithmetic legality
lemmas in `Playlist/Input.lean`, e.g. `ids_nodup_range_pair`):

```
lap_complete        [propext, Quot.sound]
migrate_removed     [propext, Quot.sound]
nextCursor_legal    [propext, Quot.sound]
onReceipt_stale     [propext]
switch_rejected     [propext]
```
Reproduce with:

```lean
import Playlist.Theorems
open Playlist
#print axioms lap_complete
```

## Toolchain

`lean-toolchain`: `leanprover/lean4:v4.19.0` (Lake 5.0.0). No elan, no extra
packages; the C shim is compiled by the `extern_lib` in `lakefile.lean`.

## Verification on Linux/macOS (verified here)

```bash
lake build
lake exe playlist check
lake exe playlist replay fixtures/switch-race.json
lake exe playlist bench 20000 100000
```

or `bash scripts/verify.sh` (`quick` skips the stress run).

Results on this machine (Linux x86-64, Lean 4.19.0):

* `check`: 61 `ok` lines, `all checks passed`, exit 0.
* `replay`: `applied 4/4, failures 0, final cursor at 101`, exit 0.
* `bench 20000 100000`:
  `applied=100000 finalVersion=100001 len=20000`,
  `receipts accepted=100000 staleRejected=300000/300000`,
  `elapsedMs≈86000 peakRssKiB≈54000 limitKiB=131072`, exit 0 — peak RSS is well
  under the 128 MiB (131 072 KiB) limit while 100 000 updates run and three stale
  receipts per update keep arriving.

The full `check` run takes about 80 s because it visits every long playlist from
several start positions; the stress run takes about 85 s.

## Verification on Windows

These commands are **documented but not executed here** (this machine is Linux;
Docker/WSL were not used). Use a native Lean 4.19.0 / Lake 5.0.0 toolchain on PATH
(`lake --version` should print `5.0.0`), then from the project root:

```powershell
lake build
lake exe playlist check
lake exe playlist replay fixtures\switch-race.json
lake exe playlist bench 20000 100000
```

or:

```powershell
powershell -ExecutionPolicy Bypass -File scripts\verify.ps1
powershell -ExecutionPolicy Bypass -File scripts\verify.ps1 -Quick   # skip stress run
```

Windows-specific notes:

* `lakefile.lean` adds `-lpsapi` to `moreLinkArgs` when `System.Platform.isWindows`,
  which the C shim needs for `GetProcessMemoryInfo`.
* `c/peak_rss.c` uses `PROCESS_MEMORY_COUNTERS.PeakWorkingSetSize` on Windows.
* The `bench` output line `peakRssKiB=… limitKiB=131072` is the acceptance test:
  the process exits 0 only if peak RSS stays at or below 128 MiB, all updates were
  applied, and every stale receipt was rejected.
* Line endings: the fixture is parsed as JSON, and Lake hashes text inputs with
  normalized line endings, so a CRLF checkout does not change results.

Expected Windows numbers will differ (different allocator and RSS accounting), but
the pass/fail conditions are the same.

## What the executable checks cover

* `swap`: v0 → v1 exchanges the two same-title entries; a cursor on either id is
  resumed by id. v2 deletes the first of the pair.
* `small`: switch at the end, stale v1 receipts (including one naming the new
  current id) are ignored, a current v2 receipt advances and wraps to the first id.
* `updates`: v0 → v1 (swap), v1 → v2 (delete current, continue at `n-1`), v2 → v3
  (cursor kept), then a stale/empty manifest is rejected.
* `lost`: first surviving old-order successor, no successor → `after`, a same-title
  entry is not survival.
* `lap`: for v0–v3, `validTracks` and `lapOk` from positions 0, 1, n/2, and the last.
* `persona`: the walking skeleton trace, the long-manifest race judged by id, and
  two consecutive updates with interleaved stale receipts.
