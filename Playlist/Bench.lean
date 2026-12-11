/-
Stress run: 100 000 manifest updates over a 20 000-item playlist while stale
completion receipts keep arriving from the previous version.

Measured quantities:
  * wall time and the number of successfully applied updates / receipts,
  * peak resident set size of the process (`lean_playlist_peak_rss_kib`,
    Linux /proc/self/status VmHWM, Windows GetProcessMemoryInfo, macOS ru_maxrss).

The run fails (exit 1) if peak RSS exceeds 128 MiB or if any receipt that should be
rejected changed the cursor.
-/
import Playlist.Model
import Playlist.Input

namespace Playlist.Bench

open Playlist Input

/-- 128 MiB in KiB. -/
def rssLimitKiB : Nat := 128 * 1024

/-- Peak RSS of this process in KiB. -/
@[extern "lean_playlist_peak_rss_kib"] opaque peakRssImpl : Unit → IO UInt64

def peakRssKiB : IO Nat := do
  return (← peakRssImpl ()).toNat

/-- Replace the current item by a rotated copy carrying a new version number. -/
def applyUpdate (v : Nat) (m : Manifest) : Manifest :=
  updateManifest v m.tracks

/-- A completion receipt from a fixed older version for the id the cursor is on. -/
def staleReceipt (cursor : Cursor) (oldVersion : Nat) : Receipt :=
  { version := oldVersion, trackId := (match cursor with | .at id => id | _ => 0) }

/--
Run `updates` manifest updates over a playlist of `n` items. After each update,
`staleReceipts` stale receipts and one current receipt are delivered; the current
receipt advances the cursor, the stale ones must be no-ops.
-/
def run (n updates : Nat) : IO UInt32 := do
  let c : Cfg := { Input.cfg with longN := n, updates := updates }
  let base := Input.fixtureV1 c
  let mut state : State := { manifest := { version := 1, tracks := base }, cursor := .at 0 }
  let mut appliedUpdates := 0
  let mut acceptedReceipts := 0
  let mut staleRejected := 0
  let mut staleTotal := 0
  let t0 ← IO.monoMsNow
  for i in [0:updates] do
    let oldState := state
    -- one update: rotate, bump version
    state := { state with manifest := applyUpdate i state.manifest }
    if state.manifest.version == oldState.manifest.version + 1 then
      appliedUpdates := appliedUpdates + 1
    -- stale receipts keep arriving for the version we just left
    for _ in [0:c.staleReceipts] do
      let prev := state.cursor
      state := onReceipt state (staleReceipt oldState.cursor oldState.manifest.version)
      staleTotal := staleTotal + 1
      if state.cursor == prev then staleRejected := staleRejected + 1
    -- the new version reports the completion of the current item
    match state.cursor with
    | .at id =>
      let prev := state.cursor
      state := onReceipt state { version := state.manifest.version, trackId := id }
      if state.cursor != prev then acceptedReceipts := acceptedReceipts + 1
    | _ => pure ()
    -- keep the cursor on an item
    match state.cursor with
    | .at _ => pure ()
    | _ => state := { state with cursor := .at ((state.manifest.tracks.head?.map Track.id).getD 0) }
  let t1 ← IO.monoMsNow
  let rss ← peakRssKiB
  let len := state.manifest.tracks.length
  IO.println s!"bench: n={n} updates={updates} applied={appliedUpdates} finalVersion={state.manifest.version} len={len}"
  IO.println s!"bench: receipts accepted={acceptedReceipts} staleRejected={staleRejected}/{staleTotal}"
  IO.println s!"bench: elapsedMs={t1 - t0} peakRssKiB={rss} limitKiB={rssLimitKiB}"
  if rss > rssLimitKiB then
    IO.eprintln s!"bench: peak RSS {rss} KiB exceeds {rssLimitKiB} KiB"
    return 1
  if appliedUpdates != updates then
    IO.eprintln "bench: updates were not all applied"
    return 1
  if staleRejected != staleTotal then
    IO.eprintln s!"bench: {staleTotal - staleRejected} stale receipt(s) moved the cursor"
    return 1
  return 0

end Playlist.Bench
