/-
Command-line entry point.

  playlist check                       run the executable checks on the canonical config
  playlist replay <fixture.json>       replay a JSON fixture through the model
  playlist bench [n] [updates]         stress run, prints peak RSS in KiB
-/
import Playlist.Model
import Playlist.Check
import Playlist.Replay
import Playlist.Bench

open Playlist

def usage : String :=
  "usage: playlist {check | replay <fixture.json> | bench [n] [updates]}"

def main (args : List String) : IO UInt32 := do
  match args with
  | ["check"] =>
    let n ← Check.run Input.cfg
    if n == 0 then
      IO.println "all checks passed"
      return 0
    else
      IO.eprintln s!"{n} check(s) failed"
      return 1
  | ["replay", path] =>
    Replay.run path
  | "bench" :: rest =>
    let n := rest.head?.bind String.toNat? |>.getD Input.cfg.longN
    let updates := (rest.drop 1).head?.bind String.toNat? |>.getD Input.cfg.updates
    Bench.run n updates
  | _ =>
    IO.eprintln usage
    return 2
