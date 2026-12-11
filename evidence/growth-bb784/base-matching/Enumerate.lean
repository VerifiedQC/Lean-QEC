import LeanQEC.Stabilizer.Examples.BB.BB784CycleEnumeration

def main : IO Unit := do
  for q in ([0,392] : List (Fin 784)) do
    let before ← IO.monoMsNow
    let cs := BB784CycleEnumeration.cyclesAt q
    IO.println s!"COUNT {q.val} {cs.length}"
    for s in cs do
      IO.println s!"TRACE {q.val} {s.bits.map Fin.val} {s.checks.map Fin.val}"
    let after ← IO.monoMsNow
    IO.println s!"ELAPSED_WITH_OUTPUT_MS {q.val} {after-before}"
