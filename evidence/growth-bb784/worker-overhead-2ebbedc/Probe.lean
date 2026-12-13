import LeanQEC.Stabilizer.GrowthSearchSparseSplit
open GrowthSearchSparse GrowthSearchMask

def tables (n : Nat) : Tables n 1 0 where
  rows := fun _ => BitVec.ofNat n (2^n-1)
  stabs := Fin.elim0
  columns := fun _ => 1
  rowBits := fun _ => List.finRange n
  checkIncident := fun _ => [0]
  stabIncident := fun _ => []
  weights := Fin.elim0

def basis (n : Nat) : List (Fin n × BitVec n) :=
  ((List.finRange n).filter (fun i => i.val != 0)).reverse.map
    (fun i => (i, BitVec.ofNat n (2^i.val+1)))

def job (n : Nat) : SearchJob n 1 0 := (2, rootState (tables n) 1 0 1)

@[noinline] def indexed (n : Nat) : Bool :=
  splitWorker (tables n) (basis n) 2 1 (job n) 1 (fun _ => 0) 0 1

/-- Diagnostic comparator only; not used in any acceptance theorem. -/
@[noinline] def sequential (n : Nat) : Bool :=
  let jobs := splitJobs (tables n) (basis n) 2 1 (job n)
  jobs.all (fun a => match runLimited (tables n) (basis n) 2 a.1 1 a.2 with
    | some (true, _) => true
    | _ => false)

def main : IO Unit := do
  for n in [128,256,512,1024] do
    let jobs := splitJobs (tables n) (basis n) 2 1 (job n)
    IO.println s!"n={n} jobs={jobs.length}"
    for (label, f) in [("indexed", indexed), ("sequential", sequential)] do
      let start ← IO.monoMsNow
      let mut accepted := 0
      for _ in [:100] do
        if f n then accepted := accepted + 1
      let stop ← IO.monoMsNow
      IO.println s!"method={label} repetitions=100 accepted={accepted} elapsed_ms={stop-start}"
