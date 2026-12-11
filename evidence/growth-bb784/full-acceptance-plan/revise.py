"""Regenerate the proposed pieces from completed stratified diagnostics."""
from pathlib import Path
import json,math
O=Path(__file__).resolve().parent;E=O.parent
summary=json.loads((E/'stratified-diagnostic/sample-summary.json').read_text())
inp=json.loads((E/'stratified-diagnostic/input.json').read_text())
kept=json.loads((E/'verified-cycle-roots/mapping.json').read_text())['filtered_to_original']
pos={v:i for i,v in enumerate(kept)};pieces=[]
for ri,workers in [(0,64),(1,44)]:
 row=next(r for r in summary['strata'] if r.get('roots')==[ri]);N=row['frontier']
 for w in range(workers):
  n=len(range(w,N,workers))
  pieces.append(dict(name=f'root{ri}-worker-{w:02}',filtered_root_positions=[pos[ri]],original_root_indices=[ri],length=3,fuel=23,budget=22,depth=6,workers=workers,owner=f'index % {workers} == {w}',frontier_count=n,per_frontier_job_cap=10000000,native_facts=1,estimated_nodes=n*row['estimated_nodes']/N,estimated_search_seconds=n*row['estimated_serial_seconds']/N,estimate_basis='deterministic frontier sample mean; not a bound'))
for length,batchsize in [(5,1),(6,2),(7,6)]:
 roots=inp['strata'][str(length)];row=next(r for r in summary['strata'] if r['length']==length)
 for j in range(0,len(roots),batchsize):
  batch=roots[j:j+batchsize]
  pieces.append(dict(name=f'length{length}-batch-{j//batchsize:03}',filtered_root_positions=[pos[i] for i in batch],original_root_indices=batch,length=length,fuel=23,budget=22,depth=0,workers=1,per_root_cap=50000000,native_facts=1,estimated_nodes=len(batch)*row['estimated_nodes']/len(roots),estimated_search_seconds=len(batch)*row['estimated_serial_seconds']/len(roots),estimate_basis='length-stratum sample mean; unsampled-root costs unknown'))
covered=[0,1]+[i for p in pieces if p['depth']==0 for i in p['original_root_indices']]
assert len(covered)==730 and covered==kept and len(pieces)==285
assert abs(sum(p['estimated_nodes'] for p in pieces)-summary['total_estimated_nodes'])<0.001
(O/'pieces.json').write_text(json.dumps(dict(status='PROPOSED_NOT_LAUNCHED_OWNER_DECISION_PENDING',revision=2,max_new_concurrent_proof_processes=4,piece_count=len(pieces),pieces=pieces),indent=2)+'\n')
print('pieces',len(pieces))
