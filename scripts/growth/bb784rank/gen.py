from pathlib import Path
import re,sys
s=Path(sys.argv[1]).read_text()
rows = list(map(int,re.search(r'def rows .*? := #\[(.*?)\]',s)[1].split(',')))
assert len(rows)==392
pivot, selected, dependent, coeff = {}, [], [], []
for i, row in enumerate(rows):
    mask=1<<i
    while row:
        p=row.bit_length()-1
        if p not in pivot:
            pivot[p]=(row,mask)
            selected.append(i)
            break
        row ^= pivot[p][0]
        mask ^= pivot[p][1]
    if not row:
        dependent.append(i)
        coeff.append(mask)
assert len(selected)==380
inverse=[0]*784
for p,(row,mask) in sorted(pivot.items()):
    v=sum(((mask>>idx)&1)<<j for j,idx in enumerate(selected))
    for k in range(p):
        if row>>k&1:
            v ^= inverse[k]
    inverse[p]=v
def emit(name,typ,items):
    return f'def {name} : Array ({typ}) := #[\n  '+',\n  '.join(str(i) for i in items)+']\n'
out=emit('independentRows','Fin 392',selected)
out+=emit('dependentRows','Fin 392',dependent)
out+=emit('rightInverseRows','BitVec 380',list(map(hex,inverse)))
out+=emit('relations','BitVec 392',list(map(hex,coeff)))
Path('BB784Dimension.lean').write_text(Path('template').read_text().replace('**DATA**',out))
