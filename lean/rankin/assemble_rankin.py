from pathlib import Path
import re,sys
d,f=map(Path,sys.argv[1:])
names='PrimeCongruenceAvoidanceV8Spec GeneralCRTConfig GeneralCRTFinite GeneralCRTEncoding GeneralCRTProducerProof PrimeAvoidanceWidthSandwich PrimeCongruenceAvoidanceV8 GeneralCRTIntegration ESCDensityK7 ESCDensityShifted ESCShiftedSieveBridge ESCShiftedRankin ESCShiftedRankinArithmetic ESCShiftedRankinCover ESCShiftedRankinEuler ESCShiftedRankinUniform ESCShiftedRankinComplete ESCRankinPrimeEstimates ESCShiftedRankinMain'.split()
closures={'PrimeCongruenceAvoidanceV8Spec','GeneralCRTConfig','GeneralCRTProducerProof','PrimeCongruenceAvoidanceV8','GeneralCRTIntegration'}
files={n:(d/(n+'.lean')).read_text().splitlines() for n in names}
imports=list(dict.fromkeys(m for lines in files.values() for line in lines
 for m in re.findall(r'^import ([\w.]+)\s*$',line) if m not in names))
output=['import '+m for m in imports]+['']
mp=[]
for i,n in enumerate(names):
 output+=['section Stage'+str(i)]
 cut=1+max(i for i,s in enumerate(files[n]) if s.startswith('import '))
 mp.append(f'{len(output)+1} {n}.lean {cut+1}')
 output+=files[n][cut:]
 if n in closures: output+=['end']
 output+=['end Stage'+str(i),'']
output+=['#check @ESCShiftedRankin.es_stretched_counting_one_seventh_rankin']
(f/'RankinExactIntegration.lean').write_text('\n'.join(output)+'\n')
(f/'RankinExactIntegration.map').write_text('\n'.join(mp)+'\n')
