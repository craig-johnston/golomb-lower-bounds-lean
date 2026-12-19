import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202521 : CertTree := (.conflictDup 3 7 7 11)
theorem t202521_ok : checkTreeNode 12 85 15 [1,3,0,9,13,8,2,14,7,5,6] [] [] t202521 = true := by
  decide +kernel
def t202520 : CertTree := (.conflictDup 0 3 8 11)
theorem t202520_ok : checkTreeNode 12 85 15 [1,3,14,9,13,8,2,0,7,5,6] [] [] t202520 = true := by
  decide +kernel
def t202519 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t202519_ok : checkTreeNode 12 85 15 [1,3,0,9,13,8,2,0,7,5,6] [14] [] t202519 = true := by
  decide +kernel
def t202518 : CertTree := (.conflictDup 0 4 8 11)
theorem t202518_ok : checkTreeNode 12 85 15 [1,3,13,8,0,7,2,10,14,5,6] [] [] t202518 = true := by
  decide +kernel
def t202517 : CertTree := (.conflictDup 2 4 4 6)
theorem t202517_ok : checkTreeNode 12 85 15 [1,3,13,8,14,7,2,10,0,5,6] [] [] t202517 = true := by
  decide +kernel
def t202516 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t202516_ok : checkTreeNode 12 85 15 [1,3,13,8,0,7,2,10,0,5,6] [14] [] t202516 = true := by
  decide +kernel
def t188968 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188968_ok : checkTreeNode 12 85 14 [1,3,0,9,0,8,2,13,7,5,6] [] [] t188968 = true := by
  decide +kernel
def t188967 : CertTree := (.branch false t202519 [(2,t202520),(7,t202521)])
theorem t188967_ok : checkTreeNode 12 85 14 [1,3,0,9,13,8,2,0,7,5,6] [] [] t188967 = true := by
  dsimp only [t188967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202519_ok,t202520_ok,t202521_ok]
  decide +kernel
def t188966 : CertTree := (.dual 7 [(1,p 0x2a520e21061e3148)] [])
theorem t188966_ok : checkTreeNode 12 85 14 [1,3,13,9,0,8,2,0,7,5,6] [] [] t188966 = true := by
  decide +kernel
def t188965 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t188965_ok : checkTreeNode 12 85 14 [1,3,0,9,0,8,2,0,7,5,6] [13] [] t188965 = true := by
  decide +kernel
def t188964 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t188964_ok : checkTreeNode 12 85 14 [1,3,0,8,0,7,2,10,13,5,6] [] [] t188964 = true := by
  decide +kernel
def t188963 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t188963_ok : checkTreeNode 12 85 14 [1,3,0,8,13,7,2,10,0,5,6] [] [] t188963 = true := by
  decide +kernel
def t188962 : CertTree := (.branch false t202516 [(4,t202517),(8,t202518)])
theorem t188962_ok : checkTreeNode 12 85 14 [1,3,13,8,0,7,2,10,0,5,6] [] [] t188962 = true := by
  dsimp only [t188962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202516_ok,t202517_ok,t202518_ok]
  decide +kernel
def t188961 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t188961_ok : checkTreeNode 12 85 14 [1,3,0,8,0,7,2,10,0,5,6] [13] [] t188961 = true := by
  decide +kernel
def t188960 : CertTree := (.conflictDup 3 7 7 10)
theorem t188960_ok : checkTreeNode 12 85 14 [1,3,0,8,7,10,2,13,9,5,6] [] [] t188960 = true := by
  decide +kernel
def t188959 : CertTree := (.conflictDup 0 3 4 6)
theorem t188959_ok : checkTreeNode 12 85 14 [1,3,13,8,7,10,2,0,9,5,6] [] [] t188959 = true := by
  decide +kernel
def t188958 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t188958_ok : checkTreeNode 12 85 14 [1,3,0,8,7,10,2,0,9,5,6] [13] [] t188958 = true := by
  decide +kernel
def t162324 : CertTree := (.branch false t188965 [(2,t188966),(4,t188967),(7,t188968)])
theorem t162324_ok : checkTreeNode 12 85 13 [1,3,0,9,0,8,2,0,7,5,6] [] [] t162324 = true := by
  dsimp only [t162324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188965_ok,t188966_ok,t188967_ok,t188968_ok]
  decide +kernel
def t162323 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162323_ok : checkTreeNode 12 85 13 [1,3,0,10,0,7,2,12,8,5,6] [] [] t162323 = true := by
  decide +kernel
def t162322 : CertTree := (.conflictDup 4 6 8 11)
theorem t162322_ok : checkTreeNode 12 85 13 [1,3,0,10,12,7,2,0,8,5,6] [] [] t162322 = true := by
  decide +kernel
def t162321 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t162321_ok : checkTreeNode 12 85 13 [1,3,12,10,0,7,2,0,8,5,6] [] [] t162321 = true := by
  decide +kernel
def t162320 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162320_ok : checkTreeNode 12 85 13 [1,3,0,10,0,7,2,0,8,5,6] [12] [] t162320 = true := by
  decide +kernel
def t162319 : CertTree := (.conflictDup 5 8 8 11)
theorem t162319_ok : checkTreeNode 12 85 13 [1,3,0,8,0,7,2,12,10,5,6] [] [] t162319 = true := by
  decide +kernel
def t162318 : CertTree := (.conflictDup 4 7 8 11)
theorem t162318_ok : checkTreeNode 12 85 13 [1,3,0,8,12,7,2,0,10,5,6] [] [] t162318 = true := by
  decide +kernel
def t162317 : CertTree := (.conflictDup 1 3 8 10)
theorem t162317_ok : checkTreeNode 12 85 13 [1,3,12,8,0,7,2,0,10,5,6] [] [] t162317 = true := by
  decide +kernel
def t162316 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162316_ok : checkTreeNode 12 85 13 [1,3,0,8,0,7,2,0,10,5,6] [12] [] t162316 = true := by
  decide +kernel
def t162315 : CertTree := (.branch false t188961 [(2,t188962),(4,t188963),(8,t188964)])
theorem t162315_ok : checkTreeNode 12 85 13 [1,3,0,8,0,7,2,10,0,5,6] [] [] t162315 = true := by
  dsimp only [t162315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188961_ok,t188962_ok,t188963_ok,t188964_ok]
  decide +kernel
def t162314 : CertTree := (.branch false t188958 [(2,t188959),(7,t188960)])
theorem t162314_ok : checkTreeNode 12 85 13 [1,3,0,8,7,10,2,0,9,5,6] [] [] t162314 = true := by
  dsimp only [t162314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188958_ok,t188959_ok,t188960_ok]
  decide +kernel
def t162313 : CertTree := (.conflictDup 6 8 8 10)
theorem t162313_ok : checkTreeNode 12 85 13 [1,3,0,7,0,8,2,12,9,5,6] [] [] t162313 = true := by
  decide +kernel
def t162312 : CertTree := (.conflictDup 4 6 8 11)
theorem t162312_ok : checkTreeNode 12 85 13 [1,3,0,7,12,8,2,0,9,5,6] [] [] t162312 = true := by
  decide +kernel
def t162311 : CertTree := (.dual 10001 [(1429,p 0x264a0e21061e2948),(1428,p 0x1121071a2948)] [])
theorem t162311_ok : checkTreeNode 12 85 13 [1,3,12,7,0,8,2,0,9,5,6] [] [] t162311 = true := by
  decide +kernel
def t162310 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t162310_ok : checkTreeNode 12 85 13 [1,3,0,7,0,8,2,0,9,5,6] [12] [] t162310 = true := by
  decide +kernel
def t124369 : CertTree := (.advance 8 10 t162324)
theorem t124369_ok : checkTreeNode 12 85 12 [1,3,0,9,0,8,2,0,7,5,6] [] [] t124369 = true := by
  dsimp only [t124369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162324_ok]
  decide +kernel
def t124368 : CertTree := (.branch false t162320 [(2,t162321),(4,t162322),(7,t162323)])
theorem t124368_ok : checkTreeNode 12 85 12 [1,3,0,10,0,7,2,0,8,5,6] [] [] t124368 = true := by
  dsimp only [t124368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162320_ok,t162321_ok,t162322_ok,t162323_ok]
  decide +kernel
def t124367 : CertTree := (.branch false t162316 [(2,t162317),(4,t162318),(7,t162319)])
theorem t124367_ok : checkTreeNode 12 85 12 [1,3,0,8,0,7,2,0,10,5,6] [] [] t124367 = true := by
  dsimp only [t124367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162316_ok,t162317_ok,t162318_ok,t162319_ok]
  decide +kernel
def t124366 : CertTree := (.advance 6 8 t162315)
theorem t124366_ok : checkTreeNode 12 85 12 [1,3,0,8,0,7,2,10,0,5,6] [] [] t124366 = true := by
  dsimp only [t124366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162315_ok]
  decide +kernel
def t124365 : CertTree := (.advance 5 7 t162314)
theorem t124365_ok : checkTreeNode 12 85 12 [1,3,0,8,7,10,2,0,9,5,6] [] [] t124365 = true := by
  dsimp only [t124365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162314_ok]
  decide +kernel
def t124364 : CertTree := (.branch false t162310 [(2,t162311),(4,t162312),(7,t162313)])
theorem t124364_ok : checkTreeNode 12 85 12 [1,3,0,7,0,8,2,0,9,5,6] [] [] t124364 = true := by
  dsimp only [t124364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162310_ok,t162311_ok,t162312_ok,t162313_ok]
  decide +kernel
def t87455 : CertTree := (.conflictDup 3 5 6 8)
theorem t87455_ok : checkTreeNode 12 85 11 [1,5,0,9,3,0,2,10,8,7,4] [] [] t87455 = true := by
  decide +kernel
def t87454 : CertTree := (.conflictDup 4 7 8 10)
theorem t87454_ok : checkTreeNode 12 85 11 [1,5,0,9,3,10,2,0,8,7,4] [] [] t87454 = true := by
  decide +kernel
def t87453 : CertTree := (.conflictDup 2 4 8 11)
theorem t87453_ok : checkTreeNode 12 85 11 [1,5,10,9,3,0,2,0,8,7,4] [] [] t87453 = true := by
  decide +kernel
def t87452 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87452_ok : checkTreeNode 12 85 11 [1,5,0,9,3,0,2,0,8,7,4] [10] [] t87452 = true := by
  decide +kernel
def t87451 : CertTree := (.dual 9999 [(909,p 0x44831478a41852082902),(91,p 0x1120c5162906),(545,p 0x3c73142108)] [])
theorem t87451_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,2,10,9,7,4] [] [] t87451 = true := by
  decide +kernel
def t87450 : CertTree := (.conflictDup 1 3 4 6)
theorem t87450_ok : checkTreeNode 12 85 11 [1,5,8,0,3,10,2,0,9,7,4] [] [] t87450 = true := by
  decide +kernel
def t87449 : CertTree := (.conflictDup 1 3 3 5)
theorem t87449_ok : checkTreeNode 12 85 11 [1,5,8,10,3,0,2,0,9,7,4] [] [] t87449 = true := by
  decide +kernel
def t87448 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t87448_ok : checkTreeNode 12 85 11 [1,5,8,0,3,0,2,0,9,7,4] [10] [] t87448 = true := by
  decide +kernel
def t87301 : CertTree := (.advance 9 11 t124369)
theorem t87301_ok : checkTreeNode 12 85 11 [1,3,0,9,0,8,2,0,7,5,6] [] [] t87301 = true := by
  dsimp only [t87301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124369_ok]
  decide +kernel
def t87300 : CertTree := (.conflictDup 6 8 8 10)
theorem t87300_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,2,10,7,5,6] [] [] t87300 = true := by
  decide +kernel
def t87299 : CertTree := (.conflictDup 4 6 8 11)
theorem t87299_ok : checkTreeNode 12 85 11 [1,3,0,9,8,10,2,0,7,5,6] [] [] t87299 = true := by
  decide +kernel
def t87298 : CertTree := (.dual 9 [(1,p 0x2e4a0e4473143188),(1,p 0x1121071e318a)] [])
theorem t87298_ok : checkTreeNode 12 85 11 [1,3,10,9,8,0,2,0,7,5,6] [] [] t87298 = true := by
  decide +kernel
def t87297 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87297_ok : checkTreeNode 12 85 11 [1,3,0,9,8,0,2,0,7,5,6] [10] [] t87297 = true := by
  decide +kernel
def t87296 : CertTree := (.conflictDup 6 8 8 10)
theorem t87296_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,2,10,7,5,6] [] [] t87296 = true := by
  decide +kernel
def t87295 : CertTree := (.conflictDup 5 7 8 10)
theorem t87295_ok : checkTreeNode 12 85 11 [1,3,0,8,9,10,2,0,7,5,6] [] [] t87295 = true := by
  decide +kernel
def t87294 : CertTree := (.conflictDup 2 4 8 11)
theorem t87294_ok : checkTreeNode 12 85 11 [1,3,10,8,9,0,2,0,7,5,6] [] [] t87294 = true := by
  decide +kernel
def t87293 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87293_ok : checkTreeNode 12 85 11 [1,3,0,8,9,0,2,0,7,5,6] [10] [] t87293 = true := by
  decide +kernel
def t87292 : CertTree := (.conflictDup 5 8 8 11)
theorem t87292_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,2,10,8,5,6] [] [] t87292 = true := by
  decide +kernel
def t87291 : CertTree := (.conflictDup 4 7 8 11)
theorem t87291_ok : checkTreeNode 12 85 11 [1,3,0,0,10,7,2,0,8,5,6] [] [] t87291 = true := by
  decide +kernel
def t87290 : CertTree := (.advance 9 11 t124368)
theorem t87290_ok : checkTreeNode 12 85 11 [1,3,0,10,0,7,2,0,8,5,6] [] [] t87290 = true := by
  dsimp only [t87290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124368_ok]
  decide +kernel
def t87289 : CertTree := (.conflictDup 1 3 8 10)
theorem t87289_ok : checkTreeNode 12 85 11 [1,3,10,0,0,7,2,0,8,5,6] [] [] t87289 = true := by
  decide +kernel
def t87288 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t87288_ok : checkTreeNode 12 85 11 [1,3,0,0,0,7,2,0,8,5,6] [10] [] t87288 = true := by
  decide +kernel
def t87287 : CertTree := (.advance 9 11 t124367)
theorem t87287_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,2,0,10,5,6] [] [] t87287 = true := by
  dsimp only [t87287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124367_ok]
  decide +kernel
def t87286 : CertTree := (.advance 9 11 t124366)
theorem t87286_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,2,10,0,5,6] [] [] t87286 = true := by
  dsimp only [t87286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124366_ok]
  decide +kernel
def t87285 : CertTree := (.dual 10005 [(667,p 0x5d72d0716830941442083c718838c2),(1333,p 0x4a52)] [])
theorem t87285_ok : checkTreeNode 12 85 11 [1,3,0,8,10,7,2,0,0,5,6] [] [] t87285 = true := by
  decide +kernel
def t87284 : CertTree := (.dual 5 [(1,p 0x5d121071a2948),(1,p 0x1544841c294a),(1,p 0x8420294a)] [])
theorem t87284_ok : checkTreeNode 12 85 11 [1,3,10,8,0,7,2,0,0,5,6] [] [] t87284 = true := by
  decide +kernel
def t87283 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t87283_ok : checkTreeNode 12 85 11 [1,3,0,8,0,7,2,0,0,5,6] [10] [] t87283 = true := by
  decide +kernel
def t87282 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t87282_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,2,10,8,5,6] [] [] t87282 = true := by
  decide +kernel
def t87281 : CertTree := (.conflictDup 4 7 8 11)
theorem t87281_ok : checkTreeNode 12 85 11 [1,3,0,9,7,10,2,0,8,5,6] [] [] t87281 = true := by
  decide +kernel
def t87280 : CertTree := (.conflictDup 2 4 8 11)
theorem t87280_ok : checkTreeNode 12 85 11 [1,3,10,9,7,0,2,0,8,5,6] [] [] t87280 = true := by
  decide +kernel
def t87279 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87279_ok : checkTreeNode 12 85 11 [1,3,0,9,7,0,2,0,8,5,6] [10] [] t87279 = true := by
  decide +kernel
def t87278 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t87278_ok : checkTreeNode 12 85 11 [1,3,0,8,7,0,2,10,9,5,6] [] [] t87278 = true := by
  decide +kernel
def t87277 : CertTree := (.advance 9 11 t124365)
theorem t87277_ok : checkTreeNode 12 85 11 [1,3,0,8,7,10,2,0,9,5,6] [] [] t87277 = true := by
  dsimp only [t87277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124365_ok]
  decide +kernel
def t87276 : CertTree := (.conflictDup 0 3 8 10)
theorem t87276_ok : checkTreeNode 12 85 11 [1,3,10,8,7,0,2,0,9,5,6] [] [] t87276 = true := by
  decide +kernel
def t87275 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87275_ok : checkTreeNode 12 85 11 [1,3,0,8,7,0,2,0,9,5,6] [10] [] t87275 = true := by
  decide +kernel
def t87274 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t87274_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,2,10,8,5,6] [] [] t87274 = true := by
  decide +kernel
def t87273 : CertTree := (.conflictDup 4 6 8 11)
theorem t87273_ok : checkTreeNode 12 85 11 [1,3,0,7,9,10,2,0,8,5,6] [] [] t87273 = true := by
  decide +kernel
def t87272 : CertTree := (.conflictDup 1 3 8 10)
theorem t87272_ok : checkTreeNode 12 85 11 [1,3,10,7,9,0,2,0,8,5,6] [] [] t87272 = true := by
  decide +kernel
def t87271 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87271_ok : checkTreeNode 12 85 11 [1,3,0,7,9,0,2,0,8,5,6] [10] [] t87271 = true := by
  decide +kernel
def t87270 : CertTree := (.advance 9 11 t124364)
theorem t87270_ok : checkTreeNode 12 85 11 [1,3,0,7,0,8,2,0,9,5,6] [] [] t87270 = true := by
  dsimp only [t87270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t124364_ok]
  decide +kernel
def t87269 : CertTree := (.dual 10000 [(833,p 0x44831439882c518828c2),(834,p 0x1e398a1c318818c2)] [])
theorem t87269_ok : checkTreeNode 12 85 11 [1,3,0,7,8,0,2,10,9,5,6] [] [] t87269 = true := by
  decide +kernel
def t87268 : CertTree := (.conflictDup 4 7 8 11)
theorem t87268_ok : checkTreeNode 12 85 11 [1,3,0,7,8,10,2,0,9,5,6] [] [] t87268 = true := by
  decide +kernel
def t87267 : CertTree := (.conflictDup 1 4 8 11)
theorem t87267_ok : checkTreeNode 12 85 11 [1,3,10,7,8,0,2,0,9,5,6] [] [] t87267 = true := by
  decide +kernel
def t87266 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t87266_ok : checkTreeNode 12 85 11 [1,3,0,7,8,0,2,0,9,5,6] [10] [] t87266 = true := by
  decide +kernel
def t51555 : CertTree := (.conflictDup 6 8 9 11)
theorem t51555_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,2,9,8,7,4] [] [] t51555 = true := by
  decide +kernel
def t51554 : CertTree := (.conflictDup 5 7 9 11)
theorem t51554_ok : checkTreeNode 12 85 10 [1,5,0,0,3,9,2,0,8,7,4] [] [] t51554 = true := by
  decide +kernel
def t51553 : CertTree := (.branch false t87452 [(2,t87453),(5,t87454),(7,t87455)])
theorem t51553_ok : checkTreeNode 12 85 10 [1,5,0,9,3,0,2,0,8,7,4] [] [] t51553 = true := by
  dsimp only [t51553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87452_ok,t87453_ok,t87454_ok,t87455_ok]
  decide +kernel
def t51552 : CertTree := (.conflictDup 0 3 8 10)
theorem t51552_ok : checkTreeNode 12 85 10 [1,5,9,0,3,0,2,0,8,7,4] [] [] t51552 = true := by
  decide +kernel
def t51551 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51551_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,2,0,8,7,4] [9] [] t51551 = true := by
  decide +kernel
def t51550 : CertTree := (.branch false t87448 [(3,t87449),(5,t87450),(7,t87451)])
theorem t51550_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,2,0,9,7,4] [] [] t51550 = true := by
  dsimp only [t51550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87448_ok,t87449_ok,t87450_ok,t87451_ok]
  decide +kernel
def t51549 : CertTree := (.conflictDup 6 8 9 11)
theorem t51549_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,2,9,0,7,4] [] [] t51549 = true := by
  decide +kernel
def t51548 : CertTree := (.conflictDup 5 7 9 11)
theorem t51548_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,2,0,0,7,4] [] [] t51548 = true := by
  decide +kernel
def t51547 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t51547_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,2,0,0,7,4] [] [] t51547 = true := by
  decide +kernel
def t51546 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t51546_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,2,0,0,7,4] [9] [] t51546 = true := by
  decide +kernel
def t51545 : CertTree := (.dual 33 [(2,p 0x990628f2c518828c2),(1,p 0x890628d2c518828c2),(2,p 0x78e628b1c318818c2)] [])
theorem t51545_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,2,9,7,8,4] [] [] t51545 = true := by
  decide +kernel
def t51544 : CertTree := (.conflictDup 4 6 9 11)
theorem t51544_ok : checkTreeNode 12 85 10 [1,5,0,0,3,9,2,0,7,8,4] [] [] t51544 = true := by
  decide +kernel
def t51543 : CertTree := (.conflictDup 3 5 9 11)
theorem t51543_ok : checkTreeNode 12 85 10 [1,5,0,9,3,0,2,0,7,8,4] [] [] t51543 = true := by
  decide +kernel
def t51542 : CertTree := (.conflictDup 0 3 8 10)
theorem t51542_ok : checkTreeNode 12 85 10 [1,5,9,0,3,0,2,0,7,8,4] [] [] t51542 = true := by
  decide +kernel
def t51541 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51541_ok : checkTreeNode 12 85 10 [1,5,0,0,3,0,2,0,7,8,4] [9] [] t51541 = true := by
  decide +kernel
def t51540 : CertTree := (.conflictDup 1 3 9 11)
theorem t51540_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,2,0,7,9,4] [] [] t51540 = true := by
  decide +kernel
def t51539 : CertTree := (.dual 10002 [(93,p 0xb96a48b5205a8e4c931478c41852082902),(561,p 0xb96a48b5205a8e4c831478c41852082902),(94,p 0xb96a48b5205a8e4c831478a41852082902),(327,p 0x2e5a923c73142908),(607,p 0x2e5a923463142908),(94,p 0x2e5292)] [])
theorem t51539_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,2,9,7,0,4] [] [] t51539 = true := by
  decide +kernel
def t51538 : CertTree := (.conflictDup 0 3 4 7)
theorem t51538_ok : checkTreeNode 12 85 10 [1,5,8,0,3,9,2,0,7,0,4] [] [] t51538 = true := by
  decide +kernel
def t51537 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t51537_ok : checkTreeNode 12 85 10 [1,5,8,9,3,0,2,0,7,0,4] [] [] t51537 = true := by
  decide +kernel
def t51536 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t51536_ok : checkTreeNode 12 85 10 [1,5,8,0,3,0,2,0,7,0,4] [9] [] t51536 = true := by
  decide +kernel
def t51535 : CertTree := (.conflictDup 0 3 9 11)
theorem t51535_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,2,0,8,9,4] [] [] t51535 = true := by
  decide +kernel
def t51534 : CertTree := (.dual 10002 [(93,p 0xb96a48b5205a8e4c931478c41852082902),(561,p 0xb96a48b5205a8e4c831478c41852082902),(94,p 0xb96a48b5205a8e4c831478a41852082902),(327,p 0x2e5a923c73142908),(607,p 0x2e5a923463142908),(94,p 0x2e5292)] [])
theorem t51534_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,2,9,8,0,4] [] [] t51534 = true := by
  decide +kernel
def t51533 : CertTree := (.conflictDup 1 3 4 6)
theorem t51533_ok : checkTreeNode 12 85 10 [1,5,7,0,3,9,2,0,8,0,4] [] [] t51533 = true := by
  decide +kernel
def t51532 : CertTree := (.conflictDup 1 3 3 5)
theorem t51532_ok : checkTreeNode 12 85 10 [1,5,7,9,3,0,2,0,8,0,4] [] [] t51532 = true := by
  decide +kernel
def t51531 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c831478c41852082902),(1,p 0x172d492e4a0e44731468a41842082102),(2,p 0x172d492e420e44731468841842082102),(3,p 0x172d4922420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t51531_ok : checkTreeNode 12 85 10 [1,5,7,0,3,0,2,0,8,0,4] [9] [] t51531 = true := by
  decide +kernel
def t51375 : CertTree := (.conflictDup 6 8 9 11)
theorem t51375_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,2,9,7,5,6] [] [] t51375 = true := by
  decide +kernel
def t51374 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t51374_ok : checkTreeNode 12 85 10 [1,3,0,0,9,8,2,0,7,5,6] [] [] t51374 = true := by
  decide +kernel
def t51373 : CertTree := (.advance 5 7 t87301)
theorem t51373_ok : checkTreeNode 12 85 10 [1,3,0,9,0,8,2,0,7,5,6] [] [] t51373 = true := by
  dsimp only [t51373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87301_ok]
  decide +kernel
def t51372 : CertTree := (.conflictDup 1 3 8 10)
theorem t51372_ok : checkTreeNode 12 85 10 [1,3,9,0,0,8,2,0,7,5,6] [] [] t51372 = true := by
  decide +kernel
def t51371 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t51371_ok : checkTreeNode 12 85 10 [1,3,0,0,0,8,2,0,7,5,6] [9] [] t51371 = true := by
  decide +kernel
def t51370 : CertTree := (.conflictDup 6 8 9 11)
theorem t51370_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,9,7,5,6] [] [] t51370 = true := by
  decide +kernel
def t51369 : CertTree := (.conflictDup 5 7 9 11)
theorem t51369_ok : checkTreeNode 12 85 10 [1,3,0,0,8,9,2,0,7,5,6] [] [] t51369 = true := by
  decide +kernel
def t51368 : CertTree := (.branch false t87297 [(2,t87298),(5,t87299),(7,t87300)])
theorem t51368_ok : checkTreeNode 12 85 10 [1,3,0,9,8,0,2,0,7,5,6] [] [] t51368 = true := by
  dsimp only [t51368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87297_ok,t87298_ok,t87299_ok,t87300_ok]
  decide +kernel
def t51367 : CertTree := (.conflictDup 1 3 8 10)
theorem t51367_ok : checkTreeNode 12 85 10 [1,3,9,0,8,0,2,0,7,5,6] [] [] t51367 = true := by
  decide +kernel
def t51366 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51366_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,0,7,5,6] [9] [] t51366 = true := by
  decide +kernel
def t51365 : CertTree := (.conflictDup 6 8 9 11)
theorem t51365_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,2,9,7,5,6] [] [] t51365 = true := by
  decide +kernel
def t51364 : CertTree := (.conflictDup 5 7 9 11)
theorem t51364_ok : checkTreeNode 12 85 10 [1,3,0,8,0,9,2,0,7,5,6] [] [] t51364 = true := by
  decide +kernel
def t51363 : CertTree := (.branch false t87293 [(2,t87294),(5,t87295),(7,t87296)])
theorem t51363_ok : checkTreeNode 12 85 10 [1,3,0,8,9,0,2,0,7,5,6] [] [] t51363 = true := by
  dsimp only [t51363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87293_ok,t87294_ok,t87295_ok,t87296_ok]
  decide +kernel
def t51362 : CertTree := (.conflictDup 1 3 8 10)
theorem t51362_ok : checkTreeNode 12 85 10 [1,3,9,8,0,0,2,0,7,5,6] [] [] t51362 = true := by
  decide +kernel
def t51361 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51361_ok : checkTreeNode 12 85 10 [1,3,0,8,0,0,2,0,7,5,6] [9] [] t51361 = true := by
  decide +kernel
def t51360 : CertTree := (.branch false t87288 [(2,t87289),(3,t87290),(4,t87291),(7,t87292)])
theorem t51360_ok : checkTreeNode 12 85 10 [1,3,0,0,0,7,2,0,8,5,6] [] [] t51360 = true := by
  dsimp only [t51360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87288_ok,t87289_ok,t87290_ok,t87291_ok,t87292_ok]
  decide +kernel
def t51359 : CertTree := (.branch false t87283 [(2,t87284),(4,t87285),(7,t87286),(8,t87287)])
theorem t51359_ok : checkTreeNode 12 85 10 [1,3,0,8,0,7,2,0,0,5,6] [] [] t51359 = true := by
  dsimp only [t51359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87283_ok,t87284_ok,t87285_ok,t87286_ok,t87287_ok]
  decide +kernel
def t51358 : CertTree := (.conflictDup 6 8 9 11)
theorem t51358_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,2,9,8,5,6] [] [] t51358 = true := by
  decide +kernel
def t51357 : CertTree := (.conflictDup 5 7 9 11)
theorem t51357_ok : checkTreeNode 12 85 10 [1,3,0,0,7,9,2,0,8,5,6] [] [] t51357 = true := by
  decide +kernel
def t51356 : CertTree := (.branch false t87279 [(2,t87280),(5,t87281),(7,t87282)])
theorem t51356_ok : checkTreeNode 12 85 10 [1,3,0,9,7,0,2,0,8,5,6] [] [] t51356 = true := by
  dsimp only [t51356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87279_ok,t87280_ok,t87281_ok,t87282_ok]
  decide +kernel
def t51355 : CertTree := (.conflictDup 0 3 8 10)
theorem t51355_ok : checkTreeNode 12 85 10 [1,3,9,0,7,0,2,0,8,5,6] [] [] t51355 = true := by
  decide +kernel
def t51354 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51354_ok : checkTreeNode 12 85 10 [1,3,0,0,7,0,2,0,8,5,6] [9] [] t51354 = true := by
  decide +kernel
def t51353 : CertTree := (.branch false t87275 [(2,t87276),(5,t87277),(7,t87278)])
theorem t51353_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,2,0,9,5,6] [] [] t51353 = true := by
  dsimp only [t51353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87275_ok,t87276_ok,t87277_ok,t87278_ok]
  decide +kernel
def t51352 : CertTree := (.conflictDup 6 8 9 11)
theorem t51352_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,2,9,0,5,6] [] [] t51352 = true := by
  decide +kernel
def t51351 : CertTree := (.conflictDup 5 7 9 11)
theorem t51351_ok : checkTreeNode 12 85 10 [1,3,0,8,7,9,2,0,0,5,6] [] [] t51351 = true := by
  decide +kernel
def t51350 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t51350_ok : checkTreeNode 12 85 10 [1,3,9,8,7,0,2,0,0,5,6] [] [] t51350 = true := by
  decide +kernel
def t51349 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51349_ok : checkTreeNode 12 85 10 [1,3,0,8,7,0,2,0,0,5,6] [9] [] t51349 = true := by
  decide +kernel
def t51348 : CertTree := (.conflictDup 6 8 9 11)
theorem t51348_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,2,9,8,5,6] [] [] t51348 = true := by
  decide +kernel
def t51347 : CertTree := (.conflictDup 5 7 9 11)
theorem t51347_ok : checkTreeNode 12 85 10 [1,3,0,7,0,9,2,0,8,5,6] [] [] t51347 = true := by
  decide +kernel
def t51346 : CertTree := (.branch false t87271 [(2,t87272),(5,t87273),(7,t87274)])
theorem t51346_ok : checkTreeNode 12 85 10 [1,3,0,7,9,0,2,0,8,5,6] [] [] t51346 = true := by
  dsimp only [t51346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87271_ok,t87272_ok,t87273_ok,t87274_ok]
  decide +kernel
def t51345 : CertTree := (.conflictDup 1 4 8 11)
theorem t51345_ok : checkTreeNode 12 85 10 [1,3,9,7,0,0,2,0,8,5,6] [] [] t51345 = true := by
  decide +kernel
def t51344 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t51344_ok : checkTreeNode 12 85 10 [1,3,0,7,0,0,2,0,8,5,6] [9] [] t51344 = true := by
  decide +kernel
def t51343 : CertTree := (.advance 5 7 t87270)
theorem t51343_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,2,0,9,5,6] [] [] t51343 = true := by
  dsimp only [t51343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87270_ok]
  decide +kernel
def t51342 : CertTree := (.conflictDup 6 8 9 11)
theorem t51342_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,2,9,0,5,6] [] [] t51342 = true := by
  decide +kernel
def t51341 : CertTree := (.dual 10004 [(556,p 0x5d72d071683094144a083c718838c2),(277,p 0x174c841c420c24418820c2),(1111,p 0x4a52)] [])
theorem t51341_ok : checkTreeNode 12 85 10 [1,3,0,7,9,8,2,0,0,5,6] [] [] t51341 = true := by
  decide +kernel
def t51340 : CertTree := (.dual 9999 [(3333,p 0x2e8908388418394a)] [])
theorem t51340_ok : checkTreeNode 12 85 10 [1,3,9,7,0,8,2,0,0,5,6] [] [] t51340 = true := by
  decide +kernel
def t51339 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t51339_ok : checkTreeNode 12 85 10 [1,3,0,7,0,8,2,0,0,5,6] [9] [] t51339 = true := by
  decide +kernel
def t51338 : CertTree := (.branch false t87266 [(2,t87267),(5,t87268),(7,t87269)])
theorem t51338_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,2,0,9,5,6] [] [] t51338 = true := by
  dsimp only [t51338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87266_ok,t87267_ok,t87268_ok,t87269_ok]
  decide +kernel
def t51337 : CertTree := (.conflictDup 6 8 9 11)
theorem t51337_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,2,9,0,5,6] [] [] t51337 = true := by
  decide +kernel
def t51336 : CertTree := (.conflictDup 5 7 9 11)
theorem t51336_ok : checkTreeNode 12 85 10 [1,3,0,7,8,9,2,0,0,5,6] [] [] t51336 = true := by
  decide +kernel
def t51335 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t51335_ok : checkTreeNode 12 85 10 [1,3,9,7,8,0,2,0,0,5,6] [] [] t51335 = true := by
  decide +kernel
def t51334 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t51334_ok : checkTreeNode 12 85 10 [1,3,0,7,8,0,2,0,0,5,6] [9] [] t51334 = true := by
  decide +kernel
def t51333 : CertTree := (.conflictDup 6 8 8 10)
theorem t51333_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,9,6,5,7] [] [] t51333 = true := by
  decide +kernel
def t51332 : CertTree := (.conflictDup 5 7 8 10)
theorem t51332_ok : checkTreeNode 12 85 10 [1,3,0,0,8,9,2,0,6,5,7] [] [] t51332 = true := by
  decide +kernel
def t51331 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t51331_ok : checkTreeNode 12 85 10 [1,3,0,9,8,0,2,0,6,5,7] [] [] t51331 = true := by
  decide +kernel
def t51330 : CertTree := (.conflictDup 1 3 9 11)
theorem t51330_ok : checkTreeNode 12 85 10 [1,3,9,0,8,0,2,0,6,5,7] [] [] t51330 = true := by
  decide +kernel
def t51329 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t51329_ok : checkTreeNode 12 85 10 [1,3,0,0,8,0,2,0,6,5,7] [9] [] t51329 = true := by
  decide +kernel
def t27050 : CertTree := (.branch false t51551 [(2,t51552),(3,t51553),(5,t51554),(7,t51555)])
theorem t27050_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,2,0,8,7,4] [] [] t27050 = true := by
  dsimp only [t27050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51551_ok,t51552_ok,t51553_ok,t51554_ok,t51555_ok]
  decide +kernel
def t27049 : CertTree := (.dual 10002 [(968,p 0xb96940b49c990628f2c518828c2),(161,p 0x94a478e628b1c318818c2),(161,p 0x25291e398a1c318818c2)] [])
theorem t27049_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,2,8,0,7,4] [] [] t27049 = true := by
  decide +kernel
def t27048 : CertTree := (.conflictDup 4 6 9 11)
theorem t27048_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,2,0,0,7,4] [] [] t27048 = true := by
  decide +kernel
def t27047 : CertTree := (.conflictDup 3 5 9 11)
theorem t27047_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,2,0,0,7,4] [] [] t27047 = true := by
  decide +kernel
def t27046 : CertTree := (.branch false t51546 [(3,t51547),(5,t51548),(7,t51549),(8,t51550)])
theorem t27046_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,2,0,0,7,4] [] [] t27046 = true := by
  dsimp only [t27046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51546_ok,t51547_ok,t51548_ok,t51549_ok,t51550_ok]
  decide +kernel
def t27045 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t27045_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,2,0,0,7,4] [8] [] t27045 = true := by
  decide +kernel
def t27044 : CertTree := (.branch false t51541 [(2,t51542),(3,t51543),(5,t51544),(7,t51545)])
theorem t27044_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,2,0,7,8,4] [] [] t27044 = true := by
  dsimp only [t27044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51541_ok,t51542_ok,t51543_ok,t51544_ok,t51545_ok]
  decide +kernel
def t27043 : CertTree := (.dual 10000 [(667,p 0x172d4916a40b51c992628f2c518828c2),(333,p 0x172d4916a40b51c890628b2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t27043_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,2,8,7,0,4] [] [] t27043 = true := by
  decide +kernel
def t27042 : CertTree := (.dual 10004 [(392,p 0x172d492e5a0e2d061482933c718838c2),(66,p 0x172d492e5a0e290612828f24418820c2),(1241,p 0x5cb524890838b1c318818c2)] [])
theorem t27042_ok : checkTreeNode 12 85 9 [1,5,0,0,3,8,2,0,7,0,4] [] [] t27042 = true := by
  decide +kernel
def t27041 : CertTree := (.dual 25 [(2,p 0x172d492e520e4c831439882c518828c2),(1,p 0x172d49264a0e44731439882c418820c2)] [])
theorem t27041_ok : checkTreeNode 12 85 9 [1,5,0,8,3,0,2,0,7,0,4] [] [] t27041 = true := by
  decide +kernel
def t27040 : CertTree := (.branch false t51536 [(3,t51537),(5,t51538),(7,t51539),(9,t51540)])
theorem t27040_ok : checkTreeNode 12 85 9 [1,5,8,0,3,0,2,0,7,0,4] [] [] t27040 = true := by
  dsimp only [t27040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51536_ok,t51537_ok,t51538_ok,t51539_ok,t51540_ok]
  decide +kernel
def t27039 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t27039_ok : checkTreeNode 12 85 9 [1,5,0,0,3,0,2,0,7,0,4] [8] [] t27039 = true := by
  decide +kernel
def t27038 : CertTree := (.conflictDup 1 3 9 11)
theorem t27038_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,2,0,0,8,4] [] [] t27038 = true := by
  decide +kernel
def t27037 : CertTree := (.branch false t51531 [(3,t51532),(5,t51533),(7,t51534),(9,t51535)])
theorem t27037_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,2,0,8,0,4] [] [] t27037 = true := by
  dsimp only [t27037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51531_ok,t51532_ok,t51533_ok,t51534_ok,t51535_ok]
  decide +kernel
def t27036 : CertTree := (.dual 11 [(1,p 0x175cb4a05a4e4c931478c41852082902)] [])
theorem t27036_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,2,8,0,0,4] [] [] t27036 = true := by
  decide +kernel
def t27035 : CertTree := (.conflictDup 0 3 4 7)
theorem t27035_ok : checkTreeNode 12 85 9 [1,5,7,0,3,8,2,0,0,0,4] [] [] t27035 = true := by
  decide +kernel
def t27034 : CertTree := (.dual 48 [(2,p 0x5d75cb41c99062873103186),(1,p 0x2ebae4a0e4473143188),(2,p 0x2ebae420e4473143188),(3,p 0x175d121071e318a),(1,p 0x16a508420318c)] [])
theorem t27034_ok : checkTreeNode 12 85 9 [1,5,7,8,3,0,2,0,0,0,4] [] [] t27034 = true := by
  decide +kernel
def t27033 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t27033_ok : checkTreeNode 12 85 9 [1,5,7,0,3,0,2,0,0,0,4] [8] [] t27033 = true := by
  decide +kernel
def t26923 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t26923_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,8,7,5,6] [] [] t26923 = true := by
  decide +kernel
def t26922 : CertTree := (.branch false t51371 [(2,t51372),(3,t51373),(4,t51374),(7,t51375)])
theorem t26922_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,2,0,7,5,6] [] [] t26922 = true := by
  dsimp only [t26922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51371_ok,t51372_ok,t51373_ok,t51374_ok,t51375_ok]
  decide +kernel
def t26921 : CertTree := (.branch false t51366 [(2,t51367),(3,t51368),(5,t51369),(7,t51370)])
theorem t26921_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,2,0,7,5,6] [] [] t26921 = true := by
  dsimp only [t26921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51366_ok,t51367_ok,t51368_ok,t51369_ok,t51370_ok]
  decide +kernel
def t26920 : CertTree := (.branch false t51361 [(2,t51362),(4,t51363),(5,t51364),(7,t51365)])
theorem t26920_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,2,0,7,5,6] [] [] t26920 = true := by
  dsimp only [t26920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51361_ok,t51362_ok,t51363_ok,t51364_ok,t51365_ok]
  decide +kernel
def t26919 : CertTree := (.conflictDup 1 3 9 11)
theorem t26919_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,2,0,7,5,6] [] [] t26919 = true := by
  decide +kernel
def t26918 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t26918_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,0,7,5,6] [8] [] t26918 = true := by
  decide +kernel
def t26917 : CertTree := (.advance 5 7 t51360)
theorem t26917_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,0,8,5,6] [] [] t26917 = true := by
  dsimp only [t26917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51360_ok]
  decide +kernel
def t26916 : CertTree := (.dual 10002 [(323,p 0xb96940b49c5a4c4d13c618830c2),(322,p 0xb96940a49c524c44f24418820c2),(1290,p 0x52523491c318818c2),(1613,p 0x2108)] [])
theorem t26916_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,8,0,5,6] [] [] t26916 = true := by
  decide +kernel
def t26915 : CertTree := (.dual 10006 [(196,p 0xbae5a0e2d0616829344718838c2),(196,p 0xbae5a0e2d061482913c718838c2),(66,p 0xbae5a0e29061282912c518828c2),(1111,p 0x2e890838b1c318818c2)] [])
theorem t26915_ok : checkTreeNode 12 85 9 [1,3,0,0,8,7,2,0,0,5,6] [] [] t26915 = true := by
  decide +kernel
def t26914 : CertTree := (.advance 5 7 t51359)
theorem t26914_ok : checkTreeNode 12 85 9 [1,3,0,8,0,7,2,0,0,5,6] [] [] t26914 = true := by
  dsimp only [t26914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51359_ok]
  decide +kernel
def t26913 : CertTree := (.conflictDup 1 3 9 11)
theorem t26913_ok : checkTreeNode 12 85 9 [1,3,8,0,0,7,2,0,0,5,6] [] [] t26913 = true := by
  decide +kernel
def t26912 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t26912_ok : checkTreeNode 12 85 9 [1,3,0,0,0,7,2,0,0,5,6] [8] [] t26912 = true := by
  decide +kernel
def t26911 : CertTree := (.branch false t51354 [(2,t51355),(3,t51356),(5,t51357),(7,t51358)])
theorem t26911_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,0,8,5,6] [] [] t26911 = true := by
  dsimp only [t26911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51354_ok,t51355_ok,t51356_ok,t51357_ok,t51358_ok]
  decide +kernel
def t26910 : CertTree := (.dual 10000 [(34,p 0xb96940b49cb9462913c718838c2),(894,p 0xb96940b49c990628f2c518828c2),(103,p 0xa4a488e62891c318818c2),(378,p 0x25290e63091c318818c2)] [])
theorem t26910_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,8,0,5,6] [] [] t26910 = true := by
  decide +kernel
def t26909 : CertTree := (.dual 10006 [(196,p 0xbae5a0e2d0616829344718838c2),(196,p 0xbae5a0e2d061482913c718838c2),(66,p 0xbae5a0e29061282912c518828c2),(1111,p 0x2e890838b1c318818c2)] [])
theorem t26909_ok : checkTreeNode 12 85 9 [1,3,0,0,7,8,2,0,0,5,6] [] [] t26909 = true := by
  decide +kernel
def t26908 : CertTree := (.branch false t51349 [(2,t51350),(5,t51351),(7,t51352),(8,t51353)])
theorem t26908_ok : checkTreeNode 12 85 9 [1,3,0,8,7,0,2,0,0,5,6] [] [] t26908 = true := by
  dsimp only [t26908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51349_ok,t51350_ok,t51351_ok,t51352_ok,t51353_ok]
  decide +kernel
def t26907 : CertTree := (.conflictDup 1 3 9 11)
theorem t26907_ok : checkTreeNode 12 85 9 [1,3,8,0,7,0,2,0,0,5,6] [] [] t26907 = true := by
  decide +kernel
def t26906 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t26906_ok : checkTreeNode 12 85 9 [1,3,0,0,7,0,2,0,0,5,6] [8] [] t26906 = true := by
  decide +kernel
def t26905 : CertTree := (.branch false t51344 [(2,t51345),(4,t51346),(5,t51347),(7,t51348)])
theorem t26905_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,2,0,8,5,6] [] [] t26905 = true := by
  dsimp only [t26905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51344_ok,t51345_ok,t51346_ok,t51347_ok,t51348_ok]
  decide +kernel
def t26904 : CertTree := (.dual 10001 [(462,p 0xb96940b49caa2394834518828c2),(461,p 0xb96940b49c9a239482c518828c2),(308,p 0x25291e294a24318818c2)] [])
theorem t26904_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,2,8,0,5,6] [] [] t26904 = true := by
  decide +kernel
def t26903 : CertTree := (.branch false t51339 [(2,t51340),(4,t51341),(7,t51342),(8,t51343)])
theorem t26903_ok : checkTreeNode 12 85 9 [1,3,0,7,0,8,2,0,0,5,6] [] [] t26903 = true := by
  dsimp only [t26903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51339_ok,t51340_ok,t51341_ok,t51342_ok,t51343_ok]
  decide +kernel
def t26902 : CertTree := (.branch false t51334 [(2,t51335),(5,t51336),(7,t51337),(8,t51338)])
theorem t26902_ok : checkTreeNode 12 85 9 [1,3,0,7,8,0,2,0,0,5,6] [] [] t26902 = true := by
  dsimp only [t26902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51334_ok,t51335_ok,t51336_ok,t51337_ok,t51338_ok]
  decide +kernel
def t26901 : CertTree := (.conflictDup 1 3 9 11)
theorem t26901_ok : checkTreeNode 12 85 9 [1,3,8,7,0,0,2,0,0,5,6] [] [] t26901 = true := by
  decide +kernel
def t26900 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t26900_ok : checkTreeNode 12 85 9 [1,3,0,7,0,0,2,0,0,5,6] [8] [] t26900 = true := by
  decide +kernel
def t26899 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t26899_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,8,6,5,7] [] [] t26899 = true := by
  decide +kernel
def t26898 : CertTree := (.dual 10000 [(952,p 0x5ca41c4a0c3cf24418820c2),(477,p 0x26420e3c91c318818c2),(2857,p 0x59218c6)] [])
theorem t26898_ok : checkTreeNode 12 85 9 [1,3,0,0,0,8,2,0,6,5,7] [] [] t26898 = true := by
  decide +kernel
def t26897 : CertTree := (.branch false t51329 [(2,t51330),(3,t51331),(5,t51332),(7,t51333)])
theorem t26897_ok : checkTreeNode 12 85 9 [1,3,0,0,8,0,2,0,6,5,7] [] [] t26897 = true := by
  dsimp only [t26897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t51329_ok,t51330_ok,t51331_ok,t51332_ok,t51333_ok]
  decide +kernel
def t26896 : CertTree := (.dual 7 [(1,p 0x54a41c89e39482c418820c2)] [])
theorem t26896_ok : checkTreeNode 12 85 9 [1,3,0,8,0,0,2,0,6,5,7] [] [] t26896 = true := by
  decide +kernel
def t26895 : CertTree := (.conflictDup 0 3 9 11)
theorem t26895_ok : checkTreeNode 12 85 9 [1,3,8,0,0,0,2,0,6,5,7] [] [] t26895 = true := by
  decide +kernel
def t26894 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t26894_ok : checkTreeNode 12 85 9 [1,3,0,0,0,0,2,0,6,5,7] [8] [] t26894 = true := by
  decide +kernel
def t13508 : CertTree := (.branch false t27045 [(2,t27046),(3,t27047),(5,t27048),(7,t27049),(8,t27050)])
theorem t13508_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,2,0,0,7,4] [] [] t13508 = true := by
  dsimp only [t13508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27045_ok,t27046_ok,t27047_ok,t27048_ok,t27049_ok,t27050_ok]
  decide +kernel
def t13507 : CertTree := (.branch false t27039 [(2,t27040),(3,t27041),(5,t27042),(7,t27043),(9,t27044)])
theorem t13507_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,2,0,7,0,4] [] [] t13507 = true := by
  dsimp only [t13507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27039_ok,t27040_ok,t27041_ok,t27042_ok,t27043_ok,t27044_ok]
  decide +kernel
def t13506 : CertTree := (.dual 10002 [(93,p 0x2eb96940b49cb9462913c718838c2),(842,p 0x2eb96940b49c990628f2c518828c2),(280,p 0x5c94a4398c1c318818c2),(187,p 0xa52818c6)] [])
theorem t13506_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,2,7,0,0,4] [] [] t13506 = true := by
  decide +kernel
def t13505 : CertTree := (.dual 9997 [(370,p 0x2ebae5a0e2d061682913c718838c2),(371,p 0x175d3210710830d1c318818c2),(370,p 0xbae890838d1c318818c2),(370,p 0xbae890838b1c318818c2),(371,p 0xbaa890838b1c318818c2)] [])
theorem t13505_ok : checkTreeNode 12 85 8 [1,5,0,0,3,7,2,0,0,0,4] [] [] t13505 = true := by
  decide +kernel
def t13504 : CertTree := (.dual 10005 [(323,p 0x2ebae5a0e4c931441883c618830c2),(645,p 0x2ebae520e44831439882c518828c2),(1290,p 0x2a4a52)] [])
theorem t13504_ok : checkTreeNode 12 85 8 [1,5,0,7,3,0,2,0,0,0,4] [] [] t13504 = true := by
  decide +kernel
def t13503 : CertTree := (.branch false t27033 [(3,t27034),(5,t27035),(7,t27036),(8,t27037),(9,t27038)])
theorem t13503_ok : checkTreeNode 12 85 8 [1,5,7,0,3,0,2,0,0,0,4] [] [] t13503 = true := by
  dsimp only [t13503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27033_ok,t27034_ok,t27035_ok,t27036_ok,t27037_ok,t27038_ok]
  decide +kernel
def t13502 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t13502_ok : checkTreeNode 12 85 8 [1,5,0,0,3,0,2,0,0,0,4] [7] [] t13502 = true := by
  decide +kernel
def t13391 : CertTree := (.branch false t26918 [(2,t26919),(3,t26920),(4,t26921),(5,t26922),(7,t26923)])
theorem t13391_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,7,5,6] [] [] t13391 = true := by
  dsimp only [t13391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26918_ok,t26919_ok,t26920_ok,t26921_ok,t26922_ok,t26923_ok]
  decide +kernel
def t13390 : CertTree := (.dual 10001 [(308,p 0x172d2816939544f2c518828c2),(615,p 0x172d2816939344f2c518828c2),(154,p 0x1294913c924318818c2),(154,p 0x12948f2c924318818c2),(154,p 0x12948f2c91c318818c2)] [])
theorem t13390_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,7,0,5,6] [] [] t13390 = true := by
  decide +kernel
def t13389 : CertTree := (.branch false t26912 [(2,t26913),(3,t26914),(4,t26915),(7,t26916),(8,t26917)])
theorem t13389_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,2,0,0,5,6] [] [] t13389 = true := by
  dsimp only [t13389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26912_ok,t26913_ok,t26914_ok,t26915_ok,t26916_ok,t26917_ok]
  decide +kernel
def t13388 : CertTree := (.branch false t26906 [(2,t26907),(3,t26908),(5,t26909),(7,t26910),(8,t26911)])
theorem t13388_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,2,0,0,5,6] [] [] t13388 = true := by
  dsimp only [t13388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26906_ok,t26907_ok,t26908_ok,t26909_ok,t26910_ok,t26911_ok]
  decide +kernel
def t13387 : CertTree := (.branch false t26900 [(2,t26901),(4,t26902),(5,t26903),(7,t26904),(8,t26905)])
theorem t13387_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,2,0,0,5,6] [] [] t13387 = true := by
  dsimp only [t13387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26900_ok,t26901_ok,t26902_ok,t26903_ok,t26904_ok,t26905_ok]
  decide +kernel
def t13386 : CertTree := (.conflictDup 0 3 9 11)
theorem t13386_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,2,0,0,5,6] [] [] t13386 = true := by
  decide +kernel
def t13385 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t13385_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,0,5,6] [7] [] t13385 = true := by
  decide +kernel
def t13384 : CertTree := (.branch false t26894 [(2,t26895),(3,t26896),(4,t26897),(5,t26898),(7,t26899)])
theorem t13384_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,6,5,7] [] [] t13384 = true := by
  dsimp only [t13384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26894_ok,t26895_ok,t26896_ok,t26897_ok,t26898_ok,t26899_ok]
  decide +kernel
def t13383 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad22d6816b39344f34518828c2),(1,p 0x2e5ad42d6916b4113cd2c418820c2),(2,p 0x2e5ad42d6916b4113cd24418820c2),(3,p 0x172d6a16b48f34b1c318818c2),(1,p 0x5cb5a86962108),(15,p 0x5ad6)] [])
theorem t13383_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,7,6,5,0] [] [] t13383 = true := by
  decide +kernel
def t13382 : CertTree := (.dual 10000 [(345,p 0x5cb5a85ad25cb41c4a0c44f34518828c2),(345,p 0x5cb5a85ad254a41c4a0c3cf2c418820c2),(344,p 0x5cb5a85ad254941c420c3cd24418820c2),(690,p 0x2e5ad42d6922420e34b1c318818c2)] [])
theorem t13382_ok : checkTreeNode 12 85 8 [1,3,0,0,0,7,2,0,6,5,0] [] [] t13382 = true := by
  decide +kernel
def t13381 : CertTree := (.dual 13 [(1,p 0x5cb5a85ad25cb41c990628f34518828c2),(1,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t13381_ok : checkTreeNode 12 85 8 [1,3,0,0,7,0,2,0,6,5,0] [] [] t13381 = true := by
  decide +kernel
def t13380 : CertTree := (.dual 8 [(1,p 0x5cb5a85ad25ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t13380_ok : checkTreeNode 12 85 8 [1,3,0,7,0,0,2,0,6,5,0] [] [] t13380 = true := by
  decide +kernel
def t13379 : CertTree := (.conflictDup 0 3 8 10)
theorem t13379_ok : checkTreeNode 12 85 8 [1,3,7,0,0,0,2,0,6,5,0] [] [] t13379 = true := by
  decide +kernel
def t13378 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t13378_ok : checkTreeNode 12 85 8 [1,3,0,0,0,0,2,0,6,5,0] [7] [] t13378 = true := by
  decide +kernel
def t6028 : CertTree := (.branch false t13502 [(2,t13503),(3,t13504),(5,t13505),(7,t13506),(8,t13507),(9,t13508)])
theorem t6028_ok : checkTreeNode 12 85 7 [1,5,0,0,3,0,2,0,0,0,4] [] [] t6028 = true := by
  dsimp only [t6028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13502_ok,t13503_ok,t13504_ok,t13505_ok,t13506_ok,t13507_ok,t13508_ok]
  decide +kernel
def t5962 : CertTree := (.branch false t13385 [(2,t13386),(3,t13387),(4,t13388),(5,t13389),(7,t13390),(8,t13391)])
theorem t5962_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,0,0,5,6] [] [] t5962 = true := by
  dsimp only [t5962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13385_ok,t13386_ok,t13387_ok,t13388_ok,t13389_ok,t13390_ok,t13391_ok]
  decide +kernel
def t5961 : CertTree := (.branch false t13378 [(2,t13379),(3,t13380),(4,t13381),(5,t13382),(7,t13383),(10,t13384)])
theorem t5961_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,0,6,5,0] [] [] t5961 = true := by
  dsimp only [t5961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13378_ok,t13379_ok,t13380_ok,t13381_ok,t13382_ok,t13383_ok,t13384_ok]
  decide +kernel
def t5960 : CertTree := (.dual 10000 [(833,p 0xb96b5172d2814939144d2c518828c2),(417,p 0xb96b5172d2814939144d24418820c2),(1250,p 0xb5ac318c),(3750,p 0x5ad6)] [])
theorem t5960_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,6,0,5,0] [] [] t5960 = true := by
  decide +kernel
def t5959 : CertTree := (.dual 10003 [(327,p 0xb96b5175cb41c5a0c5513c718838c2),(196,p 0xb96b51754941c420c3cf24418820c2),(392,p 0xb96b51754941c420c3cb24418820c2),(196,p 0xb96b5174c941c420c3cb24418820c2),(131,p 0x5cb5a8aa2420e3491c318818c2),(653,p 0xb5ac4a52)] [])
theorem t5959_ok : checkTreeNode 12 85 7 [1,3,0,0,0,6,2,0,0,5,0] [] [] t5959 = true := by
  decide +kernel
def t5958 : CertTree := (.dual 9999 [(617,p 0xb96b5175cb41c990628f2c518828c2),(247,p 0xb96b51754a41c88e628f2c518828c2),(617,p 0xb96b51744841c78e628b1c318818c2),(124,p 0x2e5ad455121070e63091c318818c2)] [])
theorem t5958_ok : checkTreeNode 12 85 7 [1,3,0,0,6,0,2,0,0,5,0] [] [] t5958 = true := by
  decide +kernel
def t5957 : CertTree := (.dual 10003 [(476,p 0xb96b51754a41c89e39482c518828c2),(953,p 0xb96b51754a41c89e394824418820c2)] [])
theorem t5957_ok : checkTreeNode 12 85 7 [1,3,0,6,0,0,2,0,0,5,0] [] [] t5957 = true := by
  decide +kernel
def t5956 : CertTree := (.dual 10003 [(488,p 0xb96b5175cb41c9a278c41852082902),(244,p 0xb96b51754a41c89e58841842082102),(488,p 0xb96b51744841c79e58841842082102),(975,p 0xb96b51544841c7962108)] [])
theorem t5956_ok : checkTreeNode 12 85 7 [1,3,6,0,0,0,2,0,0,5,0] [] [] t5956 = true := by
  decide +kernel
def t5955 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f34518828c2),(1,p 0x172d6a2eb9283913cd2c418820c2),(2,p 0x172d6a2eb9083913cd24418820c2),(3,p 0x172d6a2e890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t5955_ok : checkTreeNode 12 85 7 [1,3,0,0,0,0,2,0,0,5,0] [6] [] t5955 = true := by
  decide +kernel
def t2235 : CertTree := (.advance 0 2 t6028)
theorem t2235_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,2,0,0,0,4] [] [] t2235 = true := by
  dsimp only [t2235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6028_ok]
  decide +kernel
def t2234 : CertTree := (.dual 48 [(2,p 0xbaeb96839320c51e6962882),(1,p 0xbaeb9283911cc51a5922082),(2,p 0xbaeb9083911cc51a4922082),(3,p 0xbae890838f18c51638e1882),(1,p 0x16a508420318c10840a1082)] [])
theorem t2234_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,2,0,0,0,4] [5] [] t2234 = true := by
  decide +kernel
def t2192 : CertTree := (.branch false t5955 [(2,t5956),(3,t5957),(4,t5958),(5,t5959),(7,t5960),(8,t5961),(10,t5962)])
theorem t2192_ok : checkTreeNode 12 85 6 [1,3,0,0,0,0,2,0,0,5,0] [] [] t2192 = true := by
  dsimp only [t2192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5955_ok,t5956_ok,t5957_ok,t5958_ok,t5959_ok,t5960_ok,t5961_ok,t5962_ok]
  decide +kernel
end Pure12L85
