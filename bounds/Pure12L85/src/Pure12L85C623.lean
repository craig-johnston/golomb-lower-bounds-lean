import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t179598 : CertTree := (.conflictDup 4 6 7 9)
theorem t179598_ok : checkTreeNode 12 85 13 [2,1,0,4,10,9,8,12,7,6,5] [] [] t179598 = true := by
  decide +kernel
def t179597 : CertTree := (.conflictDup 1 3 8 10)
theorem t179597_ok : checkTreeNode 12 85 13 [2,1,12,4,10,9,8,0,7,6,5] [] [] t179597 = true := by
  decide +kernel
def t179596 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179596_ok : checkTreeNode 12 85 13 [2,1,0,4,10,9,8,0,7,6,5] [12] [] t179596 = true := by
  decide +kernel
def t179595 : CertTree := (.conflictDup 5 7 8 11)
theorem t179595_ok : checkTreeNode 12 85 13 [2,1,0,4,9,7,12,10,8,6,5] [] [] t179595 = true := by
  decide +kernel
def t179594 : CertTree := (.conflictDup 0 4 8 11)
theorem t179594_ok : checkTreeNode 12 85 13 [2,1,12,4,9,7,0,10,8,6,5] [] [] t179594 = true := by
  decide +kernel
def t179593 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t179593_ok : checkTreeNode 12 85 13 [2,1,0,4,9,7,0,10,8,6,5] [12] [] t179593 = true := by
  decide +kernel
def t179592 : CertTree := (.conflictDup 4 7 7 10)
theorem t179592_ok : checkTreeNode 12 85 13 [2,1,0,4,9,7,10,12,8,6,5] [] [] t179592 = true := by
  decide +kernel
def t179591 : CertTree := (.conflictDup 0 4 8 11)
theorem t179591_ok : checkTreeNode 12 85 13 [2,1,12,4,9,7,10,0,8,6,5] [] [] t179591 = true := by
  decide +kernel
def t179590 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179590_ok : checkTreeNode 12 85 13 [2,1,0,4,9,7,10,0,8,6,5] [12] [] t179590 = true := by
  decide +kernel
def t179589 : CertTree := (.conflictDup 3 5 8 10)
theorem t179589_ok : checkTreeNode 12 85 13 [2,1,0,4,12,7,8,9,10,6,5] [] [] t179589 = true := by
  decide +kernel
def t179588 : CertTree := (.conflictDup 2 4 8 10)
theorem t179588_ok : checkTreeNode 12 85 13 [2,1,12,4,0,7,8,9,10,6,5] [] [] t179588 = true := by
  decide +kernel
def t179587 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t179587_ok : checkTreeNode 12 85 13 [2,1,0,4,0,7,8,9,10,6,5] [12] [] t179587 = true := by
  decide +kernel
def t147179 : CertTree := (.branch false t179596 [(2,t179597),(7,t179598)])
theorem t147179_ok : checkTreeNode 12 85 12 [2,1,0,4,10,9,8,0,7,6,5] [] [] t147179 = true := by
  dsimp only [t147179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179596_ok,t179597_ok,t179598_ok]
  decide +kernel
def t147178 : CertTree := (.branch false t179593 [(2,t179594),(6,t179595)])
theorem t147178_ok : checkTreeNode 12 85 12 [2,1,0,4,9,7,0,10,8,6,5] [] [] t147178 = true := by
  dsimp only [t147178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179593_ok,t179594_ok,t179595_ok]
  decide +kernel
def t147177 : CertTree := (.branch false t179590 [(2,t179591),(7,t179592)])
theorem t147177_ok : checkTreeNode 12 85 12 [2,1,0,4,9,7,10,0,8,6,5] [] [] t147177 = true := by
  dsimp only [t147177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179590_ok,t179591_ok,t179592_ok]
  decide +kernel
def t147176 : CertTree := (.branch false t179587 [(2,t179588),(4,t179589)])
theorem t147176_ok : checkTreeNode 12 85 12 [2,1,0,4,0,7,8,9,10,6,5] [] [] t147176 = true := by
  dsimp only [t147176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179587_ok,t179588_ok,t179589_ok]
  decide +kernel
def t107362 : CertTree := (.conflictDup 6 8 8 11)
theorem t107362_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,8,10,7,6,5] [] [] t107362 = true := by
  decide +kernel
def t107361 : CertTree := (.advance 9 11 t147179)
theorem t107361_ok : checkTreeNode 12 85 11 [2,1,0,4,10,9,8,0,7,6,5] [] [] t107361 = true := by
  dsimp only [t107361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147179_ok]
  decide +kernel
def t107360 : CertTree := (.conflictDup 1 3 9 11)
theorem t107360_ok : checkTreeNode 12 85 11 [2,1,10,4,0,9,8,0,7,6,5] [] [] t107360 = true := by
  decide +kernel
def t107359 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107359_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,8,0,7,6,5] [10] [] t107359 = true := by
  decide +kernel
def t107358 : CertTree := (.conflictDup 5 7 8 11)
theorem t107358_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,10,9,7,6,5] [] [] t107358 = true := by
  decide +kernel
def t107357 : CertTree := (.conflictDup 4 6 8 11)
theorem t107357_ok : checkTreeNode 12 85 11 [2,1,0,4,10,8,0,9,7,6,5] [] [] t107357 = true := by
  decide +kernel
def t107356 : CertTree := (.conflictDup 1 3 9 11)
theorem t107356_ok : checkTreeNode 12 85 11 [2,1,10,4,0,8,0,9,7,6,5] [] [] t107356 = true := by
  decide +kernel
def t107355 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107355_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,0,9,7,6,5] [10] [] t107355 = true := by
  decide +kernel
def t107354 : CertTree := (.conflictDup 5 7 7 9)
theorem t107354_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,9,10,7,6,5] [] [] t107354 = true := by
  decide +kernel
def t107353 : CertTree := (.conflictDup 4 6 8 11)
theorem t107353_ok : checkTreeNode 12 85 11 [2,1,0,4,10,8,9,0,7,6,5] [] [] t107353 = true := by
  decide +kernel
def t107352 : CertTree := (.conflictDup 1 3 9 11)
theorem t107352_ok : checkTreeNode 12 85 11 [2,1,10,4,0,8,9,0,7,6,5] [] [] t107352 = true := by
  decide +kernel
def t107351 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107351_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,9,0,7,6,5] [10] [] t107351 = true := by
  decide +kernel
def t107350 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t107350_ok : checkTreeNode 12 85 11 [2,1,0,4,9,0,10,7,8,6,5] [] [] t107350 = true := by
  decide +kernel
def t107349 : CertTree := (.conflictDup 4 6 8 11)
theorem t107349_ok : checkTreeNode 12 85 11 [2,1,0,4,9,10,0,7,8,6,5] [] [] t107349 = true := by
  decide +kernel
def t107348 : CertTree := (.conflictDup 1 3 9 11)
theorem t107348_ok : checkTreeNode 12 85 11 [2,1,10,4,9,0,0,7,8,6,5] [] [] t107348 = true := by
  decide +kernel
def t107347 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107347_ok : checkTreeNode 12 85 11 [2,1,0,4,9,0,0,7,8,6,5] [10] [] t107347 = true := by
  decide +kernel
def t107346 : CertTree := (.conflictDup 5 7 7 9)
theorem t107346_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,8,7,10,6,5] [] [] t107346 = true := by
  decide +kernel
def t107345 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107345_ok : checkTreeNode 12 85 11 [2,1,0,4,10,9,8,7,0,6,5] [] [] t107345 = true := by
  decide +kernel
def t107344 : CertTree := (.conflictDup 1 3 9 11)
theorem t107344_ok : checkTreeNode 12 85 11 [2,1,10,4,0,9,8,7,0,6,5] [] [] t107344 = true := by
  decide +kernel
def t107343 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107343_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,8,7,0,6,5] [10] [] t107343 = true := by
  decide +kernel
def t107342 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t107342_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,10,7,9,6,5] [] [] t107342 = true := by
  decide +kernel
def t107341 : CertTree := (.conflictDup 3 6 7 10)
theorem t107341_ok : checkTreeNode 12 85 11 [2,1,0,4,10,8,0,7,9,6,5] [] [] t107341 = true := by
  decide +kernel
def t107340 : CertTree := (.conflictDup 1 3 9 11)
theorem t107340_ok : checkTreeNode 12 85 11 [2,1,10,4,0,8,0,7,9,6,5] [] [] t107340 = true := by
  decide +kernel
def t107339 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107339_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,0,7,9,6,5] [10] [] t107339 = true := by
  decide +kernel
def t107338 : CertTree := (.conflictDup 6 8 8 10)
theorem t107338_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,9,7,10,6,5] [] [] t107338 = true := by
  decide +kernel
def t107337 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107337_ok : checkTreeNode 12 85 11 [2,1,0,4,10,8,9,7,0,6,5] [] [] t107337 = true := by
  decide +kernel
def t107336 : CertTree := (.conflictDup 1 3 9 11)
theorem t107336_ok : checkTreeNode 12 85 11 [2,1,10,4,0,8,9,7,0,6,5] [] [] t107336 = true := by
  decide +kernel
def t107335 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107335_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,9,7,0,6,5] [10] [] t107335 = true := by
  decide +kernel
def t107334 : CertTree := (.conflictDup 3 6 8 11)
theorem t107334_ok : checkTreeNode 12 85 11 [2,1,0,4,9,8,0,7,10,6,5] [] [] t107334 = true := by
  decide +kernel
def t107333 : CertTree := (.conflictDup 4 6 6 8)
theorem t107333_ok : checkTreeNode 12 85 11 [2,1,0,4,9,8,10,7,0,6,5] [] [] t107333 = true := by
  decide +kernel
def t107332 : CertTree := (.conflictDup 1 3 9 11)
theorem t107332_ok : checkTreeNode 12 85 11 [2,1,10,4,9,8,0,7,0,6,5] [] [] t107332 = true := by
  decide +kernel
def t107331 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107331_ok : checkTreeNode 12 85 11 [2,1,0,4,9,8,0,7,0,6,5] [10] [] t107331 = true := by
  decide +kernel
def t107330 : CertTree := (.conflictDup 3 6 8 11)
theorem t107330_ok : checkTreeNode 12 85 11 [2,1,0,4,8,9,0,7,10,6,5] [] [] t107330 = true := by
  decide +kernel
def t107329 : CertTree := (.conflictDup 4 6 6 8)
theorem t107329_ok : checkTreeNode 12 85 11 [2,1,0,4,8,9,10,7,0,6,5] [] [] t107329 = true := by
  decide +kernel
def t107328 : CertTree := (.conflictDup 1 3 9 11)
theorem t107328_ok : checkTreeNode 12 85 11 [2,1,10,4,8,9,0,7,0,6,5] [] [] t107328 = true := by
  decide +kernel
def t107327 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107327_ok : checkTreeNode 12 85 11 [2,1,0,4,8,9,0,7,0,6,5] [10] [] t107327 = true := by
  decide +kernel
def t107326 : CertTree := (.dual 7 [(1,p 0x1e39482c418820c2)] [])
theorem t107326_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,7,10,8,6,5] [] [] t107326 = true := by
  decide +kernel
def t107325 : CertTree := (.conflictDup 4 6 8 11)
theorem t107325_ok : checkTreeNode 12 85 11 [2,1,0,4,10,9,7,0,8,6,5] [] [] t107325 = true := by
  decide +kernel
def t107324 : CertTree := (.conflictDup 1 3 9 11)
theorem t107324_ok : checkTreeNode 12 85 11 [2,1,10,4,0,9,7,0,8,6,5] [] [] t107324 = true := by
  decide +kernel
def t107323 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107323_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,7,0,8,6,5] [10] [] t107323 = true := by
  decide +kernel
def t107322 : CertTree := (.dual 9999 [(370,p 0x4c931441882c518828c2),(741,p 0x44831439882c518828c2)] [])
theorem t107322_ok : checkTreeNode 12 85 11 [2,1,0,4,9,0,7,10,8,6,5] [] [] t107322 = true := by
  decide +kernel
def t107321 : CertTree := (.conflictDup 4 6 8 11)
theorem t107321_ok : checkTreeNode 12 85 11 [2,1,0,4,9,10,7,0,8,6,5] [] [] t107321 = true := by
  decide +kernel
def t107320 : CertTree := (.conflictDup 1 3 9 11)
theorem t107320_ok : checkTreeNode 12 85 11 [2,1,10,4,9,0,7,0,8,6,5] [] [] t107320 = true := by
  decide +kernel
def t107319 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107319_ok : checkTreeNode 12 85 11 [2,1,0,4,9,0,7,0,8,6,5] [10] [] t107319 = true := by
  decide +kernel
def t107318 : CertTree := (.conflictDup 5 7 8 10)
theorem t107318_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,7,8,10,6,5] [] [] t107318 = true := by
  decide +kernel
def t107317 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107317_ok : checkTreeNode 12 85 11 [2,1,0,4,10,9,7,8,0,6,5] [] [] t107317 = true := by
  decide +kernel
def t107316 : CertTree := (.conflictDup 1 3 9 11)
theorem t107316_ok : checkTreeNode 12 85 11 [2,1,10,4,0,9,7,8,0,6,5] [] [] t107316 = true := by
  decide +kernel
def t107315 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107315_ok : checkTreeNode 12 85 11 [2,1,0,4,0,9,7,8,0,6,5] [10] [] t107315 = true := by
  decide +kernel
def t107314 : CertTree := (.conflictDup 6 8 8 10)
theorem t107314_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,7,9,10,6,5] [] [] t107314 = true := by
  decide +kernel
def t107313 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107313_ok : checkTreeNode 12 85 11 [2,1,0,4,10,8,7,9,0,6,5] [] [] t107313 = true := by
  decide +kernel
def t107312 : CertTree := (.conflictDup 1 3 9 11)
theorem t107312_ok : checkTreeNode 12 85 11 [2,1,10,4,0,8,7,9,0,6,5] [] [] t107312 = true := by
  decide +kernel
def t107311 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107311_ok : checkTreeNode 12 85 11 [2,1,0,4,0,8,7,9,0,6,5] [10] [] t107311 = true := by
  decide +kernel
def t107310 : CertTree := (.conflictDup 3 6 8 11)
theorem t107310_ok : checkTreeNode 12 85 11 [2,1,0,4,9,8,7,0,10,6,5] [] [] t107310 = true := by
  decide +kernel
def t107309 : CertTree := (.conflictDup 4 6 6 8)
theorem t107309_ok : checkTreeNode 12 85 11 [2,1,0,4,9,8,7,10,0,6,5] [] [] t107309 = true := by
  decide +kernel
def t107308 : CertTree := (.conflictDup 1 3 9 11)
theorem t107308_ok : checkTreeNode 12 85 11 [2,1,10,4,9,8,7,0,0,6,5] [] [] t107308 = true := by
  decide +kernel
def t107307 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107307_ok : checkTreeNode 12 85 11 [2,1,0,4,9,8,7,0,0,6,5] [10] [] t107307 = true := by
  decide +kernel
def t107306 : CertTree := (.conflictDup 3 6 8 11)
theorem t107306_ok : checkTreeNode 12 85 11 [2,1,0,4,8,9,7,0,10,6,5] [] [] t107306 = true := by
  decide +kernel
def t107305 : CertTree := (.conflictDup 4 6 6 8)
theorem t107305_ok : checkTreeNode 12 85 11 [2,1,0,4,8,9,7,10,0,6,5] [] [] t107305 = true := by
  decide +kernel
def t107304 : CertTree := (.conflictDup 1 3 9 11)
theorem t107304_ok : checkTreeNode 12 85 11 [2,1,10,4,8,9,7,0,0,6,5] [] [] t107304 = true := by
  decide +kernel
def t107303 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107303_ok : checkTreeNode 12 85 11 [2,1,0,4,8,9,7,0,0,6,5] [10] [] t107303 = true := by
  decide +kernel
def t107302 : CertTree := (.conflictDup 6 8 8 11)
theorem t107302_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,10,9,8,6,5] [] [] t107302 = true := by
  decide +kernel
def t107301 : CertTree := (.conflictDup 3 5 8 10)
theorem t107301_ok : checkTreeNode 12 85 11 [2,1,0,4,10,7,0,9,8,6,5] [] [] t107301 = true := by
  decide +kernel
def t107300 : CertTree := (.conflictDup 1 3 9 11)
theorem t107300_ok : checkTreeNode 12 85 11 [2,1,10,4,0,7,0,9,8,6,5] [] [] t107300 = true := by
  decide +kernel
def t107299 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107299_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,0,9,8,6,5] [10] [] t107299 = true := by
  decide +kernel
def t107298 : CertTree := (.conflictDup 6 8 8 11)
theorem t107298_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,9,10,8,6,5] [] [] t107298 = true := by
  decide +kernel
def t107297 : CertTree := (.conflictDup 3 5 8 10)
theorem t107297_ok : checkTreeNode 12 85 11 [2,1,0,4,10,7,9,0,8,6,5] [] [] t107297 = true := by
  decide +kernel
def t107296 : CertTree := (.conflictDup 1 3 9 11)
theorem t107296_ok : checkTreeNode 12 85 11 [2,1,10,4,0,7,9,0,8,6,5] [] [] t107296 = true := by
  decide +kernel
def t107295 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107295_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,9,0,8,6,5] [10] [] t107295 = true := by
  decide +kernel
def t107294 : CertTree := (.advance 9 11 t147178)
theorem t107294_ok : checkTreeNode 12 85 11 [2,1,0,4,9,7,0,10,8,6,5] [] [] t107294 = true := by
  dsimp only [t107294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147178_ok]
  decide +kernel
def t107293 : CertTree := (.advance 9 11 t147177)
theorem t107293_ok : checkTreeNode 12 85 11 [2,1,0,4,9,7,10,0,8,6,5] [] [] t107293 = true := by
  dsimp only [t107293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147177_ok]
  decide +kernel
def t107292 : CertTree := (.conflictDup 1 3 9 11)
theorem t107292_ok : checkTreeNode 12 85 11 [2,1,10,4,9,7,0,0,8,6,5] [] [] t107292 = true := by
  decide +kernel
def t107291 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107291_ok : checkTreeNode 12 85 11 [2,1,0,4,9,7,0,0,8,6,5] [10] [] t107291 = true := by
  decide +kernel
def t107290 : CertTree := (.conflictDup 5 7 7 9)
theorem t107290_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,10,8,9,6,5] [] [] t107290 = true := by
  decide +kernel
def t107289 : CertTree := (.conflictDup 4 6 7 9)
theorem t107289_ok : checkTreeNode 12 85 11 [2,1,0,4,10,7,0,8,9,6,5] [] [] t107289 = true := by
  decide +kernel
def t107288 : CertTree := (.conflictDup 1 3 9 11)
theorem t107288_ok : checkTreeNode 12 85 11 [2,1,10,4,0,7,0,8,9,6,5] [] [] t107288 = true := by
  decide +kernel
def t107287 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t107287_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,0,8,9,6,5] [10] [] t107287 = true := by
  decide +kernel
def t107286 : CertTree := (.conflictDup 5 7 8 10)
theorem t107286_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,9,8,10,6,5] [] [] t107286 = true := by
  decide +kernel
def t107285 : CertTree := (.conflictDup 4 6 6 8)
theorem t107285_ok : checkTreeNode 12 85 11 [2,1,0,4,10,7,9,8,0,6,5] [] [] t107285 = true := by
  decide +kernel
def t107284 : CertTree := (.conflictDup 1 3 9 11)
theorem t107284_ok : checkTreeNode 12 85 11 [2,1,10,4,0,7,9,8,0,6,5] [] [] t107284 = true := by
  decide +kernel
def t107283 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107283_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,9,8,0,6,5] [10] [] t107283 = true := by
  decide +kernel
def t107282 : CertTree := (.conflictDup 4 6 8 10)
theorem t107282_ok : checkTreeNode 12 85 11 [2,1,0,4,9,7,0,8,10,6,5] [] [] t107282 = true := by
  decide +kernel
def t107281 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107281_ok : checkTreeNode 12 85 11 [2,1,0,4,9,7,10,8,0,6,5] [] [] t107281 = true := by
  decide +kernel
def t107280 : CertTree := (.conflictDup 1 3 9 11)
theorem t107280_ok : checkTreeNode 12 85 11 [2,1,10,4,9,7,0,8,0,6,5] [] [] t107280 = true := by
  decide +kernel
def t107279 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107279_ok : checkTreeNode 12 85 11 [2,1,0,4,9,7,0,8,0,6,5] [10] [] t107279 = true := by
  decide +kernel
def t107278 : CertTree := (.advance 9 11 t147176)
theorem t107278_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,8,9,10,6,5] [] [] t107278 = true := by
  dsimp only [t107278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147176_ok]
  decide +kernel
def t107277 : CertTree := (.conflictDup 4 6 6 8)
theorem t107277_ok : checkTreeNode 12 85 11 [2,1,0,4,10,7,8,9,0,6,5] [] [] t107277 = true := by
  decide +kernel
def t107276 : CertTree := (.conflictDup 1 3 9 11)
theorem t107276_ok : checkTreeNode 12 85 11 [2,1,10,4,0,7,8,9,0,6,5] [] [] t107276 = true := by
  decide +kernel
def t107275 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t107275_ok : checkTreeNode 12 85 11 [2,1,0,4,0,7,8,9,0,6,5] [10] [] t107275 = true := by
  decide +kernel
def t107274 : CertTree := (.conflictDup 4 6 8 10)
theorem t107274_ok : checkTreeNode 12 85 11 [2,1,0,4,9,7,8,0,10,6,5] [] [] t107274 = true := by
  decide +kernel
def t107273 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t107273_ok : checkTreeNode 12 85 11 [2,1,0,4,9,7,8,10,0,6,5] [] [] t107273 = true := by
  decide +kernel
def t107272 : CertTree := (.conflictDup 1 3 9 11)
theorem t107272_ok : checkTreeNode 12 85 11 [2,1,10,4,9,7,8,0,0,6,5] [] [] t107272 = true := by
  decide +kernel
def t107271 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107271_ok : checkTreeNode 12 85 11 [2,1,0,4,9,7,8,0,0,6,5] [10] [] t107271 = true := by
  decide +kernel
def t107270 : CertTree := (.conflictDup 3 6 7 9)
theorem t107270_ok : checkTreeNode 12 85 11 [2,1,0,4,8,7,0,9,10,6,5] [] [] t107270 = true := by
  decide +kernel
def t107269 : CertTree := (.conflictDup 3 6 6 8)
theorem t107269_ok : checkTreeNode 12 85 11 [2,1,0,4,8,7,10,9,0,6,5] [] [] t107269 = true := by
  decide +kernel
def t107268 : CertTree := (.conflictDup 1 3 9 11)
theorem t107268_ok : checkTreeNode 12 85 11 [2,1,10,4,8,7,0,9,0,6,5] [] [] t107268 = true := by
  decide +kernel
def t107267 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107267_ok : checkTreeNode 12 85 11 [2,1,0,4,8,7,0,9,0,6,5] [10] [] t107267 = true := by
  decide +kernel
def t107266 : CertTree := (.conflictDup 5 7 8 10)
theorem t107266_ok : checkTreeNode 12 85 11 [2,1,0,4,8,7,9,0,10,6,5] [] [] t107266 = true := by
  decide +kernel
def t107265 : CertTree := (.conflictDup 3 6 6 8)
theorem t107265_ok : checkTreeNode 12 85 11 [2,1,0,4,8,7,9,10,0,6,5] [] [] t107265 = true := by
  decide +kernel
def t107264 : CertTree := (.conflictDup 1 3 9 11)
theorem t107264_ok : checkTreeNode 12 85 11 [2,1,10,4,8,7,9,0,0,6,5] [] [] t107264 = true := by
  decide +kernel
def t107263 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107263_ok : checkTreeNode 12 85 11 [2,1,0,4,8,7,9,0,0,6,5] [10] [] t107263 = true := by
  decide +kernel
def t69250 : CertTree := (.dual 9997 [(333,p 0x9a2394834518828c2),(667,p 0x89e31482c418820c2),(333,p 0x89e314824418820c2),(667,p 0x1a294a)] [])
theorem t69250_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,8,9,7,6,5] [] [] t69250 = true := by
  decide +kernel
def t69249 : CertTree := (.branch false t107359 [(2,t107360),(4,t107361),(7,t107362)])
theorem t69249_ok : checkTreeNode 12 85 10 [2,1,0,4,0,9,8,0,7,6,5] [] [] t69249 = true := by
  dsimp only [t69249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107359_ok,t107360_ok,t107361_ok,t107362_ok]
  decide +kernel
def t69248 : CertTree := (.conflictDup 3 5 8 10)
theorem t69248_ok : checkTreeNode 12 85 10 [2,1,0,4,9,0,8,0,7,6,5] [] [] t69248 = true := by
  decide +kernel
def t69247 : CertTree := (.conflictDup 2 4 8 10)
theorem t69247_ok : checkTreeNode 12 85 10 [2,1,9,4,0,0,8,0,7,6,5] [] [] t69247 = true := by
  decide +kernel
def t69246 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69246_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,8,0,7,6,5] [9] [] t69246 = true := by
  decide +kernel
def t69245 : CertTree := (.branch false t107355 [(2,t107356),(4,t107357),(6,t107358)])
theorem t69245_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,9,7,6,5] [] [] t69245 = true := by
  dsimp only [t69245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107355_ok,t107356_ok,t107357_ok,t107358_ok]
  decide +kernel
def t69244 : CertTree := (.branch false t107351 [(2,t107352),(4,t107353),(7,t107354)])
theorem t69244_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,9,0,7,6,5] [] [] t69244 = true := by
  dsimp only [t69244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107351_ok,t107352_ok,t107353_ok,t107354_ok]
  decide +kernel
def t69243 : CertTree := (.conflictDup 3 5 8 10)
theorem t69243_ok : checkTreeNode 12 85 10 [2,1,0,4,9,8,0,0,7,6,5] [] [] t69243 = true := by
  decide +kernel
def t69242 : CertTree := (.conflictDup 2 4 8 10)
theorem t69242_ok : checkTreeNode 12 85 10 [2,1,9,4,0,8,0,0,7,6,5] [] [] t69242 = true := by
  decide +kernel
def t69241 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69241_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,0,7,6,5] [9] [] t69241 = true := by
  decide +kernel
def t69240 : CertTree := (.dual 9997 [(333,p 0x9a2394834518828c2),(667,p 0x89e31482c418820c2),(333,p 0x89e314824418820c2),(667,p 0x1a294a)] [])
theorem t69240_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,9,7,8,6,5] [] [] t69240 = true := by
  decide +kernel
def t69239 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a)] [])
theorem t69239_ok : checkTreeNode 12 85 10 [2,1,0,4,0,9,0,7,8,6,5] [] [] t69239 = true := by
  decide +kernel
def t69238 : CertTree := (.branch false t107347 [(2,t107348),(5,t107349),(6,t107350)])
theorem t69238_ok : checkTreeNode 12 85 10 [2,1,0,4,9,0,0,7,8,6,5] [] [] t69238 = true := by
  dsimp only [t69238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107347_ok,t107348_ok,t107349_ok,t107350_ok]
  decide +kernel
def t69237 : CertTree := (.conflictDup 1 4 8 10)
theorem t69237_ok : checkTreeNode 12 85 10 [2,1,9,4,0,0,0,7,8,6,5] [] [] t69237 = true := by
  decide +kernel
def t69236 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t69236_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,0,7,8,6,5] [9] [] t69236 = true := by
  decide +kernel
def t69235 : CertTree := (.conflictDup 6 8 8 10)
theorem t69235_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,8,7,9,6,5] [] [] t69235 = true := by
  decide +kernel
def t69234 : CertTree := (.branch false t107343 [(2,t107344),(4,t107345),(8,t107346)])
theorem t69234_ok : checkTreeNode 12 85 10 [2,1,0,4,0,9,8,7,0,6,5] [] [] t69234 = true := by
  dsimp only [t69234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107343_ok,t107344_ok,t107345_ok,t107346_ok]
  decide +kernel
def t69233 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69233_ok : checkTreeNode 12 85 10 [2,1,0,4,9,0,8,7,0,6,5] [] [] t69233 = true := by
  decide +kernel
def t69232 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t69232_ok : checkTreeNode 12 85 10 [2,1,9,4,0,0,8,7,0,6,5] [] [] t69232 = true := by
  decide +kernel
def t69231 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t69231_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,8,7,0,6,5] [9] [] t69231 = true := by
  decide +kernel
def t69230 : CertTree := (.branch false t107339 [(2,t107340),(4,t107341),(6,t107342)])
theorem t69230_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,7,9,6,5] [] [] t69230 = true := by
  dsimp only [t69230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107339_ok,t107340_ok,t107341_ok,t107342_ok]
  decide +kernel
def t69229 : CertTree := (.branch false t107335 [(2,t107336),(4,t107337),(8,t107338)])
theorem t69229_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,9,7,0,6,5] [] [] t69229 = true := by
  dsimp only [t69229, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107335_ok,t107336_ok,t107337_ok,t107338_ok]
  decide +kernel
def t69228 : CertTree := (.branch false t107331 [(2,t107332),(6,t107333),(8,t107334)])
theorem t69228_ok : checkTreeNode 12 85 10 [2,1,0,4,9,8,0,7,0,6,5] [] [] t69228 = true := by
  dsimp only [t69228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107331_ok,t107332_ok,t107333_ok,t107334_ok]
  decide +kernel
def t69227 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t69227_ok : checkTreeNode 12 85 10 [2,1,9,4,0,8,0,7,0,6,5] [] [] t69227 = true := by
  decide +kernel
def t69226 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69226_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,0,7,0,6,5] [9] [] t69226 = true := by
  decide +kernel
def t69225 : CertTree := (.dual 9 [(1,p 0x1544731439882c518828c2),(1,p 0x1e318c)] [])
theorem t69225_ok : checkTreeNode 12 85 10 [2,1,0,4,8,0,0,7,9,6,5] [] [] t69225 = true := by
  decide +kernel
def t69224 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69224_ok : checkTreeNode 12 85 10 [2,1,0,4,8,0,9,7,0,6,5] [] [] t69224 = true := by
  decide +kernel
def t69223 : CertTree := (.branch false t107327 [(2,t107328),(6,t107329),(8,t107330)])
theorem t69223_ok : checkTreeNode 12 85 10 [2,1,0,4,8,9,0,7,0,6,5] [] [] t69223 = true := by
  dsimp only [t69223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107327_ok,t107328_ok,t107329_ok,t107330_ok]
  decide +kernel
def t69222 : CertTree := (.conflictDup 0 3 3 5)
theorem t69222_ok : checkTreeNode 12 85 10 [2,1,9,4,8,0,0,7,0,6,5] [] [] t69222 = true := by
  decide +kernel
def t69221 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t69221_ok : checkTreeNode 12 85 10 [2,1,0,4,8,0,0,7,0,6,5] [9] [] t69221 = true := by
  decide +kernel
def t69220 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t69220_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,7,9,8,6,5] [] [] t69220 = true := by
  decide +kernel
def t69219 : CertTree := (.branch false t107323 [(2,t107324),(4,t107325),(7,t107326)])
theorem t69219_ok : checkTreeNode 12 85 10 [2,1,0,4,0,9,7,0,8,6,5] [] [] t69219 = true := by
  dsimp only [t69219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107323_ok,t107324_ok,t107325_ok,t107326_ok]
  decide +kernel
def t69218 : CertTree := (.branch false t107319 [(2,t107320),(5,t107321),(7,t107322)])
theorem t69218_ok : checkTreeNode 12 85 10 [2,1,0,4,9,0,7,0,8,6,5] [] [] t69218 = true := by
  dsimp only [t69218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107319_ok,t107320_ok,t107321_ok,t107322_ok]
  decide +kernel
def t69217 : CertTree := (.conflictDup 1 4 8 10)
theorem t69217_ok : checkTreeNode 12 85 10 [2,1,9,4,0,0,7,0,8,6,5] [] [] t69217 = true := by
  decide +kernel
def t69216 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69216_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,7,0,8,6,5] [9] [] t69216 = true := by
  decide +kernel
def t69215 : CertTree := (.conflictDup 6 8 8 10)
theorem t69215_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,7,8,9,6,5] [] [] t69215 = true := by
  decide +kernel
def t69214 : CertTree := (.branch false t107315 [(2,t107316),(4,t107317),(8,t107318)])
theorem t69214_ok : checkTreeNode 12 85 10 [2,1,0,4,0,9,7,8,0,6,5] [] [] t69214 = true := by
  dsimp only [t69214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107315_ok,t107316_ok,t107317_ok,t107318_ok]
  decide +kernel
def t69213 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69213_ok : checkTreeNode 12 85 10 [2,1,0,4,9,0,7,8,0,6,5] [] [] t69213 = true := by
  decide +kernel
def t69212 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t69212_ok : checkTreeNode 12 85 10 [2,1,9,4,0,0,7,8,0,6,5] [] [] t69212 = true := by
  decide +kernel
def t69211 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t69211_ok : checkTreeNode 12 85 10 [2,1,0,4,0,0,7,8,0,6,5] [9] [] t69211 = true := by
  decide +kernel
def t69210 : CertTree := (.conflictDup 5 7 8 10)
theorem t69210_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,7,0,9,6,5] [] [] t69210 = true := by
  decide +kernel
def t69209 : CertTree := (.branch false t107311 [(2,t107312),(4,t107313),(8,t107314)])
theorem t69209_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,7,9,0,6,5] [] [] t69209 = true := by
  dsimp only [t69209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107311_ok,t107312_ok,t107313_ok,t107314_ok]
  decide +kernel
def t69208 : CertTree := (.branch false t107307 [(2,t107308),(7,t107309),(8,t107310)])
theorem t69208_ok : checkTreeNode 12 85 10 [2,1,0,4,9,8,7,0,0,6,5] [] [] t69208 = true := by
  dsimp only [t69208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107307_ok,t107308_ok,t107309_ok,t107310_ok]
  decide +kernel
def t69207 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t69207_ok : checkTreeNode 12 85 10 [2,1,9,4,0,8,7,0,0,6,5] [] [] t69207 = true := by
  decide +kernel
def t69206 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69206_ok : checkTreeNode 12 85 10 [2,1,0,4,0,8,7,0,0,6,5] [9] [] t69206 = true := by
  decide +kernel
def t69205 : CertTree := (.dual 9 [(1,p 0x2e520e44731439882c518828c2),(1,p 0x8420318c)] [])
theorem t69205_ok : checkTreeNode 12 85 10 [2,1,0,4,8,0,7,0,9,6,5] [] [] t69205 = true := by
  decide +kernel
def t69204 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69204_ok : checkTreeNode 12 85 10 [2,1,0,4,8,0,7,9,0,6,5] [] [] t69204 = true := by
  decide +kernel
def t69203 : CertTree := (.branch false t107303 [(2,t107304),(7,t107305),(8,t107306)])
theorem t69203_ok : checkTreeNode 12 85 10 [2,1,0,4,8,9,7,0,0,6,5] [] [] t69203 = true := by
  dsimp only [t69203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107303_ok,t107304_ok,t107305_ok,t107306_ok]
  decide +kernel
def t69202 : CertTree := (.conflictDup 0 3 3 5)
theorem t69202_ok : checkTreeNode 12 85 10 [2,1,9,4,8,0,7,0,0,6,5] [] [] t69202 = true := by
  decide +kernel
def t69201 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t69201_ok : checkTreeNode 12 85 10 [2,1,0,4,8,0,7,0,0,6,5] [9] [] t69201 = true := by
  decide +kernel
def t69200 : CertTree := (.branch false t107299 [(2,t107300),(4,t107301),(6,t107302)])
theorem t69200_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,9,8,6,5] [] [] t69200 = true := by
  dsimp only [t69200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107299_ok,t107300_ok,t107301_ok,t107302_ok]
  decide +kernel
def t69199 : CertTree := (.branch false t107295 [(2,t107296),(4,t107297),(7,t107298)])
theorem t69199_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,9,0,8,6,5] [] [] t69199 = true := by
  dsimp only [t69199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107295_ok,t107296_ok,t107297_ok,t107298_ok]
  decide +kernel
def t69198 : CertTree := (.branch false t107291 [(2,t107292),(6,t107293),(7,t107294)])
theorem t69198_ok : checkTreeNode 12 85 10 [2,1,0,4,9,7,0,0,8,6,5] [] [] t69198 = true := by
  dsimp only [t69198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107291_ok,t107292_ok,t107293_ok,t107294_ok]
  decide +kernel
def t69197 : CertTree := (.conflictDup 1 4 8 10)
theorem t69197_ok : checkTreeNode 12 85 10 [2,1,9,4,0,7,0,0,8,6,5] [] [] t69197 = true := by
  decide +kernel
def t69196 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69196_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,0,8,6,5] [9] [] t69196 = true := by
  decide +kernel
def t69195 : CertTree := (.branch false t107287 [(2,t107288),(4,t107289),(6,t107290)])
theorem t69195_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,8,9,6,5] [] [] t69195 = true := by
  dsimp only [t69195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107287_ok,t107288_ok,t107289_ok,t107290_ok]
  decide +kernel
def t69194 : CertTree := (.branch false t107283 [(2,t107284),(4,t107285),(8,t107286)])
theorem t69194_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,9,8,0,6,5] [] [] t69194 = true := by
  dsimp only [t69194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107283_ok,t107284_ok,t107285_ok,t107286_ok]
  decide +kernel
def t69193 : CertTree := (.branch false t107279 [(2,t107280),(6,t107281),(8,t107282)])
theorem t69193_ok : checkTreeNode 12 85 10 [2,1,0,4,9,7,0,8,0,6,5] [] [] t69193 = true := by
  dsimp only [t69193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107279_ok,t107280_ok,t107281_ok,t107282_ok]
  decide +kernel
def t69192 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t69192_ok : checkTreeNode 12 85 10 [2,1,9,4,0,7,0,8,0,6,5] [] [] t69192 = true := by
  decide +kernel
def t69191 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69191_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,0,8,0,6,5] [9] [] t69191 = true := by
  decide +kernel
def t69190 : CertTree := (.conflictDup 5 7 8 10)
theorem t69190_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,8,0,9,6,5] [] [] t69190 = true := by
  decide +kernel
def t69189 : CertTree := (.branch false t107275 [(2,t107276),(4,t107277),(8,t107278)])
theorem t69189_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,8,9,0,6,5] [] [] t69189 = true := by
  dsimp only [t69189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107275_ok,t107276_ok,t107277_ok,t107278_ok]
  decide +kernel
def t69188 : CertTree := (.branch false t107271 [(2,t107272),(7,t107273),(8,t107274)])
theorem t69188_ok : checkTreeNode 12 85 10 [2,1,0,4,9,7,8,0,0,6,5] [] [] t69188 = true := by
  dsimp only [t69188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107271_ok,t107272_ok,t107273_ok,t107274_ok]
  decide +kernel
def t69187 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t69187_ok : checkTreeNode 12 85 10 [2,1,9,4,0,7,8,0,0,6,5] [] [] t69187 = true := by
  decide +kernel
def t69186 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69186_ok : checkTreeNode 12 85 10 [2,1,0,4,0,7,8,0,0,6,5] [9] [] t69186 = true := by
  decide +kernel
def t69185 : CertTree := (.conflictDup 4 6 8 10)
theorem t69185_ok : checkTreeNode 12 85 10 [2,1,0,4,8,7,0,0,9,6,5] [] [] t69185 = true := by
  decide +kernel
def t69184 : CertTree := (.branch false t107267 [(2,t107268),(6,t107269),(8,t107270)])
theorem t69184_ok : checkTreeNode 12 85 10 [2,1,0,4,8,7,0,9,0,6,5] [] [] t69184 = true := by
  dsimp only [t69184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107267_ok,t107268_ok,t107269_ok,t107270_ok]
  decide +kernel
def t69183 : CertTree := (.branch false t107263 [(2,t107264),(7,t107265),(8,t107266)])
theorem t69183_ok : checkTreeNode 12 85 10 [2,1,0,4,8,7,9,0,0,6,5] [] [] t69183 = true := by
  dsimp only [t69183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107263_ok,t107264_ok,t107265_ok,t107266_ok]
  decide +kernel
def t69182 : CertTree := (.conflictDup 0 3 3 5)
theorem t69182_ok : checkTreeNode 12 85 10 [2,1,9,4,8,7,0,0,0,6,5] [] [] t69182 = true := by
  decide +kernel
def t69181 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t69181_ok : checkTreeNode 12 85 10 [2,1,0,4,8,7,0,0,0,6,5] [9] [] t69181 = true := by
  decide +kernel
def t37059 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x1e6962948)] [])
theorem t37059_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,8,7,6,5] [] [] t37059 = true := by
  decide +kernel
def t37058 : CertTree := (.branch false t69246 [(2,t69247),(4,t69248),(5,t69249),(7,t69250)])
theorem t37058_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,8,0,7,6,5] [] [] t37058 = true := by
  dsimp only [t37058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69246_ok,t69247_ok,t69248_ok,t69249_ok,t69250_ok]
  decide +kernel
def t37057 : CertTree := (.branch false t69241 [(2,t69242),(4,t69243),(6,t69244),(7,t69245)])
theorem t37057_ok : checkTreeNode 12 85 9 [2,1,0,4,0,8,0,0,7,6,5] [] [] t37057 = true := by
  dsimp only [t37057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69241_ok,t69242_ok,t69243_ok,t69244_ok,t69245_ok]
  decide +kernel
def t37056 : CertTree := (.dual 9 [(1,p 0x5d344731439882c518828c2),(2,p 0x89e318c)] [])
theorem t37056_ok : checkTreeNode 12 85 9 [2,1,0,4,8,0,0,0,7,6,5] [] [] t37056 = true := by
  decide +kernel
def t37055 : CertTree := (.conflictDup 0 3 9 11)
theorem t37055_ok : checkTreeNode 12 85 9 [2,1,8,4,0,0,0,0,7,6,5] [] [] t37055 = true := by
  decide +kernel
def t37054 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t37054_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,0,7,6,5] [8] [] t37054 = true := by
  decide +kernel
def t37053 : CertTree := (.branch false t69236 [(2,t69237),(4,t69238),(5,t69239),(6,t69240)])
theorem t37053_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,7,8,6,5] [] [] t37053 = true := by
  dsimp only [t37053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69236_ok,t69237_ok,t69238_ok,t69239_ok,t69240_ok]
  decide +kernel
def t37052 : CertTree := (.branch false t69231 [(2,t69232),(4,t69233),(5,t69234),(8,t69235)])
theorem t37052_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,8,7,0,6,5] [] [] t37052 = true := by
  dsimp only [t37052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69231_ok,t69232_ok,t69233_ok,t69234_ok,t69235_ok]
  decide +kernel
def t37051 : CertTree := (.branch false t69226 [(2,t69227),(4,t69228),(6,t69229),(8,t69230)])
theorem t37051_ok : checkTreeNode 12 85 9 [2,1,0,4,0,8,0,7,0,6,5] [] [] t37051 = true := by
  dsimp only [t37051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69226_ok,t69227_ok,t69228_ok,t69229_ok,t69230_ok]
  decide +kernel
def t37050 : CertTree := (.branch false t69221 [(2,t69222),(5,t69223),(6,t69224),(8,t69225)])
theorem t37050_ok : checkTreeNode 12 85 9 [2,1,0,4,8,0,0,7,0,6,5] [] [] t37050 = true := by
  dsimp only [t37050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69221_ok,t69222_ok,t69223_ok,t69224_ok,t69225_ok]
  decide +kernel
def t37049 : CertTree := (.conflictDup 0 3 9 11)
theorem t37049_ok : checkTreeNode 12 85 9 [2,1,8,4,0,0,0,7,0,6,5] [] [] t37049 = true := by
  decide +kernel
def t37048 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t37048_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,0,7,0,6,5] [8] [] t37048 = true := by
  decide +kernel
def t37047 : CertTree := (.branch false t69216 [(2,t69217),(4,t69218),(5,t69219),(7,t69220)])
theorem t37047_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,7,0,8,6,5] [] [] t37047 = true := by
  dsimp only [t37047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69216_ok,t69217_ok,t69218_ok,t69219_ok,t69220_ok]
  decide +kernel
def t37046 : CertTree := (.branch false t69211 [(2,t69212),(4,t69213),(5,t69214),(8,t69215)])
theorem t37046_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,7,8,0,6,5] [] [] t37046 = true := by
  dsimp only [t37046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69211_ok,t69212_ok,t69213_ok,t69214_ok,t69215_ok]
  decide +kernel
def t37045 : CertTree := (.branch false t69206 [(2,t69207),(4,t69208),(7,t69209),(8,t69210)])
theorem t37045_ok : checkTreeNode 12 85 9 [2,1,0,4,0,8,7,0,0,6,5] [] [] t37045 = true := by
  dsimp only [t37045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69206_ok,t69207_ok,t69208_ok,t69209_ok,t69210_ok]
  decide +kernel
def t37044 : CertTree := (.branch false t69201 [(2,t69202),(5,t69203),(7,t69204),(8,t69205)])
theorem t37044_ok : checkTreeNode 12 85 9 [2,1,0,4,8,0,7,0,0,6,5] [] [] t37044 = true := by
  dsimp only [t37044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69201_ok,t69202_ok,t69203_ok,t69204_ok,t69205_ok]
  decide +kernel
def t37043 : CertTree := (.conflictDup 0 3 9 11)
theorem t37043_ok : checkTreeNode 12 85 9 [2,1,8,4,0,0,7,0,0,6,5] [] [] t37043 = true := by
  decide +kernel
def t37042 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37042_ok : checkTreeNode 12 85 9 [2,1,0,4,0,0,7,0,0,6,5] [8] [] t37042 = true := by
  decide +kernel
def t37041 : CertTree := (.branch false t69196 [(2,t69197),(4,t69198),(6,t69199),(7,t69200)])
theorem t37041_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,0,0,8,6,5] [] [] t37041 = true := by
  dsimp only [t37041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69196_ok,t69197_ok,t69198_ok,t69199_ok,t69200_ok]
  decide +kernel
def t37040 : CertTree := (.branch false t69191 [(2,t69192),(4,t69193),(6,t69194),(8,t69195)])
theorem t37040_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,0,8,0,6,5] [] [] t37040 = true := by
  dsimp only [t37040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69191_ok,t69192_ok,t69193_ok,t69194_ok,t69195_ok]
  decide +kernel
def t37039 : CertTree := (.branch false t69186 [(2,t69187),(4,t69188),(7,t69189),(8,t69190)])
theorem t37039_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,8,0,0,6,5] [] [] t37039 = true := by
  dsimp only [t37039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69186_ok,t69187_ok,t69188_ok,t69189_ok,t69190_ok]
  decide +kernel
def t37038 : CertTree := (.branch false t69181 [(2,t69182),(6,t69183),(7,t69184),(8,t69185)])
theorem t37038_ok : checkTreeNode 12 85 9 [2,1,0,4,8,7,0,0,0,6,5] [] [] t37038 = true := by
  dsimp only [t37038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69181_ok,t69182_ok,t69183_ok,t69184_ok,t69185_ok]
  decide +kernel
def t37037 : CertTree := (.conflictDup 0 3 9 11)
theorem t37037_ok : checkTreeNode 12 85 9 [2,1,8,4,0,7,0,0,0,6,5] [] [] t37037 = true := by
  decide +kernel
def t37036 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37036_ok : checkTreeNode 12 85 9 [2,1,0,4,0,7,0,0,0,6,5] [8] [] t37036 = true := by
  decide +kernel
def t18657 : CertTree := (.branch false t37054 [(2,t37055),(4,t37056),(5,t37057),(6,t37058),(7,t37059)])
theorem t18657_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,0,7,6,5] [] [] t18657 = true := by
  dsimp only [t18657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37054_ok,t37055_ok,t37056_ok,t37057_ok,t37058_ok,t37059_ok]
  decide +kernel
def t18656 : CertTree := (.branch false t37048 [(2,t37049),(4,t37050),(5,t37051),(6,t37052),(8,t37053)])
theorem t18656_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,7,0,6,5] [] [] t18656 = true := by
  dsimp only [t18656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37048_ok,t37049_ok,t37050_ok,t37051_ok,t37052_ok,t37053_ok]
  decide +kernel
def t18655 : CertTree := (.branch false t37042 [(2,t37043),(4,t37044),(5,t37045),(7,t37046),(8,t37047)])
theorem t18655_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,7,0,0,6,5] [] [] t18655 = true := by
  dsimp only [t18655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37042_ok,t37043_ok,t37044_ok,t37045_ok,t37046_ok,t37047_ok]
  decide +kernel
def t18654 : CertTree := (.branch false t37036 [(2,t37037),(4,t37038),(6,t37039),(7,t37040),(8,t37041)])
theorem t18654_ok : checkTreeNode 12 85 8 [2,1,0,4,0,7,0,0,0,6,5] [] [] t18654 = true := by
  dsimp only [t18654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37036_ok,t37037_ok,t37038_ok,t37039_ok,t37040_ok,t37041_ok]
  decide +kernel
def t18653 : CertTree := (.conflictDup 3 5 9 11)
theorem t18653_ok : checkTreeNode 12 85 8 [2,1,0,4,7,0,0,0,0,6,5] [] [] t18653 = true := by
  decide +kernel
def t18652 : CertTree := (.conflictDup 2 4 9 11)
theorem t18652_ok : checkTreeNode 12 85 8 [2,1,7,4,0,0,0,0,0,6,5] [] [] t18652 = true := by
  decide +kernel
def t18651 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t18651_ok : checkTreeNode 12 85 8 [2,1,0,4,0,0,0,0,0,6,5] [7] [] t18651 = true := by
  decide +kernel
def t8694 : CertTree := (.dual 40 [(1,p 0x5d75d74c8314418834618830c2),(1,p 0x5d75d74c8314398834518828c2),(2,p 0x5d75d344731439882c518828c2),(3,p 0xbaa89e318c)] [])
theorem t8694_ok : checkTreeNode 12 85 7 [2,1,0,6,4,0,0,0,0,0,5] [] [] t8694 = true := by
  decide +kernel
def t8693 : CertTree := (.dual 10000 [(385,p 0x5d75d344731468a41852082902),(384,p 0x5d74d344731468a41852082902),(3077,p 0x174d13c63182108),(2308,p 0x2689e318c)] [])
theorem t8693_ok : checkTreeNode 12 85 7 [2,1,6,0,4,0,0,0,0,0,5] [] [] t8693 = true := by
  decide +kernel
def t8692 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t8692_ok : checkTreeNode 12 85 7 [2,1,0,0,4,0,0,0,0,0,5] [6] [] t8692 = true := by
  decide +kernel
def t8675 : CertTree := (.branch false t18651 [(2,t18652),(4,t18653),(5,t18654),(6,t18655),(7,t18656),(8,t18657)])
theorem t8675_ok : checkTreeNode 12 85 7 [2,1,0,4,0,0,0,0,0,6,5] [] [] t8675 = true := by
  dsimp only [t8675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18651_ok,t18652_ok,t18653_ok,t18654_ok,t18655_ok,t18656_ok,t18657_ok]
  decide +kernel
end Pure12L85
