import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t200264 : CertTree := (.conflictDup 3 5 6 8)
theorem t200264_ok : checkTreeNode 12 85 14 [3,1,0,8,13,6,11,10,5,7,2] [] [] t200264 = true := by
  decide +kernel
def t200263 : CertTree := (.conflictDup 1 3 8 11)
theorem t200263_ok : checkTreeNode 12 85 14 [3,1,13,8,0,6,11,10,5,7,2] [] [] t200263 = true := by
  decide +kernel
def t200262 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200262_ok : checkTreeNode 12 85 14 [3,1,0,8,0,6,11,10,5,7,2] [13] [] t200262 = true := by
  decide +kernel
def t200261 : CertTree := (.conflictDup 3 5 5 7)
theorem t200261_ok : checkTreeNode 12 85 14 [3,1,0,8,11,6,13,10,5,7,2] [] [] t200261 = true := by
  decide +kernel
def t200260 : CertTree := (.conflictDup 1 3 8 11)
theorem t200260_ok : checkTreeNode 12 85 14 [3,1,13,8,11,6,0,10,5,7,2] [] [] t200260 = true := by
  decide +kernel
def t200259 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200259_ok : checkTreeNode 12 85 14 [3,1,0,8,11,6,0,10,5,7,2] [13] [] t200259 = true := by
  decide +kernel
def t200258 : CertTree := (.conflictDup 4 7 7 11)
theorem t200258_ok : checkTreeNode 12 85 14 [3,1,0,8,11,6,10,13,5,7,2] [] [] t200258 = true := by
  decide +kernel
def t200257 : CertTree := (.conflictDup 1 3 8 11)
theorem t200257_ok : checkTreeNode 12 85 14 [3,1,13,8,11,6,10,0,5,7,2] [] [] t200257 = true := by
  decide +kernel
def t200256 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200256_ok : checkTreeNode 12 85 14 [3,1,0,8,11,6,10,0,5,7,2] [13] [] t200256 = true := by
  decide +kernel
def t200255 : CertTree := (.conflictDup 4 7 7 11)
theorem t200255_ok : checkTreeNode 12 85 14 [3,1,0,8,10,6,11,13,5,7,2] [] [] t200255 = true := by
  decide +kernel
def t200254 : CertTree := (.conflictDup 1 3 8 11)
theorem t200254_ok : checkTreeNode 12 85 14 [3,1,13,8,10,6,11,0,5,7,2] [] [] t200254 = true := by
  decide +kernel
def t200253 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200253_ok : checkTreeNode 12 85 14 [3,1,0,8,10,6,11,0,5,7,2] [13] [] t200253 = true := by
  decide +kernel
def t200252 : CertTree := (.conflictDup 5 7 8 10)
theorem t200252_ok : checkTreeNode 12 85 14 [3,1,7,0,10,6,12,9,5,13,2] [] [] t200252 = true := by
  decide +kernel
def t200251 : CertTree := (.conflictDup 1 4 6 8)
theorem t200251_ok : checkTreeNode 12 85 14 [3,1,7,13,10,6,12,9,5,0,2] [] [] t200251 = true := by
  decide +kernel
def t200250 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t200250_ok : checkTreeNode 12 85 14 [3,1,7,0,10,6,12,9,5,0,2] [13] [] t200250 = true := by
  decide +kernel
def t200249 : CertTree := (.conflictDup 5 7 9 11)
theorem t200249_ok : checkTreeNode 12 85 14 [3,1,7,0,10,6,9,12,5,13,2] [] [] t200249 = true := by
  decide +kernel
def t200248 : CertTree := (.conflictDup 1 4 6 8)
theorem t200248_ok : checkTreeNode 12 85 14 [3,1,7,13,10,6,9,12,5,0,2] [] [] t200248 = true := by
  decide +kernel
def t200247 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t200247_ok : checkTreeNode 12 85 14 [3,1,7,0,10,6,9,12,5,0,2] [13] [] t200247 = true := by
  decide +kernel
def t200246 : CertTree := (.conflictDup 4 6 9 11)
theorem t200246_ok : checkTreeNode 12 85 14 [3,1,7,0,9,6,10,12,5,13,2] [] [] t200246 = true := by
  decide +kernel
def t200245 : CertTree := (.conflictDup 3 5 6 8)
theorem t200245_ok : checkTreeNode 12 85 14 [3,1,7,13,9,6,10,12,5,0,2] [] [] t200245 = true := by
  decide +kernel
def t200244 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t200244_ok : checkTreeNode 12 85 14 [3,1,7,0,9,6,10,12,5,0,2] [13] [] t200244 = true := by
  decide +kernel
def t183344 : CertTree := (.branch false t200262 [(2,t200263),(4,t200264)])
theorem t183344_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,11,10,5,7,2] [] [] t183344 = true := by
  dsimp only [t183344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200262_ok,t200263_ok,t200264_ok]
  decide +kernel
def t183343 : CertTree := (.branch false t200259 [(2,t200260),(6,t200261)])
theorem t183343_ok : checkTreeNode 12 85 13 [3,1,0,8,11,6,0,10,5,7,2] [] [] t183343 = true := by
  dsimp only [t183343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200259_ok,t200260_ok,t200261_ok]
  decide +kernel
def t183342 : CertTree := (.branch false t200256 [(2,t200257),(7,t200258)])
theorem t183342_ok : checkTreeNode 12 85 13 [3,1,0,8,11,6,10,0,5,7,2] [] [] t183342 = true := by
  dsimp only [t183342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200256_ok,t200257_ok,t200258_ok]
  decide +kernel
def t183341 : CertTree := (.branch false t200253 [(2,t200254),(7,t200255)])
theorem t183341_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,11,0,5,7,2] [] [] t183341 = true := by
  dsimp only [t183341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200253_ok,t200254_ok,t200255_ok]
  decide +kernel
def t183340 : CertTree := (.conflictDup 7 9 9 11)
theorem t183340_ok : checkTreeNode 12 85 13 [3,1,7,0,10,6,0,9,5,12,2] [] [] t183340 = true := by
  decide +kernel
def t183339 : CertTree := (.branch false t200250 [(3,t200251),(9,t200252)])
theorem t183339_ok : checkTreeNode 12 85 13 [3,1,7,0,10,6,12,9,5,0,2] [] [] t183339 = true := by
  dsimp only [t183339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200250_ok,t200251_ok,t200252_ok]
  decide +kernel
def t183338 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t183338_ok : checkTreeNode 12 85 13 [3,1,7,12,10,6,0,9,5,0,2] [] [] t183338 = true := by
  decide +kernel
def t183337 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t183337_ok : checkTreeNode 12 85 13 [3,1,7,0,10,6,0,9,5,0,2] [12] [] t183337 = true := by
  decide +kernel
def t183336 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t183336_ok : checkTreeNode 12 85 13 [3,1,7,0,10,6,9,0,5,12,2] [] [] t183336 = true := by
  decide +kernel
def t183335 : CertTree := (.branch false t200247 [(3,t200248),(9,t200249)])
theorem t183335_ok : checkTreeNode 12 85 13 [3,1,7,0,10,6,9,12,5,0,2] [] [] t183335 = true := by
  dsimp only [t183335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200247_ok,t200248_ok,t200249_ok]
  decide +kernel
def t183334 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t183334_ok : checkTreeNode 12 85 13 [3,1,7,12,10,6,9,0,5,0,2] [] [] t183334 = true := by
  decide +kernel
def t183333 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t183333_ok : checkTreeNode 12 85 13 [3,1,7,0,10,6,9,0,5,0,2] [12] [] t183333 = true := by
  decide +kernel
def t183332 : CertTree := (.dual 2 [(1,p 0x2508122106)] [])
theorem t183332_ok : checkTreeNode 12 85 13 [3,1,7,0,9,6,10,0,5,12,2] [] [] t183332 = true := by
  decide +kernel
def t183331 : CertTree := (.branch false t200244 [(3,t200245),(9,t200246)])
theorem t183331_ok : checkTreeNode 12 85 13 [3,1,7,0,9,6,10,12,5,0,2] [] [] t183331 = true := by
  dsimp only [t183331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200244_ok,t200245_ok,t200246_ok]
  decide +kernel
def t183330 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c420c),(1666,p 0xb5284210)] [])
theorem t183330_ok : checkTreeNode 12 85 13 [3,1,7,12,9,6,10,0,5,0,2] [] [] t183330 = true := by
  decide +kernel
def t183329 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t183329_ok : checkTreeNode 12 85 13 [3,1,7,0,9,6,10,0,5,0,2] [12] [] t183329 = true := by
  decide +kernel
def t153408 : CertTree := (.advance 8 10 t183344)
theorem t153408_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,11,10,5,7,2] [] [] t153408 = true := by
  dsimp only [t153408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183344_ok]
  decide +kernel
def t153407 : CertTree := (.advance 8 10 t183343)
theorem t153407_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,0,10,5,7,2] [] [] t153407 = true := by
  dsimp only [t153407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183343_ok]
  decide +kernel
def t153406 : CertTree := (.conflictDup 1 3 8 10)
theorem t153406_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,0,10,5,7,2] [] [] t153406 = true := by
  decide +kernel
def t153405 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153405_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,0,10,5,7,2] [11] [] t153405 = true := by
  decide +kernel
def t153404 : CertTree := (.conflictDup 5 7 7 9)
theorem t153404_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,10,11,5,7,2] [] [] t153404 = true := by
  decide +kernel
def t153403 : CertTree := (.advance 8 10 t183342)
theorem t153403_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,10,0,5,7,2] [] [] t153403 = true := by
  dsimp only [t153403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183342_ok]
  decide +kernel
def t153402 : CertTree := (.conflictDup 1 3 8 10)
theorem t153402_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,10,0,5,7,2] [] [] t153402 = true := by
  decide +kernel
def t153401 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153401_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,10,0,5,7,2] [11] [] t153401 = true := by
  decide +kernel
def t153400 : CertTree := (.conflictDup 4 6 7 9)
theorem t153400_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,0,11,5,7,2] [] [] t153400 = true := by
  decide +kernel
def t153399 : CertTree := (.advance 8 10 t183341)
theorem t153399_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,11,0,5,7,2] [] [] t153399 = true := by
  dsimp only [t153399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183341_ok]
  decide +kernel
def t153398 : CertTree := (.conflictDup 1 3 8 10)
theorem t153398_ok : checkTreeNode 12 85 12 [3,1,11,8,10,6,0,0,5,7,2] [] [] t153398 = true := by
  decide +kernel
def t153397 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t153397_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,0,0,5,7,2] [11] [] t153397 = true := by
  decide +kernel
def t153396 : CertTree := (.conflictDup 0 3 9 11)
theorem t153396_ok : checkTreeNode 12 85 12 [3,1,9,0,8,6,0,7,5,11,2] [] [] t153396 = true := by
  decide +kernel
def t153395 : CertTree := (.dual 9998 [(714,p 0xb96a48b52068c41852082902),(2857,p 0xb5282108)] [])
theorem t153395_ok : checkTreeNode 12 85 12 [3,1,9,0,8,6,11,7,5,0,2] [] [] t153395 = true := by
  decide +kernel
def t153394 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t153394_ok : checkTreeNode 12 85 12 [3,1,9,11,8,6,0,7,5,0,2] [] [] t153394 = true := by
  decide +kernel
def t153393 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t153393_ok : checkTreeNode 12 85 12 [3,1,9,0,8,6,0,7,5,0,2] [11] [] t153393 = true := by
  decide +kernel
def t153392 : CertTree := (.conflictDup 5 7 9 11)
theorem t153392_ok : checkTreeNode 12 85 12 [3,1,8,0,10,6,7,0,5,11,2] [] [] t153392 = true := by
  decide +kernel
def t153391 : CertTree := (.conflictDup 4 6 7 9)
theorem t153391_ok : checkTreeNode 12 85 12 [3,1,8,0,10,6,7,11,5,0,2] [] [] t153391 = true := by
  decide +kernel
def t153390 : CertTree := (.conflictDup 0 4 4 7)
theorem t153390_ok : checkTreeNode 12 85 12 [3,1,8,11,10,6,7,0,5,0,2] [] [] t153390 = true := by
  decide +kernel
def t153389 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t153389_ok : checkTreeNode 12 85 12 [3,1,8,0,10,6,7,0,5,0,2] [11] [] t153389 = true := by
  decide +kernel
def t153388 : CertTree := (.conflictDup 3 5 7 9)
theorem t153388_ok : checkTreeNode 12 85 12 [3,1,0,9,7,6,8,11,5,10,2] [] [] t153388 = true := by
  decide +kernel
def t153387 : CertTree := (.conflictDup 1 3 9 11)
theorem t153387_ok : checkTreeNode 12 85 12 [3,1,11,9,7,6,8,0,5,10,2] [] [] t153387 = true := by
  decide +kernel
def t153386 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t153386_ok : checkTreeNode 12 85 12 [3,1,0,9,7,6,8,0,5,10,2] [11] [] t153386 = true := by
  decide +kernel
def t153385 : CertTree := (.conflictDup 4 6 9 11)
theorem t153385_ok : checkTreeNode 12 85 12 [3,1,8,0,7,6,0,10,5,11,2] [] [] t153385 = true := by
  decide +kernel
def t153384 : CertTree := (.dual 4999 [(263,p 0x172d4916a40a51c78c41862083102),(1579,p 0xb5282108)] [])
theorem t153384_ok : checkTreeNode 12 85 12 [3,1,8,0,7,6,11,10,5,0,2] [] [] t153384 = true := by
  decide +kernel
def t153383 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t153383_ok : checkTreeNode 12 85 12 [3,1,8,11,7,6,0,10,5,0,2] [] [] t153383 = true := by
  decide +kernel
def t153382 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t153382_ok : checkTreeNode 12 85 12 [3,1,8,0,7,6,0,10,5,0,2] [11] [] t153382 = true := by
  decide +kernel
def t153381 : CertTree := (.conflictDup 4 6 9 11)
theorem t153381_ok : checkTreeNode 12 85 12 [3,1,8,0,7,6,10,0,5,11,2] [] [] t153381 = true := by
  decide +kernel
def t153380 : CertTree := (.conflictDup 5 7 7 9)
theorem t153380_ok : checkTreeNode 12 85 12 [3,1,8,0,7,6,10,11,5,0,2] [] [] t153380 = true := by
  decide +kernel
def t153379 : CertTree := (.conflictDup 0 4 4 7)
theorem t153379_ok : checkTreeNode 12 85 12 [3,1,8,11,7,6,10,0,5,0,2] [] [] t153379 = true := by
  decide +kernel
def t153378 : CertTree := (.dual 48 [(2,p 0xb96a4972d0712830841478c41852082902),(1,p 0x5cb524b92838841868a41842082102),(2,p 0x5cb524b90838841868841842082102),(3,p 0x2e5a9244841c2908),(1,p 0x16a5084202108)] [])
theorem t153378_ok : checkTreeNode 12 85 12 [3,1,8,0,7,6,10,0,5,0,2] [11] [] t153378 = true := by
  decide +kernel
def t153377 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t153377_ok : checkTreeNode 12 85 12 [3,1,0,7,0,6,11,9,5,8,2] [] [] t153377 = true := by
  decide +kernel
def t153376 : CertTree := (.conflictDup 3 6 7 11)
theorem t153376_ok : checkTreeNode 12 85 12 [3,1,0,7,11,6,0,9,5,8,2] [] [] t153376 = true := by
  decide +kernel
def t153375 : CertTree := (.conflictDup 0 3 8 11)
theorem t153375_ok : checkTreeNode 12 85 12 [3,1,11,7,0,6,0,9,5,8,2] [] [] t153375 = true := by
  decide +kernel
def t153374 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153374_ok : checkTreeNode 12 85 12 [3,1,0,7,0,6,0,9,5,8,2] [11] [] t153374 = true := by
  decide +kernel
def t153373 : CertTree := (.branch false t183337 [(3,t183338),(6,t183339),(9,t183340)])
theorem t153373_ok : checkTreeNode 12 85 12 [3,1,7,0,10,6,0,9,5,0,2] [] [] t153373 = true := by
  dsimp only [t153373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183337_ok,t183338_ok,t183339_ok,t183340_ok]
  decide +kernel
def t153372 : CertTree := (.branch false t183333 [(3,t183334),(7,t183335),(9,t183336)])
theorem t153372_ok : checkTreeNode 12 85 12 [3,1,7,0,10,6,9,0,5,0,2] [] [] t153372 = true := by
  dsimp only [t153372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183333_ok,t183334_ok,t183335_ok,t183336_ok]
  decide +kernel
def t153371 : CertTree := (.branch false t183329 [(3,t183330),(7,t183331),(9,t183332)])
theorem t153371_ok : checkTreeNode 12 85 12 [3,1,7,0,9,6,10,0,5,0,2] [] [] t153371 = true := by
  dsimp only [t153371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183329_ok,t183330_ok,t183331_ok,t183332_ok]
  decide +kernel
def t113825 : CertTree := (.branch false t153405 [(2,t153406),(4,t153407),(6,t153408)])
theorem t113825_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,10,5,7,2] [] [] t113825 = true := by
  dsimp only [t113825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153405_ok,t153406_ok,t153407_ok,t153408_ok]
  decide +kernel
def t113824 : CertTree := (.branch false t153401 [(2,t153402),(4,t153403),(7,t153404)])
theorem t113824_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,10,0,5,7,2] [] [] t113824 = true := by
  dsimp only [t113824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153401_ok,t153402_ok,t153403_ok,t153404_ok]
  decide +kernel
def t113823 : CertTree := (.branch false t153397 [(2,t153398),(6,t153399),(7,t153400)])
theorem t113823_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,0,0,5,7,2] [] [] t113823 = true := by
  dsimp only [t113823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153397_ok,t153398_ok,t153399_ok,t153400_ok]
  decide +kernel
def t113822 : CertTree := (.conflictDup 0 3 8 11)
theorem t113822_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,0,0,5,7,2] [] [] t113822 = true := by
  decide +kernel
def t113821 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t113821_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,0,5,7,2] [10] [] t113821 = true := by
  decide +kernel
def t113820 : CertTree := (.conflictDup 7 9 9 11)
theorem t113820_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,7,5,10,2] [] [] t113820 = true := by
  decide +kernel
def t113819 : CertTree := (.conflictDup 3 5 6 8)
theorem t113819_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,10,7,5,0,2] [] [] t113819 = true := by
  decide +kernel
def t113818 : CertTree := (.conflictDup 0 3 4 6)
theorem t113818_ok : checkTreeNode 12 85 11 [3,1,10,9,8,6,0,7,5,0,2] [] [] t113818 = true := by
  decide +kernel
def t113817 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113817_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,7,5,0,2] [10] [] t113817 = true := by
  decide +kernel
def t113816 : CertTree := (.branch false t153393 [(3,t153394),(6,t153395),(9,t153396)])
theorem t113816_ok : checkTreeNode 12 85 11 [3,1,9,0,8,6,0,7,5,0,2] [] [] t113816 = true := by
  dsimp only [t113816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153393_ok,t153394_ok,t153395_ok,t153396_ok]
  decide +kernel
def t113815 : CertTree := (.conflictDup 5 7 8 11)
theorem t113815_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,10,7,5,9,2] [] [] t113815 = true := by
  decide +kernel
def t113814 : CertTree := (.conflictDup 4 6 8 11)
theorem t113814_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,0,7,5,9,2] [] [] t113814 = true := by
  decide +kernel
def t113813 : CertTree := (.conflictDup 1 3 9 11)
theorem t113813_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,0,7,5,9,2] [] [] t113813 = true := by
  decide +kernel
def t113812 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113812_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,7,5,9,2] [10] [] t113812 = true := by
  decide +kernel
def t113811 : CertTree := (.conflictDup 7 9 9 11)
theorem t113811_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,7,5,10,2] [] [] t113811 = true := by
  decide +kernel
def t113810 : CertTree := (.conflictDup 3 5 6 8)
theorem t113810_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,10,7,5,0,2] [] [] t113810 = true := by
  decide +kernel
def t113809 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t113809_ok : checkTreeNode 12 85 11 [3,1,10,8,9,6,0,7,5,0,2] [] [] t113809 = true := by
  decide +kernel
def t113808 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113808_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,7,5,0,2] [10] [] t113808 = true := by
  decide +kernel
def t113807 : CertTree := (.conflictDup 3 5 8 11)
theorem t113807_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,7,0,5,10,2] [] [] t113807 = true := by
  decide +kernel
def t113806 : CertTree := (.conflictDup 3 5 6 8)
theorem t113806_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,7,10,5,0,2] [] [] t113806 = true := by
  decide +kernel
def t113805 : CertTree := (.conflictDup 0 3 4 6)
theorem t113805_ok : checkTreeNode 12 85 11 [3,1,10,9,8,6,7,0,5,0,2] [] [] t113805 = true := by
  decide +kernel
def t113804 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113804_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,7,0,5,0,2] [10] [] t113804 = true := by
  decide +kernel
def t113803 : CertTree := (.dual 10001 [(1429,p 0x1e314824418818c2),(1428,p 0x18a50e18c4)] [])
theorem t113803_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,7,10,5,9,2] [] [] t113803 = true := by
  decide +kernel
def t113802 : CertTree := (.conflictDup 4 6 8 11)
theorem t113802_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,7,0,5,9,2] [] [] t113802 = true := by
  decide +kernel
def t113801 : CertTree := (.conflictDup 1 3 9 11)
theorem t113801_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,7,0,5,9,2] [] [] t113801 = true := by
  decide +kernel
def t113800 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113800_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,7,0,5,9,2] [10] [] t113800 = true := by
  decide +kernel
def t113799 : CertTree := (.conflictDup 3 5 8 11)
theorem t113799_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,7,0,5,10,2] [] [] t113799 = true := by
  decide +kernel
def t113798 : CertTree := (.conflictDup 4 6 7 9)
theorem t113798_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,7,10,5,0,2] [] [] t113798 = true := by
  decide +kernel
def t113797 : CertTree := (.conflictDup 0 4 4 7)
theorem t113797_ok : checkTreeNode 12 85 11 [3,1,10,8,9,6,7,0,5,0,2] [] [] t113797 = true := by
  decide +kernel
def t113796 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113796_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,7,0,5,0,2] [10] [] t113796 = true := by
  decide +kernel
def t113795 : CertTree := (.conflictDup 0 3 9 11)
theorem t113795_ok : checkTreeNode 12 85 11 [3,1,8,0,0,6,7,0,5,10,2] [] [] t113795 = true := by
  decide +kernel
def t113794 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e68841842082102)] [])
theorem t113794_ok : checkTreeNode 12 85 11 [3,1,8,0,0,6,7,10,5,0,2] [] [] t113794 = true := by
  decide +kernel
def t113793 : CertTree := (.branch false t153389 [(3,t153390),(7,t153391),(9,t153392)])
theorem t113793_ok : checkTreeNode 12 85 11 [3,1,8,0,10,6,7,0,5,0,2] [] [] t113793 = true := by
  dsimp only [t113793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153389_ok,t153390_ok,t153391_ok,t153392_ok]
  decide +kernel
def t113792 : CertTree := (.dual 16 [(2,p 0x172d49264a0e21061e3148),(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a488420314a)] [])
theorem t113792_ok : checkTreeNode 12 85 11 [3,1,8,10,0,6,7,0,5,0,2] [] [] t113792 = true := by
  decide +kernel
def t113791 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t113791_ok : checkTreeNode 12 85 11 [3,1,8,0,0,6,7,0,5,0,2] [10] [] t113791 = true := by
  decide +kernel
def t113790 : CertTree := (.branch false t153386 [(2,t153387),(7,t153388)])
theorem t113790_ok : checkTreeNode 12 85 11 [3,1,0,9,7,6,8,0,5,10,2] [] [] t113790 = true := by
  dsimp only [t113790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153386_ok,t153387_ok,t153388_ok]
  decide +kernel
def t113789 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t113789_ok : checkTreeNode 12 85 11 [3,1,0,9,7,6,8,10,5,0,2] [] [] t113789 = true := by
  decide +kernel
def t113788 : CertTree := (.conflictDup 0 3 5 7)
theorem t113788_ok : checkTreeNode 12 85 11 [3,1,10,9,7,6,8,0,5,0,2] [] [] t113788 = true := by
  decide +kernel
def t113787 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113787_ok : checkTreeNode 12 85 11 [3,1,0,9,7,6,8,0,5,0,2] [10] [] t113787 = true := by
  decide +kernel
def t113786 : CertTree := (.conflictDup 3 5 7 9)
theorem t113786_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,0,10,5,9,2] [] [] t113786 = true := by
  decide +kernel
def t113785 : CertTree := (.conflictDup 5 7 8 11)
theorem t113785_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,10,0,5,9,2] [] [] t113785 = true := by
  decide +kernel
def t113784 : CertTree := (.conflictDup 1 3 9 11)
theorem t113784_ok : checkTreeNode 12 85 11 [3,1,10,8,7,6,0,0,5,9,2] [] [] t113784 = true := by
  decide +kernel
def t113783 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t113783_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,0,0,5,9,2] [10] [] t113783 = true := by
  decide +kernel
def t113782 : CertTree := (.conflictDup 3 5 8 10)
theorem t113782_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,0,9,5,10,2] [] [] t113782 = true := by
  decide +kernel
def t113781 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113781_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,10,9,5,0,2] [] [] t113781 = true := by
  decide +kernel
def t113780 : CertTree := (.conflictDup 0 3 7 9)
theorem t113780_ok : checkTreeNode 12 85 11 [3,1,10,8,7,6,0,9,5,0,2] [] [] t113780 = true := by
  decide +kernel
def t113779 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113779_ok : checkTreeNode 12 85 11 [3,1,0,8,7,6,0,9,5,0,2] [10] [] t113779 = true := by
  decide +kernel
def t113778 : CertTree := (.conflictDup 0 3 9 11)
theorem t113778_ok : checkTreeNode 12 85 11 [3,1,8,0,7,6,0,0,5,10,2] [] [] t113778 = true := by
  decide +kernel
def t113777 : CertTree := (.branch false t153382 [(3,t153383),(6,t153384),(9,t153385)])
theorem t113777_ok : checkTreeNode 12 85 11 [3,1,8,0,7,6,0,10,5,0,2] [] [] t113777 = true := by
  dsimp only [t113777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153382_ok,t153383_ok,t153384_ok,t153385_ok]
  decide +kernel
def t113776 : CertTree := (.branch false t153378 [(3,t153379),(7,t153380),(9,t153381)])
theorem t113776_ok : checkTreeNode 12 85 11 [3,1,8,0,7,6,10,0,5,0,2] [] [] t113776 = true := by
  dsimp only [t113776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153378_ok,t153379_ok,t153380_ok,t153381_ok]
  decide +kernel
def t113775 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t113775_ok : checkTreeNode 12 85 11 [3,1,8,10,7,6,0,0,5,0,2] [] [] t113775 = true := by
  decide +kernel
def t113774 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t113774_ok : checkTreeNode 12 85 11 [3,1,8,0,7,6,0,0,5,0,2] [10] [] t113774 = true := by
  decide +kernel
def t113773 : CertTree := (.branch false t153374 [(2,t153375),(4,t153376),(6,t153377)])
theorem t113773_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,0,9,5,8,2] [] [] t113773 = true := by
  dsimp only [t113773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153374_ok,t153375_ok,t153376_ok,t153377_ok]
  decide +kernel
def t113772 : CertTree := (.conflictDup 5 7 8 11)
theorem t113772_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,10,8,5,9,2] [] [] t113772 = true := by
  decide +kernel
def t113771 : CertTree := (.conflictDup 4 6 8 11)
theorem t113771_ok : checkTreeNode 12 85 11 [3,1,0,7,10,6,0,8,5,9,2] [] [] t113771 = true := by
  decide +kernel
def t113770 : CertTree := (.conflictDup 1 3 9 11)
theorem t113770_ok : checkTreeNode 12 85 11 [3,1,10,7,0,6,0,8,5,9,2] [] [] t113770 = true := by
  decide +kernel
def t113769 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113769_ok : checkTreeNode 12 85 11 [3,1,0,7,0,6,0,8,5,9,2] [10] [] t113769 = true := by
  decide +kernel
def t113768 : CertTree := (.conflictDup 4 6 8 10)
theorem t113768_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,0,8,5,10,2] [] [] t113768 = true := by
  decide +kernel
def t113767 : CertTree := (.conflictDup 3 5 5 7)
theorem t113767_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,10,8,5,0,2] [] [] t113767 = true := by
  decide +kernel
def t113766 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t113766_ok : checkTreeNode 12 85 11 [3,1,10,7,9,6,0,8,5,0,2] [] [] t113766 = true := by
  decide +kernel
def t113765 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113765_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,0,8,5,0,2] [10] [] t113765 = true := by
  decide +kernel
def t113764 : CertTree := (.conflictDup 4 6 8 10)
theorem t113764_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,8,0,5,10,2] [] [] t113764 = true := by
  decide +kernel
def t113763 : CertTree := (.conflictDup 4 6 7 9)
theorem t113763_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,8,10,5,0,2] [] [] t113763 = true := by
  decide +kernel
def t113762 : CertTree := (.conflictDup 0 3 5 7)
theorem t113762_ok : checkTreeNode 12 85 11 [3,1,10,7,9,6,8,0,5,0,2] [] [] t113762 = true := by
  decide +kernel
def t113761 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113761_ok : checkTreeNode 12 85 11 [3,1,0,7,9,6,8,0,5,0,2] [10] [] t113761 = true := by
  decide +kernel
def t113760 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t113760_ok : checkTreeNode 12 85 11 [3,1,7,0,0,6,0,9,5,10,2] [] [] t113760 = true := by
  decide +kernel
def t113759 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e68841842082102)] [])
theorem t113759_ok : checkTreeNode 12 85 11 [3,1,7,0,0,6,10,9,5,0,2] [] [] t113759 = true := by
  decide +kernel
def t113758 : CertTree := (.advance 0 3 t153373)
theorem t113758_ok : checkTreeNode 12 85 11 [3,1,7,0,10,6,0,9,5,0,2] [] [] t113758 = true := by
  dsimp only [t113758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153373_ok]
  decide +kernel
def t113757 : CertTree := (.dual 10000 [(64,p 0xb96a48b520990730f18a40c51852882942),(1019,p 0x2e5a922d482641cc3c62902946),(63,p 0x172d492641cc3c62902946),(128,p 0xb96a49120e61e2948),(382,p 0xb96a4911ce61a2948),(382,p 0x16a50739c314a),(64,p 0x14a50739c314a),(382,p 0x14a50739c294a)] [])
theorem t113757_ok : checkTreeNode 12 85 11 [3,1,7,10,0,6,0,9,5,0,2] [] [] t113757 = true := by
  decide +kernel
def t113756 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t113756_ok : checkTreeNode 12 85 11 [3,1,7,0,0,6,0,9,5,0,2] [10] [] t113756 = true := by
  decide +kernel
def t113755 : CertTree := (.conflictDup 5 7 8 10)
theorem t113755_ok : checkTreeNode 12 85 11 [3,1,7,0,0,6,9,0,5,10,2] [] [] t113755 = true := by
  decide +kernel
def t113754 : CertTree := (.conflictDup 5 7 7 9)
theorem t113754_ok : checkTreeNode 12 85 11 [3,1,7,0,0,6,9,10,5,0,2] [] [] t113754 = true := by
  decide +kernel
def t113753 : CertTree := (.advance 0 3 t153372)
theorem t113753_ok : checkTreeNode 12 85 11 [3,1,7,0,10,6,9,0,5,0,2] [] [] t113753 = true := by
  dsimp only [t113753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153372_ok]
  decide +kernel
def t113752 : CertTree := (.dual 16 [(2,p 0x172d49264a0e21061e3148),(1,p 0x172d49264a0e21061e2948),(1,p 0xb96a488420314a)] [])
theorem t113752_ok : checkTreeNode 12 85 11 [3,1,7,10,0,6,9,0,5,0,2] [] [] t113752 = true := by
  decide +kernel
def t113751 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e25062278c41852082902),(1,p 0x172d492e4a0e21061e68a41842082102),(2,p 0x172d492e420e21061e68841842082102),(3,p 0xb96a49121071a2908),(1,p 0x5a942108162108)] [])
theorem t113751_ok : checkTreeNode 12 85 11 [3,1,7,0,0,6,9,0,5,0,2] [10] [] t113751 = true := by
  decide +kernel
def t113750 : CertTree := (.conflictDup 4 6 8 10)
theorem t113750_ok : checkTreeNode 12 85 11 [3,1,7,0,9,6,0,0,5,10,2] [] [] t113750 = true := by
  decide +kernel
def t113749 : CertTree := (.conflictDup 4 6 7 9)
theorem t113749_ok : checkTreeNode 12 85 11 [3,1,7,0,9,6,0,10,5,0,2] [] [] t113749 = true := by
  decide +kernel
def t113748 : CertTree := (.advance 0 3 t153371)
theorem t113748_ok : checkTreeNode 12 85 11 [3,1,7,0,9,6,10,0,5,0,2] [] [] t113748 = true := by
  dsimp only [t113748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153371_ok]
  decide +kernel
def t113747 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t113747_ok : checkTreeNode 12 85 11 [3,1,7,10,9,6,0,0,5,0,2] [] [] t113747 = true := by
  decide +kernel
def t113746 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839478c41852082902),(1,p 0x172d492e990730739468a41842082102),(2,p 0x172d492e890730739468841842082102),(3,p 0xb96a4914473982908),(1,p 0x5a9444739c2108)] [])
theorem t113746_ok : checkTreeNode 12 85 11 [3,1,7,0,9,6,0,0,5,0,2] [10] [] t113746 = true := by
  decide +kernel
def t74946 : CertTree := (.branch false t113821 [(2,t113822),(4,t113823),(6,t113824),(7,t113825)])
theorem t74946_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,0,5,7,2] [] [] t74946 = true := by
  dsimp only [t74946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113821_ok,t113822_ok,t113823_ok,t113824_ok,t113825_ok]
  decide +kernel
def t74945 : CertTree := (.conflictDup 4 6 8 10)
theorem t74945_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,7,5,9,2] [] [] t74945 = true := by
  decide +kernel
def t74944 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t74944_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,9,7,5,0,2] [] [] t74944 = true := by
  decide +kernel
def t74943 : CertTree := (.branch false t113817 [(2,t113818),(6,t113819),(9,t113820)])
theorem t74943_ok : checkTreeNode 12 85 10 [3,1,0,9,8,6,0,7,5,0,2] [] [] t74943 = true := by
  dsimp only [t74943, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113817_ok,t113818_ok,t113819_ok,t113820_ok]
  decide +kernel
def t74942 : CertTree := (.advance 1 3 t113816)
theorem t74942_ok : checkTreeNode 12 85 10 [3,1,9,0,8,6,0,7,5,0,2] [] [] t74942 = true := by
  dsimp only [t74942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113816_ok]
  decide +kernel
def t74941 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t74941_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,7,5,0,2] [9] [] t74941 = true := by
  decide +kernel
def t74940 : CertTree := (.branch false t113812 [(2,t113813),(4,t113814),(6,t113815)])
theorem t74940_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,7,5,9,2] [] [] t74940 = true := by
  dsimp only [t74940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113812_ok,t113813_ok,t113814_ok,t113815_ok]
  decide +kernel
def t74939 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74939_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,9,7,5,0,2] [] [] t74939 = true := by
  decide +kernel
def t74938 : CertTree := (.branch false t113808 [(2,t113809),(6,t113810),(9,t113811)])
theorem t74938_ok : checkTreeNode 12 85 10 [3,1,0,8,9,6,0,7,5,0,2] [] [] t74938 = true := by
  dsimp only [t74938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113808_ok,t113809_ok,t113810_ok,t113811_ok]
  decide +kernel
def t74937 : CertTree := (.dual 10003 [(426,p 0xb96a48b520990730f18a40c51862882942),(106,p 0xb96a49120e61a3148),(1596,p 0xb96a49120e61a2948),(106,p 0x16a51120e61a2948),(213,p 0x16a50739c294a)] [])
theorem t74937_ok : checkTreeNode 12 85 10 [3,1,9,8,0,6,0,7,5,0,2] [] [] t74937 = true := by
  decide +kernel
def t74936 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74936_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,7,5,0,2] [9] [] t74936 = true := by
  decide +kernel
def t74935 : CertTree := (.conflictDup 4 6 8 10)
theorem t74935_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,7,0,5,9,2] [] [] t74935 = true := by
  decide +kernel
def t74934 : CertTree := (.conflictDup 4 6 7 9)
theorem t74934_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,7,9,5,0,2] [] [] t74934 = true := by
  decide +kernel
def t74933 : CertTree := (.branch false t113804 [(2,t113805),(7,t113806),(9,t113807)])
theorem t74933_ok : checkTreeNode 12 85 10 [3,1,0,9,8,6,7,0,5,0,2] [] [] t74933 = true := by
  dsimp only [t74933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113804_ok,t113805_ok,t113806_ok,t113807_ok]
  decide +kernel
def t74932 : CertTree := (.conflictDup 0 3 5 7)
theorem t74932_ok : checkTreeNode 12 85 10 [3,1,9,0,8,6,7,0,5,0,2] [] [] t74932 = true := by
  decide +kernel
def t74931 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74931_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,7,0,5,0,2] [9] [] t74931 = true := by
  decide +kernel
def t74930 : CertTree := (.branch false t113800 [(2,t113801),(4,t113802),(7,t113803)])
theorem t74930_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,7,0,5,9,2] [] [] t74930 = true := by
  dsimp only [t74930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113800_ok,t113801_ok,t113802_ok,t113803_ok]
  decide +kernel
def t74929 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74929_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,7,9,5,0,2] [] [] t74929 = true := by
  decide +kernel
def t74928 : CertTree := (.branch false t113796 [(2,t113797),(7,t113798),(9,t113799)])
theorem t74928_ok : checkTreeNode 12 85 10 [3,1,0,8,9,6,7,0,5,0,2] [] [] t74928 = true := by
  dsimp only [t74928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113796_ok,t113797_ok,t113798_ok,t113799_ok]
  decide +kernel
def t74927 : CertTree := (.conflictDup 0 3 5 7)
theorem t74927_ok : checkTreeNode 12 85 10 [3,1,9,8,0,6,7,0,5,0,2] [] [] t74927 = true := by
  decide +kernel
def t74926 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74926_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,7,0,5,0,2] [9] [] t74926 = true := by
  decide +kernel
def t74925 : CertTree := (.branch false t113791 [(3,t113792),(4,t113793),(7,t113794),(9,t113795)])
theorem t74925_ok : checkTreeNode 12 85 10 [3,1,8,0,0,6,7,0,5,0,2] [] [] t74925 = true := by
  dsimp only [t74925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113791_ok,t113792_ok,t113793_ok,t113794_ok,t113795_ok]
  decide +kernel
def t74924 : CertTree := (.conflictDup 5 7 8 10)
theorem t74924_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,8,0,5,9,2] [] [] t74924 = true := by
  decide +kernel
def t74923 : CertTree := (.conflictDup 5 7 7 9)
theorem t74923_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,8,9,5,0,2] [] [] t74923 = true := by
  decide +kernel
def t74922 : CertTree := (.branch false t113787 [(2,t113788),(7,t113789),(9,t113790)])
theorem t74922_ok : checkTreeNode 12 85 10 [3,1,0,9,7,6,8,0,5,0,2] [] [] t74922 = true := by
  dsimp only [t74922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113787_ok,t113788_ok,t113789_ok,t113790_ok]
  decide +kernel
def t74921 : CertTree := (.conflictDup 0 3 4 6)
theorem t74921_ok : checkTreeNode 12 85 10 [3,1,9,0,7,6,8,0,5,0,2] [] [] t74921 = true := by
  decide +kernel
def t74920 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t74920_ok : checkTreeNode 12 85 10 [3,1,0,0,7,6,8,0,5,0,2] [9] [] t74920 = true := by
  decide +kernel
def t74919 : CertTree := (.branch false t113783 [(2,t113784),(6,t113785),(7,t113786)])
theorem t74919_ok : checkTreeNode 12 85 10 [3,1,0,8,7,6,0,0,5,9,2] [] [] t74919 = true := by
  dsimp only [t74919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113783_ok,t113784_ok,t113785_ok,t113786_ok]
  decide +kernel
def t74918 : CertTree := (.branch false t113779 [(2,t113780),(6,t113781),(9,t113782)])
theorem t74918_ok : checkTreeNode 12 85 10 [3,1,0,8,7,6,0,9,5,0,2] [] [] t74918 = true := by
  dsimp only [t74918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113779_ok,t113780_ok,t113781_ok,t113782_ok]
  decide +kernel
def t74917 : CertTree := (.conflictDup 3 5 5 7)
theorem t74917_ok : checkTreeNode 12 85 10 [3,1,0,8,7,6,9,0,5,0,2] [] [] t74917 = true := by
  decide +kernel
def t74916 : CertTree := (.conflictDup 0 3 4 6)
theorem t74916_ok : checkTreeNode 12 85 10 [3,1,9,8,7,6,0,0,5,0,2] [] [] t74916 = true := by
  decide +kernel
def t74915 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t74915_ok : checkTreeNode 12 85 10 [3,1,0,8,7,6,0,0,5,0,2] [9] [] t74915 = true := by
  decide +kernel
def t74914 : CertTree := (.branch false t113774 [(3,t113775),(6,t113776),(7,t113777),(9,t113778)])
theorem t74914_ok : checkTreeNode 12 85 10 [3,1,8,0,7,6,0,0,5,0,2] [] [] t74914 = true := by
  dsimp only [t74914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113774_ok,t113775_ok,t113776_ok,t113777_ok,t113778_ok]
  decide +kernel
def t74913 : CertTree := (.advance 9 11 t113773)
theorem t74913_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,0,9,5,8,2] [] [] t74913 = true := by
  dsimp only [t74913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113773_ok]
  decide +kernel
def t74912 : CertTree := (.conflictDup 5 7 8 11)
theorem t74912_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,9,0,5,8,2] [] [] t74912 = true := by
  decide +kernel
def t74911 : CertTree := (.conflictDup 4 6 8 11)
theorem t74911_ok : checkTreeNode 12 85 10 [3,1,0,7,9,6,0,0,5,8,2] [] [] t74911 = true := by
  decide +kernel
def t74910 : CertTree := (.conflictDup 1 3 9 11)
theorem t74910_ok : checkTreeNode 12 85 10 [3,1,9,7,0,6,0,0,5,8,2] [] [] t74910 = true := by
  decide +kernel
def t74909 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t74909_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,0,0,5,8,2] [9] [] t74909 = true := by
  decide +kernel
def t74908 : CertTree := (.branch false t113769 [(2,t113770),(4,t113771),(6,t113772)])
theorem t74908_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,0,8,5,9,2] [] [] t74908 = true := by
  dsimp only [t74908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113769_ok,t113770_ok,t113771_ok,t113772_ok]
  decide +kernel
def t74907 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74907_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,9,8,5,0,2] [] [] t74907 = true := by
  decide +kernel
def t74906 : CertTree := (.branch false t113765 [(2,t113766),(6,t113767),(9,t113768)])
theorem t74906_ok : checkTreeNode 12 85 10 [3,1,0,7,9,6,0,8,5,0,2] [] [] t74906 = true := by
  dsimp only [t74906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113765_ok,t113766_ok,t113767_ok,t113768_ok]
  decide +kernel
def t74905 : CertTree := (.conflictDup 0 3 7 9)
theorem t74905_ok : checkTreeNode 12 85 10 [3,1,9,7,0,6,0,8,5,0,2] [] [] t74905 = true := by
  decide +kernel
def t74904 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74904_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,0,8,5,0,2] [9] [] t74904 = true := by
  decide +kernel
def t74903 : CertTree := (.conflictDup 5 7 8 10)
theorem t74903_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,8,0,5,9,2] [] [] t74903 = true := by
  decide +kernel
def t74902 : CertTree := (.conflictDup 5 7 7 9)
theorem t74902_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,8,9,5,0,2] [] [] t74902 = true := by
  decide +kernel
def t74901 : CertTree := (.branch false t113761 [(2,t113762),(7,t113763),(9,t113764)])
theorem t74901_ok : checkTreeNode 12 85 10 [3,1,0,7,9,6,8,0,5,0,2] [] [] t74901 = true := by
  dsimp only [t74901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113761_ok,t113762_ok,t113763_ok,t113764_ok]
  decide +kernel
def t74900 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e3148),(1666,p 0x16a508420294a)] [])
theorem t74900_ok : checkTreeNode 12 85 10 [3,1,9,7,0,6,8,0,5,0,2] [] [] t74900 = true := by
  decide +kernel
def t74899 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74899_ok : checkTreeNode 12 85 10 [3,1,0,7,0,6,8,0,5,0,2] [9] [] t74899 = true := by
  decide +kernel
def t74898 : CertTree := (.conflictDup 4 6 8 10)
theorem t74898_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,0,0,5,9,2] [] [] t74898 = true := by
  decide +kernel
def t74897 : CertTree := (.conflictDup 4 6 7 9)
theorem t74897_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,0,9,5,0,2] [] [] t74897 = true := by
  decide +kernel
def t74896 : CertTree := (.conflictDup 3 5 5 7)
theorem t74896_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,9,0,5,0,2] [] [] t74896 = true := by
  decide +kernel
def t74895 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t74895_ok : checkTreeNode 12 85 10 [3,1,9,7,8,6,0,0,5,0,2] [] [] t74895 = true := by
  decide +kernel
def t74894 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t74894_ok : checkTreeNode 12 85 10 [3,1,0,7,8,6,0,0,5,0,2] [9] [] t74894 = true := by
  decide +kernel
def t74893 : CertTree := (.conflictDup 0 3 9 11)
theorem t74893_ok : checkTreeNode 12 85 10 [3,1,7,0,0,6,0,0,5,9,2] [] [] t74893 = true := by
  decide +kernel
def t74892 : CertTree := (.branch false t113756 [(3,t113757),(4,t113758),(6,t113759),(9,t113760)])
theorem t74892_ok : checkTreeNode 12 85 10 [3,1,7,0,0,6,0,9,5,0,2] [] [] t74892 = true := by
  dsimp only [t74892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113756_ok,t113757_ok,t113758_ok,t113759_ok,t113760_ok]
  decide +kernel
def t74891 : CertTree := (.branch false t113751 [(3,t113752),(4,t113753),(7,t113754),(9,t113755)])
theorem t74891_ok : checkTreeNode 12 85 10 [3,1,7,0,0,6,9,0,5,0,2] [] [] t74891 = true := by
  dsimp only [t74891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113751_ok,t113752_ok,t113753_ok,t113754_ok,t113755_ok]
  decide +kernel
def t74890 : CertTree := (.branch false t113746 [(3,t113747),(6,t113748),(7,t113749),(9,t113750)])
theorem t74890_ok : checkTreeNode 12 85 10 [3,1,7,0,9,6,0,0,5,0,2] [] [] t74890 = true := by
  dsimp only [t74890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113746_ok,t113747_ok,t113748_ok,t113749_ok,t113750_ok]
  decide +kernel
def t74889 : CertTree := (.dual 100 [(1,p 0x172d492e99273111ca40c51862883142),(11,p 0x5cb524ba641cc3c62902946),(7,p 0x2e5a924511ce61a2948)] [])
theorem t74889_ok : checkTreeNode 12 85 10 [3,1,7,9,0,6,0,0,5,0,2] [] [] t74889 = true := by
  decide +kernel
def t74888 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t74888_ok : checkTreeNode 12 85 10 [3,1,7,0,0,6,0,0,5,0,2] [9] [] t74888 = true := by
  decide +kernel
def t40330 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t40330_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,8,5,7,2] [] [] t40330 = true := by
  decide +kernel
def t40329 : CertTree := (.conflictDup 5 7 8 11)
theorem t40329_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,8,0,5,7,2] [] [] t40329 = true := by
  decide +kernel
def t40328 : CertTree := (.conflictDup 4 6 8 11)
theorem t40328_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,0,0,5,7,2] [] [] t40328 = true := by
  decide +kernel
def t40327 : CertTree := (.advance 9 11 t74946)
theorem t40327_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,0,0,5,7,2] [] [] t40327 = true := by
  dsimp only [t40327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74946_ok]
  decide +kernel
def t40326 : CertTree := (.conflictDup 1 3 9 11)
theorem t40326_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,0,0,5,7,2] [] [] t40326 = true := by
  decide +kernel
def t40325 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t40325_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,0,5,7,2] [8] [] t40325 = true := by
  decide +kernel
def t40324 : CertTree := (.dual 9 [(1,p 0x2641cc3cd24418820c2),(1,p 0x2239cc34b1c318818c2),(1,p 0x162108)] [])
theorem t40324_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,7,5,8,2] [] [] t40324 = true := by
  decide +kernel
def t40323 : CertTree := (.dual 6 [(1,p 0x5cb5245a903cd24418820c2)] [])
theorem t40323_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,8,7,5,0,2] [] [] t40323 = true := by
  decide +kernel
def t40322 : CertTree := (.branch false t74941 [(2,t74942),(3,t74943),(6,t74944),(9,t74945)])
theorem t40322_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,0,7,5,0,2] [] [] t40322 = true := by
  dsimp only [t40322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74941_ok,t74942_ok,t74943_ok,t74944_ok,t74945_ok]
  decide +kernel
def t40321 : CertTree := (.branch false t74936 [(2,t74937),(4,t74938),(6,t74939),(9,t74940)])
theorem t40321_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,0,7,5,0,2] [] [] t40321 = true := by
  dsimp only [t40321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74936_ok,t74937_ok,t74938_ok,t74939_ok,t74940_ok]
  decide +kernel
def t40320 : CertTree := (.conflictDup 0 3 7 9)
theorem t40320_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,0,7,5,0,2] [] [] t40320 = true := by
  decide +kernel
def t40319 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t40319_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,7,5,0,2] [8] [] t40319 = true := by
  decide +kernel
def t40318 : CertTree := (.conflictDup 5 7 8 10)
theorem t40318_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,7,0,5,8,2] [] [] t40318 = true := by
  decide +kernel
def t40317 : CertTree := (.conflictDup 5 7 7 9)
theorem t40317_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,7,8,5,0,2] [] [] t40317 = true := by
  decide +kernel
def t40316 : CertTree := (.branch false t74931 [(2,t74932),(3,t74933),(7,t74934),(9,t74935)])
theorem t40316_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,7,0,5,0,2] [] [] t40316 = true := by
  dsimp only [t40316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74931_ok,t74932_ok,t74933_ok,t74934_ok,t74935_ok]
  decide +kernel
def t40315 : CertTree := (.branch false t74926 [(2,t74927),(4,t74928),(7,t74929),(9,t74930)])
theorem t40315_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,7,0,5,0,2] [] [] t40315 = true := by
  dsimp only [t40315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74926_ok,t74927_ok,t74928_ok,t74929_ok,t74930_ok]
  decide +kernel
def t40314 : CertTree := (.advance 1 3 t74925)
theorem t40314_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,7,0,5,0,2] [] [] t40314 = true := by
  dsimp only [t40314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74925_ok]
  decide +kernel
def t40313 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t40313_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,7,0,5,0,2] [8] [] t40313 = true := by
  decide +kernel
def t40312 : CertTree := (.conflictDup 4 6 8 10)
theorem t40312_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,0,0,5,8,2] [] [] t40312 = true := by
  decide +kernel
def t40311 : CertTree := (.conflictDup 4 6 7 9)
theorem t40311_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,0,8,5,0,2] [] [] t40311 = true := by
  decide +kernel
def t40310 : CertTree := (.branch false t74920 [(2,t74921),(3,t74922),(7,t74923),(9,t74924)])
theorem t40310_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,8,0,5,0,2] [] [] t40310 = true := by
  dsimp only [t40310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74920_ok,t74921_ok,t74922_ok,t74923_ok,t74924_ok]
  decide +kernel
def t40309 : CertTree := (.branch false t74915 [(2,t74916),(6,t74917),(7,t74918),(9,t74919)])
theorem t40309_ok : checkTreeNode 12 85 9 [3,1,0,8,7,6,0,0,5,0,2] [] [] t40309 = true := by
  dsimp only [t40309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74915_ok,t74916_ok,t74917_ok,t74918_ok,t74919_ok]
  decide +kernel
def t40308 : CertTree := (.advance 1 3 t74914)
theorem t40308_ok : checkTreeNode 12 85 9 [3,1,8,0,7,6,0,0,5,0,2] [] [] t40308 = true := by
  dsimp only [t40308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74914_ok]
  decide +kernel
def t40307 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t40307_ok : checkTreeNode 12 85 9 [3,1,0,0,7,6,0,0,5,0,2] [8] [] t40307 = true := by
  decide +kernel
def t40306 : CertTree := (.branch false t74909 [(2,t74910),(4,t74911),(6,t74912),(7,t74913)])
theorem t40306_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,0,0,5,8,2] [] [] t40306 = true := by
  dsimp only [t40306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74909_ok,t74910_ok,t74911_ok,t74912_ok,t74913_ok]
  decide +kernel
def t40305 : CertTree := (.branch false t74904 [(2,t74905),(4,t74906),(6,t74907),(9,t74908)])
theorem t40305_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,0,8,5,0,2] [] [] t40305 = true := by
  dsimp only [t40305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74904_ok,t74905_ok,t74906_ok,t74907_ok,t74908_ok]
  decide +kernel
def t40304 : CertTree := (.branch false t74899 [(2,t74900),(4,t74901),(7,t74902),(9,t74903)])
theorem t40304_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,8,0,5,0,2] [] [] t40304 = true := by
  dsimp only [t40304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74899_ok,t74900_ok,t74901_ok,t74902_ok,t74903_ok]
  decide +kernel
def t40303 : CertTree := (.branch false t74894 [(2,t74895),(6,t74896),(7,t74897),(9,t74898)])
theorem t40303_ok : checkTreeNode 12 85 9 [3,1,0,7,8,6,0,0,5,0,2] [] [] t40303 = true := by
  dsimp only [t40303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74894_ok,t74895_ok,t74896_ok,t74897_ok,t74898_ok]
  decide +kernel
def t40302 : CertTree := (.dual 100 [(1,p 0x172d492e99273111ca40c51862883142),(11,p 0x5cb524ba641cc3c62902946),(7,p 0x2e5a924511ce61a2948)] [])
theorem t40302_ok : checkTreeNode 12 85 9 [3,1,8,7,0,6,0,0,5,0,2] [] [] t40302 = true := by
  decide +kernel
def t40301 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40301_ok : checkTreeNode 12 85 9 [3,1,0,7,0,6,0,0,5,0,2] [8] [] t40301 = true := by
  decide +kernel
def t40300 : CertTree := (.branch false t74888 [(3,t74889),(4,t74890),(6,t74891),(7,t74892),(9,t74893)])
theorem t40300_ok : checkTreeNode 12 85 9 [3,1,7,0,0,6,0,0,5,0,2] [] [] t40300 = true := by
  dsimp only [t40300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74888_ok,t74889_ok,t74890_ok,t74891_ok,t74892_ok,t74893_ok]
  decide +kernel
def t19839 : CertTree := (.branch false t40325 [(2,t40326),(3,t40327),(4,t40328),(6,t40329),(7,t40330)])
theorem t19839_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,0,0,5,7,2] [] [] t19839 = true := by
  dsimp only [t19839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40325_ok,t40326_ok,t40327_ok,t40328_ok,t40329_ok,t40330_ok]
  decide +kernel
def t19838 : CertTree := (.branch false t40319 [(2,t40320),(3,t40321),(4,t40322),(6,t40323),(9,t40324)])
theorem t19838_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,0,7,5,0,2] [] [] t19838 = true := by
  dsimp only [t19838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40319_ok,t40320_ok,t40321_ok,t40322_ok,t40323_ok,t40324_ok]
  decide +kernel
def t19837 : CertTree := (.branch false t40313 [(2,t40314),(3,t40315),(4,t40316),(7,t40317),(9,t40318)])
theorem t19837_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,7,0,5,0,2] [] [] t19837 = true := by
  dsimp only [t19837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40313_ok,t40314_ok,t40315_ok,t40316_ok,t40317_ok,t40318_ok]
  decide +kernel
def t19836 : CertTree := (.branch false t40307 [(2,t40308),(3,t40309),(6,t40310),(7,t40311),(9,t40312)])
theorem t19836_ok : checkTreeNode 12 85 8 [3,1,0,0,7,6,0,0,5,0,2] [] [] t19836 = true := by
  dsimp only [t19836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40307_ok,t40308_ok,t40309_ok,t40310_ok,t40311_ok,t40312_ok]
  decide +kernel
def t19835 : CertTree := (.branch false t40301 [(2,t40302),(4,t40303),(6,t40304),(7,t40305),(9,t40306)])
theorem t19835_ok : checkTreeNode 12 85 8 [3,1,0,7,0,6,0,0,5,0,2] [] [] t19835 = true := by
  dsimp only [t19835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40301_ok,t40302_ok,t40303_ok,t40304_ok,t40305_ok,t40306_ok]
  decide +kernel
def t19834 : CertTree := (.advance 1 3 t40300)
theorem t19834_ok : checkTreeNode 12 85 8 [3,1,7,0,0,6,0,0,5,0,2] [] [] t19834 = true := by
  dsimp only [t19834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40300_ok]
  decide +kernel
def t19833 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t19833_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,0,0,5,0,2] [7] [] t19833 = true := by
  decide +kernel
def t9093 : CertTree := (.branch false t19833 [(2,t19834),(3,t19835),(4,t19836),(6,t19837),(7,t19838),(9,t19839)])
theorem t9093_ok : checkTreeNode 12 85 7 [3,1,0,0,0,6,0,0,5,0,2] [] [] t9093 = true := by
  dsimp only [t9093, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19833_ok,t19834_ok,t19835_ok,t19836_ok,t19837_ok,t19838_ok,t19839_ok]
  decide +kernel
end Pure12L85
