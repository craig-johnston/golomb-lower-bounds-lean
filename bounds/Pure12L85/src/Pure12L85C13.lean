import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t202352 : CertTree := (.conflictDup 0 4 7 11)
theorem t202352_ok : checkTreeNode 12 85 15 [1,5,13,10,0,2,7,14,3,8,4] [] [] t202352 = true := by
  decide +kernel
def t202351 : CertTree := (.conflictDup 2 4 4 7)
theorem t202351_ok : checkTreeNode 12 85 15 [1,5,13,10,14,2,7,0,3,8,4] [] [] t202351 = true := by
  decide +kernel
def t202350 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t202350_ok : checkTreeNode 12 85 15 [1,5,13,10,0,2,7,0,3,8,4] [14] [] t202350 = true := by
  decide +kernel
def t188460 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188460_ok : checkTreeNode 12 85 14 [1,5,0,10,0,2,7,13,3,8,4] [] [] t188460 = true := by
  decide +kernel
def t188459 : CertTree := (.conflictDup 4 6 8 11)
theorem t188459_ok : checkTreeNode 12 85 14 [1,5,0,10,13,2,7,0,3,8,4] [] [] t188459 = true := by
  decide +kernel
def t188458 : CertTree := (.branch false t202350 [(4,t202351),(7,t202352)])
theorem t188458_ok : checkTreeNode 12 85 14 [1,5,13,10,0,2,7,0,3,8,4] [] [] t188458 = true := by
  dsimp only [t188458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t202350_ok,t202351_ok,t202352_ok]
  decide +kernel
def t188457 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t188457_ok : checkTreeNode 12 85 14 [1,5,0,10,0,2,7,0,3,8,4] [13] [] t188457 = true := by
  decide +kernel
def t161499 : CertTree := (.branch false t188457 [(2,t188458),(4,t188459),(7,t188460)])
theorem t161499_ok : checkTreeNode 12 85 13 [1,5,0,10,0,2,7,0,3,8,4] [] [] t161499 = true := by
  dsimp only [t161499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188457_ok,t188458_ok,t188459_ok,t188460_ok]
  decide +kernel
def t123306 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t123306_ok : checkTreeNode 12 85 12 [1,7,0,5,0,2,0,11,3,6,4] [] [] t123306 = true := by
  decide +kernel
def t123305 : CertTree := (.conflictDup 5 7 8 11)
theorem t123305_ok : checkTreeNode 12 85 12 [1,7,0,5,0,2,11,0,3,6,4] [] [] t123305 = true := by
  decide +kernel
def t123304 : CertTree := (.conflictDup 4 6 8 11)
theorem t123304_ok : checkTreeNode 12 85 12 [1,7,0,5,11,2,0,0,3,6,4] [] [] t123304 = true := by
  decide +kernel
def t123303 : CertTree := (.dual 10002 [(1429,p 0x5d120e61e3148),(714,p 0x4cf1ce61a3148)] [])
theorem t123303_ok : checkTreeNode 12 85 12 [1,7,11,5,0,2,0,0,3,6,4] [] [] t123303 = true := by
  decide +kernel
def t123302 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t123302_ok : checkTreeNode 12 85 12 [1,7,0,5,0,2,0,0,3,6,4] [11] [] t123302 = true := by
  decide +kernel
def t123301 : CertTree := (.advance 9 11 t161499)
theorem t123301_ok : checkTreeNode 12 85 12 [1,5,0,10,0,2,7,0,3,8,4] [] [] t123301 = true := by
  dsimp only [t123301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161499_ok]
  decide +kernel
def t123300 : CertTree := (.conflictDup 7 9 9 11)
theorem t123300_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,7,11,3,10,4] [] [] t123300 = true := by
  decide +kernel
def t123299 : CertTree := (.conflictDup 4 6 8 10)
theorem t123299_ok : checkTreeNode 12 85 12 [1,5,0,8,11,2,7,0,3,10,4] [] [] t123299 = true := by
  decide +kernel
def t123298 : CertTree := (.conflictDup 0 3 8 11)
theorem t123298_ok : checkTreeNode 12 85 12 [1,5,11,8,0,2,7,0,3,10,4] [] [] t123298 = true := by
  decide +kernel
def t123297 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123297_ok : checkTreeNode 12 85 12 [1,5,0,8,0,2,7,0,3,10,4] [11] [] t123297 = true := by
  decide +kernel
def t123296 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t123296_ok : checkTreeNode 12 85 12 [1,5,0,7,0,2,8,11,3,9,4] [] [] t123296 = true := by
  decide +kernel
def t123295 : CertTree := (.conflictDup 4 6 9 11)
theorem t123295_ok : checkTreeNode 12 85 12 [1,5,0,7,11,2,8,0,3,9,4] [] [] t123295 = true := by
  decide +kernel
def t123294 : CertTree := (.conflictDup 1 3 8 11)
theorem t123294_ok : checkTreeNode 12 85 12 [1,5,11,7,0,2,8,0,3,9,4] [] [] t123294 = true := by
  decide +kernel
def t123293 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123293_ok : checkTreeNode 12 85 12 [1,5,0,7,0,2,8,0,3,9,4] [11] [] t123293 = true := by
  decide +kernel
def t86340 : CertTree := (.branch false t123302 [(2,t123303),(4,t123304),(6,t123305),(7,t123306)])
theorem t86340_ok : checkTreeNode 12 85 11 [1,7,0,5,0,2,0,0,3,6,4] [] [] t86340 = true := by
  dsimp only [t86340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123302_ok,t123303_ok,t123304_ok,t123305_ok,t123306_ok]
  decide +kernel
def t86339 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t86339_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,7,10,3,8,4] [] [] t86339 = true := by
  decide +kernel
def t86338 : CertTree := (.conflictDup 4 6 9 11)
theorem t86338_ok : checkTreeNode 12 85 11 [1,5,0,0,10,2,7,0,3,8,4] [] [] t86338 = true := by
  decide +kernel
def t86337 : CertTree := (.advance 8 10 t123301)
theorem t86337_ok : checkTreeNode 12 85 11 [1,5,0,10,0,2,7,0,3,8,4] [] [] t86337 = true := by
  dsimp only [t86337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123301_ok]
  decide +kernel
def t86336 : CertTree := (.conflictDup 1 3 8 11)
theorem t86336_ok : checkTreeNode 12 85 11 [1,5,10,0,0,2,7,0,3,8,4] [] [] t86336 = true := by
  decide +kernel
def t86335 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t86335_ok : checkTreeNode 12 85 11 [1,5,0,0,0,2,7,0,3,8,4] [10] [] t86335 = true := by
  decide +kernel
def t86334 : CertTree := (.branch false t123297 [(2,t123298),(4,t123299),(7,t123300)])
theorem t86334_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,7,0,3,10,4] [] [] t86334 = true := by
  dsimp only [t86334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123297_ok,t123298_ok,t123299_ok,t123300_ok]
  decide +kernel
def t86333 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t86333_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,7,10,3,0,4] [] [] t86333 = true := by
  decide +kernel
def t86332 : CertTree := (.dual 9997 [(392,p 0xb96a4972d0716830941442083c718838c2),(588,p 0x2e5a9254941c4a0c24418820c2),(589,p 0xa52818c6)] [])
theorem t86332_ok : checkTreeNode 12 85 11 [1,5,0,8,10,2,7,0,3,0,4] [] [] t86332 = true := by
  decide +kernel
def t86331 : CertTree := (.dual 25 [(3,p 0x172d492a4a0e25061e3148),(2,p 0x2e5a9225081e3148)] [])
theorem t86331_ok : checkTreeNode 12 85 11 [1,5,10,8,0,2,7,0,3,0,4] [] [] t86331 = true := by
  decide +kernel
def t86330 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t86330_ok : checkTreeNode 12 85 11 [1,5,0,8,0,2,7,0,3,0,4] [10] [] t86330 = true := by
  decide +kernel
def t86329 : CertTree := (.branch false t123293 [(2,t123294),(4,t123295),(7,t123296)])
theorem t86329_ok : checkTreeNode 12 85 11 [1,5,0,7,0,2,8,0,3,9,4] [] [] t86329 = true := by
  dsimp only [t86329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123293_ok,t123294_ok,t123295_ok,t123296_ok]
  decide +kernel
def t50501 : CertTree := (.advance 9 11 t86340)
theorem t50501_ok : checkTreeNode 12 85 10 [1,7,0,5,0,2,0,0,3,6,4] [] [] t50501 = true := by
  dsimp only [t50501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86340_ok]
  decide +kernel
def t50500 : CertTree := (.conflictDup 7 9 9 11)
theorem t50500_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,0,9,3,8,4] [] [] t50500 = true := by
  decide +kernel
def t50499 : CertTree := (.conflictDup 5 7 8 10)
theorem t50499_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,9,0,3,8,4] [] [] t50499 = true := by
  decide +kernel
def t50498 : CertTree := (.conflictDup 4 6 8 10)
theorem t50498_ok : checkTreeNode 12 85 10 [1,6,0,5,9,2,0,0,3,8,4] [] [] t50498 = true := by
  decide +kernel
def t50497 : CertTree := (.conflictDup 1 3 8 11)
theorem t50497_ok : checkTreeNode 12 85 10 [1,6,9,5,0,2,0,0,3,8,4] [] [] t50497 = true := by
  decide +kernel
def t50496 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50496_ok : checkTreeNode 12 85 10 [1,6,0,5,0,2,0,0,3,8,4] [9] [] t50496 = true := by
  decide +kernel
def t50495 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(833,p 0x314a)] [])
theorem t50495_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,9,3,7,4] [] [] t50495 = true := by
  decide +kernel
def t50494 : CertTree := (.conflictDup 5 7 9 11)
theorem t50494_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,9,0,3,7,4] [] [] t50494 = true := by
  decide +kernel
def t50493 : CertTree := (.conflictDup 4 6 9 11)
theorem t50493_ok : checkTreeNode 12 85 10 [1,5,0,8,9,2,0,0,3,7,4] [] [] t50493 = true := by
  decide +kernel
def t50492 : CertTree := (.conflictDup 1 3 8 11)
theorem t50492_ok : checkTreeNode 12 85 10 [1,5,9,8,0,2,0,0,3,7,4] [] [] t50492 = true := by
  decide +kernel
def t50491 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50491_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,0,0,3,7,4] [9] [] t50491 = true := by
  decide +kernel
def t50490 : CertTree := (.branch false t86335 [(2,t86336),(3,t86337),(4,t86338),(7,t86339)])
theorem t50490_ok : checkTreeNode 12 85 10 [1,5,0,0,0,2,7,0,3,8,4] [] [] t50490 = true := by
  dsimp only [t50490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86335_ok,t86336_ok,t86337_ok,t86338_ok,t86339_ok]
  decide +kernel
def t50489 : CertTree := (.branch false t86330 [(2,t86331),(4,t86332),(7,t86333),(9,t86334)])
theorem t50489_ok : checkTreeNode 12 85 10 [1,5,0,8,0,2,7,0,3,0,4] [] [] t50489 = true := by
  dsimp only [t50489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86330_ok,t86331_ok,t86332_ok,t86333_ok,t86334_ok]
  decide +kernel
def t50488 : CertTree := (.conflictDup 7 9 9 11)
theorem t50488_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,9,3,8,4] [] [] t50488 = true := by
  decide +kernel
def t50487 : CertTree := (.conflictDup 5 7 8 10)
theorem t50487_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,9,0,3,8,4] [] [] t50487 = true := by
  decide +kernel
def t50486 : CertTree := (.conflictDup 4 6 8 10)
theorem t50486_ok : checkTreeNode 12 85 10 [1,5,0,7,9,2,0,0,3,8,4] [] [] t50486 = true := by
  decide +kernel
def t50485 : CertTree := (.conflictDup 0 3 8 11)
theorem t50485_ok : checkTreeNode 12 85 10 [1,5,9,7,0,2,0,0,3,8,4] [] [] t50485 = true := by
  decide +kernel
def t50484 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50484_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,0,0,3,8,4] [9] [] t50484 = true := by
  decide +kernel
def t50483 : CertTree := (.advance 5 7 t86329)
theorem t50483_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,8,0,3,9,4] [] [] t50483 = true := by
  dsimp only [t50483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86329_ok]
  decide +kernel
def t50482 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t50482_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,8,9,3,0,4] [] [] t50482 = true := by
  decide +kernel
def t50481 : CertTree := (.dual 10002 [(513,p 0xb96a4972d0716830941442083c718838c2),(256,p 0x2e5a924c941c420c1c318818c2),(513,p 0x172d4922420e1c318818c2)] [])
theorem t50481_ok : checkTreeNode 12 85 10 [1,5,0,7,9,2,8,0,3,0,4] [] [] t50481 = true := by
  decide +kernel
def t50480 : CertTree := (.dual 10000 [(1111,p 0x172d492a4a0e25061e3148),(741,p 0x2e5a9225081e3148),(370,p 0xb96a489420314a)] [])
theorem t50480_ok : checkTreeNode 12 85 10 [1,5,9,7,0,2,8,0,3,0,4] [] [] t50480 = true := by
  decide +kernel
def t50479 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t50479_ok : checkTreeNode 12 85 10 [1,5,0,7,0,2,8,0,3,0,4] [9] [] t50479 = true := by
  decide +kernel
def t50478 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(833,p 0x314a)] [])
theorem t50478_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,9,3,7,6] [] [] t50478 = true := by
  decide +kernel
def t50477 : CertTree := (.dual 10001 [(385,p 0x2e4a0e25061e394824418820c2),(769,p 0x2a4a0e25061e314824418820c2),(769,p 0x25081e314824318818c2)] [])
theorem t50477_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,9,0,3,7,6] [] [] t50477 = true := by
  decide +kernel
def t50476 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t50476_ok : checkTreeNode 12 85 10 [1,4,0,8,9,2,0,0,3,7,6] [] [] t50476 = true := by
  decide +kernel
def t50475 : CertTree := (.conflictDup 1 3 9 11)
theorem t50475_ok : checkTreeNode 12 85 10 [1,4,9,8,0,2,0,0,3,7,6] [] [] t50475 = true := by
  decide +kernel
def t50474 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50474_ok : checkTreeNode 12 85 10 [1,4,0,8,0,2,0,0,3,7,6] [9] [] t50474 = true := by
  decide +kernel
def t26325 : CertTree := (.advance 8 10 t50501)
theorem t26325_ok : checkTreeNode 12 85 9 [1,7,0,5,0,2,0,0,3,6,4] [] [] t26325 = true := by
  dsimp only [t26325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50501_ok]
  decide +kernel
def t26324 : CertTree := (.branch false t50496 [(2,t50497),(4,t50498),(6,t50499),(7,t50500)])
theorem t26324_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,0,0,3,8,4] [] [] t26324 = true := by
  dsimp only [t26324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50496_ok,t50497_ok,t50498_ok,t50499_ok,t50500_ok]
  decide +kernel
def t26323 : CertTree := (.dual 40 [(1,p 0x172d4916a4172ce626414834618830c2),(1,p 0x172d4916a41324e61e31482c418820c2),(1,p 0x172d4916a41320e61e31482c418820c2),(1,p 0x172d4916a41320e61e314824418820c2),(2,p 0x172d4916a4111ce61a314824318818c2)] [])
theorem t26323_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,0,8,3,0,4] [] [] t26323 = true := by
  decide +kernel
def t26322 : CertTree := (.dual 7 [(1,p 0x172d492a4a0e25061e39482c418820c2)] [])
theorem t26322_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,8,0,3,0,4] [] [] t26322 = true := by
  decide +kernel
def t26321 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t26321_ok : checkTreeNode 12 85 9 [1,6,0,5,8,2,0,0,3,0,4] [] [] t26321 = true := by
  decide +kernel
def t26320 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26320_ok : checkTreeNode 12 85 9 [1,6,8,5,0,2,0,0,3,0,4] [] [] t26320 = true := by
  decide +kernel
def t26319 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26319_ok : checkTreeNode 12 85 9 [1,6,0,5,0,2,0,0,3,0,4] [8] [] t26319 = true := by
  decide +kernel
def t26318 : CertTree := (.conflictDup 7 9 9 11)
theorem t26318_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,8,3,7,4] [] [] t26318 = true := by
  decide +kernel
def t26317 : CertTree := (.conflictDup 5 7 8 10)
theorem t26317_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,8,0,3,7,4] [] [] t26317 = true := by
  decide +kernel
def t26316 : CertTree := (.conflictDup 4 6 8 10)
theorem t26316_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,0,0,3,7,4] [] [] t26316 = true := by
  decide +kernel
def t26315 : CertTree := (.branch false t50491 [(2,t50492),(4,t50493),(6,t50494),(7,t50495)])
theorem t26315_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,0,0,3,7,4] [] [] t26315 = true := by
  dsimp only [t26315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50491_ok,t50492_ok,t50493_ok,t50494_ok,t50495_ok]
  decide +kernel
def t26314 : CertTree := (.conflictDup 0 3 8 11)
theorem t26314_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,0,0,3,7,4] [] [] t26314 = true := by
  decide +kernel
def t26313 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26313_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,0,0,3,7,4] [8] [] t26313 = true := by
  decide +kernel
def t26312 : CertTree := (.advance 5 7 t50490)
theorem t26312_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,7,0,3,8,4] [] [] t26312 = true := by
  dsimp only [t26312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50490_ok]
  decide +kernel
def t26311 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t26311_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,7,8,3,0,4] [] [] t26311 = true := by
  decide +kernel
def t26310 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t26310_ok : checkTreeNode 12 85 9 [1,5,0,0,8,2,7,0,3,0,4] [] [] t26310 = true := by
  decide +kernel
def t26309 : CertTree := (.advance 5 7 t50489)
theorem t26309_ok : checkTreeNode 12 85 9 [1,5,0,8,0,2,7,0,3,0,4] [] [] t26309 = true := by
  dsimp only [t26309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50489_ok]
  decide +kernel
def t26308 : CertTree := (.dual 10002 [(1429,p 0x172d49264a0e25061e68841842082102),(1428,p 0x2e529221081a2108)] [])
theorem t26308_ok : checkTreeNode 12 85 9 [1,5,8,0,0,2,7,0,3,0,4] [] [] t26308 = true := by
  decide +kernel
def t26307 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t26307_ok : checkTreeNode 12 85 9 [1,5,0,0,0,2,7,0,3,0,4] [8] [] t26307 = true := by
  decide +kernel
def t26306 : CertTree := (.dual 10001 [(1429,p 0x55120e60e728d24318818c2),(1428,p 0x2678e730d1c318818c2)] [])
theorem t26306_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,0,3,8,4] [] [] t26306 = true := by
  decide +kernel
def t26305 : CertTree := (.dual 1000005 [(56940,p 0x172d4916a41728e612728f34618830c2),(17793,p 0x172d4916a41324e60e728d24318818c2),(53381,p 0xb96a48a52078e730d1c318818c2),(28470,p 0x172d490e73891c318818c2)] [])
theorem t26305_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,8,3,0,4] [] [] t26305 = true := by
  decide +kernel
def t26304 : CertTree := (.dual 10003 [(417,p 0x172d492e5a0e250612828f34618830c2),(1250,p 0x5cb524990838d1c318818c2),(416,p 0x5cb524990838b1c318818c2)] [])
theorem t26304_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,8,0,3,0,4] [] [] t26304 = true := by
  decide +kernel
def t26303 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t26303_ok : checkTreeNode 12 85 9 [1,5,0,8,7,2,0,0,3,0,4] [] [] t26303 = true := by
  decide +kernel
def t26302 : CertTree := (.dual 10003 [(174,p 0x172d492eb92730939478c41862083102),(261,p 0x172d492ea92730939478c41862083102),(174,p 0x172d492ea92730939468c41852082902),(174,p 0x172d492698e73073942908),(1043,p 0xb96a4933c73982908),(174,p 0xb96a4933c73982108)] [])
theorem t26302_ok : checkTreeNode 12 85 9 [1,5,8,0,7,2,0,0,3,0,4] [] [] t26302 = true := by
  decide +kernel
def t26301 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t26301_ok : checkTreeNode 12 85 9 [1,5,0,0,7,2,0,0,3,0,4] [8] [] t26301 = true := by
  decide +kernel
def t26300 : CertTree := (.branch false t50484 [(2,t50485),(4,t50486),(6,t50487),(7,t50488)])
theorem t26300_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,0,3,8,4] [] [] t26300 = true := by
  dsimp only [t26300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50484_ok,t50485_ok,t50486_ok,t50487_ok,t50488_ok]
  decide +kernel
def t26299 : CertTree := (.dual 40 [(1,p 0x172d4916a4172ce626414834618830c2),(1,p 0x172d4916a41324e61e31482c418820c2),(1,p 0x172d4916a41320e61e31482c418820c2),(1,p 0x172d4916a41320e61e314824418820c2),(2,p 0x172d4916a4111ce61a314824318818c2)] [])
theorem t26299_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,8,3,0,4] [] [] t26299 = true := by
  decide +kernel
def t26298 : CertTree := (.branch false t50479 [(2,t50480),(4,t50481),(7,t50482),(9,t50483)])
theorem t26298_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,8,0,3,0,4] [] [] t26298 = true := by
  dsimp only [t26298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50479_ok,t50480_ok,t50481_ok,t50482_ok,t50483_ok]
  decide +kernel
def t26297 : CertTree := (.dual 9998 [(769,p 0x172d492ea92730939439c834618830c2),(769,p 0xb96a4933c739818c6),(1539,p 0x5294)] [])
theorem t26297_ok : checkTreeNode 12 85 9 [1,5,0,7,8,2,0,0,3,0,4] [] [] t26297 = true := by
  decide +kernel
def t26296 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26296_ok : checkTreeNode 12 85 9 [1,5,8,7,0,2,0,0,3,0,4] [] [] t26296 = true := by
  decide +kernel
def t26295 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26295_ok : checkTreeNode 12 85 9 [1,5,0,7,0,2,0,0,3,0,4] [8] [] t26295 = true := by
  decide +kernel
def t26294 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t26294_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,8,3,7,6] [] [] t26294 = true := by
  decide +kernel
def t26293 : CertTree := (.conflictDup 5 7 8 10)
theorem t26293_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,8,0,3,7,6] [] [] t26293 = true := by
  decide +kernel
def t26292 : CertTree := (.conflictDup 4 6 8 10)
theorem t26292_ok : checkTreeNode 12 85 9 [1,4,0,0,8,2,0,0,3,7,6] [] [] t26292 = true := by
  decide +kernel
def t26291 : CertTree := (.branch false t50474 [(2,t50475),(4,t50476),(6,t50477),(7,t50478)])
theorem t26291_ok : checkTreeNode 12 85 9 [1,4,0,8,0,2,0,0,3,7,6] [] [] t26291 = true := by
  dsimp only [t26291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50474_ok,t50475_ok,t50476_ok,t50477_ok,t50478_ok]
  decide +kernel
def t26290 : CertTree := (.conflictDup 0 3 9 11)
theorem t26290_ok : checkTreeNode 12 85 9 [1,4,8,0,0,2,0,0,3,7,6] [] [] t26290 = true := by
  decide +kernel
def t26289 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t26289_ok : checkTreeNode 12 85 9 [1,4,0,0,0,2,0,0,3,7,6] [8] [] t26289 = true := by
  decide +kernel
def t13024 : CertTree := (.dual 10000 [(256,p 0x2a49cc3c72905922082),(1026,p 0x2641cc3c62905922082),(513,p 0x2239cc34629048a1082),(641,p 0xa1082)] [])
theorem t13024_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,7,3,5,4] [] [] t13024 = true := by
  decide +kernel
def t13023 : CertTree := (.conflictDup 5 7 9 11)
theorem t13023_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,7,0,3,5,4] [] [] t13023 = true := by
  decide +kernel
def t13022 : CertTree := (.conflictDup 4 6 9 11)
theorem t13022_ok : checkTreeNode 12 85 8 [1,0,0,6,7,2,0,0,3,5,4] [] [] t13022 = true := by
  decide +kernel
def t13021 : CertTree := (.dual 9998 [(563,p 0x5d320e61e394818a3122082),(845,p 0x5d320e61e314814a3122082),(141,p 0x2278e730d14a4122082),(352,p 0xf1ce60a1082)] [])
theorem t13021_ok : checkTreeNode 12 85 8 [1,0,7,6,0,2,0,0,3,5,4] [] [] t13021 = true := by
  decide +kernel
def t13020 : CertTree := (.conflictDup 0 2 8 10)
theorem t13020_ok : checkTreeNode 12 85 8 [1,7,0,6,0,2,0,0,3,5,4] [] [] t13020 = true := by
  decide +kernel
def t13019 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t13019_ok : checkTreeNode 12 85 8 [1,0,0,6,0,2,0,0,3,5,4] [7] [] t13019 = true := by
  decide +kernel
def t13018 : CertTree := (.conflictDup 7 9 9 11)
theorem t13018_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,7,3,6,4] [] [] t13018 = true := by
  decide +kernel
def t13017 : CertTree := (.conflictDup 5 7 8 10)
theorem t13017_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,7,0,3,6,4] [] [] t13017 = true := by
  decide +kernel
def t13016 : CertTree := (.conflictDup 4 6 8 10)
theorem t13016_ok : checkTreeNode 12 85 8 [1,0,0,5,7,2,0,0,3,6,4] [] [] t13016 = true := by
  decide +kernel
def t13015 : CertTree := (.dual 9998 [(563,p 0x5d320e61e394818a3122082),(845,p 0x5d320e61e314814a3122082),(141,p 0x2278e730d14a4122082),(352,p 0xf1ce60a1082)] [])
theorem t13015_ok : checkTreeNode 12 85 8 [1,0,7,5,0,2,0,0,3,6,4] [] [] t13015 = true := by
  decide +kernel
def t13014 : CertTree := (.advance 0 2 t26325)
theorem t13014_ok : checkTreeNode 12 85 8 [1,7,0,5,0,2,0,0,3,6,4] [] [] t13014 = true := by
  dsimp only [t13014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26325_ok]
  decide +kernel
def t13013 : CertTree := (.dual 48 [(2,p 0xbae49cc4472906962882),(1,p 0xba641cc3c62905922082),(2,p 0xba241cc3c62904922082),(3,p 0x8a239cc34529038e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t13013_ok : checkTreeNode 12 85 8 [1,0,0,5,0,2,0,0,3,6,4] [7] [] t13013 = true := by
  decide +kernel
def t13012 : CertTree := (.branch false t26319 [(2,t26320),(4,t26321),(6,t26322),(7,t26323),(9,t26324)])
theorem t13012_ok : checkTreeNode 12 85 8 [1,6,0,5,0,2,0,0,3,0,4] [] [] t13012 = true := by
  dsimp only [t13012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26319_ok,t26320_ok,t26321_ok,t26322_ok,t26323_ok,t26324_ok]
  decide +kernel
def t13011 : CertTree := (.branch false t26313 [(2,t26314),(3,t26315),(4,t26316),(6,t26317),(7,t26318)])
theorem t13011_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,0,3,7,4] [] [] t13011 = true := by
  dsimp only [t13011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26313_ok,t26314_ok,t26315_ok,t26316_ok,t26317_ok,t26318_ok]
  decide +kernel
def t13010 : CertTree := (.dual 9999 [(1250,p 0x2e5a922d482649cc3cd2c418820c2),(208,p 0x2e5a922d482641cc3cd24318818c2),(417,p 0x5ca52469218c6)] [])
theorem t13010_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,7,3,0,4] [] [] t13010 = true := by
  decide +kernel
def t13009 : CertTree := (.branch false t26307 [(2,t26308),(3,t26309),(4,t26310),(7,t26311),(9,t26312)])
theorem t13009_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,7,0,3,0,4] [] [] t13009 = true := by
  dsimp only [t13009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26307_ok,t26308_ok,t26309_ok,t26310_ok,t26311_ok,t26312_ok]
  decide +kernel
def t13008 : CertTree := (.branch false t26301 [(2,t26302),(3,t26303),(6,t26304),(7,t26305),(9,t26306)])
theorem t13008_ok : checkTreeNode 12 85 8 [1,5,0,0,7,2,0,0,3,0,4] [] [] t13008 = true := by
  dsimp only [t13008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26301_ok,t26302_ok,t26303_ok,t26304_ok,t26305_ok,t26306_ok]
  decide +kernel
def t13007 : CertTree := (.branch false t26295 [(2,t26296),(4,t26297),(6,t26298),(7,t26299),(9,t26300)])
theorem t13007_ok : checkTreeNode 12 85 8 [1,5,0,7,0,2,0,0,3,0,4] [] [] t13007 = true := by
  dsimp only [t13007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26295_ok,t26296_ok,t26297_ok,t26298_ok,t26299_ok,t26300_ok]
  decide +kernel
def t13006 : CertTree := (.dual 10000 [(270,p 0x2e5a925d728e62678e41862083102),(271,p 0x2e5a925d324e61e68c41842082102),(270,p 0x2e5a9255324e61e68a41842082102),(946,p 0xb96a4933c73986922106),(270,p 0x2e52924cf1ce61a2108)] [])
theorem t13006_ok : checkTreeNode 12 85 8 [1,5,7,0,0,2,0,0,3,0,4] [] [] t13006 = true := by
  decide +kernel
def t13005 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t13005_ok : checkTreeNode 12 85 8 [1,5,0,0,0,2,0,0,3,0,4] [7] [] t13005 = true := by
  decide +kernel
def t13004 : CertTree := (.branch false t26289 [(2,t26290),(3,t26291),(4,t26292),(6,t26293),(7,t26294)])
theorem t13004_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,0,3,7,6] [] [] t13004 = true := by
  dsimp only [t13004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26289_ok,t26290_ok,t26291_ok,t26292_ok,t26293_ok,t26294_ok]
  decide +kernel
def t13003 : CertTree := (.dual 9999 [(769,p 0x2e5a922d482649cc44d2c418820c2),(385,p 0x2e5a922d482641cc3cd2c418820c2),(384,p 0x2e5a922d482241cc34d24318818c2),(385,p 0xb52869218c6)] [])
theorem t13003_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,7,3,0,6] [] [] t13003 = true := by
  decide +kernel
def t13002 : CertTree := (.dual 9999 [(270,p 0x2e5a925cb41c5a0c4cf3c618830c2),(811,p 0x2e5a9254941c4a0c3cf24418820c2),(541,p 0x5ca52442103491c318818c2)] [])
theorem t13002_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,7,0,3,0,6] [] [] t13002 = true := by
  decide +kernel
def t13001 : CertTree := (.dual 9999 [(104,p 0x2e5a925d72ce614729134618830c2),(625,p 0x2e5a925d528e612728f34618830c2),(417,p 0x1729492678e73091c318818c2),(2604,p 0x5294)] [])
theorem t13001_ok : checkTreeNode 12 85 8 [1,4,0,0,7,2,0,0,3,0,6] [] [] t13001 = true := by
  decide +kernel
def t13000 : CertTree := (.dual 10002 [(417,p 0x2e5a925d528e622394834618830c2),(416,p 0x2e5a925d324e61e394824418820c2),(417,p 0x2e5a9255120e61e314824418820c2)] [])
theorem t13000_ok : checkTreeNode 12 85 8 [1,4,0,7,0,2,0,0,3,0,6] [] [] t13000 = true := by
  decide +kernel
def t12999 : CertTree := (.dual 10002 [(98,p 0x2e5a925d324e62278c41862083102),(196,p 0x2e5a925d324e61e68a41842082102),(294,p 0x2e5a925d320e61e68a41842082102),(196,p 0x2e5a9255320e61e68841842082102),(491,p 0x2e5a924d120e61e68841842082102),(1176,p 0x2e52924cf1ce61a2108)] [])
theorem t12999_ok : checkTreeNode 12 85 8 [1,4,7,0,0,2,0,0,3,0,6] [] [] t12999 = true := by
  decide +kernel
def t12998 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t12998_ok : checkTreeNode 12 85 8 [1,4,0,0,0,2,0,0,3,0,6] [7] [] t12998 = true := by
  decide +kernel
def t5714 : CertTree := (.conflictDup 7 9 9 11)
theorem t5714_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,6,3,5,4] [] [] t5714 = true := by
  decide +kernel
def t5713 : CertTree := (.conflictDup 5 7 8 10)
theorem t5713_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,6,0,3,5,4] [] [] t5713 = true := by
  decide +kernel
def t5712 : CertTree := (.conflictDup 4 6 8 10)
theorem t5712_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,0,0,3,5,4] [] [] t5712 = true := by
  decide +kernel
def t5711 : CertTree := (.branch false t13019 [(1,t13020),(2,t13021),(4,t13022),(6,t13023),(7,t13024)])
theorem t5711_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,0,0,3,5,4] [] [] t5711 = true := by
  dsimp only [t5711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13019_ok,t13020_ok,t13021_ok,t13022_ok,t13023_ok,t13024_ok]
  decide +kernel
def t5710 : CertTree := (.dual 10000 [(357,p 0xbae59cc4cf1c831a3082),(179,p 0xbaa49cc3cd1883122082),(178,p 0xba641cc3cd1883122082),(1072,p 0x99e39cc34910830e1882)] [])
theorem t5710_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,0,0,3,5,4] [] [] t5710 = true := by
  decide +kernel
def t5709 : CertTree := (.dual 10000 [(588,p 0xba649cc3cd24418820c2),(1177,p 0xa9e39cc34b24318818c2),(1764,p 0x113c739869218c6),(1177,p 0x2108)] [])
theorem t5709_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,0,0,3,5,4] [] [] t5709 = true := by
  decide +kernel
def t5708 : CertTree := (.dual 48 [(2,p 0x175c939889e6962882),(1,p 0x174c839879a5922082),(2,p 0x1744839879a4922082),(3,p 0x1144739869638e1882),(1,p 0x88e738b10840a1082)] [])
theorem t5708_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,0,0,3,5,4] [6] [] t5708 = true := by
  decide +kernel
def t5707 : CertTree := (.dual 10005 [(327,p 0xb96838b418aa279e3882),(390,p 0xb96838a41889e6922082),(93,p 0x842079238e1882),(841,p 0x1238a1082),(841,p 0x38a1082)] [])
theorem t5707_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,5,0,3,6,4] [] [] t5707 = true := by
  decide +kernel
def t5706 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c89e6962882),(1,p 0xb96a48b52079a5922082),(2,p 0xb96a48b52079a4922082),(3,p 0x5cb52469638e1882),(1,p 0x16a50b10840a1082)] [])
theorem t5706_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,5,6,3,0,4] [] [] t5706 = true := by
  decide +kernel
def t5705 : CertTree := (.dual 10005 [(327,p 0x2e5a925cb41c5a0c29052279e3882),(390,p 0x2e5a925cb41c520c21051e6922082),(93,p 0x2e5a9221081238e1882),(841,p 0x2d4a1238a1082),(841,p 0xa52838a1082)] [])
theorem t5705_ok : checkTreeNode 12 85 7 [1,0,0,0,6,2,5,0,3,0,4] [] [] t5705 = true := by
  decide +kernel
def t5704 : CertTree := (.dual 10004 [(244,p 0x2e5a925cb41c5a0c4472906922082),(976,p 0x2e5a9254941c4a0c3c72906922082),(243,p 0x5ca52438a1082),(1098,p 0x294a0a1082)] [])
theorem t5704_ok : checkTreeNode 12 85 7 [1,0,0,6,0,2,5,0,3,0,4] [] [] t5704 = true := by
  decide +kernel
def t5703 : CertTree := (.dual 10003 [(159,p 0x2e5a925cb41c5a0c4cf1c831a3082),(291,p 0x2e5a925ca41c520c3cf1883122082),(582,p 0x2e5a9254941c4a0c3cd1083122082),(793,p 0x5cb52442103c910830e1882)] [])
theorem t5703_ok : checkTreeNode 12 85 7 [1,0,6,0,0,2,5,0,3,0,4] [] [] t5703 = true := by
  decide +kernel
def t5702 : CertTree := (.conflictDup 0 2 5 7)
theorem t5702_ok : checkTreeNode 12 85 7 [1,6,0,0,0,2,5,0,3,0,4] [] [] t5702 = true := by
  decide +kernel
def t5701 : CertTree := (.dual 48 [(2,p 0x5cb524b96838941889e6962882),(1,p 0x5cb524b92838841879a5922082),(2,p 0x5cb524b90838841879a4922082),(3,p 0x2e5a9244841c69638e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t5701_ok : checkTreeNode 12 85 7 [1,0,0,0,0,2,5,0,3,0,4] [6] [] t5701 = true := by
  decide +kernel
def t5700 : CertTree := (.branch false t13013 [(1,t13014),(2,t13015),(4,t13016),(6,t13017),(7,t13018)])
theorem t5700_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,0,3,6,4] [] [] t5700 = true := by
  dsimp only [t5700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13013_ok,t13014_ok,t13015_ok,t13016_ok,t13017_ok,t13018_ok]
  decide +kernel
def t5699 : CertTree := (.dual 9998 [(270,p 0x2e5a922d482e59cc4c929069a3082),(271,p 0x2e5a922d482641cc3c62905922082),(810,p 0x2e5a922d482641cc3462904922082),(203,p 0xb96a48d18a40a1082)] [])
theorem t5699_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,6,3,0,4] [] [] t5699 = true := by
  decide +kernel
def t5698 : CertTree := (.dual 10004 [(244,p 0x2e5a925cb41c5a0c4472906922082),(976,p 0x2e5a9254941c4a0c3c72906922082),(243,p 0x5ca52438a1082),(1098,p 0x294a0a1082)] [])
theorem t5698_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,6,0,3,0,4] [] [] t5698 = true := by
  decide +kernel
def t5697 : CertTree := (.dual 9998 [(294,p 0x2e5a925d728e614728839079a3082),(294,p 0x2e5a925d524e612728739069a3082),(294,p 0x172d492688e730739438e1882),(294,p 0x172d492678e730739438e1882),(883,p 0x16a50842038a1082),(882,p 0x5294)] [])
theorem t5697_ok : checkTreeNode 12 85 7 [1,0,0,5,6,2,0,0,3,0,4] [] [] t5697 = true := by
  decide +kernel
def t5696 : CertTree := (.dual 10004 [(152,p 0x2e5a925d524e61e39481ca31a3082),(1212,p 0x2e5a925d320e61e314814a3122082),(151,p 0x2e5a9244f1ce61a314814a3122082),(152,p 0xb94a48f1ce60a1082),(606,p 0xa52839ce)] [])
theorem t5696_ok : checkTreeNode 12 85 7 [1,0,6,5,0,2,0,0,3,0,4] [] [] t5696 = true := by
  decide +kernel
def t5695 : CertTree := (.advance 0 2 t13012)
theorem t5695_ok : checkTreeNode 12 85 7 [1,6,0,5,0,2,0,0,3,0,4] [] [] t5695 = true := by
  dsimp only [t5695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13012_ok]
  decide +kernel
def t5694 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc4472906962882),(1,p 0x5cb524ba641cc3c62905922082),(2,p 0x5cb524ba241cc3c62904922082),(3,p 0x5cb5248a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t5694_ok : checkTreeNode 12 85 7 [1,0,0,5,0,2,0,0,3,0,4] [6] [] t5694 = true := by
  decide +kernel
def t5693 : CertTree := (.branch false t13005 [(2,t13006),(3,t13007),(4,t13008),(6,t13009),(7,t13010),(9,t13011)])
theorem t5693_ok : checkTreeNode 12 85 7 [1,5,0,0,0,2,0,0,3,0,4] [] [] t5693 = true := by
  dsimp only [t5693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13005_ok,t13006_ok,t13007_ok,t13008_ok,t13009_ok,t13010_ok,t13011_ok]
  decide +kernel
def t5692 : CertTree := (.branch false t12998 [(2,t12999),(3,t13000),(4,t13001),(6,t13002),(7,t13003),(9,t13004)])
theorem t5692_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,0,3,0,6] [] [] t5692 = true := by
  dsimp only [t5692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12998_ok,t12999_ok,t13000_ok,t13001_ok,t13002_ok,t13003_ok,t13004_ok]
  decide +kernel
def t5691 : CertTree := (.dual 9996 [(370,p 0xb96b50b5a4bae51cc4cf34618830c2),(741,p 0xb96b50b5a4aa641cc3cd24418820c2),(370,p 0xb96b50b5a499e39cc34b1c318818c2)] [])
theorem t5691_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,0,3,6,0] [] [] t5691 = true := by
  decide +kernel
def t5690 : CertTree := (.dual 10001 [(127,p 0xbae5a922d482e59cc5533c718838c2),(126,p 0xbae5a922d482e59cc4cf34618830c2),(253,p 0xbae5a922d482641cc3cd2c418820c2),(633,p 0xbae5a922d482241cc3cd24418820c2),(507,p 0x2eb96a48f1ce61a48e18c4),(3417,p 0x5ad6)] [])
theorem t5690_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,6,3,0,0] [] [] t5690 = true := by
  decide +kernel
def t5689 : CertTree := (.dual 10002 [(213,p 0xbae5a925cb41c5a0c5513c718838c2),(851,p 0xbae5a9254941c420c3cd24418820c2),(213,p 0x5d72d49264a0e3cb24318818c2),(212,p 0x5d72d4926420e3cb24318818c2),(1702,p 0x2e5294)] [])
theorem t5689_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,6,0,3,0,0] [] [] t5689 = true := by
  decide +kernel
def t5688 : CertTree := (.dual 9998 [(294,p 0xbae5a925d728e61472913c618830c2),(294,p 0xbae5a925d524e612728f34618830c2),(294,p 0xbae5a924d11ce60e728d1c318818c2),(294,p 0xbae5a924cf1ce60e728d1c318818c2),(883,p 0xb96a50842018c6),(882,p 0x2e5294)] [])
theorem t5688_ok : checkTreeNode 12 85 7 [1,4,0,0,6,2,0,0,3,0,0] [] [] t5688 = true := by
  decide +kernel
def t5687 : CertTree := (.dual 10001 [(286,p 0xbae5a925d72ce62641483c618830c2),(190,p 0xbae5a925d324e61e394824418820c2),(476,p 0xbae5a925d120e61e314824418820c2),(191,p 0xbae5a9255120e61e314824418820c2),(190,p 0xbae5a924cf1ce61e314824418820c2)] [])
theorem t5687_ok : checkTreeNode 12 85 7 [1,4,0,6,0,2,0,0,3,0,0] [] [] t5687 = true := by
  decide +kernel
def t5686 : CertTree := (.dual 10002 [(286,p 0xbae5a925d724e62278c41852082902),(857,p 0xbae5a925d320e61e68a41842082102),(857,p 0xbae529244f1ce61a2108)] [])
theorem t5686_ok : checkTreeNode 12 85 7 [1,4,6,0,0,2,0,0,3,0,0] [] [] t5686 = true := by
  decide +kernel
def t5685 : CertTree := (.dual 48 [(2,p 0x175cb524bae49cc44f34518828c2),(1,p 0x175cb524ba641cc3cd2c418820c2),(2,p 0x175cb524ba241cc3cd24418820c2),(3,p 0x175cb5248a239cc34b1c318818c2),(1,p 0xb96a5111ce7162108),(15,p 0x5ad6)] [])
theorem t5685_ok : checkTreeNode 12 85 7 [1,4,0,0,0,2,0,0,3,0,0] [6] [] t5685 = true := by
  decide +kernel
def t2078 : CertTree := (.branch false t5708 [(1,t5709),(2,t5710),(3,t5711),(4,t5712),(6,t5713),(7,t5714)])
theorem t2078_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,0,3,5,4] [] [] t2078 = true := by
  dsimp only [t2078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5708_ok,t5709_ok,t5710_ok,t5711_ok,t5712_ok,t5713_ok,t5714_ok]
  decide +kernel
def t2077 : CertTree := (.dual 10003 [(488,p 0x5cb5245a904c939889a6922082),(244,p 0x5cb5245a904c939879a5922082),(488,p 0x5cb5245a904c839879a5922082),(243,p 0x5cb5245a904c839879a38e1882),(82,p 0xb96a48a52069238e1882),(162,p 0x172d4914a40d10840a1082)] [])
theorem t2077_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,5,3,0,4] [] [] t2077 = true := by
  decide +kernel
def t2076 : CertTree := (.branch false t5701 [(1,t5702),(2,t5703),(3,t5704),(4,t5705),(7,t5706),(9,t5707)])
theorem t2076_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,5,0,3,0,4] [] [] t2076 = true := by
  dsimp only [t2076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5701_ok,t5702_ok,t5703_ok,t5704_ok,t5705_ok,t5706_ok,t5707_ok]
  decide +kernel
def t2075 : CertTree := (.dual 10006 [(167,p 0x5cb524bae59cc2ce51e69a3082),(389,p 0x5cb524baa49cc24e51e69a3082),(833,p 0x5cb524a9e39cc1ce51a38e1882),(278,p 0x2e5a924cf1ce61238e1882)] [])
theorem t2075_ok : checkTreeNode 12 85 6 [1,0,0,0,5,2,0,0,3,0,4] [] [] t2075 = true := by
  decide +kernel
def t2074 : CertTree := (.branch false t5694 [(1,t5695),(2,t5696),(4,t5697),(6,t5698),(7,t5699),(9,t5700)])
theorem t2074_ok : checkTreeNode 12 85 6 [1,0,0,5,0,2,0,0,3,0,4] [] [] t2074 = true := by
  dsimp only [t2074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5694_ok,t5695_ok,t5696_ok,t5697_ok,t5698_ok,t5699_ok,t5700_ok]
  decide +kernel
def t2073 : CertTree := (.dual 10003 [(385,p 0x5cb524bae59cc4cf1c831a3082),(384,p 0x5cb524ba641cc3cd1483122082),(962,p 0x5cb52499e39cc34910830e1882)] [])
theorem t2073_ok : checkTreeNode 12 85 6 [1,0,5,0,0,2,0,0,3,0,4] [] [] t2073 = true := by
  decide +kernel
def t2072 : CertTree := (.advance 0 2 t5693)
theorem t2072_ok : checkTreeNode 12 85 6 [1,5,0,0,0,2,0,0,3,0,4] [] [] t2072 = true := by
  dsimp only [t2072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5693_ok]
  decide +kernel
def t2071 : CertTree := (.dual 48 [(2,p 0xb96a4975c939889e6962882),(1,p 0xb96a4974c839879a5922082),(2,p 0xb96a49744839879a4922082),(3,p 0xb96a49144739869638e1882),(1,p 0xb52888e738b10840a1082)] [])
theorem t2071_ok : checkTreeNode 12 85 6 [1,0,0,0,0,2,0,0,3,0,4] [5] [] t2071 = true := by
  decide +kernel
def t2070 : CertTree := (.branch false t5685 [(2,t5686),(3,t5687),(4,t5688),(6,t5689),(7,t5690),(9,t5691),(10,t5692)])
theorem t2070_ok : checkTreeNode 12 85 6 [1,4,0,0,0,2,0,0,3,0,0] [] [] t2070 = true := by
  dsimp only [t2070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5685_ok,t5686_ok,t5687_ok,t5688_ok,t5689_ok,t5690_ok,t5691_ok,t5692_ok]
  decide +kernel
def t599 : CertTree := (.branch false t2071 [(1,t2072),(2,t2073),(3,t2074),(4,t2075),(6,t2076),(7,t2077),(9,t2078)])
theorem t599_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,0,3,0,4] [] [] t599 = true := by
  dsimp only [t599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2071_ok,t2072_ok,t2073_ok,t2074_ok,t2075_ok,t2076_ok,t2077_ok,t2078_ok]
  decide +kernel
def t598 : CertTree := (.dual 10004 [(455,p 0x172d6a16b49754a39879e6922082),(454,p 0x172d6a16b4953c739869a48e1882),(455,p 0x172d6a16b4953c739869648e1882),(151,p 0x172d6a16b4953c739869248a1082),(758,p 0x172d6a16b4933c739869248a1082),(151,p 0x172d6a16b4933c739869238a1082),(303,p 0x172d6a16b4913c739869238a1082),(152,p 0x172d6a16b4913c739859238a1082),(303,p 0x5cb5a85ad23c739859238a1082)] [])
theorem t598_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,0,3,4,0] [] [] t598 = true := by
  decide +kernel
def t597 : CertTree := (.dual 10003 [(357,p 0x175cb5245a905c939889a5922082),(1072,p 0x175cb5245a904c839879a5922082),(357,p 0x2e529418a50a1082),(357,p 0x2e529414a50a1082)] [])
theorem t597_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,4,3,0,0] [] [] t597 = true := by
  decide +kernel
def t596 : CertTree := (.dual 10002 [(6,p 0x175cb524b96838b418a9e79a3082),(177,p 0x175cb524b96838b41899e79a3082),(6,p 0x175cb524b96838b41899e6922082),(865,p 0x175cb524a92838941879e4922082),(384,p 0xbae5a924c841c79248e1882),(143,p 0x2eb96a48842079238e1882),(418,p 0x175cb52459238a1082)] [])
theorem t596_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,4,0,3,0,0] [] [] t596 = true := by
  decide +kernel
def t595 : CertTree := (.dual 9998 [(294,p 0x175cb524bae51cc28e52279a3082),(294,p 0x175cb524baa49cc24e51e69a3082),(294,p 0x175cb5249a239cc1ce51a38e1882),(294,p 0x175cb52499e39cc1ce51a38e1882),(883,p 0xb96a50842038a1082),(882,p 0x2e5294)] [])
theorem t595_ok : checkTreeNode 12 85 5 [1,0,0,0,4,2,0,0,3,0,0] [] [] t595 = true := by
  decide +kernel
def t594 : CertTree := (.dual 8 [(1,p 0x175cb524ba649cc3c72906922082),(1,p 0x17294a0a1082)] [])
theorem t594_ok : checkTreeNode 12 85 5 [1,0,0,4,0,2,0,0,3,0,0] [] [] t594 = true := by
  decide +kernel
def t593 : CertTree := (.dual 10003 [(385,p 0x175cb524bae59cc4cf1c831a3082),(384,p 0x175cb524ba641cc3cd1483122082),(962,p 0x175cb52499e39cc34910830e1882)] [])
theorem t593_ok : checkTreeNode 12 85 5 [1,0,4,0,0,2,0,0,3,0,0] [] [] t593 = true := by
  decide +kernel
def t592 : CertTree := (.advance 0 2 t2070)
theorem t592_ok : checkTreeNode 12 85 5 [1,4,0,0,0,2,0,0,3,0,0] [] [] t592 = true := by
  dsimp only [t592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2070_ok]
  decide +kernel
def t591 : CertTree := (.dual 48 [(2,p 0x2eb96a4975c939889e6962882),(1,p 0x2eb96a4974c839879a5922082),(2,p 0x2eb96a49744839879a4922082),(3,p 0x2eb96a49144739869638e1882),(1,p 0x5cb52888e738b10840a1082),(15,p 0x5ad6)] [])
theorem t591_ok : checkTreeNode 12 85 5 [1,0,0,0,0,2,0,0,3,0,0] [4] [] t591 = true := by
  decide +kernel
def t110 : CertTree := (.dual 48 [(2,p 0x5d75d72d072689e6962882),(1,p 0x5d75d725072279a5922082),(2,p 0x5d75d721072279a4922082),(3,p 0x5d75d121071e69638e1882),(1,p 0x5cb528421034b10840a1082),(15,p 0x5ad6)] [])
theorem t110_ok : checkTreeNode 12 85 4 [1,0,0,0,0,0,2,0,0,0,0] [3] [] t110 = true := by
  decide +kernel
def t107 : CertTree := (.branch false t591 [(1,t592),(2,t593),(3,t594),(4,t595),(6,t596),(7,t597),(9,t598),(10,t599)])
theorem t107_ok : checkTreeNode 12 85 4 [1,0,0,0,0,2,0,0,3,0,0] [] [] t107 = true := by
  dsimp only [t107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t591_ok,t592_ok,t593_ok,t594_ok,t595_ok,t596_ok,t597_ok,t598_ok,t599_ok]
  decide +kernel
end Pure12L85
