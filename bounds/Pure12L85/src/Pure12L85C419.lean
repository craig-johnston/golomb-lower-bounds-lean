import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208067 : CertTree := (.conflictDup 5 7 8 10)
theorem t208067_ok : checkTreeNode 12 85 15 [2,4,0,11,8,1,14,7,5,10,3] [] [] t208067 = true := by
  decide +kernel
def t208066 : CertTree := (.conflictDup 1 3 8 11)
theorem t208066_ok : checkTreeNode 12 85 15 [2,4,14,11,8,1,0,7,5,10,3] [] [] t208066 = true := by
  decide +kernel
def t208065 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t208065_ok : checkTreeNode 12 85 15 [2,4,0,11,8,1,0,7,5,10,3] [14] [] t208065 = true := by
  decide +kernel
def t201489 : CertTree := (.branch false t208065 [(2,t208066),(6,t208067)])
theorem t201489_ok : checkTreeNode 12 85 14 [2,4,0,11,8,1,0,7,5,10,3] [] [] t201489 = true := by
  dsimp only [t201489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208065_ok,t208066_ok,t208067_ok]
  decide +kernel
def t186315 : CertTree := (.advance 9 11 t201489)
theorem t186315_ok : checkTreeNode 12 85 13 [2,4,0,11,8,1,0,7,5,10,3] [] [] t186315 = true := by
  dsimp only [t186315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201489_ok]
  decide +kernel
def t186314 : CertTree := (.dual 5 [(1,p 0x1e314824418818c2)] [])
theorem t186314_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,12,5,8,3] [] [] t186314 = true := by
  decide +kernel
def t186313 : CertTree := (.conflictDup 4 6 8 10)
theorem t186313_ok : checkTreeNode 12 85 13 [2,4,0,7,12,1,9,0,5,8,3] [] [] t186313 = true := by
  decide +kernel
def t186312 : CertTree := (.conflictDup 1 3 8 11)
theorem t186312_ok : checkTreeNode 12 85 13 [2,4,12,7,0,1,9,0,5,8,3] [] [] t186312 = true := by
  decide +kernel
def t186311 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t186311_ok : checkTreeNode 12 85 13 [2,4,0,7,0,1,9,0,5,8,3] [12] [] t186311 = true := by
  decide +kernel
def t157469 : CertTree := (.conflictDup 6 8 8 11)
theorem t157469_ok : checkTreeNode 12 85 12 [2,4,0,0,8,1,11,7,5,10,3] [] [] t157469 = true := by
  decide +kernel
def t157468 : CertTree := (.advance 7 9 t186315)
theorem t157468_ok : checkTreeNode 12 85 12 [2,4,0,11,8,1,0,7,5,10,3] [] [] t157468 = true := by
  dsimp only [t157468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186315_ok]
  decide +kernel
def t157467 : CertTree := (.conflictDup 1 3 8 10)
theorem t157467_ok : checkTreeNode 12 85 12 [2,4,11,0,8,1,0,7,5,10,3] [] [] t157467 = true := by
  decide +kernel
def t157466 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157466_ok : checkTreeNode 12 85 12 [2,4,0,0,8,1,0,7,5,10,3] [11] [] t157466 = true := by
  decide +kernel
def t157465 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157465_ok : checkTreeNode 12 85 12 [2,4,0,10,0,1,7,11,5,9,3] [] [] t157465 = true := by
  decide +kernel
def t157464 : CertTree := (.conflictDup 4 6 9 11)
theorem t157464_ok : checkTreeNode 12 85 12 [2,4,0,10,11,1,7,0,5,9,3] [] [] t157464 = true := by
  decide +kernel
def t157463 : CertTree := (.conflictDup 0 3 8 11)
theorem t157463_ok : checkTreeNode 12 85 12 [2,4,11,10,0,1,7,0,5,9,3] [] [] t157463 = true := by
  decide +kernel
def t157462 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157462_ok : checkTreeNode 12 85 12 [2,4,0,10,0,1,7,0,5,9,3] [11] [] t157462 = true := by
  decide +kernel
def t157461 : CertTree := (.conflictDup 6 8 8 11)
theorem t157461_ok : checkTreeNode 12 85 12 [2,4,0,9,0,1,7,11,5,10,3] [] [] t157461 = true := by
  decide +kernel
def t157460 : CertTree := (.dual 15 [(1,p 0x172d0716830941442083c718830c2)] [])
theorem t157460_ok : checkTreeNode 12 85 12 [2,4,0,9,11,1,7,0,5,10,3] [] [] t157460 = true := by
  decide +kernel
def t157459 : CertTree := (.conflictDup 1 3 8 10)
theorem t157459_ok : checkTreeNode 12 85 12 [2,4,11,9,0,1,7,0,5,10,3] [] [] t157459 = true := by
  decide +kernel
def t157458 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157458_ok : checkTreeNode 12 85 12 [2,4,0,9,0,1,7,0,5,10,3] [11] [] t157458 = true := by
  decide +kernel
def t157457 : CertTree := (.conflictDup 5 7 9 11)
theorem t157457_ok : checkTreeNode 12 85 12 [2,4,0,0,7,1,11,10,5,9,3] [] [] t157457 = true := by
  decide +kernel
def t157456 : CertTree := (.dual 2 [(1,p 0xf1ce60e18c4)] [])
theorem t157456_ok : checkTreeNode 12 85 12 [2,4,0,11,7,1,0,10,5,9,3] [] [] t157456 = true := by
  decide +kernel
def t157455 : CertTree := (.conflictDup 0 3 8 11)
theorem t157455_ok : checkTreeNode 12 85 12 [2,4,11,0,7,1,0,10,5,9,3] [] [] t157455 = true := by
  decide +kernel
def t157454 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157454_ok : checkTreeNode 12 85 12 [2,4,0,0,7,1,0,10,5,9,3] [11] [] t157454 = true := by
  decide +kernel
def t157453 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t157453_ok : checkTreeNode 12 85 12 [2,4,0,0,7,1,11,9,5,10,3] [] [] t157453 = true := by
  decide +kernel
def t157452 : CertTree := (.conflictDup 3 5 8 11)
theorem t157452_ok : checkTreeNode 12 85 12 [2,4,0,11,7,1,0,9,5,10,3] [] [] t157452 = true := by
  decide +kernel
def t157451 : CertTree := (.conflictDup 1 3 8 10)
theorem t157451_ok : checkTreeNode 12 85 12 [2,4,11,0,7,1,0,9,5,10,3] [] [] t157451 = true := by
  decide +kernel
def t157450 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157450_ok : checkTreeNode 12 85 12 [2,4,0,0,7,1,0,9,5,10,3] [11] [] t157450 = true := by
  decide +kernel
def t157449 : CertTree := (.branch false t186311 [(2,t186312),(4,t186313),(7,t186314)])
theorem t157449_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,9,0,5,8,3] [] [] t157449 = true := by
  dsimp only [t157449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186311_ok,t186312_ok,t186313_ok,t186314_ok]
  decide +kernel
def t157448 : CertTree := (.dual 20 [(1,p 0x22414834418820c2),(2,p 0x1e314824418820c2)] [])
theorem t157448_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,8,11,5,10,3] [] [] t157448 = true := by
  decide +kernel
def t157447 : CertTree := (.conflictDup 3 5 8 11)
theorem t157447_ok : checkTreeNode 12 85 12 [2,4,0,7,11,1,8,0,5,10,3] [] [] t157447 = true := by
  decide +kernel
def t157446 : CertTree := (.conflictDup 2 4 8 11)
theorem t157446_ok : checkTreeNode 12 85 12 [2,4,11,7,0,1,8,0,5,10,3] [] [] t157446 = true := by
  decide +kernel
def t157445 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t157445_ok : checkTreeNode 12 85 12 [2,4,0,7,0,1,8,0,5,10,3] [11] [] t157445 = true := by
  decide +kernel
def t117555 : CertTree := (.branch false t157466 [(2,t157467),(3,t157468),(6,t157469)])
theorem t117555_ok : checkTreeNode 12 85 11 [2,4,0,0,8,1,0,7,5,10,3] [] [] t117555 = true := by
  dsimp only [t117555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157466_ok,t157467_ok,t157468_ok,t157469_ok]
  decide +kernel
def t117554 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t117554_ok : checkTreeNode 12 85 11 [2,4,0,0,8,1,10,7,5,0,3] [] [] t117554 = true := by
  decide +kernel
def t117553 : CertTree := (.dual 9999 [(417,p 0xb96a48b520b96730939441c834618830c2),(416,p 0xb96a48b520992730839439c834618830c2)] [])
theorem t117553_ok : checkTreeNode 12 85 11 [2,4,0,10,8,1,0,7,5,0,3] [] [] t117553 = true := by
  decide +kernel
def t117552 : CertTree := (.dual 9998 [(1136,p 0xb96a48b520992730839468c41842082102),(455,p 0x2e5a923c73982108),(454,p 0x5ca5242108)] [])
theorem t117552_ok : checkTreeNode 12 85 11 [2,4,10,0,8,1,0,7,5,0,3] [] [] t117552 = true := by
  decide +kernel
def t117551 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t117551_ok : checkTreeNode 12 85 11 [2,4,0,0,8,1,0,7,5,0,3] [10] [] t117551 = true := by
  decide +kernel
def t117550 : CertTree := (.conflictDup 6 8 8 11)
theorem t117550_ok : checkTreeNode 12 85 11 [2,4,0,0,0,1,7,10,5,9,3] [] [] t117550 = true := by
  decide +kernel
def t117549 : CertTree := (.dual 4 [(1,p 0x13210710830d24318818c2)] [])
theorem t117549_ok : checkTreeNode 12 85 11 [2,4,0,0,10,1,7,0,5,9,3] [] [] t117549 = true := by
  decide +kernel
def t117548 : CertTree := (.branch false t157462 [(2,t157463),(4,t157464),(7,t157465)])
theorem t117548_ok : checkTreeNode 12 85 11 [2,4,0,10,0,1,7,0,5,9,3] [] [] t117548 = true := by
  dsimp only [t117548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157462_ok,t157463_ok,t157464_ok,t157465_ok]
  decide +kernel
def t117547 : CertTree := (.conflictDup 1 3 8 10)
theorem t117547_ok : checkTreeNode 12 85 11 [2,4,10,0,0,1,7,0,5,9,3] [] [] t117547 = true := by
  decide +kernel
def t117546 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t117546_ok : checkTreeNode 12 85 11 [2,4,0,0,0,1,7,0,5,9,3] [10] [] t117546 = true := by
  decide +kernel
def t117545 : CertTree := (.branch false t157458 [(2,t157459),(4,t157460),(7,t157461)])
theorem t117545_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,7,0,5,10,3] [] [] t117545 = true := by
  dsimp only [t117545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157458_ok,t157459_ok,t157460_ok,t157461_ok]
  decide +kernel
def t117544 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t117544_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,7,10,5,0,3] [] [] t117544 = true := by
  decide +kernel
def t117543 : CertTree := (.dual 4999 [(294,p 0xb96a4972d0716830a4144a083c718838c2),(1765,p 0x5294)] [])
theorem t117543_ok : checkTreeNode 12 85 11 [2,4,0,9,10,1,7,0,5,0,3] [] [] t117543 = true := by
  decide +kernel
def t117542 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e3148),(3,p 0x172d4926420e21061e3148)] [])
theorem t117542_ok : checkTreeNode 12 85 11 [2,4,10,9,0,1,7,0,5,0,3] [] [] t117542 = true := by
  decide +kernel
def t117541 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t117541_ok : checkTreeNode 12 85 11 [2,4,0,9,0,1,7,0,5,0,3] [10] [] t117541 = true := by
  decide +kernel
def t117540 : CertTree := (.branch false t157454 [(2,t157455),(3,t157456),(6,t157457)])
theorem t117540_ok : checkTreeNode 12 85 11 [2,4,0,0,7,1,0,10,5,9,3] [] [] t117540 = true := by
  dsimp only [t117540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157454_ok,t157455_ok,t157456_ok,t157457_ok]
  decide +kernel
def t117539 : CertTree := (.dual 4 [(1,p 0x13210710830d24318818c2)] [])
theorem t117539_ok : checkTreeNode 12 85 11 [2,4,0,0,7,1,10,0,5,9,3] [] [] t117539 = true := by
  decide +kernel
def t117538 : CertTree := (.conflictDup 3 5 8 11)
theorem t117538_ok : checkTreeNode 12 85 11 [2,4,0,10,7,1,0,0,5,9,3] [] [] t117538 = true := by
  decide +kernel
def t117537 : CertTree := (.conflictDup 1 3 8 10)
theorem t117537_ok : checkTreeNode 12 85 11 [2,4,10,0,7,1,0,0,5,9,3] [] [] t117537 = true := by
  decide +kernel
def t117536 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t117536_ok : checkTreeNode 12 85 11 [2,4,0,0,7,1,0,0,5,9,3] [10] [] t117536 = true := by
  decide +kernel
def t117535 : CertTree := (.branch false t157450 [(2,t157451),(3,t157452),(6,t157453)])
theorem t117535_ok : checkTreeNode 12 85 11 [2,4,0,0,7,1,0,9,5,10,3] [] [] t117535 = true := by
  dsimp only [t117535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157450_ok,t157451_ok,t157452_ok,t157453_ok]
  decide +kernel
def t117534 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t117534_ok : checkTreeNode 12 85 11 [2,4,0,0,7,1,10,9,5,0,3] [] [] t117534 = true := by
  decide +kernel
def t117533 : CertTree := (.dual 40 [(2,p 0xb96a48b520b96730939441c834618830c2),(5,p 0x172d491e39cc1c318818c2)] [])
theorem t117533_ok : checkTreeNode 12 85 11 [2,4,0,10,7,1,0,9,5,0,3] [] [] t117533 = true := by
  decide +kernel
def t117532 : CertTree := (.conflictDup 1 3 7 9)
theorem t117532_ok : checkTreeNode 12 85 11 [2,4,10,0,7,1,0,9,5,0,3] [] [] t117532 = true := by
  decide +kernel
def t117531 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t117531_ok : checkTreeNode 12 85 11 [2,4,0,0,7,1,0,9,5,0,3] [10] [] t117531 = true := by
  decide +kernel
def t117530 : CertTree := (.conflictDup 5 7 9 11)
theorem t117530_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,10,9,5,8,3] [] [] t117530 = true := by
  decide +kernel
def t117529 : CertTree := (.conflictDup 4 6 9 11)
theorem t117529_ok : checkTreeNode 12 85 11 [2,4,0,7,10,1,0,9,5,8,3] [] [] t117529 = true := by
  decide +kernel
def t117528 : CertTree := (.conflictDup 0 3 8 11)
theorem t117528_ok : checkTreeNode 12 85 11 [2,4,10,7,0,1,0,9,5,8,3] [] [] t117528 = true := by
  decide +kernel
def t117527 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117527_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,9,5,8,3] [10] [] t117527 = true := by
  decide +kernel
def t117526 : CertTree := (.advance 9 11 t157449)
theorem t117526_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,9,0,5,8,3] [] [] t117526 = true := by
  dsimp only [t117526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157449_ok]
  decide +kernel
def t117525 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t117525_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,10,8,5,9,3] [] [] t117525 = true := by
  decide +kernel
def t117524 : CertTree := (.conflictDup 3 5 8 11)
theorem t117524_ok : checkTreeNode 12 85 11 [2,4,0,7,10,1,0,8,5,9,3] [] [] t117524 = true := by
  decide +kernel
def t117523 : CertTree := (.conflictDup 2 4 8 11)
theorem t117523_ok : checkTreeNode 12 85 11 [2,4,10,7,0,1,0,8,5,9,3] [] [] t117523 = true := by
  decide +kernel
def t117522 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117522_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,8,5,9,3] [10] [] t117522 = true := by
  decide +kernel
def t117521 : CertTree := (.branch false t157445 [(2,t157446),(4,t157447),(7,t157448)])
theorem t117521_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,8,0,5,10,3] [] [] t117521 = true := by
  dsimp only [t117521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157445_ok,t157446_ok,t157447_ok,t157448_ok]
  decide +kernel
def t117520 : CertTree := (.dual 10001 [(127,p 0xb96a48b5205a8e2d462a49483c718838c2),(126,p 0xb96a48b5205a8e2d4626394834618830c2),(253,p 0x2e5a922d481e31482c418820c2),(633,p 0x2e5a922d481e314824418820c2),(507,p 0x2e5a9218a50e18c4)] [])
theorem t117520_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,8,10,5,0,3] [] [] t117520 = true := by
  decide +kernel
def t117519 : CertTree := (.dual 4999 [(294,p 0xb96a4972d0716830a4144a083c718838c2),(1765,p 0x5294)] [])
theorem t117519_ok : checkTreeNode 12 85 11 [2,4,0,7,10,1,8,0,5,0,3] [] [] t117519 = true := by
  decide +kernel
def t117518 : CertTree := (.dual 20 [(1,p 0x172d492e4a0e25061e3148),(3,p 0x172d4926420e21061e3148)] [])
theorem t117518_ok : checkTreeNode 12 85 11 [2,4,10,7,0,1,8,0,5,0,3] [] [] t117518 = true := by
  decide +kernel
def t117517 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t117517_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,8,0,5,0,3] [10] [] t117517 = true := by
  decide +kernel
def t78680 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t78680_ok : checkTreeNode 12 85 10 [2,4,0,8,0,1,0,9,5,7,3] [] [] t78680 = true := by
  decide +kernel
def t78679 : CertTree := (.conflictDup 5 7 9 11)
theorem t78679_ok : checkTreeNode 12 85 10 [2,4,0,8,0,1,9,0,5,7,3] [] [] t78679 = true := by
  decide +kernel
def t78678 : CertTree := (.conflictDup 4 6 9 11)
theorem t78678_ok : checkTreeNode 12 85 10 [2,4,0,8,9,1,0,0,5,7,3] [] [] t78678 = true := by
  decide +kernel
def t78677 : CertTree := (.conflictDup 0 3 8 11)
theorem t78677_ok : checkTreeNode 12 85 10 [2,4,9,8,0,1,0,0,5,7,3] [] [] t78677 = true := by
  decide +kernel
def t78676 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78676_ok : checkTreeNode 12 85 10 [2,4,0,8,0,1,0,0,5,7,3] [9] [] t78676 = true := by
  decide +kernel
def t78675 : CertTree := (.branch false t117551 [(2,t117552),(3,t117553),(6,t117554),(9,t117555)])
theorem t78675_ok : checkTreeNode 12 85 10 [2,4,0,0,8,1,0,7,5,0,3] [] [] t78675 = true := by
  dsimp only [t78675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117551_ok,t117552_ok,t117553_ok,t117554_ok,t117555_ok]
  decide +kernel
def t78674 : CertTree := (.conflictDup 7 9 9 11)
theorem t78674_ok : checkTreeNode 12 85 10 [2,4,0,8,0,1,0,7,5,9,3] [] [] t78674 = true := by
  decide +kernel
def t78673 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t78673_ok : checkTreeNode 12 85 10 [2,4,0,8,0,1,9,7,5,0,3] [] [] t78673 = true := by
  decide +kernel
def t78672 : CertTree := (.dual 9998 [(357,p 0xb96a48b520b96730939449c834618830c2),(476,p 0xb96a48b520992730839439c834618830c2),(3572,p 0x5294)] [])
theorem t78672_ok : checkTreeNode 12 85 10 [2,4,0,8,9,1,0,7,5,0,3] [] [] t78672 = true := by
  decide +kernel
def t78671 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t78671_ok : checkTreeNode 12 85 10 [2,4,9,8,0,1,0,7,5,0,3] [] [] t78671 = true := by
  decide +kernel
def t78670 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t78670_ok : checkTreeNode 12 85 10 [2,4,0,8,0,1,0,7,5,0,3] [9] [] t78670 = true := by
  decide +kernel
def t78669 : CertTree := (.branch false t117546 [(2,t117547),(3,t117548),(4,t117549),(7,t117550)])
theorem t78669_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,7,0,5,9,3] [] [] t78669 = true := by
  dsimp only [t78669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117546_ok,t117547_ok,t117548_ok,t117549_ok,t117550_ok]
  decide +kernel
def t78668 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t78668_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,7,9,5,0,3] [] [] t78668 = true := by
  decide +kernel
def t78667 : CertTree := (.dual 4 [(1,p 0xb96a493210710830d24318818c2)] [])
theorem t78667_ok : checkTreeNode 12 85 10 [2,4,0,0,9,1,7,0,5,0,3] [] [] t78667 = true := by
  decide +kernel
def t78666 : CertTree := (.branch false t117541 [(2,t117542),(4,t117543),(7,t117544),(9,t117545)])
theorem t78666_ok : checkTreeNode 12 85 10 [2,4,0,9,0,1,7,0,5,0,3] [] [] t78666 = true := by
  dsimp only [t78666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117541_ok,t117542_ok,t117543_ok,t117544_ok,t117545_ok]
  decide +kernel
def t78665 : CertTree := (.dual 10002 [(1429,p 0x172d49264a0e25061e68841842082102),(1428,p 0x2e529221081a2108)] [])
theorem t78665_ok : checkTreeNode 12 85 10 [2,4,9,0,0,1,7,0,5,0,3] [] [] t78665 = true := by
  decide +kernel
def t78664 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t78664_ok : checkTreeNode 12 85 10 [2,4,0,0,0,1,7,0,5,0,3] [9] [] t78664 = true := by
  decide +kernel
def t78663 : CertTree := (.branch false t117536 [(2,t117537),(3,t117538),(6,t117539),(7,t117540)])
theorem t78663_ok : checkTreeNode 12 85 10 [2,4,0,0,7,1,0,0,5,9,3] [] [] t78663 = true := by
  dsimp only [t78663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117536_ok,t117537_ok,t117538_ok,t117539_ok,t117540_ok]
  decide +kernel
def t78662 : CertTree := (.branch false t117531 [(2,t117532),(3,t117533),(6,t117534),(9,t117535)])
theorem t78662_ok : checkTreeNode 12 85 10 [2,4,0,0,7,1,0,9,5,0,3] [] [] t78662 = true := by
  dsimp only [t78662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117531_ok,t117532_ok,t117533_ok,t117534_ok,t117535_ok]
  decide +kernel
def t78661 : CertTree := (.dual 10002 [(417,p 0x172d492e5a0e250612828f34618828c2),(1666,p 0x5cb524990838d1c318818c2)] [])
theorem t78661_ok : checkTreeNode 12 85 10 [2,4,0,0,7,1,9,0,5,0,3] [] [] t78661 = true := by
  decide +kernel
def t78660 : CertTree := (.dual 10000 [(115,p 0x172d492eb96730a39449c834618830c2),(613,p 0x172d492e992730839439c834618830c2),(1264,p 0xb96a4933c739818c6)] [])
theorem t78660_ok : checkTreeNode 12 85 10 [2,4,0,9,7,1,0,0,5,0,3] [] [] t78660 = true := by
  decide +kernel
def t78659 : CertTree := (.dual 5000 [(136,p 0x172d492eb96730939478e41862083102),(190,p 0x172d492e992730839478c41862083102),(625,p 0xb96a4933c73982108)] [])
theorem t78659_ok : checkTreeNode 12 85 10 [2,4,9,0,7,1,0,0,5,0,3] [] [] t78659 = true := by
  decide +kernel
def t78658 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t78658_ok : checkTreeNode 12 85 10 [2,4,0,0,7,1,0,0,5,0,3] [9] [] t78658 = true := by
  decide +kernel
def t78657 : CertTree := (.branch false t117527 [(2,t117528),(4,t117529),(6,t117530)])
theorem t78657_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,9,5,8,3] [] [] t78657 = true := by
  dsimp only [t78657, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117527_ok,t117528_ok,t117529_ok,t117530_ok]
  decide +kernel
def t78656 : CertTree := (.advance 5 7 t117526)
theorem t78656_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,9,0,5,8,3] [] [] t78656 = true := by
  dsimp only [t78656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117526_ok]
  decide +kernel
def t78655 : CertTree := (.conflictDup 3 5 8 11)
theorem t78655_ok : checkTreeNode 12 85 10 [2,4,0,7,9,1,0,0,5,8,3] [] [] t78655 = true := by
  decide +kernel
def t78654 : CertTree := (.conflictDup 2 4 8 11)
theorem t78654_ok : checkTreeNode 12 85 10 [2,4,9,7,0,1,0,0,5,8,3] [] [] t78654 = true := by
  decide +kernel
def t78653 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t78653_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,0,5,8,3] [9] [] t78653 = true := by
  decide +kernel
def t78652 : CertTree := (.branch false t117522 [(2,t117523),(4,t117524),(6,t117525)])
theorem t78652_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,8,5,9,3] [] [] t78652 = true := by
  dsimp only [t78652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117522_ok,t117523_ok,t117524_ok,t117525_ok]
  decide +kernel
def t78651 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t78651_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,9,8,5,0,3] [] [] t78651 = true := by
  decide +kernel
def t78650 : CertTree := (.dual 9998 [(357,p 0xb96a48b520b96730939449c834618830c2),(476,p 0xb96a48b520992730839439c834618830c2),(3572,p 0x5294)] [])
theorem t78650_ok : checkTreeNode 12 85 10 [2,4,0,7,9,1,0,8,5,0,3] [] [] t78650 = true := by
  decide +kernel
def t78649 : CertTree := (.conflictDup 1 3 7 9)
theorem t78649_ok : checkTreeNode 12 85 10 [2,4,9,7,0,1,0,8,5,0,3] [] [] t78649 = true := by
  decide +kernel
def t78648 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t78648_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,8,5,0,3] [9] [] t78648 = true := by
  decide +kernel
def t78647 : CertTree := (.branch false t117517 [(2,t117518),(4,t117519),(7,t117520),(9,t117521)])
theorem t78647_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,8,0,5,0,3] [] [] t78647 = true := by
  dsimp only [t78647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117517_ok,t117518_ok,t117519_ok,t117520_ok,t117521_ok]
  decide +kernel
def t42823 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42823_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,8,5,7,3] [] [] t42823 = true := by
  decide +kernel
def t42822 : CertTree := (.dual 10000 [(909,p 0x5c941c4a0c3cd24418820c2),(1818,p 0x21081a48e18c4),(909,p 0x842069218c6),(1819,p 0x2108)] [])
theorem t42822_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,8,0,5,7,3] [] [] t42822 = true := by
  decide +kernel
def t42821 : CertTree := (.dual 4 [(1,p 0x2a78e730d1c318818c2),(1,p 0x44f1ce61218c6)] [])
theorem t42821_ok : checkTreeNode 12 85 9 [2,4,0,0,8,1,0,0,5,7,3] [] [] t42821 = true := by
  decide +kernel
def t42820 : CertTree := (.branch false t78676 [(2,t78677),(4,t78678),(6,t78679),(7,t78680)])
theorem t42820_ok : checkTreeNode 12 85 9 [2,4,0,8,0,1,0,0,5,7,3] [] [] t42820 = true := by
  dsimp only [t42820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78676_ok,t78677_ok,t78678_ok,t78679_ok,t78680_ok]
  decide +kernel
def t42819 : CertTree := (.conflictDup 1 3 8 10)
theorem t42819_ok : checkTreeNode 12 85 9 [2,4,8,0,0,1,0,0,5,7,3] [] [] t42819 = true := by
  decide +kernel
def t42818 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t42818_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,0,5,7,3] [8] [] t42818 = true := by
  decide +kernel
def t42817 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42817_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,7,5,8,3] [] [] t42817 = true := by
  decide +kernel
def t42816 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t42816_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,8,7,5,0,3] [] [] t42816 = true := by
  decide +kernel
def t42815 : CertTree := (.advance 4 6 t78675)
theorem t42815_ok : checkTreeNode 12 85 9 [2,4,0,0,8,1,0,7,5,0,3] [] [] t42815 = true := by
  dsimp only [t42815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78675_ok]
  decide +kernel
def t42814 : CertTree := (.branch false t78670 [(2,t78671),(4,t78672),(6,t78673),(9,t78674)])
theorem t42814_ok : checkTreeNode 12 85 9 [2,4,0,8,0,1,0,7,5,0,3] [] [] t42814 = true := by
  dsimp only [t42814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78670_ok,t78671_ok,t78672_ok,t78673_ok,t78674_ok]
  decide +kernel
def t42813 : CertTree := (.conflictDup 1 3 7 9)
theorem t42813_ok : checkTreeNode 12 85 9 [2,4,8,0,0,1,0,7,5,0,3] [] [] t42813 = true := by
  decide +kernel
def t42812 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t42812_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,7,5,0,3] [8] [] t42812 = true := by
  decide +kernel
def t42811 : CertTree := (.branch false t78664 [(2,t78665),(3,t78666),(4,t78667),(7,t78668),(9,t78669)])
theorem t42811_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,7,0,5,0,3] [] [] t42811 = true := by
  dsimp only [t42811, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78664_ok,t78665_ok,t78666_ok,t78667_ok,t78668_ok,t78669_ok]
  decide +kernel
def t42810 : CertTree := (.branch false t78658 [(2,t78659),(3,t78660),(6,t78661),(7,t78662),(9,t78663)])
theorem t42810_ok : checkTreeNode 12 85 9 [2,4,0,0,7,1,0,0,5,0,3] [] [] t42810 = true := by
  dsimp only [t42810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78658_ok,t78659_ok,t78660_ok,t78661_ok,t78662_ok,t78663_ok]
  decide +kernel
def t42809 : CertTree := (.branch false t78653 [(2,t78654),(4,t78655),(6,t78656),(7,t78657)])
theorem t42809_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,0,0,5,8,3] [] [] t42809 = true := by
  dsimp only [t42809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78653_ok,t78654_ok,t78655_ok,t78656_ok,t78657_ok]
  decide +kernel
def t42808 : CertTree := (.branch false t78648 [(2,t78649),(4,t78650),(6,t78651),(9,t78652)])
theorem t42808_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,0,8,5,0,3] [] [] t42808 = true := by
  dsimp only [t42808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78648_ok,t78649_ok,t78650_ok,t78651_ok,t78652_ok]
  decide +kernel
def t42807 : CertTree := (.advance 5 7 t78647)
theorem t42807_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,8,0,5,0,3] [] [] t42807 = true := by
  dsimp only [t42807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78647_ok]
  decide +kernel
def t42806 : CertTree := (.dual 10000 [(128,p 0x172d492eb96730939449c834618830c2),(598,p 0x172d492e992730839439c834618830c2),(1283,p 0xb96a4933c739818c6)] [])
theorem t42806_ok : checkTreeNode 12 85 9 [2,4,0,7,8,1,0,0,5,0,3] [] [] t42806 = true := by
  decide +kernel
def t42805 : CertTree := (.dual 10000 [(833,p 0x5cb524ba641cc3c62902946),(834,p 0x2e5a924d120e61e3148),(416,p 0xb96a4933c7398314a)] [])
theorem t42805_ok : checkTreeNode 12 85 9 [2,4,8,7,0,1,0,0,5,0,3] [] [] t42805 = true := by
  decide +kernel
def t42804 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t42804_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,0,0,5,0,3] [8] [] t42804 = true := by
  decide +kernel
def t42803 : CertTree := (.conflictDup 1 3 9 11)
theorem t42803_ok : checkTreeNode 12 85 9 [2,4,7,0,0,1,0,0,5,8,3] [] [] t42803 = true := by
  decide +kernel
def t42802 : CertTree := (.conflictDup 0 3 7 9)
theorem t42802_ok : checkTreeNode 12 85 9 [2,4,7,0,0,1,0,8,5,0,3] [] [] t42802 = true := by
  decide +kernel
def t42801 : CertTree := (.dual 10005 [(149,p 0x172d492e5a0e2d062678e41872083902),(544,p 0x172d4926420e21061e68841842082102),(1386,p 0xb96a493210710830f24420c2104),(198,p 0x2e5a9221081e2108)] [])
theorem t42801_ok : checkTreeNode 12 85 9 [2,4,7,0,0,1,8,0,5,0,3] [] [] t42801 = true := by
  decide +kernel
def t42800 : CertTree := (.dual 10000 [(219,p 0x172d492eb96730939478e41872083902),(395,p 0x172d492e992730839478c41862083102),(1360,p 0xb96a4933c73982108)] [])
theorem t42800_ok : checkTreeNode 12 85 9 [2,4,7,0,8,1,0,0,5,0,3] [] [] t42800 = true := by
  decide +kernel
def t42799 : CertTree := (.dual 10000 [(833,p 0x5cb524ba641cc3c62902946),(834,p 0x2e5a924d120e61e3148),(416,p 0xb96a4933c7398314a)] [])
theorem t42799_ok : checkTreeNode 12 85 9 [2,4,7,8,0,1,0,0,5,0,3] [] [] t42799 = true := by
  decide +kernel
def t42798 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t42798_ok : checkTreeNode 12 85 9 [2,4,7,0,0,1,0,0,5,0,3] [8] [] t42798 = true := by
  decide +kernel
def t21450 : CertTree := (.branch false t42818 [(2,t42819),(3,t42820),(4,t42821),(6,t42822),(7,t42823)])
theorem t21450_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,0,5,7,3] [] [] t21450 = true := by
  dsimp only [t21450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42818_ok,t42819_ok,t42820_ok,t42821_ok,t42822_ok,t42823_ok]
  decide +kernel
def t21449 : CertTree := (.branch false t42812 [(2,t42813),(3,t42814),(4,t42815),(6,t42816),(9,t42817)])
theorem t21449_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,7,5,0,3] [] [] t21449 = true := by
  dsimp only [t21449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42812_ok,t42813_ok,t42814_ok,t42815_ok,t42816_ok,t42817_ok]
  decide +kernel
def t21448 : CertTree := (.advance 5 7 t42811)
theorem t21448_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,7,0,5,0,3] [] [] t21448 = true := by
  dsimp only [t21448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42811_ok]
  decide +kernel
def t21447 : CertTree := (.advance 4 6 t42810)
theorem t21447_ok : checkTreeNode 12 85 8 [2,4,0,0,7,1,0,0,5,0,3] [] [] t21447 = true := by
  dsimp only [t21447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42810_ok]
  decide +kernel
def t21446 : CertTree := (.branch false t42804 [(2,t42805),(4,t42806),(6,t42807),(7,t42808),(9,t42809)])
theorem t21446_ok : checkTreeNode 12 85 8 [2,4,0,7,0,1,0,0,5,0,3] [] [] t21446 = true := by
  dsimp only [t21446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42804_ok,t42805_ok,t42806_ok,t42807_ok,t42808_ok,t42809_ok]
  decide +kernel
def t21445 : CertTree := (.branch false t42798 [(3,t42799),(4,t42800),(6,t42801),(7,t42802),(9,t42803)])
theorem t21445_ok : checkTreeNode 12 85 8 [2,4,7,0,0,1,0,0,5,0,3] [] [] t21445 = true := by
  dsimp only [t21445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42798_ok,t42799_ok,t42800_ok,t42801_ok,t42802_ok,t42803_ok]
  decide +kernel
def t21444 : CertTree := (.dual 48 [(2,p 0x5cb524bae49cc44f34518828c2),(1,p 0x5cb524ba641cc3cd2c418820c2),(2,p 0x5cb524ba241cc3cd24418820c2),(3,p 0x5cb5248a239cc34b1c318818c2),(1,p 0x16a5111ce7162108)] [])
theorem t21444_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,0,5,0,3] [7] [] t21444 = true := by
  decide +kernel
def t10318 : CertTree := (.branch false t21444 [(2,t21445),(3,t21446),(4,t21447),(6,t21448),(7,t21449),(9,t21450)])
theorem t10318_ok : checkTreeNode 12 85 7 [2,4,0,0,0,1,0,0,5,0,3] [] [] t10318 = true := by
  dsimp only [t10318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21444_ok,t21445_ok,t21446_ok,t21447_ok,t21448_ok,t21449_ok,t21450_ok]
  decide +kernel
def t4200 : CertTree := (.advance 0 2 t10318)
theorem t4200_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,0,0,5,0,3] [] [] t4200 = true := by
  dsimp only [t4200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10318_ok]
  decide +kernel
end Pure12L85
