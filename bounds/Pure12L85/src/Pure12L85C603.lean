import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206228 : CertTree := (.conflictDup 6 8 8 11)
theorem t206228_ok : checkTreeNode 12 85 15 [1,4,7,0,8,10,13,6,3,14,2] [] [] t206228 = true := by
  decide +kernel
def t206227 : CertTree := (.conflictDup 3 5 6 9)
theorem t206227_ok : checkTreeNode 12 85 15 [1,4,7,14,8,10,13,6,3,0,2] [] [] t206227 = true := by
  decide +kernel
def t206226 : CertTree := (.dual 48 [(2,p 0x172d4916a40b51c78c41852082902),(1,p 0xb96a48b52068a41842082102),(2,p 0xb96a48b52068841842082102),(3,p 0x5cb5242908),(1,p 0xb5282108)] [])
theorem t206226_ok : checkTreeNode 12 85 15 [1,4,7,0,8,10,13,6,3,0,2] [14] [] t206226 = true := by
  decide +kernel
def t196774 : CertTree := (.conflictDup 4 6 8 11)
theorem t196774_ok : checkTreeNode 12 85 14 [1,4,7,0,8,10,0,6,3,13,2] [] [] t196774 = true := by
  decide +kernel
def t196773 : CertTree := (.branch false t206226 [(3,t206227),(9,t206228)])
theorem t196773_ok : checkTreeNode 12 85 14 [1,4,7,0,8,10,13,6,3,0,2] [] [] t196773 = true := by
  dsimp only [t196773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206226_ok,t206227_ok,t206228_ok]
  decide +kernel
def t196772 : CertTree := (.dual 7 [(1,p 0x5cb5245a904c939839ca)] [])
theorem t196772_ok : checkTreeNode 12 85 14 [1,4,7,13,8,10,0,6,3,0,2] [] [] t196772 = true := by
  decide +kernel
def t196771 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t196771_ok : checkTreeNode 12 85 14 [1,4,7,0,8,10,0,6,3,0,2] [13] [] t196771 = true := by
  decide +kernel
def t176709 : CertTree := (.conflictDup 3 5 6 8)
theorem t176709_ok : checkTreeNode 12 85 13 [1,4,0,10,8,7,12,6,3,11,2] [] [] t176709 = true := by
  decide +kernel
def t176708 : CertTree := (.conflictDup 1 3 8 11)
theorem t176708_ok : checkTreeNode 12 85 13 [1,4,12,10,8,7,0,6,3,11,2] [] [] t176708 = true := by
  decide +kernel
def t176707 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176707_ok : checkTreeNode 12 85 13 [1,4,0,10,8,7,0,6,3,11,2] [12] [] t176707 = true := by
  decide +kernel
def t176706 : CertTree := (.conflictDup 3 5 6 8)
theorem t176706_ok : checkTreeNode 12 85 13 [1,4,0,8,10,7,12,6,3,11,2] [] [] t176706 = true := by
  decide +kernel
def t176705 : CertTree := (.conflictDup 1 3 8 11)
theorem t176705_ok : checkTreeNode 12 85 13 [1,4,12,8,10,7,0,6,3,11,2] [] [] t176705 = true := by
  decide +kernel
def t176704 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176704_ok : checkTreeNode 12 85 13 [1,4,0,8,10,7,0,6,3,11,2] [12] [] t176704 = true := by
  decide +kernel
def t176703 : CertTree := (.conflictDup 5 7 7 10)
theorem t176703_ok : checkTreeNode 12 85 13 [1,4,0,10,7,8,12,6,3,11,2] [] [] t176703 = true := by
  decide +kernel
def t176702 : CertTree := (.conflictDup 1 3 8 11)
theorem t176702_ok : checkTreeNode 12 85 13 [1,4,12,10,7,8,0,6,3,11,2] [] [] t176702 = true := by
  decide +kernel
def t176701 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176701_ok : checkTreeNode 12 85 13 [1,4,0,10,7,8,0,6,3,11,2] [12] [] t176701 = true := by
  decide +kernel
def t176700 : CertTree := (.conflictDup 5 7 7 11)
theorem t176700_ok : checkTreeNode 12 85 13 [1,4,0,8,7,10,12,6,3,11,2] [] [] t176700 = true := by
  decide +kernel
def t176699 : CertTree := (.conflictDup 1 3 8 11)
theorem t176699_ok : checkTreeNode 12 85 13 [1,4,12,8,7,10,0,6,3,11,2] [] [] t176699 = true := by
  decide +kernel
def t176698 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176698_ok : checkTreeNode 12 85 13 [1,4,0,8,7,10,0,6,3,11,2] [12] [] t176698 = true := by
  decide +kernel
def t176697 : CertTree := (.conflictDup 5 7 7 10)
theorem t176697_ok : checkTreeNode 12 85 13 [1,4,0,7,10,8,12,6,3,11,2] [] [] t176697 = true := by
  decide +kernel
def t176696 : CertTree := (.conflictDup 1 3 8 11)
theorem t176696_ok : checkTreeNode 12 85 13 [1,4,12,7,10,8,0,6,3,11,2] [] [] t176696 = true := by
  decide +kernel
def t176695 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176695_ok : checkTreeNode 12 85 13 [1,4,0,7,10,8,0,6,3,11,2] [12] [] t176695 = true := by
  decide +kernel
def t176694 : CertTree := (.conflictDup 5 7 7 11)
theorem t176694_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,12,6,3,11,2] [] [] t176694 = true := by
  decide +kernel
def t176693 : CertTree := (.conflictDup 1 3 8 11)
theorem t176693_ok : checkTreeNode 12 85 13 [1,4,12,7,8,10,0,6,3,11,2] [] [] t176693 = true := by
  decide +kernel
def t176692 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t176692_ok : checkTreeNode 12 85 13 [1,4,0,7,8,10,0,6,3,11,2] [12] [] t176692 = true := by
  decide +kernel
def t176691 : CertTree := (.branch false t196771 [(3,t196772),(6,t196773),(9,t196774)])
theorem t176691_ok : checkTreeNode 12 85 13 [1,4,7,0,8,10,0,6,3,0,2] [] [] t176691 = true := by
  dsimp only [t176691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196771_ok,t196772_ok,t196773_ok,t196774_ok]
  decide +kernel
def t143495 : CertTree := (.branch false t176707 [(2,t176708),(6,t176709)])
theorem t143495_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,0,6,3,11,2] [] [] t143495 = true := by
  dsimp only [t143495, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176707_ok,t176708_ok,t176709_ok]
  decide +kernel
def t143494 : CertTree := (.conflictDup 3 5 5 7)
theorem t143494_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,11,6,3,0,2] [] [] t143494 = true := by
  decide +kernel
def t143493 : CertTree := (.conflictDup 1 3 4 6)
theorem t143493_ok : checkTreeNode 12 85 12 [1,4,11,10,8,7,0,6,3,0,2] [] [] t143493 = true := by
  decide +kernel
def t143492 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143492_ok : checkTreeNode 12 85 12 [1,4,0,10,8,7,0,6,3,0,2] [11] [] t143492 = true := by
  decide +kernel
def t143491 : CertTree := (.branch false t176704 [(2,t176705),(6,t176706)])
theorem t143491_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,0,6,3,11,2] [] [] t143491 = true := by
  dsimp only [t143491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176704_ok,t176705_ok,t176706_ok]
  decide +kernel
def t143490 : CertTree := (.conflictDup 4 6 6 8)
theorem t143490_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,11,6,3,0,2] [] [] t143490 = true := by
  decide +kernel
def t143489 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t143489_ok : checkTreeNode 12 85 12 [1,4,11,8,10,7,0,6,3,0,2] [] [] t143489 = true := by
  decide +kernel
def t143488 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143488_ok : checkTreeNode 12 85 12 [1,4,0,8,10,7,0,6,3,0,2] [11] [] t143488 = true := by
  decide +kernel
def t143487 : CertTree := (.branch false t176701 [(2,t176702),(6,t176703)])
theorem t143487_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,0,6,3,11,2] [] [] t143487 = true := by
  dsimp only [t143487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176701_ok,t176702_ok,t176703_ok]
  decide +kernel
def t143486 : CertTree := (.conflictDup 3 5 6 8)
theorem t143486_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,11,6,3,0,2] [] [] t143486 = true := by
  decide +kernel
def t143485 : CertTree := (.conflictDup 1 3 4 6)
theorem t143485_ok : checkTreeNode 12 85 12 [1,4,11,10,7,8,0,6,3,0,2] [] [] t143485 = true := by
  decide +kernel
def t143484 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143484_ok : checkTreeNode 12 85 12 [1,4,0,10,7,8,0,6,3,0,2] [11] [] t143484 = true := by
  decide +kernel
def t143483 : CertTree := (.branch false t176698 [(2,t176699),(6,t176700)])
theorem t143483_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,0,6,3,11,2] [] [] t143483 = true := by
  dsimp only [t143483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176698_ok,t176699_ok,t176700_ok]
  decide +kernel
def t143482 : CertTree := (.conflictDup 4 6 6 8)
theorem t143482_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,11,6,3,0,2] [] [] t143482 = true := by
  decide +kernel
def t143481 : CertTree := (.conflictDup 1 3 3 5)
theorem t143481_ok : checkTreeNode 12 85 12 [1,4,11,8,7,10,0,6,3,0,2] [] [] t143481 = true := by
  decide +kernel
def t143480 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143480_ok : checkTreeNode 12 85 12 [1,4,0,8,7,10,0,6,3,0,2] [11] [] t143480 = true := by
  decide +kernel
def t143479 : CertTree := (.conflictDup 0 3 9 11)
theorem t143479_ok : checkTreeNode 12 85 12 [1,4,8,0,7,10,0,6,3,11,2] [] [] t143479 = true := by
  decide +kernel
def t143478 : CertTree := (.conflictDup 4 6 6 8)
theorem t143478_ok : checkTreeNode 12 85 12 [1,4,8,0,7,10,11,6,3,0,2] [] [] t143478 = true := by
  decide +kernel
def t143477 : CertTree := (.dual 10002 [(556,p 0x5cb5245a904c939839ca),(1111,p 0x2e5a922d482641cc)] [])
theorem t143477_ok : checkTreeNode 12 85 12 [1,4,8,11,7,10,0,6,3,0,2] [] [] t143477 = true := by
  decide +kernel
def t143476 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t143476_ok : checkTreeNode 12 85 12 [1,4,8,0,7,10,0,6,3,0,2] [11] [] t143476 = true := by
  decide +kernel
def t143475 : CertTree := (.branch false t176695 [(2,t176696),(6,t176697)])
theorem t143475_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,0,6,3,11,2] [] [] t143475 = true := by
  dsimp only [t143475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176695_ok,t176696_ok,t176697_ok]
  decide +kernel
def t143474 : CertTree := (.conflictDup 3 5 6 8)
theorem t143474_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,11,6,3,0,2] [] [] t143474 = true := by
  decide +kernel
def t143473 : CertTree := (.conflictDup 2 4 4 6)
theorem t143473_ok : checkTreeNode 12 85 12 [1,4,11,7,10,8,0,6,3,0,2] [] [] t143473 = true := by
  decide +kernel
def t143472 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143472_ok : checkTreeNode 12 85 12 [1,4,0,7,10,8,0,6,3,0,2] [11] [] t143472 = true := by
  decide +kernel
def t143471 : CertTree := (.branch false t176692 [(2,t176693),(6,t176694)])
theorem t143471_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,0,6,3,11,2] [] [] t143471 = true := by
  dsimp only [t143471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176692_ok,t176693_ok,t176694_ok]
  decide +kernel
def t143470 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e2c518828c2)] [])
theorem t143470_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,11,6,3,0,2] [] [] t143470 = true := by
  decide +kernel
def t143469 : CertTree := (.conflictDup 2 4 4 6)
theorem t143469_ok : checkTreeNode 12 85 12 [1,4,11,7,8,10,0,6,3,0,2] [] [] t143469 = true := by
  decide +kernel
def t143468 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t143468_ok : checkTreeNode 12 85 12 [1,4,0,7,8,10,0,6,3,0,2] [11] [] t143468 = true := by
  decide +kernel
def t143467 : CertTree := (.advance 0 3 t176691)
theorem t143467_ok : checkTreeNode 12 85 12 [1,4,7,0,8,10,0,6,3,0,2] [] [] t143467 = true := by
  dsimp only [t143467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176691_ok]
  decide +kernel
def t104332 : CertTree := (.conflictDup 4 6 8 11)
theorem t104332_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,0,6,3,10,2] [] [] t104332 = true := by
  decide +kernel
def t104331 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t104331_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,10,6,3,0,2] [] [] t104331 = true := by
  decide +kernel
def t104330 : CertTree := (.branch false t143492 [(2,t143493),(6,t143494),(9,t143495)])
theorem t104330_ok : checkTreeNode 12 85 11 [1,4,0,10,8,7,0,6,3,0,2] [] [] t104330 = true := by
  dsimp only [t104330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143492_ok,t143493_ok,t143494_ok,t143495_ok]
  decide +kernel
def t104329 : CertTree := (.conflictDup 0 3 4 6)
theorem t104329_ok : checkTreeNode 12 85 11 [1,4,10,0,8,7,0,6,3,0,2] [] [] t104329 = true := by
  decide +kernel
def t104328 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t104328_ok : checkTreeNode 12 85 11 [1,4,0,0,8,7,0,6,3,0,2] [10] [] t104328 = true := by
  decide +kernel
def t104327 : CertTree := (.dual 6 [(1,p 0x1324e61a314824418820c2)] [])
theorem t104327_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,0,6,3,10,2] [] [] t104327 = true := by
  decide +kernel
def t104326 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t104326_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,10,6,3,0,2] [] [] t104326 = true := by
  decide +kernel
def t104325 : CertTree := (.branch false t143488 [(2,t143489),(6,t143490),(9,t143491)])
theorem t104325_ok : checkTreeNode 12 85 11 [1,4,0,8,10,7,0,6,3,0,2] [] [] t104325 = true := by
  dsimp only [t104325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143488_ok,t143489_ok,t143490_ok,t143491_ok]
  decide +kernel
def t104324 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t104324_ok : checkTreeNode 12 85 11 [1,4,10,8,0,7,0,6,3,0,2] [] [] t104324 = true := by
  decide +kernel
def t104323 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t104323_ok : checkTreeNode 12 85 11 [1,4,0,8,0,7,0,6,3,0,2] [10] [] t104323 = true := by
  decide +kernel
def t104322 : CertTree := (.conflictDup 4 6 8 11)
theorem t104322_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,0,6,3,10,2] [] [] t104322 = true := by
  decide +kernel
def t104321 : CertTree := (.dual 10003 [(357,p 0x2e5a922d4816a38d2c418820c2),(1072,p 0x172d4916a40d2c418820c2),(714,p 0x5294)] [])
theorem t104321_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,10,6,3,0,2] [] [] t104321 = true := by
  decide +kernel
def t104320 : CertTree := (.branch false t143484 [(2,t143485),(6,t143486),(9,t143487)])
theorem t104320_ok : checkTreeNode 12 85 11 [1,4,0,10,7,8,0,6,3,0,2] [] [] t104320 = true := by
  dsimp only [t104320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143484_ok,t143485_ok,t143486_ok,t143487_ok]
  decide +kernel
def t104319 : CertTree := (.conflictDup 0 3 4 6)
theorem t104319_ok : checkTreeNode 12 85 11 [1,4,10,0,7,8,0,6,3,0,2] [] [] t104319 = true := by
  decide +kernel
def t104318 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t104318_ok : checkTreeNode 12 85 11 [1,4,0,0,7,8,0,6,3,0,2] [10] [] t104318 = true := by
  decide +kernel
def t104317 : CertTree := (.conflictDup 3 5 8 11)
theorem t104317_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,0,6,3,10,2] [] [] t104317 = true := by
  decide +kernel
def t104316 : CertTree := (.dual 10000 [(313,p 0xb96a48b5205a8e4c931439882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c418820c2),(313,p 0xb96a48b5205a8e44731431882c418820c2)] [])
theorem t104316_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,10,6,3,0,2] [] [] t104316 = true := by
  decide +kernel
def t104315 : CertTree := (.branch false t143480 [(2,t143481),(6,t143482),(9,t143483)])
theorem t104315_ok : checkTreeNode 12 85 11 [1,4,0,8,7,10,0,6,3,0,2] [] [] t104315 = true := by
  dsimp only [t104315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143480_ok,t143481_ok,t143482_ok,t143483_ok]
  decide +kernel
def t104314 : CertTree := (.conflictDup 0 3 3 5)
theorem t104314_ok : checkTreeNode 12 85 11 [1,4,10,8,7,0,0,6,3,0,2] [] [] t104314 = true := by
  decide +kernel
def t104313 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t104313_ok : checkTreeNode 12 85 11 [1,4,0,8,7,0,0,6,3,0,2] [10] [] t104313 = true := by
  decide +kernel
def t104312 : CertTree := (.conflictDup 1 3 9 11)
theorem t104312_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,0,6,3,10,2] [] [] t104312 = true := by
  decide +kernel
def t104311 : CertTree := (.dual 10001 [(952,p 0xb96a48b5205a8e4c931468a41852082902),(477,p 0x172d4914a40f18c5162106)] [])
theorem t104311_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,10,6,3,0,2] [] [] t104311 = true := by
  decide +kernel
def t104310 : CertTree := (.branch false t143476 [(3,t143477),(6,t143478),(9,t143479)])
theorem t104310_ok : checkTreeNode 12 85 11 [1,4,8,0,7,10,0,6,3,0,2] [] [] t104310 = true := by
  dsimp only [t104310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143476_ok,t143477_ok,t143478_ok,t143479_ok]
  decide +kernel
def t104309 : CertTree := (.dual 10002 [(1667,p 0xb96a48b52099e398a),(1666,p 0x1e318c)] [])
theorem t104309_ok : checkTreeNode 12 85 11 [1,4,8,10,7,0,0,6,3,0,2] [] [] t104309 = true := by
  decide +kernel
def t104308 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t104308_ok : checkTreeNode 12 85 11 [1,4,8,0,7,0,0,6,3,0,2] [10] [] t104308 = true := by
  decide +kernel
def t104307 : CertTree := (.dual 6 [(1,p 0x1324e61a314824418820c2)] [])
theorem t104307_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,0,6,3,10,2] [] [] t104307 = true := by
  decide +kernel
def t104306 : CertTree := (.dual 10002 [(153,p 0xb96a48b5205a8e2d462649483c618830c2),(229,p 0xb96a48b5205a8e29462241482c418820c2),(1068,p 0x2e5a922d481e314824418820c2)] [])
theorem t104306_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,10,6,3,0,2] [] [] t104306 = true := by
  decide +kernel
def t104305 : CertTree := (.branch false t143472 [(2,t143473),(6,t143474),(9,t143475)])
theorem t104305_ok : checkTreeNode 12 85 11 [1,4,0,7,10,8,0,6,3,0,2] [] [] t104305 = true := by
  dsimp only [t104305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143472_ok,t143473_ok,t143474_ok,t143475_ok]
  decide +kernel
def t104304 : CertTree := (.dual 6 [(1,p 0x2e5a922d482641cc3c62902946)] [])
theorem t104304_ok : checkTreeNode 12 85 11 [1,4,10,7,0,8,0,6,3,0,2] [] [] t104304 = true := by
  decide +kernel
def t104303 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t104303_ok : checkTreeNode 12 85 11 [1,4,0,7,0,8,0,6,3,0,2] [10] [] t104303 = true := by
  decide +kernel
def t104302 : CertTree := (.conflictDup 3 5 8 11)
theorem t104302_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,0,6,3,10,2] [] [] t104302 = true := by
  decide +kernel
def t104301 : CertTree := (.dual 10000 [(313,p 0xb96a48b5205a8e4c931439882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c518828c2),(312,p 0xb96a48b5205a8e4c831431882c418820c2),(313,p 0xb96a48b5205a8e44731431882c418820c2)] [])
theorem t104301_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,10,6,3,0,2] [] [] t104301 = true := by
  decide +kernel
def t104300 : CertTree := (.branch false t143468 [(2,t143469),(6,t143470),(9,t143471)])
theorem t104300_ok : checkTreeNode 12 85 11 [1,4,0,7,8,10,0,6,3,0,2] [] [] t104300 = true := by
  dsimp only [t104300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143468_ok,t143469_ok,t143470_ok,t143471_ok]
  decide +kernel
def t104299 : CertTree := (.conflictDup 0 3 3 5)
theorem t104299_ok : checkTreeNode 12 85 11 [1,4,10,7,8,0,0,6,3,0,2] [] [] t104299 = true := by
  decide +kernel
def t104298 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t104298_ok : checkTreeNode 12 85 11 [1,4,0,7,8,0,0,6,3,0,2] [10] [] t104298 = true := by
  decide +kernel
def t104297 : CertTree := (.conflictDup 0 3 9 11)
theorem t104297_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,0,6,3,10,2] [] [] t104297 = true := by
  decide +kernel
def t104296 : CertTree := (.dual 6 [(1,p 0x5cb5245a904c731458a41842082102)] [])
theorem t104296_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,10,6,3,0,2] [] [] t104296 = true := by
  decide +kernel
def t104295 : CertTree := (.advance 1 3 t143467)
theorem t104295_ok : checkTreeNode 12 85 11 [1,4,7,0,8,10,0,6,3,0,2] [] [] t104295 = true := by
  dsimp only [t104295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143467_ok]
  decide +kernel
def t104294 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t104294_ok : checkTreeNode 12 85 11 [1,4,7,10,8,0,0,6,3,0,2] [] [] t104294 = true := by
  decide +kernel
def t104293 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c831478c41852082902),(1,p 0x172d4916a41344731468a41842082102),(2,p 0x172d4916a41144731468841842082102),(3,p 0xb96a4913c63142908),(1,p 0x5a943c63182108)] [])
theorem t104293_ok : checkTreeNode 12 85 11 [1,4,7,0,8,0,0,6,3,0,2] [10] [] t104293 = true := by
  decide +kernel
def t66436 : CertTree := (.branch false t104328 [(2,t104329),(3,t104330),(6,t104331),(9,t104332)])
theorem t66436_ok : checkTreeNode 12 85 10 [1,4,0,0,8,7,0,6,3,0,2] [] [] t66436 = true := by
  dsimp only [t66436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104328_ok,t104329_ok,t104330_ok,t104331_ok,t104332_ok]
  decide +kernel
def t66435 : CertTree := (.branch false t104323 [(2,t104324),(4,t104325),(6,t104326),(9,t104327)])
theorem t66435_ok : checkTreeNode 12 85 10 [1,4,0,8,0,7,0,6,3,0,2] [] [] t66435 = true := by
  dsimp only [t66435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104323_ok,t104324_ok,t104325_ok,t104326_ok,t104327_ok]
  decide +kernel
def t66434 : CertTree := (.branch false t104318 [(2,t104319),(3,t104320),(6,t104321),(9,t104322)])
theorem t66434_ok : checkTreeNode 12 85 10 [1,4,0,0,7,8,0,6,3,0,2] [] [] t66434 = true := by
  dsimp only [t66434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104318_ok,t104319_ok,t104320_ok,t104321_ok,t104322_ok]
  decide +kernel
def t66433 : CertTree := (.branch false t104313 [(2,t104314),(5,t104315),(6,t104316),(9,t104317)])
theorem t66433_ok : checkTreeNode 12 85 10 [1,4,0,8,7,0,0,6,3,0,2] [] [] t66433 = true := by
  dsimp only [t66433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104313_ok,t104314_ok,t104315_ok,t104316_ok,t104317_ok]
  decide +kernel
def t66432 : CertTree := (.branch false t104308 [(3,t104309),(5,t104310),(6,t104311),(9,t104312)])
theorem t66432_ok : checkTreeNode 12 85 10 [1,4,8,0,7,0,0,6,3,0,2] [] [] t66432 = true := by
  dsimp only [t66432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104308_ok,t104309_ok,t104310_ok,t104311_ok,t104312_ok]
  decide +kernel
def t66431 : CertTree := (.branch false t104303 [(2,t104304),(4,t104305),(6,t104306),(9,t104307)])
theorem t66431_ok : checkTreeNode 12 85 10 [1,4,0,7,0,8,0,6,3,0,2] [] [] t66431 = true := by
  dsimp only [t66431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104303_ok,t104304_ok,t104305_ok,t104306_ok,t104307_ok]
  decide +kernel
def t66430 : CertTree := (.branch false t104298 [(2,t104299),(5,t104300),(6,t104301),(9,t104302)])
theorem t66430_ok : checkTreeNode 12 85 10 [1,4,0,7,8,0,0,6,3,0,2] [] [] t66430 = true := by
  dsimp only [t66430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104298_ok,t104299_ok,t104300_ok,t104301_ok,t104302_ok]
  decide +kernel
def t66429 : CertTree := (.branch false t104293 [(3,t104294),(5,t104295),(6,t104296),(9,t104297)])
theorem t66429_ok : checkTreeNode 12 85 10 [1,4,7,0,8,0,0,6,3,0,2] [] [] t66429 = true := by
  dsimp only [t66429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104293_ok,t104294_ok,t104295_ok,t104296_ok,t104297_ok]
  decide +kernel
def t35669 : CertTree := (.dual 8 [(1,p 0x2641cc34d24318818c2),(1,p 0x2239cc34d24318818c2)] [])
theorem t35669_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,6,3,8,2] [] [] t35669 = true := by
  decide +kernel
def t35668 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t35668_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,8,6,3,0,2] [] [] t35668 = true := by
  decide +kernel
def t35667 : CertTree := (.advance 7 9 t66436)
theorem t35667_ok : checkTreeNode 12 85 9 [1,4,0,0,8,7,0,6,3,0,2] [] [] t35667 = true := by
  dsimp only [t35667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66436_ok]
  decide +kernel
def t35666 : CertTree := (.advance 7 9 t66435)
theorem t35666_ok : checkTreeNode 12 85 9 [1,4,0,8,0,7,0,6,3,0,2] [] [] t35666 = true := by
  dsimp only [t35666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66435_ok]
  decide +kernel
def t35665 : CertTree := (.dual 10002 [(833,p 0x172d4916a41324e61e68a41842082102),(834,p 0x172d4916a41320e61a58841842082102),(2500,p 0x294a)] [])
theorem t35665_ok : checkTreeNode 12 85 9 [1,4,8,0,0,7,0,6,3,0,2] [] [] t35665 = true := by
  decide +kernel
def t35664 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t35664_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,6,3,0,2] [8] [] t35664 = true := by
  decide +kernel
def t35663 : CertTree := (.dual 2 [(1,p 0x1134631458e18c4)] [])
theorem t35663_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,6,3,8,2] [] [] t35663 = true := by
  decide +kernel
def t35662 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48b52078e628b1c318818c2)] [])
theorem t35662_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,8,6,3,0,2] [] [] t35662 = true := by
  decide +kernel
def t35661 : CertTree := (.advance 7 9 t66434)
theorem t35661_ok : checkTreeNode 12 85 9 [1,4,0,0,7,8,0,6,3,0,2] [] [] t35661 = true := by
  dsimp only [t35661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66434_ok]
  decide +kernel
def t35660 : CertTree := (.advance 7 9 t66433)
theorem t35660_ok : checkTreeNode 12 85 9 [1,4,0,8,7,0,0,6,3,0,2] [] [] t35660 = true := by
  dsimp only [t35660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66433_ok]
  decide +kernel
def t35659 : CertTree := (.advance 7 9 t66432)
theorem t35659_ok : checkTreeNode 12 85 9 [1,4,8,0,7,0,0,6,3,0,2] [] [] t35659 = true := by
  dsimp only [t35659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66432_ok]
  decide +kernel
def t35658 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t35658_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,6,3,0,2] [8] [] t35658 = true := by
  decide +kernel
def t35657 : CertTree := (.dual 10002 [(1667,p 0x2689a314824418820c2),(1666,p 0x79a294a),(1667,p 0x294a)] [])
theorem t35657_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,6,3,8,2] [] [] t35657 = true := by
  decide +kernel
def t35656 : CertTree := (.dual 16 [(1,p 0x172d4916a40b51c9a239482c518828c2),(1,p 0x172d4916a40b51c99e31482c418820c2)] [])
theorem t35656_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,8,6,3,0,2] [] [] t35656 = true := by
  decide +kernel
def t35655 : CertTree := (.advance 7 9 t66431)
theorem t35655_ok : checkTreeNode 12 85 9 [1,4,0,7,0,8,0,6,3,0,2] [] [] t35655 = true := by
  dsimp only [t35655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66431_ok]
  decide +kernel
def t35654 : CertTree := (.advance 7 9 t66430)
theorem t35654_ok : checkTreeNode 12 85 9 [1,4,0,7,8,0,0,6,3,0,2] [] [] t35654 = true := by
  dsimp only [t35654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66430_ok]
  decide +kernel
def t35653 : CertTree := (.dual 9998 [(222,p 0x172d4916a4174d11ca40c51852882942),(111,p 0x5cb5245a904d13c72902946),(889,p 0x5cb5245a904d13c62902946),(111,p 0x5cb52452904cf3c62902946),(389,p 0x172d491e7962948),(111,p 0x294a1e318c),(223,p 0x318c)] [])
theorem t35653_ok : checkTreeNode 12 85 9 [1,4,8,7,0,0,0,6,3,0,2] [] [] t35653 = true := by
  decide +kernel
def t35652 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t35652_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,0,6,3,0,2] [8] [] t35652 = true := by
  decide +kernel
def t35651 : CertTree := (.conflictDup 1 3 8 10)
theorem t35651_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,0,6,3,8,2] [] [] t35651 = true := by
  decide +kernel
def t35650 : CertTree := (.dual 9998 [(588,p 0x172d4916a40a51c9a268a41852082902),(588,p 0xb96a48b52099e58a41842082102),(1177,p 0xb5286962108),(588,p 0x1a294a)] [])
theorem t35650_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,8,6,3,0,2] [] [] t35650 = true := by
  decide +kernel
def t35649 : CertTree := (.dual 10002 [(833,p 0x172d4916a41324e61e68a41842082102),(834,p 0x172d4916a41320e61a58841842082102),(2500,p 0x294a)] [])
theorem t35649_ok : checkTreeNode 12 85 9 [1,4,7,0,0,8,0,6,3,0,2] [] [] t35649 = true := by
  decide +kernel
def t35648 : CertTree := (.advance 7 9 t66429)
theorem t35648_ok : checkTreeNode 12 85 9 [1,4,7,0,8,0,0,6,3,0,2] [] [] t35648 = true := by
  dsimp only [t35648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66429_ok]
  decide +kernel
def t35647 : CertTree := (.dual 10000 [(64,p 0x172d4916a41344f18a40c51852882942),(1019,p 0x5cb5245a904d13c62902946),(63,p 0x2e5a924d13c62902946),(128,p 0x172d492289e2948),(382,p 0x172d492279a2948),(382,p 0xb52879a314a),(64,p 0xa52879a314a),(382,p 0xa52879a294a)] [])
theorem t35647_ok : checkTreeNode 12 85 9 [1,4,7,8,0,0,0,6,3,0,2] [] [] t35647 = true := by
  decide +kernel
def t35646 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a278c41852082902),(1,p 0x2e5a922d482689e68a41842082102),(2,p 0x2e5a922d482289e68841842082102),(3,p 0x172d492279a2908),(1,p 0x2d4a1e6962108)] [])
theorem t35646_ok : checkTreeNode 12 85 9 [1,4,7,0,0,0,0,6,3,0,2] [8] [] t35646 = true := by
  decide +kernel
def t18002 : CertTree := (.conflictDup 7 9 9 11)
theorem t18002_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,6,3,7,2] [] [] t18002 = true := by
  decide +kernel
def t18001 : CertTree := (.dual 10000 [(833,p 0x2e5a922d4816a39344d2c518828c2),(417,p 0x2e5a922d4816a39344d24418820c2)] [])
theorem t18001_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,7,6,3,0,2] [] [] t18001 = true := by
  decide +kernel
def t18000 : CertTree := (.branch false t35664 [(2,t35665),(3,t35666),(4,t35667),(6,t35668),(9,t35669)])
theorem t18000_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,0,6,3,0,2] [] [] t18000 = true := by
  dsimp only [t18000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35664_ok,t35665_ok,t35666_ok,t35667_ok,t35668_ok,t35669_ok]
  decide +kernel
def t17999 : CertTree := (.branch false t35658 [(2,t35659),(3,t35660),(5,t35661),(6,t35662),(9,t35663)])
theorem t17999_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,0,6,3,0,2] [] [] t17999 = true := by
  dsimp only [t17999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35658_ok,t35659_ok,t35660_ok,t35661_ok,t35662_ok,t35663_ok]
  decide +kernel
def t17998 : CertTree := (.branch false t35652 [(2,t35653),(4,t35654),(5,t35655),(6,t35656),(9,t35657)])
theorem t17998_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,0,6,3,0,2] [] [] t17998 = true := by
  dsimp only [t17998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35652_ok,t35653_ok,t35654_ok,t35655_ok,t35656_ok,t35657_ok]
  decide +kernel
def t17997 : CertTree := (.branch false t35646 [(3,t35647),(4,t35648),(5,t35649),(6,t35650),(9,t35651)])
theorem t17997_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,0,6,3,0,2] [] [] t17997 = true := by
  dsimp only [t17997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35646_ok,t35647_ok,t35648_ok,t35649_ok,t35650_ok,t35651_ok]
  decide +kernel
def t17996 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t17996_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,6,3,0,2] [7] [] t17996 = true := by
  decide +kernel
def t8605 : CertTree := (.dual 10000 [(3333,p 0x2e89e6962108),(6667,p 0x89e6962108)] [])
theorem t8605_ok : checkTreeNode 12 85 7 [1,6,4,0,0,0,0,0,0,3,2] [] [] t8605 = true := by
  decide +kernel
def t8604 : CertTree := (.dual 48 [(2,p 0x5d75d344f1883162882),(1,p 0x5d74d13cd1483122082),(2,p 0x5d74513cd1083122082),(3,p 0x174513cd14840e1882),(1,p 0x44f34b10840a1082)] [])
theorem t8604_ok : checkTreeNode 12 85 7 [1,0,4,0,0,0,0,0,0,3,2] [6] [] t8604 = true := by
  decide +kernel
def t8423 : CertTree := (.dual 1 [(1,p 0x2279a59218c6)] [])
theorem t8423_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,0,3,6,2] [] [] t8423 = true := by
  decide +kernel
def t8422 : CertTree := (.branch false t17996 [(2,t17997),(3,t17998),(4,t17999),(5,t18000),(6,t18001),(9,t18002)])
theorem t8422_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,6,3,0,2] [] [] t8422 = true := by
  dsimp only [t8422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17996_ok,t17997_ok,t17998_ok,t17999_ok,t18000_ok,t18001_ok,t18002_ok]
  decide +kernel
end Pure12L85
