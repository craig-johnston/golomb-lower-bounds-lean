import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201488 : CertTree := (.conflictDup 2 4 8 11)
theorem t201488_ok : checkTreeNode 12 85 14 [2,4,12,11,8,1,0,5,13,7,3] [] [] t201488 = true := by
  decide +kernel
def t201487 : CertTree := (.conflictDup 0 3 6 8)
theorem t201487_ok : checkTreeNode 12 85 14 [2,4,12,11,8,1,13,5,0,7,3] [] [] t201487 = true := by
  decide +kernel
def t201486 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201486_ok : checkTreeNode 12 85 14 [2,4,12,11,8,1,0,5,0,7,3] [13] [] t201486 = true := by
  decide +kernel
def t201485 : CertTree := (.conflictDup 2 4 8 11)
theorem t201485_ok : checkTreeNode 12 85 14 [2,4,11,12,8,1,0,5,13,7,3] [] [] t201485 = true := by
  decide +kernel
def t201484 : CertTree := (.conflictDup 1 4 4 8)
theorem t201484_ok : checkTreeNode 12 85 14 [2,4,11,12,8,1,13,5,0,7,3] [] [] t201484 = true := by
  decide +kernel
def t201483 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t201483_ok : checkTreeNode 12 85 14 [2,4,11,12,8,1,0,5,0,7,3] [13] [] t201483 = true := by
  decide +kernel
def t186310 : CertTree := (.conflictDup 4 7 8 11)
theorem t186310_ok : checkTreeNode 12 85 13 [2,4,0,0,8,1,12,5,11,7,3] [] [] t186310 = true := by
  decide +kernel
def t186309 : CertTree := (.conflictDup 3 6 8 11)
theorem t186309_ok : checkTreeNode 12 85 13 [2,4,0,12,8,1,0,5,11,7,3] [] [] t186309 = true := by
  decide +kernel
def t186308 : CertTree := (.conflictDup 0 3 8 10)
theorem t186308_ok : checkTreeNode 12 85 13 [2,4,12,0,8,1,0,5,11,7,3] [] [] t186308 = true := by
  decide +kernel
def t186307 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t186307_ok : checkTreeNode 12 85 13 [2,4,0,0,8,1,0,5,11,7,3] [12] [] t186307 = true := by
  decide +kernel
def t186306 : CertTree := (.conflictDup 3 5 8 10)
theorem t186306_ok : checkTreeNode 12 85 13 [2,4,0,11,8,1,0,5,12,7,3] [] [] t186306 = true := by
  decide +kernel
def t186305 : CertTree := (.dual 10005 [(667,p 0x172d2816938b4985a4a3c618830c2),(1333,p 0x18c6)] [])
theorem t186305_ok : checkTreeNode 12 85 13 [2,4,0,11,8,1,12,5,0,7,3] [] [] t186305 = true := by
  decide +kernel
def t186304 : CertTree := (.branch false t201486 [(6,t201487),(8,t201488)])
theorem t186304_ok : checkTreeNode 12 85 13 [2,4,12,11,8,1,0,5,0,7,3] [] [] t186304 = true := by
  dsimp only [t186304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201486_ok,t201487_ok,t201488_ok]
  decide +kernel
def t186303 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t186303_ok : checkTreeNode 12 85 13 [2,4,0,11,8,1,0,5,0,7,3] [12] [] t186303 = true := by
  decide +kernel
def t186302 : CertTree := (.conflictDup 0 3 7 9)
theorem t186302_ok : checkTreeNode 12 85 13 [2,4,11,0,8,1,0,5,12,7,3] [] [] t186302 = true := by
  decide +kernel
def t186301 : CertTree := (.conflictDup 0 3 6 8)
theorem t186301_ok : checkTreeNode 12 85 13 [2,4,11,0,8,1,12,5,0,7,3] [] [] t186301 = true := by
  decide +kernel
def t186300 : CertTree := (.branch false t201483 [(6,t201484),(8,t201485)])
theorem t186300_ok : checkTreeNode 12 85 13 [2,4,11,12,8,1,0,5,0,7,3] [] [] t186300 = true := by
  dsimp only [t186300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201483_ok,t201484_ok,t201485_ok]
  decide +kernel
def t186299 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186299_ok : checkTreeNode 12 85 13 [2,4,11,0,8,1,0,5,0,7,3] [12] [] t186299 = true := by
  decide +kernel
def t157444 : CertTree := (.branch false t186307 [(2,t186308),(3,t186309),(6,t186310)])
theorem t157444_ok : checkTreeNode 12 85 12 [2,4,0,0,8,1,0,5,11,7,3] [] [] t157444 = true := by
  dsimp only [t157444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186307_ok,t186308_ok,t186309_ok,t186310_ok]
  decide +kernel
def t157443 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(1,p 0xb92940b1c318818c2),(3,p 0x94a448e18c4)] [])
theorem t157443_ok : checkTreeNode 12 85 12 [2,4,0,0,8,1,11,5,0,7,3] [] [] t157443 = true := by
  decide +kernel
def t157442 : CertTree := (.branch false t186303 [(2,t186304),(6,t186305),(8,t186306)])
theorem t157442_ok : checkTreeNode 12 85 12 [2,4,0,11,8,1,0,5,0,7,3] [] [] t157442 = true := by
  dsimp only [t157442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186303_ok,t186304_ok,t186305_ok,t186306_ok]
  decide +kernel
def t157441 : CertTree := (.branch false t186299 [(3,t186300),(6,t186301),(8,t186302)])
theorem t157441_ok : checkTreeNode 12 85 12 [2,4,11,0,8,1,0,5,0,7,3] [] [] t157441 = true := by
  dsimp only [t157441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186299_ok,t186300_ok,t186301_ok,t186302_ok]
  decide +kernel
def t157440 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157440_ok : checkTreeNode 12 85 12 [2,4,0,0,8,1,0,5,0,7,3] [11] [] t157440 = true := by
  decide +kernel
def t157439 : CertTree := (.conflictDup 4 7 8 11)
theorem t157439_ok : checkTreeNode 12 85 12 [2,4,0,0,8,1,11,5,7,10,3] [] [] t157439 = true := by
  decide +kernel
def t157438 : CertTree := (.conflictDup 3 6 8 11)
theorem t157438_ok : checkTreeNode 12 85 12 [2,4,0,11,8,1,0,5,7,10,3] [] [] t157438 = true := by
  decide +kernel
def t157437 : CertTree := (.conflictDup 0 3 8 10)
theorem t157437_ok : checkTreeNode 12 85 12 [2,4,11,0,8,1,0,5,7,10,3] [] [] t157437 = true := by
  decide +kernel
def t157436 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157436_ok : checkTreeNode 12 85 12 [2,4,0,0,8,1,0,5,7,10,3] [11] [] t157436 = true := by
  decide +kernel
def t157435 : CertTree := (.conflictDup 5 7 9 11)
theorem t157435_ok : checkTreeNode 12 85 12 [2,4,0,0,7,1,11,5,10,9,3] [] [] t157435 = true := by
  decide +kernel
def t157434 : CertTree := (.conflictDup 3 6 8 10)
theorem t157434_ok : checkTreeNode 12 85 12 [2,4,0,11,7,1,0,5,10,9,3] [] [] t157434 = true := by
  decide +kernel
def t157433 : CertTree := (.conflictDup 1 3 7 9)
theorem t157433_ok : checkTreeNode 12 85 12 [2,4,11,0,7,1,0,5,10,9,3] [] [] t157433 = true := by
  decide +kernel
def t157432 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157432_ok : checkTreeNode 12 85 12 [2,4,0,0,7,1,0,5,10,9,3] [11] [] t157432 = true := by
  decide +kernel
def t157431 : CertTree := (.conflictDup 0 3 7 9)
theorem t157431_ok : checkTreeNode 12 85 12 [2,4,10,0,7,1,0,5,11,9,3] [] [] t157431 = true := by
  decide +kernel
def t157430 : CertTree := (.conflictDup 5 7 9 11)
theorem t157430_ok : checkTreeNode 12 85 12 [2,4,10,0,7,1,11,5,0,9,3] [] [] t157430 = true := by
  decide +kernel
def t157429 : CertTree := (.dual 10 [(1,p 0x5cb4a0990730839439c8),(2,p 0x94a439ce),(1,p 0x4a52)] [])
theorem t157429_ok : checkTreeNode 12 85 12 [2,4,10,11,7,1,0,5,0,9,3] [] [] t157429 = true := by
  decide +kernel
def t157428 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t157428_ok : checkTreeNode 12 85 12 [2,4,10,0,7,1,0,5,0,9,3] [11] [] t157428 = true := by
  decide +kernel
def t117516 : CertTree := (.branch false t157440 [(2,t157441),(3,t157442),(6,t157443),(8,t157444)])
theorem t117516_ok : checkTreeNode 12 85 11 [2,4,0,0,8,1,0,5,0,7,3] [] [] t117516 = true := by
  dsimp only [t117516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157440_ok,t157441_ok,t157442_ok,t157443_ok,t157444_ok]
  decide +kernel
def t117515 : CertTree := (.branch false t157436 [(2,t157437),(3,t157438),(6,t157439)])
theorem t117515_ok : checkTreeNode 12 85 11 [2,4,0,0,8,1,0,5,7,10,3] [] [] t117515 = true := by
  dsimp only [t117515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157436_ok,t157437_ok,t157438_ok,t157439_ok]
  decide +kernel
def t117514 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t117514_ok : checkTreeNode 12 85 11 [2,4,0,0,8,1,10,5,7,0,3] [] [] t117514 = true := by
  decide +kernel
def t117513 : CertTree := (.dual 8 [(1,p 0x5cb5245a904c939841ca34418820c2)] [])
theorem t117513_ok : checkTreeNode 12 85 11 [2,4,0,10,8,1,0,5,7,0,3] [] [] t117513 = true := by
  decide +kernel
def t117512 : CertTree := (.dual 8 [(1,p 0xb96a48b520992730839468c41842082102)] [])
theorem t117512_ok : checkTreeNode 12 85 11 [2,4,10,0,8,1,0,5,7,0,3] [] [] t117512 = true := by
  decide +kernel
def t117511 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t117511_ok : checkTreeNode 12 85 11 [2,4,0,0,8,1,0,5,7,0,3] [10] [] t117511 = true := by
  decide +kernel
def t117510 : CertTree := (.branch false t157432 [(2,t157433),(3,t157434),(6,t157435)])
theorem t117510_ok : checkTreeNode 12 85 11 [2,4,0,0,7,1,0,5,10,9,3] [] [] t117510 = true := by
  dsimp only [t117510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157432_ok,t157433_ok,t157434_ok,t157435_ok]
  decide +kernel
def t117509 : CertTree := (.dual 10006 [(139,p 0x5cb4a05a4e2d2616929134618830c2),(417,p 0x5cb4a05a4e252612929134618830c2),(1111,p 0xa92940b1c318818c2)] [])
theorem t117509_ok : checkTreeNode 12 85 11 [2,4,0,0,7,1,10,5,0,9,3] [] [] t117509 = true := by
  decide +kernel
def t117508 : CertTree := (.dual 9999 [(417,p 0x5cb4a0b96730939441c834618830c2),(416,p 0x5cb4a0992730839439c834618830c2),(1250,p 0x4a52)] [])
theorem t117508_ok : checkTreeNode 12 85 11 [2,4,0,10,7,1,0,5,0,9,3] [] [] t117508 = true := by
  decide +kernel
def t117507 : CertTree := (.branch false t157428 [(3,t157429),(6,t157430),(8,t157431)])
theorem t117507_ok : checkTreeNode 12 85 11 [2,4,10,0,7,1,0,5,0,9,3] [] [] t117507 = true := by
  dsimp only [t117507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157428_ok,t157429_ok,t157430_ok,t157431_ok]
  decide +kernel
def t117506 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t117506_ok : checkTreeNode 12 85 11 [2,4,0,0,7,1,0,5,0,9,3] [10] [] t117506 = true := by
  decide +kernel
def t117505 : CertTree := (.conflictDup 5 7 9 11)
theorem t117505_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,10,5,9,8,3] [] [] t117505 = true := by
  decide +kernel
def t117504 : CertTree := (.conflictDup 4 6 9 11)
theorem t117504_ok : checkTreeNode 12 85 11 [2,4,0,7,10,1,0,5,9,8,3] [] [] t117504 = true := by
  decide +kernel
def t117503 : CertTree := (.conflictDup 2 4 8 10)
theorem t117503_ok : checkTreeNode 12 85 11 [2,4,10,7,0,1,0,5,9,8,3] [] [] t117503 = true := by
  decide +kernel
def t117502 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t117502_ok : checkTreeNode 12 85 11 [2,4,0,7,0,1,0,5,9,8,3] [10] [] t117502 = true := by
  decide +kernel
def t78646 : CertTree := (.advance 9 11 t117516)
theorem t78646_ok : checkTreeNode 12 85 10 [2,4,0,0,8,1,0,5,0,7,3] [] [] t78646 = true := by
  dsimp only [t78646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117516_ok]
  decide +kernel
def t78645 : CertTree := (.dual 4 [(1,p 0x1120e61a314824318818c2)] [])
theorem t78645_ok : checkTreeNode 12 85 10 [2,4,0,8,0,1,0,5,9,7,3] [] [] t78645 = true := by
  decide +kernel
def t78644 : CertTree := (.conflictDup 5 7 9 11)
theorem t78644_ok : checkTreeNode 12 85 10 [2,4,0,8,0,1,9,5,0,7,3] [] [] t78644 = true := by
  decide +kernel
def t78643 : CertTree := (.conflictDup 4 6 9 11)
theorem t78643_ok : checkTreeNode 12 85 10 [2,4,0,8,9,1,0,5,0,7,3] [] [] t78643 = true := by
  decide +kernel
def t78642 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78642_ok : checkTreeNode 12 85 10 [2,4,9,8,0,1,0,5,0,7,3] [] [] t78642 = true := by
  decide +kernel
def t78641 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78641_ok : checkTreeNode 12 85 10 [2,4,0,8,0,1,0,5,0,7,3] [9] [] t78641 = true := by
  decide +kernel
def t78640 : CertTree := (.conflictDup 0 3 7 9)
theorem t78640_ok : checkTreeNode 12 85 10 [2,4,8,0,0,1,0,5,9,7,3] [] [] t78640 = true := by
  decide +kernel
def t78639 : CertTree := (.conflictDup 5 7 9 11)
theorem t78639_ok : checkTreeNode 12 85 10 [2,4,8,0,0,1,9,5,0,7,3] [] [] t78639 = true := by
  decide +kernel
def t78638 : CertTree := (.conflictDup 4 6 9 11)
theorem t78638_ok : checkTreeNode 12 85 10 [2,4,8,0,9,1,0,5,0,7,3] [] [] t78638 = true := by
  decide +kernel
def t78637 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78637_ok : checkTreeNode 12 85 10 [2,4,8,9,0,1,0,5,0,7,3] [] [] t78637 = true := by
  decide +kernel
def t78636 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t78636_ok : checkTreeNode 12 85 10 [2,4,8,0,0,1,0,5,0,7,3] [9] [] t78636 = true := by
  decide +kernel
def t78635 : CertTree := (.branch false t117511 [(2,t117512),(3,t117513),(6,t117514),(9,t117515)])
theorem t78635_ok : checkTreeNode 12 85 10 [2,4,0,0,8,1,0,5,7,0,3] [] [] t78635 = true := by
  dsimp only [t78635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117511_ok,t117512_ok,t117513_ok,t117514_ok,t117515_ok]
  decide +kernel
def t78634 : CertTree := (.branch false t117506 [(2,t117507),(3,t117508),(6,t117509),(8,t117510)])
theorem t78634_ok : checkTreeNode 12 85 10 [2,4,0,0,7,1,0,5,0,9,3] [] [] t78634 = true := by
  dsimp only [t78634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117506_ok,t117507_ok,t117508_ok,t117509_ok,t117510_ok]
  decide +kernel
def t78633 : CertTree := (.dual 10003 [(370,p 0x172d4916a4172ce612729134618830c2),(371,p 0x172d4916a41528e612728f34618830c2),(1111,p 0xa52818c6)] [])
theorem t78633_ok : checkTreeNode 12 85 10 [2,4,0,0,7,1,0,5,9,0,3] [] [] t78633 = true := by
  decide +kernel
def t78632 : CertTree := (.dual 9998 [(294,p 0x175cb4a05a4e29261492913c618830c2),(294,p 0x175cb4a0524e252612928f34618830c2),(588,p 0x2eb92940d1c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t78632_ok : checkTreeNode 12 85 10 [2,4,0,0,7,1,9,5,0,0,3] [] [] t78632 = true := by
  decide +kernel
def t78631 : CertTree := (.dual 9997 [(833,p 0x175cb4a0992730939441c834618830c2),(2500,p 0x2a4a52)] [])
theorem t78631_ok : checkTreeNode 12 85 10 [2,4,0,9,7,1,0,5,0,0,3] [] [] t78631 = true := by
  decide +kernel
def t78630 : CertTree := (.dual 10003 [(370,p 0x175cb4a0b96730939488c41862083102),(371,p 0x175cb4a0a94730939478c41862083102),(1111,p 0x2a4a52)] [])
theorem t78630_ok : checkTreeNode 12 85 10 [2,4,9,0,7,1,0,5,0,0,3] [] [] t78630 = true := by
  decide +kernel
def t78629 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t78629_ok : checkTreeNode 12 85 10 [2,4,0,0,7,1,0,5,0,0,3] [9] [] t78629 = true := by
  decide +kernel
def t78628 : CertTree := (.branch false t117502 [(2,t117503),(4,t117504),(6,t117505)])
theorem t78628_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,5,9,8,3] [] [] t78628 = true := by
  dsimp only [t78628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117502_ok,t117503_ok,t117504_ok,t117505_ok]
  decide +kernel
def t78627 : CertTree := (.dual 10001 [(278,p 0x5cb4a05a4e2d262241483c618830c2),(833,p 0x5cb4a04a4e252622394824418820c2),(1389,p 0x18c6)] [])
theorem t78627_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,9,5,0,8,3] [] [] t78627 = true := by
  decide +kernel
def t78626 : CertTree := (.dual 9997 [(833,p 0x5cb4a0b92730839441c834618830c2),(1667,p 0x4a52)] [])
theorem t78626_ok : checkTreeNode 12 85 10 [2,4,0,7,9,1,0,5,0,8,3] [] [] t78626 = true := by
  decide +kernel
def t78625 : CertTree := (.dual 5 [(1,p 0xb94941120e61e3148)] [])
theorem t78625_ok : checkTreeNode 12 85 10 [2,4,9,7,0,1,0,5,0,8,3] [] [] t78625 = true := by
  decide +kernel
def t78624 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t78624_ok : checkTreeNode 12 85 10 [2,4,0,7,0,1,0,5,0,8,3] [9] [] t78624 = true := by
  decide +kernel
def t42797 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42797_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,5,8,7,3] [] [] t42797 = true := by
  decide +kernel
def t42796 : CertTree := (.dual 40 [(1,p 0xb96940b49c5a4c4d13c618830c2),(3,p 0xb96940949c4a4c44d24418820c2),(3,p 0x4a523491c318818c2)] [])
theorem t42796_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,8,5,0,7,3] [] [] t42796 = true := by
  decide +kernel
def t42795 : CertTree := (.advance 4 6 t78646)
theorem t42795_ok : checkTreeNode 12 85 9 [2,4,0,0,8,1,0,5,0,7,3] [] [] t42795 = true := by
  dsimp only [t42795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78646_ok]
  decide +kernel
def t42794 : CertTree := (.branch false t78641 [(2,t78642),(4,t78643),(6,t78644),(8,t78645)])
theorem t42794_ok : checkTreeNode 12 85 9 [2,4,0,8,0,1,0,5,0,7,3] [] [] t42794 = true := by
  dsimp only [t42794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78641_ok,t78642_ok,t78643_ok,t78644_ok,t78645_ok]
  decide +kernel
def t42793 : CertTree := (.branch false t78636 [(3,t78637),(4,t78638),(6,t78639),(8,t78640)])
theorem t42793_ok : checkTreeNode 12 85 9 [2,4,8,0,0,1,0,5,0,7,3] [] [] t42793 = true := by
  dsimp only [t42793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78636_ok,t78637_ok,t78638_ok,t78639_ok,t78640_ok]
  decide +kernel
def t42792 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t42792_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,5,0,7,3] [8] [] t42792 = true := by
  decide +kernel
def t42791 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t42791_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,5,7,8,3] [] [] t42791 = true := by
  decide +kernel
def t42790 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t42790_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,8,5,7,0,3] [] [] t42790 = true := by
  decide +kernel
def t42789 : CertTree := (.advance 4 6 t78635)
theorem t42789_ok : checkTreeNode 12 85 9 [2,4,0,0,8,1,0,5,7,0,3] [] [] t42789 = true := by
  dsimp only [t42789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78635_ok]
  decide +kernel
def t42788 : CertTree := (.dual 10002 [(294,p 0x172d4916a4172ce626414834618830c2),(882,p 0x172d4916a41120e61e314824418820c2),(295,p 0x172d4916a41120e61a314824318818c2)] [])
theorem t42788_ok : checkTreeNode 12 85 9 [2,4,0,8,0,1,0,5,7,0,3] [] [] t42788 = true := by
  decide +kernel
def t42787 : CertTree := (.conflictDup 1 3 7 9)
theorem t42787_ok : checkTreeNode 12 85 9 [2,4,8,0,0,1,0,5,7,0,3] [] [] t42787 = true := by
  decide +kernel
def t42786 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t42786_ok : checkTreeNode 12 85 9 [2,4,0,0,0,1,0,5,7,0,3] [8] [] t42786 = true := by
  decide +kernel
def t42785 : CertTree := (.branch false t78629 [(2,t78630),(3,t78631),(6,t78632),(8,t78633),(9,t78634)])
theorem t42785_ok : checkTreeNode 12 85 9 [2,4,0,0,7,1,0,5,0,0,3] [] [] t42785 = true := by
  dsimp only [t42785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78629_ok,t78630_ok,t78631_ok,t78632_ok,t78633_ok,t78634_ok]
  decide +kernel
def t42784 : CertTree := (.branch false t78624 [(2,t78625),(4,t78626),(6,t78627),(8,t78628)])
theorem t42784_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,0,5,0,8,3] [] [] t42784 = true := by
  dsimp only [t42784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78624_ok,t78625_ok,t78626_ok,t78627_ok,t78628_ok]
  decide +kernel
def t42783 : CertTree := (.dual 9996 [(333,p 0x172d4916a4172ce626414834618830c2),(1000,p 0x172d4916a41120e61e314824418820c2)] [])
theorem t42783_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,0,5,8,0,3] [] [] t42783 = true := by
  decide +kernel
def t42782 : CertTree := (.dual 10003 [(233,p 0x175cb4a05a4e2d262641483c618830c2),(697,p 0x175cb4a04a4e252622394824418820c2),(698,p 0x174c94a0314a24318818c2),(2093,p 0x5294)] [])
theorem t42782_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,8,5,0,0,3] [] [] t42782 = true := by
  decide +kernel
def t42781 : CertTree := (.dual 10000 [(521,p 0x175cb4a0b96730939441c834618830c2),(312,p 0x175cb4a0890730839439c834618830c2),(1355,p 0x2a4a52)] [])
theorem t42781_ok : checkTreeNode 12 85 9 [2,4,0,7,8,1,0,5,0,0,3] [] [] t42781 = true := by
  decide +kernel
def t42780 : CertTree := (.dual 10002 [(1429,p 0x2eb96941120e61e3148),(714,p 0x2e992941120e61a3148)] [])
theorem t42780_ok : checkTreeNode 12 85 9 [2,4,8,7,0,1,0,5,0,0,3] [] [] t42780 = true := by
  decide +kernel
def t42779 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t42779_ok : checkTreeNode 12 85 9 [2,4,0,7,0,1,0,5,0,0,3] [8] [] t42779 = true := by
  decide +kernel
def t42778 : CertTree := (.conflictDup 1 3 9 11)
theorem t42778_ok : checkTreeNode 12 85 9 [2,4,7,0,0,1,0,5,0,8,3] [] [] t42778 = true := by
  decide +kernel
def t42777 : CertTree := (.conflictDup 0 3 7 9)
theorem t42777_ok : checkTreeNode 12 85 9 [2,4,7,0,0,1,0,5,8,0,3] [] [] t42777 = true := by
  decide +kernel
def t42776 : CertTree := (.conflictDup 0 3 6 8)
theorem t42776_ok : checkTreeNode 12 85 9 [2,4,7,0,0,1,8,5,0,0,3] [] [] t42776 = true := by
  decide +kernel
def t42775 : CertTree := (.dual 9999 [(769,p 0x175cb4a0992730939478c41862083102),(2308,p 0x5c94a439ce),(769,p 0x2a4a52)] [])
theorem t42775_ok : checkTreeNode 12 85 9 [2,4,7,0,8,1,0,5,0,0,3] [] [] t42775 = true := by
  decide +kernel
def t42774 : CertTree := (.dual 10002 [(1429,p 0x2eb96941120e61e3148),(714,p 0x2e992941120e61a3148)] [])
theorem t42774_ok : checkTreeNode 12 85 9 [2,4,7,8,0,1,0,5,0,0,3] [] [] t42774 = true := by
  decide +kernel
def t42773 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t42773_ok : checkTreeNode 12 85 9 [2,4,7,0,0,1,0,5,0,0,3] [8] [] t42773 = true := by
  decide +kernel
def t21443 : CertTree := (.branch false t42792 [(2,t42793),(3,t42794),(4,t42795),(6,t42796),(8,t42797)])
theorem t21443_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,5,0,7,3] [] [] t21443 = true := by
  dsimp only [t21443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42792_ok,t42793_ok,t42794_ok,t42795_ok,t42796_ok,t42797_ok]
  decide +kernel
def t21442 : CertTree := (.branch false t42786 [(2,t42787),(3,t42788),(4,t42789),(6,t42790),(9,t42791)])
theorem t21442_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,5,7,0,3] [] [] t21442 = true := by
  dsimp only [t21442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42786_ok,t42787_ok,t42788_ok,t42789_ok,t42790_ok,t42791_ok]
  decide +kernel
def t21441 : CertTree := (.dual 9998 [(526,p 0x2eb96940b49c5a4c45134618828c2),(263,p 0x2eb96940949c4a4c44d24418820c2),(702,p 0xba64a503491c318818c2),(176,p 0x2e4a522c91c318818c2),(701,p 0xb5282108)] [])
theorem t21441_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,7,5,0,0,3] [] [] t21441 = true := by
  decide +kernel
def t21440 : CertTree := (.advance 4 6 t42785)
theorem t21440_ok : checkTreeNode 12 85 8 [2,4,0,0,7,1,0,5,0,0,3] [] [] t21440 = true := by
  dsimp only [t21440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42785_ok]
  decide +kernel
def t21439 : CertTree := (.branch false t42779 [(2,t42780),(4,t42781),(6,t42782),(8,t42783),(9,t42784)])
theorem t21439_ok : checkTreeNode 12 85 8 [2,4,0,7,0,1,0,5,0,0,3] [] [] t21439 = true := by
  dsimp only [t21439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42779_ok,t42780_ok,t42781_ok,t42782_ok,t42783_ok,t42784_ok]
  decide +kernel
def t21438 : CertTree := (.branch false t42773 [(3,t42774),(4,t42775),(6,t42776),(8,t42777),(9,t42778)])
theorem t21438_ok : checkTreeNode 12 85 8 [2,4,7,0,0,1,0,5,0,0,3] [] [] t21438 = true := by
  dsimp only [t21438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42773_ok,t42774_ok,t42775_ok,t42776_ok,t42777_ok,t42778_ok]
  decide +kernel
def t21437 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t21437_ok : checkTreeNode 12 85 8 [2,4,0,0,0,1,0,5,0,0,3] [7] [] t21437 = true := by
  decide +kernel
def t10317 : CertTree := (.branch false t21437 [(2,t21438),(3,t21439),(4,t21440),(6,t21441),(8,t21442),(9,t21443)])
theorem t10317_ok : checkTreeNode 12 85 7 [2,4,0,0,0,1,0,5,0,0,3] [] [] t10317 = true := by
  dsimp only [t10317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21437_ok,t21438_ok,t21439_ok,t21440_ok,t21441_ok,t21442_ok,t21443_ok]
  decide +kernel
def t4199 : CertTree := (.advance 0 2 t10317)
theorem t4199_ok : checkTreeNode 12 85 6 [2,4,0,0,0,1,0,5,0,0,3] [] [] t4199 = true := by
  dsimp only [t4199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10317_ok]
  decide +kernel
end Pure12L85
