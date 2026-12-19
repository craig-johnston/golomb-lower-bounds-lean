import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t158617 : CertTree := (.conflictDup 5 7 7 9)
theorem t158617_ok : checkTreeNode 12 85 13 [1,2,0,5,9,6,12,8,10,7,4] [] [] t158617 = true := by
  decide +kernel
def t158616 : CertTree := (.conflictDup 2 4 8 10)
theorem t158616_ok : checkTreeNode 12 85 13 [1,2,12,5,9,6,0,8,10,7,4] [] [] t158616 = true := by
  decide +kernel
def t158615 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t158615_ok : checkTreeNode 12 85 13 [1,2,0,5,9,6,0,8,10,7,4] [12] [] t158615 = true := by
  decide +kernel
def t158614 : CertTree := (.conflictDup 3 6 7 9)
theorem t158614_ok : checkTreeNode 12 85 13 [1,2,0,5,9,6,10,8,12,7,4] [] [] t158614 = true := by
  decide +kernel
def t158613 : CertTree := (.conflictDup 0 3 4 6)
theorem t158613_ok : checkTreeNode 12 85 13 [1,2,12,5,9,6,10,8,0,7,4] [] [] t158613 = true := by
  decide +kernel
def t158612 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158612_ok : checkTreeNode 12 85 13 [1,2,0,5,9,6,10,8,0,7,4] [12] [] t158612 = true := by
  decide +kernel
def t158611 : CertTree := (.conflictDup 4 7 7 10)
theorem t158611_ok : checkTreeNode 12 85 13 [1,2,0,5,12,6,8,10,9,7,4] [] [] t158611 = true := by
  decide +kernel
def t158610 : CertTree := (.conflictDup 0 4 8 11)
theorem t158610_ok : checkTreeNode 12 85 13 [1,2,12,5,0,6,8,10,9,7,4] [] [] t158610 = true := by
  decide +kernel
def t158609 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t158609_ok : checkTreeNode 12 85 13 [1,2,0,5,0,6,8,10,9,7,4] [12] [] t158609 = true := by
  decide +kernel
def t158608 : CertTree := (.conflictDup 5 8 8 11)
theorem t158608_ok : checkTreeNode 12 85 13 [1,2,0,5,10,6,8,9,12,7,4] [] [] t158608 = true := by
  decide +kernel
def t158607 : CertTree := (.conflictDup 2 4 6 8)
theorem t158607_ok : checkTreeNode 12 85 13 [1,2,12,5,10,6,8,9,0,7,4] [] [] t158607 = true := by
  decide +kernel
def t158606 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t158606_ok : checkTreeNode 12 85 13 [1,2,0,5,10,6,8,9,0,7,4] [12] [] t158606 = true := by
  decide +kernel
def t158605 : CertTree := (.conflictDup 6 8 8 11)
theorem t158605_ok : checkTreeNode 12 85 13 [1,2,0,5,8,6,9,12,10,7,4] [] [] t158605 = true := by
  decide +kernel
def t158604 : CertTree := (.conflictDup 2 4 8 10)
theorem t158604_ok : checkTreeNode 12 85 13 [1,2,12,5,8,6,9,0,10,7,4] [] [] t158604 = true := by
  decide +kernel
def t158603 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t158603_ok : checkTreeNode 12 85 13 [1,2,0,5,8,6,9,0,10,7,4] [12] [] t158603 = true := by
  decide +kernel
def t119344 : CertTree := (.branch false t158615 [(2,t158616),(6,t158617)])
theorem t119344_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,0,8,10,7,4] [] [] t119344 = true := by
  dsimp only [t119344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158615_ok,t158616_ok,t158617_ok]
  decide +kernel
def t119343 : CertTree := (.branch false t158612 [(2,t158613),(8,t158614)])
theorem t119343_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,10,8,0,7,4] [] [] t119343 = true := by
  dsimp only [t119343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158612_ok,t158613_ok,t158614_ok]
  decide +kernel
def t119342 : CertTree := (.branch false t158609 [(2,t158610),(4,t158611)])
theorem t119342_ok : checkTreeNode 12 85 12 [1,2,0,5,0,6,8,10,9,7,4] [] [] t119342 = true := by
  dsimp only [t119342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158609_ok,t158610_ok,t158611_ok]
  decide +kernel
def t119341 : CertTree := (.branch false t158606 [(2,t158607),(8,t158608)])
theorem t119341_ok : checkTreeNode 12 85 12 [1,2,0,5,10,6,8,9,0,7,4] [] [] t119341 = true := by
  dsimp only [t119341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158606_ok,t158607_ok,t158608_ok]
  decide +kernel
def t119340 : CertTree := (.branch false t158603 [(2,t158604),(7,t158605)])
theorem t119340_ok : checkTreeNode 12 85 12 [1,2,0,5,8,6,9,0,10,7,4] [] [] t119340 = true := by
  dsimp only [t119340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t158603_ok,t158604_ok,t158605_ok]
  decide +kernel
def t119339 : CertTree := (.conflictDup 3 5 8 10)
theorem t119339_ok : checkTreeNode 12 85 12 [1,2,0,5,11,6,8,10,7,9,4] [] [] t119339 = true := by
  decide +kernel
def t119338 : CertTree := (.conflictDup 1 3 9 11)
theorem t119338_ok : checkTreeNode 12 85 12 [1,2,11,5,0,6,8,10,7,9,4] [] [] t119338 = true := by
  decide +kernel
def t119337 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t119337_ok : checkTreeNode 12 85 12 [1,2,0,5,0,6,8,10,7,9,4] [11] [] t119337 = true := by
  decide +kernel
def t119336 : CertTree := (.conflictDup 6 8 8 10)
theorem t119336_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,11,7,10,8,4] [] [] t119336 = true := by
  decide +kernel
def t119335 : CertTree := (.conflictDup 1 4 8 10)
theorem t119335_ok : checkTreeNode 12 85 12 [1,2,11,5,9,6,0,7,10,8,4] [] [] t119335 = true := by
  decide +kernel
def t119334 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t119334_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,0,7,10,8,4] [11] [] t119334 = true := by
  decide +kernel
def t119333 : CertTree := (.conflictDup 5 8 8 11)
theorem t119333_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,10,7,11,8,4] [] [] t119333 = true := by
  decide +kernel
def t119332 : CertTree := (.conflictDup 2 4 5 7)
theorem t119332_ok : checkTreeNode 12 85 12 [1,2,11,5,9,6,10,7,0,8,4] [] [] t119332 = true := by
  decide +kernel
def t119331 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t119331_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,10,7,0,8,4] [11] [] t119331 = true := by
  decide +kernel
def t119330 : CertTree := (.conflictDup 3 7 7 11)
theorem t119330_ok : checkTreeNode 12 85 12 [1,2,0,5,11,6,8,7,10,9,4] [] [] t119330 = true := by
  decide +kernel
def t119329 : CertTree := (.conflictDup 1 3 9 11)
theorem t119329_ok : checkTreeNode 12 85 12 [1,2,11,5,0,6,8,7,10,9,4] [] [] t119329 = true := by
  decide +kernel
def t119328 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t119328_ok : checkTreeNode 12 85 12 [1,2,0,5,0,6,8,7,10,9,4] [11] [] t119328 = true := by
  decide +kernel
def t119327 : CertTree := (.conflictDup 5 8 8 11)
theorem t119327_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,7,10,11,8,4] [] [] t119327 = true := by
  decide +kernel
def t119326 : CertTree := (.conflictDup 1 3 5 7)
theorem t119326_ok : checkTreeNode 12 85 12 [1,2,11,5,9,6,7,10,0,8,4] [] [] t119326 = true := by
  decide +kernel
def t119325 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t119325_ok : checkTreeNode 12 85 12 [1,2,0,5,9,6,7,10,0,8,4] [11] [] t119325 = true := by
  decide +kernel
def t81432 : CertTree := (.conflictDup 6 8 8 11)
theorem t81432_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,10,9,8,7,4] [] [] t81432 = true := by
  decide +kernel
def t81431 : CertTree := (.conflictDup 3 5 8 10)
theorem t81431_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,0,9,8,7,4] [] [] t81431 = true := by
  decide +kernel
def t81430 : CertTree := (.conflictDup 2 4 8 10)
theorem t81430_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,0,9,8,7,4] [] [] t81430 = true := by
  decide +kernel
def t81429 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81429_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,0,9,8,7,4] [10] [] t81429 = true := by
  decide +kernel
def t81428 : CertTree := (.conflictDup 5 7 8 10)
theorem t81428_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,10,8,9,7,4] [] [] t81428 = true := by
  decide +kernel
def t81427 : CertTree := (.conflictDup 4 6 8 10)
theorem t81427_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,0,8,9,7,4] [] [] t81427 = true := by
  decide +kernel
def t81426 : CertTree := (.conflictDup 1 4 7 9)
theorem t81426_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,0,8,9,7,4] [] [] t81426 = true := by
  decide +kernel
def t81425 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81425_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,0,8,9,7,4] [10] [] t81425 = true := by
  decide +kernel
def t81424 : CertTree := (.conflictDup 6 8 8 10)
theorem t81424_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,9,8,10,7,4] [] [] t81424 = true := by
  decide +kernel
def t81423 : CertTree := (.conflictDup 3 5 5 7)
theorem t81423_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,9,8,0,7,4] [] [] t81423 = true := by
  decide +kernel
def t81422 : CertTree := (.conflictDup 1 4 6 8)
theorem t81422_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,9,8,0,7,4] [] [] t81422 = true := by
  decide +kernel
def t81421 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81421_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,9,8,0,7,4] [10] [] t81421 = true := by
  decide +kernel
def t81420 : CertTree := (.advance 9 11 t119344)
theorem t81420_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,0,8,10,7,4] [] [] t81420 = true := by
  dsimp only [t81420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119344_ok]
  decide +kernel
def t81419 : CertTree := (.advance 9 11 t119343)
theorem t81419_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,10,8,0,7,4] [] [] t81419 = true := by
  dsimp only [t81419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119343_ok]
  decide +kernel
def t81418 : CertTree := (.conflictDup 2 4 4 6)
theorem t81418_ok : checkTreeNode 12 85 11 [1,2,10,5,9,6,0,8,0,7,4] [] [] t81418 = true := by
  decide +kernel
def t81417 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81417_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,0,8,0,7,4] [10] [] t81417 = true := by
  decide +kernel
def t81416 : CertTree := (.advance 9 11 t119342)
theorem t81416_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,10,9,7,4] [] [] t81416 = true := by
  dsimp only [t81416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119342_ok]
  decide +kernel
def t81415 : CertTree := (.conflictDup 4 6 8 10)
theorem t81415_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,8,0,9,7,4] [] [] t81415 = true := by
  decide +kernel
def t81414 : CertTree := (.dual 2 [(1,p 0x8420314a),(1,p 0x4210)] [])
theorem t81414_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,8,0,9,7,4] [] [] t81414 = true := by
  decide +kernel
def t81413 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81413_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,0,9,7,4] [10] [] t81413 = true := by
  decide +kernel
def t81412 : CertTree := (.conflictDup 6 8 8 10)
theorem t81412_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,9,10,7,4] [] [] t81412 = true := by
  decide +kernel
def t81411 : CertTree := (.advance 9 11 t119341)
theorem t81411_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,8,9,0,7,4] [] [] t81411 = true := by
  dsimp only [t81411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119341_ok]
  decide +kernel
def t81410 : CertTree := (.conflictDup 1 4 6 8)
theorem t81410_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,8,9,0,7,4] [] [] t81410 = true := by
  decide +kernel
def t81409 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81409_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,9,0,7,4] [10] [] t81409 = true := by
  decide +kernel
def t81408 : CertTree := (.conflictDup 3 6 7 9)
theorem t81408_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,0,10,9,7,4] [] [] t81408 = true := by
  decide +kernel
def t81407 : CertTree := (.conflictDup 5 7 8 10)
theorem t81407_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,10,0,9,7,4] [] [] t81407 = true := by
  decide +kernel
def t81406 : CertTree := (.conflictDup 0 3 3 5)
theorem t81406_ok : checkTreeNode 12 85 11 [1,2,10,5,8,6,0,0,9,7,4] [] [] t81406 = true := by
  decide +kernel
def t81405 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t81405_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,0,0,9,7,4] [10] [] t81405 = true := by
  decide +kernel
def t81404 : CertTree := (.conflictDup 3 6 7 9)
theorem t81404_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,0,9,10,7,4] [] [] t81404 = true := by
  decide +kernel
def t81403 : CertTree := (.conflictDup 3 6 6 8)
theorem t81403_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,10,9,0,7,4] [] [] t81403 = true := by
  decide +kernel
def t81402 : CertTree := (.conflictDup 0 3 3 5)
theorem t81402_ok : checkTreeNode 12 85 11 [1,2,10,5,8,6,0,9,0,7,4] [] [] t81402 = true := by
  decide +kernel
def t81401 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81401_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,0,9,0,7,4] [10] [] t81401 = true := by
  decide +kernel
def t81400 : CertTree := (.advance 9 11 t119340)
theorem t81400_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,9,0,10,7,4] [] [] t81400 = true := by
  dsimp only [t81400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119340_ok]
  decide +kernel
def t81399 : CertTree := (.conflictDup 3 6 6 8)
theorem t81399_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,9,10,0,7,4] [] [] t81399 = true := by
  decide +kernel
def t81398 : CertTree := (.conflictDup 2 4 5 7)
theorem t81398_ok : checkTreeNode 12 85 11 [1,2,10,5,8,6,9,0,0,7,4] [] [] t81398 = true := by
  decide +kernel
def t81397 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t81397_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,9,0,0,7,4] [10] [] t81397 = true := by
  decide +kernel
def t81396 : CertTree := (.conflictDup 6 8 8 11)
theorem t81396_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,10,9,7,8,4] [] [] t81396 = true := by
  decide +kernel
def t81395 : CertTree := (.conflictDup 3 5 8 10)
theorem t81395_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,0,9,7,8,4] [] [] t81395 = true := by
  decide +kernel
def t81394 : CertTree := (.conflictDup 1 3 9 11)
theorem t81394_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,0,9,7,8,4] [] [] t81394 = true := by
  decide +kernel
def t81393 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81393_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,0,9,7,8,4] [10] [] t81393 = true := by
  decide +kernel
def t81392 : CertTree := (.conflictDup 5 7 8 10)
theorem t81392_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,10,8,7,9,4] [] [] t81392 = true := by
  decide +kernel
def t81391 : CertTree := (.conflictDup 4 6 8 10)
theorem t81391_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,0,8,7,9,4] [] [] t81391 = true := by
  decide +kernel
def t81390 : CertTree := (.conflictDup 0 3 9 11)
theorem t81390_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,0,8,7,9,4] [] [] t81390 = true := by
  decide +kernel
def t81389 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81389_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,0,8,7,9,4] [10] [] t81389 = true := by
  decide +kernel
def t81388 : CertTree := (.branch false t119337 [(2,t119338),(4,t119339)])
theorem t81388_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,10,7,9,4] [] [] t81388 = true := by
  dsimp only [t81388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119337_ok,t119338_ok,t119339_ok]
  decide +kernel
def t81387 : CertTree := (.conflictDup 4 6 8 10)
theorem t81387_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,8,0,7,9,4] [] [] t81387 = true := by
  decide +kernel
def t81386 : CertTree := (.conflictDup 0 3 9 11)
theorem t81386_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,8,0,7,9,4] [] [] t81386 = true := by
  decide +kernel
def t81385 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81385_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,0,7,9,4] [10] [] t81385 = true := by
  decide +kernel
def t81384 : CertTree := (.conflictDup 4 6 9 11)
theorem t81384_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,0,9,7,10,4] [] [] t81384 = true := by
  decide +kernel
def t81383 : CertTree := (.conflictDup 5 7 7 9)
theorem t81383_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,10,9,7,0,4] [] [] t81383 = true := by
  decide +kernel
def t81382 : CertTree := (.conflictDup 0 3 3 5)
theorem t81382_ok : checkTreeNode 12 85 11 [1,2,10,5,8,6,0,9,7,0,4] [] [] t81382 = true := by
  decide +kernel
def t81381 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t81381_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,0,9,7,0,4] [10] [] t81381 = true := by
  decide +kernel
def t81380 : CertTree := (.conflictDup 4 6 9 11)
theorem t81380_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,9,0,7,10,4] [] [] t81380 = true := by
  decide +kernel
def t81379 : CertTree := (.conflictDup 3 6 6 8)
theorem t81379_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,9,10,7,0,4] [] [] t81379 = true := by
  decide +kernel
def t81378 : CertTree := (.conflictDup 2 4 5 7)
theorem t81378_ok : checkTreeNode 12 85 11 [1,2,10,5,8,6,9,0,7,0,4] [] [] t81378 = true := by
  decide +kernel
def t81377 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81377_ok : checkTreeNode 12 85 11 [1,2,0,5,8,6,9,0,7,0,4] [10] [] t81377 = true := by
  decide +kernel
def t81376 : CertTree := (.conflictDup 6 8 8 10)
theorem t81376_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,10,7,9,8,4] [] [] t81376 = true := by
  decide +kernel
def t81375 : CertTree := (.conflictDup 3 6 8 11)
theorem t81375_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,0,7,9,8,4] [] [] t81375 = true := by
  decide +kernel
def t81374 : CertTree := (.conflictDup 1 3 9 11)
theorem t81374_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,0,7,9,8,4] [] [] t81374 = true := by
  decide +kernel
def t81373 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81373_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,0,7,9,8,4] [10] [] t81373 = true := by
  decide +kernel
def t81372 : CertTree := (.conflictDup 5 8 8 11)
theorem t81372_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,9,7,10,8,4] [] [] t81372 = true := by
  decide +kernel
def t81371 : CertTree := (.conflictDup 4 6 6 8)
theorem t81371_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,9,7,0,8,4] [] [] t81371 = true := by
  decide +kernel
def t81370 : CertTree := (.conflictDup 1 3 9 11)
theorem t81370_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,9,7,0,8,4] [] [] t81370 = true := by
  decide +kernel
def t81369 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81369_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,9,7,0,8,4] [10] [] t81369 = true := by
  decide +kernel
def t81368 : CertTree := (.branch false t119334 [(2,t119335),(6,t119336)])
theorem t81368_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,0,7,10,8,4] [] [] t81368 = true := by
  dsimp only [t81368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119334_ok,t119335_ok,t119336_ok]
  decide +kernel
def t81367 : CertTree := (.branch false t119331 [(2,t119332),(8,t119333)])
theorem t81367_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,10,7,0,8,4] [] [] t81367 = true := by
  dsimp only [t81367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119331_ok,t119332_ok,t119333_ok]
  decide +kernel
def t81366 : CertTree := (.conflictDup 1 3 9 11)
theorem t81366_ok : checkTreeNode 12 85 11 [1,2,10,5,9,6,0,7,0,8,4] [] [] t81366 = true := by
  decide +kernel
def t81365 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t81365_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,0,7,0,8,4] [10] [] t81365 = true := by
  decide +kernel
def t81364 : CertTree := (.conflictDup 6 8 8 10)
theorem t81364_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,10,7,8,9,4] [] [] t81364 = true := by
  decide +kernel
def t81363 : CertTree := (.conflictDup 3 6 8 11)
theorem t81363_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,0,7,8,9,4] [] [] t81363 = true := by
  decide +kernel
def t81362 : CertTree := (.conflictDup 0 3 9 11)
theorem t81362_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,0,7,8,9,4] [] [] t81362 = true := by
  decide +kernel
def t81361 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t81361_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,0,7,8,9,4] [10] [] t81361 = true := by
  decide +kernel
def t81360 : CertTree := (.branch false t119328 [(2,t119329),(4,t119330)])
theorem t81360_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,7,10,9,4] [] [] t81360 = true := by
  dsimp only [t81360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119328_ok,t119329_ok,t119330_ok]
  decide +kernel
def t81359 : CertTree := (.conflictDup 3 5 6 8)
theorem t81359_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,8,7,0,9,4] [] [] t81359 = true := by
  decide +kernel
def t81358 : CertTree := (.conflictDup 0 3 9 11)
theorem t81358_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,8,7,0,9,4] [] [] t81358 = true := by
  decide +kernel
def t81357 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81357_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,8,7,0,9,4] [10] [] t81357 = true := by
  decide +kernel
def t81356 : CertTree := (.conflictDup 6 8 8 10)
theorem t81356_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,7,10,9,8,4] [] [] t81356 = true := by
  decide +kernel
def t81355 : CertTree := (.conflictDup 3 6 8 11)
theorem t81355_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,7,0,9,8,4] [] [] t81355 = true := by
  decide +kernel
def t81354 : CertTree := (.conflictDup 1 3 9 11)
theorem t81354_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,7,0,9,8,4] [] [] t81354 = true := by
  decide +kernel
def t81353 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t81353_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,7,0,9,8,4] [10] [] t81353 = true := by
  decide +kernel
def t81352 : CertTree := (.conflictDup 5 8 8 11)
theorem t81352_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,7,9,10,8,4] [] [] t81352 = true := by
  decide +kernel
def t81351 : CertTree := (.conflictDup 4 6 6 8)
theorem t81351_ok : checkTreeNode 12 85 11 [1,2,0,5,10,6,7,9,0,8,4] [] [] t81351 = true := by
  decide +kernel
def t81350 : CertTree := (.conflictDup 1 3 9 11)
theorem t81350_ok : checkTreeNode 12 85 11 [1,2,10,5,0,6,7,9,0,8,4] [] [] t81350 = true := by
  decide +kernel
def t81349 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t81349_ok : checkTreeNode 12 85 11 [1,2,0,5,0,6,7,9,0,8,4] [10] [] t81349 = true := by
  decide +kernel
def t81348 : CertTree := (.conflictDup 4 7 8 11)
theorem t81348_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,7,0,10,8,4] [] [] t81348 = true := by
  decide +kernel
def t81347 : CertTree := (.branch false t119325 [(2,t119326),(8,t119327)])
theorem t81347_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,7,10,0,8,4] [] [] t81347 = true := by
  dsimp only [t81347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119325_ok,t119326_ok,t119327_ok]
  decide +kernel
def t81346 : CertTree := (.conflictDup 1 3 9 11)
theorem t81346_ok : checkTreeNode 12 85 11 [1,2,10,5,9,6,7,0,0,8,4] [] [] t81346 = true := by
  decide +kernel
def t81345 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t81345_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,7,0,0,8,4] [10] [] t81345 = true := by
  decide +kernel
def t81344 : CertTree := (.conflictDup 3 5 9 11)
theorem t81344_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,7,0,8,10,4] [] [] t81344 = true := by
  decide +kernel
def t81343 : CertTree := (.dual 9998 [(357,p 0x172d4916a40b51c5a8c34618830c2),(476,p 0x5cb5245a9034618830c2),(3572,p 0x5294)] [])
theorem t81343_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,7,10,8,0,4] [] [] t81343 = true := by
  decide +kernel
def t81342 : CertTree := (.conflictDup 0 3 5 7)
theorem t81342_ok : checkTreeNode 12 85 11 [1,2,10,5,9,6,7,0,8,0,4] [] [] t81342 = true := by
  decide +kernel
def t81341 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t81341_ok : checkTreeNode 12 85 11 [1,2,0,5,9,6,7,0,8,0,4] [10] [] t81341 = true := by
  decide +kernel
def t45588 : CertTree := (.branch false t81429 [(2,t81430),(4,t81431),(6,t81432)])
theorem t45588_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,9,8,7,4] [] [] t45588 = true := by
  dsimp only [t45588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81429_ok,t81430_ok,t81431_ok,t81432_ok]
  decide +kernel
def t45587 : CertTree := (.conflictDup 5 7 8 10)
theorem t45587_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,9,0,8,7,4] [] [] t45587 = true := by
  decide +kernel
def t45586 : CertTree := (.conflictDup 4 6 8 10)
theorem t45586_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,0,0,8,7,4] [] [] t45586 = true := by
  decide +kernel
def t45585 : CertTree := (.conflictDup 1 3 9 11)
theorem t45585_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,0,0,8,7,4] [] [] t45585 = true := by
  decide +kernel
def t45584 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45584_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,0,8,7,4] [9] [] t45584 = true := by
  decide +kernel
def t45583 : CertTree := (.branch false t81425 [(2,t81426),(4,t81427),(6,t81428)])
theorem t45583_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,8,9,7,4] [] [] t45583 = true := by
  dsimp only [t45583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81425_ok,t81426_ok,t81427_ok,t81428_ok]
  decide +kernel
def t45582 : CertTree := (.branch false t81421 [(2,t81422),(4,t81423),(8,t81424)])
theorem t45582_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,9,8,0,7,4] [] [] t45582 = true := by
  dsimp only [t45582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81421_ok,t81422_ok,t81423_ok,t81424_ok]
  decide +kernel
def t45581 : CertTree := (.branch false t81417 [(2,t81418),(6,t81419),(8,t81420)])
theorem t45581_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,0,8,0,7,4] [] [] t45581 = true := by
  dsimp only [t45581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81417_ok,t81418_ok,t81419_ok,t81420_ok]
  decide +kernel
def t45580 : CertTree := (.conflictDup 1 3 9 11)
theorem t45580_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,0,8,0,7,4] [] [] t45580 = true := by
  decide +kernel
def t45579 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45579_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,8,0,7,4] [9] [] t45579 = true := by
  decide +kernel
def t45578 : CertTree := (.branch false t81413 [(2,t81414),(4,t81415),(7,t81416)])
theorem t45578_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,0,9,7,4] [] [] t45578 = true := by
  dsimp only [t45578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81413_ok,t81414_ok,t81415_ok,t81416_ok]
  decide +kernel
def t45577 : CertTree := (.branch false t81409 [(2,t81410),(4,t81411),(8,t81412)])
theorem t45577_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,9,0,7,4] [] [] t45577 = true := by
  dsimp only [t45577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81409_ok,t81410_ok,t81411_ok,t81412_ok]
  decide +kernel
def t45576 : CertTree := (.conflictDup 3 5 5 7)
theorem t45576_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,8,0,0,7,4] [] [] t45576 = true := by
  decide +kernel
def t45575 : CertTree := (.conflictDup 1 3 9 11)
theorem t45575_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,8,0,0,7,4] [] [] t45575 = true := by
  decide +kernel
def t45574 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45574_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,0,0,7,4] [9] [] t45574 = true := by
  decide +kernel
def t45573 : CertTree := (.branch false t81405 [(2,t81406),(6,t81407),(7,t81408)])
theorem t45573_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,0,0,9,7,4] [] [] t45573 = true := by
  dsimp only [t45573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81405_ok,t81406_ok,t81407_ok,t81408_ok]
  decide +kernel
def t45572 : CertTree := (.branch false t81401 [(2,t81402),(6,t81403),(8,t81404)])
theorem t45572_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,0,9,0,7,4] [] [] t45572 = true := by
  dsimp only [t45572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81401_ok,t81402_ok,t81403_ok,t81404_ok]
  decide +kernel
def t45571 : CertTree := (.branch false t81397 [(2,t81398),(7,t81399),(8,t81400)])
theorem t45571_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,9,0,0,7,4] [] [] t45571 = true := by
  dsimp only [t45571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81397_ok,t81398_ok,t81399_ok,t81400_ok]
  decide +kernel
def t45570 : CertTree := (.conflictDup 1 3 9 11)
theorem t45570_ok : checkTreeNode 12 85 10 [1,2,9,5,8,6,0,0,0,7,4] [] [] t45570 = true := by
  decide +kernel
def t45569 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t45569_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,0,0,0,7,4] [9] [] t45569 = true := by
  decide +kernel
def t45568 : CertTree := (.branch false t81393 [(2,t81394),(4,t81395),(6,t81396)])
theorem t45568_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,9,7,8,4] [] [] t45568 = true := by
  dsimp only [t45568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81393_ok,t81394_ok,t81395_ok,t81396_ok]
  decide +kernel
def t45567 : CertTree := (.conflictDup 5 7 8 10)
theorem t45567_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,9,0,7,8,4] [] [] t45567 = true := by
  decide +kernel
def t45566 : CertTree := (.conflictDup 4 6 8 10)
theorem t45566_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,0,0,7,8,4] [] [] t45566 = true := by
  decide +kernel
def t45565 : CertTree := (.conflictDup 0 3 9 11)
theorem t45565_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,0,0,7,8,4] [] [] t45565 = true := by
  decide +kernel
def t45564 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t45564_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,0,7,8,4] [9] [] t45564 = true := by
  decide +kernel
def t45563 : CertTree := (.branch false t81389 [(2,t81390),(4,t81391),(6,t81392)])
theorem t45563_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,8,7,9,4] [] [] t45563 = true := by
  dsimp only [t45563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81389_ok,t81390_ok,t81391_ok,t81392_ok]
  decide +kernel
def t45562 : CertTree := (.conflictDup 5 7 7 9)
theorem t45562_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,9,8,7,0,4] [] [] t45562 = true := by
  decide +kernel
def t45561 : CertTree := (.conflictDup 4 6 7 9)
theorem t45561_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,0,8,7,0,4] [] [] t45561 = true := by
  decide +kernel
def t45560 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t45560_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,0,8,7,0,4] [] [] t45560 = true := by
  decide +kernel
def t45559 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t45559_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,8,7,0,4] [9] [] t45559 = true := by
  decide +kernel
def t45558 : CertTree := (.branch false t81385 [(2,t81386),(4,t81387),(7,t81388)])
theorem t45558_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,0,7,9,4] [] [] t45558 = true := by
  dsimp only [t45558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81385_ok,t81386_ok,t81387_ok,t81388_ok]
  decide +kernel
def t45557 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45557_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,9,7,0,4] [] [] t45557 = true := by
  decide +kernel
def t45556 : CertTree := (.conflictDup 3 5 5 7)
theorem t45556_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,8,0,7,0,4] [] [] t45556 = true := by
  decide +kernel
def t45555 : CertTree := (.conflictDup 2 4 5 7)
theorem t45555_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,8,0,7,0,4] [] [] t45555 = true := by
  decide +kernel
def t45554 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t45554_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,0,7,0,4] [9] [] t45554 = true := by
  decide +kernel
def t45553 : CertTree := (.conflictDup 3 5 9 11)
theorem t45553_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,0,0,7,9,4] [] [] t45553 = true := by
  decide +kernel
def t45552 : CertTree := (.branch false t81381 [(2,t81382),(6,t81383),(9,t81384)])
theorem t45552_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,0,9,7,0,4] [] [] t45552 = true := by
  dsimp only [t45552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81381_ok,t81382_ok,t81383_ok,t81384_ok]
  decide +kernel
def t45551 : CertTree := (.branch false t81377 [(2,t81378),(7,t81379),(9,t81380)])
theorem t45551_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,9,0,7,0,4] [] [] t45551 = true := by
  dsimp only [t45551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81377_ok,t81378_ok,t81379_ok,t81380_ok]
  decide +kernel
def t45550 : CertTree := (.conflictDup 2 4 4 6)
theorem t45550_ok : checkTreeNode 12 85 10 [1,2,9,5,8,6,0,0,7,0,4] [] [] t45550 = true := by
  decide +kernel
def t45549 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t45549_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,0,0,7,0,4] [9] [] t45549 = true := by
  decide +kernel
def t45548 : CertTree := (.branch false t81373 [(2,t81374),(4,t81375),(6,t81376)])
theorem t45548_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,7,9,8,4] [] [] t45548 = true := by
  dsimp only [t45548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81373_ok,t81374_ok,t81375_ok,t81376_ok]
  decide +kernel
def t45547 : CertTree := (.branch false t81369 [(2,t81370),(4,t81371),(8,t81372)])
theorem t45547_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,9,7,0,8,4] [] [] t45547 = true := by
  dsimp only [t45547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81369_ok,t81370_ok,t81371_ok,t81372_ok]
  decide +kernel
def t45546 : CertTree := (.branch false t81365 [(2,t81366),(6,t81367),(8,t81368)])
theorem t45546_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,0,7,0,8,4] [] [] t45546 = true := by
  dsimp only [t45546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81365_ok,t81366_ok,t81367_ok,t81368_ok]
  decide +kernel
def t45545 : CertTree := (.conflictDup 0 3 9 11)
theorem t45545_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,0,7,0,8,4] [] [] t45545 = true := by
  decide +kernel
def t45544 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t45544_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,7,0,8,4] [9] [] t45544 = true := by
  decide +kernel
def t45543 : CertTree := (.branch false t81361 [(2,t81362),(4,t81363),(6,t81364)])
theorem t45543_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,7,8,9,4] [] [] t45543 = true := by
  dsimp only [t45543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81361_ok,t81362_ok,t81363_ok,t81364_ok]
  decide +kernel
def t45542 : CertTree := (.conflictDup 5 7 7 9)
theorem t45542_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,9,7,8,0,4] [] [] t45542 = true := by
  decide +kernel
def t45541 : CertTree := (.conflictDup 4 6 7 9)
theorem t45541_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,0,7,8,0,4] [] [] t45541 = true := by
  decide +kernel
def t45540 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t45540_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,0,7,8,0,4] [] [] t45540 = true := by
  decide +kernel
def t45539 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t45539_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,0,7,8,0,4] [9] [] t45539 = true := by
  decide +kernel
def t45538 : CertTree := (.branch false t81357 [(2,t81358),(4,t81359),(8,t81360)])
theorem t45538_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,7,0,9,4] [] [] t45538 = true := by
  dsimp only [t45538, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81357_ok,t81358_ok,t81359_ok,t81360_ok]
  decide +kernel
def t45537 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45537_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,7,9,0,4] [] [] t45537 = true := by
  decide +kernel
def t45536 : CertTree := (.conflictDup 4 6 6 8)
theorem t45536_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,8,7,0,0,4] [] [] t45536 = true := by
  decide +kernel
def t45535 : CertTree := (.conflictDup 2 4 5 7)
theorem t45535_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,8,7,0,0,4] [] [] t45535 = true := by
  decide +kernel
def t45534 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t45534_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,8,7,0,0,4] [9] [] t45534 = true := by
  decide +kernel
def t45533 : CertTree := (.conflictDup 3 5 9 11)
theorem t45533_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,0,7,0,9,4] [] [] t45533 = true := by
  decide +kernel
def t45532 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t45532_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,0,7,9,0,4] [] [] t45532 = true := by
  decide +kernel
def t45531 : CertTree := (.dual 10000 [(81,p 0x2eb96940b49c4a4c34618830c2),(651,p 0x2eb96940b49c4a4c34518828c2),(81,p 0x175cb4a04a4e34518828c2),(163,p 0x175cb4a04a4e2c418820c2),(81,p 0xbae52502c418820c2),(163,p 0x2e5a52)] [])
theorem t45531_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,9,7,0,0,4] [] [] t45531 = true := by
  decide +kernel
def t45530 : CertTree := (.conflictDup 2 4 4 6)
theorem t45530_ok : checkTreeNode 12 85 10 [1,2,9,5,8,6,0,7,0,0,4] [] [] t45530 = true := by
  decide +kernel
def t45529 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t45529_ok : checkTreeNode 12 85 10 [1,2,0,5,8,6,0,7,0,0,4] [9] [] t45529 = true := by
  decide +kernel
def t45528 : CertTree := (.branch false t81353 [(2,t81354),(4,t81355),(7,t81356)])
theorem t45528_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,7,0,9,8,4] [] [] t45528 = true := by
  dsimp only [t45528, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81353_ok,t81354_ok,t81355_ok,t81356_ok]
  decide +kernel
def t45527 : CertTree := (.branch false t81349 [(2,t81350),(4,t81351),(8,t81352)])
theorem t45527_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,7,9,0,8,4] [] [] t45527 = true := by
  dsimp only [t45527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81349_ok,t81350_ok,t81351_ok,t81352_ok]
  decide +kernel
def t45526 : CertTree := (.branch false t81345 [(2,t81346),(7,t81347),(8,t81348)])
theorem t45526_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,7,0,0,8,4] [] [] t45526 = true := by
  dsimp only [t45526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81345_ok,t81346_ok,t81347_ok,t81348_ok]
  decide +kernel
def t45525 : CertTree := (.conflictDup 0 3 9 11)
theorem t45525_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,7,0,0,8,4] [] [] t45525 = true := by
  decide +kernel
def t45524 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t45524_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,7,0,0,8,4] [9] [] t45524 = true := by
  decide +kernel
def t45523 : CertTree := (.conflictDup 5 7 9 11)
theorem t45523_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,7,0,8,9,4] [] [] t45523 = true := by
  decide +kernel
def t45522 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45522_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,7,9,8,0,4] [] [] t45522 = true := by
  decide +kernel
def t45521 : CertTree := (.branch false t81341 [(2,t81342),(7,t81343),(9,t81344)])
theorem t45521_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,7,0,8,0,4] [] [] t45521 = true := by
  dsimp only [t45521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t81341_ok,t81342_ok,t81343_ok,t81344_ok]
  decide +kernel
def t45520 : CertTree := (.dual 10005 [(149,p 0xb96a4972d071683131ca40e51872883942),(544,p 0x172d4926420e21061e3148),(1386,p 0x5cb5249908388418394a),(198,p 0xb96a488420394a)] [])
theorem t45520_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,7,0,8,0,4] [] [] t45520 = true := by
  decide +kernel
def t45519 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t45519_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,7,0,8,0,4] [9] [] t45519 = true := by
  decide +kernel
def t45518 : CertTree := (.conflictDup 5 7 9 11)
theorem t45518_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,7,8,0,9,4] [] [] t45518 = true := by
  decide +kernel
def t45517 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t45517_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,7,8,9,0,4] [] [] t45517 = true := by
  decide +kernel
def t45516 : CertTree := (.conflictDup 4 6 6 8)
theorem t45516_ok : checkTreeNode 12 85 10 [1,2,0,5,9,6,7,8,0,0,4] [] [] t45516 = true := by
  decide +kernel
def t45515 : CertTree := (.dual 10002 [(93,p 0x175cb4a04a4e2526223148),(1388,p 0x5d725281e3148),(834,p 0x175c94a0394a),(278,p 0x2e4a52)] [])
theorem t45515_ok : checkTreeNode 12 85 10 [1,2,9,5,0,6,7,8,0,0,4] [] [] t45515 = true := by
  decide +kernel
def t45514 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t45514_ok : checkTreeNode 12 85 10 [1,2,0,5,0,6,7,8,0,0,4] [9] [] t45514 = true := by
  decide +kernel
def t45513 : CertTree := (.conflictDup 4 6 9 11)
theorem t45513_ok : checkTreeNode 12 85 10 [1,2,0,5,7,6,0,0,8,9,4] [] [] t45513 = true := by
  decide +kernel
def t45512 : CertTree := (.dual 9998 [(556,p 0xb96a48b520b92730939441c834618830c2),(277,p 0xb96a48b520a92730839439c834618830c2)] [])
theorem t45512_ok : checkTreeNode 12 85 10 [1,2,0,5,7,6,0,9,8,0,4] [] [] t45512 = true := by
  decide +kernel
def t45511 : CertTree := (.dual 9997 [(417,p 0xb96a4972d07128309414420834618830c2),(416,p 0xb96a4972907128308414420834618830c2)] [])
theorem t45511_ok : checkTreeNode 12 85 10 [1,2,0,5,7,6,9,0,8,0,4] [] [] t45511 = true := by
  decide +kernel
def t45510 : CertTree := (.conflictDup 0 3 3 5)
theorem t45510_ok : checkTreeNode 12 85 10 [1,2,9,5,7,6,0,0,8,0,4] [] [] t45510 = true := by
  decide +kernel
def t45509 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t45509_ok : checkTreeNode 12 85 10 [1,2,0,5,7,6,0,0,8,0,4] [9] [] t45509 = true := by
  decide +kernel
def t23222 : CertTree := (.branch false t45584 [(2,t45585),(4,t45586),(6,t45587),(7,t45588)])
theorem t23222_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,0,8,7,4] [] [] t23222 = true := by
  dsimp only [t23222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45584_ok,t45585_ok,t45586_ok,t45587_ok,t45588_ok]
  decide +kernel
def t23221 : CertTree := (.branch false t45579 [(2,t45580),(4,t45581),(6,t45582),(8,t45583)])
theorem t23221_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,8,0,7,4] [] [] t23221 = true := by
  dsimp only [t23221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45579_ok,t45580_ok,t45581_ok,t45582_ok,t45583_ok]
  decide +kernel
def t23220 : CertTree := (.branch false t45574 [(2,t45575),(4,t45576),(7,t45577),(8,t45578)])
theorem t23220_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,8,0,0,7,4] [] [] t23220 = true := by
  dsimp only [t23220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45574_ok,t45575_ok,t45576_ok,t45577_ok,t45578_ok]
  decide +kernel
def t23219 : CertTree := (.branch false t45569 [(2,t45570),(6,t45571),(7,t45572),(8,t45573)])
theorem t23219_ok : checkTreeNode 12 85 9 [1,2,0,5,8,6,0,0,0,7,4] [] [] t23219 = true := by
  dsimp only [t23219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45569_ok,t45570_ok,t45571_ok,t45572_ok,t45573_ok]
  decide +kernel
def t23218 : CertTree := (.conflictDup 0 3 9 11)
theorem t23218_ok : checkTreeNode 12 85 9 [1,2,8,5,0,6,0,0,0,7,4] [] [] t23218 = true := by
  decide +kernel
def t23217 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t23217_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,0,0,7,4] [8] [] t23217 = true := by
  decide +kernel
def t23216 : CertTree := (.branch false t45564 [(2,t45565),(4,t45566),(6,t45567),(7,t45568)])
theorem t23216_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,0,7,8,4] [] [] t23216 = true := by
  dsimp only [t23216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45564_ok,t45565_ok,t45566_ok,t45567_ok,t45568_ok]
  decide +kernel
def t23215 : CertTree := (.branch false t45559 [(2,t45560),(4,t45561),(6,t45562),(9,t45563)])
theorem t23215_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,8,7,0,4] [] [] t23215 = true := by
  dsimp only [t23215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45559_ok,t45560_ok,t45561_ok,t45562_ok,t45563_ok]
  decide +kernel
def t23214 : CertTree := (.branch false t45554 [(2,t45555),(4,t45556),(7,t45557),(9,t45558)])
theorem t23214_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,8,0,7,0,4] [] [] t23214 = true := by
  dsimp only [t23214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45554_ok,t45555_ok,t45556_ok,t45557_ok,t45558_ok]
  decide +kernel
def t23213 : CertTree := (.branch false t45549 [(2,t45550),(6,t45551),(7,t45552),(9,t45553)])
theorem t23213_ok : checkTreeNode 12 85 9 [1,2,0,5,8,6,0,0,7,0,4] [] [] t23213 = true := by
  dsimp only [t23213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45549_ok,t45550_ok,t45551_ok,t45552_ok,t45553_ok]
  decide +kernel
def t23212 : CertTree := (.dual 10001 [(909,p 0x5cb524ba641cc3c62902946),(455,p 0x2e5a924d120e61a3148),(454,p 0x2e5a924511ce61a2948),(455,p 0x5a944511ce61a2948)] [])
theorem t23212_ok : checkTreeNode 12 85 9 [1,2,8,5,0,6,0,0,7,0,4] [] [] t23212 = true := by
  decide +kernel
def t23211 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t23211_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,0,7,0,4] [8] [] t23211 = true := by
  decide +kernel
def t23210 : CertTree := (.branch false t45544 [(2,t45545),(4,t45546),(6,t45547),(8,t45548)])
theorem t23210_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,7,0,8,4] [] [] t23210 = true := by
  dsimp only [t23210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45544_ok,t45545_ok,t45546_ok,t45547_ok,t45548_ok]
  decide +kernel
def t23209 : CertTree := (.branch false t45539 [(2,t45540),(4,t45541),(6,t45542),(9,t45543)])
theorem t23209_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,7,8,0,4] [] [] t23209 = true := by
  dsimp only [t23209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45539_ok,t45540_ok,t45541_ok,t45542_ok,t45543_ok]
  decide +kernel
def t23208 : CertTree := (.branch false t45534 [(2,t45535),(4,t45536),(8,t45537),(9,t45538)])
theorem t23208_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,8,7,0,0,4] [] [] t23208 = true := by
  dsimp only [t23208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45534_ok,t45535_ok,t45536_ok,t45537_ok,t45538_ok]
  decide +kernel
def t23207 : CertTree := (.branch false t45529 [(2,t45530),(6,t45531),(8,t45532),(9,t45533)])
theorem t23207_ok : checkTreeNode 12 85 9 [1,2,0,5,8,6,0,7,0,0,4] [] [] t23207 = true := by
  dsimp only [t23207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45529_ok,t45530_ok,t45531_ok,t45532_ok,t45533_ok]
  decide +kernel
def t23206 : CertTree := (.dual 10001 [(909,p 0x5d72d282641cc3c62902946),(455,p 0x2eb92941120e61a3148),(454,p 0xb9694911ce61a2948),(455,p 0xb9294911ce61a2948)] [])
theorem t23206_ok : checkTreeNode 12 85 9 [1,2,8,5,0,6,0,7,0,0,4] [] [] t23206 = true := by
  decide +kernel
def t23205 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t23205_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,0,7,0,0,4] [8] [] t23205 = true := by
  decide +kernel
def t23204 : CertTree := (.branch false t45524 [(2,t45525),(4,t45526),(7,t45527),(8,t45528)])
theorem t23204_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,7,0,0,8,4] [] [] t23204 = true := by
  dsimp only [t23204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45524_ok,t45525_ok,t45526_ok,t45527_ok,t45528_ok]
  decide +kernel
def t23203 : CertTree := (.branch false t45519 [(2,t45520),(4,t45521),(7,t45522),(9,t45523)])
theorem t23203_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,7,0,8,0,4] [] [] t23203 = true := by
  dsimp only [t23203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45519_ok,t45520_ok,t45521_ok,t45522_ok,t45523_ok]
  decide +kernel
def t23202 : CertTree := (.branch false t45514 [(2,t45515),(4,t45516),(8,t45517),(9,t45518)])
theorem t23202_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,7,8,0,0,4] [] [] t23202 = true := by
  dsimp only [t23202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45514_ok,t45515_ok,t45516_ok,t45517_ok,t45518_ok]
  decide +kernel
def t23201 : CertTree := (.conflictDup 3 5 5 7)
theorem t23201_ok : checkTreeNode 12 85 9 [1,2,0,5,8,6,7,0,0,0,4] [] [] t23201 = true := by
  decide +kernel
def t23200 : CertTree := (.conflictDup 2 4 5 7)
theorem t23200_ok : checkTreeNode 12 85 9 [1,2,8,5,0,6,7,0,0,0,4] [] [] t23200 = true := by
  decide +kernel
def t23199 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t23199_ok : checkTreeNode 12 85 9 [1,2,0,5,0,6,7,0,0,0,4] [8] [] t23199 = true := by
  decide +kernel
def t23198 : CertTree := (.conflictDup 3 5 9 11)
theorem t23198_ok : checkTreeNode 12 85 9 [1,2,0,5,7,6,0,0,0,8,4] [] [] t23198 = true := by
  decide +kernel
def t23197 : CertTree := (.branch false t45509 [(2,t45510),(6,t45511),(7,t45512),(9,t45513)])
theorem t23197_ok : checkTreeNode 12 85 9 [1,2,0,5,7,6,0,0,8,0,4] [] [] t23197 = true := by
  dsimp only [t23197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45509_ok,t45510_ok,t45511_ok,t45512_ok,t45513_ok]
  decide +kernel
def t23196 : CertTree := (.dual 9997 [(833,p 0x175cb4a0a92730839441c834618830c2),(834,p 0x5c94a439ce),(1666,p 0x2a4a52)] [])
theorem t23196_ok : checkTreeNode 12 85 9 [1,2,0,5,7,6,0,8,0,0,4] [] [] t23196 = true := by
  decide +kernel
def t23195 : CertTree := (.dual 10003 [(370,p 0x175d72d0714830941442083c718838c2),(371,p 0x175d72d07128309414420834618830c2),(1481,p 0x2a4a52)] [])
theorem t23195_ok : checkTreeNode 12 85 9 [1,2,0,5,7,6,8,0,0,0,4] [] [] t23195 = true := by
  decide +kernel
def t23194 : CertTree := (.conflictDup 2 4 4 6)
theorem t23194_ok : checkTreeNode 12 85 9 [1,2,8,5,7,6,0,0,0,0,4] [] [] t23194 = true := by
  decide +kernel
def t23193 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t23193_ok : checkTreeNode 12 85 9 [1,2,0,5,7,6,0,0,0,0,4] [8] [] t23193 = true := by
  decide +kernel
def t11224 : CertTree := (.branch false t23217 [(2,t23218),(4,t23219),(6,t23220),(7,t23221),(8,t23222)])
theorem t11224_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,0,0,0,7,4] [] [] t11224 = true := by
  dsimp only [t11224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23217_ok,t23218_ok,t23219_ok,t23220_ok,t23221_ok,t23222_ok]
  decide +kernel
def t11223 : CertTree := (.branch false t23211 [(2,t23212),(4,t23213),(6,t23214),(7,t23215),(9,t23216)])
theorem t11223_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,0,0,7,0,4] [] [] t11223 = true := by
  dsimp only [t11223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23211_ok,t23212_ok,t23213_ok,t23214_ok,t23215_ok,t23216_ok]
  decide +kernel
def t11222 : CertTree := (.branch false t23205 [(2,t23206),(4,t23207),(6,t23208),(8,t23209),(9,t23210)])
theorem t11222_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,0,7,0,0,4] [] [] t11222 = true := by
  dsimp only [t11222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23205_ok,t23206_ok,t23207_ok,t23208_ok,t23209_ok,t23210_ok]
  decide +kernel
def t11221 : CertTree := (.branch false t23199 [(2,t23200),(4,t23201),(7,t23202),(8,t23203),(9,t23204)])
theorem t11221_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,7,0,0,0,4] [] [] t11221 = true := by
  dsimp only [t11221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23199_ok,t23200_ok,t23201_ok,t23202_ok,t23203_ok,t23204_ok]
  decide +kernel
def t11220 : CertTree := (.branch false t23193 [(2,t23194),(6,t23195),(7,t23196),(8,t23197),(9,t23198)])
theorem t11220_ok : checkTreeNode 12 85 8 [1,2,0,5,7,6,0,0,0,0,4] [] [] t11220 = true := by
  dsimp only [t11220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23193_ok,t23194_ok,t23195_ok,t23196_ok,t23197_ok,t23198_ok]
  decide +kernel
def t11219 : CertTree := (.dual 48 [(2,p 0x2ebaeb9273111ca40c51852882942),(1,p 0xbaeba641cc3c62902946),(2,p 0x5d75d120e61e3148),(3,p 0x5d74511ce61a2948),(1,p 0x5a9444739c294a)] [])
theorem t11219_ok : checkTreeNode 12 85 8 [1,2,7,5,0,6,0,0,0,0,4] [] [] t11219 = true := by
  decide +kernel
def t11218 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t11218_ok : checkTreeNode 12 85 8 [1,2,0,5,0,6,0,0,0,0,4] [7] [] t11218 = true := by
  decide +kernel
def t4551 : CertTree := (.branch false t11218 [(2,t11219),(4,t11220),(6,t11221),(7,t11222),(8,t11223),(9,t11224)])
theorem t4551_ok : checkTreeNode 12 85 7 [1,2,0,5,0,6,0,0,0,0,4] [] [] t4551 = true := by
  dsimp only [t4551, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11218_ok,t11219_ok,t11220_ok,t11221_ok,t11222_ok,t11223_ok,t11224_ok]
  decide +kernel
end Pure12L85
