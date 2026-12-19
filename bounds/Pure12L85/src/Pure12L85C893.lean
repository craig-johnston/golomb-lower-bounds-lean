import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210014 : CertTree := (.conflictDup 1 5 7 11)
theorem t210014_ok : checkTreeNode 12 85 16 [3,1,15,6,8,5,12,10,11,7,2] [] [] t210014 = true := by
  decide +kernel
def t210013 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210013_ok : checkTreeNode 12 85 16 [3,1,0,6,8,5,12,10,11,7,2] [15] [] t210013 = true := by
  decide +kernel
def t207288 : CertTree := (.branch false t210013 [(2,t210014)])
theorem t207288_ok : checkTreeNode 12 85 15 [3,1,0,6,8,5,12,10,11,7,2] [] [] t207288 = true := by
  dsimp only [t207288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210013_ok,t210014_ok]
  decide +kernel
def t199776 : CertTree := (.conflictDup 2 4 8 10)
theorem t199776_ok : checkTreeNode 12 85 14 [3,1,13,6,11,5,10,8,12,7,2] [] [] t199776 = true := by
  decide +kernel
def t199775 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t199775_ok : checkTreeNode 12 85 14 [3,1,0,6,11,5,10,8,12,7,2] [13] [] t199775 = true := by
  decide +kernel
def t199774 : CertTree := (.advance 3 5 t207288)
theorem t199774_ok : checkTreeNode 12 85 14 [3,1,0,6,8,5,12,10,11,7,2] [] [] t199774 = true := by
  dsimp only [t199774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207288_ok]
  decide +kernel
def t182655 : CertTree := (.conflictDup 3 5 8 10)
theorem t182655_ok : checkTreeNode 12 85 13 [3,1,0,7,12,5,9,6,11,8,2] [] [] t182655 = true := by
  decide +kernel
def t182654 : CertTree := (.conflictDup 2 4 8 10)
theorem t182654_ok : checkTreeNode 12 85 13 [3,1,12,7,0,5,9,6,11,8,2] [] [] t182654 = true := by
  decide +kernel
def t182653 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182653_ok : checkTreeNode 12 85 13 [3,1,0,7,0,5,9,6,11,8,2] [12] [] t182653 = true := by
  decide +kernel
def t182652 : CertTree := (.conflictDup 5 8 8 10)
theorem t182652_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,9,6,12,8,2] [] [] t182652 = true := by
  decide +kernel
def t182651 : CertTree := (.conflictDup 1 4 5 8)
theorem t182651_ok : checkTreeNode 12 85 13 [3,1,12,7,11,5,9,6,0,8,2] [] [] t182651 = true := by
  decide +kernel
def t182650 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182650_ok : checkTreeNode 12 85 13 [3,1,0,7,11,5,9,6,0,8,2] [12] [] t182650 = true := by
  decide +kernel
def t182649 : CertTree := (.conflictDup 4 7 7 10)
theorem t182649_ok : checkTreeNode 12 85 13 [3,1,0,7,8,5,12,6,10,9,2] [] [] t182649 = true := by
  decide +kernel
def t182648 : CertTree := (.conflictDup 2 4 8 10)
theorem t182648_ok : checkTreeNode 12 85 13 [3,1,12,7,8,5,0,6,10,9,2] [] [] t182648 = true := by
  decide +kernel
def t182647 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182647_ok : checkTreeNode 12 85 13 [3,1,0,7,8,5,0,6,10,9,2] [12] [] t182647 = true := by
  decide +kernel
def t182521 : CertTree := (.conflictDup 4 6 8 11)
theorem t182521_ok : checkTreeNode 12 85 13 [3,1,0,6,12,5,11,10,8,7,2] [] [] t182521 = true := by
  decide +kernel
def t182520 : CertTree := (.conflictDup 2 4 7 9)
theorem t182520_ok : checkTreeNode 12 85 13 [3,1,12,6,0,5,11,10,8,7,2] [] [] t182520 = true := by
  decide +kernel
def t182519 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182519_ok : checkTreeNode 12 85 13 [3,1,0,6,0,5,11,10,8,7,2] [12] [] t182519 = true := by
  decide +kernel
def t182518 : CertTree := (.branch false t199775 [(2,t199776)])
theorem t182518_ok : checkTreeNode 12 85 13 [3,1,0,6,11,5,10,8,12,7,2] [] [] t182518 = true := by
  dsimp only [t182518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199775_ok,t199776_ok]
  decide +kernel
def t182517 : CertTree := (.conflictDup 2 4 6 8)
theorem t182517_ok : checkTreeNode 12 85 13 [3,1,12,6,11,5,10,8,0,7,2] [] [] t182517 = true := by
  decide +kernel
def t182516 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182516_ok : checkTreeNode 12 85 13 [3,1,0,6,11,5,10,8,0,7,2] [12] [] t182516 = true := by
  decide +kernel
def t182515 : CertTree := (.conflictDup 6 8 8 11)
theorem t182515_ok : checkTreeNode 12 85 13 [3,1,0,6,10,5,12,8,11,7,2] [] [] t182515 = true := by
  decide +kernel
def t182514 : CertTree := (.conflictDup 2 4 8 10)
theorem t182514_ok : checkTreeNode 12 85 13 [3,1,12,6,10,5,0,8,11,7,2] [] [] t182514 = true := by
  decide +kernel
def t182513 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182513_ok : checkTreeNode 12 85 13 [3,1,0,6,10,5,0,8,11,7,2] [12] [] t182513 = true := by
  decide +kernel
def t182512 : CertTree := (.conflictDup 3 6 7 9)
theorem t182512_ok : checkTreeNode 12 85 13 [3,1,0,6,11,5,8,10,12,7,2] [] [] t182512 = true := by
  decide +kernel
def t182511 : CertTree := (.conflictDup 2 4 6 8)
theorem t182511_ok : checkTreeNode 12 85 13 [3,1,12,6,11,5,8,10,0,7,2] [] [] t182511 = true := by
  decide +kernel
def t182510 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182510_ok : checkTreeNode 12 85 13 [3,1,0,6,11,5,8,10,0,7,2] [12] [] t182510 = true := by
  decide +kernel
def t182509 : CertTree := (.conflictDup 6 8 8 11)
theorem t182509_ok : checkTreeNode 12 85 13 [3,1,0,6,10,5,8,12,11,7,2] [] [] t182509 = true := by
  decide +kernel
def t182508 : CertTree := (.conflictDup 2 4 8 10)
theorem t182508_ok : checkTreeNode 12 85 13 [3,1,12,6,10,5,8,0,11,7,2] [] [] t182508 = true := by
  decide +kernel
def t182507 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182507_ok : checkTreeNode 12 85 13 [3,1,0,6,10,5,8,0,11,7,2] [12] [] t182507 = true := by
  decide +kernel
def t182506 : CertTree := (.conflictDup 3 6 8 11)
theorem t182506_ok : checkTreeNode 12 85 13 [3,1,0,6,10,5,8,11,12,7,2] [] [] t182506 = true := by
  decide +kernel
def t182505 : CertTree := (.conflictDup 1 4 6 8)
theorem t182505_ok : checkTreeNode 12 85 13 [3,1,12,6,10,5,8,11,0,7,2] [] [] t182505 = true := by
  decide +kernel
def t182504 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182504_ok : checkTreeNode 12 85 13 [3,1,0,6,10,5,8,11,0,7,2] [12] [] t182504 = true := by
  decide +kernel
def t182503 : CertTree := (.advance 4 6 t199774)
theorem t182503_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,12,10,11,7,2] [] [] t182503 = true := by
  dsimp only [t182503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199774_ok]
  decide +kernel
def t182502 : CertTree := (.conflictDup 2 4 8 10)
theorem t182502_ok : checkTreeNode 12 85 13 [3,1,12,6,8,5,0,10,11,7,2] [] [] t182502 = true := by
  decide +kernel
def t182501 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182501_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,0,10,11,7,2] [12] [] t182501 = true := by
  decide +kernel
def t182500 : CertTree := (.conflictDup 6 8 8 11)
theorem t182500_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,11,10,12,7,2] [] [] t182500 = true := by
  decide +kernel
def t182499 : CertTree := (.conflictDup 2 5 5 8)
theorem t182499_ok : checkTreeNode 12 85 13 [3,1,12,6,8,5,11,10,0,7,2] [] [] t182499 = true := by
  decide +kernel
def t182498 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182498_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,11,10,0,7,2] [12] [] t182498 = true := by
  decide +kernel
def t182497 : CertTree := (.conflictDup 4 7 7 9)
theorem t182497_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,10,12,11,7,2] [] [] t182497 = true := by
  decide +kernel
def t182496 : CertTree := (.conflictDup 2 4 8 10)
theorem t182496_ok : checkTreeNode 12 85 13 [3,1,12,6,8,5,10,0,11,7,2] [] [] t182496 = true := by
  decide +kernel
def t182495 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182495_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,10,0,11,7,2] [12] [] t182495 = true := by
  decide +kernel
def t182494 : CertTree := (.conflictDup 6 8 8 11)
theorem t182494_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,10,11,12,7,2] [] [] t182494 = true := by
  decide +kernel
def t182493 : CertTree := (.conflictDup 2 5 5 8)
theorem t182493_ok : checkTreeNode 12 85 13 [3,1,12,6,8,5,10,11,0,7,2] [] [] t182493 = true := by
  decide +kernel
def t182492 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182492_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,10,11,0,7,2] [12] [] t182492 = true := by
  decide +kernel
def t182491 : CertTree := (.conflictDup 4 6 8 11)
theorem t182491_ok : checkTreeNode 12 85 13 [3,1,0,6,12,5,9,11,7,8,2] [] [] t182491 = true := by
  decide +kernel
def t182490 : CertTree := (.conflictDup 2 4 7 9)
theorem t182490_ok : checkTreeNode 12 85 13 [3,1,12,6,0,5,9,11,7,8,2] [] [] t182490 = true := by
  decide +kernel
def t182489 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t182489_ok : checkTreeNode 12 85 13 [3,1,0,6,0,5,9,11,7,8,2] [12] [] t182489 = true := by
  decide +kernel
def t182488 : CertTree := (.conflictDup 5 7 7 9)
theorem t182488_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,12,10,7,9,2] [] [] t182488 = true := by
  decide +kernel
def t182487 : CertTree := (.conflictDup 2 4 8 11)
theorem t182487_ok : checkTreeNode 12 85 13 [3,1,12,6,8,5,0,10,7,9,2] [] [] t182487 = true := by
  decide +kernel
def t182486 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182486_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,0,10,7,9,2] [12] [] t182486 = true := by
  decide +kernel
def t182485 : CertTree := (.conflictDup 3 6 7 9)
theorem t182485_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,10,12,7,9,2] [] [] t182485 = true := by
  decide +kernel
def t182484 : CertTree := (.conflictDup 2 4 8 11)
theorem t182484_ok : checkTreeNode 12 85 13 [3,1,12,6,8,5,10,0,7,9,2] [] [] t182484 = true := by
  decide +kernel
def t182483 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t182483_ok : checkTreeNode 12 85 13 [3,1,0,6,8,5,10,0,7,9,2] [12] [] t182483 = true := by
  decide +kernel
def t182482 : CertTree := (.conflictDup 6 8 8 10)
theorem t182482_ok : checkTreeNode 12 85 13 [3,1,0,6,9,5,12,7,11,8,2] [] [] t182482 = true := by
  decide +kernel
def t182481 : CertTree := (.conflictDup 1 4 8 10)
theorem t182481_ok : checkTreeNode 12 85 13 [3,1,12,6,9,5,0,7,11,8,2] [] [] t182481 = true := by
  decide +kernel
def t182480 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182480_ok : checkTreeNode 12 85 13 [3,1,0,6,9,5,0,7,11,8,2] [12] [] t182480 = true := by
  decide +kernel
def t182479 : CertTree := (.conflictDup 3 6 8 10)
theorem t182479_ok : checkTreeNode 12 85 13 [3,1,0,6,9,5,11,7,12,8,2] [] [] t182479 = true := by
  decide +kernel
def t182478 : CertTree := (.conflictDup 2 4 6 8)
theorem t182478_ok : checkTreeNode 12 85 13 [3,1,12,6,9,5,11,7,0,8,2] [] [] t182478 = true := by
  decide +kernel
def t182477 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t182477_ok : checkTreeNode 12 85 13 [3,1,0,6,9,5,11,7,0,8,2] [12] [] t182477 = true := by
  decide +kernel
def t152336 : CertTree := (.conflictDup 6 8 8 10)
theorem t152336_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,11,6,9,8,2] [] [] t152336 = true := by
  decide +kernel
def t152335 : CertTree := (.conflictDup 3 6 7 10)
theorem t152335_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,0,6,9,8,2] [] [] t152335 = true := by
  decide +kernel
def t152334 : CertTree := (.conflictDup 1 4 8 11)
theorem t152334_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,0,6,9,8,2] [] [] t152334 = true := by
  decide +kernel
def t152333 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152333_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,0,6,9,8,2] [11] [] t152333 = true := by
  decide +kernel
def t152332 : CertTree := (.branch false t182653 [(2,t182654),(4,t182655)])
theorem t152332_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,6,11,8,2] [] [] t152332 = true := by
  dsimp only [t152332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182653_ok,t182654_ok,t182655_ok]
  decide +kernel
def t152331 : CertTree := (.branch false t182650 [(2,t182651),(8,t182652)])
theorem t152331_ok : checkTreeNode 12 85 12 [3,1,0,7,11,5,9,6,0,8,2] [] [] t152331 = true := by
  dsimp only [t152331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182650_ok,t182651_ok,t182652_ok]
  decide +kernel
def t152330 : CertTree := (.conflictDup 0 3 6 8)
theorem t152330_ok : checkTreeNode 12 85 12 [3,1,11,7,0,5,9,6,0,8,2] [] [] t152330 = true := by
  decide +kernel
def t152329 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152329_ok : checkTreeNode 12 85 12 [3,1,0,7,0,5,9,6,0,8,2] [11] [] t152329 = true := by
  decide +kernel
def t152328 : CertTree := (.conflictDup 3 6 8 11)
theorem t152328_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,0,6,11,8,2] [] [] t152328 = true := by
  decide +kernel
def t152327 : CertTree := (.conflictDup 3 5 5 7)
theorem t152327_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,11,6,0,8,2] [] [] t152327 = true := by
  decide +kernel
def t152326 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t152326_ok : checkTreeNode 12 85 12 [3,1,11,7,9,5,0,6,0,8,2] [] [] t152326 = true := by
  decide +kernel
def t152325 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152325_ok : checkTreeNode 12 85 12 [3,1,0,7,9,5,0,6,0,8,2] [11] [] t152325 = true := by
  decide +kernel
def t152324 : CertTree := (.branch false t182647 [(2,t182648),(6,t182649)])
theorem t152324_ok : checkTreeNode 12 85 12 [3,1,0,7,8,5,0,6,10,9,2] [] [] t152324 = true := by
  dsimp only [t152324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182647_ok,t182648_ok,t182649_ok]
  decide +kernel
def t152288 : CertTree := (.branch false t182519 [(2,t182520),(4,t182521)])
theorem t152288_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,11,10,8,7,2] [] [] t152288 = true := by
  dsimp only [t152288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182519_ok,t182520_ok,t182521_ok]
  decide +kernel
def t152287 : CertTree := (.conflictDup 3 5 8 11)
theorem t152287_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,0,10,8,7,2] [] [] t152287 = true := by
  decide +kernel
def t152286 : CertTree := (.conflictDup 2 4 8 11)
theorem t152286_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,0,10,8,7,2] [] [] t152286 = true := by
  decide +kernel
def t152285 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152285_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,0,10,8,7,2] [11] [] t152285 = true := by
  decide +kernel
def t152284 : CertTree := (.conflictDup 6 8 8 11)
theorem t152284_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,11,8,10,7,2] [] [] t152284 = true := by
  decide +kernel
def t152283 : CertTree := (.conflictDup 3 5 8 10)
theorem t152283_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,0,8,10,7,2] [] [] t152283 = true := by
  decide +kernel
def t152282 : CertTree := (.conflictDup 2 4 8 10)
theorem t152282_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,0,8,10,7,2] [] [] t152282 = true := by
  decide +kernel
def t152281 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152281_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,0,8,10,7,2] [11] [] t152281 = true := by
  decide +kernel
def t152280 : CertTree := (.conflictDup 6 8 8 10)
theorem t152280_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,10,8,11,7,2] [] [] t152280 = true := by
  decide +kernel
def t152279 : CertTree := (.branch false t182516 [(2,t182517),(8,t182518)])
theorem t152279_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,10,8,0,7,2] [] [] t152279 = true := by
  dsimp only [t152279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182516_ok,t182517_ok,t182518_ok]
  decide +kernel
def t152278 : CertTree := (.conflictDup 1 4 6 8)
theorem t152278_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,10,8,0,7,2] [] [] t152278 = true := by
  decide +kernel
def t152277 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152277_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,10,8,0,7,2] [11] [] t152277 = true := by
  decide +kernel
def t152276 : CertTree := (.branch false t182513 [(2,t182514),(6,t182515)])
theorem t152276_ok : checkTreeNode 12 85 12 [3,1,0,6,10,5,0,8,11,7,2] [] [] t152276 = true := by
  dsimp only [t152276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182513_ok,t182514_ok,t182515_ok]
  decide +kernel
def t152275 : CertTree := (.conflictDup 3 5 5 7)
theorem t152275_ok : checkTreeNode 12 85 12 [3,1,0,6,10,5,11,8,0,7,2] [] [] t152275 = true := by
  decide +kernel
def t152274 : CertTree := (.conflictDup 0 3 4 6)
theorem t152274_ok : checkTreeNode 12 85 12 [3,1,11,6,10,5,0,8,0,7,2] [] [] t152274 = true := by
  decide +kernel
def t152273 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152273_ok : checkTreeNode 12 85 12 [3,1,0,6,10,5,0,8,0,7,2] [11] [] t152273 = true := by
  decide +kernel
def t152272 : CertTree := (.conflictDup 6 8 8 11)
theorem t152272_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,8,11,10,7,2] [] [] t152272 = true := by
  decide +kernel
def t152271 : CertTree := (.conflictDup 3 5 8 10)
theorem t152271_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,8,0,10,7,2] [] [] t152271 = true := by
  decide +kernel
def t152270 : CertTree := (.conflictDup 2 4 8 10)
theorem t152270_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,8,0,10,7,2] [] [] t152270 = true := by
  decide +kernel
def t152269 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152269_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,8,0,10,7,2] [11] [] t152269 = true := by
  decide +kernel
def t152268 : CertTree := (.conflictDup 6 8 8 10)
theorem t152268_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,8,10,11,7,2] [] [] t152268 = true := by
  decide +kernel
def t152267 : CertTree := (.branch false t182510 [(2,t182511),(8,t182512)])
theorem t152267_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,8,10,0,7,2] [] [] t152267 = true := by
  dsimp only [t152267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182510_ok,t182511_ok,t182512_ok]
  decide +kernel
def t152266 : CertTree := (.conflictDup 1 4 6 8)
theorem t152266_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,8,10,0,7,2] [] [] t152266 = true := by
  decide +kernel
def t152265 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152265_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,8,10,0,7,2] [11] [] t152265 = true := by
  decide +kernel
def t152264 : CertTree := (.branch false t182507 [(2,t182508),(7,t182509)])
theorem t152264_ok : checkTreeNode 12 85 12 [3,1,0,6,10,5,8,0,11,7,2] [] [] t152264 = true := by
  dsimp only [t152264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182507_ok,t182508_ok,t182509_ok]
  decide +kernel
def t152263 : CertTree := (.branch false t182504 [(2,t182505),(8,t182506)])
theorem t152263_ok : checkTreeNode 12 85 12 [3,1,0,6,10,5,8,11,0,7,2] [] [] t152263 = true := by
  dsimp only [t152263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182504_ok,t182505_ok,t182506_ok]
  decide +kernel
def t152262 : CertTree := (.conflictDup 0 3 4 6)
theorem t152262_ok : checkTreeNode 12 85 12 [3,1,11,6,10,5,8,0,0,7,2] [] [] t152262 = true := by
  decide +kernel
def t152261 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152261_ok : checkTreeNode 12 85 12 [3,1,0,6,10,5,8,0,0,7,2] [11] [] t152261 = true := by
  decide +kernel
def t152260 : CertTree := (.branch false t182501 [(2,t182502),(6,t182503)])
theorem t152260_ok : checkTreeNode 12 85 12 [3,1,0,6,8,5,0,10,11,7,2] [] [] t152260 = true := by
  dsimp only [t152260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182501_ok,t182502_ok,t182503_ok]
  decide +kernel
def t152259 : CertTree := (.branch false t182498 [(2,t182499),(8,t182500)])
theorem t152259_ok : checkTreeNode 12 85 12 [3,1,0,6,8,5,11,10,0,7,2] [] [] t152259 = true := by
  dsimp only [t152259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182498_ok,t182499_ok,t182500_ok]
  decide +kernel
def t152258 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t152258_ok : checkTreeNode 12 85 12 [3,1,11,6,8,5,0,10,0,7,2] [] [] t152258 = true := by
  decide +kernel
def t152257 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152257_ok : checkTreeNode 12 85 12 [3,1,0,6,8,5,0,10,0,7,2] [11] [] t152257 = true := by
  decide +kernel
def t152256 : CertTree := (.branch false t182495 [(2,t182496),(7,t182497)])
theorem t152256_ok : checkTreeNode 12 85 12 [3,1,0,6,8,5,10,0,11,7,2] [] [] t152256 = true := by
  dsimp only [t152256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182495_ok,t182496_ok,t182497_ok]
  decide +kernel
def t152255 : CertTree := (.branch false t182492 [(2,t182493),(8,t182494)])
theorem t152255_ok : checkTreeNode 12 85 12 [3,1,0,6,8,5,10,11,0,7,2] [] [] t152255 = true := by
  dsimp only [t152255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182492_ok,t182493_ok,t182494_ok]
  decide +kernel
def t152254 : CertTree := (.conflictDup 0 3 5 7)
theorem t152254_ok : checkTreeNode 12 85 12 [3,1,11,6,8,5,10,0,0,7,2] [] [] t152254 = true := by
  decide +kernel
def t152253 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t152253_ok : checkTreeNode 12 85 12 [3,1,0,6,8,5,10,0,0,7,2] [11] [] t152253 = true := by
  decide +kernel
def t152252 : CertTree := (.conflictDup 5 7 7 9)
theorem t152252_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,11,9,7,8,2] [] [] t152252 = true := by
  decide +kernel
def t152251 : CertTree := (.conflictDup 3 5 8 11)
theorem t152251_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,0,9,7,8,2] [] [] t152251 = true := by
  decide +kernel
def t152250 : CertTree := (.conflictDup 2 4 8 11)
theorem t152250_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,0,9,7,8,2] [] [] t152250 = true := by
  decide +kernel
def t152249 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152249_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,0,9,7,8,2] [11] [] t152249 = true := by
  decide +kernel
def t152248 : CertTree := (.branch false t182489 [(2,t182490),(4,t182491)])
theorem t152248_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,9,11,7,8,2] [] [] t152248 = true := by
  dsimp only [t152248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182489_ok,t182490_ok,t182491_ok]
  decide +kernel
def t152247 : CertTree := (.conflictDup 3 5 8 11)
theorem t152247_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,9,0,7,8,2] [] [] t152247 = true := by
  decide +kernel
def t152246 : CertTree := (.conflictDup 2 4 8 11)
theorem t152246_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,9,0,7,8,2] [] [] t152246 = true := by
  decide +kernel
def t152245 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t152245_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,9,0,7,8,2] [11] [] t152245 = true := by
  decide +kernel
def t152244 : CertTree := (.conflictDup 6 8 8 11)
theorem t152244_ok : checkTreeNode 12 85 12 [3,1,0,6,9,5,8,11,7,10,2] [] [] t152244 = true := by
  decide +kernel
def t152243 : CertTree := (.conflictDup 1 3 9 11)
theorem t152243_ok : checkTreeNode 12 85 12 [3,1,11,6,9,5,8,0,7,10,2] [] [] t152243 = true := by
  decide +kernel
def t152242 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t152242_ok : checkTreeNode 12 85 12 [3,1,0,6,9,5,8,0,7,10,2] [11] [] t152242 = true := by
  decide +kernel
def t152241 : CertTree := (.branch false t182486 [(2,t182487),(6,t182488)])
theorem t152241_ok : checkTreeNode 12 85 12 [3,1,0,6,8,5,0,10,7,9,2] [] [] t152241 = true := by
  dsimp only [t152241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182486_ok,t182487_ok,t182488_ok]
  decide +kernel
def t152240 : CertTree := (.branch false t182483 [(2,t182484),(7,t182485)])
theorem t152240_ok : checkTreeNode 12 85 12 [3,1,0,6,8,5,10,0,7,9,2] [] [] t152240 = true := by
  dsimp only [t152240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182483_ok,t182484_ok,t182485_ok]
  decide +kernel
def t152239 : CertTree := (.conflictDup 5 7 7 9)
theorem t152239_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,11,7,9,8,2] [] [] t152239 = true := by
  decide +kernel
def t152238 : CertTree := (.conflictDup 3 5 8 10)
theorem t152238_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,0,7,9,8,2] [] [] t152238 = true := by
  decide +kernel
def t152237 : CertTree := (.conflictDup 2 4 8 10)
theorem t152237_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,0,7,9,8,2] [] [] t152237 = true := by
  decide +kernel
def t152236 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t152236_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,0,7,9,8,2] [11] [] t152236 = true := by
  decide +kernel
def t152235 : CertTree := (.conflictDup 5 8 8 11)
theorem t152235_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,9,7,11,8,2] [] [] t152235 = true := by
  decide +kernel
def t152234 : CertTree := (.conflictDup 4 6 6 8)
theorem t152234_ok : checkTreeNode 12 85 12 [3,1,0,6,11,5,9,7,0,8,2] [] [] t152234 = true := by
  decide +kernel
def t152233 : CertTree := (.conflictDup 0 4 5 8)
theorem t152233_ok : checkTreeNode 12 85 12 [3,1,11,6,0,5,9,7,0,8,2] [] [] t152233 = true := by
  decide +kernel
def t152232 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t152232_ok : checkTreeNode 12 85 12 [3,1,0,6,0,5,9,7,0,8,2] [11] [] t152232 = true := by
  decide +kernel
def t152231 : CertTree := (.branch false t182480 [(2,t182481),(6,t182482)])
theorem t152231_ok : checkTreeNode 12 85 12 [3,1,0,6,9,5,0,7,11,8,2] [] [] t152231 = true := by
  dsimp only [t152231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182480_ok,t182481_ok,t182482_ok]
  decide +kernel
def t152230 : CertTree := (.branch false t182477 [(2,t182478),(8,t182479)])
theorem t152230_ok : checkTreeNode 12 85 12 [3,1,0,6,9,5,11,7,0,8,2] [] [] t152230 = true := by
  dsimp only [t152230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182477_ok,t182478_ok,t182479_ok]
  decide +kernel
def t152229 : CertTree := (.conflictDup 0 3 3 5)
theorem t152229_ok : checkTreeNode 12 85 12 [3,1,11,6,9,5,0,7,0,8,2] [] [] t152229 = true := by
  decide +kernel
def t152228 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t152228_ok : checkTreeNode 12 85 12 [3,1,0,6,9,5,0,7,0,8,2] [11] [] t152228 = true := by
  decide +kernel
def t112690 : CertTree := (.branch false t152333 [(2,t152334),(4,t152335),(6,t152336)])
theorem t112690_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,6,9,8,2] [] [] t112690 = true := by
  dsimp only [t112690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152333_ok,t152334_ok,t152335_ok,t152336_ok]
  decide +kernel
def t112689 : CertTree := (.branch false t152329 [(2,t152330),(4,t152331),(8,t152332)])
theorem t112689_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,9,6,0,8,2] [] [] t112689 = true := by
  dsimp only [t112689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152329_ok,t152330_ok,t152331_ok,t152332_ok]
  decide +kernel
def t112688 : CertTree := (.branch false t152325 [(2,t152326),(6,t152327),(8,t152328)])
theorem t112688_ok : checkTreeNode 12 85 11 [3,1,0,7,9,5,0,6,0,8,2] [] [] t112688 = true := by
  dsimp only [t112688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152325_ok,t152326_ok,t152327_ok,t152328_ok]
  decide +kernel
def t112687 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t112687_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,10,6,8,9,2] [] [] t112687 = true := by
  decide +kernel
def t112686 : CertTree := (.conflictDup 3 5 8 10)
theorem t112686_ok : checkTreeNode 12 85 11 [3,1,0,7,10,5,0,6,8,9,2] [] [] t112686 = true := by
  decide +kernel
def t112685 : CertTree := (.conflictDup 1 3 9 11)
theorem t112685_ok : checkTreeNode 12 85 11 [3,1,10,7,0,5,0,6,8,9,2] [] [] t112685 = true := by
  decide +kernel
def t112684 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112684_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,0,6,8,9,2] [10] [] t112684 = true := by
  decide +kernel
def t112683 : CertTree := (.conflictDup 5 8 8 10)
theorem t112683_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,8,6,10,9,2] [] [] t112683 = true := by
  decide +kernel
def t112682 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t112682_ok : checkTreeNode 12 85 11 [3,1,0,7,10,5,8,6,0,9,2] [] [] t112682 = true := by
  decide +kernel
def t112681 : CertTree := (.conflictDup 1 3 9 11)
theorem t112681_ok : checkTreeNode 12 85 11 [3,1,10,7,0,5,8,6,0,9,2] [] [] t112681 = true := by
  decide +kernel
def t112680 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t112680_ok : checkTreeNode 12 85 11 [3,1,0,7,0,5,8,6,0,9,2] [10] [] t112680 = true := by
  decide +kernel
def t112679 : CertTree := (.advance 9 11 t152324)
theorem t112679_ok : checkTreeNode 12 85 11 [3,1,0,7,8,5,0,6,10,9,2] [] [] t112679 = true := by
  dsimp only [t112679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152324_ok]
  decide +kernel
def t112678 : CertTree := (.conflictDup 3 5 5 7)
theorem t112678_ok : checkTreeNode 12 85 11 [3,1,0,7,8,5,10,6,0,9,2] [] [] t112678 = true := by
  decide +kernel
def t112677 : CertTree := (.conflictDup 1 3 9 11)
theorem t112677_ok : checkTreeNode 12 85 11 [3,1,10,7,8,5,0,6,0,9,2] [] [] t112677 = true := by
  decide +kernel
def t112676 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t112676_ok : checkTreeNode 12 85 11 [3,1,0,7,8,5,0,6,0,9,2] [10] [] t112676 = true := by
  decide +kernel
def t112675 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t112675_ok : checkTreeNode 12 85 11 [3,1,7,0,0,5,0,6,9,10,2] [] [] t112675 = true := by
  decide +kernel
def t112674 : CertTree := (.conflictDup 5 7 7 9)
theorem t112674_ok : checkTreeNode 12 85 11 [3,1,7,0,0,5,10,6,9,0,2] [] [] t112674 = true := by
  decide +kernel
def t112673 : CertTree := (.conflictDup 4 6 7 9)
theorem t112673_ok : checkTreeNode 12 85 11 [3,1,7,0,10,5,0,6,9,0,2] [] [] t112673 = true := by
  decide +kernel
def t112672 : CertTree := (.dual 10000 [(64,p 0xb96a48b520990730f18a40c51852882942),(1019,p 0x2e5a922d482641cc3c62902946),(63,p 0x172d492641cc3c62902946),(128,p 0xb96a49120e61e2948),(382,p 0xb96a4911ce61a2948),(382,p 0x16a50739c314a),(64,p 0x14a50739c314a),(382,p 0x14a50739c294a)] [])
theorem t112672_ok : checkTreeNode 12 85 11 [3,1,7,10,0,5,0,6,9,0,2] [] [] t112672 = true := by
  decide +kernel
def t112671 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t112671_ok : checkTreeNode 12 85 11 [3,1,7,0,0,5,0,6,9,0,2] [10] [] t112671 = true := by
  decide +kernel
def t112577 : CertTree := (.branch false t152285 [(2,t152286),(4,t152287),(6,t152288)])
theorem t112577_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,0,10,8,7,2] [] [] t112577 = true := by
  dsimp only [t112577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152285_ok,t152286_ok,t152287_ok,t152288_ok]
  decide +kernel
def t112576 : CertTree := (.conflictDup 5 7 8 10)
theorem t112576_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,10,0,8,7,2] [] [] t112576 = true := by
  decide +kernel
def t112575 : CertTree := (.conflictDup 4 6 8 10)
theorem t112575_ok : checkTreeNode 12 85 11 [3,1,0,6,10,5,0,0,8,7,2] [] [] t112575 = true := by
  decide +kernel
def t112574 : CertTree := (.conflictDup 1 4 8 11)
theorem t112574_ok : checkTreeNode 12 85 11 [3,1,10,6,0,5,0,0,8,7,2] [] [] t112574 = true := by
  decide +kernel
def t112573 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t112573_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,0,0,8,7,2] [10] [] t112573 = true := by
  decide +kernel
def t112572 : CertTree := (.branch false t152281 [(2,t152282),(4,t152283),(6,t152284)])
theorem t112572_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,0,8,10,7,2] [] [] t112572 = true := by
  dsimp only [t112572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152281_ok,t152282_ok,t152283_ok,t152284_ok]
  decide +kernel
def t112571 : CertTree := (.branch false t152277 [(2,t152278),(4,t152279),(8,t152280)])
theorem t112571_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,10,8,0,7,2] [] [] t112571 = true := by
  dsimp only [t112571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152277_ok,t152278_ok,t152279_ok,t152280_ok]
  decide +kernel
def t112570 : CertTree := (.branch false t152273 [(2,t152274),(6,t152275),(8,t152276)])
theorem t112570_ok : checkTreeNode 12 85 11 [3,1,0,6,10,5,0,8,0,7,2] [] [] t112570 = true := by
  dsimp only [t112570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152273_ok,t152274_ok,t152275_ok,t152276_ok]
  decide +kernel
def t112569 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t112569_ok : checkTreeNode 12 85 11 [3,1,10,6,0,5,0,8,0,7,2] [] [] t112569 = true := by
  decide +kernel
def t112568 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112568_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,0,8,0,7,2] [10] [] t112568 = true := by
  decide +kernel
def t112567 : CertTree := (.branch false t152269 [(2,t152270),(4,t152271),(7,t152272)])
theorem t112567_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,8,0,10,7,2] [] [] t112567 = true := by
  dsimp only [t112567, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152269_ok,t152270_ok,t152271_ok,t152272_ok]
  decide +kernel
def t112566 : CertTree := (.branch false t152265 [(2,t152266),(4,t152267),(8,t152268)])
theorem t112566_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,8,10,0,7,2] [] [] t112566 = true := by
  dsimp only [t112566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152265_ok,t152266_ok,t152267_ok,t152268_ok]
  decide +kernel
def t112565 : CertTree := (.branch false t152261 [(2,t152262),(7,t152263),(8,t152264)])
theorem t112565_ok : checkTreeNode 12 85 11 [3,1,0,6,10,5,8,0,0,7,2] [] [] t112565 = true := by
  dsimp only [t112565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152261_ok,t152262_ok,t152263_ok,t152264_ok]
  decide +kernel
def t112564 : CertTree := (.dual 3 [(1,p 0x5d121071a2948)] [])
theorem t112564_ok : checkTreeNode 12 85 11 [3,1,10,6,0,5,8,0,0,7,2] [] [] t112564 = true := by
  decide +kernel
def t112563 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112563_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,8,0,0,7,2] [10] [] t112563 = true := by
  decide +kernel
def t112562 : CertTree := (.conflictDup 3 6 8 11)
theorem t112562_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,0,10,7,2] [] [] t112562 = true := by
  decide +kernel
def t112561 : CertTree := (.branch false t152257 [(2,t152258),(6,t152259),(8,t152260)])
theorem t112561_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,10,0,7,2] [] [] t112561 = true := by
  dsimp only [t112561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152257_ok,t152258_ok,t152259_ok,t152260_ok]
  decide +kernel
def t112560 : CertTree := (.branch false t152253 [(2,t152254),(7,t152255),(8,t152256)])
theorem t112560_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,10,0,0,7,2] [] [] t112560 = true := by
  dsimp only [t112560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152253_ok,t152254_ok,t152255_ok,t152256_ok]
  decide +kernel
def t112559 : CertTree := (.conflictDup 0 3 3 5)
theorem t112559_ok : checkTreeNode 12 85 11 [3,1,10,6,8,5,0,0,0,7,2] [] [] t112559 = true := by
  decide +kernel
def t112558 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112558_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,0,0,7,2] [10] [] t112558 = true := by
  decide +kernel
def t112557 : CertTree := (.branch false t152249 [(2,t152250),(4,t152251),(6,t152252)])
theorem t112557_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,0,9,7,8,2] [] [] t112557 = true := by
  dsimp only [t112557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152249_ok,t152250_ok,t152251_ok,t152252_ok]
  decide +kernel
def t112556 : CertTree := (.branch false t152245 [(2,t152246),(4,t152247),(7,t152248)])
theorem t112556_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,9,0,7,8,2] [] [] t112556 = true := by
  dsimp only [t112556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152245_ok,t152246_ok,t152247_ok,t152248_ok]
  decide +kernel
def t112555 : CertTree := (.conflictDup 6 8 8 11)
theorem t112555_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,10,8,7,9,2] [] [] t112555 = true := by
  decide +kernel
def t112554 : CertTree := (.conflictDup 3 5 8 10)
theorem t112554_ok : checkTreeNode 12 85 11 [3,1,0,6,10,5,0,8,7,9,2] [] [] t112554 = true := by
  decide +kernel
def t112553 : CertTree := (.conflictDup 1 3 9 11)
theorem t112553_ok : checkTreeNode 12 85 11 [3,1,10,6,0,5,0,8,7,9,2] [] [] t112553 = true := by
  decide +kernel
def t112552 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112552_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,0,8,7,9,2] [10] [] t112552 = true := by
  decide +kernel
def t112551 : CertTree := (.conflictDup 6 8 8 11)
theorem t112551_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,8,10,7,9,2] [] [] t112551 = true := by
  decide +kernel
def t112550 : CertTree := (.conflictDup 3 5 8 10)
theorem t112550_ok : checkTreeNode 12 85 11 [3,1,0,6,10,5,8,0,7,9,2] [] [] t112550 = true := by
  decide +kernel
def t112549 : CertTree := (.conflictDup 1 3 9 11)
theorem t112549_ok : checkTreeNode 12 85 11 [3,1,10,6,0,5,8,0,7,9,2] [] [] t112549 = true := by
  decide +kernel
def t112548 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t112548_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,8,0,7,9,2] [10] [] t112548 = true := by
  decide +kernel
def t112547 : CertTree := (.branch false t152242 [(2,t152243),(7,t152244)])
theorem t112547_ok : checkTreeNode 12 85 11 [3,1,0,6,9,5,8,0,7,10,2] [] [] t112547 = true := by
  dsimp only [t112547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152242_ok,t152243_ok,t152244_ok]
  decide +kernel
def t112546 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t112546_ok : checkTreeNode 12 85 11 [3,1,0,6,9,5,8,10,7,0,2] [] [] t112546 = true := by
  decide +kernel
def t112545 : CertTree := (.conflictDup 0 3 4 6)
theorem t112545_ok : checkTreeNode 12 85 11 [3,1,10,6,9,5,8,0,7,0,2] [] [] t112545 = true := by
  decide +kernel
def t112544 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112544_ok : checkTreeNode 12 85 11 [3,1,0,6,9,5,8,0,7,0,2] [10] [] t112544 = true := by
  decide +kernel
def t112543 : CertTree := (.advance 9 11 t152241)
theorem t112543_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,10,7,9,2] [] [] t112543 = true := by
  dsimp only [t112543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152241_ok]
  decide +kernel
def t112542 : CertTree := (.advance 9 11 t152240)
theorem t112542_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,10,0,7,9,2] [] [] t112542 = true := by
  dsimp only [t112542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152240_ok]
  decide +kernel
def t112541 : CertTree := (.conflictDup 1 3 9 11)
theorem t112541_ok : checkTreeNode 12 85 11 [3,1,10,6,8,5,0,0,7,9,2] [] [] t112541 = true := by
  decide +kernel
def t112540 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112540_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,0,7,9,2] [10] [] t112540 = true := by
  decide +kernel
def t112539 : CertTree := (.conflictDup 3 6 8 11)
theorem t112539_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,9,7,10,2] [] [] t112539 = true := by
  decide +kernel
def t112538 : CertTree := (.conflictDup 3 6 6 8)
theorem t112538_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,10,9,7,0,2] [] [] t112538 = true := by
  decide +kernel
def t112537 : CertTree := (.conflictDup 2 4 7 9)
theorem t112537_ok : checkTreeNode 12 85 11 [3,1,10,6,8,5,0,9,7,0,2] [] [] t112537 = true := by
  decide +kernel
def t112536 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112536_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,9,7,0,2] [10] [] t112536 = true := by
  decide +kernel
def t112535 : CertTree := (.branch false t152236 [(2,t152237),(4,t152238),(6,t152239)])
theorem t112535_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,0,7,9,8,2] [] [] t112535 = true := by
  dsimp only [t112535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152236_ok,t152237_ok,t152238_ok,t152239_ok]
  decide +kernel
def t112534 : CertTree := (.branch false t152232 [(2,t152233),(4,t152234),(8,t152235)])
theorem t112534_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,9,7,0,8,2] [] [] t112534 = true := by
  dsimp only [t112534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152232_ok,t152233_ok,t152234_ok,t152235_ok]
  decide +kernel
def t112533 : CertTree := (.branch false t152228 [(2,t152229),(6,t152230),(8,t152231)])
theorem t112533_ok : checkTreeNode 12 85 11 [3,1,0,6,9,5,0,7,0,8,2] [] [] t112533 = true := by
  dsimp only [t112533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152228_ok,t152229_ok,t152230_ok,t152231_ok]
  decide +kernel
def t112532 : CertTree := (.conflictDup 6 8 8 10)
theorem t112532_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,10,7,8,9,2] [] [] t112532 = true := by
  decide +kernel
def t112531 : CertTree := (.conflictDup 4 6 7 9)
theorem t112531_ok : checkTreeNode 12 85 11 [3,1,0,6,10,5,0,7,8,9,2] [] [] t112531 = true := by
  decide +kernel
def t112530 : CertTree := (.conflictDup 1 3 9 11)
theorem t112530_ok : checkTreeNode 12 85 11 [3,1,10,6,0,5,0,7,8,9,2] [] [] t112530 = true := by
  decide +kernel
def t112529 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t112529_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,0,7,8,9,2] [10] [] t112529 = true := by
  decide +kernel
def t112528 : CertTree := (.dual 10002 [(556,p 0x22394824418820c2),(555,p 0x1e394824418820c2),(556,p 0x1e314824418820c2)] [])
theorem t112528_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,8,7,10,9,2] [] [] t112528 = true := by
  decide +kernel
def t112527 : CertTree := (.conflictDup 4 6 6 8)
theorem t112527_ok : checkTreeNode 12 85 11 [3,1,0,6,10,5,8,7,0,9,2] [] [] t112527 = true := by
  decide +kernel
def t112526 : CertTree := (.conflictDup 1 3 9 11)
theorem t112526_ok : checkTreeNode 12 85 11 [3,1,10,6,0,5,8,7,0,9,2] [] [] t112526 = true := by
  decide +kernel
def t112525 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t112525_ok : checkTreeNode 12 85 11 [3,1,0,6,0,5,8,7,0,9,2] [10] [] t112525 = true := by
  decide +kernel
def t112524 : CertTree := (.conflictDup 3 6 8 10)
theorem t112524_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,7,10,9,2] [] [] t112524 = true := by
  decide +kernel
def t112523 : CertTree := (.dual 9998 [(556,p 0x172d2816938b4984a4a34618830c2),(277,p 0xb96940b49c4a4c34618830c2)] [])
theorem t112523_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,10,7,0,9,2] [] [] t112523 = true := by
  decide +kernel
def t112522 : CertTree := (.conflictDup 1 3 9 11)
theorem t112522_ok : checkTreeNode 12 85 11 [3,1,10,6,8,5,0,7,0,9,2] [] [] t112522 = true := by
  decide +kernel
def t112521 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t112521_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,7,0,9,2] [10] [] t112521 = true := by
  decide +kernel
def t112520 : CertTree := (.conflictDup 3 6 8 10)
theorem t112520_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,7,9,10,2] [] [] t112520 = true := by
  decide +kernel
def t112519 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112519_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,10,7,9,0,2] [] [] t112519 = true := by
  decide +kernel
def t112518 : CertTree := (.conflictDup 2 4 7 9)
theorem t112518_ok : checkTreeNode 12 85 11 [3,1,10,6,8,5,0,7,9,0,2] [] [] t112518 = true := by
  decide +kernel
def t112517 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112517_ok : checkTreeNode 12 85 11 [3,1,0,6,8,5,0,7,9,0,2] [10] [] t112517 = true := by
  decide +kernel
def t74074 : CertTree := (.advance 9 11 t112690)
theorem t74074_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,6,9,8,2] [] [] t74074 = true := by
  dsimp only [t74074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112690_ok]
  decide +kernel
def t74073 : CertTree := (.advance 9 11 t112689)
theorem t74073_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,9,6,0,8,2] [] [] t74073 = true := by
  dsimp only [t74073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112689_ok]
  decide +kernel
def t74072 : CertTree := (.advance 9 11 t112688)
theorem t74072_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,0,6,0,8,2] [] [] t74072 = true := by
  dsimp only [t74072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112688_ok]
  decide +kernel
def t74071 : CertTree := (.conflictDup 1 3 9 11)
theorem t74071_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,0,6,0,8,2] [] [] t74071 = true := by
  decide +kernel
def t74070 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t74070_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,6,0,8,2] [9] [] t74070 = true := by
  decide +kernel
def t74069 : CertTree := (.branch false t112684 [(2,t112685),(4,t112686),(6,t112687)])
theorem t74069_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,6,8,9,2] [] [] t74069 = true := by
  dsimp only [t74069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112684_ok,t112685_ok,t112686_ok,t112687_ok]
  decide +kernel
def t74068 : CertTree := (.conflictDup 5 7 7 9)
theorem t74068_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,9,6,8,0,2] [] [] t74068 = true := by
  decide +kernel
def t74067 : CertTree := (.conflictDup 4 6 7 9)
theorem t74067_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,0,6,8,0,2] [] [] t74067 = true := by
  decide +kernel
def t74066 : CertTree := (.dual 10003 [(426,p 0xb96a48b520990730f18a40c51862882942),(106,p 0xb96a49120e61a3148),(1596,p 0xb96a49120e61a2948),(106,p 0x16a51120e61a2948),(213,p 0x16a50739c294a)] [])
theorem t74066_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,0,6,8,0,2] [] [] t74066 = true := by
  decide +kernel
def t74065 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74065_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,0,6,8,0,2] [9] [] t74065 = true := by
  decide +kernel
def t74064 : CertTree := (.branch false t112680 [(2,t112681),(4,t112682),(8,t112683)])
theorem t74064_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,8,6,0,9,2] [] [] t74064 = true := by
  dsimp only [t74064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112680_ok,t112681_ok,t112682_ok,t112683_ok]
  decide +kernel
def t74063 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74063_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,8,6,9,0,2] [] [] t74063 = true := by
  decide +kernel
def t74062 : CertTree := (.conflictDup 4 6 6 8)
theorem t74062_ok : checkTreeNode 12 85 10 [3,1,0,7,9,5,8,6,0,0,2] [] [] t74062 = true := by
  decide +kernel
def t74061 : CertTree := (.conflictDup 0 3 5 7)
theorem t74061_ok : checkTreeNode 12 85 10 [3,1,9,7,0,5,8,6,0,0,2] [] [] t74061 = true := by
  decide +kernel
def t74060 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t74060_ok : checkTreeNode 12 85 10 [3,1,0,7,0,5,8,6,0,0,2] [9] [] t74060 = true := by
  decide +kernel
def t74059 : CertTree := (.branch false t112676 [(2,t112677),(6,t112678),(8,t112679)])
theorem t74059_ok : checkTreeNode 12 85 10 [3,1,0,7,8,5,0,6,0,9,2] [] [] t74059 = true := by
  dsimp only [t74059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112676_ok,t112677_ok,t112678_ok,t112679_ok]
  decide +kernel
def t74058 : CertTree := (.conflictDup 3 5 7 9)
theorem t74058_ok : checkTreeNode 12 85 10 [3,1,0,7,8,5,0,6,9,0,2] [] [] t74058 = true := by
  decide +kernel
def t74057 : CertTree := (.conflictDup 3 5 6 8)
theorem t74057_ok : checkTreeNode 12 85 10 [3,1,0,7,8,5,9,6,0,0,2] [] [] t74057 = true := by
  decide +kernel
def t74056 : CertTree := (.conflictDup 0 3 4 6)
theorem t74056_ok : checkTreeNode 12 85 10 [3,1,9,7,8,5,0,6,0,0,2] [] [] t74056 = true := by
  decide +kernel
def t74055 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t74055_ok : checkTreeNode 12 85 10 [3,1,0,7,8,5,0,6,0,0,2] [9] [] t74055 = true := by
  decide +kernel
def t74054 : CertTree := (.conflictDup 0 3 9 11)
theorem t74054_ok : checkTreeNode 12 85 10 [3,1,7,0,0,5,0,6,0,9,2] [] [] t74054 = true := by
  decide +kernel
def t74053 : CertTree := (.branch false t112671 [(3,t112672),(4,t112673),(6,t112674),(9,t112675)])
theorem t74053_ok : checkTreeNode 12 85 10 [3,1,7,0,0,5,0,6,9,0,2] [] [] t74053 = true := by
  dsimp only [t74053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112671_ok,t112672_ok,t112673_ok,t112674_ok,t112675_ok]
  decide +kernel
def t74052 : CertTree := (.dual 4 [(1,p 0x2e992940d24420c2104),(1,p 0x1725291a2108)] [])
theorem t74052_ok : checkTreeNode 12 85 10 [3,1,7,0,0,5,9,6,0,0,2] [] [] t74052 = true := by
  decide +kernel
def t74051 : CertTree := (.dual 10001 [(625,p 0x175cb4a0992730839468c41862082902),(938,p 0xba64a504473982108),(2187,p 0xb92948739c2108)] [])
theorem t74051_ok : checkTreeNode 12 85 10 [3,1,7,0,9,5,0,6,0,0,2] [] [] t74051 = true := by
  decide +kernel
def t74050 : CertTree := (.dual 10003 [(426,p 0x175cb4a0990730f18a40c51862882942),(106,p 0x2eb92941120e61a3148),(1596,p 0x2eb92941120e61a2948),(106,p 0x2e992941120e61a2948),(213,p 0x16a50739c294a)] [])
theorem t74050_ok : checkTreeNode 12 85 10 [3,1,7,9,0,5,0,6,0,0,2] [] [] t74050 = true := by
  decide +kernel
def t74049 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t74049_ok : checkTreeNode 12 85 10 [3,1,7,0,0,5,0,6,0,0,2] [9] [] t74049 = true := by
  decide +kernel
def t73920 : CertTree := (.branch false t112573 [(2,t112574),(4,t112575),(6,t112576),(7,t112577)])
theorem t73920_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,0,8,7,2] [] [] t73920 = true := by
  dsimp only [t73920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112573_ok,t112574_ok,t112575_ok,t112576_ok,t112577_ok]
  decide +kernel
def t73919 : CertTree := (.branch false t112568 [(2,t112569),(4,t112570),(6,t112571),(8,t112572)])
theorem t73919_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,8,0,7,2] [] [] t73919 = true := by
  dsimp only [t73919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112568_ok,t112569_ok,t112570_ok,t112571_ok,t112572_ok]
  decide +kernel
def t73918 : CertTree := (.branch false t112563 [(2,t112564),(4,t112565),(7,t112566),(8,t112567)])
theorem t73918_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,8,0,0,7,2] [] [] t73918 = true := by
  dsimp only [t73918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112563_ok,t112564_ok,t112565_ok,t112566_ok,t112567_ok]
  decide +kernel
def t73917 : CertTree := (.branch false t112558 [(2,t112559),(6,t112560),(7,t112561),(8,t112562)])
theorem t73917_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,0,0,0,7,2] [] [] t73917 = true := by
  dsimp only [t73917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112558_ok,t112559_ok,t112560_ok,t112561_ok,t112562_ok]
  decide +kernel
def t73916 : CertTree := (.advance 9 11 t112557)
theorem t73916_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,9,7,8,2] [] [] t73916 = true := by
  dsimp only [t73916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112557_ok]
  decide +kernel
def t73915 : CertTree := (.advance 9 11 t112556)
theorem t73915_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,9,0,7,8,2] [] [] t73915 = true := by
  dsimp only [t73915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112556_ok]
  decide +kernel
def t73914 : CertTree := (.conflictDup 3 5 8 10)
theorem t73914_ok : checkTreeNode 12 85 10 [3,1,0,6,9,5,0,0,7,8,2] [] [] t73914 = true := by
  decide +kernel
def t73913 : CertTree := (.conflictDup 1 3 9 11)
theorem t73913_ok : checkTreeNode 12 85 10 [3,1,9,6,0,5,0,0,7,8,2] [] [] t73913 = true := by
  decide +kernel
def t73912 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t73912_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,0,7,8,2] [9] [] t73912 = true := by
  decide +kernel
def t73911 : CertTree := (.branch false t112552 [(2,t112553),(4,t112554),(6,t112555)])
theorem t73911_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,8,7,9,2] [] [] t73911 = true := by
  dsimp only [t73911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112552_ok,t112553_ok,t112554_ok,t112555_ok]
  decide +kernel
def t73910 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73910_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,9,8,7,0,2] [] [] t73910 = true := by
  decide +kernel
def t73909 : CertTree := (.conflictDup 3 5 7 9)
theorem t73909_ok : checkTreeNode 12 85 10 [3,1,0,6,9,5,0,8,7,0,2] [] [] t73909 = true := by
  decide +kernel
def t73908 : CertTree := (.conflictDup 2 4 7 9)
theorem t73908_ok : checkTreeNode 12 85 10 [3,1,9,6,0,5,0,8,7,0,2] [] [] t73908 = true := by
  decide +kernel
def t73907 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t73907_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,8,7,0,2] [9] [] t73907 = true := by
  decide +kernel
def t73906 : CertTree := (.branch false t112548 [(2,t112549),(4,t112550),(7,t112551)])
theorem t73906_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,8,0,7,9,2] [] [] t73906 = true := by
  dsimp only [t73906, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112548_ok,t112549_ok,t112550_ok,t112551_ok]
  decide +kernel
def t73905 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73905_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,8,9,7,0,2] [] [] t73905 = true := by
  decide +kernel
def t73904 : CertTree := (.branch false t112544 [(2,t112545),(7,t112546),(9,t112547)])
theorem t73904_ok : checkTreeNode 12 85 10 [3,1,0,6,9,5,8,0,7,0,2] [] [] t73904 = true := by
  dsimp only [t73904, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112544_ok,t112545_ok,t112546_ok,t112547_ok]
  decide +kernel
def t73903 : CertTree := (.conflictDup 0 3 5 7)
theorem t73903_ok : checkTreeNode 12 85 10 [3,1,9,6,0,5,8,0,7,0,2] [] [] t73903 = true := by
  decide +kernel
def t73902 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t73902_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,8,0,7,0,2] [9] [] t73902 = true := by
  decide +kernel
def t73901 : CertTree := (.branch false t112540 [(2,t112541),(6,t112542),(7,t112543)])
theorem t73901_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,0,0,7,9,2] [] [] t73901 = true := by
  dsimp only [t73901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112540_ok,t112541_ok,t112542_ok,t112543_ok]
  decide +kernel
def t73900 : CertTree := (.branch false t112536 [(2,t112537),(6,t112538),(9,t112539)])
theorem t73900_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,0,9,7,0,2] [] [] t73900 = true := by
  dsimp only [t73900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112536_ok,t112537_ok,t112538_ok,t112539_ok]
  decide +kernel
def t73899 : CertTree := (.conflictDup 3 5 5 7)
theorem t73899_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,9,0,7,0,2] [] [] t73899 = true := by
  decide +kernel
def t73898 : CertTree := (.conflictDup 0 3 4 6)
theorem t73898_ok : checkTreeNode 12 85 10 [3,1,9,6,8,5,0,0,7,0,2] [] [] t73898 = true := by
  decide +kernel
def t73897 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73897_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,0,0,7,0,2] [9] [] t73897 = true := by
  decide +kernel
def t73896 : CertTree := (.advance 9 11 t112535)
theorem t73896_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,7,9,8,2] [] [] t73896 = true := by
  dsimp only [t73896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112535_ok]
  decide +kernel
def t73895 : CertTree := (.advance 9 11 t112534)
theorem t73895_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,9,7,0,8,2] [] [] t73895 = true := by
  dsimp only [t73895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112534_ok]
  decide +kernel
def t73894 : CertTree := (.advance 9 11 t112533)
theorem t73894_ok : checkTreeNode 12 85 10 [3,1,0,6,9,5,0,7,0,8,2] [] [] t73894 = true := by
  dsimp only [t73894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112533_ok]
  decide +kernel
def t73893 : CertTree := (.conflictDup 1 3 9 11)
theorem t73893_ok : checkTreeNode 12 85 10 [3,1,9,6,0,5,0,7,0,8,2] [] [] t73893 = true := by
  decide +kernel
def t73892 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t73892_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,7,0,8,2] [9] [] t73892 = true := by
  decide +kernel
def t73891 : CertTree := (.branch false t112529 [(2,t112530),(4,t112531),(6,t112532)])
theorem t73891_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,7,8,9,2] [] [] t73891 = true := by
  dsimp only [t73891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112529_ok,t112530_ok,t112531_ok,t112532_ok]
  decide +kernel
def t73890 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73890_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,9,7,8,0,2] [] [] t73890 = true := by
  decide +kernel
def t73889 : CertTree := (.conflictDup 3 5 7 9)
theorem t73889_ok : checkTreeNode 12 85 10 [3,1,0,6,9,5,0,7,8,0,2] [] [] t73889 = true := by
  decide +kernel
def t73888 : CertTree := (.conflictDup 2 4 7 9)
theorem t73888_ok : checkTreeNode 12 85 10 [3,1,9,6,0,5,0,7,8,0,2] [] [] t73888 = true := by
  decide +kernel
def t73887 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t73887_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,0,7,8,0,2] [9] [] t73887 = true := by
  decide +kernel
def t73886 : CertTree := (.branch false t112525 [(2,t112526),(4,t112527),(8,t112528)])
theorem t73886_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,8,7,0,9,2] [] [] t73886 = true := by
  dsimp only [t73886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112525_ok,t112526_ok,t112527_ok,t112528_ok]
  decide +kernel
def t73885 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t73885_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,8,7,9,0,2] [] [] t73885 = true := by
  decide +kernel
def t73884 : CertTree := (.conflictDup 3 5 6 8)
theorem t73884_ok : checkTreeNode 12 85 10 [3,1,0,6,9,5,8,7,0,0,2] [] [] t73884 = true := by
  decide +kernel
def t73883 : CertTree := (.conflictDup 2 4 6 8)
theorem t73883_ok : checkTreeNode 12 85 10 [3,1,9,6,0,5,8,7,0,0,2] [] [] t73883 = true := by
  decide +kernel
def t73882 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t73882_ok : checkTreeNode 12 85 10 [3,1,0,6,0,5,8,7,0,0,2] [9] [] t73882 = true := by
  decide +kernel
def t73881 : CertTree := (.branch false t112521 [(2,t112522),(6,t112523),(8,t112524)])
theorem t73881_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,0,7,0,9,2] [] [] t73881 = true := by
  dsimp only [t73881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112521_ok,t112522_ok,t112523_ok,t112524_ok]
  decide +kernel
def t73880 : CertTree := (.branch false t112517 [(2,t112518),(6,t112519),(9,t112520)])
theorem t73880_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,0,7,9,0,2] [] [] t73880 = true := by
  dsimp only [t73880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112517_ok,t112518_ok,t112519_ok,t112520_ok]
  decide +kernel
def t73879 : CertTree := (.conflictDup 3 5 5 7)
theorem t73879_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,9,7,0,0,2] [] [] t73879 = true := by
  decide +kernel
def t73878 : CertTree := (.conflictDup 0 3 4 6)
theorem t73878_ok : checkTreeNode 12 85 10 [3,1,9,6,8,5,0,7,0,0,2] [] [] t73878 = true := by
  decide +kernel
def t73877 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73877_ok : checkTreeNode 12 85 10 [3,1,0,6,8,5,0,7,0,0,2] [9] [] t73877 = true := by
  decide +kernel
def t39897 : CertTree := (.branch false t74070 [(2,t74071),(4,t74072),(6,t74073),(8,t74074)])
theorem t39897_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,0,6,0,8,2] [] [] t39897 = true := by
  dsimp only [t39897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74070_ok,t74071_ok,t74072_ok,t74073_ok,t74074_ok]
  decide +kernel
def t39896 : CertTree := (.branch false t74065 [(2,t74066),(4,t74067),(6,t74068),(9,t74069)])
theorem t39896_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,0,6,8,0,2] [] [] t39896 = true := by
  dsimp only [t39896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74065_ok,t74066_ok,t74067_ok,t74068_ok,t74069_ok]
  decide +kernel
def t39895 : CertTree := (.branch false t74060 [(2,t74061),(4,t74062),(8,t74063),(9,t74064)])
theorem t39895_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,8,6,0,0,2] [] [] t39895 = true := by
  dsimp only [t39895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74060_ok,t74061_ok,t74062_ok,t74063_ok,t74064_ok]
  decide +kernel
def t39894 : CertTree := (.branch false t74055 [(2,t74056),(6,t74057),(8,t74058),(9,t74059)])
theorem t39894_ok : checkTreeNode 12 85 9 [3,1,0,7,8,5,0,6,0,0,2] [] [] t39894 = true := by
  dsimp only [t39894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74055_ok,t74056_ok,t74057_ok,t74058_ok,t74059_ok]
  decide +kernel
def t39893 : CertTree := (.dual 10000 [(89,p 0x175cb4a099273111ca40c51862883142),(804,p 0x5d72d282641cc3c62902946),(357,p 0x2eb92941120e61a2948),(625,p 0xb9694911ce61a2948),(357,p 0xb9294911ce61a2948)] [])
theorem t39893_ok : checkTreeNode 12 85 9 [3,1,8,7,0,5,0,6,0,0,2] [] [] t39893 = true := by
  decide +kernel
def t39892 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t39892_ok : checkTreeNode 12 85 9 [3,1,0,7,0,5,0,6,0,0,2] [8] [] t39892 = true := by
  decide +kernel
def t39891 : CertTree := (.branch false t74049 [(3,t74050),(4,t74051),(6,t74052),(8,t74053),(9,t74054)])
theorem t39891_ok : checkTreeNode 12 85 9 [3,1,7,0,0,5,0,6,0,0,2] [] [] t39891 = true := by
  dsimp only [t39891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74049_ok,t74050_ok,t74051_ok,t74052_ok,t74053_ok,t74054_ok]
  decide +kernel
def t39830 : CertTree := (.advance 9 11 t73920)
theorem t39830_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,0,0,8,7,2] [] [] t39830 = true := by
  dsimp only [t39830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73920_ok]
  decide +kernel
def t39829 : CertTree := (.advance 9 11 t73919)
theorem t39829_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,0,8,0,7,2] [] [] t39829 = true := by
  dsimp only [t39829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73919_ok]
  decide +kernel
def t39828 : CertTree := (.advance 9 11 t73918)
theorem t39828_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,8,0,0,7,2] [] [] t39828 = true := by
  dsimp only [t39828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73918_ok]
  decide +kernel
def t39827 : CertTree := (.advance 9 11 t73917)
theorem t39827_ok : checkTreeNode 12 85 9 [3,1,0,6,8,5,0,0,0,7,2] [] [] t39827 = true := by
  dsimp only [t39827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73917_ok]
  decide +kernel
def t39826 : CertTree := (.conflictDup 1 3 9 11)
theorem t39826_ok : checkTreeNode 12 85 9 [3,1,8,6,0,5,0,0,0,7,2] [] [] t39826 = true := by
  decide +kernel
def t39825 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t39825_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,0,0,0,7,2] [8] [] t39825 = true := by
  decide +kernel
def t39824 : CertTree := (.branch false t73912 [(2,t73913),(4,t73914),(6,t73915),(7,t73916)])
theorem t39824_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,0,0,7,8,2] [] [] t39824 = true := by
  dsimp only [t39824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73912_ok,t73913_ok,t73914_ok,t73915_ok,t73916_ok]
  decide +kernel
def t39823 : CertTree := (.branch false t73907 [(2,t73908),(4,t73909),(6,t73910),(9,t73911)])
theorem t39823_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,0,8,7,0,2] [] [] t39823 = true := by
  dsimp only [t39823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73907_ok,t73908_ok,t73909_ok,t73910_ok,t73911_ok]
  decide +kernel
def t39822 : CertTree := (.branch false t73902 [(2,t73903),(4,t73904),(7,t73905),(9,t73906)])
theorem t39822_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,8,0,7,0,2] [] [] t39822 = true := by
  dsimp only [t39822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73902_ok,t73903_ok,t73904_ok,t73905_ok,t73906_ok]
  decide +kernel
def t39821 : CertTree := (.branch false t73897 [(2,t73898),(6,t73899),(7,t73900),(9,t73901)])
theorem t39821_ok : checkTreeNode 12 85 9 [3,1,0,6,8,5,0,0,7,0,2] [] [] t39821 = true := by
  dsimp only [t39821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73897_ok,t73898_ok,t73899_ok,t73900_ok,t73901_ok]
  decide +kernel
def t39820 : CertTree := (.dual 10000 [(64,p 0x172d492e990730f18a40c51852882942),(1019,p 0x5cb524ba641cc3c62902946),(63,p 0x5cb5249a641cc3c62902946),(128,p 0x2e5a924d120e61e2948),(382,p 0x2e5a924511ce61a2948),(382,p 0x5a9444739c314a),(64,p 0x529444739c314a),(382,p 0x529444739c294a)] [])
theorem t39820_ok : checkTreeNode 12 85 9 [3,1,8,6,0,5,0,0,7,0,2] [] [] t39820 = true := by
  decide +kernel
def t39819 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t39819_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,0,0,7,0,2] [8] [] t39819 = true := by
  decide +kernel
def t39818 : CertTree := (.branch false t73892 [(2,t73893),(4,t73894),(6,t73895),(8,t73896)])
theorem t39818_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,0,7,0,8,2] [] [] t39818 = true := by
  dsimp only [t39818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73892_ok,t73893_ok,t73894_ok,t73895_ok,t73896_ok]
  decide +kernel
def t39817 : CertTree := (.branch false t73887 [(2,t73888),(4,t73889),(6,t73890),(9,t73891)])
theorem t39817_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,0,7,8,0,2] [] [] t39817 = true := by
  dsimp only [t39817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73887_ok,t73888_ok,t73889_ok,t73890_ok,t73891_ok]
  decide +kernel
def t39816 : CertTree := (.branch false t73882 [(2,t73883),(4,t73884),(8,t73885),(9,t73886)])
theorem t39816_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,8,7,0,0,2] [] [] t39816 = true := by
  dsimp only [t39816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73882_ok,t73883_ok,t73884_ok,t73885_ok,t73886_ok]
  decide +kernel
def t39815 : CertTree := (.branch false t73877 [(2,t73878),(6,t73879),(8,t73880),(9,t73881)])
theorem t39815_ok : checkTreeNode 12 85 9 [3,1,0,6,8,5,0,7,0,0,2] [] [] t39815 = true := by
  dsimp only [t39815, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73877_ok,t73878_ok,t73879_ok,t73880_ok,t73881_ok]
  decide +kernel
def t39814 : CertTree := (.dual 10000 [(89,p 0x175cb4a099273111ca40c51862883142),(804,p 0x5d72d282641cc3c62902946),(357,p 0x2eb92941120e61a2948),(625,p 0xb9694911ce61a2948),(357,p 0xb9294911ce61a2948)] [])
theorem t39814_ok : checkTreeNode 12 85 9 [3,1,8,6,0,5,0,7,0,0,2] [] [] t39814 = true := by
  decide +kernel
def t39813 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t39813_ok : checkTreeNode 12 85 9 [3,1,0,6,0,5,0,7,0,0,2] [8] [] t39813 = true := by
  decide +kernel
def t19716 : CertTree := (.branch false t39892 [(2,t39893),(4,t39894),(6,t39895),(8,t39896),(9,t39897)])
theorem t19716_ok : checkTreeNode 12 85 8 [3,1,0,7,0,5,0,6,0,0,2] [] [] t19716 = true := by
  dsimp only [t19716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39892_ok,t39893_ok,t39894_ok,t39895_ok,t39896_ok,t39897_ok]
  decide +kernel
def t19715 : CertTree := (.advance 1 3 t39891)
theorem t19715_ok : checkTreeNode 12 85 8 [3,1,7,0,0,5,0,6,0,0,2] [] [] t19715 = true := by
  dsimp only [t19715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39891_ok]
  decide +kernel
def t19714 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t19714_ok : checkTreeNode 12 85 8 [3,1,0,0,0,5,0,6,0,0,2] [7] [] t19714 = true := by
  decide +kernel
def t19699 : CertTree := (.branch false t39825 [(2,t39826),(4,t39827),(6,t39828),(7,t39829),(8,t39830)])
theorem t19699_ok : checkTreeNode 12 85 8 [3,1,0,6,0,5,0,0,0,7,2] [] [] t19699 = true := by
  dsimp only [t19699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39825_ok,t39826_ok,t39827_ok,t39828_ok,t39829_ok,t39830_ok]
  decide +kernel
def t19698 : CertTree := (.branch false t39819 [(2,t39820),(4,t39821),(6,t39822),(7,t39823),(9,t39824)])
theorem t19698_ok : checkTreeNode 12 85 8 [3,1,0,6,0,5,0,0,7,0,2] [] [] t19698 = true := by
  dsimp only [t19698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39819_ok,t39820_ok,t39821_ok,t39822_ok,t39823_ok,t39824_ok]
  decide +kernel
def t19697 : CertTree := (.branch false t39813 [(2,t39814),(4,t39815),(6,t39816),(8,t39817),(9,t39818)])
theorem t19697_ok : checkTreeNode 12 85 8 [3,1,0,6,0,5,0,7,0,0,2] [] [] t19697 = true := by
  dsimp only [t19697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39813_ok,t39814_ok,t39815_ok,t39816_ok,t39817_ok,t39818_ok]
  decide +kernel
end Pure12L85
