import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210808 : CertTree := (.conflictDup 2 5 7 11)
theorem t210808_ok : checkTreeNode 12 85 17 [2,1,16,8,9,4,10,15,7,5,6] [] [] t210808 = true := by
  decide +kernel
def t210807 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210807_ok : checkTreeNode 12 85 17 [2,1,0,8,9,4,10,15,7,5,6] [16] [] t210807 = true := by
  decide +kernel
def t209930 : CertTree := (.branch false t210807 [(2,t210808)])
theorem t209930_ok : checkTreeNode 12 85 16 [2,1,0,8,9,4,10,15,7,5,6] [] [] t209930 = true := by
  dsimp only [t209930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210807_ok,t210808_ok]
  decide +kernel
def t209929 : CertTree := (.conflictDup 0 3 8 11)
theorem t209929_ok : checkTreeNode 12 85 16 [2,1,15,8,9,4,10,0,7,5,6] [] [] t209929 = true := by
  decide +kernel
def t209928 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t209928_ok : checkTreeNode 12 85 16 [2,1,0,8,9,4,10,0,7,5,6] [15] [] t209928 = true := by
  decide +kernel
def t207039 : CertTree := (.branch false t209928 [(2,t209929),(7,t209930)])
theorem t207039_ok : checkTreeNode 12 85 15 [2,1,0,8,9,4,10,0,7,5,6] [] [] t207039 = true := by
  dsimp only [t207039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209928_ok,t209929_ok,t209930_ok]
  decide +kernel
def t198565 : CertTree := (.advance 5 7 t207039)
theorem t198565_ok : checkTreeNode 12 85 14 [2,1,0,8,9,4,10,0,7,5,6] [] [] t198565 = true := by
  dsimp only [t198565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207039_ok]
  decide +kernel
def t198564 : CertTree := (.conflictDup 6 8 8 11)
theorem t198564_ok : checkTreeNode 12 85 14 [2,1,0,10,8,4,13,7,9,5,6] [] [] t198564 = true := by
  decide +kernel
def t198563 : CertTree := (.conflictDup 1 3 8 10)
theorem t198563_ok : checkTreeNode 12 85 14 [2,1,13,10,8,4,0,7,9,5,6] [] [] t198563 = true := by
  decide +kernel
def t198562 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t198562_ok : checkTreeNode 12 85 14 [2,1,0,10,8,4,0,7,9,5,6] [13] [] t198562 = true := by
  decide +kernel
def t179602 : CertTree := (.advance 4 6 t198565)
theorem t179602_ok : checkTreeNode 12 85 13 [2,1,0,8,9,4,10,0,7,5,6] [] [] t179602 = true := by
  dsimp only [t179602, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198565_ok]
  decide +kernel
def t179601 : CertTree := (.branch false t198562 [(2,t198563),(6,t198564)])
theorem t179601_ok : checkTreeNode 12 85 13 [2,1,0,10,8,4,0,7,9,5,6] [] [] t179601 = true := by
  dsimp only [t179601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198562_ok,t198563_ok,t198564_ok]
  decide +kernel
def t147203 : CertTree := (.advance 8 10 t179602)
theorem t147203_ok : checkTreeNode 12 85 12 [2,1,0,8,9,4,10,0,7,5,6] [] [] t147203 = true := by
  dsimp only [t147203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179602_ok]
  decide +kernel
def t147202 : CertTree := (.advance 4 6 t179601)
theorem t147202_ok : checkTreeNode 12 85 12 [2,1,0,10,8,4,0,7,9,5,6] [] [] t147202 = true := by
  dsimp only [t147202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179601_ok]
  decide +kernel
def t107507 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107507_ok : checkTreeNode 12 85 11 [2,1,0,8,0,4,9,10,7,5,6] [] [] t107507 = true := by
  decide +kernel
def t107506 : CertTree := (.conflictDup 3 5 8 11)
theorem t107506_ok : checkTreeNode 12 85 11 [2,1,0,8,10,4,9,0,7,5,6] [] [] t107506 = true := by
  decide +kernel
def t107505 : CertTree := (.conflictDup 1 3 9 11)
theorem t107505_ok : checkTreeNode 12 85 11 [2,1,10,8,0,4,9,0,7,5,6] [] [] t107505 = true := by
  decide +kernel
def t107504 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107504_ok : checkTreeNode 12 85 11 [2,1,0,8,0,4,9,0,7,5,6] [10] [] t107504 = true := by
  decide +kernel
def t107503 : CertTree := (.conflictDup 3 5 7 9)
theorem t107503_ok : checkTreeNode 12 85 11 [2,1,0,8,9,4,0,10,7,5,6] [] [] t107503 = true := by
  decide +kernel
def t107502 : CertTree := (.advance 9 11 t147203)
theorem t107502_ok : checkTreeNode 12 85 11 [2,1,0,8,9,4,10,0,7,5,6] [] [] t107502 = true := by
  dsimp only [t107502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147203_ok]
  decide +kernel
def t107501 : CertTree := (.conflictDup 1 3 9 11)
theorem t107501_ok : checkTreeNode 12 85 11 [2,1,10,8,9,4,0,0,7,5,6] [] [] t107501 = true := by
  decide +kernel
def t107500 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107500_ok : checkTreeNode 12 85 11 [2,1,0,8,9,4,0,0,7,5,6] [10] [] t107500 = true := by
  decide +kernel
def t107499 : CertTree := (.conflictDup 5 7 8 10)
theorem t107499_ok : checkTreeNode 12 85 11 [2,1,0,0,8,4,10,7,9,5,6] [] [] t107499 = true := by
  decide +kernel
def t107498 : CertTree := (.advance 9 11 t147202)
theorem t107498_ok : checkTreeNode 12 85 11 [2,1,0,10,8,4,0,7,9,5,6] [] [] t107498 = true := by
  dsimp only [t107498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147202_ok]
  decide +kernel
def t107497 : CertTree := (.conflictDup 1 3 9 11)
theorem t107497_ok : checkTreeNode 12 85 11 [2,1,10,0,8,4,0,7,9,5,6] [] [] t107497 = true := by
  decide +kernel
def t107496 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107496_ok : checkTreeNode 12 85 11 [2,1,0,0,8,4,0,7,9,5,6] [10] [] t107496 = true := by
  decide +kernel
def t107495 : CertTree := (.conflictDup 3 6 8 11)
theorem t107495_ok : checkTreeNode 12 85 11 [2,1,0,9,8,4,0,7,10,5,6] [] [] t107495 = true := by
  decide +kernel
def t107494 : CertTree := (.conflictDup 3 5 6 8)
theorem t107494_ok : checkTreeNode 12 85 11 [2,1,0,9,8,4,10,7,0,5,6] [] [] t107494 = true := by
  decide +kernel
def t107493 : CertTree := (.conflictDup 1 3 9 11)
theorem t107493_ok : checkTreeNode 12 85 11 [2,1,10,9,8,4,0,7,0,5,6] [] [] t107493 = true := by
  decide +kernel
def t107492 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t107492_ok : checkTreeNode 12 85 11 [2,1,0,9,8,4,0,7,0,5,6] [10] [] t107492 = true := by
  decide +kernel
def t107491 : CertTree := (.dual 10000 [(667,p 0x22394824418820c2),(666,p 0x1e314824418820c2),(667,p 0x1a29481c318818c2)] [])
theorem t107491_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,8,10,9,5,6] [] [] t107491 = true := by
  decide +kernel
def t107490 : CertTree := (.conflictDup 4 6 8 10)
theorem t107490_ok : checkTreeNode 12 85 11 [2,1,0,7,10,4,8,0,9,5,6] [] [] t107490 = true := by
  decide +kernel
def t107489 : CertTree := (.conflictDup 1 3 9 11)
theorem t107489_ok : checkTreeNode 12 85 11 [2,1,10,7,0,4,8,0,9,5,6] [] [] t107489 = true := by
  decide +kernel
def t107488 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107488_ok : checkTreeNode 12 85 11 [2,1,0,7,0,4,8,0,9,5,6] [10] [] t107488 = true := by
  decide +kernel
def t107487 : CertTree := (.conflictDup 3 6 7 9)
theorem t107487_ok : checkTreeNode 12 85 11 [2,1,0,7,8,4,0,10,9,5,6] [] [] t107487 = true := by
  decide +kernel
def t107486 : CertTree := (.conflictDup 5 7 8 10)
theorem t107486_ok : checkTreeNode 12 85 11 [2,1,0,7,8,4,10,0,9,5,6] [] [] t107486 = true := by
  decide +kernel
def t107485 : CertTree := (.conflictDup 1 3 9 11)
theorem t107485_ok : checkTreeNode 12 85 11 [2,1,10,7,8,4,0,0,9,5,6] [] [] t107485 = true := by
  decide +kernel
def t107484 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t107484_ok : checkTreeNode 12 85 11 [2,1,0,7,8,4,0,0,9,5,6] [10] [] t107484 = true := by
  decide +kernel
def t69640 : CertTree := (.conflictDup 6 8 9 11)
theorem t69640_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,4,9,5,7,6] [] [] t69640 = true := by
  decide +kernel
def t69639 : CertTree := (.conflictDup 5 7 9 11)
theorem t69639_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,4,0,5,7,6] [] [] t69639 = true := by
  decide +kernel
def t69638 : CertTree := (.dual 9 [(1,p 0x2e520e4c731439882c518828c2)] [])
theorem t69638_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,4,0,5,7,6] [] [] t69638 = true := by
  decide +kernel
def t69637 : CertTree := (.conflictDup 0 3 8 10)
theorem t69637_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,4,0,5,7,6] [] [] t69637 = true := by
  decide +kernel
def t69636 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69636_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,4,0,5,7,6] [9] [] t69636 = true := by
  decide +kernel
def t69480 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69480_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,9,7,5,6] [] [] t69480 = true := by
  decide +kernel
def t69479 : CertTree := (.branch false t107504 [(2,t107505),(4,t107506),(7,t107507)])
theorem t69479_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,9,0,7,5,6] [] [] t69479 = true := by
  dsimp only [t69479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107504_ok,t107505_ok,t107506_ok,t107507_ok]
  decide +kernel
def t69478 : CertTree := (.branch false t107500 [(2,t107501),(6,t107502),(7,t107503)])
theorem t69478_ok : checkTreeNode 12 85 10 [2,1,0,8,9,4,0,0,7,5,6] [] [] t69478 = true := by
  dsimp only [t69478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107500_ok,t107501_ok,t107502_ok,t107503_ok]
  decide +kernel
def t69477 : CertTree := (.conflictDup 1 4 8 11)
theorem t69477_ok : checkTreeNode 12 85 10 [2,1,9,8,0,4,0,0,7,5,6] [] [] t69477 = true := by
  decide +kernel
def t69476 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69476_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,0,7,5,6] [9] [] t69476 = true := by
  decide +kernel
def t69475 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t69475_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,8,7,9,5,6] [] [] t69475 = true := by
  decide +kernel
def t69474 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e2d2614929134618830c2),(1111,p 0x14948b1c318818c2)] [])
theorem t69474_ok : checkTreeNode 12 85 10 [2,1,0,0,9,4,8,7,0,5,6] [] [] t69474 = true := by
  decide +kernel
def t69473 : CertTree := (.dual 10002 [(238,p 0x5cb4a05a4e2d2626414834618830c2),(238,p 0x5cb4a0524e252622394824418820c2),(953,p 0x1729281e314824418820c2)] [])
theorem t69473_ok : checkTreeNode 12 85 10 [2,1,0,9,0,4,8,7,0,5,6] [] [] t69473 = true := by
  decide +kernel
def t69472 : CertTree := (.conflictDup 0 3 5 7)
theorem t69472_ok : checkTreeNode 12 85 10 [2,1,9,0,0,4,8,7,0,5,6] [] [] t69472 = true := by
  decide +kernel
def t69471 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t69471_ok : checkTreeNode 12 85 10 [2,1,0,0,0,4,8,7,0,5,6] [9] [] t69471 = true := by
  decide +kernel
def t69470 : CertTree := (.branch false t107496 [(2,t107497),(3,t107498),(6,t107499)])
theorem t69470_ok : checkTreeNode 12 85 10 [2,1,0,0,8,4,0,7,9,5,6] [] [] t69470 = true := by
  dsimp only [t69470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107496_ok,t107497_ok,t107498_ok,t107499_ok]
  decide +kernel
def t69469 : CertTree := (.dual 10006 [(556,p 0x5cb4a05a4e2d2614929134618830c2),(1111,p 0x14948b1c318818c2)] [])
theorem t69469_ok : checkTreeNode 12 85 10 [2,1,0,0,8,4,9,7,0,5,6] [] [] t69469 = true := by
  decide +kernel
def t69468 : CertTree := (.branch false t107492 [(2,t107493),(6,t107494),(8,t107495)])
theorem t69468_ok : checkTreeNode 12 85 10 [2,1,0,9,8,4,0,7,0,5,6] [] [] t69468 = true := by
  dsimp only [t69468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107492_ok,t107493_ok,t107494_ok,t107495_ok]
  decide +kernel
def t69467 : CertTree := (.conflictDup 0 3 4 6)
theorem t69467_ok : checkTreeNode 12 85 10 [2,1,9,0,8,4,0,7,0,5,6] [] [] t69467 = true := by
  decide +kernel
def t69466 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t69466_ok : checkTreeNode 12 85 10 [2,1,0,0,8,4,0,7,0,5,6] [9] [] t69466 = true := by
  decide +kernel
def t69465 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69465_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,7,9,5,6] [] [] t69465 = true := by
  decide +kernel
def t69464 : CertTree := (.dual 10002 [(238,p 0x5cb4a05a4e2d2626414834618830c2),(238,p 0x5cb4a0524e252622394824418820c2),(953,p 0x1729281e314824418820c2)] [])
theorem t69464_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,9,7,0,5,6] [] [] t69464 = true := by
  decide +kernel
def t69463 : CertTree := (.dual 10003 [(417,p 0x5cb4a0b94730939441c834618830c2),(833,p 0x2e5a5044839839ca24418820c2)] [])
theorem t69463_ok : checkTreeNode 12 85 10 [2,1,0,8,9,4,0,7,0,5,6] [] [] t69463 = true := by
  decide +kernel
def t69462 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc3462902946),(1666,p 0x739c294a),(1667,p 0x39ce)] [])
theorem t69462_ok : checkTreeNode 12 85 10 [2,1,9,8,0,4,0,7,0,5,6] [] [] t69462 = true := by
  decide +kernel
def t69461 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69461_ok : checkTreeNode 12 85 10 [2,1,0,8,0,4,0,7,0,5,6] [9] [] t69461 = true := by
  decide +kernel
def t69460 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69460_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,9,8,5,6] [] [] t69460 = true := by
  decide +kernel
def t69459 : CertTree := (.conflictDup 5 7 8 10)
theorem t69459_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,9,0,8,5,6] [] [] t69459 = true := by
  decide +kernel
def t69458 : CertTree := (.conflictDup 4 6 8 10)
theorem t69458_ok : checkTreeNode 12 85 10 [2,1,0,7,9,4,0,0,8,5,6] [] [] t69458 = true := by
  decide +kernel
def t69457 : CertTree := (.conflictDup 0 4 8 11)
theorem t69457_ok : checkTreeNode 12 85 10 [2,1,9,7,0,4,0,0,8,5,6] [] [] t69457 = true := by
  decide +kernel
def t69456 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t69456_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,0,8,5,6] [9] [] t69456 = true := by
  decide +kernel
def t69455 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t69455_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,8,9,5,6] [] [] t69455 = true := by
  decide +kernel
def t69454 : CertTree := (.dual 10002 [(238,p 0x5cb4a05a4e2d2626414834618830c2),(238,p 0x5cb4a0524e252622394824418820c2),(953,p 0x1729281e314824418820c2)] [])
theorem t69454_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,9,8,0,5,6] [] [] t69454 = true := by
  decide +kernel
def t69453 : CertTree := (.dual 10003 [(556,p 0x5cb4a0b94730839441c834618830c2),(555,p 0x2e5a5044839839ca24418820c2)] [])
theorem t69453_ok : checkTreeNode 12 85 10 [2,1,0,7,9,4,0,8,0,5,6] [] [] t69453 = true := by
  decide +kernel
def t69452 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t69452_ok : checkTreeNode 12 85 10 [2,1,9,7,0,4,0,8,0,5,6] [] [] t69452 = true := by
  decide +kernel
def t69451 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t69451_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,0,8,0,5,6] [9] [] t69451 = true := by
  decide +kernel
def t69450 : CertTree := (.branch false t107488 [(2,t107489),(4,t107490),(7,t107491)])
theorem t69450_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,8,0,9,5,6] [] [] t69450 = true := by
  dsimp only [t69450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107488_ok,t107489_ok,t107490_ok,t107491_ok]
  decide +kernel
def t69449 : CertTree := (.dual 10002 [(238,p 0x5cb4a05a4e2d2626414834618830c2),(238,p 0x5cb4a0524e252622394824418820c2),(953,p 0x1729281e314824418820c2)] [])
theorem t69449_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,8,9,0,5,6] [] [] t69449 = true := by
  decide +kernel
def t69448 : CertTree := (.dual 10002 [(278,p 0x5d72d07148309414420834618830c2),(1111,p 0x1754841c420c24418820c2),(555,p 0x2a4210)] [])
theorem t69448_ok : checkTreeNode 12 85 10 [2,1,0,7,9,4,8,0,0,5,6] [] [] t69448 = true := by
  decide +kernel
def t69447 : CertTree := (.conflictDup 0 3 5 7)
theorem t69447_ok : checkTreeNode 12 85 10 [2,1,9,7,0,4,8,0,0,5,6] [] [] t69447 = true := by
  decide +kernel
def t69446 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69446_ok : checkTreeNode 12 85 10 [2,1,0,7,0,4,8,0,0,5,6] [9] [] t69446 = true := by
  decide +kernel
def t69445 : CertTree := (.branch false t107484 [(2,t107485),(6,t107486),(7,t107487)])
theorem t69445_ok : checkTreeNode 12 85 10 [2,1,0,7,8,4,0,0,9,5,6] [] [] t69445 = true := by
  dsimp only [t69445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107484_ok,t107485_ok,t107486_ok,t107487_ok]
  decide +kernel
def t69444 : CertTree := (.dual 12 [(1,p 0x5cb4a0a94730839441c834618830c2)] [])
theorem t69444_ok : checkTreeNode 12 85 10 [2,1,0,7,8,4,0,9,0,5,6] [] [] t69444 = true := by
  decide +kernel
def t69443 : CertTree := (.dual 10002 [(278,p 0x5d72d07148309414420834618830c2),(1111,p 0x1754841c420c24418820c2),(555,p 0x2a4210)] [])
theorem t69443_ok : checkTreeNode 12 85 10 [2,1,0,7,8,4,9,0,0,5,6] [] [] t69443 = true := by
  decide +kernel
def t69442 : CertTree := (.conflictDup 0 3 4 6)
theorem t69442_ok : checkTreeNode 12 85 10 [2,1,9,7,8,4,0,0,0,5,6] [] [] t69442 = true := by
  decide +kernel
def t69441 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t69441_ok : checkTreeNode 12 85 10 [2,1,0,7,8,4,0,0,0,5,6] [9] [] t69441 = true := by
  decide +kernel
def t37299 : CertTree := (.conflictDup 7 9 9 11)
theorem t37299_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,8,5,7,6] [] [] t37299 = true := by
  decide +kernel
def t37298 : CertTree := (.conflictDup 5 7 8 10)
theorem t37298_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,4,0,5,7,6] [] [] t37298 = true := by
  decide +kernel
def t37297 : CertTree := (.branch false t69636 [(2,t69637),(3,t69638),(5,t69639),(7,t69640)])
theorem t37297_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,4,0,5,7,6] [] [] t37297 = true := by
  dsimp only [t37297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69636_ok,t69637_ok,t69638_ok,t69639_ok,t69640_ok]
  decide +kernel
def t37296 : CertTree := (.dual 9 [(1,p 0x5ca41c99e39482c518828c2)] [])
theorem t37296_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,4,0,5,7,6] [] [] t37296 = true := by
  decide +kernel
def t37295 : CertTree := (.dual 1 [(1,p 0x84206962108)] [])
theorem t37295_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,4,0,5,7,6] [] [] t37295 = true := by
  decide +kernel
def t37294 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37294_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,0,5,7,6] [8] [] t37294 = true := by
  decide +kernel
def t37197 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t37197_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,8,7,5,6] [] [] t37197 = true := by
  decide +kernel
def t37196 : CertTree := (.conflictDup 5 7 8 10)
theorem t37196_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,8,0,7,5,6] [] [] t37196 = true := by
  decide +kernel
def t37195 : CertTree := (.conflictDup 4 6 8 10)
theorem t37195_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,0,0,7,5,6] [] [] t37195 = true := by
  decide +kernel
def t37194 : CertTree := (.branch false t69476 [(2,t69477),(4,t69478),(6,t69479),(7,t69480)])
theorem t37194_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,0,0,7,5,6] [] [] t37194 = true := by
  dsimp only [t37194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69476_ok,t69477_ok,t69478_ok,t69479_ok,t69480_ok]
  decide +kernel
def t37193 : CertTree := (.conflictDup 0 3 9 11)
theorem t37193_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,0,0,7,5,6] [] [] t37193 = true := by
  decide +kernel
def t37192 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t37192_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,0,7,5,6] [8] [] t37192 = true := by
  decide +kernel
def t37191 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t37191_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,7,8,5,6] [] [] t37191 = true := by
  decide +kernel
def t37190 : CertTree := (.branch false t69471 [(2,t69472),(3,t69473),(4,t69474),(8,t69475)])
theorem t37190_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,8,7,0,5,6] [] [] t37190 = true := by
  dsimp only [t37190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69471_ok,t69472_ok,t69473_ok,t69474_ok,t69475_ok]
  decide +kernel
def t37189 : CertTree := (.branch false t69466 [(2,t69467),(3,t69468),(6,t69469),(8,t69470)])
theorem t37189_ok : checkTreeNode 12 85 9 [2,1,0,0,8,4,0,7,0,5,6] [] [] t37189 = true := by
  dsimp only [t37189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69466_ok,t69467_ok,t69468_ok,t69469_ok,t69470_ok]
  decide +kernel
def t37188 : CertTree := (.branch false t69461 [(2,t69462),(4,t69463),(6,t69464),(8,t69465)])
theorem t37188_ok : checkTreeNode 12 85 9 [2,1,0,8,0,4,0,7,0,5,6] [] [] t37188 = true := by
  dsimp only [t37188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69461_ok,t69462_ok,t69463_ok,t69464_ok,t69465_ok]
  decide +kernel
def t37187 : CertTree := (.conflictDup 0 3 9 11)
theorem t37187_ok : checkTreeNode 12 85 9 [2,1,8,0,0,4,0,7,0,5,6] [] [] t37187 = true := by
  decide +kernel
def t37186 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t37186_ok : checkTreeNode 12 85 9 [2,1,0,0,0,4,0,7,0,5,6] [8] [] t37186 = true := by
  decide +kernel
def t37185 : CertTree := (.branch false t69456 [(2,t69457),(4,t69458),(6,t69459),(7,t69460)])
theorem t37185_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,0,0,8,5,6] [] [] t37185 = true := by
  dsimp only [t37185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69456_ok,t69457_ok,t69458_ok,t69459_ok,t69460_ok]
  decide +kernel
def t37184 : CertTree := (.branch false t69451 [(2,t69452),(4,t69453),(6,t69454),(8,t69455)])
theorem t37184_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,0,8,0,5,6] [] [] t37184 = true := by
  dsimp only [t37184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69451_ok,t69452_ok,t69453_ok,t69454_ok,t69455_ok]
  decide +kernel
def t37183 : CertTree := (.branch false t69446 [(2,t69447),(4,t69448),(7,t69449),(8,t69450)])
theorem t37183_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,8,0,0,5,6] [] [] t37183 = true := by
  dsimp only [t37183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69446_ok,t69447_ok,t69448_ok,t69449_ok,t69450_ok]
  decide +kernel
def t37182 : CertTree := (.branch false t69441 [(2,t69442),(6,t69443),(7,t69444),(8,t69445)])
theorem t37182_ok : checkTreeNode 12 85 9 [2,1,0,7,8,4,0,0,0,5,6] [] [] t37182 = true := by
  dsimp only [t37182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69441_ok,t69442_ok,t69443_ok,t69444_ok,t69445_ok]
  decide +kernel
def t37181 : CertTree := (.conflictDup 0 3 9 11)
theorem t37181_ok : checkTreeNode 12 85 9 [2,1,8,7,0,4,0,0,0,5,6] [] [] t37181 = true := by
  decide +kernel
def t37180 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t37180_ok : checkTreeNode 12 85 9 [2,1,0,7,0,4,0,0,0,5,6] [8] [] t37180 = true := by
  decide +kernel
def t18769 : CertTree := (.branch false t37294 [(2,t37295),(3,t37296),(4,t37297),(5,t37298),(7,t37299)])
theorem t18769_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,5,7,6] [] [] t18769 = true := by
  dsimp only [t18769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37294_ok,t37295_ok,t37296_ok,t37297_ok,t37298_ok,t37299_ok]
  decide +kernel
def t18768 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a39344f34518828c2),(1,p 0x172d4916a4113cd2c418820c2),(2,p 0x172d4916a4113cd24418820c2),(3,p 0xb96a48f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t18768_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,7,5,0,6] [] [] t18768 = true := by
  decide +kernel
def t18767 : CertTree := (.dual 10000 [(667,p 0x2e5a9254941c420c3cf24418820c2),(666,p 0x2e5a9254941c420c3cd24418820c2),(667,p 0x172d4926420e3cb1c318818c2)] [])
theorem t18767_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,4,0,5,0,6] [] [] t18767 = true := by
  decide +kernel
def t18766 : CertTree := (.dual 10002 [(702,p 0x2e5a925ca41c990628f2c518828c2),(175,p 0x2e5a924c941c78e628d24418820c2),(176,p 0x2e5a924c941c78e628b24418820c2),(526,p 0x2e5a924c841c78e628b1c318818c2)] [])
theorem t18766_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,4,0,5,0,6] [] [] t18766 = true := by
  decide +kernel
def t18765 : CertTree := (.dual 8 [(1,p 0x2e5a925ca41c89e39482c518820c2),(1,p 0xa528318c)] [])
theorem t18765_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,4,0,5,0,6] [] [] t18765 = true := by
  decide +kernel
def t18764 : CertTree := (.dual 10001 [(1667,p 0x2e5a924c941c79a58841842082102),(833,p 0xb96a49325071e6922106),(2500,p 0x1a294a),(833,p 0x294a)] [])
theorem t18764_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,4,0,5,0,6] [] [] t18764 = true := by
  decide +kernel
def t18763 : CertTree := (.dual 48 [(2,p 0x5cb524b96839344f34518828c2),(1,p 0x5cb524b9283913cd2c418820c2),(2,p 0x5cb524b9083913cd24418820c2),(3,p 0x5cb524890838f34b1c318818c2),(1,p 0x16a5084206962108)] [])
theorem t18763_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,5,0,6] [7] [] t18763 = true := by
  decide +kernel
def t18720 : CertTree := (.branch false t37192 [(2,t37193),(3,t37194),(4,t37195),(6,t37196),(7,t37197)])
theorem t18720_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,0,7,5,6] [] [] t18720 = true := by
  dsimp only [t18720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37192_ok,t37193_ok,t37194_ok,t37195_ok,t37196_ok,t37197_ok]
  decide +kernel
def t18719 : CertTree := (.branch false t37186 [(2,t37187),(3,t37188),(4,t37189),(6,t37190),(8,t37191)])
theorem t18719_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,7,0,5,6] [] [] t18719 = true := by
  dsimp only [t18719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37186_ok,t37187_ok,t37188_ok,t37189_ok,t37190_ok,t37191_ok]
  decide +kernel
def t18718 : CertTree := (.conflictDup 5 7 9 11)
theorem t18718_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,7,0,0,5,6] [] [] t18718 = true := by
  decide +kernel
def t18717 : CertTree := (.conflictDup 4 6 9 11)
theorem t18717_ok : checkTreeNode 12 85 8 [2,1,0,0,7,4,0,0,0,5,6] [] [] t18717 = true := by
  decide +kernel
def t18716 : CertTree := (.branch false t37180 [(2,t37181),(4,t37182),(6,t37183),(7,t37184),(8,t37185)])
theorem t18716_ok : checkTreeNode 12 85 8 [2,1,0,7,0,4,0,0,0,5,6] [] [] t18716 = true := by
  dsimp only [t18716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37180_ok,t37181_ok,t37182_ok,t37183_ok,t37184_ok,t37185_ok]
  decide +kernel
def t18715 : CertTree := (.dual 1 [(1,p 0x4d11ce7162108)] [])
theorem t18715_ok : checkTreeNode 12 85 8 [2,1,7,0,0,4,0,0,0,5,6] [] [] t18715 = true := by
  decide +kernel
def t18714 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t18714_ok : checkTreeNode 12 85 8 [2,1,0,0,0,4,0,0,0,5,6] [7] [] t18714 = true := by
  decide +kernel
def t8731 : CertTree := (.branch false t18763 [(2,t18764),(3,t18765),(4,t18766),(5,t18767),(7,t18768),(9,t18769)])
theorem t8731_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,0,5,0,6] [] [] t8731 = true := by
  dsimp only [t8731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18763_ok,t18764_ok,t18765_ok,t18766_ok,t18767_ok,t18768_ok,t18769_ok]
  decide +kernel
def t8730 : CertTree := (.dual 9999 [(238,p 0xb96b50b5a4b96839544f2c518828c2),(476,p 0xb96b50b5a4b9483933cf2c518828c2),(238,p 0xb96b50b5a4a9283913cd24418820c2),(715,p 0xb96b50b5a4890838f34b1c318818c2),(238,p 0xb5ac318c)] [])
theorem t8730_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,0,5,6,0] [] [] t8730 = true := by
  decide +kernel
def t8729 : CertTree := (.dual 48 [(2,p 0xbae5a922d4816a39344f34518828c2),(1,p 0x5d72d4916a4113cd2c418820c2),(2,p 0x5d72d4916a4113cd24418820c2),(3,p 0x2eb96a48f34b1c318818c2),(1,p 0x5cb5286962108),(15,p 0x5ad6)] [])
theorem t8729_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,6,5,0,0] [] [] t8729 = true := by
  decide +kernel
def t8728 : CertTree := (.dual 10003 [(278,p 0xbae5a925cb41c5a0c5513c718838c2),(694,p 0xbae5a9254941c4a0c3cd24418820c2),(139,p 0x5d72d4926420e3cd24418820c2),(278,p 0x175ca52442103491c318818c2),(2083,p 0x2e5294)] [])
theorem t8728_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,4,0,5,0,0] [] [] t8728 = true := by
  decide +kernel
def t8727 : CertTree := (.dual 13 [(1,p 0xbae5a925cb41c990628f34518828c2),(1,p 0xbae5a9244841c78c628b1c318818c2)] [])
theorem t8727_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,4,0,5,0,0] [] [] t8727 = true := by
  decide +kernel
def t8726 : CertTree := (.dual 8 [(1,p 0xbae5a925ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t8726_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,4,0,5,0,0] [] [] t8726 = true := by
  decide +kernel
def t8725 : CertTree := (.dual 48 [(2,p 0xbae5a925cb41c9a278c41852082902),(1,p 0xbae5a925c941c89e68a41842082102),(2,p 0xbae5a925c841c89e68841842082102),(3,p 0xbae5a9244841c79a2908),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t8725_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,4,0,5,0,0] [] [] t8725 = true := by
  decide +kernel
def t8724 : CertTree := (.dual 48 [(2,p 0x175cb524b96839344f34518828c2),(1,p 0x175cb524b9283913cd2c418820c2),(2,p 0x175cb524b9083913cd24418820c2),(3,p 0x175cb524890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t8724_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,0,5,0,0] [6] [] t8724 = true := by
  decide +kernel
def t8715 : CertTree := (.branch false t18714 [(2,t18715),(3,t18716),(4,t18717),(6,t18718),(7,t18719),(8,t18720)])
theorem t8715_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,0,0,5,6] [] [] t8715 = true := by
  dsimp only [t8715, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18714_ok,t18715_ok,t18716_ok,t18717_ok,t18718_ok,t18719_ok,t18720_ok]
  decide +kernel
def t8714 : CertTree := (.dual 9996 [(370,p 0xb96b50b5a4bae51cc4cf34618830c2),(741,p 0xb96b50b5a4aa641cc3cd24418820c2),(370,p 0xb96b50b5a499e39cc34b1c318818c2)] [])
theorem t8714_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,0,6,5,0] [] [] t8714 = true := by
  decide +kernel
def t8713 : CertTree := (.dual 10001 [(392,p 0xb96b5172d282e51cc4cf34618830c2),(784,p 0xb96b5172d282241cc3cd24418820c2),(197,p 0xb96b51525282241cc3c91c318818c2)] [])
theorem t8713_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,6,0,5,0] [] [] t8713 = true := by
  decide +kernel
def t8712 : CertTree := (.dual 10004 [(259,p 0xb96b5175cb41c5a0c5513c718838c2),(65,p 0xb96b5175ca41c520c44f24418820c2),(809,p 0xb96b51754941c420c3cd24418820c2),(291,p 0x172d6a2a42103491c318818c2),(291,p 0xb5ac4a52)] [])
theorem t8712_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,6,0,0,5,0] [] [] t8712 = true := by
  decide +kernel
def t8711 : CertTree := (.dual 10003 [(167,p 0xb96b5175d728e614728f34618830c2),(500,p 0xb96b5175d524e610728f34618830c2),(666,p 0xb96b5175511ce60e728b1c318818c2)] [])
theorem t8711_ok : checkTreeNode 12 85 7 [2,1,0,0,6,4,0,0,0,5,0] [] [] t8711 = true := by
  decide +kernel
def t8710 : CertTree := (.dual 10002 [(417,p 0xb96b5175d728e622394834618830c2),(416,p 0xb96b5175d320e61e394824418820c2),(417,p 0xb96b51755120e61e314824418820c2)] [])
theorem t8710_ok : checkTreeNode 12 85 7 [2,1,0,6,0,4,0,0,0,5,0] [] [] t8710 = true := by
  decide +kernel
def t8709 : CertTree := (.dual 10000 [(196,p 0xb96b5175d520e61e78c41862083102),(588,p 0xb96b5175d120e61e68841842082102),(196,p 0xb96b51755120e61a48841842082102),(785,p 0xb96b5154511ce61a2108),(392,p 0x2e5ad45511ce71a2108),(784,p 0x2e5ad45511ce7162108),(1177,p 0xb96b5111ce7162108)] [])
theorem t8709_ok : checkTreeNode 12 85 7 [2,1,6,0,0,4,0,0,0,5,0] [] [] t8709 = true := by
  decide +kernel
def t8708 : CertTree := (.dual 48 [(2,p 0x172d6a2ebae49cc44f34518828c2),(1,p 0x172d6a2eba641cc3cd2c418820c2),(2,p 0x172d6a2eba241cc3cd24418820c2),(3,p 0x172d6a2e8a239cc34b1c318818c2),(1,p 0xb96b5111ce7162108),(15,p 0x5ad6)] [])
theorem t8708_ok : checkTreeNode 12 85 7 [2,1,0,0,0,4,0,0,0,5,0] [6] [] t8708 = true := by
  decide +kernel
def t3278 : CertTree := (.branch false t8724 [(2,t8725),(3,t8726),(4,t8727),(5,t8728),(7,t8729),(9,t8730),(10,t8731)])
theorem t3278_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,4,0,5,0,0] [] [] t3278 = true := by
  dsimp only [t3278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8724_ok,t8725_ok,t8726_ok,t8727_ok,t8728_ok,t8729_ok,t8730_ok,t8731_ok]
  decide +kernel
def t3277 : CertTree := (.dual 10000 [(833,p 0x175d72d2814939144d2c518828c2),(417,p 0x175d72d2814939144d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3277_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,4,5,0,0,0] [] [] t3277 = true := by
  decide +kernel
def t3276 : CertTree := (.dual 10000 [(294,p 0x175d75cb41c5a0c4d13c718838c2),(784,p 0x175d754941c420c3cd24418820c2),(197,p 0x175d74c841c420c3c91c318818c2),(98,p 0x2ebaa42103491c318818c2),(490,p 0xbaa4a52),(1568,p 0x2e5294)] [])
theorem t3276_ok : checkTreeNode 12 85 6 [2,1,0,0,0,5,4,0,0,0,0] [] [] t3276 = true := by
  decide +kernel
def t3275 : CertTree := (.dual 25 [(1,p 0x175d75cb41c990628f2c518828c2),(1,p 0x175d75ca41c890628f2c518828c2),(1,p 0x175d74c841c78e628b24318818c2),(1,p 0x175d744841c78e628b1c318818c2),(2,p 0x2e5294)] [])
theorem t3275_ok : checkTreeNode 12 85 6 [2,1,0,0,5,0,4,0,0,0,0] [] [] t3275 = true := by
  decide +kernel
def t3274 : CertTree := (.dual 8 [(1,p 0x175d75ca41c89e39482c518820c2),(1,p 0x5ca528318c),(3,p 0x5ad6)] [])
theorem t3274_ok : checkTreeNode 12 85 6 [2,1,0,5,0,0,4,0,0,0,0] [] [] t3274 = true := by
  decide +kernel
def t3273 : CertTree := (.dual 10001 [(1429,p 0x175d74c941c89e58841842082102),(1428,p 0x5d755121071e5922106)] [])
theorem t3273_ok : checkTreeNode 12 85 6 [2,1,5,0,0,0,4,0,0,0,0] [] [] t3273 = true := by
  decide +kernel
def t3272 : CertTree := (.dual 48 [(2,p 0x2ebaeb96839344f34518828c2),(1,p 0x2ebaeb9283913cd2c418820c2),(2,p 0x2ebaeb9083913cd24418820c2),(3,p 0x2ebae890838f34b1c318818c2),(1,p 0xb96a5084206962108),(15,p 0x5ad6)] [])
theorem t3272_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,4,0,0,0,0] [5] [] t3272 = true := by
  decide +kernel
def t3270 : CertTree := (.branch false t8708 [(2,t8709),(3,t8710),(4,t8711),(6,t8712),(7,t8713),(8,t8714),(10,t8715)])
theorem t3270_ok : checkTreeNode 12 85 6 [2,1,0,0,0,4,0,0,0,5,0] [] [] t3270 = true := by
  dsimp only [t3270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8708_ok,t8709_ok,t8710_ok,t8711_ok,t8712_ok,t8713_ok,t8714_ok,t8715_ok]
  decide +kernel
end Pure12L85
