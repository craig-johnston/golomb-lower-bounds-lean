import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199247 : CertTree := (.conflictDup 4 7 8 11)
theorem t199247_ok : checkTreeNode 12 85 14 [3,1,0,11,9,7,5,10,13,2,6] [] [] t199247 = true := by
  decide +kernel
def t199246 : CertTree := (.dual 2 [(1,p 0x5252)] [])
theorem t199246_ok : checkTreeNode 12 85 14 [3,1,13,11,9,7,5,10,0,2,6] [] [] t199246 = true := by
  decide +kernel
def t199245 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199245_ok : checkTreeNode 12 85 14 [3,1,0,11,9,7,5,10,0,2,6] [13] [] t199245 = true := by
  decide +kernel
def t199244 : CertTree := (.conflictDup 6 8 8 10)
theorem t199244_ok : checkTreeNode 12 85 14 [3,1,0,9,11,7,5,10,13,2,6] [] [] t199244 = true := by
  decide +kernel
def t199243 : CertTree := (.conflictDup 2 4 5 8)
theorem t199243_ok : checkTreeNode 12 85 14 [3,1,13,9,11,7,5,10,0,2,6] [] [] t199243 = true := by
  decide +kernel
def t199242 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199242_ok : checkTreeNode 12 85 14 [3,1,0,9,11,7,5,10,0,2,6] [13] [] t199242 = true := by
  decide +kernel
def t199241 : CertTree := (.conflictDup 3 6 7 10)
theorem t199241_ok : checkTreeNode 12 85 14 [3,1,0,9,10,7,5,11,13,2,6] [] [] t199241 = true := by
  decide +kernel
def t199240 : CertTree := (.conflictDup 1 4 5 8)
theorem t199240_ok : checkTreeNode 12 85 14 [3,1,13,9,10,7,5,11,0,2,6] [] [] t199240 = true := by
  decide +kernel
def t199239 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199239_ok : checkTreeNode 12 85 14 [3,1,0,9,10,7,5,11,0,2,6] [13] [] t199239 = true := by
  decide +kernel
def t199238 : CertTree := (.conflictDup 4 6 7 9)
theorem t199238_ok : checkTreeNode 12 85 14 [3,1,0,7,12,10,5,13,9,2,6] [] [] t199238 = true := by
  decide +kernel
def t199237 : CertTree := (.conflictDup 0 3 8 11)
theorem t199237_ok : checkTreeNode 12 85 14 [3,1,13,7,12,10,5,0,9,2,6] [] [] t199237 = true := by
  decide +kernel
def t199236 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199236_ok : checkTreeNode 12 85 14 [3,1,0,7,12,10,5,0,9,2,6] [13] [] t199236 = true := by
  decide +kernel
def t181370 : CertTree := (.branch false t199245 [(2,t199246),(8,t199247)])
theorem t181370_ok : checkTreeNode 12 85 13 [3,1,0,11,9,7,5,10,0,2,6] [] [] t181370 = true := by
  dsimp only [t181370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199245_ok,t199246_ok,t199247_ok]
  decide +kernel
def t181369 : CertTree := (.branch false t199242 [(2,t199243),(8,t199244)])
theorem t181369_ok : checkTreeNode 12 85 13 [3,1,0,9,11,7,5,10,0,2,6] [] [] t181369 = true := by
  dsimp only [t181369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199242_ok,t199243_ok,t199244_ok]
  decide +kernel
def t181368 : CertTree := (.branch false t199239 [(2,t199240),(8,t199241)])
theorem t181368_ok : checkTreeNode 12 85 13 [3,1,0,9,10,7,5,11,0,2,6] [] [] t181368 = true := by
  dsimp only [t181368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199239_ok,t199240_ok,t199241_ok]
  decide +kernel
def t181367 : CertTree := (.conflictDup 5 7 8 10)
theorem t181367_ok : checkTreeNode 12 85 13 [3,1,0,11,7,9,5,10,12,2,6] [] [] t181367 = true := by
  decide +kernel
def t181366 : CertTree := (.conflictDup 1 4 5 8)
theorem t181366_ok : checkTreeNode 12 85 13 [3,1,12,11,7,9,5,10,0,2,6] [] [] t181366 = true := by
  decide +kernel
def t181365 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181365_ok : checkTreeNode 12 85 13 [3,1,0,11,7,9,5,10,0,2,6] [12] [] t181365 = true := by
  decide +kernel
def t181364 : CertTree := (.conflictDup 3 7 7 11)
theorem t181364_ok : checkTreeNode 12 85 13 [3,1,0,10,7,9,5,12,11,2,6] [] [] t181364 = true := by
  decide +kernel
def t181363 : CertTree := (.conflictDup 1 3 8 10)
theorem t181363_ok : checkTreeNode 12 85 13 [3,1,12,10,7,9,5,0,11,2,6] [] [] t181363 = true := by
  decide +kernel
def t181362 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181362_ok : checkTreeNode 12 85 13 [3,1,0,10,7,9,5,0,11,2,6] [12] [] t181362 = true := by
  decide +kernel
def t181361 : CertTree := (.conflictDup 3 7 7 11)
theorem t181361_ok : checkTreeNode 12 85 13 [3,1,0,9,7,10,5,12,11,2,6] [] [] t181361 = true := by
  decide +kernel
def t181360 : CertTree := (.conflictDup 1 3 8 10)
theorem t181360_ok : checkTreeNode 12 85 13 [3,1,12,9,7,10,5,0,11,2,6] [] [] t181360 = true := by
  decide +kernel
def t181359 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181359_ok : checkTreeNode 12 85 13 [3,1,0,9,7,10,5,0,11,2,6] [12] [] t181359 = true := by
  decide +kernel
def t181358 : CertTree := (.conflictDup 6 8 8 11)
theorem t181358_ok : checkTreeNode 12 85 13 [3,1,0,7,0,10,5,12,9,2,6] [] [] t181358 = true := by
  decide +kernel
def t181357 : CertTree := (.branch false t199236 [(2,t199237),(7,t199238)])
theorem t181357_ok : checkTreeNode 12 85 13 [3,1,0,7,12,10,5,0,9,2,6] [] [] t181357 = true := by
  dsimp only [t181357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199236_ok,t199237_ok,t199238_ok]
  decide +kernel
def t181356 : CertTree := (.dual 10001 [(1429,p 0x1525071a3148),(1428,p 0x25081a2948)] [])
theorem t181356_ok : checkTreeNode 12 85 13 [3,1,12,7,0,10,5,0,9,2,6] [] [] t181356 = true := by
  decide +kernel
def t181355 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t181355_ok : checkTreeNode 12 85 13 [3,1,0,7,0,10,5,0,9,2,6] [12] [] t181355 = true := by
  decide +kernel
def t181354 : CertTree := (.conflictDup 4 6 8 11)
theorem t181354_ok : checkTreeNode 12 85 13 [3,1,0,7,11,9,5,10,12,2,6] [] [] t181354 = true := by
  decide +kernel
def t181353 : CertTree := (.conflictDup 1 4 4 6)
theorem t181353_ok : checkTreeNode 12 85 13 [3,1,12,7,11,9,5,10,0,2,6] [] [] t181353 = true := by
  decide +kernel
def t181352 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181352_ok : checkTreeNode 12 85 13 [3,1,0,7,11,9,5,10,0,2,6] [12] [] t181352 = true := by
  decide +kernel
def t181351 : CertTree := (.conflictDup 5 7 8 10)
theorem t181351_ok : checkTreeNode 12 85 13 [3,1,0,7,10,9,5,11,12,2,6] [] [] t181351 = true := by
  decide +kernel
def t181350 : CertTree := (.conflictDup 0 3 6 8)
theorem t181350_ok : checkTreeNode 12 85 13 [3,1,12,7,10,9,5,11,0,2,6] [] [] t181350 = true := by
  decide +kernel
def t181349 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181349_ok : checkTreeNode 12 85 13 [3,1,0,7,10,9,5,11,0,2,6] [12] [] t181349 = true := by
  decide +kernel
def t150581 : CertTree := (.conflictDup 4 7 7 10)
theorem t150581_ok : checkTreeNode 12 85 12 [3,1,0,0,10,7,5,9,11,2,6] [] [] t150581 = true := by
  decide +kernel
def t150580 : CertTree := (.conflictDup 3 5 5 8)
theorem t150580_ok : checkTreeNode 12 85 12 [3,1,0,11,10,7,5,9,0,2,6] [] [] t150580 = true := by
  decide +kernel
def t150579 : CertTree := (.conflictDup 1 3 5 7)
theorem t150579_ok : checkTreeNode 12 85 12 [3,1,11,0,10,7,5,9,0,2,6] [] [] t150579 = true := by
  decide +kernel
def t150578 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150578_ok : checkTreeNode 12 85 12 [3,1,0,0,10,7,5,9,0,2,6] [11] [] t150578 = true := by
  decide +kernel
def t150577 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150577_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,5,9,11,2,6] [] [] t150577 = true := by
  decide +kernel
def t150576 : CertTree := (.conflictDup 3 5 5 8)
theorem t150576_ok : checkTreeNode 12 85 12 [3,1,0,10,11,7,5,9,0,2,6] [] [] t150576 = true := by
  decide +kernel
def t150575 : CertTree := (.conflictDup 2 4 5 8)
theorem t150575_ok : checkTreeNode 12 85 12 [3,1,11,10,0,7,5,9,0,2,6] [] [] t150575 = true := by
  decide +kernel
def t150574 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150574_ok : checkTreeNode 12 85 12 [3,1,0,10,0,7,5,9,0,2,6] [11] [] t150574 = true := by
  decide +kernel
def t150573 : CertTree := (.conflictDup 4 7 7 9)
theorem t150573_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,5,10,11,2,6] [] [] t150573 = true := by
  decide +kernel
def t150572 : CertTree := (.advance 5 7 t181370)
theorem t150572_ok : checkTreeNode 12 85 12 [3,1,0,11,9,7,5,10,0,2,6] [] [] t150572 = true := by
  dsimp only [t150572, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181370_ok]
  decide +kernel
def t150571 : CertTree := (.conflictDup 0 3 6 8)
theorem t150571_ok : checkTreeNode 12 85 12 [3,1,11,0,9,7,5,10,0,2,6] [] [] t150571 = true := by
  decide +kernel
def t150570 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150570_ok : checkTreeNode 12 85 12 [3,1,0,0,9,7,5,10,0,2,6] [11] [] t150570 = true := by
  decide +kernel
def t150569 : CertTree := (.conflictDup 3 5 8 11)
theorem t150569_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,5,0,11,2,6] [] [] t150569 = true := by
  decide +kernel
def t150568 : CertTree := (.conflictDup 4 6 6 8)
theorem t150568_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,5,11,0,2,6] [] [] t150568 = true := by
  decide +kernel
def t150567 : CertTree := (.conflictDup 1 3 5 7)
theorem t150567_ok : checkTreeNode 12 85 12 [3,1,11,10,9,7,5,0,0,2,6] [] [] t150567 = true := by
  decide +kernel
def t150566 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150566_ok : checkTreeNode 12 85 12 [3,1,0,10,9,7,5,0,0,2,6] [11] [] t150566 = true := by
  decide +kernel
def t150565 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150565_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,5,10,11,2,6] [] [] t150565 = true := by
  decide +kernel
def t150564 : CertTree := (.advance 5 7 t181369)
theorem t150564_ok : checkTreeNode 12 85 12 [3,1,0,9,11,7,5,10,0,2,6] [] [] t150564 = true := by
  dsimp only [t150564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181369_ok]
  decide +kernel
def t150563 : CertTree := (.conflictDup 0 3 6 8)
theorem t150563_ok : checkTreeNode 12 85 12 [3,1,11,9,0,7,5,10,0,2,6] [] [] t150563 = true := by
  decide +kernel
def t150562 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150562_ok : checkTreeNode 12 85 12 [3,1,0,9,0,7,5,10,0,2,6] [11] [] t150562 = true := by
  decide +kernel
def t150561 : CertTree := (.conflictDup 3 5 8 11)
theorem t150561_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,5,0,11,2,6] [] [] t150561 = true := by
  decide +kernel
def t150560 : CertTree := (.advance 5 7 t181368)
theorem t150560_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,5,11,0,2,6] [] [] t150560 = true := by
  dsimp only [t150560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181368_ok]
  decide +kernel
def t150559 : CertTree := (.conflictDup 1 3 5 7)
theorem t150559_ok : checkTreeNode 12 85 12 [3,1,11,9,10,7,5,0,0,2,6] [] [] t150559 = true := by
  decide +kernel
def t150558 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150558_ok : checkTreeNode 12 85 12 [3,1,0,9,10,7,5,0,0,2,6] [11] [] t150558 = true := by
  decide +kernel
def t150557 : CertTree := (.conflictDup 4 7 7 10)
theorem t150557_ok : checkTreeNode 12 85 12 [3,1,0,0,7,10,5,9,11,2,6] [] [] t150557 = true := by
  decide +kernel
def t150556 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t150556_ok : checkTreeNode 12 85 12 [3,1,0,11,7,10,5,9,0,2,6] [] [] t150556 = true := by
  decide +kernel
def t150555 : CertTree := (.conflictDup 0 3 5 7)
theorem t150555_ok : checkTreeNode 12 85 12 [3,1,11,0,7,10,5,9,0,2,6] [] [] t150555 = true := by
  decide +kernel
def t150554 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150554_ok : checkTreeNode 12 85 12 [3,1,0,0,7,10,5,9,0,2,6] [11] [] t150554 = true := by
  decide +kernel
def t150553 : CertTree := (.conflictDup 4 7 7 9)
theorem t150553_ok : checkTreeNode 12 85 12 [3,1,0,0,7,9,5,10,11,2,6] [] [] t150553 = true := by
  decide +kernel
def t150552 : CertTree := (.branch false t181365 [(2,t181366),(8,t181367)])
theorem t150552_ok : checkTreeNode 12 85 12 [3,1,0,11,7,9,5,10,0,2,6] [] [] t150552 = true := by
  dsimp only [t150552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181365_ok,t181366_ok,t181367_ok]
  decide +kernel
def t150551 : CertTree := (.conflictDup 0 3 6 8)
theorem t150551_ok : checkTreeNode 12 85 12 [3,1,11,0,7,9,5,10,0,2,6] [] [] t150551 = true := by
  decide +kernel
def t150550 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150550_ok : checkTreeNode 12 85 12 [3,1,0,0,7,9,5,10,0,2,6] [11] [] t150550 = true := by
  decide +kernel
def t150549 : CertTree := (.branch false t181362 [(2,t181363),(7,t181364)])
theorem t150549_ok : checkTreeNode 12 85 12 [3,1,0,10,7,9,5,0,11,2,6] [] [] t150549 = true := by
  dsimp only [t150549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181362_ok,t181363_ok,t181364_ok]
  decide +kernel
def t150548 : CertTree := (.conflictDup 4 6 6 8)
theorem t150548_ok : checkTreeNode 12 85 12 [3,1,0,10,7,9,5,11,0,2,6] [] [] t150548 = true := by
  decide +kernel
def t150547 : CertTree := (.conflictDup 2 4 4 7)
theorem t150547_ok : checkTreeNode 12 85 12 [3,1,11,10,7,9,5,0,0,2,6] [] [] t150547 = true := by
  decide +kernel
def t150546 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150546_ok : checkTreeNode 12 85 12 [3,1,0,10,7,9,5,0,0,2,6] [11] [] t150546 = true := by
  decide +kernel
def t150545 : CertTree := (.conflictDup 3 5 6 8)
theorem t150545_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,5,11,10,2,6] [] [] t150545 = true := by
  decide +kernel
def t150544 : CertTree := (.conflictDup 4 6 8 11)
theorem t150544_ok : checkTreeNode 12 85 12 [3,1,0,9,7,11,5,0,10,2,6] [] [] t150544 = true := by
  decide +kernel
def t150543 : CertTree := (.conflictDup 1 3 8 10)
theorem t150543_ok : checkTreeNode 12 85 12 [3,1,11,9,7,0,5,0,10,2,6] [] [] t150543 = true := by
  decide +kernel
def t150542 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t150542_ok : checkTreeNode 12 85 12 [3,1,0,9,7,0,5,0,10,2,6] [11] [] t150542 = true := by
  decide +kernel
def t150541 : CertTree := (.branch false t181359 [(2,t181360),(7,t181361)])
theorem t150541_ok : checkTreeNode 12 85 12 [3,1,0,9,7,10,5,0,11,2,6] [] [] t150541 = true := by
  dsimp only [t150541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181359_ok,t181360_ok,t181361_ok]
  decide +kernel
def t150540 : CertTree := (.conflictDup 3 5 6 8)
theorem t150540_ok : checkTreeNode 12 85 12 [3,1,0,9,7,10,5,11,0,2,6] [] [] t150540 = true := by
  decide +kernel
def t150539 : CertTree := (.conflictDup 0 3 5 7)
theorem t150539_ok : checkTreeNode 12 85 12 [3,1,11,9,7,10,5,0,0,2,6] [] [] t150539 = true := by
  decide +kernel
def t150538 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150538_ok : checkTreeNode 12 85 12 [3,1,0,9,7,10,5,0,0,2,6] [11] [] t150538 = true := by
  decide +kernel
def t150537 : CertTree := (.branch false t181355 [(2,t181356),(4,t181357),(7,t181358)])
theorem t150537_ok : checkTreeNode 12 85 12 [3,1,0,7,0,10,5,0,9,2,6] [] [] t150537 = true := by
  dsimp only [t150537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181355_ok,t181356_ok,t181357_ok,t181358_ok]
  decide +kernel
def t150536 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t150536_ok : checkTreeNode 12 85 12 [3,1,0,7,0,10,5,9,11,2,6] [] [] t150536 = true := by
  decide +kernel
def t150535 : CertTree := (.dual 10000 [(556,p 0xb96940b49c4a4c2c518828c2),(555,p 0x5cb4a0524e2c518828c2)] [])
theorem t150535_ok : checkTreeNode 12 85 12 [3,1,0,7,11,10,5,9,0,2,6] [] [] t150535 = true := by
  decide +kernel
def t150534 : CertTree := (.conflictDup 0 3 5 7)
theorem t150534_ok : checkTreeNode 12 85 12 [3,1,11,7,0,10,5,9,0,2,6] [] [] t150534 = true := by
  decide +kernel
def t150533 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150533_ok : checkTreeNode 12 85 12 [3,1,0,7,0,10,5,9,0,2,6] [11] [] t150533 = true := by
  decide +kernel
def t150532 : CertTree := (.dual 10 [(1,p 0x2239482c518820c2),(1,p 0x14a50e18c4)] [])
theorem t150532_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,5,11,10,2,6] [] [] t150532 = true := by
  decide +kernel
def t150531 : CertTree := (.conflictDup 3 5 8 11)
theorem t150531_ok : checkTreeNode 12 85 12 [3,1,0,7,11,9,5,0,10,2,6] [] [] t150531 = true := by
  decide +kernel
def t150530 : CertTree := (.conflictDup 2 4 8 11)
theorem t150530_ok : checkTreeNode 12 85 12 [3,1,11,7,0,9,5,0,10,2,6] [] [] t150530 = true := by
  decide +kernel
def t150529 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150529_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,5,0,10,2,6] [11] [] t150529 = true := by
  decide +kernel
def t150528 : CertTree := (.dual 10 [(1,p 0x2239482c518820c2),(1,p 0x14a50e18c4)] [])
theorem t150528_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,5,10,11,2,6] [] [] t150528 = true := by
  decide +kernel
def t150527 : CertTree := (.branch false t181352 [(2,t181353),(8,t181354)])
theorem t150527_ok : checkTreeNode 12 85 12 [3,1,0,7,11,9,5,10,0,2,6] [] [] t150527 = true := by
  dsimp only [t150527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181352_ok,t181353_ok,t181354_ok]
  decide +kernel
def t150526 : CertTree := (.conflictDup 0 3 6 8)
theorem t150526_ok : checkTreeNode 12 85 12 [3,1,11,7,0,9,5,10,0,2,6] [] [] t150526 = true := by
  decide +kernel
def t150525 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150525_ok : checkTreeNode 12 85 12 [3,1,0,7,0,9,5,10,0,2,6] [11] [] t150525 = true := by
  decide +kernel
def t150524 : CertTree := (.conflictDup 4 6 8 11)
theorem t150524_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,5,0,11,2,6] [] [] t150524 = true := by
  decide +kernel
def t150523 : CertTree := (.branch false t181349 [(2,t181350),(8,t181351)])
theorem t150523_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,5,11,0,2,6] [] [] t150523 = true := by
  dsimp only [t150523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181349_ok,t181350_ok,t181351_ok]
  decide +kernel
def t150522 : CertTree := (.conflictDup 1 4 4 6)
theorem t150522_ok : checkTreeNode 12 85 12 [3,1,11,7,10,9,5,0,0,2,6] [] [] t150522 = true := by
  decide +kernel
def t150521 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150521_ok : checkTreeNode 12 85 12 [3,1,0,7,10,9,5,0,0,2,6] [11] [] t150521 = true := by
  decide +kernel
def t150520 : CertTree := (.conflictDup 4 6 8 11)
theorem t150520_ok : checkTreeNode 12 85 12 [3,1,0,7,9,10,5,0,11,2,6] [] [] t150520 = true := by
  decide +kernel
def t150519 : CertTree := (.conflictDup 3 5 6 8)
theorem t150519_ok : checkTreeNode 12 85 12 [3,1,0,7,9,10,5,11,0,2,6] [] [] t150519 = true := by
  decide +kernel
def t150518 : CertTree := (.conflictDup 0 3 5 7)
theorem t150518_ok : checkTreeNode 12 85 12 [3,1,11,7,9,10,5,0,0,2,6] [] [] t150518 = true := by
  decide +kernel
def t150517 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150517_ok : checkTreeNode 12 85 12 [3,1,0,7,9,10,5,0,0,2,6] [11] [] t150517 = true := by
  decide +kernel
def t111098 : CertTree := (.conflictDup 5 7 8 10)
theorem t111098_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,5,9,10,2,6] [] [] t111098 = true := by
  decide +kernel
def t111097 : CertTree := (.branch false t150578 [(2,t150579),(3,t150580),(8,t150581)])
theorem t111097_ok : checkTreeNode 12 85 11 [3,1,0,0,10,7,5,9,0,2,6] [] [] t111097 = true := by
  dsimp only [t111097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150578_ok,t150579_ok,t150580_ok,t150581_ok]
  decide +kernel
def t111096 : CertTree := (.branch false t150574 [(2,t150575),(4,t150576),(8,t150577)])
theorem t111096_ok : checkTreeNode 12 85 11 [3,1,0,10,0,7,5,9,0,2,6] [] [] t111096 = true := by
  dsimp only [t111096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150574_ok,t150575_ok,t150576_ok,t150577_ok]
  decide +kernel
def t111095 : CertTree := (.conflictDup 0 3 6 8)
theorem t111095_ok : checkTreeNode 12 85 11 [3,1,10,0,0,7,5,9,0,2,6] [] [] t111095 = true := by
  decide +kernel
def t111094 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111094_ok : checkTreeNode 12 85 11 [3,1,0,0,0,7,5,9,0,2,6] [10] [] t111094 = true := by
  decide +kernel
def t111093 : CertTree := (.conflictDup 5 7 8 10)
theorem t111093_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,5,0,10,2,6] [] [] t111093 = true := by
  decide +kernel
def t111092 : CertTree := (.branch false t150570 [(2,t150571),(3,t150572),(8,t150573)])
theorem t111092_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,5,10,0,2,6] [] [] t111092 = true := by
  dsimp only [t111092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150570_ok,t150571_ok,t150572_ok,t150573_ok]
  decide +kernel
def t111091 : CertTree := (.branch false t150566 [(2,t150567),(7,t150568),(8,t150569)])
theorem t111091_ok : checkTreeNode 12 85 11 [3,1,0,10,9,7,5,0,0,2,6] [] [] t111091 = true := by
  dsimp only [t111091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150566_ok,t150567_ok,t150568_ok,t150569_ok]
  decide +kernel
def t111090 : CertTree := (.dual 3 [(1,p 0xba2420e2106162106)] [])
theorem t111090_ok : checkTreeNode 12 85 11 [3,1,10,0,9,7,5,0,0,2,6] [] [] t111090 = true := by
  decide +kernel
def t111089 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111089_ok : checkTreeNode 12 85 11 [3,1,0,0,9,7,5,0,0,2,6] [10] [] t111089 = true := by
  decide +kernel
def t111088 : CertTree := (.conflictDup 5 7 8 10)
theorem t111088_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,5,0,10,2,6] [] [] t111088 = true := by
  decide +kernel
def t111087 : CertTree := (.branch false t150562 [(2,t150563),(4,t150564),(8,t150565)])
theorem t111087_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,5,10,0,2,6] [] [] t111087 = true := by
  dsimp only [t111087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150562_ok,t150563_ok,t150564_ok,t150565_ok]
  decide +kernel
def t111086 : CertTree := (.branch false t150558 [(2,t150559),(7,t150560),(8,t150561)])
theorem t111086_ok : checkTreeNode 12 85 11 [3,1,0,9,10,7,5,0,0,2,6] [] [] t111086 = true := by
  dsimp only [t111086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150558_ok,t150559_ok,t150560_ok,t150561_ok]
  decide +kernel
def t111085 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t111085_ok : checkTreeNode 12 85 11 [3,1,10,9,0,7,5,0,0,2,6] [] [] t111085 = true := by
  decide +kernel
def t111084 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111084_ok : checkTreeNode 12 85 11 [3,1,0,9,0,7,5,0,0,2,6] [10] [] t111084 = true := by
  decide +kernel
def t111083 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111083_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,5,10,9,2,6] [] [] t111083 = true := by
  decide +kernel
def t111082 : CertTree := (.conflictDup 4 6 8 11)
theorem t111082_ok : checkTreeNode 12 85 11 [3,1,0,0,7,10,5,0,9,2,6] [] [] t111082 = true := by
  decide +kernel
def t111081 : CertTree := (.conflictDup 3 5 8 11)
theorem t111081_ok : checkTreeNode 12 85 11 [3,1,0,10,7,0,5,0,9,2,6] [] [] t111081 = true := by
  decide +kernel
def t111080 : CertTree := (.conflictDup 1 3 8 10)
theorem t111080_ok : checkTreeNode 12 85 11 [3,1,10,0,7,0,5,0,9,2,6] [] [] t111080 = true := by
  decide +kernel
def t111079 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t111079_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,5,0,9,2,6] [10] [] t111079 = true := by
  decide +kernel
def t111078 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111078_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,5,9,10,2,6] [] [] t111078 = true := by
  decide +kernel
def t111077 : CertTree := (.branch false t150554 [(2,t150555),(3,t150556),(8,t150557)])
theorem t111077_ok : checkTreeNode 12 85 11 [3,1,0,0,7,10,5,9,0,2,6] [] [] t111077 = true := by
  dsimp only [t111077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150554_ok,t150555_ok,t150556_ok,t150557_ok]
  decide +kernel
def t111076 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t111076_ok : checkTreeNode 12 85 11 [3,1,0,10,7,0,5,9,0,2,6] [] [] t111076 = true := by
  decide +kernel
def t111075 : CertTree := (.conflictDup 0 3 6 8)
theorem t111075_ok : checkTreeNode 12 85 11 [3,1,10,0,7,0,5,9,0,2,6] [] [] t111075 = true := by
  decide +kernel
def t111074 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t111074_ok : checkTreeNode 12 85 11 [3,1,0,0,7,0,5,9,0,2,6] [10] [] t111074 = true := by
  decide +kernel
def t111073 : CertTree := (.dual 10000 [(3333,p 0x890838b1c318818c2),(3334,p 0x84202108)] [])
theorem t111073_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,5,0,10,2,6] [] [] t111073 = true := by
  decide +kernel
def t111072 : CertTree := (.branch false t150550 [(2,t150551),(3,t150552),(8,t150553)])
theorem t111072_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,5,10,0,2,6] [] [] t111072 = true := by
  dsimp only [t111072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150550_ok,t150551_ok,t150552_ok,t150553_ok]
  decide +kernel
def t111071 : CertTree := (.branch false t150546 [(2,t150547),(7,t150548),(8,t150549)])
theorem t111071_ok : checkTreeNode 12 85 11 [3,1,0,10,7,9,5,0,0,2,6] [] [] t111071 = true := by
  dsimp only [t111071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150546_ok,t150547_ok,t150548_ok,t150549_ok]
  decide +kernel
def t111070 : CertTree := (.conflictDup 0 3 5 7)
theorem t111070_ok : checkTreeNode 12 85 11 [3,1,10,0,7,9,5,0,0,2,6] [] [] t111070 = true := by
  decide +kernel
def t111069 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111069_ok : checkTreeNode 12 85 11 [3,1,0,0,7,9,5,0,0,2,6] [10] [] t111069 = true := by
  decide +kernel
def t111068 : CertTree := (.branch false t150542 [(2,t150543),(5,t150544),(7,t150545)])
theorem t111068_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,5,0,10,2,6] [] [] t111068 = true := by
  dsimp only [t111068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150542_ok,t150543_ok,t150544_ok,t150545_ok]
  decide +kernel
def t111067 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t111067_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,5,10,0,2,6] [] [] t111067 = true := by
  decide +kernel
def t111066 : CertTree := (.branch false t150538 [(2,t150539),(7,t150540),(8,t150541)])
theorem t111066_ok : checkTreeNode 12 85 11 [3,1,0,9,7,10,5,0,0,2,6] [] [] t111066 = true := by
  dsimp only [t111066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150538_ok,t150539_ok,t150540_ok,t150541_ok]
  decide +kernel
def t111065 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t111065_ok : checkTreeNode 12 85 11 [3,1,10,9,7,0,5,0,0,2,6] [] [] t111065 = true := by
  decide +kernel
def t111064 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111064_ok : checkTreeNode 12 85 11 [3,1,0,9,7,0,5,0,0,2,6] [10] [] t111064 = true := by
  decide +kernel
def t111063 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111063_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,5,10,9,2,6] [] [] t111063 = true := by
  decide +kernel
def t111062 : CertTree := (.advance 8 10 t150537)
theorem t111062_ok : checkTreeNode 12 85 11 [3,1,0,7,0,10,5,0,9,2,6] [] [] t111062 = true := by
  dsimp only [t111062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150537_ok]
  decide +kernel
def t111061 : CertTree := (.conflictDup 3 5 8 11)
theorem t111061_ok : checkTreeNode 12 85 11 [3,1,0,7,10,0,5,0,9,2,6] [] [] t111061 = true := by
  decide +kernel
def t111060 : CertTree := (.conflictDup 2 4 8 11)
theorem t111060_ok : checkTreeNode 12 85 11 [3,1,10,7,0,0,5,0,9,2,6] [] [] t111060 = true := by
  decide +kernel
def t111059 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t111059_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,5,0,9,2,6] [10] [] t111059 = true := by
  decide +kernel
def t111058 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111058_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,5,9,10,2,6] [] [] t111058 = true := by
  decide +kernel
def t111057 : CertTree := (.branch false t150533 [(2,t150534),(4,t150535),(8,t150536)])
theorem t111057_ok : checkTreeNode 12 85 11 [3,1,0,7,0,10,5,9,0,2,6] [] [] t111057 = true := by
  dsimp only [t111057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150533_ok,t150534_ok,t150535_ok,t150536_ok]
  decide +kernel
def t111056 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t111056_ok : checkTreeNode 12 85 11 [3,1,0,7,10,0,5,9,0,2,6] [] [] t111056 = true := by
  decide +kernel
def t111055 : CertTree := (.conflictDup 0 3 6 8)
theorem t111055_ok : checkTreeNode 12 85 11 [3,1,10,7,0,0,5,9,0,2,6] [] [] t111055 = true := by
  decide +kernel
def t111054 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t111054_ok : checkTreeNode 12 85 11 [3,1,0,7,0,0,5,9,0,2,6] [10] [] t111054 = true := by
  decide +kernel
def t111053 : CertTree := (.branch false t150529 [(2,t150530),(4,t150531),(7,t150532)])
theorem t111053_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,5,0,10,2,6] [] [] t111053 = true := by
  dsimp only [t111053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150529_ok,t150530_ok,t150531_ok,t150532_ok]
  decide +kernel
def t111052 : CertTree := (.branch false t150525 [(2,t150526),(4,t150527),(8,t150528)])
theorem t111052_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,5,10,0,2,6] [] [] t111052 = true := by
  dsimp only [t111052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150525_ok,t150526_ok,t150527_ok,t150528_ok]
  decide +kernel
def t111051 : CertTree := (.branch false t150521 [(2,t150522),(7,t150523),(8,t150524)])
theorem t111051_ok : checkTreeNode 12 85 11 [3,1,0,7,10,9,5,0,0,2,6] [] [] t111051 = true := by
  dsimp only [t111051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150521_ok,t150522_ok,t150523_ok,t150524_ok]
  decide +kernel
def t111050 : CertTree := (.conflictDup 0 3 5 7)
theorem t111050_ok : checkTreeNode 12 85 11 [3,1,10,7,0,9,5,0,0,2,6] [] [] t111050 = true := by
  decide +kernel
def t111049 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111049_ok : checkTreeNode 12 85 11 [3,1,0,7,0,9,5,0,0,2,6] [10] [] t111049 = true := by
  decide +kernel
def t111048 : CertTree := (.dual 10000 [(556,p 0x2e5a0e44831439882c518828c2),(555,p 0x2e520e44731439882c518828c2),(1667,p 0x318c)] [])
theorem t111048_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,5,0,10,2,6] [] [] t111048 = true := by
  decide +kernel
def t111047 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831439882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t111047_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,5,10,0,2,6] [] [] t111047 = true := by
  decide +kernel
def t111046 : CertTree := (.branch false t150517 [(2,t150518),(7,t150519),(8,t150520)])
theorem t111046_ok : checkTreeNode 12 85 11 [3,1,0,7,9,10,5,0,0,2,6] [] [] t111046 = true := by
  dsimp only [t111046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150517_ok,t150518_ok,t150519_ok,t150520_ok]
  decide +kernel
def t111045 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t111045_ok : checkTreeNode 12 85 11 [3,1,10,7,9,0,5,0,0,2,6] [] [] t111045 = true := by
  decide +kernel
def t111044 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t111044_ok : checkTreeNode 12 85 11 [3,1,0,7,9,0,5,0,0,2,6] [10] [] t111044 = true := by
  decide +kernel
def t72974 : CertTree := (.dual 10002 [(667,p 0x5ca41c420c3cd24418820c2),(2000,p 0x42103491c318818c2),(2666,p 0x2108162108)] [])
theorem t72974_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,0,9,2,6] [] [] t72974 = true := by
  decide +kernel
def t72973 : CertTree := (.branch false t111094 [(2,t111095),(3,t111096),(4,t111097),(8,t111098)])
theorem t72973_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,9,0,2,6] [] [] t72973 = true := by
  dsimp only [t72973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111094_ok,t111095_ok,t111096_ok,t111097_ok,t111098_ok]
  decide +kernel
def t72972 : CertTree := (.branch false t111089 [(2,t111090),(3,t111091),(7,t111092),(8,t111093)])
theorem t72972_ok : checkTreeNode 12 85 10 [3,1,0,0,9,7,5,0,0,2,6] [] [] t72972 = true := by
  dsimp only [t72972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111089_ok,t111090_ok,t111091_ok,t111092_ok,t111093_ok]
  decide +kernel
def t72971 : CertTree := (.branch false t111084 [(2,t111085),(4,t111086),(7,t111087),(8,t111088)])
theorem t72971_ok : checkTreeNode 12 85 10 [3,1,0,9,0,7,5,0,0,2,6] [] [] t72971 = true := by
  dsimp only [t72971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111084_ok,t111085_ok,t111086_ok,t111087_ok,t111088_ok]
  decide +kernel
def t72970 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t72970_ok : checkTreeNode 12 85 10 [3,1,9,0,0,7,5,0,0,2,6] [] [] t72970 = true := by
  decide +kernel
def t72969 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t72969_ok : checkTreeNode 12 85 10 [3,1,0,0,0,7,5,0,0,2,6] [9] [] t72969 = true := by
  decide +kernel
def t72968 : CertTree := (.branch false t111079 [(2,t111080),(3,t111081),(5,t111082),(7,t111083)])
theorem t72968_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,0,9,2,6] [] [] t72968 = true := by
  dsimp only [t72968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111079_ok,t111080_ok,t111081_ok,t111082_ok,t111083_ok]
  decide +kernel
def t72967 : CertTree := (.branch false t111074 [(2,t111075),(3,t111076),(5,t111077),(8,t111078)])
theorem t72967_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,9,0,2,6] [] [] t72967 = true := by
  dsimp only [t72967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111074_ok,t111075_ok,t111076_ok,t111077_ok,t111078_ok]
  decide +kernel
def t72966 : CertTree := (.branch false t111069 [(2,t111070),(3,t111071),(7,t111072),(8,t111073)])
theorem t72966_ok : checkTreeNode 12 85 10 [3,1,0,0,7,9,5,0,0,2,6] [] [] t72966 = true := by
  dsimp only [t72966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111069_ok,t111070_ok,t111071_ok,t111072_ok,t111073_ok]
  decide +kernel
def t72965 : CertTree := (.branch false t111064 [(2,t111065),(5,t111066),(7,t111067),(8,t111068)])
theorem t72965_ok : checkTreeNode 12 85 10 [3,1,0,9,7,0,5,0,0,2,6] [] [] t72965 = true := by
  dsimp only [t72965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111064_ok,t111065_ok,t111066_ok,t111067_ok,t111068_ok]
  decide +kernel
def t72964 : CertTree := (.dual 16 [(1,p 0xbae5a0e44831478a41852082902),(1,p 0x5d121071e398a2c420c2104),(2,p 0x2a89083873182108)] [])
theorem t72964_ok : checkTreeNode 12 85 10 [3,1,9,0,7,0,5,0,0,2,6] [] [] t72964 = true := by
  decide +kernel
def t72963 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t72963_ok : checkTreeNode 12 85 10 [3,1,0,0,7,0,5,0,0,2,6] [9] [] t72963 = true := by
  decide +kernel
def t72962 : CertTree := (.branch false t111059 [(2,t111060),(4,t111061),(5,t111062),(7,t111063)])
theorem t72962_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,0,9,2,6] [] [] t72962 = true := by
  dsimp only [t72962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111059_ok,t111060_ok,t111061_ok,t111062_ok,t111063_ok]
  decide +kernel
def t72961 : CertTree := (.branch false t111054 [(2,t111055),(4,t111056),(5,t111057),(8,t111058)])
theorem t72961_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,9,0,2,6] [] [] t72961 = true := by
  dsimp only [t72961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111054_ok,t111055_ok,t111056_ok,t111057_ok,t111058_ok]
  decide +kernel
def t72960 : CertTree := (.branch false t111049 [(2,t111050),(4,t111051),(7,t111052),(8,t111053)])
theorem t72960_ok : checkTreeNode 12 85 10 [3,1,0,7,0,9,5,0,0,2,6] [] [] t72960 = true := by
  dsimp only [t72960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111049_ok,t111050_ok,t111051_ok,t111052_ok,t111053_ok]
  decide +kernel
def t72959 : CertTree := (.branch false t111044 [(2,t111045),(5,t111046),(7,t111047),(8,t111048)])
theorem t72959_ok : checkTreeNode 12 85 10 [3,1,0,7,9,0,5,0,0,2,6] [] [] t72959 = true := by
  dsimp only [t72959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111044_ok,t111045_ok,t111046_ok,t111047_ok,t111048_ok]
  decide +kernel
def t72958 : CertTree := (.dual 48 [(2,p 0xbae5a0e4d11ca40c51852882942),(1,p 0x2eb9283913c62902946),(2,p 0x175c841c89e3148),(3,p 0x1744841c79a2948),(1,p 0x21081a294a)] [])
theorem t72958_ok : checkTreeNode 12 85 10 [3,1,9,7,0,0,5,0,0,2,6] [] [] t72958 = true := by
  decide +kernel
def t72957 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t72957_ok : checkTreeNode 12 85 10 [3,1,0,7,0,0,5,0,0,2,6] [9] [] t72957 = true := by
  decide +kernel
def t39437 : CertTree := (.branch false t72969 [(2,t72970),(3,t72971),(4,t72972),(7,t72973),(8,t72974)])
theorem t39437_ok : checkTreeNode 12 85 9 [3,1,0,0,0,7,5,0,0,2,6] [] [] t39437 = true := by
  dsimp only [t39437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72969_ok,t72970_ok,t72971_ok,t72972_ok,t72973_ok,t72974_ok]
  decide +kernel
def t39436 : CertTree := (.branch false t72963 [(2,t72964),(3,t72965),(5,t72966),(7,t72967),(8,t72968)])
theorem t39436_ok : checkTreeNode 12 85 9 [3,1,0,0,7,0,5,0,0,2,6] [] [] t39436 = true := by
  dsimp only [t39436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72963_ok,t72964_ok,t72965_ok,t72966_ok,t72967_ok,t72968_ok]
  decide +kernel
def t39435 : CertTree := (.branch false t72957 [(2,t72958),(4,t72959),(5,t72960),(7,t72961),(8,t72962)])
theorem t39435_ok : checkTreeNode 12 85 9 [3,1,0,7,0,0,5,0,0,2,6] [] [] t39435 = true := by
  dsimp only [t39435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t72957_ok,t72958_ok,t72959_ok,t72960_ok,t72961_ok,t72962_ok]
  decide +kernel
def t19593 : CertTree := (.dual 9 [(1,p 0xa92838f3cb24418820c2),(1,p 0x890838f34b1c318818c2),(2,p 0x84206962108)] [])
theorem t19593_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,0,7,2,6] [] [] t19593 = true := by
  decide +kernel
def t19592 : CertTree := (.dual 9996 [(625,p 0x172d2816939544f2c518828c2),(312,p 0x172d2816939144f2c518828c2),(313,p 0x12948f2c91c318818c2),(312,p 0x79648e18c4)] [])
theorem t19592_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,7,0,2,6] [] [] t19592 = true := by
  decide +kernel
def t19591 : CertTree := (.advance 9 11 t39437)
theorem t19591_ok : checkTreeNode 12 85 8 [3,1,0,0,0,7,5,0,0,2,6] [] [] t19591 = true := by
  dsimp only [t19591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39437_ok]
  decide +kernel
def t19590 : CertTree := (.advance 9 11 t39436)
theorem t19590_ok : checkTreeNode 12 85 8 [3,1,0,0,7,0,5,0,0,2,6] [] [] t19590 = true := by
  dsimp only [t19590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39436_ok]
  decide +kernel
def t19589 : CertTree := (.advance 9 11 t39435)
theorem t19589_ok : checkTreeNode 12 85 8 [3,1,0,7,0,0,5,0,0,2,6] [] [] t19589 = true := by
  dsimp only [t19589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39435_ok]
  decide +kernel
def t19588 : CertTree := (.conflictDup 1 3 9 11)
theorem t19588_ok : checkTreeNode 12 85 8 [3,1,7,0,0,0,5,0,0,2,6] [] [] t19588 = true := by
  decide +kernel
def t19587 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t19587_ok : checkTreeNode 12 85 8 [3,1,0,0,0,0,5,0,0,2,6] [7] [] t19587 = true := by
  decide +kernel
def t9008 : CertTree := (.branch false t19587 [(2,t19588),(3,t19589),(4,t19590),(5,t19591),(7,t19592),(8,t19593)])
theorem t9008_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,5,0,0,2,6] [] [] t9008 = true := by
  dsimp only [t9008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19587_ok,t19588_ok,t19589_ok,t19590_ok,t19591_ok,t19592_ok,t19593_ok]
  decide +kernel
def t9007 : CertTree := (.dual 9999 [(238,p 0xb96b50b5a4b96839544f2c518828c2),(476,p 0xb96b50b5a4b9483933cf2c518828c2),(238,p 0xb96b50b5a4a9283913cd24418820c2),(715,p 0xb96b50b5a4890838f34b1c318818c2),(238,p 0xb5ac318c)] [])
theorem t9007_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,5,0,6,2,0] [] [] t9007 = true := by
  decide +kernel
def t9006 : CertTree := (.dual 10003 [(455,p 0xb96b5172d2814939144d2c518820c2),(454,p 0xb96b5172d2812939144d2c518820c2),(455,p 0xb96b5172d2812939144d24418820c2),(454,p 0x5cb5a8318c),(3637,p 0x5ad6)] [])
theorem t9006_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,5,6,0,2,0] [] [] t9006 = true := by
  decide +kernel
def t9005 : CertTree := (.dual 10003 [(139,p 0xb96b5175cb41c520c44f34618828c2),(278,p 0xb96b5175cb41c520c44f2c518820c2),(833,p 0xb96b51754841c420c3cd24418820c2),(417,p 0x5cb5a8ba2420e3cb1c318818c2)] [])
theorem t9005_ok : checkTreeNode 12 85 7 [3,1,0,0,0,6,5,0,0,2,0] [] [] t9005 = true := by
  decide +kernel
def t9004 : CertTree := (.dual 9999 [(833,p 0xb96b5175ca41c990628f2c518828c2),(834,p 0xb96b51744841c78c628b1c318818c2)] [])
theorem t9004_ok : checkTreeNode 12 85 7 [3,1,0,0,6,0,5,0,0,2,0] [] [] t9004 = true := by
  decide +kernel
def t9003 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t9003_ok : checkTreeNode 12 85 7 [3,1,0,6,0,0,5,0,0,2,0] [] [] t9003 = true := by
  decide +kernel
def t9002 : CertTree := (.dual 48 [(2,p 0xb96b5175cb41c9a278c41852082902),(1,p 0xb96b5175c941c89e68a41842082102),(2,p 0xb96b5175c841c89e68841842082102),(3,p 0xb96b51744841c79a2908),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t9002_ok : checkTreeNode 12 85 7 [3,1,6,0,0,0,5,0,0,2,0] [] [] t9002 = true := by
  decide +kernel
def t9001 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f34518828c2),(1,p 0x172d6a2eb9283913cd2c418820c2),(2,p 0x172d6a2eb9083913cd24418820c2),(3,p 0x172d6a2e890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t9001_ok : checkTreeNode 12 85 7 [3,1,0,0,0,0,5,0,0,2,0] [6] [] t9001 = true := by
  decide +kernel
def t3395 : CertTree := (.branch false t9001 [(2,t9002),(3,t9003),(4,t9004),(5,t9005),(7,t9006),(8,t9007),(10,t9008)])
theorem t3395_ok : checkTreeNode 12 85 6 [3,1,0,0,0,0,5,0,0,2,0] [] [] t3395 = true := by
  dsimp only [t3395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9001_ok,t9002_ok,t9003_ok,t9004_ok,t9005_ok,t9006_ok,t9007_ok,t9008_ok]
  decide +kernel
end Pure12L85
