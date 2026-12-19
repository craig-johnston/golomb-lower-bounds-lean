import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208722 : CertTree := (.conflictDup 2 4 7 11)
theorem t208722_ok : checkTreeNode 12 85 16 [1,3,15,13,6,8,10,12,9,2,5] [] [] t208722 = true := by
  decide +kernel
def t208721 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208721_ok : checkTreeNode 12 85 16 [1,3,0,13,6,8,10,12,9,2,5] [15] [] t208721 = true := by
  decide +kernel
def t203164 : CertTree := (.branch false t208721 [(2,t208722)])
theorem t203164_ok : checkTreeNode 12 85 15 [1,3,0,13,6,8,10,12,9,2,5] [] [] t203164 = true := by
  dsimp only [t203164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208721_ok,t208722_ok]
  decide +kernel
def t203163 : CertTree := (.conflictDup 1 3 8 11)
theorem t203163_ok : checkTreeNode 12 85 15 [1,3,14,6,9,13,11,8,10,2,5] [] [] t203163 = true := by
  decide +kernel
def t203162 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t203162_ok : checkTreeNode 12 85 15 [1,3,0,6,9,13,11,8,10,2,5] [14] [] t203162 = true := by
  decide +kernel
def t190344 : CertTree := (.advance 4 6 t203164)
theorem t190344_ok : checkTreeNode 12 85 14 [1,3,0,13,6,8,10,12,9,2,5] [] [] t190344 = true := by
  dsimp only [t190344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203164_ok]
  decide +kernel
def t190343 : CertTree := (.conflictDup 1 3 8 11)
theorem t190343_ok : checkTreeNode 12 85 14 [1,3,13,0,6,8,10,12,9,2,5] [] [] t190343 = true := by
  decide +kernel
def t190342 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t190342_ok : checkTreeNode 12 85 14 [1,3,0,0,6,8,10,12,9,2,5] [13] [] t190342 = true := by
  decide +kernel
def t190341 : CertTree := (.conflictDup 4 7 7 10)
theorem t190341_ok : checkTreeNode 12 85 14 [1,3,0,9,6,8,11,13,10,2,5] [] [] t190341 = true := by
  decide +kernel
def t190340 : CertTree := (.conflictDup 0 3 8 11)
theorem t190340_ok : checkTreeNode 12 85 14 [1,3,13,9,6,8,11,0,10,2,5] [] [] t190340 = true := by
  decide +kernel
def t190339 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190339_ok : checkTreeNode 12 85 14 [1,3,0,9,6,8,11,0,10,2,5] [13] [] t190339 = true := by
  decide +kernel
def t190338 : CertTree := (.conflictDup 4 6 7 9)
theorem t190338_ok : checkTreeNode 12 85 14 [1,3,0,8,6,13,12,10,9,2,5] [] [] t190338 = true := by
  decide +kernel
def t190337 : CertTree := (.conflictDup 1 3 8 11)
theorem t190337_ok : checkTreeNode 12 85 14 [1,3,13,8,6,0,12,10,9,2,5] [] [] t190337 = true := by
  decide +kernel
def t190336 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190336_ok : checkTreeNode 12 85 14 [1,3,0,8,6,0,12,10,9,2,5] [13] [] t190336 = true := by
  decide +kernel
def t190335 : CertTree := (.conflictDup 5 7 7 10)
theorem t190335_ok : checkTreeNode 12 85 14 [1,3,0,8,6,13,10,12,9,2,5] [] [] t190335 = true := by
  decide +kernel
def t190334 : CertTree := (.conflictDup 1 3 8 11)
theorem t190334_ok : checkTreeNode 12 85 14 [1,3,13,8,6,0,10,12,9,2,5] [] [] t190334 = true := by
  decide +kernel
def t190333 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190333_ok : checkTreeNode 12 85 14 [1,3,0,8,6,0,10,12,9,2,5] [13] [] t190333 = true := by
  decide +kernel
def t190332 : CertTree := (.conflictDup 5 7 7 9)
theorem t190332_ok : checkTreeNode 12 85 14 [1,3,0,8,6,12,10,13,9,2,5] [] [] t190332 = true := by
  decide +kernel
def t190331 : CertTree := (.conflictDup 1 3 8 11)
theorem t190331_ok : checkTreeNode 12 85 14 [1,3,13,8,6,12,10,0,9,2,5] [] [] t190331 = true := by
  decide +kernel
def t190330 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190330_ok : checkTreeNode 12 85 14 [1,3,0,8,6,12,10,0,9,2,5] [13] [] t190330 = true := by
  decide +kernel
def t190329 : CertTree := (.conflictDup 4 6 7 9)
theorem t190329_ok : checkTreeNode 12 85 14 [1,3,0,8,6,13,11,9,10,2,5] [] [] t190329 = true := by
  decide +kernel
def t190328 : CertTree := (.conflictDup 0 3 8 11)
theorem t190328_ok : checkTreeNode 12 85 14 [1,3,13,8,6,0,11,9,10,2,5] [] [] t190328 = true := by
  decide +kernel
def t190327 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190327_ok : checkTreeNode 12 85 14 [1,3,0,8,6,0,11,9,10,2,5] [13] [] t190327 = true := by
  decide +kernel
def t190326 : CertTree := (.conflictDup 4 7 7 11)
theorem t190326_ok : checkTreeNode 12 85 14 [1,3,0,8,6,13,9,11,10,2,5] [] [] t190326 = true := by
  decide +kernel
def t190325 : CertTree := (.conflictDup 0 3 8 11)
theorem t190325_ok : checkTreeNode 12 85 14 [1,3,13,8,6,0,9,11,10,2,5] [] [] t190325 = true := by
  decide +kernel
def t190324 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190324_ok : checkTreeNode 12 85 14 [1,3,0,8,6,0,9,11,10,2,5] [13] [] t190324 = true := by
  decide +kernel
def t190323 : CertTree := (.conflictDup 3 6 7 9)
theorem t190323_ok : checkTreeNode 12 85 14 [1,3,0,8,6,9,11,13,10,2,5] [] [] t190323 = true := by
  decide +kernel
def t190322 : CertTree := (.conflictDup 0 3 8 11)
theorem t190322_ok : checkTreeNode 12 85 14 [1,3,13,8,6,9,11,0,10,2,5] [] [] t190322 = true := by
  decide +kernel
def t190321 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190321_ok : checkTreeNode 12 85 14 [1,3,0,8,6,9,11,0,10,2,5] [13] [] t190321 = true := by
  decide +kernel
def t190320 : CertTree := (.branch false t203162 [(2,t203163)])
theorem t190320_ok : checkTreeNode 12 85 14 [1,3,0,6,9,13,11,8,10,2,5] [] [] t190320 = true := by
  dsimp only [t190320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203162_ok,t203163_ok]
  decide +kernel
def t190319 : CertTree := (.conflictDup 0 3 8 11)
theorem t190319_ok : checkTreeNode 12 85 14 [1,3,13,6,9,0,11,8,10,2,5] [] [] t190319 = true := by
  decide +kernel
def t190318 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t190318_ok : checkTreeNode 12 85 14 [1,3,0,6,9,0,11,8,10,2,5] [13] [] t190318 = true := by
  decide +kernel
def t164723 : CertTree := (.branch false t190342 [(2,t190343),(3,t190344)])
theorem t164723_ok : checkTreeNode 12 85 13 [1,3,0,0,6,8,10,12,9,2,5] [] [] t164723 = true := by
  dsimp only [t164723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190342_ok,t190343_ok,t190344_ok]
  decide +kernel
def t164722 : CertTree := (.conflictDup 3 5 5 7)
theorem t164722_ok : checkTreeNode 12 85 13 [1,3,0,12,6,8,10,0,9,2,5] [] [] t164722 = true := by
  decide +kernel
def t164721 : CertTree := (.conflictDup 0 3 8 11)
theorem t164721_ok : checkTreeNode 12 85 13 [1,3,12,0,6,8,10,0,9,2,5] [] [] t164721 = true := by
  decide +kernel
def t164720 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t164720_ok : checkTreeNode 12 85 13 [1,3,0,0,6,8,10,0,9,2,5] [12] [] t164720 = true := by
  decide +kernel
def t164719 : CertTree := (.conflictDup 6 8 8 11)
theorem t164719_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,10,9,12,2,5] [] [] t164719 = true := by
  decide +kernel
def t164718 : CertTree := (.conflictDup 0 4 5 8)
theorem t164718_ok : checkTreeNode 12 85 13 [1,3,12,11,6,8,10,9,0,2,5] [] [] t164718 = true := by
  decide +kernel
def t164717 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164717_ok : checkTreeNode 12 85 13 [1,3,0,11,6,8,10,9,0,2,5] [12] [] t164717 = true := by
  decide +kernel
def t164716 : CertTree := (.conflictDup 5 7 7 9)
theorem t164716_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,12,9,11,2,5] [] [] t164716 = true := by
  decide +kernel
def t164715 : CertTree := (.conflictDup 2 4 7 10)
theorem t164715_ok : checkTreeNode 12 85 13 [1,3,12,10,6,8,0,9,11,2,5] [] [] t164715 = true := by
  decide +kernel
def t164714 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t164714_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,0,9,11,2,5] [12] [] t164714 = true := by
  decide +kernel
def t164713 : CertTree := (.conflictDup 5 7 8 11)
theorem t164713_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,11,9,12,2,5] [] [] t164713 = true := by
  decide +kernel
def t164712 : CertTree := (.conflictDup 2 5 5 8)
theorem t164712_ok : checkTreeNode 12 85 13 [1,3,12,10,6,8,11,9,0,2,5] [] [] t164712 = true := by
  decide +kernel
def t164711 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164711_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,11,9,0,2,5] [12] [] t164711 = true := by
  decide +kernel
def t164710 : CertTree := (.conflictDup 4 7 7 9)
theorem t164710_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,9,12,11,2,5] [] [] t164710 = true := by
  decide +kernel
def t164709 : CertTree := (.conflictDup 0 3 3 5)
theorem t164709_ok : checkTreeNode 12 85 13 [1,3,12,10,6,8,9,0,11,2,5] [] [] t164709 = true := by
  decide +kernel
def t164708 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164708_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,9,0,11,2,5] [12] [] t164708 = true := by
  decide +kernel
def t164707 : CertTree := (.conflictDup 4 6 8 10)
theorem t164707_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,9,11,12,2,5] [] [] t164707 = true := by
  decide +kernel
def t164706 : CertTree := (.conflictDup 2 5 5 8)
theorem t164706_ok : checkTreeNode 12 85 13 [1,3,12,10,6,8,9,11,0,2,5] [] [] t164706 = true := by
  decide +kernel
def t164705 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164705_ok : checkTreeNode 12 85 13 [1,3,0,10,6,8,9,11,0,2,5] [12] [] t164705 = true := by
  decide +kernel
def t164704 : CertTree := (.branch false t190339 [(2,t190340),(7,t190341)])
theorem t164704_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,11,0,10,2,5] [] [] t164704 = true := by
  dsimp only [t164704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190339_ok,t190340_ok,t190341_ok]
  decide +kernel
def t164703 : CertTree := (.conflictDup 5 7 8 11)
theorem t164703_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,11,10,12,2,5] [] [] t164703 = true := by
  decide +kernel
def t164702 : CertTree := (.conflictDup 2 4 6 8)
theorem t164702_ok : checkTreeNode 12 85 13 [1,3,12,9,6,8,11,10,0,2,5] [] [] t164702 = true := by
  decide +kernel
def t164701 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164701_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,11,10,0,2,5] [12] [] t164701 = true := by
  decide +kernel
def t164700 : CertTree := (.conflictDup 4 6 8 10)
theorem t164700_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,10,11,12,2,5] [] [] t164700 = true := by
  decide +kernel
def t164699 : CertTree := (.conflictDup 2 4 6 8)
theorem t164699_ok : checkTreeNode 12 85 13 [1,3,12,9,6,8,10,11,0,2,5] [] [] t164699 = true := by
  decide +kernel
def t164698 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164698_ok : checkTreeNode 12 85 13 [1,3,0,9,6,8,10,11,0,2,5] [12] [] t164698 = true := by
  decide +kernel
def t164697 : CertTree := (.branch false t190336 [(2,t190337),(5,t190338)])
theorem t164697_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,12,10,9,2,5] [] [] t164697 = true := by
  dsimp only [t164697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190336_ok,t190337_ok,t190338_ok]
  decide +kernel
def t164696 : CertTree := (.conflictDup 3 6 7 11)
theorem t164696_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,0,10,9,2,5] [] [] t164696 = true := by
  decide +kernel
def t164695 : CertTree := (.conflictDup 0 3 8 11)
theorem t164695_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,0,10,9,2,5] [] [] t164695 = true := by
  decide +kernel
def t164694 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t164694_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,0,10,9,2,5] [12] [] t164694 = true := by
  decide +kernel
def t164693 : CertTree := (.branch false t190333 [(2,t190334),(5,t190335)])
theorem t164693_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,10,12,9,2,5] [] [] t164693 = true := by
  dsimp only [t164693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190333_ok,t190334_ok,t190335_ok]
  decide +kernel
def t164692 : CertTree := (.branch false t190330 [(2,t190331),(7,t190332)])
theorem t164692_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,10,0,9,2,5] [] [] t164692 = true := by
  dsimp only [t164692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190330_ok,t190331_ok,t190332_ok]
  decide +kernel
def t164691 : CertTree := (.conflictDup 0 3 8 11)
theorem t164691_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,10,0,9,2,5] [] [] t164691 = true := by
  decide +kernel
def t164690 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t164690_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,10,0,9,2,5] [12] [] t164690 = true := by
  decide +kernel
def t164689 : CertTree := (.branch false t190327 [(2,t190328),(5,t190329)])
theorem t164689_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,11,9,10,2,5] [] [] t164689 = true := by
  dsimp only [t164689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190327_ok,t190328_ok,t190329_ok]
  decide +kernel
def t164688 : CertTree := (.conflictDup 4 6 8 11)
theorem t164688_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,10,9,11,2,5] [] [] t164688 = true := by
  decide +kernel
def t164687 : CertTree := (.conflictDup 2 4 7 9)
theorem t164687_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,10,9,11,2,5] [] [] t164687 = true := by
  decide +kernel
def t164686 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164686_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,10,9,11,2,5] [12] [] t164686 = true := by
  decide +kernel
def t164685 : CertTree := (.conflictDup 6 8 8 11)
theorem t164685_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,10,9,12,2,5] [] [] t164685 = true := by
  decide +kernel
def t164684 : CertTree := (.conflictDup 0 5 5 8)
theorem t164684_ok : checkTreeNode 12 85 13 [1,3,12,8,6,11,10,9,0,2,5] [] [] t164684 = true := by
  decide +kernel
def t164683 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164683_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,10,9,0,2,5] [12] [] t164683 = true := by
  decide +kernel
def t164682 : CertTree := (.conflictDup 5 7 7 10)
theorem t164682_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,12,9,11,2,5] [] [] t164682 = true := by
  decide +kernel
def t164681 : CertTree := (.conflictDup 2 4 7 9)
theorem t164681_ok : checkTreeNode 12 85 13 [1,3,12,8,6,10,0,9,11,2,5] [] [] t164681 = true := by
  decide +kernel
def t164680 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t164680_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,0,9,11,2,5] [12] [] t164680 = true := by
  decide +kernel
def t164679 : CertTree := (.conflictDup 3 5 8 10)
theorem t164679_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,11,9,12,2,5] [] [] t164679 = true := by
  decide +kernel
def t164678 : CertTree := (.conflictDup 2 4 6 8)
theorem t164678_ok : checkTreeNode 12 85 13 [1,3,12,8,6,10,11,9,0,2,5] [] [] t164678 = true := by
  decide +kernel
def t164677 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164677_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,11,9,0,2,5] [12] [] t164677 = true := by
  decide +kernel
def t164676 : CertTree := (.branch false t190324 [(2,t190325),(5,t190326)])
theorem t164676_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,9,11,10,2,5] [] [] t164676 = true := by
  dsimp only [t164676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190324_ok,t190325_ok,t190326_ok]
  decide +kernel
def t164675 : CertTree := (.conflictDup 4 6 8 11)
theorem t164675_ok : checkTreeNode 12 85 13 [1,3,0,8,6,12,9,10,11,2,5] [] [] t164675 = true := by
  decide +kernel
def t164674 : CertTree := (.conflictDup 1 4 7 10)
theorem t164674_ok : checkTreeNode 12 85 13 [1,3,12,8,6,0,9,10,11,2,5] [] [] t164674 = true := by
  decide +kernel
def t164673 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164673_ok : checkTreeNode 12 85 13 [1,3,0,8,6,0,9,10,11,2,5] [12] [] t164673 = true := by
  decide +kernel
def t164672 : CertTree := (.conflictDup 6 8 8 11)
theorem t164672_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,9,10,12,2,5] [] [] t164672 = true := by
  decide +kernel
def t164671 : CertTree := (.conflictDup 0 5 5 8)
theorem t164671_ok : checkTreeNode 12 85 13 [1,3,12,8,6,11,9,10,0,2,5] [] [] t164671 = true := by
  decide +kernel
def t164670 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164670_ok : checkTreeNode 12 85 13 [1,3,0,8,6,11,9,10,0,2,5] [12] [] t164670 = true := by
  decide +kernel
def t164669 : CertTree := (.conflictDup 4 7 7 10)
theorem t164669_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,9,12,11,2,5] [] [] t164669 = true := by
  decide +kernel
def t164668 : CertTree := (.conflictDup 0 3 4 6)
theorem t164668_ok : checkTreeNode 12 85 13 [1,3,12,8,6,10,9,0,11,2,5] [] [] t164668 = true := by
  decide +kernel
def t164667 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164667_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,9,0,11,2,5] [12] [] t164667 = true := by
  decide +kernel
def t164666 : CertTree := (.conflictDup 5 7 8 11)
theorem t164666_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,9,11,12,2,5] [] [] t164666 = true := by
  decide +kernel
def t164665 : CertTree := (.conflictDup 2 4 6 8)
theorem t164665_ok : checkTreeNode 12 85 13 [1,3,12,8,6,10,9,11,0,2,5] [] [] t164665 = true := by
  decide +kernel
def t164664 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164664_ok : checkTreeNode 12 85 13 [1,3,0,8,6,10,9,11,0,2,5] [12] [] t164664 = true := by
  decide +kernel
def t164663 : CertTree := (.branch false t190321 [(2,t190322),(7,t190323)])
theorem t164663_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,11,0,10,2,5] [] [] t164663 = true := by
  dsimp only [t164663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190321_ok,t190322_ok,t190323_ok]
  decide +kernel
def t164662 : CertTree := (.conflictDup 3 5 8 10)
theorem t164662_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,11,10,12,2,5] [] [] t164662 = true := by
  decide +kernel
def t164661 : CertTree := (.conflictDup 0 5 5 8)
theorem t164661_ok : checkTreeNode 12 85 13 [1,3,12,8,6,9,11,10,0,2,5] [] [] t164661 = true := by
  decide +kernel
def t164660 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164660_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,11,10,0,2,5] [12] [] t164660 = true := by
  decide +kernel
def t164659 : CertTree := (.conflictDup 4 7 7 10)
theorem t164659_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,10,12,11,2,5] [] [] t164659 = true := by
  decide +kernel
def t164658 : CertTree := (.conflictDup 1 3 4 6)
theorem t164658_ok : checkTreeNode 12 85 13 [1,3,12,8,6,9,10,0,11,2,5] [] [] t164658 = true := by
  decide +kernel
def t164657 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t164657_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,10,0,11,2,5] [12] [] t164657 = true := by
  decide +kernel
def t164656 : CertTree := (.conflictDup 5 7 8 11)
theorem t164656_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,10,11,12,2,5] [] [] t164656 = true := by
  decide +kernel
def t164655 : CertTree := (.conflictDup 0 5 5 8)
theorem t164655_ok : checkTreeNode 12 85 13 [1,3,12,8,6,9,10,11,0,2,5] [] [] t164655 = true := by
  decide +kernel
def t164654 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164654_ok : checkTreeNode 12 85 13 [1,3,0,8,6,9,10,11,0,2,5] [12] [] t164654 = true := by
  decide +kernel
def t164653 : CertTree := (.conflictDup 5 7 7 10)
theorem t164653_ok : checkTreeNode 12 85 13 [1,3,0,6,10,12,9,8,11,2,5] [] [] t164653 = true := by
  decide +kernel
def t164652 : CertTree := (.conflictDup 2 4 8 11)
theorem t164652_ok : checkTreeNode 12 85 13 [1,3,12,6,10,0,9,8,11,2,5] [] [] t164652 = true := by
  decide +kernel
def t164651 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t164651_ok : checkTreeNode 12 85 13 [1,3,0,6,10,0,9,8,11,2,5] [12] [] t164651 = true := by
  decide +kernel
def t164650 : CertTree := (.conflictDup 3 6 7 11)
theorem t164650_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,9,8,12,2,5] [] [] t164650 = true := by
  decide +kernel
def t164649 : CertTree := (.conflictDup 2 5 5 8)
theorem t164649_ok : checkTreeNode 12 85 13 [1,3,12,6,10,11,9,8,0,2,5] [] [] t164649 = true := by
  decide +kernel
def t164648 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164648_ok : checkTreeNode 12 85 13 [1,3,0,6,10,11,9,8,0,2,5] [12] [] t164648 = true := by
  decide +kernel
def t164647 : CertTree := (.conflictDup 5 7 8 11)
theorem t164647_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,10,8,12,2,5] [] [] t164647 = true := by
  decide +kernel
def t164646 : CertTree := (.conflictDup 2 4 6 8)
theorem t164646_ok : checkTreeNode 12 85 13 [1,3,12,6,11,9,10,8,0,2,5] [] [] t164646 = true := by
  decide +kernel
def t164645 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164645_ok : checkTreeNode 12 85 13 [1,3,0,6,11,9,10,8,0,2,5] [12] [] t164645 = true := by
  decide +kernel
def t164644 : CertTree := (.conflictDup 5 7 8 11)
theorem t164644_ok : checkTreeNode 12 85 13 [1,3,11,6,0,9,10,8,12,2,5] [] [] t164644 = true := by
  decide +kernel
def t164643 : CertTree := (.conflictDup 3 5 6 8)
theorem t164643_ok : checkTreeNode 12 85 13 [1,3,11,6,12,9,10,8,0,2,5] [] [] t164643 = true := by
  decide +kernel
def t164642 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t164642_ok : checkTreeNode 12 85 13 [1,3,11,6,0,9,10,8,0,2,5] [12] [] t164642 = true := by
  decide +kernel
def t164641 : CertTree := (.branch false t190318 [(2,t190319),(5,t190320)])
theorem t164641_ok : checkTreeNode 12 85 13 [1,3,0,6,9,0,11,8,10,2,5] [] [] t164641 = true := by
  dsimp only [t164641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190318_ok,t190319_ok,t190320_ok]
  decide +kernel
def t164640 : CertTree := (.conflictDup 4 6 7 9)
theorem t164640_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,10,8,12,2,5] [] [] t164640 = true := by
  decide +kernel
def t164639 : CertTree := (.conflictDup 2 4 6 8)
theorem t164639_ok : checkTreeNode 12 85 13 [1,3,12,6,9,11,10,8,0,2,5] [] [] t164639 = true := by
  decide +kernel
def t164638 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t164638_ok : checkTreeNode 12 85 13 [1,3,0,6,9,11,10,8,0,2,5] [12] [] t164638 = true := by
  decide +kernel
def t127773 : CertTree := (.branch false t164720 [(2,t164721),(3,t164722),(7,t164723)])
theorem t127773_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,10,0,9,2,5] [] [] t127773 = true := by
  dsimp only [t127773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164720_ok,t164721_ok,t164722_ok,t164723_ok]
  decide +kernel
def t127772 : CertTree := (.conflictDup 5 7 7 9)
theorem t127772_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,11,9,10,2,5] [] [] t127772 = true := by
  decide +kernel
def t127771 : CertTree := (.conflictDup 3 5 8 11)
theorem t127771_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,0,9,10,2,5] [] [] t127771 = true := by
  decide +kernel
def t127770 : CertTree := (.conflictDup 1 3 4 6)
theorem t127770_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,0,9,10,2,5] [] [] t127770 = true := by
  decide +kernel
def t127769 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t127769_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,0,9,10,2,5] [11] [] t127769 = true := by
  decide +kernel
def t127768 : CertTree := (.conflictDup 5 7 8 11)
theorem t127768_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,10,9,11,2,5] [] [] t127768 = true := by
  decide +kernel
def t127767 : CertTree := (.branch false t164717 [(2,t164718),(8,t164719)])
theorem t127767_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,10,9,0,2,5] [] [] t127767 = true := by
  dsimp only [t127767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164717_ok,t164718_ok,t164719_ok]
  decide +kernel
def t127766 : CertTree := (.conflictDup 1 3 4 6)
theorem t127766_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,10,9,0,2,5] [] [] t127766 = true := by
  decide +kernel
def t127765 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127765_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,10,9,0,2,5] [11] [] t127765 = true := by
  decide +kernel
def t127764 : CertTree := (.branch false t164714 [(2,t164715),(6,t164716)])
theorem t127764_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,0,9,11,2,5] [] [] t127764 = true := by
  dsimp only [t127764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164714_ok,t164715_ok,t164716_ok]
  decide +kernel
def t127763 : CertTree := (.branch false t164711 [(2,t164712),(8,t164713)])
theorem t127763_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,11,9,0,2,5] [] [] t127763 = true := by
  dsimp only [t127763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164711_ok,t164712_ok,t164713_ok]
  decide +kernel
def t127762 : CertTree := (.conflictDup 1 3 4 6)
theorem t127762_ok : checkTreeNode 12 85 12 [1,3,11,10,6,8,0,9,0,2,5] [] [] t127762 = true := by
  decide +kernel
def t127761 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127761_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,0,9,0,2,5] [11] [] t127761 = true := by
  decide +kernel
def t127760 : CertTree := (.conflictDup 4 7 7 10)
theorem t127760_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,9,10,11,2,5] [] [] t127760 = true := by
  decide +kernel
def t127759 : CertTree := (.conflictDup 3 5 5 7)
theorem t127759_ok : checkTreeNode 12 85 12 [1,3,0,11,6,8,9,10,0,2,5] [] [] t127759 = true := by
  decide +kernel
def t127758 : CertTree := (.conflictDup 1 3 4 6)
theorem t127758_ok : checkTreeNode 12 85 12 [1,3,11,0,6,8,9,10,0,2,5] [] [] t127758 = true := by
  decide +kernel
def t127757 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t127757_ok : checkTreeNode 12 85 12 [1,3,0,0,6,8,9,10,0,2,5] [11] [] t127757 = true := by
  decide +kernel
def t127756 : CertTree := (.branch false t164708 [(2,t164709),(7,t164710)])
theorem t127756_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,9,0,11,2,5] [] [] t127756 = true := by
  dsimp only [t127756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164708_ok,t164709_ok,t164710_ok]
  decide +kernel
def t127755 : CertTree := (.branch false t164705 [(2,t164706),(8,t164707)])
theorem t127755_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,9,11,0,2,5] [] [] t127755 = true := by
  dsimp only [t127755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164705_ok,t164706_ok,t164707_ok]
  decide +kernel
def t127754 : CertTree := (.conflictDup 1 3 4 6)
theorem t127754_ok : checkTreeNode 12 85 12 [1,3,11,10,6,8,9,0,0,2,5] [] [] t127754 = true := by
  decide +kernel
def t127753 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127753_ok : checkTreeNode 12 85 12 [1,3,0,10,6,8,9,0,0,2,5] [11] [] t127753 = true := by
  decide +kernel
def t127752 : CertTree := (.conflictDup 3 6 7 10)
theorem t127752_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,0,11,10,2,5] [] [] t127752 = true := by
  decide +kernel
def t127751 : CertTree := (.advance 8 10 t164704)
theorem t127751_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,11,0,10,2,5] [] [] t127751 = true := by
  dsimp only [t127751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164704_ok]
  decide +kernel
def t127750 : CertTree := (.conflictDup 1 3 4 6)
theorem t127750_ok : checkTreeNode 12 85 12 [1,3,11,9,6,8,0,0,10,2,5] [] [] t127750 = true := by
  decide +kernel
def t127749 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t127749_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,0,0,10,2,5] [11] [] t127749 = true := by
  decide +kernel
def t127748 : CertTree := (.conflictDup 3 6 7 10)
theorem t127748_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,0,10,11,2,5] [] [] t127748 = true := by
  decide +kernel
def t127747 : CertTree := (.branch false t164701 [(2,t164702),(8,t164703)])
theorem t127747_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,11,10,0,2,5] [] [] t127747 = true := by
  dsimp only [t127747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164701_ok,t164702_ok,t164703_ok]
  decide +kernel
def t127746 : CertTree := (.conflictDup 1 3 4 6)
theorem t127746_ok : checkTreeNode 12 85 12 [1,3,11,9,6,8,0,10,0,2,5] [] [] t127746 = true := by
  decide +kernel
def t127745 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127745_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,0,10,0,2,5] [11] [] t127745 = true := by
  decide +kernel
def t127744 : CertTree := (.conflictDup 5 7 8 11)
theorem t127744_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,10,0,11,2,5] [] [] t127744 = true := by
  decide +kernel
def t127743 : CertTree := (.branch false t164698 [(2,t164699),(8,t164700)])
theorem t127743_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,10,11,0,2,5] [] [] t127743 = true := by
  dsimp only [t127743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164698_ok,t164699_ok,t164700_ok]
  decide +kernel
def t127742 : CertTree := (.conflictDup 0 4 4 7)
theorem t127742_ok : checkTreeNode 12 85 12 [1,3,11,9,6,8,10,0,0,2,5] [] [] t127742 = true := by
  decide +kernel
def t127741 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127741_ok : checkTreeNode 12 85 12 [1,3,0,9,6,8,10,0,0,2,5] [11] [] t127741 = true := by
  decide +kernel
def t127740 : CertTree := (.branch false t164694 [(2,t164695),(5,t164696),(6,t164697)])
theorem t127740_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,0,10,9,2,5] [] [] t127740 = true := by
  dsimp only [t127740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164694_ok,t164695_ok,t164696_ok,t164697_ok]
  decide +kernel
def t127739 : CertTree := (.branch false t164690 [(2,t164691),(5,t164692),(7,t164693)])
theorem t127739_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,10,0,9,2,5] [] [] t127739 = true := by
  dsimp only [t127739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164690_ok,t164691_ok,t164692_ok,t164693_ok]
  decide +kernel
def t127738 : CertTree := (.advance 8 10 t164689)
theorem t127738_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,11,9,10,2,5] [] [] t127738 = true := by
  dsimp only [t127738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164689_ok]
  decide +kernel
def t127737 : CertTree := (.conflictDup 4 6 8 11)
theorem t127737_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,0,9,10,2,5] [] [] t127737 = true := by
  decide +kernel
def t127736 : CertTree := (.conflictDup 2 4 7 9)
theorem t127736_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,0,9,10,2,5] [] [] t127736 = true := by
  decide +kernel
def t127735 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t127735_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,0,9,10,2,5] [11] [] t127735 = true := by
  decide +kernel
def t127734 : CertTree := (.branch false t164686 [(2,t164687),(5,t164688)])
theorem t127734_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,10,9,11,2,5] [] [] t127734 = true := by
  dsimp only [t127734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164686_ok,t164687_ok,t164688_ok]
  decide +kernel
def t127733 : CertTree := (.branch false t164683 [(2,t164684),(8,t164685)])
theorem t127733_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,10,9,0,2,5] [] [] t127733 = true := by
  dsimp only [t127733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164683_ok,t164684_ok,t164685_ok]
  decide +kernel
def t127732 : CertTree := (.conflictDup 2 4 6 8)
theorem t127732_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,10,9,0,2,5] [] [] t127732 = true := by
  decide +kernel
def t127731 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127731_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,10,9,0,2,5] [11] [] t127731 = true := by
  decide +kernel
def t127730 : CertTree := (.branch false t164680 [(2,t164681),(6,t164682)])
theorem t127730_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,0,9,11,2,5] [] [] t127730 = true := by
  dsimp only [t127730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164680_ok,t164681_ok,t164682_ok]
  decide +kernel
def t127729 : CertTree := (.branch false t164677 [(2,t164678),(8,t164679)])
theorem t127729_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,11,9,0,2,5] [] [] t127729 = true := by
  dsimp only [t127729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164677_ok,t164678_ok,t164679_ok]
  decide +kernel
def t127728 : CertTree := (.conflictDup 1 3 3 5)
theorem t127728_ok : checkTreeNode 12 85 12 [1,3,11,8,6,10,0,9,0,2,5] [] [] t127728 = true := by
  decide +kernel
def t127727 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127727_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,0,9,0,2,5] [11] [] t127727 = true := by
  decide +kernel
def t127726 : CertTree := (.advance 8 10 t164676)
theorem t127726_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,9,11,10,2,5] [] [] t127726 = true := by
  dsimp only [t127726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164676_ok]
  decide +kernel
def t127725 : CertTree := (.conflictDup 4 6 8 11)
theorem t127725_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,9,0,10,2,5] [] [] t127725 = true := by
  decide +kernel
def t127724 : CertTree := (.conflictDup 1 3 3 5)
theorem t127724_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,9,0,10,2,5] [] [] t127724 = true := by
  decide +kernel
def t127723 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t127723_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,9,0,10,2,5] [11] [] t127723 = true := by
  decide +kernel
def t127722 : CertTree := (.branch false t164673 [(2,t164674),(5,t164675)])
theorem t127722_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,9,10,11,2,5] [] [] t127722 = true := by
  dsimp only [t127722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164673_ok,t164674_ok,t164675_ok]
  decide +kernel
def t127721 : CertTree := (.branch false t164670 [(2,t164671),(8,t164672)])
theorem t127721_ok : checkTreeNode 12 85 12 [1,3,0,8,6,11,9,10,0,2,5] [] [] t127721 = true := by
  dsimp only [t127721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164670_ok,t164671_ok,t164672_ok]
  decide +kernel
def t127720 : CertTree := (.conflictDup 2 4 6 8)
theorem t127720_ok : checkTreeNode 12 85 12 [1,3,11,8,6,0,9,10,0,2,5] [] [] t127720 = true := by
  decide +kernel
def t127719 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127719_ok : checkTreeNode 12 85 12 [1,3,0,8,6,0,9,10,0,2,5] [11] [] t127719 = true := by
  decide +kernel
def t127718 : CertTree := (.branch false t164667 [(2,t164668),(7,t164669)])
theorem t127718_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,9,0,11,2,5] [] [] t127718 = true := by
  dsimp only [t127718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164667_ok,t164668_ok,t164669_ok]
  decide +kernel
def t127717 : CertTree := (.branch false t164664 [(2,t164665),(8,t164666)])
theorem t127717_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,9,11,0,2,5] [] [] t127717 = true := by
  dsimp only [t127717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164664_ok,t164665_ok,t164666_ok]
  decide +kernel
def t127716 : CertTree := (.conflictDup 2 4 5 7)
theorem t127716_ok : checkTreeNode 12 85 12 [1,3,11,8,6,10,9,0,0,2,5] [] [] t127716 = true := by
  decide +kernel
def t127715 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127715_ok : checkTreeNode 12 85 12 [1,3,0,8,6,10,9,0,0,2,5] [11] [] t127715 = true := by
  decide +kernel
def t127714 : CertTree := (.conflictDup 3 6 7 10)
theorem t127714_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,0,11,10,2,5] [] [] t127714 = true := by
  decide +kernel
def t127713 : CertTree := (.advance 8 10 t164663)
theorem t127713_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,11,0,10,2,5] [] [] t127713 = true := by
  dsimp only [t127713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164663_ok]
  decide +kernel
def t127712 : CertTree := (.conflictDup 0 3 4 6)
theorem t127712_ok : checkTreeNode 12 85 12 [1,3,11,8,6,9,0,0,10,2,5] [] [] t127712 = true := by
  decide +kernel
def t127711 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t127711_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,0,0,10,2,5] [11] [] t127711 = true := by
  decide +kernel
def t127710 : CertTree := (.conflictDup 3 6 7 10)
theorem t127710_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,0,10,11,2,5] [] [] t127710 = true := by
  decide +kernel
def t127709 : CertTree := (.branch false t164660 [(2,t164661),(8,t164662)])
theorem t127709_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,11,10,0,2,5] [] [] t127709 = true := by
  dsimp only [t127709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164660_ok,t164661_ok,t164662_ok]
  decide +kernel
def t127708 : CertTree := (.conflictDup 0 3 4 6)
theorem t127708_ok : checkTreeNode 12 85 12 [1,3,11,8,6,9,0,10,0,2,5] [] [] t127708 = true := by
  decide +kernel
def t127707 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127707_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,0,10,0,2,5] [11] [] t127707 = true := by
  decide +kernel
def t127706 : CertTree := (.branch false t164657 [(2,t164658),(7,t164659)])
theorem t127706_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,10,0,11,2,5] [] [] t127706 = true := by
  dsimp only [t127706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164657_ok,t164658_ok,t164659_ok]
  decide +kernel
def t127705 : CertTree := (.branch false t164654 [(2,t164655),(8,t164656)])
theorem t127705_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,10,11,0,2,5] [] [] t127705 = true := by
  dsimp only [t127705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164654_ok,t164655_ok,t164656_ok]
  decide +kernel
def t127704 : CertTree := (.conflictDup 2 4 5 7)
theorem t127704_ok : checkTreeNode 12 85 12 [1,3,11,8,6,9,10,0,0,2,5] [] [] t127704 = true := by
  decide +kernel
def t127703 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t127703_ok : checkTreeNode 12 85 12 [1,3,0,8,6,9,10,0,0,2,5] [11] [] t127703 = true := by
  decide +kernel
def t127702 : CertTree := (.conflictDup 5 7 7 9)
theorem t127702_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,9,8,11,2,5] [] [] t127702 = true := by
  decide +kernel
def t127701 : CertTree := (.conflictDup 3 5 6 8)
theorem t127701_ok : checkTreeNode 12 85 12 [1,3,0,6,11,10,9,8,0,2,5] [] [] t127701 = true := by
  decide +kernel
def t127700 : CertTree := (.conflictDup 2 4 6 8)
theorem t127700_ok : checkTreeNode 12 85 12 [1,3,11,6,0,10,9,8,0,2,5] [] [] t127700 = true := by
  decide +kernel
def t127699 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127699_ok : checkTreeNode 12 85 12 [1,3,0,6,0,10,9,8,0,2,5] [11] [] t127699 = true := by
  decide +kernel
def t127698 : CertTree := (.branch false t164651 [(2,t164652),(5,t164653)])
theorem t127698_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,9,8,11,2,5] [] [] t127698 = true := by
  dsimp only [t127698, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164651_ok,t164652_ok,t164653_ok]
  decide +kernel
def t127697 : CertTree := (.branch false t164648 [(2,t164649),(8,t164650)])
theorem t127697_ok : checkTreeNode 12 85 12 [1,3,0,6,10,11,9,8,0,2,5] [] [] t127697 = true := by
  dsimp only [t127697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164648_ok,t164649_ok,t164650_ok]
  decide +kernel
def t127696 : CertTree := (.conflictDup 2 4 6 8)
theorem t127696_ok : checkTreeNode 12 85 12 [1,3,11,6,10,0,9,8,0,2,5] [] [] t127696 = true := by
  decide +kernel
def t127695 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127695_ok : checkTreeNode 12 85 12 [1,3,0,6,10,0,9,8,0,2,5] [11] [] t127695 = true := by
  decide +kernel
def t127694 : CertTree := (.conflictDup 5 7 7 10)
theorem t127694_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,11,8,10,2,5] [] [] t127694 = true := by
  decide +kernel
def t127693 : CertTree := (.conflictDup 3 5 8 11)
theorem t127693_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,0,8,10,2,5] [] [] t127693 = true := by
  decide +kernel
def t127692 : CertTree := (.conflictDup 2 4 8 11)
theorem t127692_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,0,8,10,2,5] [] [] t127692 = true := by
  decide +kernel
def t127691 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127691_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,0,8,10,2,5] [11] [] t127691 = true := by
  decide +kernel
def t127690 : CertTree := (.conflictDup 6 8 8 11)
theorem t127690_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,10,8,11,2,5] [] [] t127690 = true := by
  decide +kernel
def t127689 : CertTree := (.branch false t164645 [(2,t164646),(8,t164647)])
theorem t127689_ok : checkTreeNode 12 85 12 [1,3,0,6,11,9,10,8,0,2,5] [] [] t127689 = true := by
  dsimp only [t127689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164645_ok,t164646_ok,t164647_ok]
  decide +kernel
def t127688 : CertTree := (.branch false t164642 [(4,t164643),(8,t164644)])
theorem t127688_ok : checkTreeNode 12 85 12 [1,3,11,6,0,9,10,8,0,2,5] [] [] t127688 = true := by
  dsimp only [t127688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164642_ok,t164643_ok,t164644_ok]
  decide +kernel
def t127687 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t127687_ok : checkTreeNode 12 85 12 [1,3,0,6,0,9,10,8,0,2,5] [11] [] t127687 = true := by
  decide +kernel
def t127686 : CertTree := (.conflictDup 4 6 7 9)
theorem t127686_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,0,8,11,2,5] [] [] t127686 = true := by
  decide +kernel
def t127685 : CertTree := (.conflictDup 4 6 6 8)
theorem t127685_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,11,8,0,2,5] [] [] t127685 = true := by
  decide +kernel
def t127684 : CertTree := (.dual 10002 [(1667,p 0x2e5a5044839839ca),(1666,p 0x39ce)] [])
theorem t127684_ok : checkTreeNode 12 85 12 [1,3,11,6,10,9,0,8,0,2,5] [] [] t127684 = true := by
  decide +kernel
def t127683 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127683_ok : checkTreeNode 12 85 12 [1,3,0,6,10,9,0,8,0,2,5] [11] [] t127683 = true := by
  decide +kernel
def t127682 : CertTree := (.advance 8 10 t164641)
theorem t127682_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,11,8,10,2,5] [] [] t127682 = true := by
  dsimp only [t127682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164641_ok]
  decide +kernel
def t127681 : CertTree := (.conflictDup 4 6 7 10)
theorem t127681_ok : checkTreeNode 12 85 12 [1,3,0,6,9,11,0,8,10,2,5] [] [] t127681 = true := by
  decide +kernel
def t127680 : CertTree := (.conflictDup 2 4 8 11)
theorem t127680_ok : checkTreeNode 12 85 12 [1,3,11,6,9,0,0,8,10,2,5] [] [] t127680 = true := by
  decide +kernel
def t127679 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t127679_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,0,8,10,2,5] [11] [] t127679 = true := by
  decide +kernel
def t127678 : CertTree := (.conflictDup 6 8 8 11)
theorem t127678_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,10,8,11,2,5] [] [] t127678 = true := by
  decide +kernel
def t127677 : CertTree := (.branch false t164638 [(2,t164639),(8,t164640)])
theorem t127677_ok : checkTreeNode 12 85 12 [1,3,0,6,9,11,10,8,0,2,5] [] [] t127677 = true := by
  dsimp only [t127677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164638_ok,t164639_ok,t164640_ok]
  decide +kernel
def t127676 : CertTree := (.conflictDup 0 3 3 5)
theorem t127676_ok : checkTreeNode 12 85 12 [1,3,11,6,9,0,10,8,0,2,5] [] [] t127676 = true := by
  decide +kernel
def t127675 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t127675_ok : checkTreeNode 12 85 12 [1,3,0,6,9,0,10,8,0,2,5] [11] [] t127675 = true := by
  decide +kernel
def t127674 : CertTree := (.conflictDup 4 6 7 9)
theorem t127674_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,0,8,11,2,5] [] [] t127674 = true := by
  decide +kernel
def t127673 : CertTree := (.conflictDup 4 6 6 8)
theorem t127673_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,11,8,0,2,5] [] [] t127673 = true := by
  decide +kernel
def t127672 : CertTree := (.conflictDup 0 3 3 5)
theorem t127672_ok : checkTreeNode 12 85 12 [1,3,11,6,9,10,0,8,0,2,5] [] [] t127672 = true := by
  decide +kernel
def t127671 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t127671_ok : checkTreeNode 12 85 12 [1,3,0,6,9,10,0,8,0,2,5] [11] [] t127671 = true := by
  decide +kernel
def t90600 : CertTree := (.dual 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] [])
theorem t90600_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,10,9,2,5] [] [] t90600 = true := by
  decide +kernel
def t90599 : CertTree := (.advance 8 10 t127773)
theorem t90599_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,10,0,9,2,5] [] [] t90599 = true := by
  dsimp only [t90599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127773_ok]
  decide +kernel
def t90598 : CertTree := (.conflictDup 3 5 8 11)
theorem t90598_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,0,0,9,2,5] [] [] t90598 = true := by
  decide +kernel
def t90597 : CertTree := (.conflictDup 0 3 4 6)
theorem t90597_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,0,0,9,2,5] [] [] t90597 = true := by
  decide +kernel
def t90596 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t90596_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,0,9,2,5] [10] [] t90596 = true := by
  decide +kernel
def t90595 : CertTree := (.branch false t127769 [(2,t127770),(3,t127771),(6,t127772)])
theorem t90595_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,9,10,2,5] [] [] t90595 = true := by
  dsimp only [t90595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127769_ok,t127770_ok,t127771_ok,t127772_ok]
  decide +kernel
def t90594 : CertTree := (.branch false t127765 [(2,t127766),(3,t127767),(8,t127768)])
theorem t90594_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,10,9,0,2,5] [] [] t90594 = true := by
  dsimp only [t90594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127765_ok,t127766_ok,t127767_ok,t127768_ok]
  decide +kernel
def t90593 : CertTree := (.branch false t127761 [(2,t127762),(6,t127763),(8,t127764)])
theorem t90593_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,0,9,0,2,5] [] [] t90593 = true := by
  dsimp only [t90593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127761_ok,t127762_ok,t127763_ok,t127764_ok]
  decide +kernel
def t90592 : CertTree := (.conflictDup 0 3 4 6)
theorem t90592_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,0,9,0,2,5] [] [] t90592 = true := by
  decide +kernel
def t90591 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t90591_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,0,9,0,2,5] [10] [] t90591 = true := by
  decide +kernel
def t90590 : CertTree := (.conflictDup 5 7 8 11)
theorem t90590_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,9,0,10,2,5] [] [] t90590 = true := by
  decide +kernel
def t90589 : CertTree := (.branch false t127757 [(2,t127758),(3,t127759),(8,t127760)])
theorem t90589_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,9,10,0,2,5] [] [] t90589 = true := by
  dsimp only [t90589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127757_ok,t127758_ok,t127759_ok,t127760_ok]
  decide +kernel
def t90588 : CertTree := (.branch false t127753 [(2,t127754),(7,t127755),(8,t127756)])
theorem t90588_ok : checkTreeNode 12 85 11 [1,3,0,10,6,8,9,0,0,2,5] [] [] t90588 = true := by
  dsimp only [t90588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127753_ok,t127754_ok,t127755_ok,t127756_ok]
  decide +kernel
def t90587 : CertTree := (.conflictDup 0 3 4 6)
theorem t90587_ok : checkTreeNode 12 85 11 [1,3,10,0,6,8,9,0,0,2,5] [] [] t90587 = true := by
  decide +kernel
def t90586 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t90586_ok : checkTreeNode 12 85 11 [1,3,0,0,6,8,9,0,0,2,5] [10] [] t90586 = true := by
  decide +kernel
def t90585 : CertTree := (.branch false t127749 [(2,t127750),(6,t127751),(7,t127752)])
theorem t90585_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,0,10,2,5] [] [] t90585 = true := by
  dsimp only [t90585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127749_ok,t127750_ok,t127751_ok,t127752_ok]
  decide +kernel
def t90584 : CertTree := (.branch false t127745 [(2,t127746),(6,t127747),(8,t127748)])
theorem t90584_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,10,0,2,5] [] [] t90584 = true := by
  dsimp only [t90584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127745_ok,t127746_ok,t127747_ok,t127748_ok]
  decide +kernel
def t90583 : CertTree := (.branch false t127741 [(2,t127742),(7,t127743),(8,t127744)])
theorem t90583_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,10,0,0,2,5] [] [] t90583 = true := by
  dsimp only [t90583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127741_ok,t127742_ok,t127743_ok,t127744_ok]
  decide +kernel
def t90582 : CertTree := (.conflictDup 0 3 4 6)
theorem t90582_ok : checkTreeNode 12 85 11 [1,3,10,9,6,8,0,0,0,2,5] [] [] t90582 = true := by
  decide +kernel
def t90581 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90581_ok : checkTreeNode 12 85 11 [1,3,0,9,6,8,0,0,0,2,5] [10] [] t90581 = true := by
  decide +kernel
def t90580 : CertTree := (.advance 8 10 t127740)
theorem t90580_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,10,9,2,5] [] [] t90580 = true := by
  dsimp only [t90580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127740_ok]
  decide +kernel
def t90579 : CertTree := (.advance 8 10 t127739)
theorem t90579_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,10,0,9,2,5] [] [] t90579 = true := by
  dsimp only [t90579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127739_ok]
  decide +kernel
def t90578 : CertTree := (.conflictDup 4 6 8 11)
theorem t90578_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,0,0,9,2,5] [] [] t90578 = true := by
  decide +kernel
def t90577 : CertTree := (.conflictDup 0 3 3 5)
theorem t90577_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,0,0,9,2,5] [] [] t90577 = true := by
  decide +kernel
def t90576 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t90576_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,0,9,2,5] [10] [] t90576 = true := by
  decide +kernel
def t90575 : CertTree := (.branch false t127735 [(2,t127736),(5,t127737),(6,t127738)])
theorem t90575_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,9,10,2,5] [] [] t90575 = true := by
  dsimp only [t90575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127735_ok,t127736_ok,t127737_ok,t127738_ok]
  decide +kernel
def t90574 : CertTree := (.branch false t127731 [(2,t127732),(5,t127733),(8,t127734)])
theorem t90574_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,10,9,0,2,5] [] [] t90574 = true := by
  dsimp only [t90574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127731_ok,t127732_ok,t127733_ok,t127734_ok]
  decide +kernel
def t90573 : CertTree := (.branch false t127727 [(2,t127728),(6,t127729),(8,t127730)])
theorem t90573_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,0,9,0,2,5] [] [] t90573 = true := by
  dsimp only [t90573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127727_ok,t127728_ok,t127729_ok,t127730_ok]
  decide +kernel
def t90572 : CertTree := (.conflictDup 0 3 3 5)
theorem t90572_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,0,9,0,2,5] [] [] t90572 = true := by
  decide +kernel
def t90571 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90571_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,0,9,0,2,5] [10] [] t90571 = true := by
  decide +kernel
def t90570 : CertTree := (.branch false t127723 [(2,t127724),(5,t127725),(7,t127726)])
theorem t90570_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,9,0,10,2,5] [] [] t90570 = true := by
  dsimp only [t90570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127723_ok,t127724_ok,t127725_ok,t127726_ok]
  decide +kernel
def t90569 : CertTree := (.branch false t127719 [(2,t127720),(5,t127721),(8,t127722)])
theorem t90569_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,9,10,0,2,5] [] [] t90569 = true := by
  dsimp only [t90569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127719_ok,t127720_ok,t127721_ok,t127722_ok]
  decide +kernel
def t90568 : CertTree := (.branch false t127715 [(2,t127716),(7,t127717),(8,t127718)])
theorem t90568_ok : checkTreeNode 12 85 11 [1,3,0,8,6,10,9,0,0,2,5] [] [] t90568 = true := by
  dsimp only [t90568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127715_ok,t127716_ok,t127717_ok,t127718_ok]
  decide +kernel
def t90567 : CertTree := (.conflictDup 0 3 3 5)
theorem t90567_ok : checkTreeNode 12 85 11 [1,3,10,8,6,0,9,0,0,2,5] [] [] t90567 = true := by
  decide +kernel
def t90566 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t90566_ok : checkTreeNode 12 85 11 [1,3,0,8,6,0,9,0,0,2,5] [10] [] t90566 = true := by
  decide +kernel
def t90565 : CertTree := (.branch false t127711 [(2,t127712),(6,t127713),(7,t127714)])
theorem t90565_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,0,10,2,5] [] [] t90565 = true := by
  dsimp only [t90565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127711_ok,t127712_ok,t127713_ok,t127714_ok]
  decide +kernel
def t90564 : CertTree := (.branch false t127707 [(2,t127708),(6,t127709),(8,t127710)])
theorem t90564_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,10,0,2,5] [] [] t90564 = true := by
  dsimp only [t90564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127707_ok,t127708_ok,t127709_ok,t127710_ok]
  decide +kernel
def t90563 : CertTree := (.branch false t127703 [(2,t127704),(7,t127705),(8,t127706)])
theorem t90563_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,10,0,0,2,5] [] [] t90563 = true := by
  dsimp only [t90563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127703_ok,t127704_ok,t127705_ok,t127706_ok]
  decide +kernel
def t90562 : CertTree := (.conflictDup 0 3 3 5)
theorem t90562_ok : checkTreeNode 12 85 11 [1,3,10,8,6,9,0,0,0,2,5] [] [] t90562 = true := by
  decide +kernel
def t90561 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t90561_ok : checkTreeNode 12 85 11 [1,3,0,8,6,9,0,0,0,2,5] [10] [] t90561 = true := by
  decide +kernel
def t90560 : CertTree := (.conflictDup 6 8 8 11)
theorem t90560_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,9,8,10,2,5] [] [] t90560 = true := by
  decide +kernel
def t90559 : CertTree := (.branch false t127699 [(2,t127700),(4,t127701),(8,t127702)])
theorem t90559_ok : checkTreeNode 12 85 11 [1,3,0,6,0,10,9,8,0,2,5] [] [] t90559 = true := by
  dsimp only [t90559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127699_ok,t127700_ok,t127701_ok,t127702_ok]
  decide +kernel
def t90558 : CertTree := (.branch false t127695 [(2,t127696),(5,t127697),(8,t127698)])
theorem t90558_ok : checkTreeNode 12 85 11 [1,3,0,6,10,0,9,8,0,2,5] [] [] t90558 = true := by
  dsimp only [t90558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127695_ok,t127696_ok,t127697_ok,t127698_ok]
  decide +kernel
def t90557 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t90557_ok : checkTreeNode 12 85 11 [1,3,10,6,0,0,9,8,0,2,5] [] [] t90557 = true := by
  decide +kernel
def t90556 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t90556_ok : checkTreeNode 12 85 11 [1,3,0,6,0,0,9,8,0,2,5] [10] [] t90556 = true := by
  decide +kernel
def t90555 : CertTree := (.branch false t127691 [(2,t127692),(4,t127693),(6,t127694)])
theorem t90555_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,0,8,10,2,5] [] [] t90555 = true := by
  dsimp only [t90555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127691_ok,t127692_ok,t127693_ok,t127694_ok]
  decide +kernel
def t90554 : CertTree := (.branch false t127687 [(2,t127688),(4,t127689),(8,t127690)])
theorem t90554_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,10,8,0,2,5] [] [] t90554 = true := by
  dsimp only [t90554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127687_ok,t127688_ok,t127689_ok,t127690_ok]
  decide +kernel
def t90553 : CertTree := (.branch false t127683 [(2,t127684),(6,t127685),(8,t127686)])
theorem t90553_ok : checkTreeNode 12 85 11 [1,3,0,6,10,9,0,8,0,2,5] [] [] t90553 = true := by
  dsimp only [t90553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127683_ok,t127684_ok,t127685_ok,t127686_ok]
  decide +kernel
def t90552 : CertTree := (.dual 3 [(1,p 0x1694911ce61a2948)] [])
theorem t90552_ok : checkTreeNode 12 85 11 [1,3,10,6,0,9,0,8,0,2,5] [] [] t90552 = true := by
  decide +kernel
def t90551 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t90551_ok : checkTreeNode 12 85 11 [1,3,0,6,0,9,0,8,0,2,5] [10] [] t90551 = true := by
  decide +kernel
def t90550 : CertTree := (.branch false t127679 [(2,t127680),(5,t127681),(6,t127682)])
theorem t90550_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,0,8,10,2,5] [] [] t90550 = true := by
  dsimp only [t90550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127679_ok,t127680_ok,t127681_ok,t127682_ok]
  decide +kernel
def t90549 : CertTree := (.branch false t127675 [(2,t127676),(5,t127677),(8,t127678)])
theorem t90549_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,10,8,0,2,5] [] [] t90549 = true := by
  dsimp only [t90549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127675_ok,t127676_ok,t127677_ok,t127678_ok]
  decide +kernel
def t90548 : CertTree := (.branch false t127671 [(2,t127672),(6,t127673),(8,t127674)])
theorem t90548_ok : checkTreeNode 12 85 11 [1,3,0,6,9,10,0,8,0,2,5] [] [] t90548 = true := by
  dsimp only [t90548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127671_ok,t127672_ok,t127673_ok,t127674_ok]
  decide +kernel
def t90547 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t90547_ok : checkTreeNode 12 85 11 [1,3,10,6,9,0,0,8,0,2,5] [] [] t90547 = true := by
  decide +kernel
def t90546 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t90546_ok : checkTreeNode 12 85 11 [1,3,0,6,9,0,0,8,0,2,5] [10] [] t90546 = true := by
  decide +kernel
def t54467 : CertTree := (.branch false t90596 [(2,t90597),(3,t90598),(6,t90599),(7,t90600)])
theorem t54467_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,0,9,2,5] [] [] t54467 = true := by
  dsimp only [t54467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90596_ok,t90597_ok,t90598_ok,t90599_ok,t90600_ok]
  decide +kernel
def t54466 : CertTree := (.branch false t90591 [(2,t90592),(3,t90593),(6,t90594),(8,t90595)])
theorem t54466_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,9,0,2,5] [] [] t54466 = true := by
  dsimp only [t54466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90591_ok,t90592_ok,t90593_ok,t90594_ok,t90595_ok]
  decide +kernel
def t54465 : CertTree := (.branch false t90586 [(2,t90587),(3,t90588),(7,t90589),(8,t90590)])
theorem t54465_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,9,0,0,2,5] [] [] t54465 = true := by
  dsimp only [t54465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90586_ok,t90587_ok,t90588_ok,t90589_ok,t90590_ok]
  decide +kernel
def t54464 : CertTree := (.branch false t90581 [(2,t90582),(6,t90583),(7,t90584),(8,t90585)])
theorem t54464_ok : checkTreeNode 12 85 10 [1,3,0,9,6,8,0,0,0,2,5] [] [] t54464 = true := by
  dsimp only [t54464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90581_ok,t90582_ok,t90583_ok,t90584_ok,t90585_ok]
  decide +kernel
def t54463 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t54463_ok : checkTreeNode 12 85 10 [1,3,9,0,6,8,0,0,0,2,5] [] [] t54463 = true := by
  decide +kernel
def t54462 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t54462_ok : checkTreeNode 12 85 10 [1,3,0,0,6,8,0,0,0,2,5] [9] [] t54462 = true := by
  decide +kernel
def t54461 : CertTree := (.branch false t90576 [(2,t90577),(5,t90578),(6,t90579),(7,t90580)])
theorem t54461_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,0,9,2,5] [] [] t54461 = true := by
  dsimp only [t54461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90576_ok,t90577_ok,t90578_ok,t90579_ok,t90580_ok]
  decide +kernel
def t54460 : CertTree := (.branch false t90571 [(2,t90572),(5,t90573),(6,t90574),(8,t90575)])
theorem t54460_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,9,0,2,5] [] [] t54460 = true := by
  dsimp only [t54460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90571_ok,t90572_ok,t90573_ok,t90574_ok,t90575_ok]
  decide +kernel
def t54459 : CertTree := (.branch false t90566 [(2,t90567),(5,t90568),(7,t90569),(8,t90570)])
theorem t54459_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,9,0,0,2,5] [] [] t54459 = true := by
  dsimp only [t54459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90566_ok,t90567_ok,t90568_ok,t90569_ok,t90570_ok]
  decide +kernel
def t54458 : CertTree := (.branch false t90561 [(2,t90562),(6,t90563),(7,t90564),(8,t90565)])
theorem t54458_ok : checkTreeNode 12 85 10 [1,3,0,8,6,9,0,0,0,2,5] [] [] t54458 = true := by
  dsimp only [t54458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90561_ok,t90562_ok,t90563_ok,t90564_ok,t90565_ok]
  decide +kernel
def t54457 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t54457_ok : checkTreeNode 12 85 10 [1,3,9,8,6,0,0,0,0,2,5] [] [] t54457 = true := by
  decide +kernel
def t54456 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t54456_ok : checkTreeNode 12 85 10 [1,3,0,8,6,0,0,0,0,2,5] [9] [] t54456 = true := by
  decide +kernel
def t54455 : CertTree := (.dual 10002 [(1667,p 0x2679a294824418820c2),(3333,p 0x79a294a)] [])
theorem t54455_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,0,8,9,2,5] [] [] t54455 = true := by
  decide +kernel
def t54454 : CertTree := (.branch false t90556 [(2,t90557),(4,t90558),(5,t90559),(8,t90560)])
theorem t54454_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,9,8,0,2,5] [] [] t54454 = true := by
  dsimp only [t54454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90556_ok,t90557_ok,t90558_ok,t90559_ok,t90560_ok]
  decide +kernel
def t54453 : CertTree := (.branch false t90551 [(2,t90552),(4,t90553),(6,t90554),(8,t90555)])
theorem t54453_ok : checkTreeNode 12 85 10 [1,3,0,6,0,9,0,8,0,2,5] [] [] t54453 = true := by
  dsimp only [t54453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90551_ok,t90552_ok,t90553_ok,t90554_ok,t90555_ok]
  decide +kernel
def t54452 : CertTree := (.branch false t90546 [(2,t90547),(5,t90548),(6,t90549),(8,t90550)])
theorem t54452_ok : checkTreeNode 12 85 10 [1,3,0,6,9,0,0,8,0,2,5] [] [] t54452 = true := by
  dsimp only [t54452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90546_ok,t90547_ok,t90548_ok,t90549_ok,t90550_ok]
  decide +kernel
def t54451 : CertTree := (.dual 3 [(1,p 0x2d292279a2948)] [])
theorem t54451_ok : checkTreeNode 12 85 10 [1,3,9,6,0,0,0,8,0,2,5] [] [] t54451 = true := by
  decide +kernel
def t54450 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t54450_ok : checkTreeNode 12 85 10 [1,3,0,6,0,0,0,8,0,2,5] [9] [] t54450 = true := by
  decide +kernel
def t29057 : CertTree := (.branch false t54462 [(2,t54463),(3,t54464),(6,t54465),(7,t54466),(8,t54467)])
theorem t29057_ok : checkTreeNode 12 85 9 [1,3,0,0,6,8,0,0,0,2,5] [] [] t29057 = true := by
  dsimp only [t29057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54462_ok,t54463_ok,t54464_ok,t54465_ok,t54466_ok,t54467_ok]
  decide +kernel
def t29056 : CertTree := (.branch false t54456 [(2,t54457),(5,t54458),(6,t54459),(7,t54460),(8,t54461)])
theorem t29056_ok : checkTreeNode 12 85 9 [1,3,0,8,6,0,0,0,0,2,5] [] [] t29056 = true := by
  dsimp only [t29056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54456_ok,t54457_ok,t54458_ok,t54459_ok,t54460_ok,t54461_ok]
  decide +kernel
def t29055 : CertTree := (.dual 2 [(1,p 0x5513c63182108),(1,p 0x113c63182108)] [])
theorem t29055_ok : checkTreeNode 12 85 9 [1,3,8,0,6,0,0,0,0,2,5] [] [] t29055 = true := by
  decide +kernel
def t29054 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t29054_ok : checkTreeNode 12 85 9 [1,3,0,0,6,0,0,0,0,2,5] [8] [] t29054 = true := by
  decide +kernel
def t29053 : CertTree := (.dual 10002 [(1667,p 0xaa279a294824418820c2),(3333,p 0x2279a294a),(1667,p 0x79a294a)] [])
theorem t29053_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,0,8,2,5] [] [] t29053 = true := by
  decide +kernel
def t29052 : CertTree := (.branch false t54450 [(2,t54451),(4,t54452),(5,t54453),(6,t54454),(8,t54455)])
theorem t29052_ok : checkTreeNode 12 85 9 [1,3,0,6,0,0,0,8,0,2,5] [] [] t29052 = true := by
  dsimp only [t29052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54450_ok,t54451_ok,t54452_ok,t54453_ok,t54454_ok,t54455_ok]
  decide +kernel
end Pure12L85
