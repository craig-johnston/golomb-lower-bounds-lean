import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t199288 : CertTree := (.conflictDup 0 3 8 10)
theorem t199288_ok : checkTreeNode 12 85 14 [3,1,11,10,0,6,8,9,13,2,5] [] [] t199288 = true := by
  decide +kernel
def t199287 : CertTree := (.conflictDup 3 5 5 8)
theorem t199287_ok : checkTreeNode 12 85 14 [3,1,11,10,13,6,8,9,0,2,5] [] [] t199287 = true := by
  decide +kernel
def t199286 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t199286_ok : checkTreeNode 12 85 14 [3,1,11,10,0,6,8,9,0,2,5] [13] [] t199286 = true := by
  decide +kernel
def t199285 : CertTree := (.conflictDup 1 3 8 10)
theorem t199285_ok : checkTreeNode 12 85 14 [3,1,13,8,10,6,11,9,12,2,5] [] [] t199285 = true := by
  decide +kernel
def t199284 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t199284_ok : checkTreeNode 12 85 14 [3,1,0,8,10,6,11,9,12,2,5] [13] [] t199284 = true := by
  decide +kernel
def t199283 : CertTree := (.conflictDup 4 7 7 11)
theorem t199283_ok : checkTreeNode 12 85 14 [3,1,0,8,13,6,9,11,10,2,5] [] [] t199283 = true := by
  decide +kernel
def t199282 : CertTree := (.conflictDup 0 3 8 11)
theorem t199282_ok : checkTreeNode 12 85 14 [3,1,13,8,0,6,9,11,10,2,5] [] [] t199282 = true := by
  decide +kernel
def t199281 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t199281_ok : checkTreeNode 12 85 14 [3,1,0,8,0,6,9,11,10,2,5] [13] [] t199281 = true := by
  decide +kernel
def t181604 : CertTree := (.conflictDup 3 6 7 11)
theorem t181604_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,9,8,12,2,5] [] [] t181604 = true := by
  decide +kernel
def t181603 : CertTree := (.conflictDup 2 4 5 8)
theorem t181603_ok : checkTreeNode 12 85 13 [3,1,12,11,10,6,9,8,0,2,5] [] [] t181603 = true := by
  decide +kernel
def t181602 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181602_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,9,8,0,2,5] [12] [] t181602 = true := by
  decide +kernel
def t181601 : CertTree := (.conflictDup 3 5 7 9)
theorem t181601_ok : checkTreeNode 12 85 13 [3,1,0,11,9,6,10,8,12,2,5] [] [] t181601 = true := by
  decide +kernel
def t181600 : CertTree := (.conflictDup 1 4 5 8)
theorem t181600_ok : checkTreeNode 12 85 13 [3,1,12,11,9,6,10,8,0,2,5] [] [] t181600 = true := by
  decide +kernel
def t181599 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181599_ok : checkTreeNode 12 85 13 [3,1,0,11,9,6,10,8,0,2,5] [12] [] t181599 = true := by
  decide +kernel
def t181598 : CertTree := (.conflictDup 4 7 7 11)
theorem t181598_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,10,8,12,2,5] [] [] t181598 = true := by
  decide +kernel
def t181597 : CertTree := (.conflictDup 0 3 5 7)
theorem t181597_ok : checkTreeNode 12 85 13 [3,1,12,9,11,6,10,8,0,2,5] [] [] t181597 = true := by
  decide +kernel
def t181596 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181596_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,10,8,0,2,5] [12] [] t181596 = true := by
  decide +kernel
def t181595 : CertTree := (.conflictDup 5 7 8 10)
theorem t181595_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,8,9,12,2,5] [] [] t181595 = true := by
  decide +kernel
def t181594 : CertTree := (.conflictDup 2 4 5 8)
theorem t181594_ok : checkTreeNode 12 85 13 [3,1,12,11,10,6,8,9,0,2,5] [] [] t181594 = true := by
  decide +kernel
def t181593 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181593_ok : checkTreeNode 12 85 13 [3,1,0,11,10,6,8,9,0,2,5] [12] [] t181593 = true := by
  decide +kernel
def t181592 : CertTree := (.branch false t199286 [(4,t199287),(8,t199288)])
theorem t181592_ok : checkTreeNode 12 85 13 [3,1,11,10,0,6,8,9,0,2,5] [] [] t181592 = true := by
  dsimp only [t181592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199286_ok,t199287_ok,t199288_ok]
  decide +kernel
def t181591 : CertTree := (.conflictDup 5 7 8 10)
theorem t181591_ok : checkTreeNode 12 85 13 [3,1,0,11,9,6,8,10,12,2,5] [] [] t181591 = true := by
  decide +kernel
def t181590 : CertTree := (.conflictDup 1 4 5 8)
theorem t181590_ok : checkTreeNode 12 85 13 [3,1,12,11,9,6,8,10,0,2,5] [] [] t181590 = true := by
  decide +kernel
def t181589 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181589_ok : checkTreeNode 12 85 13 [3,1,0,11,9,6,8,10,0,2,5] [12] [] t181589 = true := by
  decide +kernel
def t181588 : CertTree := (.conflictDup 3 6 7 10)
theorem t181588_ok : checkTreeNode 12 85 13 [3,1,0,10,9,6,8,12,11,2,5] [] [] t181588 = true := by
  decide +kernel
def t181587 : CertTree := (.conflictDup 1 3 8 10)
theorem t181587_ok : checkTreeNode 12 85 13 [3,1,12,10,9,6,8,0,11,2,5] [] [] t181587 = true := by
  decide +kernel
def t181586 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181586_ok : checkTreeNode 12 85 13 [3,1,0,10,9,6,8,0,11,2,5] [12] [] t181586 = true := by
  decide +kernel
def t181585 : CertTree := (.conflictDup 5 7 8 10)
theorem t181585_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,8,10,12,2,5] [] [] t181585 = true := by
  decide +kernel
def t181584 : CertTree := (.conflictDup 0 4 4 7)
theorem t181584_ok : checkTreeNode 12 85 13 [3,1,12,9,11,6,8,10,0,2,5] [] [] t181584 = true := by
  decide +kernel
def t181583 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181583_ok : checkTreeNode 12 85 13 [3,1,0,9,11,6,8,10,0,2,5] [12] [] t181583 = true := by
  decide +kernel
def t181582 : CertTree := (.conflictDup 3 6 7 10)
theorem t181582_ok : checkTreeNode 12 85 13 [3,1,0,9,10,6,8,12,11,2,5] [] [] t181582 = true := by
  decide +kernel
def t181581 : CertTree := (.conflictDup 1 3 8 10)
theorem t181581_ok : checkTreeNode 12 85 13 [3,1,12,9,10,6,8,0,11,2,5] [] [] t181581 = true := by
  decide +kernel
def t181580 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181580_ok : checkTreeNode 12 85 13 [3,1,0,9,10,6,8,0,11,2,5] [12] [] t181580 = true := by
  decide +kernel
def t181579 : CertTree := (.conflictDup 3 5 7 9)
theorem t181579_ok : checkTreeNode 12 85 13 [3,1,0,12,8,6,10,9,11,2,5] [] [] t181579 = true := by
  decide +kernel
def t181578 : CertTree := (.conflictDup 1 3 8 10)
theorem t181578_ok : checkTreeNode 12 85 13 [3,1,12,0,8,6,10,9,11,2,5] [] [] t181578 = true := by
  decide +kernel
def t181577 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t181577_ok : checkTreeNode 12 85 13 [3,1,0,0,8,6,10,9,11,2,5] [12] [] t181577 = true := by
  decide +kernel
def t181576 : CertTree := (.conflictDup 4 6 8 10)
theorem t181576_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,11,9,12,2,5] [] [] t181576 = true := by
  decide +kernel
def t181575 : CertTree := (.conflictDup 0 4 5 8)
theorem t181575_ok : checkTreeNode 12 85 13 [3,1,12,10,8,6,11,9,0,2,5] [] [] t181575 = true := by
  decide +kernel
def t181574 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181574_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,11,9,0,2,5] [12] [] t181574 = true := by
  decide +kernel
def t181573 : CertTree := (.conflictDup 4 6 8 10)
theorem t181573_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,9,11,12,2,5] [] [] t181573 = true := by
  decide +kernel
def t181572 : CertTree := (.conflictDup 0 4 5 8)
theorem t181572_ok : checkTreeNode 12 85 13 [3,1,12,10,8,6,9,11,0,2,5] [] [] t181572 = true := by
  decide +kernel
def t181571 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181571_ok : checkTreeNode 12 85 13 [3,1,0,10,8,6,9,11,0,2,5] [12] [] t181571 = true := by
  decide +kernel
def t181570 : CertTree := (.conflictDup 3 6 7 9)
theorem t181570_ok : checkTreeNode 12 85 13 [3,1,0,9,8,6,10,12,11,2,5] [] [] t181570 = true := by
  decide +kernel
def t181569 : CertTree := (.conflictDup 1 3 8 10)
theorem t181569_ok : checkTreeNode 12 85 13 [3,1,12,9,8,6,10,0,11,2,5] [] [] t181569 = true := by
  decide +kernel
def t181568 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181568_ok : checkTreeNode 12 85 13 [3,1,0,9,8,6,10,0,11,2,5] [12] [] t181568 = true := by
  decide +kernel
def t181567 : CertTree := (.conflictDup 4 6 8 10)
theorem t181567_ok : checkTreeNode 12 85 13 [3,1,0,9,8,6,10,11,12,2,5] [] [] t181567 = true := by
  decide +kernel
def t181566 : CertTree := (.conflictDup 2 4 6 8)
theorem t181566_ok : checkTreeNode 12 85 13 [3,1,12,9,8,6,10,11,0,2,5] [] [] t181566 = true := by
  decide +kernel
def t181565 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181565_ok : checkTreeNode 12 85 13 [3,1,0,9,8,6,10,11,0,2,5] [12] [] t181565 = true := by
  decide +kernel
def t181564 : CertTree := (.conflictDup 4 6 8 11)
theorem t181564_ok : checkTreeNode 12 85 13 [3,1,0,8,12,6,10,9,11,2,5] [] [] t181564 = true := by
  decide +kernel
def t181563 : CertTree := (.conflictDup 1 3 8 10)
theorem t181563_ok : checkTreeNode 12 85 13 [3,1,12,8,0,6,10,9,11,2,5] [] [] t181563 = true := by
  decide +kernel
def t181562 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181562_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,10,9,11,2,5] [12] [] t181562 = true := by
  decide +kernel
def t181561 : CertTree := (.branch false t199284 [(2,t199285)])
theorem t181561_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,11,9,12,2,5] [] [] t181561 = true := by
  dsimp only [t181561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199284_ok,t199285_ok]
  decide +kernel
def t181560 : CertTree := (.conflictDup 2 4 6 8)
theorem t181560_ok : checkTreeNode 12 85 13 [3,1,12,8,10,6,11,9,0,2,5] [] [] t181560 = true := by
  decide +kernel
def t181559 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181559_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,11,9,0,2,5] [12] [] t181559 = true := by
  decide +kernel
def t181558 : CertTree := (.branch false t199281 [(2,t199282),(4,t199283)])
theorem t181558_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,9,11,10,2,5] [] [] t181558 = true := by
  dsimp only [t181558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199281_ok,t199282_ok,t199283_ok]
  decide +kernel
def t181557 : CertTree := (.conflictDup 4 6 8 11)
theorem t181557_ok : checkTreeNode 12 85 13 [3,1,0,8,12,6,9,10,11,2,5] [] [] t181557 = true := by
  decide +kernel
def t181556 : CertTree := (.conflictDup 1 3 8 10)
theorem t181556_ok : checkTreeNode 12 85 13 [3,1,12,8,0,6,9,10,11,2,5] [] [] t181556 = true := by
  decide +kernel
def t181555 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t181555_ok : checkTreeNode 12 85 13 [3,1,0,8,0,6,9,10,11,2,5] [12] [] t181555 = true := by
  decide +kernel
def t181554 : CertTree := (.conflictDup 4 7 7 10)
theorem t181554_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,9,11,12,2,5] [] [] t181554 = true := by
  decide +kernel
def t181553 : CertTree := (.conflictDup 2 4 6 8)
theorem t181553_ok : checkTreeNode 12 85 13 [3,1,12,8,10,6,9,11,0,2,5] [] [] t181553 = true := by
  decide +kernel
def t181552 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181552_ok : checkTreeNode 12 85 13 [3,1,0,8,10,6,9,11,0,2,5] [12] [] t181552 = true := by
  decide +kernel
def t181551 : CertTree := (.conflictDup 4 7 7 10)
theorem t181551_ok : checkTreeNode 12 85 13 [3,1,0,8,9,6,10,12,11,2,5] [] [] t181551 = true := by
  decide +kernel
def t181550 : CertTree := (.conflictDup 1 3 8 10)
theorem t181550_ok : checkTreeNode 12 85 13 [3,1,12,8,9,6,10,0,11,2,5] [] [] t181550 = true := by
  decide +kernel
def t181549 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t181549_ok : checkTreeNode 12 85 13 [3,1,0,8,9,6,10,0,11,2,5] [12] [] t181549 = true := by
  decide +kernel
def t181548 : CertTree := (.conflictDup 4 7 7 10)
theorem t181548_ok : checkTreeNode 12 85 13 [3,1,0,8,9,6,10,11,12,2,5] [] [] t181548 = true := by
  decide +kernel
def t181547 : CertTree := (.conflictDup 1 4 6 8)
theorem t181547_ok : checkTreeNode 12 85 13 [3,1,12,8,9,6,10,11,0,2,5] [] [] t181547 = true := by
  decide +kernel
def t181546 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t181546_ok : checkTreeNode 12 85 13 [3,1,0,8,9,6,10,11,0,2,5] [12] [] t181546 = true := by
  decide +kernel
def t150924 : CertTree := (.dual 5 [(1,p 0xd24418818c2)] [])
theorem t150924_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,9,8,11,2,5] [] [] t150924 = true := by
  decide +kernel
def t150923 : CertTree := (.branch false t181602 [(2,t181603),(8,t181604)])
theorem t150923_ok : checkTreeNode 12 85 12 [3,1,0,11,10,6,9,8,0,2,5] [] [] t150923 = true := by
  dsimp only [t150923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181602_ok,t181603_ok,t181604_ok]
  decide +kernel
def t150922 : CertTree := (.conflictDup 0 3 5 7)
theorem t150922_ok : checkTreeNode 12 85 12 [3,1,11,0,10,6,9,8,0,2,5] [] [] t150922 = true := by
  decide +kernel
def t150921 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150921_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,9,8,0,2,5] [11] [] t150921 = true := by
  decide +kernel
def t150920 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t150920_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,9,8,11,2,5] [] [] t150920 = true := by
  decide +kernel
def t150919 : CertTree := (.conflictDup 4 6 6 8)
theorem t150919_ok : checkTreeNode 12 85 12 [3,1,0,10,11,6,9,8,0,2,5] [] [] t150919 = true := by
  decide +kernel
def t150918 : CertTree := (.conflictDup 0 3 5 7)
theorem t150918_ok : checkTreeNode 12 85 12 [3,1,11,10,0,6,9,8,0,2,5] [] [] t150918 = true := by
  decide +kernel
def t150917 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150917_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,9,8,0,2,5] [11] [] t150917 = true := by
  decide +kernel
def t150916 : CertTree := (.conflictDup 6 8 8 11)
theorem t150916_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,10,8,11,2,5] [] [] t150916 = true := by
  decide +kernel
def t150915 : CertTree := (.branch false t181599 [(2,t181600),(8,t181601)])
theorem t150915_ok : checkTreeNode 12 85 12 [3,1,0,11,9,6,10,8,0,2,5] [] [] t150915 = true := by
  dsimp only [t150915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181599_ok,t181600_ok,t181601_ok]
  decide +kernel
def t150914 : CertTree := (.conflictDup 0 3 4 6)
theorem t150914_ok : checkTreeNode 12 85 12 [3,1,11,0,9,6,10,8,0,2,5] [] [] t150914 = true := by
  decide +kernel
def t150913 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150913_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,10,8,0,2,5] [11] [] t150913 = true := by
  decide +kernel
def t150912 : CertTree := (.conflictDup 3 5 7 9)
theorem t150912_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,0,8,11,2,5] [] [] t150912 = true := by
  decide +kernel
def t150911 : CertTree := (.conflictDup 3 5 6 8)
theorem t150911_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,11,8,0,2,5] [] [] t150911 = true := by
  decide +kernel
def t150910 : CertTree := (.conflictDup 0 3 4 6)
theorem t150910_ok : checkTreeNode 12 85 12 [3,1,11,10,9,6,0,8,0,2,5] [] [] t150910 = true := by
  decide +kernel
def t150909 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150909_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,0,8,0,2,5] [11] [] t150909 = true := by
  decide +kernel
def t150908 : CertTree := (.conflictDup 6 8 8 11)
theorem t150908_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,10,8,11,2,5] [] [] t150908 = true := by
  decide +kernel
def t150907 : CertTree := (.branch false t181596 [(2,t181597),(8,t181598)])
theorem t150907_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,10,8,0,2,5] [] [] t150907 = true := by
  dsimp only [t150907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181596_ok,t181597_ok,t181598_ok]
  decide +kernel
def t150906 : CertTree := (.conflictDup 0 4 5 8)
theorem t150906_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,10,8,0,2,5] [] [] t150906 = true := by
  decide +kernel
def t150905 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150905_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,10,8,0,2,5] [11] [] t150905 = true := by
  decide +kernel
def t150904 : CertTree := (.conflictDup 3 5 7 9)
theorem t150904_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,0,8,11,2,5] [] [] t150904 = true := by
  decide +kernel
def t150903 : CertTree := (.conflictDup 3 5 6 8)
theorem t150903_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,11,8,0,2,5] [] [] t150903 = true := by
  decide +kernel
def t150902 : CertTree := (.dual 5 [(1,p 0x2e525044839839ca)] [])
theorem t150902_ok : checkTreeNode 12 85 12 [3,1,11,9,10,6,0,8,0,2,5] [] [] t150902 = true := by
  decide +kernel
def t150901 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150901_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,0,8,0,2,5] [11] [] t150901 = true := by
  decide +kernel
def t150900 : CertTree := (.dual 5 [(1,p 0xd24418818c2)] [])
theorem t150900_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,8,9,11,2,5] [] [] t150900 = true := by
  decide +kernel
def t150899 : CertTree := (.branch false t181593 [(2,t181594),(8,t181595)])
theorem t150899_ok : checkTreeNode 12 85 12 [3,1,0,11,10,6,8,9,0,2,5] [] [] t150899 = true := by
  dsimp only [t150899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181593_ok,t181594_ok,t181595_ok]
  decide +kernel
def t150898 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t150898_ok : checkTreeNode 12 85 12 [3,1,11,0,10,6,8,9,0,2,5] [] [] t150898 = true := by
  decide +kernel
def t150897 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150897_ok : checkTreeNode 12 85 12 [3,1,0,0,10,6,8,9,0,2,5] [11] [] t150897 = true := by
  decide +kernel
def t150896 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t150896_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,8,9,11,2,5] [] [] t150896 = true := by
  decide +kernel
def t150895 : CertTree := (.conflictDup 4 6 6 8)
theorem t150895_ok : checkTreeNode 12 85 12 [3,1,0,10,11,6,8,9,0,2,5] [] [] t150895 = true := by
  decide +kernel
def t150894 : CertTree := (.advance 1 3 t181592)
theorem t150894_ok : checkTreeNode 12 85 12 [3,1,11,10,0,6,8,9,0,2,5] [] [] t150894 = true := by
  dsimp only [t150894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181592_ok]
  decide +kernel
def t150893 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150893_ok : checkTreeNode 12 85 12 [3,1,0,10,0,6,8,9,0,2,5] [11] [] t150893 = true := by
  decide +kernel
def t150892 : CertTree := (.conflictDup 6 8 8 11)
theorem t150892_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,8,10,11,2,5] [] [] t150892 = true := by
  decide +kernel
def t150891 : CertTree := (.branch false t181589 [(2,t181590),(8,t181591)])
theorem t150891_ok : checkTreeNode 12 85 12 [3,1,0,11,9,6,8,10,0,2,5] [] [] t150891 = true := by
  dsimp only [t150891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181589_ok,t181590_ok,t181591_ok]
  decide +kernel
def t150890 : CertTree := (.conflictDup 0 3 4 6)
theorem t150890_ok : checkTreeNode 12 85 12 [3,1,11,0,9,6,8,10,0,2,5] [] [] t150890 = true := by
  decide +kernel
def t150889 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150889_ok : checkTreeNode 12 85 12 [3,1,0,0,9,6,8,10,0,2,5] [11] [] t150889 = true := by
  decide +kernel
def t150888 : CertTree := (.branch false t181586 [(2,t181587),(7,t181588)])
theorem t150888_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,8,0,11,2,5] [] [] t150888 = true := by
  dsimp only [t150888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181586_ok,t181587_ok,t181588_ok]
  decide +kernel
def t150887 : CertTree := (.conflictDup 3 5 6 8)
theorem t150887_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,8,11,0,2,5] [] [] t150887 = true := by
  decide +kernel
def t150886 : CertTree := (.conflictDup 0 3 4 6)
theorem t150886_ok : checkTreeNode 12 85 12 [3,1,11,10,9,6,8,0,0,2,5] [] [] t150886 = true := by
  decide +kernel
def t150885 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150885_ok : checkTreeNode 12 85 12 [3,1,0,10,9,6,8,0,0,2,5] [11] [] t150885 = true := by
  decide +kernel
def t150884 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t150884_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,8,11,10,2,5] [] [] t150884 = true := by
  decide +kernel
def t150883 : CertTree := (.conflictDup 4 6 8 11)
theorem t150883_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,8,0,10,2,5] [] [] t150883 = true := by
  decide +kernel
def t150882 : CertTree := (.conflictDup 1 3 8 10)
theorem t150882_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,8,0,10,2,5] [] [] t150882 = true := by
  decide +kernel
def t150881 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150881_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,8,0,10,2,5] [11] [] t150881 = true := by
  decide +kernel
def t150880 : CertTree := (.conflictDup 6 8 8 11)
theorem t150880_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,8,10,11,2,5] [] [] t150880 = true := by
  decide +kernel
def t150879 : CertTree := (.branch false t181583 [(2,t181584),(8,t181585)])
theorem t150879_ok : checkTreeNode 12 85 12 [3,1,0,9,11,6,8,10,0,2,5] [] [] t150879 = true := by
  dsimp only [t150879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181583_ok,t181584_ok,t181585_ok]
  decide +kernel
def t150878 : CertTree := (.conflictDup 0 4 5 8)
theorem t150878_ok : checkTreeNode 12 85 12 [3,1,11,9,0,6,8,10,0,2,5] [] [] t150878 = true := by
  decide +kernel
def t150877 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150877_ok : checkTreeNode 12 85 12 [3,1,0,9,0,6,8,10,0,2,5] [11] [] t150877 = true := by
  decide +kernel
def t150876 : CertTree := (.branch false t181580 [(2,t181581),(7,t181582)])
theorem t150876_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,8,0,11,2,5] [] [] t150876 = true := by
  dsimp only [t150876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181580_ok,t181581_ok,t181582_ok]
  decide +kernel
def t150875 : CertTree := (.conflictDup 3 5 6 8)
theorem t150875_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,8,11,0,2,5] [] [] t150875 = true := by
  decide +kernel
def t150874 : CertTree := (.conflictDup 0 4 4 7)
theorem t150874_ok : checkTreeNode 12 85 12 [3,1,11,9,10,6,8,0,0,2,5] [] [] t150874 = true := by
  decide +kernel
def t150873 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150873_ok : checkTreeNode 12 85 12 [3,1,0,9,10,6,8,0,0,2,5] [11] [] t150873 = true := by
  decide +kernel
def t150872 : CertTree := (.branch false t181577 [(2,t181578),(3,t181579)])
theorem t150872_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,10,9,11,2,5] [] [] t150872 = true := by
  dsimp only [t150872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181577_ok,t181578_ok,t181579_ok]
  decide +kernel
def t150871 : CertTree := (.conflictDup 3 5 6 8)
theorem t150871_ok : checkTreeNode 12 85 12 [3,1,0,11,8,6,10,9,0,2,5] [] [] t150871 = true := by
  decide +kernel
def t150870 : CertTree := (.dual 2 [(1,p 0xa4a42108),(1,p 0x2108)] [])
theorem t150870_ok : checkTreeNode 12 85 12 [3,1,11,0,8,6,10,9,0,2,5] [] [] t150870 = true := by
  decide +kernel
def t150869 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150869_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,10,9,0,2,5] [11] [] t150869 = true := by
  decide +kernel
def t150868 : CertTree := (.conflictDup 3 5 8 11)
theorem t150868_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,0,9,11,2,5] [] [] t150868 = true := by
  decide +kernel
def t150867 : CertTree := (.branch false t181574 [(2,t181575),(8,t181576)])
theorem t150867_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,11,9,0,2,5] [] [] t150867 = true := by
  dsimp only [t150867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181574_ok,t181575_ok,t181576_ok]
  decide +kernel
def t150866 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t150866_ok : checkTreeNode 12 85 12 [3,1,11,10,8,6,0,9,0,2,5] [] [] t150866 = true := by
  decide +kernel
def t150865 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150865_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,0,9,0,2,5] [11] [] t150865 = true := by
  decide +kernel
def t150864 : CertTree := (.conflictDup 4 7 7 10)
theorem t150864_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,9,10,11,2,5] [] [] t150864 = true := by
  decide +kernel
def t150863 : CertTree := (.conflictDup 3 5 6 8)
theorem t150863_ok : checkTreeNode 12 85 12 [3,1,0,11,8,6,9,10,0,2,5] [] [] t150863 = true := by
  decide +kernel
def t150862 : CertTree := (.conflictDup 0 3 5 7)
theorem t150862_ok : checkTreeNode 12 85 12 [3,1,11,0,8,6,9,10,0,2,5] [] [] t150862 = true := by
  decide +kernel
def t150861 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t150861_ok : checkTreeNode 12 85 12 [3,1,0,0,8,6,9,10,0,2,5] [11] [] t150861 = true := by
  decide +kernel
def t150860 : CertTree := (.conflictDup 3 5 8 11)
theorem t150860_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,9,0,11,2,5] [] [] t150860 = true := by
  decide +kernel
def t150859 : CertTree := (.branch false t181571 [(2,t181572),(8,t181573)])
theorem t150859_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,9,11,0,2,5] [] [] t150859 = true := by
  dsimp only [t150859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181571_ok,t181572_ok,t181573_ok]
  decide +kernel
def t150858 : CertTree := (.conflictDup 0 3 5 7)
theorem t150858_ok : checkTreeNode 12 85 12 [3,1,11,10,8,6,9,0,0,2,5] [] [] t150858 = true := by
  decide +kernel
def t150857 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150857_ok : checkTreeNode 12 85 12 [3,1,0,10,8,6,9,0,0,2,5] [11] [] t150857 = true := by
  decide +kernel
def t150856 : CertTree := (.conflictDup 3 6 7 10)
theorem t150856_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,0,10,11,2,5] [] [] t150856 = true := by
  decide +kernel
def t150855 : CertTree := (.conflictDup 3 5 5 7)
theorem t150855_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,11,10,0,2,5] [] [] t150855 = true := by
  decide +kernel
def t150854 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t150854_ok : checkTreeNode 12 85 12 [3,1,11,9,8,6,0,10,0,2,5] [] [] t150854 = true := by
  decide +kernel
def t150853 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150853_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,0,10,0,2,5] [11] [] t150853 = true := by
  decide +kernel
def t150852 : CertTree := (.branch false t181568 [(2,t181569),(7,t181570)])
theorem t150852_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,10,0,11,2,5] [] [] t150852 = true := by
  dsimp only [t150852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181568_ok,t181569_ok,t181570_ok]
  decide +kernel
def t150851 : CertTree := (.branch false t181565 [(2,t181566),(8,t181567)])
theorem t150851_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,10,11,0,2,5] [] [] t150851 = true := by
  dsimp only [t150851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181565_ok,t181566_ok,t181567_ok]
  decide +kernel
def t150850 : CertTree := (.conflictDup 0 4 4 7)
theorem t150850_ok : checkTreeNode 12 85 12 [3,1,11,9,8,6,10,0,0,2,5] [] [] t150850 = true := by
  decide +kernel
def t150849 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150849_ok : checkTreeNode 12 85 12 [3,1,0,9,8,6,10,0,0,2,5] [11] [] t150849 = true := by
  decide +kernel
def t150848 : CertTree := (.branch false t181562 [(2,t181563),(4,t181564)])
theorem t150848_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,10,9,11,2,5] [] [] t150848 = true := by
  dsimp only [t150848, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181562_ok,t181563_ok,t181564_ok]
  decide +kernel
def t150847 : CertTree := (.conflictDup 3 5 6 8)
theorem t150847_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,10,9,0,2,5] [] [] t150847 = true := by
  decide +kernel
def t150846 : CertTree := (.conflictDup 2 4 6 8)
theorem t150846_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,10,9,0,2,5] [] [] t150846 = true := by
  decide +kernel
def t150845 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150845_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,10,9,0,2,5] [11] [] t150845 = true := by
  decide +kernel
def t150844 : CertTree := (.conflictDup 3 5 8 11)
theorem t150844_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,0,9,11,2,5] [] [] t150844 = true := by
  decide +kernel
def t150843 : CertTree := (.branch false t181559 [(2,t181560),(8,t181561)])
theorem t150843_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,11,9,0,2,5] [] [] t150843 = true := by
  dsimp only [t150843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181559_ok,t181560_ok,t181561_ok]
  decide +kernel
def t150842 : CertTree := (.dual 10000 [(741,p 0x5cb4a0890730839439c8),(740,p 0x2e5a5044839839ca),(371,p 0x5a523c739839ca)] [])
theorem t150842_ok : checkTreeNode 12 85 12 [3,1,11,8,10,6,0,9,0,2,5] [] [] t150842 = true := by
  decide +kernel
def t150841 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150841_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,0,9,0,2,5] [11] [] t150841 = true := by
  decide +kernel
def t150840 : CertTree := (.advance 8 10 t181558)
theorem t150840_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,9,11,10,2,5] [] [] t150840 = true := by
  dsimp only [t150840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181558_ok]
  decide +kernel
def t150839 : CertTree := (.conflictDup 4 6 8 11)
theorem t150839_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,9,0,10,2,5] [] [] t150839 = true := by
  decide +kernel
def t150838 : CertTree := (.conflictDup 1 3 8 10)
theorem t150838_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,9,0,10,2,5] [] [] t150838 = true := by
  decide +kernel
def t150837 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t150837_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,9,0,10,2,5] [11] [] t150837 = true := by
  decide +kernel
def t150836 : CertTree := (.branch false t181555 [(2,t181556),(4,t181557)])
theorem t150836_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,9,10,11,2,5] [] [] t150836 = true := by
  dsimp only [t150836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181555_ok,t181556_ok,t181557_ok]
  decide +kernel
def t150835 : CertTree := (.conflictDup 3 5 6 8)
theorem t150835_ok : checkTreeNode 12 85 12 [3,1,0,8,11,6,9,10,0,2,5] [] [] t150835 = true := by
  decide +kernel
def t150834 : CertTree := (.conflictDup 2 4 6 8)
theorem t150834_ok : checkTreeNode 12 85 12 [3,1,11,8,0,6,9,10,0,2,5] [] [] t150834 = true := by
  decide +kernel
def t150833 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t150833_ok : checkTreeNode 12 85 12 [3,1,0,8,0,6,9,10,0,2,5] [11] [] t150833 = true := by
  decide +kernel
def t150832 : CertTree := (.conflictDup 3 5 8 11)
theorem t150832_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,9,0,11,2,5] [] [] t150832 = true := by
  decide +kernel
def t150831 : CertTree := (.branch false t181552 [(2,t181553),(8,t181554)])
theorem t150831_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,9,11,0,2,5] [] [] t150831 = true := by
  dsimp only [t150831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181552_ok,t181553_ok,t181554_ok]
  decide +kernel
def t150830 : CertTree := (.conflictDup 0 3 5 7)
theorem t150830_ok : checkTreeNode 12 85 12 [3,1,11,8,10,6,9,0,0,2,5] [] [] t150830 = true := by
  decide +kernel
def t150829 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150829_ok : checkTreeNode 12 85 12 [3,1,0,8,10,6,9,0,0,2,5] [11] [] t150829 = true := by
  decide +kernel
def t150828 : CertTree := (.conflictDup 3 6 7 10)
theorem t150828_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,0,10,11,2,5] [] [] t150828 = true := by
  decide +kernel
def t150827 : CertTree := (.conflictDup 3 5 5 7)
theorem t150827_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,11,10,0,2,5] [] [] t150827 = true := by
  decide +kernel
def t150826 : CertTree := (.conflictDup 0 3 4 6)
theorem t150826_ok : checkTreeNode 12 85 12 [3,1,11,8,9,6,0,10,0,2,5] [] [] t150826 = true := by
  decide +kernel
def t150825 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t150825_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,0,10,0,2,5] [11] [] t150825 = true := by
  decide +kernel
def t150824 : CertTree := (.branch false t181549 [(2,t181550),(7,t181551)])
theorem t150824_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,10,0,11,2,5] [] [] t150824 = true := by
  dsimp only [t150824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181549_ok,t181550_ok,t181551_ok]
  decide +kernel
def t150823 : CertTree := (.branch false t181546 [(2,t181547),(8,t181548)])
theorem t150823_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,10,11,0,2,5] [] [] t150823 = true := by
  dsimp only [t150823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181546_ok,t181547_ok,t181548_ok]
  decide +kernel
def t150822 : CertTree := (.conflictDup 0 3 4 6)
theorem t150822_ok : checkTreeNode 12 85 12 [3,1,11,8,9,6,10,0,0,2,5] [] [] t150822 = true := by
  decide +kernel
def t150821 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t150821_ok : checkTreeNode 12 85 12 [3,1,0,8,9,6,10,0,0,2,5] [11] [] t150821 = true := by
  decide +kernel
def t111303 : CertTree := (.conflictDup 6 8 8 11)
theorem t111303_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,9,8,10,2,5] [] [] t111303 = true := by
  decide +kernel
def t111302 : CertTree := (.branch false t150921 [(2,t150922),(3,t150923),(8,t150924)])
theorem t111302_ok : checkTreeNode 12 85 11 [3,1,0,0,10,6,9,8,0,2,5] [] [] t111302 = true := by
  dsimp only [t111302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150921_ok,t150922_ok,t150923_ok,t150924_ok]
  decide +kernel
def t111301 : CertTree := (.branch false t150917 [(2,t150918),(4,t150919),(8,t150920)])
theorem t111301_ok : checkTreeNode 12 85 11 [3,1,0,10,0,6,9,8,0,2,5] [] [] t111301 = true := by
  dsimp only [t111301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150917_ok,t150918_ok,t150919_ok,t150920_ok]
  decide +kernel
def t111300 : CertTree := (.dual 2 [(1,p 0x29291a2108)] [])
theorem t111300_ok : checkTreeNode 12 85 11 [3,1,10,0,0,6,9,8,0,2,5] [] [] t111300 = true := by
  decide +kernel
def t111299 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111299_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,9,8,0,2,5] [10] [] t111299 = true := by
  decide +kernel
def t111298 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t111298_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,0,8,10,2,5] [] [] t111298 = true := by
  decide +kernel
def t111297 : CertTree := (.branch false t150913 [(2,t150914),(3,t150915),(8,t150916)])
theorem t111297_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,10,8,0,2,5] [] [] t111297 = true := by
  dsimp only [t111297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150913_ok,t150914_ok,t150915_ok,t150916_ok]
  decide +kernel
def t111296 : CertTree := (.branch false t150909 [(2,t150910),(6,t150911),(8,t150912)])
theorem t111296_ok : checkTreeNode 12 85 11 [3,1,0,10,9,6,0,8,0,2,5] [] [] t111296 = true := by
  dsimp only [t111296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150909_ok,t150910_ok,t150911_ok,t150912_ok]
  decide +kernel
def t111295 : CertTree := (.dual 10000 [(3333,p 0x52523c73982108),(3334,p 0x12948739c2108),(3333,p 0x2108)] [])
theorem t111295_ok : checkTreeNode 12 85 11 [3,1,10,0,9,6,0,8,0,2,5] [] [] t111295 = true := by
  decide +kernel
def t111294 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111294_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,0,8,0,2,5] [10] [] t111294 = true := by
  decide +kernel
def t111293 : CertTree := (.dual 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t111293_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,0,8,10,2,5] [] [] t111293 = true := by
  decide +kernel
def t111292 : CertTree := (.branch false t150905 [(2,t150906),(4,t150907),(8,t150908)])
theorem t111292_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,10,8,0,2,5] [] [] t111292 = true := by
  dsimp only [t111292, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150905_ok,t150906_ok,t150907_ok,t150908_ok]
  decide +kernel
def t111291 : CertTree := (.branch false t150901 [(2,t150902),(6,t150903),(8,t150904)])
theorem t111291_ok : checkTreeNode 12 85 11 [3,1,0,9,10,6,0,8,0,2,5] [] [] t111291 = true := by
  dsimp only [t111291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150901_ok,t150902_ok,t150903_ok,t150904_ok]
  decide +kernel
def t111290 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a3148),(1,p 0x739c294a)] [])
theorem t111290_ok : checkTreeNode 12 85 11 [3,1,10,9,0,6,0,8,0,2,5] [] [] t111290 = true := by
  decide +kernel
def t111289 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111289_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,0,8,0,2,5] [10] [] t111289 = true := by
  decide +kernel
def t111288 : CertTree := (.conflictDup 6 8 8 11)
theorem t111288_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,8,9,10,2,5] [] [] t111288 = true := by
  decide +kernel
def t111287 : CertTree := (.branch false t150897 [(2,t150898),(3,t150899),(8,t150900)])
theorem t111287_ok : checkTreeNode 12 85 11 [3,1,0,0,10,6,8,9,0,2,5] [] [] t111287 = true := by
  dsimp only [t111287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150897_ok,t150898_ok,t150899_ok,t150900_ok]
  decide +kernel
def t111286 : CertTree := (.branch false t150893 [(2,t150894),(4,t150895),(8,t150896)])
theorem t111286_ok : checkTreeNode 12 85 11 [3,1,0,10,0,6,8,9,0,2,5] [] [] t111286 = true := by
  dsimp only [t111286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150893_ok,t150894_ok,t150895_ok,t150896_ok]
  decide +kernel
def t111285 : CertTree := (.conflictDup 0 3 5 7)
theorem t111285_ok : checkTreeNode 12 85 11 [3,1,10,0,0,6,8,9,0,2,5] [] [] t111285 = true := by
  decide +kernel
def t111284 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t111284_ok : checkTreeNode 12 85 11 [3,1,0,0,0,6,8,9,0,2,5] [10] [] t111284 = true := by
  decide +kernel
def t111283 : CertTree := (.dual 2 [(1,p 0x842048e18c4),(1,p 0x84202108)] [])
theorem t111283_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,8,0,10,2,5] [] [] t111283 = true := by
  decide +kernel
def t111282 : CertTree := (.branch false t150889 [(2,t150890),(3,t150891),(8,t150892)])
theorem t111282_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,8,10,0,2,5] [] [] t111282 = true := by
  dsimp only [t111282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150889_ok,t150890_ok,t150891_ok,t150892_ok]
  decide +kernel
def t111281 : CertTree := (.branch false t150885 [(2,t150886),(7,t150887),(8,t150888)])
theorem t111281_ok : checkTreeNode 12 85 11 [3,1,0,10,9,6,8,0,0,2,5] [] [] t111281 = true := by
  dsimp only [t111281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150885_ok,t150886_ok,t150887_ok,t150888_ok]
  decide +kernel
def t111280 : CertTree := (.conflictDup 0 3 5 7)
theorem t111280_ok : checkTreeNode 12 85 11 [3,1,10,0,9,6,8,0,0,2,5] [] [] t111280 = true := by
  decide +kernel
def t111279 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111279_ok : checkTreeNode 12 85 11 [3,1,0,0,9,6,8,0,0,2,5] [10] [] t111279 = true := by
  decide +kernel
def t111278 : CertTree := (.branch false t150881 [(2,t150882),(4,t150883),(7,t150884)])
theorem t111278_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,8,0,10,2,5] [] [] t111278 = true := by
  dsimp only [t111278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150881_ok,t150882_ok,t150883_ok,t150884_ok]
  decide +kernel
def t111277 : CertTree := (.branch false t150877 [(2,t150878),(4,t150879),(8,t150880)])
theorem t111277_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,8,10,0,2,5] [] [] t111277 = true := by
  dsimp only [t111277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150877_ok,t150878_ok,t150879_ok,t150880_ok]
  decide +kernel
def t111276 : CertTree := (.branch false t150873 [(2,t150874),(7,t150875),(8,t150876)])
theorem t111276_ok : checkTreeNode 12 85 11 [3,1,0,9,10,6,8,0,0,2,5] [] [] t111276 = true := by
  dsimp only [t111276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150873_ok,t150874_ok,t150875_ok,t150876_ok]
  decide +kernel
def t111275 : CertTree := (.conflictDup 0 3 5 7)
theorem t111275_ok : checkTreeNode 12 85 11 [3,1,10,9,0,6,8,0,0,2,5] [] [] t111275 = true := by
  decide +kernel
def t111274 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111274_ok : checkTreeNode 12 85 11 [3,1,0,9,0,6,8,0,0,2,5] [10] [] t111274 = true := by
  decide +kernel
def t111273 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t111273_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,0,9,10,2,5] [] [] t111273 = true := by
  decide +kernel
def t111272 : CertTree := (.branch false t150869 [(2,t150870),(3,t150871),(8,t150872)])
theorem t111272_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,10,9,0,2,5] [] [] t111272 = true := by
  dsimp only [t111272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150869_ok,t150870_ok,t150871_ok,t150872_ok]
  decide +kernel
def t111271 : CertTree := (.branch false t150865 [(2,t150866),(6,t150867),(8,t150868)])
theorem t111271_ok : checkTreeNode 12 85 11 [3,1,0,10,8,6,0,9,0,2,5] [] [] t111271 = true := by
  dsimp only [t111271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150865_ok,t150866_ok,t150867_ok,t150868_ok]
  decide +kernel
def t111270 : CertTree := (.conflictDup 0 3 4 6)
theorem t111270_ok : checkTreeNode 12 85 11 [3,1,10,0,8,6,0,9,0,2,5] [] [] t111270 = true := by
  decide +kernel
def t111269 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t111269_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,0,9,0,2,5] [10] [] t111269 = true := by
  decide +kernel
def t111268 : CertTree := (.dual 2 [(1,p 0x842048e18c4),(1,p 0x84202108)] [])
theorem t111268_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,9,0,10,2,5] [] [] t111268 = true := by
  decide +kernel
def t111267 : CertTree := (.branch false t150861 [(2,t150862),(3,t150863),(8,t150864)])
theorem t111267_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,9,10,0,2,5] [] [] t111267 = true := by
  dsimp only [t111267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150861_ok,t150862_ok,t150863_ok,t150864_ok]
  decide +kernel
def t111266 : CertTree := (.branch false t150857 [(2,t150858),(7,t150859),(8,t150860)])
theorem t111266_ok : checkTreeNode 12 85 11 [3,1,0,10,8,6,9,0,0,2,5] [] [] t111266 = true := by
  dsimp only [t111266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150857_ok,t150858_ok,t150859_ok,t150860_ok]
  decide +kernel
def t111265 : CertTree := (.conflictDup 0 3 4 6)
theorem t111265_ok : checkTreeNode 12 85 11 [3,1,10,0,8,6,9,0,0,2,5] [] [] t111265 = true := by
  decide +kernel
def t111264 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t111264_ok : checkTreeNode 12 85 11 [3,1,0,0,8,6,9,0,0,2,5] [10] [] t111264 = true := by
  decide +kernel
def t111263 : CertTree := (.conflictDup 3 5 8 11)
theorem t111263_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,0,10,2,5] [] [] t111263 = true := by
  decide +kernel
def t111262 : CertTree := (.branch false t150853 [(2,t150854),(6,t150855),(8,t150856)])
theorem t111262_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,10,0,2,5] [] [] t111262 = true := by
  dsimp only [t111262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150853_ok,t150854_ok,t150855_ok,t150856_ok]
  decide +kernel
def t111261 : CertTree := (.branch false t150849 [(2,t150850),(7,t150851),(8,t150852)])
theorem t111261_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,10,0,0,2,5] [] [] t111261 = true := by
  dsimp only [t111261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150849_ok,t150850_ok,t150851_ok,t150852_ok]
  decide +kernel
def t111260 : CertTree := (.conflictDup 0 3 4 6)
theorem t111260_ok : checkTreeNode 12 85 11 [3,1,10,9,8,6,0,0,0,2,5] [] [] t111260 = true := by
  decide +kernel
def t111259 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111259_ok : checkTreeNode 12 85 11 [3,1,0,9,8,6,0,0,0,2,5] [10] [] t111259 = true := by
  decide +kernel
def t111258 : CertTree := (.dual 10002 [(833,p 0x1320e61e314824418820c2),(834,p 0x111ce61a314824418820c2),(2500,p 0x739c294a)] [])
theorem t111258_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,10,9,2,5] [] [] t111258 = true := by
  decide +kernel
def t111257 : CertTree := (.conflictDup 5 7 8 11)
theorem t111257_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,10,0,9,2,5] [] [] t111257 = true := by
  decide +kernel
def t111256 : CertTree := (.conflictDup 4 6 8 11)
theorem t111256_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,0,0,9,2,5] [] [] t111256 = true := by
  decide +kernel
def t111255 : CertTree := (.conflictDup 1 3 8 10)
theorem t111255_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,0,0,9,2,5] [] [] t111255 = true := by
  decide +kernel
def t111254 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t111254_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,0,9,2,5] [10] [] t111254 = true := by
  decide +kernel
def t111253 : CertTree := (.dual 10002 [(1667,p 0x1120e61e314824418820c2),(1666,p 0x739c294a)] [])
theorem t111253_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,9,10,2,5] [] [] t111253 = true := by
  decide +kernel
def t111252 : CertTree := (.branch false t150845 [(2,t150846),(4,t150847),(8,t150848)])
theorem t111252_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,10,9,0,2,5] [] [] t111252 = true := by
  dsimp only [t111252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150845_ok,t150846_ok,t150847_ok,t150848_ok]
  decide +kernel
def t111251 : CertTree := (.branch false t150841 [(2,t150842),(6,t150843),(8,t150844)])
theorem t111251_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,0,9,0,2,5] [] [] t111251 = true := by
  dsimp only [t111251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150841_ok,t150842_ok,t150843_ok,t150844_ok]
  decide +kernel
def t111250 : CertTree := (.dual 5 [(1,p 0xb9494111ce61a3148),(1,p 0x739c294a)] [])
theorem t111250_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,0,9,0,2,5] [] [] t111250 = true := by
  decide +kernel
def t111249 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t111249_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,0,9,0,2,5] [10] [] t111249 = true := by
  decide +kernel
def t111248 : CertTree := (.branch false t150837 [(2,t150838),(4,t150839),(7,t150840)])
theorem t111248_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,9,0,10,2,5] [] [] t111248 = true := by
  dsimp only [t111248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150837_ok,t150838_ok,t150839_ok,t150840_ok]
  decide +kernel
def t111247 : CertTree := (.branch false t150833 [(2,t150834),(4,t150835),(8,t150836)])
theorem t111247_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,9,10,0,2,5] [] [] t111247 = true := by
  dsimp only [t111247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150833_ok,t150834_ok,t150835_ok,t150836_ok]
  decide +kernel
def t111246 : CertTree := (.branch false t150829 [(2,t150830),(7,t150831),(8,t150832)])
theorem t111246_ok : checkTreeNode 12 85 11 [3,1,0,8,10,6,9,0,0,2,5] [] [] t111246 = true := by
  dsimp only [t111246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150829_ok,t150830_ok,t150831_ok,t150832_ok]
  decide +kernel
def t111245 : CertTree := (.dual 8 [(1,p 0xba6420e21061e3148),(1,p 0xba6420e21061a2948)] [])
theorem t111245_ok : checkTreeNode 12 85 11 [3,1,10,8,0,6,9,0,0,2,5] [] [] t111245 = true := by
  decide +kernel
def t111244 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t111244_ok : checkTreeNode 12 85 11 [3,1,0,8,0,6,9,0,0,2,5] [10] [] t111244 = true := by
  decide +kernel
def t111243 : CertTree := (.conflictDup 3 5 8 11)
theorem t111243_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,0,10,2,5] [] [] t111243 = true := by
  decide +kernel
def t111242 : CertTree := (.branch false t150825 [(2,t150826),(6,t150827),(8,t150828)])
theorem t111242_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,10,0,2,5] [] [] t111242 = true := by
  dsimp only [t111242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150825_ok,t150826_ok,t150827_ok,t150828_ok]
  decide +kernel
def t111241 : CertTree := (.branch false t150821 [(2,t150822),(7,t150823),(8,t150824)])
theorem t111241_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,10,0,0,2,5] [] [] t111241 = true := by
  dsimp only [t111241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150821_ok,t150822_ok,t150823_ok,t150824_ok]
  decide +kernel
def t111240 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c8),(1,p 0x5d74c839839ca),(2,p 0x5d744839839ca),(3,p 0x2e8a239cc),(1,p 0x2239ce)] [])
theorem t111240_ok : checkTreeNode 12 85 11 [3,1,10,8,9,6,0,0,0,2,5] [] [] t111240 = true := by
  decide +kernel
def t111239 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t111239_ok : checkTreeNode 12 85 11 [3,1,0,8,9,6,0,0,0,2,5] [10] [] t111239 = true := by
  decide +kernel
def t73052 : CertTree := (.dual 5 [(1,p 0x2241cc3cd24418818c2)] [])
theorem t73052_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,0,8,9,2,5] [] [] t73052 = true := by
  decide +kernel
def t73051 : CertTree := (.branch false t111299 [(2,t111300),(3,t111301),(4,t111302),(8,t111303)])
theorem t73051_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,9,8,0,2,5] [] [] t73051 = true := by
  dsimp only [t73051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111299_ok,t111300_ok,t111301_ok,t111302_ok,t111303_ok]
  decide +kernel
def t73050 : CertTree := (.branch false t111294 [(2,t111295),(3,t111296),(6,t111297),(8,t111298)])
theorem t73050_ok : checkTreeNode 12 85 10 [3,1,0,0,9,6,0,8,0,2,5] [] [] t73050 = true := by
  dsimp only [t73050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111294_ok,t111295_ok,t111296_ok,t111297_ok,t111298_ok]
  decide +kernel
def t73049 : CertTree := (.branch false t111289 [(2,t111290),(4,t111291),(6,t111292),(8,t111293)])
theorem t73049_ok : checkTreeNode 12 85 10 [3,1,0,9,0,6,0,8,0,2,5] [] [] t73049 = true := by
  dsimp only [t73049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111289_ok,t111290_ok,t111291_ok,t111292_ok,t111293_ok]
  decide +kernel
def t73048 : CertTree := (.dual 10002 [(1429,p 0xb96941120e61e68841842082102),(714,p 0x1494911ce61a2108),(714,p 0x1ce7162108)] [])
theorem t73048_ok : checkTreeNode 12 85 10 [3,1,9,0,0,6,0,8,0,2,5] [] [] t73048 = true := by
  decide +kernel
def t73047 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t73047_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,0,8,0,2,5] [9] [] t73047 = true := by
  decide +kernel
def t73046 : CertTree := (.dual 10002 [(667,p 0x5ca41c420c3cd24418820c2),(2000,p 0x42103491c318818c2),(2666,p 0x2108162108)] [])
theorem t73046_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,8,0,9,2,5] [] [] t73046 = true := by
  decide +kernel
def t73045 : CertTree := (.branch false t111284 [(2,t111285),(3,t111286),(4,t111287),(8,t111288)])
theorem t73045_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,8,9,0,2,5] [] [] t73045 = true := by
  dsimp only [t73045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111284_ok,t111285_ok,t111286_ok,t111287_ok,t111288_ok]
  decide +kernel
def t73044 : CertTree := (.branch false t111279 [(2,t111280),(3,t111281),(7,t111282),(8,t111283)])
theorem t73044_ok : checkTreeNode 12 85 10 [3,1,0,0,9,6,8,0,0,2,5] [] [] t73044 = true := by
  dsimp only [t73044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111279_ok,t111280_ok,t111281_ok,t111282_ok,t111283_ok]
  decide +kernel
def t73043 : CertTree := (.branch false t111274 [(2,t111275),(4,t111276),(7,t111277),(8,t111278)])
theorem t73043_ok : checkTreeNode 12 85 10 [3,1,0,9,0,6,8,0,0,2,5] [] [] t73043 = true := by
  dsimp only [t73043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111274_ok,t111275_ok,t111276_ok,t111277_ok,t111278_ok]
  decide +kernel
def t73042 : CertTree := (.dual 2 [(1,p 0x152108162108),(1,p 0x2108162108)] [])
theorem t73042_ok : checkTreeNode 12 85 10 [3,1,9,0,0,6,8,0,0,2,5] [] [] t73042 = true := by
  decide +kernel
def t73041 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t73041_ok : checkTreeNode 12 85 10 [3,1,0,0,0,6,8,0,0,2,5] [9] [] t73041 = true := by
  decide +kernel
def t73040 : CertTree := (.dual 2 [(1,p 0x44739c48e18c4),(1,p 0x44739c2108)] [])
theorem t73040_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,0,9,2,5] [] [] t73040 = true := by
  decide +kernel
def t73039 : CertTree := (.branch false t111269 [(2,t111270),(3,t111271),(6,t111272),(8,t111273)])
theorem t73039_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,9,0,2,5] [] [] t73039 = true := by
  dsimp only [t73039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111269_ok,t111270_ok,t111271_ok,t111272_ok,t111273_ok]
  decide +kernel
def t73038 : CertTree := (.branch false t111264 [(2,t111265),(3,t111266),(7,t111267),(8,t111268)])
theorem t73038_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,9,0,0,2,5] [] [] t73038 = true := by
  dsimp only [t73038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111264_ok,t111265_ok,t111266_ok,t111267_ok,t111268_ok]
  decide +kernel
def t73037 : CertTree := (.branch false t111259 [(2,t111260),(6,t111261),(7,t111262),(8,t111263)])
theorem t73037_ok : checkTreeNode 12 85 10 [3,1,0,9,8,6,0,0,0,2,5] [] [] t73037 = true := by
  dsimp only [t73037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111259_ok,t111260_ok,t111261_ok,t111262_ok,t111263_ok]
  decide +kernel
def t73036 : CertTree := (.dual 2 [(1,p 0x1544739c2108),(1,p 0x44739c2108)] [])
theorem t73036_ok : checkTreeNode 12 85 10 [3,1,9,0,8,6,0,0,0,2,5] [] [] t73036 = true := by
  decide +kernel
def t73035 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t73035_ok : checkTreeNode 12 85 10 [3,1,0,0,8,6,0,0,0,2,5] [9] [] t73035 = true := by
  decide +kernel
def t73034 : CertTree := (.branch false t111254 [(2,t111255),(4,t111256),(6,t111257),(7,t111258)])
theorem t73034_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,0,9,2,5] [] [] t73034 = true := by
  dsimp only [t73034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111254_ok,t111255_ok,t111256_ok,t111257_ok,t111258_ok]
  decide +kernel
def t73033 : CertTree := (.branch false t111249 [(2,t111250),(4,t111251),(6,t111252),(8,t111253)])
theorem t73033_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,9,0,2,5] [] [] t73033 = true := by
  dsimp only [t73033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111249_ok,t111250_ok,t111251_ok,t111252_ok,t111253_ok]
  decide +kernel
def t73032 : CertTree := (.branch false t111244 [(2,t111245),(4,t111246),(7,t111247),(8,t111248)])
theorem t73032_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,9,0,0,2,5] [] [] t73032 = true := by
  dsimp only [t73032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111244_ok,t111245_ok,t111246_ok,t111247_ok,t111248_ok]
  decide +kernel
def t73031 : CertTree := (.branch false t111239 [(2,t111240),(6,t111241),(7,t111242),(8,t111243)])
theorem t73031_ok : checkTreeNode 12 85 10 [3,1,0,8,9,6,0,0,0,2,5] [] [] t73031 = true := by
  dsimp only [t73031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111239_ok,t111240_ok,t111241_ok,t111242_ok,t111243_ok]
  decide +kernel
def t73030 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t73030_ok : checkTreeNode 12 85 10 [3,1,9,8,0,6,0,0,0,2,5] [] [] t73030 = true := by
  decide +kernel
def t73029 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t73029_ok : checkTreeNode 12 85 10 [3,1,0,8,0,6,0,0,0,2,5] [9] [] t73029 = true := by
  decide +kernel
def t39459 : CertTree := (.dual 10000 [(3333,p 0x99e39cc3491c318818c2),(3334,p 0x111ce7162108)] [])
theorem t39459_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,0,8,2,5] [] [] t39459 = true := by
  decide +kernel
def t39458 : CertTree := (.branch false t73047 [(2,t73048),(3,t73049),(4,t73050),(6,t73051),(8,t73052)])
theorem t39458_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,8,0,2,5] [] [] t39458 = true := by
  dsimp only [t39458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73047_ok,t73048_ok,t73049_ok,t73050_ok,t73051_ok,t73052_ok]
  decide +kernel
def t39457 : CertTree := (.branch false t73041 [(2,t73042),(3,t73043),(4,t73044),(7,t73045),(8,t73046)])
theorem t39457_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,8,0,0,2,5] [] [] t39457 = true := by
  dsimp only [t39457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73041_ok,t73042_ok,t73043_ok,t73044_ok,t73045_ok,t73046_ok]
  decide +kernel
def t39456 : CertTree := (.branch false t73035 [(2,t73036),(3,t73037),(6,t73038),(7,t73039),(8,t73040)])
theorem t39456_ok : checkTreeNode 12 85 9 [3,1,0,0,8,6,0,0,0,2,5] [] [] t39456 = true := by
  dsimp only [t39456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73035_ok,t73036_ok,t73037_ok,t73038_ok,t73039_ok,t73040_ok]
  decide +kernel
def t39455 : CertTree := (.branch false t73029 [(2,t73030),(4,t73031),(6,t73032),(7,t73033),(8,t73034)])
theorem t39455_ok : checkTreeNode 12 85 9 [3,1,0,8,0,6,0,0,0,2,5] [] [] t39455 = true := by
  dsimp only [t39455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73029_ok,t73030_ok,t73031_ok,t73032_ok,t73033_ok,t73034_ok]
  decide +kernel
def t39454 : CertTree := (.dual 9 [(1,p 0x175d120e61e68841842082102),(1,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t39454_ok : checkTreeNode 12 85 9 [3,1,8,0,0,6,0,0,0,2,5] [] [] t39454 = true := by
  decide +kernel
def t39453 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f34518828c2),(1,p 0x2eba641cc3cd2c418820c2),(2,p 0x2eba241cc3cd24418820c2),(3,p 0x2e8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t39453_ok : checkTreeNode 12 85 9 [3,1,0,0,0,6,0,0,0,2,5] [8] [] t39453 = true := by
  decide +kernel
def t19603 : CertTree := (.branch false t39453 [(2,t39454),(3,t39455),(4,t39456),(6,t39457),(7,t39458),(8,t39459)])
theorem t19603_ok : checkTreeNode 12 85 8 [3,1,0,0,0,6,0,0,0,2,5] [] [] t19603 = true := by
  dsimp only [t19603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39453_ok,t39454_ok,t39455_ok,t39456_ok,t39457_ok,t39458_ok,t39459_ok]
  decide +kernel
def t9021 : CertTree := (.advance 9 11 t19603)
theorem t9021_ok : checkTreeNode 12 85 7 [3,1,0,0,0,6,0,0,0,2,5] [] [] t9021 = true := by
  dsimp only [t9021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19603_ok]
  decide +kernel
end Pure12L85
