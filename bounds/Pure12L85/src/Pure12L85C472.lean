import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t187070 : CertTree := (.conflictDup 4 7 8 10)
theorem t187070_ok : checkTreeNode 12 85 14 [1,2,0,7,10,6,5,9,13,8,4] [] [] t187070 = true := by
  decide +kernel
def t187069 : CertTree := (.conflictDup 2 4 5 8)
theorem t187069_ok : checkTreeNode 12 85 14 [1,2,13,7,10,6,5,9,0,8,4] [] [] t187069 = true := by
  decide +kernel
def t187068 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t187068_ok : checkTreeNode 12 85 14 [1,2,0,7,10,6,5,9,0,8,4] [13] [] t187068 = true := by
  decide +kernel
def t159049 : CertTree := (.conflictDup 4 7 7 9)
theorem t159049_ok : checkTreeNode 12 85 13 [1,2,0,10,8,6,5,12,7,9,4] [] [] t159049 = true := by
  decide +kernel
def t159048 : CertTree := (.conflictDup 1 3 4 6)
theorem t159048_ok : checkTreeNode 12 85 13 [1,2,12,10,8,6,5,0,7,9,4] [] [] t159048 = true := by
  decide +kernel
def t159047 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159047_ok : checkTreeNode 12 85 13 [1,2,0,10,8,6,5,0,7,9,4] [12] [] t159047 = true := by
  decide +kernel
def t159046 : CertTree := (.branch false t187068 [(2,t187069),(8,t187070)])
theorem t159046_ok : checkTreeNode 12 85 13 [1,2,0,7,10,6,5,9,0,8,4] [] [] t159046 = true := by
  dsimp only [t159046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187068_ok,t187069_ok,t187070_ok]
  decide +kernel
def t119989 : CertTree := (.branch false t159047 [(2,t159048),(7,t159049)])
theorem t119989_ok : checkTreeNode 12 85 12 [1,2,0,10,8,6,5,0,7,9,4] [] [] t119989 = true := by
  dsimp only [t119989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159047_ok,t159048_ok,t159049_ok]
  decide +kernel
def t119988 : CertTree := (.advance 9 11 t159046)
theorem t119988_ok : checkTreeNode 12 85 12 [1,2,0,7,10,6,5,9,0,8,4] [] [] t119988 = true := by
  dsimp only [t119988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159046_ok]
  decide +kernel
def t82586 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t82586_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,5,6,10,9,4] [] [] t82586 = true := by
  decide +kernel
def t82585 : CertTree := (.conflictDup 3 5 5 8)
theorem t82585_ok : checkTreeNode 12 85 11 [1,2,0,8,10,7,5,6,0,9,4] [] [] t82585 = true := by
  decide +kernel
def t82584 : CertTree := (.conflictDup 0 3 9 11)
theorem t82584_ok : checkTreeNode 12 85 11 [1,2,10,8,0,7,5,6,0,9,4] [] [] t82584 = true := by
  decide +kernel
def t82583 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82583_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,5,6,0,9,4] [10] [] t82583 = true := by
  decide +kernel
def t82582 : CertTree := (.conflictDup 4 6 7 9)
theorem t82582_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,5,6,10,8,4] [] [] t82582 = true := by
  decide +kernel
def t82581 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t82581_ok : checkTreeNode 12 85 11 [1,2,0,10,7,9,5,6,0,8,4] [] [] t82581 = true := by
  decide +kernel
def t82580 : CertTree := (.conflictDup 1 3 9 11)
theorem t82580_ok : checkTreeNode 12 85 11 [1,2,10,0,7,9,5,6,0,8,4] [] [] t82580 = true := by
  decide +kernel
def t82579 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82579_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,5,6,0,8,4] [10] [] t82579 = true := by
  decide +kernel
def t82578 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82578_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,5,6,10,8,4] [] [] t82578 = true := by
  decide +kernel
def t82577 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t82577_ok : checkTreeNode 12 85 11 [1,2,0,7,10,9,5,6,0,8,4] [] [] t82577 = true := by
  decide +kernel
def t82576 : CertTree := (.conflictDup 1 3 9 11)
theorem t82576_ok : checkTreeNode 12 85 11 [1,2,10,7,0,9,5,6,0,8,4] [] [] t82576 = true := by
  decide +kernel
def t82575 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82575_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,5,6,0,8,4] [10] [] t82575 = true := by
  decide +kernel
def t82574 : CertTree := (.conflictDup 6 8 8 10)
theorem t82574_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,5,10,7,8,4] [] [] t82574 = true := by
  decide +kernel
def t82573 : CertTree := (.conflictDup 3 5 8 11)
theorem t82573_ok : checkTreeNode 12 85 11 [1,2,0,9,10,6,5,0,7,8,4] [] [] t82573 = true := by
  decide +kernel
def t82572 : CertTree := (.conflictDup 1 3 9 11)
theorem t82572_ok : checkTreeNode 12 85 11 [1,2,10,9,0,6,5,0,7,8,4] [] [] t82572 = true := by
  decide +kernel
def t82571 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82571_ok : checkTreeNode 12 85 11 [1,2,0,9,0,6,5,0,7,8,4] [10] [] t82571 = true := by
  decide +kernel
def t82570 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t82570_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,5,10,7,9,4] [] [] t82570 = true := by
  decide +kernel
def t82569 : CertTree := (.advance 5 7 t119989)
theorem t82569_ok : checkTreeNode 12 85 11 [1,2,0,10,8,6,5,0,7,9,4] [] [] t82569 = true := by
  dsimp only [t82569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119989_ok]
  decide +kernel
def t82568 : CertTree := (.conflictDup 0 3 9 11)
theorem t82568_ok : checkTreeNode 12 85 11 [1,2,10,0,8,6,5,0,7,9,4] [] [] t82568 = true := by
  decide +kernel
def t82567 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t82567_ok : checkTreeNode 12 85 11 [1,2,0,0,8,6,5,0,7,9,4] [10] [] t82567 = true := by
  decide +kernel
def t82566 : CertTree := (.conflictDup 4 6 9 11)
theorem t82566_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,5,0,7,10,4] [] [] t82566 = true := by
  decide +kernel
def t82565 : CertTree := (.conflictDup 3 5 7 9)
theorem t82565_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,5,10,7,0,4] [] [] t82565 = true := by
  decide +kernel
def t82564 : CertTree := (.conflictDup 2 4 4 7)
theorem t82564_ok : checkTreeNode 12 85 11 [1,2,10,9,8,6,5,0,7,0,4] [] [] t82564 = true := by
  decide +kernel
def t82563 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82563_ok : checkTreeNode 12 85 11 [1,2,0,9,8,6,5,0,7,0,4] [10] [] t82563 = true := by
  decide +kernel
def t82562 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82562_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,5,10,7,9,4] [] [] t82562 = true := by
  decide +kernel
def t82561 : CertTree := (.conflictDup 4 6 8 10)
theorem t82561_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,5,0,7,9,4] [] [] t82561 = true := by
  decide +kernel
def t82560 : CertTree := (.conflictDup 0 3 9 11)
theorem t82560_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,5,0,7,9,4] [] [] t82560 = true := by
  decide +kernel
def t82559 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82559_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,5,0,7,9,4] [10] [] t82559 = true := by
  decide +kernel
def t82558 : CertTree := (.conflictDup 3 5 8 10)
theorem t82558_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,5,0,7,10,4] [] [] t82558 = true := by
  decide +kernel
def t82557 : CertTree := (.conflictDup 3 5 7 9)
theorem t82557_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,5,10,7,0,4] [] [] t82557 = true := by
  decide +kernel
def t82556 : CertTree := (.conflictDup 1 4 4 7)
theorem t82556_ok : checkTreeNode 12 85 11 [1,2,10,8,9,6,5,0,7,0,4] [] [] t82556 = true := by
  decide +kernel
def t82555 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t82555_ok : checkTreeNode 12 85 11 [1,2,0,8,9,6,5,0,7,0,4] [10] [] t82555 = true := by
  decide +kernel
def t82554 : CertTree := (.dual 10002 [(1667,p 0x1e314824418820c2),(1666,p 0x294a)] [])
theorem t82554_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,5,7,10,9,4] [] [] t82554 = true := by
  decide +kernel
def t82553 : CertTree := (.conflictDup 3 5 5 8)
theorem t82553_ok : checkTreeNode 12 85 11 [1,2,0,8,10,6,5,7,0,9,4] [] [] t82553 = true := by
  decide +kernel
def t82552 : CertTree := (.conflictDup 0 3 9 11)
theorem t82552_ok : checkTreeNode 12 85 11 [1,2,10,8,0,6,5,7,0,9,4] [] [] t82552 = true := by
  decide +kernel
def t82551 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82551_ok : checkTreeNode 12 85 11 [1,2,0,8,0,6,5,7,0,9,4] [10] [] t82551 = true := by
  decide +kernel
def t82550 : CertTree := (.conflictDup 5 8 8 11)
theorem t82550_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,5,10,9,8,4] [] [] t82550 = true := by
  decide +kernel
def t82549 : CertTree := (.conflictDup 3 5 8 10)
theorem t82549_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,5,0,9,8,4] [] [] t82549 = true := by
  decide +kernel
def t82548 : CertTree := (.conflictDup 1 3 9 11)
theorem t82548_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,5,0,9,8,4] [] [] t82548 = true := by
  decide +kernel
def t82547 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t82547_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,5,0,9,8,4] [10] [] t82547 = true := by
  decide +kernel
def t82546 : CertTree := (.conflictDup 4 7 8 10)
theorem t82546_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,5,9,10,8,4] [] [] t82546 = true := by
  decide +kernel
def t82545 : CertTree := (.dual 9997 [(256,p 0x172d2816938b4984a4a3c718838c2),(513,p 0x172d2816938b4984a4a34618830c2)] [])
theorem t82545_ok : checkTreeNode 12 85 11 [1,2,0,10,7,6,5,9,0,8,4] [] [] t82545 = true := by
  decide +kernel
def t82544 : CertTree := (.conflictDup 1 3 9 11)
theorem t82544_ok : checkTreeNode 12 85 11 [1,2,10,0,7,6,5,9,0,8,4] [] [] t82544 = true := by
  decide +kernel
def t82543 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t82543_ok : checkTreeNode 12 85 11 [1,2,0,0,7,6,5,9,0,8,4] [10] [] t82543 = true := by
  decide +kernel
def t82542 : CertTree := (.conflictDup 3 6 8 11)
theorem t82542_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,5,0,10,8,4] [] [] t82542 = true := by
  decide +kernel
def t82541 : CertTree := (.dual 9997 [(256,p 0x172d2816938b4984a4a3c718838c2),(513,p 0x172d2816938b4984a4a34618830c2)] [])
theorem t82541_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,5,10,0,8,4] [] [] t82541 = true := by
  decide +kernel
def t82540 : CertTree := (.conflictDup 1 3 9 11)
theorem t82540_ok : checkTreeNode 12 85 11 [1,2,10,9,7,6,5,0,0,8,4] [] [] t82540 = true := by
  decide +kernel
def t82539 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t82539_ok : checkTreeNode 12 85 11 [1,2,0,9,7,6,5,0,0,8,4] [10] [] t82539 = true := by
  decide +kernel
def t82538 : CertTree := (.conflictDup 5 8 8 11)
theorem t82538_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,5,10,9,8,4] [] [] t82538 = true := by
  decide +kernel
def t82537 : CertTree := (.conflictDup 4 7 8 11)
theorem t82537_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,5,0,9,8,4] [] [] t82537 = true := by
  decide +kernel
def t82536 : CertTree := (.conflictDup 1 3 9 11)
theorem t82536_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,5,0,9,8,4] [] [] t82536 = true := by
  decide +kernel
def t82535 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82535_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,5,0,9,8,4] [10] [] t82535 = true := by
  decide +kernel
def t82534 : CertTree := (.dual 10002 [(1667,p 0x1e394824418820c2)] [])
theorem t82534_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,5,9,10,8,4] [] [] t82534 = true := by
  decide +kernel
def t82533 : CertTree := (.advance 5 7 t119988)
theorem t82533_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,5,9,0,8,4] [] [] t82533 = true := by
  dsimp only [t82533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119988_ok]
  decide +kernel
def t82532 : CertTree := (.conflictDup 1 3 9 11)
theorem t82532_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,5,9,0,8,4] [] [] t82532 = true := by
  decide +kernel
def t82531 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t82531_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,5,9,0,8,4] [10] [] t82531 = true := by
  decide +kernel
def t82530 : CertTree := (.conflictDup 3 6 8 11)
theorem t82530_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,5,0,10,8,4] [] [] t82530 = true := by
  decide +kernel
def t82529 : CertTree := (.conflictDup 4 6 6 8)
theorem t82529_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,5,10,0,8,4] [] [] t82529 = true := by
  decide +kernel
def t82528 : CertTree := (.conflictDup 1 3 9 11)
theorem t82528_ok : checkTreeNode 12 85 11 [1,2,10,7,9,6,5,0,0,8,4] [] [] t82528 = true := by
  decide +kernel
def t82527 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t82527_ok : checkTreeNode 12 85 11 [1,2,0,7,9,6,5,0,0,8,4] [10] [] t82527 = true := by
  decide +kernel
def t82526 : CertTree := (.conflictDup 5 8 8 11)
theorem t82526_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,5,10,8,9,4] [] [] t82526 = true := by
  decide +kernel
def t82525 : CertTree := (.conflictDup 4 7 8 11)
theorem t82525_ok : checkTreeNode 12 85 11 [1,2,0,7,10,6,5,0,8,9,4] [] [] t82525 = true := by
  decide +kernel
def t82524 : CertTree := (.conflictDup 0 3 9 11)
theorem t82524_ok : checkTreeNode 12 85 11 [1,2,10,7,0,6,5,0,8,9,4] [] [] t82524 = true := by
  decide +kernel
def t82523 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t82523_ok : checkTreeNode 12 85 11 [1,2,0,7,0,6,5,0,8,9,4] [10] [] t82523 = true := by
  decide +kernel
def t46831 : CertTree := (.branch false t82583 [(2,t82584),(4,t82585),(8,t82586)])
theorem t46831_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,6,0,9,4] [] [] t46831 = true := by
  dsimp only [t46831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82583_ok,t82584_ok,t82585_ok,t82586_ok]
  decide +kernel
def t46830 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46830_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,6,9,0,4] [] [] t46830 = true := by
  decide +kernel
def t46829 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t46829_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,5,6,0,0,4] [] [] t46829 = true := by
  decide +kernel
def t46828 : CertTree := (.conflictDup 1 3 6 8)
theorem t46828_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,5,6,0,0,4] [] [] t46828 = true := by
  decide +kernel
def t46827 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46827_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,5,6,0,0,4] [9] [] t46827 = true := by
  decide +kernel
def t46826 : CertTree := (.dual 9999 [(333,p 0x992628f2c518828c2),(667,p 0x990628d2c518828c2),(333,p 0x78e628b1c318818c2)] [])
theorem t46826_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,6,9,8,4] [] [] t46826 = true := by
  decide +kernel
def t46825 : CertTree := (.branch false t82579 [(2,t82580),(3,t82581),(8,t82582)])
theorem t46825_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,5,6,0,8,4] [] [] t46825 = true := by
  dsimp only [t46825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82579_ok,t82580_ok,t82581_ok,t82582_ok]
  decide +kernel
def t46824 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t46824_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,5,6,0,8,4] [] [] t46824 = true := by
  decide +kernel
def t46823 : CertTree := (.conflictDup 0 3 9 11)
theorem t46823_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,5,6,0,8,4] [] [] t46823 = true := by
  decide +kernel
def t46822 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t46822_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,5,6,0,8,4] [9] [] t46822 = true := by
  decide +kernel
def t46821 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t46821_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,6,9,8,4] [] [] t46821 = true := by
  decide +kernel
def t46820 : CertTree := (.branch false t82575 [(2,t82576),(4,t82577),(8,t82578)])
theorem t46820_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,5,6,0,8,4] [] [] t46820 = true := by
  dsimp only [t46820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82575_ok,t82576_ok,t82577_ok,t82578_ok]
  decide +kernel
def t46819 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t46819_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,5,6,0,8,4] [] [] t46819 = true := by
  decide +kernel
def t46818 : CertTree := (.conflictDup 0 3 9 11)
theorem t46818_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,5,6,0,8,4] [] [] t46818 = true := by
  decide +kernel
def t46817 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t46817_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,5,6,0,8,4] [9] [] t46817 = true := by
  decide +kernel
def t46816 : CertTree := (.conflictDup 5 7 9 11)
theorem t46816_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,6,0,9,4] [] [] t46816 = true := by
  decide +kernel
def t46815 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46815_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,6,9,0,4] [] [] t46815 = true := by
  decide +kernel
def t46814 : CertTree := (.dual 10000 [(833,p 0x175cb4a0524e2c518828c2),(417,p 0x175cb4a0524e24418820c2),(1250,p 0x5294)] [])
theorem t46814_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,5,6,0,0,4] [] [] t46814 = true := by
  decide +kernel
def t46813 : CertTree := (.conflictDup 1 3 6 8)
theorem t46813_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,5,6,0,0,4] [] [] t46813 = true := by
  decide +kernel
def t46812 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46812_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,5,6,0,0,4] [9] [] t46812 = true := by
  decide +kernel
def t46811 : CertTree := (.dual 48 [(2,p 0x44f34518828c2),(1,p 0x3cd2c418820c2),(2,p 0x3cd24418820c2),(3,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t46811_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,5,9,7,8,4] [] [] t46811 = true := by
  decide +kernel
def t46810 : CertTree := (.conflictDup 4 6 8 10)
theorem t46810_ok : checkTreeNode 12 85 10 [1,2,0,0,9,6,5,0,7,8,4] [] [] t46810 = true := by
  decide +kernel
def t46809 : CertTree := (.branch false t82571 [(2,t82572),(4,t82573),(7,t82574)])
theorem t46809_ok : checkTreeNode 12 85 10 [1,2,0,9,0,6,5,0,7,8,4] [] [] t46809 = true := by
  dsimp only [t46809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82571_ok,t82572_ok,t82573_ok,t82574_ok]
  decide +kernel
def t46808 : CertTree := (.conflictDup 0 3 9 11)
theorem t46808_ok : checkTreeNode 12 85 10 [1,2,9,0,0,6,5,0,7,8,4] [] [] t46808 = true := by
  decide +kernel
def t46807 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f34518828c2),(1,p 0x5c941c420c3cd2c418820c2),(2,p 0x5c841c420c3cd24418820c2),(3,p 0x22420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t46807_ok : checkTreeNode 12 85 10 [1,2,0,0,0,6,5,0,7,8,4] [9] [] t46807 = true := by
  decide +kernel
def t46806 : CertTree := (.branch false t82567 [(2,t82568),(3,t82569),(7,t82570)])
theorem t46806_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,5,0,7,9,4] [] [] t46806 = true := by
  dsimp only [t46806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82567_ok,t82568_ok,t82569_ok,t82570_ok]
  decide +kernel
def t46805 : CertTree := (.conflictDup 4 6 6 8)
theorem t46805_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,5,9,7,0,4] [] [] t46805 = true := by
  decide +kernel
def t46804 : CertTree := (.branch false t82563 [(2,t82564),(7,t82565),(9,t82566)])
theorem t46804_ok : checkTreeNode 12 85 10 [1,2,0,9,8,6,5,0,7,0,4] [] [] t46804 = true := by
  dsimp only [t46804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82563_ok,t82564_ok,t82565_ok,t82566_ok]
  decide +kernel
def t46803 : CertTree := (.conflictDup 1 3 5 7)
theorem t46803_ok : checkTreeNode 12 85 10 [1,2,9,0,8,6,5,0,7,0,4] [] [] t46803 = true := by
  decide +kernel
def t46802 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46802_ok : checkTreeNode 12 85 10 [1,2,0,0,8,6,5,0,7,0,4] [9] [] t46802 = true := by
  decide +kernel
def t46801 : CertTree := (.branch false t82559 [(2,t82560),(4,t82561),(7,t82562)])
theorem t46801_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,5,0,7,9,4] [] [] t46801 = true := by
  dsimp only [t46801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82559_ok,t82560_ok,t82561_ok,t82562_ok]
  decide +kernel
def t46800 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46800_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,5,9,7,0,4] [] [] t46800 = true := by
  decide +kernel
def t46799 : CertTree := (.branch false t82555 [(2,t82556),(7,t82557),(9,t82558)])
theorem t46799_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,5,0,7,0,4] [] [] t46799 = true := by
  dsimp only [t46799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82555_ok,t82556_ok,t82557_ok,t82558_ok]
  decide +kernel
def t46798 : CertTree := (.conflictDup 1 3 5 7)
theorem t46798_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,5,0,7,0,4] [] [] t46798 = true := by
  decide +kernel
def t46797 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46797_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,5,0,7,0,4] [9] [] t46797 = true := by
  decide +kernel
def t46796 : CertTree := (.branch false t82551 [(2,t82552),(4,t82553),(8,t82554)])
theorem t46796_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,5,7,0,9,4] [] [] t46796 = true := by
  dsimp only [t46796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82551_ok,t82552_ok,t82553_ok,t82554_ok]
  decide +kernel
def t46795 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46795_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,5,7,9,0,4] [] [] t46795 = true := by
  decide +kernel
def t46794 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t46794_ok : checkTreeNode 12 85 10 [1,2,0,8,9,6,5,7,0,0,4] [] [] t46794 = true := by
  decide +kernel
def t46793 : CertTree := (.conflictDup 0 3 6 8)
theorem t46793_ok : checkTreeNode 12 85 10 [1,2,9,8,0,6,5,7,0,0,4] [] [] t46793 = true := by
  decide +kernel
def t46792 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46792_ok : checkTreeNode 12 85 10 [1,2,0,8,0,6,5,7,0,0,4] [9] [] t46792 = true := by
  decide +kernel
def t46791 : CertTree := (.branch false t82547 [(2,t82548),(3,t82549),(7,t82550)])
theorem t46791_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,5,0,9,8,4] [] [] t46791 = true := by
  dsimp only [t46791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82547_ok,t82548_ok,t82549_ok,t82550_ok]
  decide +kernel
def t46790 : CertTree := (.branch false t82543 [(2,t82544),(3,t82545),(8,t82546)])
theorem t46790_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,5,9,0,8,4] [] [] t46790 = true := by
  dsimp only [t46790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82543_ok,t82544_ok,t82545_ok,t82546_ok]
  decide +kernel
def t46789 : CertTree := (.branch false t82539 [(2,t82540),(7,t82541),(8,t82542)])
theorem t46789_ok : checkTreeNode 12 85 10 [1,2,0,9,7,6,5,0,0,8,4] [] [] t46789 = true := by
  dsimp only [t46789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82539_ok,t82540_ok,t82541_ok,t82542_ok]
  decide +kernel
def t46788 : CertTree := (.conflictDup 0 3 9 11)
theorem t46788_ok : checkTreeNode 12 85 10 [1,2,9,0,7,6,5,0,0,8,4] [] [] t46788 = true := by
  decide +kernel
def t46787 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t46787_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,5,0,0,8,4] [9] [] t46787 = true := by
  decide +kernel
def t46786 : CertTree := (.conflictDup 4 6 9 11)
theorem t46786_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,5,0,8,9,4] [] [] t46786 = true := by
  decide +kernel
def t46785 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t46785_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,5,9,8,0,4] [] [] t46785 = true := by
  decide +kernel
def t46784 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t46784_ok : checkTreeNode 12 85 10 [1,2,0,9,7,6,5,0,8,0,4] [] [] t46784 = true := by
  decide +kernel
def t46783 : CertTree := (.conflictDup 1 3 5 7)
theorem t46783_ok : checkTreeNode 12 85 10 [1,2,9,0,7,6,5,0,8,0,4] [] [] t46783 = true := by
  decide +kernel
def t46782 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t46782_ok : checkTreeNode 12 85 10 [1,2,0,0,7,6,5,0,8,0,4] [9] [] t46782 = true := by
  decide +kernel
def t46781 : CertTree := (.branch false t82535 [(2,t82536),(4,t82537),(7,t82538)])
theorem t46781_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,5,0,9,8,4] [] [] t46781 = true := by
  dsimp only [t46781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82535_ok,t82536_ok,t82537_ok,t82538_ok]
  decide +kernel
def t46780 : CertTree := (.branch false t82531 [(2,t82532),(4,t82533),(8,t82534)])
theorem t46780_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,5,9,0,8,4] [] [] t46780 = true := by
  dsimp only [t46780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82531_ok,t82532_ok,t82533_ok,t82534_ok]
  decide +kernel
def t46779 : CertTree := (.branch false t82527 [(2,t82528),(7,t82529),(8,t82530)])
theorem t46779_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,5,0,0,8,4] [] [] t46779 = true := by
  dsimp only [t46779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82527_ok,t82528_ok,t82529_ok,t82530_ok]
  decide +kernel
def t46778 : CertTree := (.conflictDup 0 3 9 11)
theorem t46778_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,5,0,0,8,4] [] [] t46778 = true := by
  decide +kernel
def t46777 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t46777_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,5,0,0,8,4] [9] [] t46777 = true := by
  decide +kernel
def t46776 : CertTree := (.branch false t82523 [(2,t82524),(4,t82525),(7,t82526)])
theorem t46776_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,5,0,8,9,4] [] [] t46776 = true := by
  dsimp only [t46776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t82523_ok,t82524_ok,t82525_ok,t82526_ok]
  decide +kernel
def t46775 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46775_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,5,9,8,0,4] [] [] t46775 = true := by
  decide +kernel
def t46774 : CertTree := (.dual 10005 [(333,p 0xb96a4972d071683094144a083c718838c2),(334,p 0xb96a4972d0714830941442083c718838c2)] [])
theorem t46774_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,5,0,8,0,4] [] [] t46774 = true := by
  decide +kernel
def t46773 : CertTree := (.conflictDup 1 3 5 7)
theorem t46773_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,5,0,8,0,4] [] [] t46773 = true := by
  decide +kernel
def t46772 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t46772_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,5,0,8,0,4] [9] [] t46772 = true := by
  decide +kernel
def t46771 : CertTree := (.conflictDup 6 8 9 11)
theorem t46771_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,5,8,0,9,4] [] [] t46771 = true := by
  decide +kernel
def t46770 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t46770_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,5,8,9,0,4] [] [] t46770 = true := by
  decide +kernel
def t46769 : CertTree := (.dual 9997 [(109,p 0x2eb96940b49c524c34518828c2),(656,p 0x2eb96940b49c4a4c34518828c2),(109,p 0x2eb96940b49c4a4c2c418820c2),(55,p 0x175cb4a04a4e2c418820c2),(109,p 0x175cb4a04a4e24418820c2),(164,p 0x5a941c318818c2)] [])
theorem t46769_ok : checkTreeNode 12 85 10 [1,2,0,7,9,6,5,8,0,0,4] [] [] t46769 = true := by
  decide +kernel
def t46768 : CertTree := (.conflictDup 0 4 5 8)
theorem t46768_ok : checkTreeNode 12 85 10 [1,2,9,7,0,6,5,8,0,0,4] [] [] t46768 = true := by
  decide +kernel
def t46767 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t46767_ok : checkTreeNode 12 85 10 [1,2,0,7,0,6,5,8,0,0,4] [9] [] t46767 = true := by
  decide +kernel
def t23798 : CertTree := (.conflictDup 5 7 9 11)
theorem t23798_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,6,0,8,4] [] [] t23798 = true := by
  decide +kernel
def t23797 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t23797_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,6,8,0,4] [] [] t23797 = true := by
  decide +kernel
def t23796 : CertTree := (.dual 10003 [(667,p 0x175cb4a05a4e25261292912c518828c2),(1333,p 0x2e992940b1c318818c2)] [])
theorem t23796_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,5,6,0,0,4] [] [] t23796 = true := by
  decide +kernel
def t23795 : CertTree := (.branch false t46827 [(2,t46828),(4,t46829),(8,t46830),(9,t46831)])
theorem t23795_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,5,6,0,0,4] [] [] t23795 = true := by
  dsimp only [t23795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46827_ok,t46828_ok,t46829_ok,t46830_ok,t46831_ok]
  decide +kernel
def t23794 : CertTree := (.conflictDup 0 3 6 8)
theorem t23794_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,5,6,0,0,4] [] [] t23794 = true := by
  decide +kernel
def t23793 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t23793_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,5,6,0,0,4] [8] [] t23793 = true := by
  decide +kernel
def t23792 : CertTree := (.branch false t46822 [(2,t46823),(3,t46824),(5,t46825),(8,t46826)])
theorem t23792_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,6,0,8,4] [] [] t23792 = true := by
  dsimp only [t23792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46822_ok,t46823_ok,t46824_ok,t46825_ok,t46826_ok]
  decide +kernel
def t23791 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t23791_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,6,8,0,4] [] [] t23791 = true := by
  decide +kernel
def t23790 : CertTree := (.dual 10003 [(667,p 0x175cb4a05a4e25261292912c518828c2),(1333,p 0x2e992940b1c318818c2)] [])
theorem t23790_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,5,6,0,0,4] [] [] t23790 = true := by
  decide +kernel
def t23789 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23789_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,5,6,0,0,4] [] [] t23789 = true := by
  decide +kernel
def t23788 : CertTree := (.conflictDup 0 3 6 8)
theorem t23788_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,5,6,0,0,4] [] [] t23788 = true := by
  decide +kernel
def t23787 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c990628f34518828c2),(1,p 0x2eb96940949c88e628d2c418820c2),(2,p 0x175cb4a088e628d24418820c2),(3,p 0x5cb4a478c628b1c318818c2),(1,p 0x16a5063182108)] [])
theorem t23787_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,5,6,0,0,4] [8] [] t23787 = true := by
  decide +kernel
def t23786 : CertTree := (.branch false t46817 [(2,t46818),(4,t46819),(5,t46820),(8,t46821)])
theorem t23786_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,6,0,8,4] [] [] t23786 = true := by
  dsimp only [t23786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46817_ok,t46818_ok,t46819_ok,t46820_ok,t46821_ok]
  decide +kernel
def t23785 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t23785_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,6,8,0,4] [] [] t23785 = true := by
  decide +kernel
def t23784 : CertTree := (.branch false t46812 [(2,t46813),(4,t46814),(8,t46815),(9,t46816)])
theorem t23784_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,5,6,0,0,4] [] [] t23784 = true := by
  dsimp only [t23784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46812_ok,t46813_ok,t46814_ok,t46815_ok,t46816_ok]
  decide +kernel
def t23783 : CertTree := (.dual 10 [(1,p 0x175cb4a05a4e4c8314398834518828c2)] [])
theorem t23783_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,5,6,0,0,4] [] [] t23783 = true := by
  decide +kernel
def t23782 : CertTree := (.conflictDup 0 3 6 8)
theorem t23782_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,5,6,0,0,4] [] [] t23782 = true := by
  decide +kernel
def t23781 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c9a2394834518828c2),(1,p 0x2eb96940949c89e31482c418820c2),(2,p 0x175cb4a089e314824418820c2),(3,p 0x5cb4a479a29481c318818c2),(1,p 0x2d4a1a294a)] [])
theorem t23781_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,5,6,0,0,4] [8] [] t23781 = true := by
  decide +kernel
def t23780 : CertTree := (.branch false t46807 [(2,t46808),(3,t46809),(4,t46810),(7,t46811)])
theorem t23780_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,5,0,7,8,4] [] [] t23780 = true := by
  dsimp only [t23780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46807_ok,t46808_ok,t46809_ok,t46810_ok,t46811_ok]
  decide +kernel
def t23779 : CertTree := (.dual 10000 [(171,p 0x172d4916a40b51c5a8c4cf34618830c2),(342,p 0x5cb5245a9044d24418820c2),(940,p 0x5cb5245a903cd24418820c2),(85,p 0x2e52923491c318818c2),(342,p 0xa528314a)] [])
theorem t23779_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,5,8,7,0,4] [] [] t23779 = true := by
  decide +kernel
def t23778 : CertTree := (.branch false t46802 [(2,t46803),(3,t46804),(7,t46805),(9,t46806)])
theorem t23778_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,5,0,7,0,4] [] [] t23778 = true := by
  dsimp only [t23778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46802_ok,t46803_ok,t46804_ok,t46805_ok,t46806_ok]
  decide +kernel
def t23777 : CertTree := (.branch false t46797 [(2,t46798),(4,t46799),(7,t46800),(9,t46801)])
theorem t23777_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,5,0,7,0,4] [] [] t23777 = true := by
  dsimp only [t23777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46797_ok,t46798_ok,t46799_ok,t46800_ok,t46801_ok]
  decide +kernel
def t23776 : CertTree := (.conflictDup 0 3 5 7)
theorem t23776_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,5,0,7,0,4] [] [] t23776 = true := by
  decide +kernel
def t23775 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f34518828c2),(1,p 0x2e5a925c941c420c3cd2c418820c2),(2,p 0x2e5a925c841c420c3cd24418820c2),(3,p 0x172d4922420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t23775_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,5,0,7,0,4] [8] [] t23775 = true := by
  decide +kernel
def t23774 : CertTree := (.conflictDup 6 8 9 11)
theorem t23774_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,5,7,0,8,4] [] [] t23774 = true := by
  decide +kernel
def t23773 : CertTree := (.dual 10000 [(171,p 0x172d4916a40b51c5a8c4cf34618830c2),(342,p 0x5cb5245a9044d24418820c2),(940,p 0x5cb5245a903cd24418820c2),(85,p 0x2e52923491c318818c2),(342,p 0xa528314a)] [])
theorem t23773_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,5,7,8,0,4] [] [] t23773 = true := by
  decide +kernel
def t23772 : CertTree := (.dual 10006 [(556,p 0x175cb4a05a4e292612929134618830c2),(1111,p 0x2ea92940b1c318818c2)] [])
theorem t23772_ok : checkTreeNode 12 85 9 [1,2,0,0,8,6,5,7,0,0,4] [] [] t23772 = true := by
  decide +kernel
def t23771 : CertTree := (.branch false t46792 [(2,t46793),(4,t46794),(8,t46795),(9,t46796)])
theorem t23771_ok : checkTreeNode 12 85 9 [1,2,0,8,0,6,5,7,0,0,4] [] [] t23771 = true := by
  dsimp only [t23771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46792_ok,t46793_ok,t46794_ok,t46795_ok,t46796_ok]
  decide +kernel
def t23770 : CertTree := (.conflictDup 0 3 5 7)
theorem t23770_ok : checkTreeNode 12 85 9 [1,2,8,0,0,6,5,7,0,0,4] [] [] t23770 = true := by
  decide +kernel
def t23769 : CertTree := (.dual 48 [(2,p 0x2eb96940b49c4a4c44f34518828c2),(1,p 0x175cb4a04a4e3cd2c418820c2),(2,p 0xbae5a503cd24418820c2),(3,p 0x2e5a5234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t23769_ok : checkTreeNode 12 85 9 [1,2,0,0,0,6,5,7,0,0,4] [8] [] t23769 = true := by
  decide +kernel
def t23768 : CertTree := (.branch false t46787 [(2,t46788),(3,t46789),(7,t46790),(8,t46791)])
theorem t23768_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,5,0,0,8,4] [] [] t23768 = true := by
  dsimp only [t23768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46787_ok,t46788_ok,t46789_ok,t46790_ok,t46791_ok]
  decide +kernel
def t23767 : CertTree := (.branch false t46782 [(2,t46783),(3,t46784),(7,t46785),(9,t46786)])
theorem t23767_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,5,0,8,0,4] [] [] t23767 = true := by
  dsimp only [t23767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46782_ok,t46783_ok,t46784_ok,t46785_ok,t46786_ok]
  decide +kernel
def t23766 : CertTree := (.conflictDup 4 6 6 8)
theorem t23766_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,5,8,0,0,4] [] [] t23766 = true := by
  decide +kernel
def t23765 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t23765_ok : checkTreeNode 12 85 9 [1,2,0,8,7,6,5,0,0,0,4] [] [] t23765 = true := by
  decide +kernel
def t23764 : CertTree := (.conflictDup 0 3 5 7)
theorem t23764_ok : checkTreeNode 12 85 9 [1,2,8,0,7,6,5,0,0,0,4] [] [] t23764 = true := by
  decide +kernel
def t23763 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t23763_ok : checkTreeNode 12 85 9 [1,2,0,0,7,6,5,0,0,0,4] [8] [] t23763 = true := by
  decide +kernel
def t23762 : CertTree := (.branch false t46777 [(2,t46778),(4,t46779),(7,t46780),(8,t46781)])
theorem t23762_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,5,0,0,8,4] [] [] t23762 = true := by
  dsimp only [t23762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46777_ok,t46778_ok,t46779_ok,t46780_ok,t46781_ok]
  decide +kernel
def t23761 : CertTree := (.branch false t46772 [(2,t46773),(4,t46774),(7,t46775),(9,t46776)])
theorem t23761_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,5,0,8,0,4] [] [] t23761 = true := by
  dsimp only [t23761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46772_ok,t46773_ok,t46774_ok,t46775_ok,t46776_ok]
  decide +kernel
def t23760 : CertTree := (.branch false t46767 [(2,t46768),(4,t46769),(8,t46770),(9,t46771)])
theorem t23760_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,5,8,0,0,4] [] [] t23760 = true := by
  dsimp only [t23760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46767_ok,t46768_ok,t46769_ok,t46770_ok,t46771_ok]
  decide +kernel
def t23759 : CertTree := (.dual 10005 [(222,p 0x175d72d0716830a4144a083c718838c2),(445,p 0x175d72d0714830941442083c718838c2),(1333,p 0x2a4a52)] [])
theorem t23759_ok : checkTreeNode 12 85 9 [1,2,0,7,8,6,5,0,0,0,4] [] [] t23759 = true := by
  decide +kernel
def t23758 : CertTree := (.conflictDup 0 3 5 7)
theorem t23758_ok : checkTreeNode 12 85 9 [1,2,8,7,0,6,5,0,0,0,4] [] [] t23758 = true := by
  decide +kernel
def t23757 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t23757_ok : checkTreeNode 12 85 9 [1,2,0,7,0,6,5,0,0,0,4] [8] [] t23757 = true := by
  decide +kernel
def t11364 : CertTree := (.conflictDup 6 8 9 11)
theorem t11364_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,6,0,7,4] [] [] t11364 = true := by
  decide +kernel
def t11363 : CertTree := (.dual 10000 [(227,p 0x2e5a922d4816a39344f34518828c2),(455,p 0x2e5a922d4816a39344d2c518828c2),(113,p 0x2e5a922d4816a39344d24418820c2),(455,p 0x2e5a922d4816a3933cd24418820c2)] [])
theorem t11363_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,6,7,0,4] [] [] t11363 = true := by
  decide +kernel
def t11362 : CertTree := (.branch false t23793 [(2,t23794),(3,t23795),(4,t23796),(8,t23797),(9,t23798)])
theorem t11362_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,5,6,0,0,4] [] [] t11362 = true := by
  dsimp only [t11362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23793_ok,t23794_ok,t23795_ok,t23796_ok,t23797_ok,t23798_ok]
  decide +kernel
def t11361 : CertTree := (.branch false t23787 [(2,t23788),(3,t23789),(5,t23790),(8,t23791),(9,t23792)])
theorem t11361_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,5,6,0,0,4] [] [] t11361 = true := by
  dsimp only [t11361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23787_ok,t23788_ok,t23789_ok,t23790_ok,t23791_ok,t23792_ok]
  decide +kernel
def t11360 : CertTree := (.branch false t23781 [(2,t23782),(4,t23783),(5,t23784),(8,t23785),(9,t23786)])
theorem t11360_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,5,6,0,0,4] [] [] t11360 = true := by
  dsimp only [t11360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23781_ok,t23782_ok,t23783_ok,t23784_ok,t23785_ok,t23786_ok]
  decide +kernel
def t11359 : CertTree := (.dual 9998 [(476,p 0x2eb96940b49c9a268a41852082902),(476,p 0x2eb96940a49c9a268a41852082902),(953,p 0x5c94a47962108),(476,p 0xb5286962108)] [])
theorem t11359_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,5,6,0,0,4] [] [] t11359 = true := by
  decide +kernel
def t11358 : CertTree := (.dual 48 [(2,p 0x5d72d2816939344f34518828c2),(1,p 0x5d72d281293913cd2c418820c2),(2,p 0x2eb9694113cd24418820c2),(3,p 0xb96948f34b1c318818c2),(1,p 0xb5286962108)] [])
theorem t11358_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,5,6,0,0,4] [7] [] t11358 = true := by
  decide +kernel
def t11357 : CertTree := (.conflictDup 5 7 9 11)
theorem t11357_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,5,0,0,7,4] [] [] t11357 = true := by
  decide +kernel
def t11356 : CertTree := (.branch false t23775 [(2,t23776),(3,t23777),(4,t23778),(7,t23779),(9,t23780)])
theorem t11356_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,5,0,7,0,4] [] [] t11356 = true := by
  dsimp only [t11356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23775_ok,t23776_ok,t23777_ok,t23778_ok,t23779_ok,t23780_ok]
  decide +kernel
def t11355 : CertTree := (.branch false t23769 [(2,t23770),(3,t23771),(4,t23772),(8,t23773),(9,t23774)])
theorem t11355_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,5,7,0,0,4] [] [] t11355 = true := by
  dsimp only [t11355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23769_ok,t23770_ok,t23771_ok,t23772_ok,t23773_ok,t23774_ok]
  decide +kernel
def t11354 : CertTree := (.branch false t23763 [(2,t23764),(3,t23765),(7,t23766),(8,t23767),(9,t23768)])
theorem t11354_ok : checkTreeNode 12 85 8 [1,2,0,0,7,6,5,0,0,0,4] [] [] t11354 = true := by
  dsimp only [t11354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23763_ok,t23764_ok,t23765_ok,t23766_ok,t23767_ok,t23768_ok]
  decide +kernel
def t11353 : CertTree := (.branch false t23757 [(2,t23758),(4,t23759),(7,t23760),(8,t23761),(9,t23762)])
theorem t11353_ok : checkTreeNode 12 85 8 [1,2,0,7,0,6,5,0,0,0,4] [] [] t11353 = true := by
  dsimp only [t11353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23757_ok,t23758_ok,t23759_ok,t23760_ok,t23761_ok,t23762_ok]
  decide +kernel
def t11352 : CertTree := (.dual 10001 [(1667,p 0x2eba64a0e21061e58841842082102),(1666,p 0x5d32108162108)] [])
theorem t11352_ok : checkTreeNode 12 85 8 [1,2,7,0,0,6,5,0,0,0,4] [] [] t11352 = true := by
  decide +kernel
def t11351 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f34518828c2),(1,p 0x5d75c941c420c3cd2c418820c2),(2,p 0x5d75c841c420c3cd24418820c2),(3,p 0x2eba2420e34b1c318818c2),(1,p 0x5a942108162108)] [])
theorem t11351_ok : checkTreeNode 12 85 8 [1,2,0,0,0,6,5,0,0,0,4] [7] [] t11351 = true := by
  decide +kernel
def t4577 : CertTree := (.branch false t11358 [(2,t11359),(3,t11360),(4,t11361),(5,t11362),(8,t11363),(9,t11364)])
theorem t4577_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,5,6,0,0,4] [] [] t4577 = true := by
  dsimp only [t4577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11358_ok,t11359_ok,t11360_ok,t11361_ok,t11362_ok,t11363_ok,t11364_ok]
  decide +kernel
def t4576 : CertTree := (.branch false t11351 [(2,t11352),(3,t11353),(4,t11354),(7,t11355),(8,t11356),(9,t11357)])
theorem t4576_ok : checkTreeNode 12 85 7 [1,2,0,0,0,6,5,0,0,0,4] [] [] t4576 = true := by
  dsimp only [t4576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11351_ok,t11352_ok,t11353_ok,t11354_ok,t11355_ok,t11356_ok,t11357_ok]
  decide +kernel
end Pure12L85
