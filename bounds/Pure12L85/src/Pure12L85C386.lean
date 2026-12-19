import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t198578 : CertTree := (.conflictDup 3 7 7 11)
theorem t198578_ok : checkTreeNode 12 85 14 [2,1,0,8,9,10,4,13,7,5,6] [] [] t198578 = true := by
  decide +kernel
def t198577 : CertTree := (.conflictDup 1 3 5 7)
theorem t198577_ok : checkTreeNode 12 85 14 [2,1,13,8,9,10,4,0,7,5,6] [] [] t198577 = true := by
  decide +kernel
def t198576 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198576_ok : checkTreeNode 12 85 14 [2,1,0,8,9,10,4,0,7,5,6] [13] [] t198576 = true := by
  decide +kernel
def t198575 : CertTree := (.conflictDup 3 5 6 8)
theorem t198575_ok : checkTreeNode 12 85 14 [2,1,0,10,7,8,4,13,9,5,6] [] [] t198575 = true := by
  decide +kernel
def t198574 : CertTree := (.conflictDup 1 3 8 10)
theorem t198574_ok : checkTreeNode 12 85 14 [2,1,13,10,7,8,4,0,9,5,6] [] [] t198574 = true := by
  decide +kernel
def t198573 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198573_ok : checkTreeNode 12 85 14 [2,1,0,10,7,8,4,0,9,5,6] [13] [] t198573 = true := by
  decide +kernel
def t198572 : CertTree := (.conflictDup 4 7 7 9)
theorem t198572_ok : checkTreeNode 12 85 14 [2,1,0,7,10,8,4,13,9,5,6] [] [] t198572 = true := by
  decide +kernel
def t198571 : CertTree := (.conflictDup 2 4 8 11)
theorem t198571_ok : checkTreeNode 12 85 14 [2,1,13,7,10,8,4,0,9,5,6] [] [] t198571 = true := by
  decide +kernel
def t198570 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t198570_ok : checkTreeNode 12 85 14 [2,1,0,7,10,8,4,0,9,5,6] [13] [] t198570 = true := by
  decide +kernel
def t179619 : CertTree := (.branch false t198576 [(2,t198577),(7,t198578)])
theorem t179619_ok : checkTreeNode 12 85 13 [2,1,0,8,9,10,4,0,7,5,6] [] [] t179619 = true := by
  dsimp only [t179619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198576_ok,t198577_ok,t198578_ok]
  decide +kernel
def t179618 : CertTree := (.conflictDup 3 5 6 8)
theorem t179618_ok : checkTreeNode 12 85 13 [2,1,0,9,7,10,4,12,8,5,6] [] [] t179618 = true := by
  decide +kernel
def t179617 : CertTree := (.conflictDup 1 3 8 10)
theorem t179617_ok : checkTreeNode 12 85 13 [2,1,12,9,7,10,4,0,8,5,6] [] [] t179617 = true := by
  decide +kernel
def t179616 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t179616_ok : checkTreeNode 12 85 13 [2,1,0,9,7,10,4,0,8,5,6] [12] [] t179616 = true := by
  decide +kernel
def t179615 : CertTree := (.branch false t198573 [(2,t198574),(7,t198575)])
theorem t179615_ok : checkTreeNode 12 85 13 [2,1,0,10,7,8,4,0,9,5,6] [] [] t179615 = true := by
  dsimp only [t179615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198573_ok,t198574_ok,t198575_ok]
  decide +kernel
def t179614 : CertTree := (.branch false t198570 [(2,t198571),(7,t198572)])
theorem t179614_ok : checkTreeNode 12 85 13 [2,1,0,7,10,8,4,0,9,5,6] [] [] t179614 = true := by
  dsimp only [t179614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198570_ok,t198571_ok,t198572_ok]
  decide +kernel
def t147243 : CertTree := (.advance 8 10 t179619)
theorem t147243_ok : checkTreeNode 12 85 12 [2,1,0,8,9,10,4,0,7,5,6] [] [] t147243 = true := by
  dsimp only [t147243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179619_ok]
  decide +kernel
def t147242 : CertTree := (.branch false t179616 [(2,t179617),(7,t179618)])
theorem t147242_ok : checkTreeNode 12 85 12 [2,1,0,9,7,10,4,0,8,5,6] [] [] t147242 = true := by
  dsimp only [t147242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179616_ok,t179617_ok,t179618_ok]
  decide +kernel
def t147241 : CertTree := (.advance 5 7 t179615)
theorem t147241_ok : checkTreeNode 12 85 12 [2,1,0,10,7,8,4,0,9,5,6] [] [] t147241 = true := by
  dsimp only [t147241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179615_ok]
  decide +kernel
def t147240 : CertTree := (.advance 5 7 t179614)
theorem t147240_ok : checkTreeNode 12 85 12 [2,1,0,7,10,8,4,0,9,5,6] [] [] t147240 = true := by
  dsimp only [t147240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179614_ok]
  decide +kernel
def t107695 : CertTree := (.conflictDup 4 6 7 9)
theorem t107695_ok : checkTreeNode 12 85 11 [2,1,0,0,8,9,4,10,7,5,6] [] [] t107695 = true := by
  decide +kernel
def t107694 : CertTree := (.conflictDup 3 5 8 11)
theorem t107694_ok : checkTreeNode 12 85 11 [2,1,0,10,8,9,4,0,7,5,6] [] [] t107694 = true := by
  decide +kernel
def t107693 : CertTree := (.conflictDup 1 3 9 11)
theorem t107693_ok : checkTreeNode 12 85 11 [2,1,10,0,8,9,4,0,7,5,6] [] [] t107693 = true := by
  decide +kernel
def t107692 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t107692_ok : checkTreeNode 12 85 11 [2,1,0,0,8,9,4,0,7,5,6] [10] [] t107692 = true := by
  decide +kernel
def t107691 : CertTree := (.conflictDup 3 5 7 9)
theorem t107691_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,4,10,7,5,6] [] [] t107691 = true := by
  decide +kernel
def t107690 : CertTree := (.conflictDup 4 6 8 11)
theorem t107690_ok : checkTreeNode 12 85 11 [2,1,0,9,8,10,4,0,7,5,6] [] [] t107690 = true := by
  decide +kernel
def t107689 : CertTree := (.conflictDup 1 3 9 11)
theorem t107689_ok : checkTreeNode 12 85 11 [2,1,10,9,8,0,4,0,7,5,6] [] [] t107689 = true := by
  decide +kernel
def t107688 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107688_ok : checkTreeNode 12 85 11 [2,1,0,9,8,0,4,0,7,5,6] [10] [] t107688 = true := by
  decide +kernel
def t107687 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t107687_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,4,10,7,5,6] [] [] t107687 = true := by
  decide +kernel
def t107686 : CertTree := (.conflictDup 3 5 8 11)
theorem t107686_ok : checkTreeNode 12 85 11 [2,1,0,8,10,9,4,0,7,5,6] [] [] t107686 = true := by
  decide +kernel
def t107685 : CertTree := (.conflictDup 1 3 9 11)
theorem t107685_ok : checkTreeNode 12 85 11 [2,1,10,8,0,9,4,0,7,5,6] [] [] t107685 = true := by
  decide +kernel
def t107684 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107684_ok : checkTreeNode 12 85 11 [2,1,0,8,0,9,4,0,7,5,6] [10] [] t107684 = true := by
  decide +kernel
def t107683 : CertTree := (.conflictDup 3 5 7 9)
theorem t107683_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,4,10,7,5,6] [] [] t107683 = true := by
  decide +kernel
def t107682 : CertTree := (.advance 9 11 t147243)
theorem t107682_ok : checkTreeNode 12 85 11 [2,1,0,8,9,10,4,0,7,5,6] [] [] t107682 = true := by
  dsimp only [t107682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147243_ok]
  decide +kernel
def t107681 : CertTree := (.conflictDup 1 3 9 11)
theorem t107681_ok : checkTreeNode 12 85 11 [2,1,10,8,9,0,4,0,7,5,6] [] [] t107681 = true := by
  decide +kernel
def t107680 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107680_ok : checkTreeNode 12 85 11 [2,1,0,8,9,0,4,0,7,5,6] [10] [] t107680 = true := by
  decide +kernel
def t107679 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t107679_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,4,10,8,5,6] [] [] t107679 = true := by
  decide +kernel
def t107678 : CertTree := (.advance 9 11 t147242)
theorem t107678_ok : checkTreeNode 12 85 11 [2,1,0,9,7,10,4,0,8,5,6] [] [] t107678 = true := by
  dsimp only [t107678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147242_ok]
  decide +kernel
def t107677 : CertTree := (.conflictDup 1 3 9 11)
theorem t107677_ok : checkTreeNode 12 85 11 [2,1,10,9,7,0,4,0,8,5,6] [] [] t107677 = true := by
  decide +kernel
def t107676 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107676_ok : checkTreeNode 12 85 11 [2,1,0,9,7,0,4,0,8,5,6] [10] [] t107676 = true := by
  decide +kernel
def t107675 : CertTree := (.conflictDup 6 8 8 10)
theorem t107675_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,4,10,9,5,6] [] [] t107675 = true := by
  decide +kernel
def t107674 : CertTree := (.advance 9 11 t147241)
theorem t107674_ok : checkTreeNode 12 85 11 [2,1,0,10,7,8,4,0,9,5,6] [] [] t107674 = true := by
  dsimp only [t107674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147241_ok]
  decide +kernel
def t107673 : CertTree := (.conflictDup 1 3 9 11)
theorem t107673_ok : checkTreeNode 12 85 11 [2,1,10,0,7,8,4,0,9,5,6] [] [] t107673 = true := by
  decide +kernel
def t107672 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t107672_ok : checkTreeNode 12 85 11 [2,1,0,0,7,8,4,0,9,5,6] [10] [] t107672 = true := by
  decide +kernel
def t107671 : CertTree := (.conflictDup 6 8 8 10)
theorem t107671_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,4,10,9,5,6] [] [] t107671 = true := by
  decide +kernel
def t107670 : CertTree := (.conflictDup 5 7 8 10)
theorem t107670_ok : checkTreeNode 12 85 11 [2,1,0,8,7,10,4,0,9,5,6] [] [] t107670 = true := by
  decide +kernel
def t107669 : CertTree := (.conflictDup 1 3 9 11)
theorem t107669_ok : checkTreeNode 12 85 11 [2,1,10,8,7,0,4,0,9,5,6] [] [] t107669 = true := by
  decide +kernel
def t107668 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107668_ok : checkTreeNode 12 85 11 [2,1,0,8,7,0,4,0,9,5,6] [10] [] t107668 = true := by
  decide +kernel
def t107667 : CertTree := (.conflictDup 3 5 8 10)
theorem t107667_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,4,0,10,5,6] [] [] t107667 = true := by
  decide +kernel
def t107666 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107666_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,4,10,0,5,6] [] [] t107666 = true := by
  decide +kernel
def t107665 : CertTree := (.conflictDup 1 3 9 11)
theorem t107665_ok : checkTreeNode 12 85 11 [2,1,10,8,7,9,4,0,0,5,6] [] [] t107665 = true := by
  decide +kernel
def t107664 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107664_ok : checkTreeNode 12 85 11 [2,1,0,8,7,9,4,0,0,5,6] [10] [] t107664 = true := by
  decide +kernel
def t107663 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t107663_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,4,10,8,5,6] [] [] t107663 = true := by
  decide +kernel
def t107662 : CertTree := (.conflictDup 4 6 8 11)
theorem t107662_ok : checkTreeNode 12 85 11 [2,1,0,7,9,10,4,0,8,5,6] [] [] t107662 = true := by
  decide +kernel
def t107661 : CertTree := (.conflictDup 1 3 9 11)
theorem t107661_ok : checkTreeNode 12 85 11 [2,1,10,7,9,0,4,0,8,5,6] [] [] t107661 = true := by
  decide +kernel
def t107660 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107660_ok : checkTreeNode 12 85 11 [2,1,0,7,9,0,4,0,8,5,6] [10] [] t107660 = true := by
  decide +kernel
def t107659 : CertTree := (.conflictDup 6 8 8 10)
theorem t107659_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,4,10,9,5,6] [] [] t107659 = true := by
  decide +kernel
def t107658 : CertTree := (.advance 9 11 t147240)
theorem t107658_ok : checkTreeNode 12 85 11 [2,1,0,7,10,8,4,0,9,5,6] [] [] t107658 = true := by
  dsimp only [t107658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147240_ok]
  decide +kernel
def t107657 : CertTree := (.conflictDup 1 3 9 11)
theorem t107657_ok : checkTreeNode 12 85 11 [2,1,10,7,0,8,4,0,9,5,6] [] [] t107657 = true := by
  decide +kernel
def t107656 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t107656_ok : checkTreeNode 12 85 11 [2,1,0,7,0,8,4,0,9,5,6] [10] [] t107656 = true := by
  decide +kernel
def t107655 : CertTree := (.conflictDup 4 7 8 11)
theorem t107655_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,4,0,10,5,6] [] [] t107655 = true := by
  decide +kernel
def t107654 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107654_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,4,10,0,5,6] [] [] t107654 = true := by
  decide +kernel
def t107653 : CertTree := (.conflictDup 1 3 9 11)
theorem t107653_ok : checkTreeNode 12 85 11 [2,1,10,7,9,8,4,0,0,5,6] [] [] t107653 = true := by
  decide +kernel
def t107652 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107652_ok : checkTreeNode 12 85 11 [2,1,0,7,9,8,4,0,0,5,6] [10] [] t107652 = true := by
  decide +kernel
def t107651 : CertTree := (.conflictDup 6 8 8 10)
theorem t107651_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,4,10,9,5,6] [] [] t107651 = true := by
  decide +kernel
def t107650 : CertTree := (.conflictDup 5 7 8 10)
theorem t107650_ok : checkTreeNode 12 85 11 [2,1,0,7,8,10,4,0,9,5,6] [] [] t107650 = true := by
  decide +kernel
def t107649 : CertTree := (.conflictDup 1 3 9 11)
theorem t107649_ok : checkTreeNode 12 85 11 [2,1,10,7,8,0,4,0,9,5,6] [] [] t107649 = true := by
  decide +kernel
def t107648 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t107648_ok : checkTreeNode 12 85 11 [2,1,0,7,8,0,4,0,9,5,6] [10] [] t107648 = true := by
  decide +kernel
def t107647 : CertTree := (.conflictDup 4 7 8 11)
theorem t107647_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,4,0,10,5,6] [] [] t107647 = true := by
  decide +kernel
def t107646 : CertTree := (.dual 9996 [(694,p 0x172d2816938b4984a4a34618830c2),(139,p 0x5cb4a04a4e34618830c2)] [])
theorem t107646_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,4,10,0,5,6] [] [] t107646 = true := by
  decide +kernel
def t107645 : CertTree := (.conflictDup 1 3 9 11)
theorem t107645_ok : checkTreeNode 12 85 11 [2,1,10,7,8,9,4,0,0,5,6] [] [] t107645 = true := by
  decide +kernel
def t107644 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t107644_ok : checkTreeNode 12 85 11 [2,1,0,7,8,9,4,0,0,5,6] [10] [] t107644 = true := by
  decide +kernel
def t69680 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69680_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,4,9,7,5,6] [] [] t69680 = true := by
  decide +kernel
def t69679 : CertTree := (.branch false t107692 [(2,t107693),(3,t107694),(7,t107695)])
theorem t69679_ok : checkTreeNode 12 85 10 [2,1,0,0,8,9,4,0,7,5,6] [] [] t69679 = true := by
  dsimp only [t69679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107692_ok,t107693_ok,t107694_ok,t107695_ok]
  decide +kernel
def t69678 : CertTree := (.branch false t107688 [(2,t107689),(5,t107690),(7,t107691)])
theorem t69678_ok : checkTreeNode 12 85 10 [2,1,0,9,8,0,4,0,7,5,6] [] [] t69678 = true := by
  dsimp only [t69678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107688_ok,t107689_ok,t107690_ok,t107691_ok]
  decide +kernel
def t69677 : CertTree := (.conflictDup 0 3 8 10)
theorem t69677_ok : checkTreeNode 12 85 10 [2,1,9,0,8,0,4,0,7,5,6] [] [] t69677 = true := by
  decide +kernel
def t69676 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69676_ok : checkTreeNode 12 85 10 [2,1,0,0,8,0,4,0,7,5,6] [9] [] t69676 = true := by
  decide +kernel
def t69675 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t69675_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,4,9,7,5,6] [] [] t69675 = true := by
  decide +kernel
def t69674 : CertTree := (.branch false t107684 [(2,t107685),(4,t107686),(7,t107687)])
theorem t69674_ok : checkTreeNode 12 85 10 [2,1,0,8,0,9,4,0,7,5,6] [] [] t69674 = true := by
  dsimp only [t69674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107684_ok,t107685_ok,t107686_ok,t107687_ok]
  decide +kernel
def t69673 : CertTree := (.branch false t107680 [(2,t107681),(5,t107682),(7,t107683)])
theorem t69673_ok : checkTreeNode 12 85 10 [2,1,0,8,9,0,4,0,7,5,6] [] [] t69673 = true := by
  dsimp only [t69673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107680_ok,t107681_ok,t107682_ok,t107683_ok]
  decide +kernel
def t69672 : CertTree := (.conflictDup 1 4 8 11)
theorem t69672_ok : checkTreeNode 12 85 10 [2,1,9,8,0,0,4,0,7,5,6] [] [] t69672 = true := by
  decide +kernel
def t69671 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69671_ok : checkTreeNode 12 85 10 [2,1,0,8,0,0,4,0,7,5,6] [9] [] t69671 = true := by
  decide +kernel
def t69670 : CertTree := (.conflictDup 6 8 8 10)
theorem t69670_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,4,9,8,5,6] [] [] t69670 = true := by
  decide +kernel
def t69669 : CertTree := (.conflictDup 5 7 8 10)
theorem t69669_ok : checkTreeNode 12 85 10 [2,1,0,0,7,9,4,0,8,5,6] [] [] t69669 = true := by
  decide +kernel
def t69668 : CertTree := (.branch false t107676 [(2,t107677),(5,t107678),(7,t107679)])
theorem t69668_ok : checkTreeNode 12 85 10 [2,1,0,9,7,0,4,0,8,5,6] [] [] t69668 = true := by
  dsimp only [t69668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107676_ok,t107677_ok,t107678_ok,t107679_ok]
  decide +kernel
def t69667 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t69667_ok : checkTreeNode 12 85 10 [2,1,9,0,7,0,4,0,8,5,6] [] [] t69667 = true := by
  decide +kernel
def t69666 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t69666_ok : checkTreeNode 12 85 10 [2,1,0,0,7,0,4,0,8,5,6] [9] [] t69666 = true := by
  decide +kernel
def t69665 : CertTree := (.branch false t107672 [(2,t107673),(3,t107674),(7,t107675)])
theorem t69665_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,4,0,9,5,6] [] [] t69665 = true := by
  dsimp only [t69665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107672_ok,t107673_ok,t107674_ok,t107675_ok]
  decide +kernel
def t69664 : CertTree := (.dual 33 [(2,p 0x5cb4a05a4e2d2612929134618830c2),(2,p 0xa92940b1c318818c2),(1,p 0x1294891c318818c2)] [])
theorem t69664_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,4,9,0,5,6] [] [] t69664 = true := by
  decide +kernel
def t69663 : CertTree := (.dual 10006 [(556,p 0x5d72d0716830a41442083c718838c2),(555,p 0xba2420e1c318818c2)] [])
theorem t69663_ok : checkTreeNode 12 85 10 [2,1,0,9,7,8,4,0,0,5,6] [] [] t69663 = true := by
  decide +kernel
def t69662 : CertTree := (.conflictDup 0 3 5 7)
theorem t69662_ok : checkTreeNode 12 85 10 [2,1,9,0,7,8,4,0,0,5,6] [] [] t69662 = true := by
  decide +kernel
def t69661 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t69661_ok : checkTreeNode 12 85 10 [2,1,0,0,7,8,4,0,0,5,6] [9] [] t69661 = true := by
  decide +kernel
def t69660 : CertTree := (.branch false t107668 [(2,t107669),(5,t107670),(7,t107671)])
theorem t69660_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,4,0,9,5,6] [] [] t69660 = true := by
  dsimp only [t69660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107668_ok,t107669_ok,t107670_ok,t107671_ok]
  decide +kernel
def t69659 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69659_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,4,9,0,5,6] [] [] t69659 = true := by
  decide +kernel
def t69658 : CertTree := (.branch false t107664 [(2,t107665),(7,t107666),(8,t107667)])
theorem t69658_ok : checkTreeNode 12 85 10 [2,1,0,8,7,9,4,0,0,5,6] [] [] t69658 = true := by
  dsimp only [t69658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107664_ok,t107665_ok,t107666_ok,t107667_ok]
  decide +kernel
def t69657 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t69657_ok : checkTreeNode 12 85 10 [2,1,9,8,7,0,4,0,0,5,6] [] [] t69657 = true := by
  decide +kernel
def t69656 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t69656_ok : checkTreeNode 12 85 10 [2,1,0,8,7,0,4,0,0,5,6] [9] [] t69656 = true := by
  decide +kernel
def t69655 : CertTree := (.conflictDup 6 8 8 10)
theorem t69655_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,4,9,8,5,6] [] [] t69655 = true := by
  decide +kernel
def t69654 : CertTree := (.conflictDup 5 7 8 10)
theorem t69654_ok : checkTreeNode 12 85 10 [2,1,0,7,0,9,4,0,8,5,6] [] [] t69654 = true := by
  decide +kernel
def t69653 : CertTree := (.branch false t107660 [(2,t107661),(5,t107662),(7,t107663)])
theorem t69653_ok : checkTreeNode 12 85 10 [2,1,0,7,9,0,4,0,8,5,6] [] [] t69653 = true := by
  dsimp only [t69653, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107660_ok,t107661_ok,t107662_ok,t107663_ok]
  decide +kernel
def t69652 : CertTree := (.conflictDup 0 4 8 11)
theorem t69652_ok : checkTreeNode 12 85 10 [2,1,9,7,0,0,4,0,8,5,6] [] [] t69652 = true := by
  decide +kernel
def t69651 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t69651_ok : checkTreeNode 12 85 10 [2,1,0,7,0,0,4,0,8,5,6] [9] [] t69651 = true := by
  decide +kernel
def t69650 : CertTree := (.branch false t107656 [(2,t107657),(4,t107658),(7,t107659)])
theorem t69650_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,4,0,9,5,6] [] [] t69650 = true := by
  dsimp only [t69650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107656_ok,t107657_ok,t107658_ok,t107659_ok]
  decide +kernel
def t69649 : CertTree := (.dual 9999 [(833,p 0x5cb4a0524e25262239482c518828c2),(417,p 0x2e525025271e294824418820c2)] [])
theorem t69649_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,4,9,0,5,6] [] [] t69649 = true := by
  decide +kernel
def t69648 : CertTree := (.branch false t107652 [(2,t107653),(7,t107654),(8,t107655)])
theorem t69648_ok : checkTreeNode 12 85 10 [2,1,0,7,9,8,4,0,0,5,6] [] [] t69648 = true := by
  dsimp only [t69648, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107652_ok,t107653_ok,t107654_ok,t107655_ok]
  decide +kernel
def t69647 : CertTree := (.conflictDup 0 3 5 7)
theorem t69647_ok : checkTreeNode 12 85 10 [2,1,9,7,0,8,4,0,0,5,6] [] [] t69647 = true := by
  decide +kernel
def t69646 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t69646_ok : checkTreeNode 12 85 10 [2,1,0,7,0,8,4,0,0,5,6] [9] [] t69646 = true := by
  decide +kernel
def t69645 : CertTree := (.branch false t107648 [(2,t107649),(5,t107650),(7,t107651)])
theorem t69645_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,4,0,9,5,6] [] [] t69645 = true := by
  dsimp only [t69645, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107648_ok,t107649_ok,t107650_ok,t107651_ok]
  decide +kernel
def t69644 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c8314398834518828c2)] [])
theorem t69644_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,4,9,0,5,6] [] [] t69644 = true := by
  decide +kernel
def t69643 : CertTree := (.branch false t107644 [(2,t107645),(7,t107646),(8,t107647)])
theorem t69643_ok : checkTreeNode 12 85 10 [2,1,0,7,8,9,4,0,0,5,6] [] [] t69643 = true := by
  dsimp only [t69643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107644_ok,t107645_ok,t107646_ok,t107647_ok]
  decide +kernel
def t69642 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t69642_ok : checkTreeNode 12 85 10 [2,1,9,7,8,0,4,0,0,5,6] [] [] t69642 = true := by
  decide +kernel
def t69641 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t69641_ok : checkTreeNode 12 85 10 [2,1,0,7,8,0,4,0,0,5,6] [9] [] t69641 = true := by
  decide +kernel
def t37323 : CertTree := (.conflictDup 6 8 8 10)
theorem t37323_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,8,7,5,6] [] [] t37323 = true := by
  decide +kernel
def t37322 : CertTree := (.conflictDup 5 7 8 10)
theorem t37322_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,4,0,7,5,6] [] [] t37322 = true := by
  decide +kernel
def t37321 : CertTree := (.branch false t69676 [(2,t69677),(3,t69678),(5,t69679),(7,t69680)])
theorem t37321_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,4,0,7,5,6] [] [] t37321 = true := by
  dsimp only [t37321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69676_ok,t69677_ok,t69678_ok,t69679_ok,t69680_ok]
  decide +kernel
def t37320 : CertTree := (.branch false t69671 [(2,t69672),(4,t69673),(5,t69674),(7,t69675)])
theorem t37320_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,4,0,7,5,6] [] [] t37320 = true := by
  dsimp only [t37320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69671_ok,t69672_ok,t69673_ok,t69674_ok,t69675_ok]
  decide +kernel
def t37319 : CertTree := (.conflictDup 0 3 9 11)
theorem t37319_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,4,0,7,5,6] [] [] t37319 = true := by
  decide +kernel
def t37318 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37318_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,0,7,5,6] [8] [] t37318 = true := by
  decide +kernel
def t37317 : CertTree := (.branch false t69666 [(2,t69667),(3,t69668),(5,t69669),(7,t69670)])
theorem t37317_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,4,0,8,5,6] [] [] t37317 = true := by
  dsimp only [t37317, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69666_ok,t69667_ok,t69668_ok,t69669_ok,t69670_ok]
  decide +kernel
def t37316 : CertTree := (.dual 9999 [(952,p 0xb96940b49c990628f2c518828c2),(477,p 0x94a478c62891c318818c2)] [])
theorem t37316_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,4,8,0,5,6] [] [] t37316 = true := by
  decide +kernel
def t37315 : CertTree := (.branch false t69661 [(2,t69662),(3,t69663),(7,t69664),(8,t69665)])
theorem t37315_ok : checkTreeNode 12 85 9 [2,1,0,0,7,8,4,0,0,5,6] [] [] t37315 = true := by
  dsimp only [t37315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69661_ok,t69662_ok,t69663_ok,t69664_ok,t69665_ok]
  decide +kernel
def t37314 : CertTree := (.branch false t69656 [(2,t69657),(5,t69658),(7,t69659),(8,t69660)])
theorem t37314_ok : checkTreeNode 12 85 9 [2,1,0,8,7,0,4,0,0,5,6] [] [] t37314 = true := by
  dsimp only [t37314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69656_ok,t69657_ok,t69658_ok,t69659_ok,t69660_ok]
  decide +kernel
def t37313 : CertTree := (.conflictDup 0 3 9 11)
theorem t37313_ok : checkTreeNode 12 85 9 [2,1,8,0,7,0,4,0,0,5,6] [] [] t37313 = true := by
  decide +kernel
def t37312 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t37312_ok : checkTreeNode 12 85 9 [2,1,0,0,7,0,4,0,0,5,6] [8] [] t37312 = true := by
  decide +kernel
def t37311 : CertTree := (.branch false t69651 [(2,t69652),(4,t69653),(5,t69654),(7,t69655)])
theorem t37311_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,4,0,8,5,6] [] [] t37311 = true := by
  dsimp only [t37311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69651_ok,t69652_ok,t69653_ok,t69654_ok,t69655_ok]
  decide +kernel
def t37310 : CertTree := (.dual 9999 [(833,p 0xb96940a49c9a239482c518828c2),(417,p 0xb94940949c89a314824418820c2)] [])
theorem t37310_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,4,8,0,5,6] [] [] t37310 = true := by
  decide +kernel
def t37309 : CertTree := (.branch false t69646 [(2,t69647),(4,t69648),(7,t69649),(8,t69650)])
theorem t37309_ok : checkTreeNode 12 85 9 [2,1,0,7,0,8,4,0,0,5,6] [] [] t37309 = true := by
  dsimp only [t37309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69646_ok,t69647_ok,t69648_ok,t69649_ok,t69650_ok]
  decide +kernel
def t37308 : CertTree := (.branch false t69641 [(2,t69642),(5,t69643),(7,t69644),(8,t69645)])
theorem t37308_ok : checkTreeNode 12 85 9 [2,1,0,7,8,0,4,0,0,5,6] [] [] t37308 = true := by
  dsimp only [t37308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69641_ok,t69642_ok,t69643_ok,t69644_ok,t69645_ok]
  decide +kernel
def t37307 : CertTree := (.conflictDup 0 3 9 11)
theorem t37307_ok : checkTreeNode 12 85 9 [2,1,8,7,0,0,4,0,0,5,6] [] [] t37307 = true := by
  decide +kernel
def t37306 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t37306_ok : checkTreeNode 12 85 9 [2,1,0,7,0,0,4,0,0,5,6] [8] [] t37306 = true := by
  decide +kernel
def t37305 : CertTree := (.conflictDup 6 8 9 11)
theorem t37305_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,8,6,5,7] [] [] t37305 = true := by
  decide +kernel
def t37304 : CertTree := (.conflictDup 5 7 9 11)
theorem t37304_ok : checkTreeNode 12 85 9 [2,1,0,0,0,8,4,0,6,5,7] [] [] t37304 = true := by
  decide +kernel
def t37303 : CertTree := (.dual 10000 [(267,p 0x5cb41c990628f2c518828c2),(533,p 0x5ca41c88e628f2c518828c2),(933,p 0x4c841c78e628b1c318818c2),(134,p 0x63182108)] [])
theorem t37303_ok : checkTreeNode 12 85 9 [2,1,0,0,8,0,4,0,6,5,7] [] [] t37303 = true := by
  decide +kernel
def t37302 : CertTree := (.dual 8 [(1,p 0x5ca41c89e39482c518820c2),(1,p 0x318c)] [])
theorem t37302_ok : checkTreeNode 12 85 9 [2,1,0,8,0,0,4,0,6,5,7] [] [] t37302 = true := by
  decide +kernel
def t37301 : CertTree := (.conflictDup 0 3 8 10)
theorem t37301_ok : checkTreeNode 12 85 9 [2,1,8,0,0,0,4,0,6,5,7] [] [] t37301 = true := by
  decide +kernel
def t37300 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t37300_ok : checkTreeNode 12 85 9 [2,1,0,0,0,0,4,0,6,5,7] [8] [] t37300 = true := by
  decide +kernel
def t18783 : CertTree := (.branch false t37318 [(2,t37319),(3,t37320),(4,t37321),(5,t37322),(7,t37323)])
theorem t18783_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,7,5,6] [] [] t18783 = true := by
  dsimp only [t18783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37318_ok,t37319_ok,t37320_ok,t37321_ok,t37322_ok,t37323_ok]
  decide +kernel
def t18782 : CertTree := (.conflictDup 6 8 9 11)
theorem t18782_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,7,0,5,6] [] [] t18782 = true := by
  decide +kernel
def t18781 : CertTree := (.conflictDup 5 7 9 11)
theorem t18781_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,4,0,0,5,6] [] [] t18781 = true := by
  decide +kernel
def t18780 : CertTree := (.branch false t37312 [(2,t37313),(3,t37314),(5,t37315),(7,t37316),(8,t37317)])
theorem t18780_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,4,0,0,5,6] [] [] t18780 = true := by
  dsimp only [t18780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37312_ok,t37313_ok,t37314_ok,t37315_ok,t37316_ok,t37317_ok]
  decide +kernel
def t18779 : CertTree := (.branch false t37306 [(2,t37307),(4,t37308),(5,t37309),(7,t37310),(8,t37311)])
theorem t18779_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,4,0,0,5,6] [] [] t18779 = true := by
  dsimp only [t18779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37306_ok,t37307_ok,t37308_ok,t37309_ok,t37310_ok,t37311_ok]
  decide +kernel
def t18778 : CertTree := (.dual 1 [(1,p 0x4c84206962108)] [])
theorem t18778_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,4,0,0,5,6] [] [] t18778 = true := by
  decide +kernel
def t18777 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t18777_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,0,5,6] [7] [] t18777 = true := by
  decide +kernel
def t18776 : CertTree := (.branch false t37300 [(2,t37301),(3,t37302),(4,t37303),(5,t37304),(7,t37305)])
theorem t18776_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,6,5,7] [] [] t18776 = true := by
  dsimp only [t18776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37300_ok,t37301_ok,t37302_ok,t37303_ok,t37304_ok,t37305_ok]
  decide +kernel
def t18775 : CertTree := (.conflictDup 6 8 8 10)
theorem t18775_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,7,6,5,0] [] [] t18775 = true := by
  decide +kernel
def t18774 : CertTree := (.conflictDup 5 7 8 10)
theorem t18774_ok : checkTreeNode 12 85 8 [2,1,0,0,0,7,4,0,6,5,0] [] [] t18774 = true := by
  decide +kernel
def t18773 : CertTree := (.dual 13 [(1,p 0x5cb5a85ad25cb41c990628f34518828c2),(1,p 0x5cb5a85ad244841c78c628b1c318818c2)] [])
theorem t18773_ok : checkTreeNode 12 85 8 [2,1,0,0,7,0,4,0,6,5,0] [] [] t18773 = true := by
  decide +kernel
def t18772 : CertTree := (.dual 10004 [(146,p 0x5cb5a85ad25cb41cba241483c718830c2),(631,p 0x5cb5a85ad25ca41c89e39482c518820c2),(485,p 0x5cb5a85ad25c841c89e314824418820c2),(49,p 0x5cb5a87962948),(48,p 0x5cb5a86962948),(49,p 0x5cb5a8318c),(4369,p 0x5ad6)] [])
theorem t18772_ok : checkTreeNode 12 85 8 [2,1,0,7,0,0,4,0,6,5,0] [] [] t18772 = true := by
  decide +kernel
def t18771 : CertTree := (.dual 48 [(2,p 0x5cb5a85ad25cb41c9a278c41852082902),(1,p 0x5cb5a85ad25c941c89e68a41842082102),(2,p 0x5cb5a85ad25c841c89e68841842082102),(3,p 0x5cb5a85ad244841c79a2908),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t18771_ok : checkTreeNode 12 85 8 [2,1,7,0,0,0,4,0,6,5,0] [] [] t18771 = true := by
  decide +kernel
def t18770 : CertTree := (.dual 48 [(2,p 0xb96b50b5a4b96839344f34518828c2),(1,p 0xb96b50b5a4b9283913cd2c418820c2),(2,p 0xb96b50b5a4b9083913cd24418820c2),(3,p 0xb96b50b5a4890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t18770_ok : checkTreeNode 12 85 8 [2,1,0,0,0,0,4,0,6,5,0] [7] [] t18770 = true := by
  decide +kernel
def t8739 : CertTree := (.branch false t18777 [(2,t18778),(3,t18779),(4,t18780),(5,t18781),(7,t18782),(8,t18783)])
theorem t8739_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,0,0,5,6] [] [] t8739 = true := by
  dsimp only [t8739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18777_ok,t18778_ok,t18779_ok,t18780_ok,t18781_ok,t18782_ok,t18783_ok]
  decide +kernel
def t8738 : CertTree := (.branch false t18770 [(2,t18771),(3,t18772),(4,t18773),(5,t18774),(7,t18775),(10,t18776)])
theorem t8738_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,0,6,5,0] [] [] t8738 = true := by
  dsimp only [t8738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18770_ok,t18771_ok,t18772_ok,t18773_ok,t18774_ok,t18775_ok,t18776_ok]
  decide +kernel
def t8737 : CertTree := (.dual 8 [(1,p 0xb96b5172d2814939144d2c418820c2),(1,p 0x172d6a1a59218c6)] [])
theorem t8737_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,6,0,5,0] [] [] t8737 = true := by
  decide +kernel
def t8736 : CertTree := (.dual 10004 [(259,p 0xb96b5175cb41c5a0c5513c718838c2),(65,p 0xb96b5175ca41c520c44f24418820c2),(809,p 0xb96b51754941c420c3cd24418820c2),(291,p 0x172d6a2a42103491c318818c2),(291,p 0xb5ac4a52)] [])
theorem t8736_ok : checkTreeNode 12 85 7 [2,1,0,0,0,6,4,0,0,5,0] [] [] t8736 = true := by
  decide +kernel
def t8735 : CertTree := (.dual 9999 [(833,p 0xb96b5175ca41c990628f2c518828c2),(834,p 0xb96b51744841c78c628b1c318818c2)] [])
theorem t8735_ok : checkTreeNode 12 85 7 [2,1,0,0,6,0,4,0,0,5,0] [] [] t8735 = true := by
  decide +kernel
def t8734 : CertTree := (.dual 8 [(1,p 0xb96b5175ca41c89e39482c518820c2),(1,p 0xb5ac318c),(3,p 0x5ad6)] [])
theorem t8734_ok : checkTreeNode 12 85 7 [2,1,0,6,0,0,4,0,0,5,0] [] [] t8734 = true := by
  decide +kernel
def t8733 : CertTree := (.dual 10000 [(64,p 0xb96b5175c941c89e68c41852082902),(1019,p 0xb96b5175c941c89e68a41842082102),(63,p 0xb96b5174c941c89e68a41842082102),(128,p 0xb96b5174c841c89e58841842082102),(382,p 0xb96b51744841c79a2908),(382,p 0x2e5ad44c842069a2108),(64,p 0x16b59321081a314a),(382,p 0x5ad621081a294a),(2739,p 0x5ad6)] [])
theorem t8733_ok : checkTreeNode 12 85 7 [2,1,6,0,0,0,4,0,0,5,0] [] [] t8733 = true := by
  decide +kernel
def t8732 : CertTree := (.dual 48 [(2,p 0x172d6a2eb96839344f34518828c2),(1,p 0x172d6a2eb9283913cd2c418820c2),(2,p 0x172d6a2eb9083913cd24418820c2),(3,p 0x172d6a2e890838f34b1c318818c2),(1,p 0xb96b5084206962108),(15,p 0x5ad6)] [])
theorem t8732_ok : checkTreeNode 12 85 7 [2,1,0,0,0,0,4,0,0,5,0] [6] [] t8732 = true := by
  decide +kernel
def t3287 : CertTree := (.dual 10000 [(833,p 0x175cb5245a9055144d2c518828c2),(417,p 0x175cb5245a9055144d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3287_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,4,5,0,0] [] [] t3287 = true := by
  decide +kernel
def t3286 : CertTree := (.dual 10000 [(833,p 0x175d72d2814939144d2c518828c2),(417,p 0x175d72d2814939144d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3286_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,5,4,0,0,0] [] [] t3286 = true := by
  decide +kernel
def t3285 : CertTree := (.dual 9999 [(435,p 0x175d72d282a49cc44d34618828c2),(869,p 0x175d72d282641cc44d24418820c2),(1739,p 0x2e5294)] [])
theorem t3285_ok : checkTreeNode 12 85 6 [2,1,0,0,0,5,0,4,0,0,0] [] [] t3285 = true := by
  decide +kernel
def t3284 : CertTree := (.dual 10000 [(833,p 0x175d72d282a890628d2c518828c2),(417,p 0x175d72d282a890628d24418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3284_ok : checkTreeNode 12 85 6 [2,1,0,0,5,0,0,4,0,0,0] [] [] t3284 = true := by
  decide +kernel
def t3283 : CertTree := (.dual 10000 [(833,p 0x175d72d282a8a231482c518828c2),(417,p 0x175d72d282a8a2314824418820c2),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3283_ok : checkTreeNode 12 85 6 [2,1,0,5,0,0,0,4,0,0,0] [] [] t3283 = true := by
  decide +kernel
def t3282 : CertTree := (.dual 10000 [(833,p 0x175d72d282a8a268a41852082902),(417,p 0x175d72d282a8a268841842082102),(1250,p 0x5ca528318c),(3750,p 0x5ad6)] [])
theorem t3282_ok : checkTreeNode 12 85 6 [2,1,5,0,0,0,0,4,0,0,0] [] [] t3282 = true := by
  decide +kernel
def t3281 : CertTree := (.dual 48 [(2,p 0x2ebae5a505d344f34518828c2),(1,p 0x2ebae5a504d13cd2c418820c2),(2,p 0x2ebae5a504513cd24418820c2),(3,p 0xbae5a5244f34b1c318818c2),(1,p 0x172d4a1e6962108),(15,p 0x5ad6)] [])
theorem t3281_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,0,4,0,0,0] [5] [] t3281 = true := by
  decide +kernel
def t3279 : CertTree := (.branch false t8732 [(2,t8733),(3,t8734),(4,t8735),(5,t8736),(7,t8737),(8,t8738),(10,t8739)])
theorem t3279_ok : checkTreeNode 12 85 6 [2,1,0,0,0,0,4,0,0,5,0] [] [] t3279 = true := by
  dsimp only [t3279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8732_ok,t8733_ok,t8734_ok,t8735_ok,t8736_ok,t8737_ok,t8738_ok,t8739_ok]
  decide +kernel
end Pure12L85
