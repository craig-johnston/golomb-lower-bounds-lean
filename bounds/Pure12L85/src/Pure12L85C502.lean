import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t188613 : CertTree := (.conflictDup 4 6 8 10)
theorem t188613_ok : checkTreeNode 12 85 14 [1,4,0,6,13,2,9,12,8,7,3] [] [] t188613 = true := by
  decide +kernel
def t188612 : CertTree := (.conflictDup 0 3 8 11)
theorem t188612_ok : checkTreeNode 12 85 14 [1,4,13,6,0,2,9,12,8,7,3] [] [] t188612 = true := by
  decide +kernel
def t188611 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188611_ok : checkTreeNode 12 85 14 [1,4,0,6,0,2,9,12,8,7,3] [13] [] t188611 = true := by
  decide +kernel
def t188610 : CertTree := (.conflictDup 4 7 8 11)
theorem t188610_ok : checkTreeNode 12 85 14 [1,4,0,6,12,2,9,8,13,7,3] [] [] t188610 = true := by
  decide +kernel
def t188609 : CertTree := (.conflictDup 1 3 6 8)
theorem t188609_ok : checkTreeNode 12 85 14 [1,4,13,6,12,2,9,8,0,7,3] [] [] t188609 = true := by
  decide +kernel
def t188608 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188608_ok : checkTreeNode 12 85 14 [1,4,0,6,12,2,9,8,0,7,3] [13] [] t188608 = true := by
  decide +kernel
def t188607 : CertTree := (.conflictDup 3 7 7 11)
theorem t188607_ok : checkTreeNode 12 85 14 [1,4,0,6,9,2,13,8,12,7,3] [] [] t188607 = true := by
  decide +kernel
def t188606 : CertTree := (.conflictDup 2 4 8 10)
theorem t188606_ok : checkTreeNode 12 85 14 [1,4,13,6,9,2,0,8,12,7,3] [] [] t188606 = true := by
  decide +kernel
def t188605 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t188605_ok : checkTreeNode 12 85 14 [1,4,0,6,9,2,0,8,12,7,3] [13] [] t188605 = true := by
  decide +kernel
def t188604 : CertTree := (.conflictDup 4 7 8 11)
theorem t188604_ok : checkTreeNode 12 85 14 [1,4,0,6,9,2,12,8,13,7,3] [] [] t188604 = true := by
  decide +kernel
def t188603 : CertTree := (.conflictDup 1 4 4 7)
theorem t188603_ok : checkTreeNode 12 85 14 [1,4,13,6,9,2,12,8,0,7,3] [] [] t188603 = true := by
  decide +kernel
def t188602 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t188602_ok : checkTreeNode 12 85 14 [1,4,0,6,9,2,12,8,0,7,3] [13] [] t188602 = true := by
  decide +kernel
def t188601 : CertTree := (.conflictDup 4 7 7 9)
theorem t188601_ok : checkTreeNode 12 85 14 [1,4,0,6,13,2,7,10,12,8,3] [] [] t188601 = true := by
  decide +kernel
def t188600 : CertTree := (.conflictDup 1 4 8 11)
theorem t188600_ok : checkTreeNode 12 85 14 [1,4,13,6,0,2,7,10,12,8,3] [] [] t188600 = true := by
  decide +kernel
def t188599 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t188599_ok : checkTreeNode 12 85 14 [1,4,0,6,0,2,7,10,12,8,3] [13] [] t188599 = true := by
  decide +kernel
def t161724 : CertTree := (.conflictDup 3 5 8 11)
theorem t161724_ok : checkTreeNode 12 85 13 [1,4,0,6,12,2,11,9,8,7,3] [] [] t161724 = true := by
  decide +kernel
def t161723 : CertTree := (.conflictDup 2 4 8 11)
theorem t161723_ok : checkTreeNode 12 85 13 [1,4,12,6,0,2,11,9,8,7,3] [] [] t161723 = true := by
  decide +kernel
def t161722 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t161722_ok : checkTreeNode 12 85 13 [1,4,0,6,0,2,11,9,8,7,3] [12] [] t161722 = true := by
  decide +kernel
def t161721 : CertTree := (.branch false t188611 [(2,t188612),(4,t188613)])
theorem t161721_ok : checkTreeNode 12 85 13 [1,4,0,6,0,2,9,12,8,7,3] [] [] t161721 = true := by
  dsimp only [t161721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188611_ok,t188612_ok,t188613_ok]
  decide +kernel
def t161720 : CertTree := (.conflictDup 3 5 8 11)
theorem t161720_ok : checkTreeNode 12 85 13 [1,4,0,6,12,2,9,0,8,7,3] [] [] t161720 = true := by
  decide +kernel
def t161719 : CertTree := (.conflictDup 2 4 8 11)
theorem t161719_ok : checkTreeNode 12 85 13 [1,4,12,6,0,2,9,0,8,7,3] [] [] t161719 = true := by
  decide +kernel
def t161718 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161718_ok : checkTreeNode 12 85 13 [1,4,0,6,0,2,9,0,8,7,3] [12] [] t161718 = true := by
  decide +kernel
def t161717 : CertTree := (.conflictDup 5 8 8 10)
theorem t161717_ok : checkTreeNode 12 85 13 [1,4,0,6,0,2,9,8,12,7,3] [] [] t161717 = true := by
  decide +kernel
def t161716 : CertTree := (.branch false t188608 [(2,t188609),(8,t188610)])
theorem t161716_ok : checkTreeNode 12 85 13 [1,4,0,6,12,2,9,8,0,7,3] [] [] t161716 = true := by
  dsimp only [t161716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188608_ok,t188609_ok,t188610_ok]
  decide +kernel
def t161715 : CertTree := (.conflictDup 0 3 6 8)
theorem t161715_ok : checkTreeNode 12 85 13 [1,4,12,6,0,2,9,8,0,7,3] [] [] t161715 = true := by
  decide +kernel
def t161714 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161714_ok : checkTreeNode 12 85 13 [1,4,0,6,0,2,9,8,0,7,3] [12] [] t161714 = true := by
  decide +kernel
def t161713 : CertTree := (.branch false t188605 [(2,t188606),(6,t188607)])
theorem t161713_ok : checkTreeNode 12 85 13 [1,4,0,6,9,2,0,8,12,7,3] [] [] t161713 = true := by
  dsimp only [t161713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188605_ok,t188606_ok,t188607_ok]
  decide +kernel
def t161712 : CertTree := (.branch false t188602 [(2,t188603),(8,t188604)])
theorem t161712_ok : checkTreeNode 12 85 13 [1,4,0,6,9,2,12,8,0,7,3] [] [] t161712 = true := by
  dsimp only [t161712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188602_ok,t188603_ok,t188604_ok]
  decide +kernel
def t161711 : CertTree := (.conflictDup 0 3 3 6)
theorem t161711_ok : checkTreeNode 12 85 13 [1,4,12,6,9,2,0,8,0,7,3] [] [] t161711 = true := by
  decide +kernel
def t161710 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t161710_ok : checkTreeNode 12 85 13 [1,4,0,6,9,2,0,8,0,7,3] [12] [] t161710 = true := by
  decide +kernel
def t161709 : CertTree := (.conflictDup 5 8 8 11)
theorem t161709_ok : checkTreeNode 12 85 13 [1,4,0,6,0,2,7,12,10,8,3] [] [] t161709 = true := by
  decide +kernel
def t161708 : CertTree := (.conflictDup 4 7 8 11)
theorem t161708_ok : checkTreeNode 12 85 13 [1,4,0,6,12,2,7,0,10,8,3] [] [] t161708 = true := by
  decide +kernel
def t161707 : CertTree := (.conflictDup 2 4 8 10)
theorem t161707_ok : checkTreeNode 12 85 13 [1,4,12,6,0,2,7,0,10,8,3] [] [] t161707 = true := by
  decide +kernel
def t161706 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t161706_ok : checkTreeNode 12 85 13 [1,4,0,6,0,2,7,0,10,8,3] [12] [] t161706 = true := by
  decide +kernel
def t161705 : CertTree := (.branch false t188599 [(2,t188600),(4,t188601)])
theorem t161705_ok : checkTreeNode 12 85 13 [1,4,0,6,0,2,7,10,12,8,3] [] [] t161705 = true := by
  dsimp only [t161705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t188599_ok,t188600_ok,t188601_ok]
  decide +kernel
def t161704 : CertTree := (.dual 13 [(1,p 0x172d2816938b4984a4a3c618830c2)] [])
theorem t161704_ok : checkTreeNode 12 85 13 [1,4,0,6,12,2,7,10,0,8,3] [] [] t161704 = true := by
  decide +kernel
def t161703 : CertTree := (.conflictDup 0 3 6 8)
theorem t161703_ok : checkTreeNode 12 85 13 [1,4,12,6,0,2,7,10,0,8,3] [] [] t161703 = true := by
  decide +kernel
def t161702 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t161702_ok : checkTreeNode 12 85 13 [1,4,0,6,0,2,7,10,0,8,3] [12] [] t161702 = true := by
  decide +kernel
def t123598 : CertTree := (.branch false t161722 [(2,t161723),(4,t161724)])
theorem t123598_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,11,9,8,7,3] [] [] t123598 = true := by
  dsimp only [t123598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161722_ok,t161723_ok,t161724_ok]
  decide +kernel
def t123597 : CertTree := (.conflictDup 3 5 7 9)
theorem t123597_ok : checkTreeNode 12 85 12 [1,4,0,6,11,2,0,9,8,7,3] [] [] t123597 = true := by
  decide +kernel
def t123596 : CertTree := (.conflictDup 1 3 8 10)
theorem t123596_ok : checkTreeNode 12 85 12 [1,4,11,6,0,2,0,9,8,7,3] [] [] t123596 = true := by
  decide +kernel
def t123595 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123595_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,0,9,8,7,3] [11] [] t123595 = true := by
  decide +kernel
def t123594 : CertTree := (.branch false t161718 [(2,t161719),(4,t161720),(7,t161721)])
theorem t123594_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,9,0,8,7,3] [] [] t123594 = true := by
  dsimp only [t123594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161718_ok,t161719_ok,t161720_ok,t161721_ok]
  decide +kernel
def t123593 : CertTree := (.conflictDup 6 8 8 11)
theorem t123593_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,11,8,9,7,3] [] [] t123593 = true := by
  decide +kernel
def t123592 : CertTree := (.conflictDup 3 6 8 11)
theorem t123592_ok : checkTreeNode 12 85 12 [1,4,0,6,11,2,0,8,9,7,3] [] [] t123592 = true := by
  decide +kernel
def t123591 : CertTree := (.conflictDup 0 3 8 10)
theorem t123591_ok : checkTreeNode 12 85 12 [1,4,11,6,0,2,0,8,9,7,3] [] [] t123591 = true := by
  decide +kernel
def t123590 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t123590_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,0,8,9,7,3] [11] [] t123590 = true := by
  decide +kernel
def t123589 : CertTree := (.branch false t161714 [(2,t161715),(4,t161716),(8,t161717)])
theorem t123589_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,9,8,0,7,3] [] [] t123589 = true := by
  dsimp only [t123589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161714_ok,t161715_ok,t161716_ok,t161717_ok]
  decide +kernel
def t123588 : CertTree := (.branch false t161710 [(2,t161711),(6,t161712),(8,t161713)])
theorem t123588_ok : checkTreeNode 12 85 12 [1,4,0,6,9,2,0,8,0,7,3] [] [] t123588 = true := by
  dsimp only [t123588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161710_ok,t161711_ok,t161712_ok,t161713_ok]
  decide +kernel
def t123587 : CertTree := (.conflictDup 6 8 8 11)
theorem t123587_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,8,11,7,9,3] [] [] t123587 = true := by
  decide +kernel
def t123586 : CertTree := (.conflictDup 3 6 8 11)
theorem t123586_ok : checkTreeNode 12 85 12 [1,4,0,6,11,2,8,0,7,9,3] [] [] t123586 = true := by
  decide +kernel
def t123585 : CertTree := (.conflictDup 0 3 8 10)
theorem t123585_ok : checkTreeNode 12 85 12 [1,4,11,6,0,2,8,0,7,9,3] [] [] t123585 = true := by
  decide +kernel
def t123584 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123584_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,8,0,7,9,3] [11] [] t123584 = true := by
  decide +kernel
def t123583 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t123583_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,8,7,11,9,3] [] [] t123583 = true := by
  decide +kernel
def t123582 : CertTree := (.conflictDup 3 5 5 8)
theorem t123582_ok : checkTreeNode 12 85 12 [1,4,0,6,11,2,8,7,0,9,3] [] [] t123582 = true := by
  decide +kernel
def t123581 : CertTree := (.conflictDup 1 3 6 8)
theorem t123581_ok : checkTreeNode 12 85 12 [1,4,11,6,0,2,8,7,0,9,3] [] [] t123581 = true := by
  decide +kernel
def t123580 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123580_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,8,7,0,9,3] [11] [] t123580 = true := by
  decide +kernel
def t123579 : CertTree := (.branch false t161706 [(2,t161707),(4,t161708),(7,t161709)])
theorem t123579_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,7,0,10,8,3] [] [] t123579 = true := by
  dsimp only [t123579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161706_ok,t161707_ok,t161708_ok,t161709_ok]
  decide +kernel
def t123578 : CertTree := (.branch false t161702 [(2,t161703),(4,t161704),(8,t161705)])
theorem t123578_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,7,10,0,8,3] [] [] t123578 = true := by
  dsimp only [t123578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t161702_ok,t161703_ok,t161704_ok,t161705_ok]
  decide +kernel
def t123577 : CertTree := (.conflictDup 6 8 8 10)
theorem t123577_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,7,11,8,10,3] [] [] t123577 = true := by
  decide +kernel
def t123576 : CertTree := (.conflictDup 4 6 9 11)
theorem t123576_ok : checkTreeNode 12 85 12 [1,4,0,6,11,2,7,0,8,10,3] [] [] t123576 = true := by
  decide +kernel
def t123575 : CertTree := (.conflictDup 1 4 8 11)
theorem t123575_ok : checkTreeNode 12 85 12 [1,4,11,6,0,2,7,0,8,10,3] [] [] t123575 = true := by
  decide +kernel
def t123574 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t123574_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,7,0,8,10,3] [11] [] t123574 = true := by
  decide +kernel
def t123573 : CertTree := (.dual 6 [(1,p 0x22314824418820c2)] [])
theorem t123573_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,7,8,11,10,3] [] [] t123573 = true := by
  decide +kernel
def t123572 : CertTree := (.conflictDup 4 6 9 11)
theorem t123572_ok : checkTreeNode 12 85 12 [1,4,0,6,11,2,7,8,0,10,3] [] [] t123572 = true := by
  decide +kernel
def t123571 : CertTree := (.conflictDup 1 3 6 8)
theorem t123571_ok : checkTreeNode 12 85 12 [1,4,11,6,0,2,7,8,0,10,3] [] [] t123571 = true := by
  decide +kernel
def t123570 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t123570_ok : checkTreeNode 12 85 12 [1,4,0,6,0,2,7,8,0,10,3] [11] [] t123570 = true := by
  decide +kernel
def t86545 : CertTree := (.branch false t123595 [(2,t123596),(4,t123597),(6,t123598)])
theorem t86545_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,0,9,8,7,3] [] [] t86545 = true := by
  dsimp only [t86545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123595_ok,t123596_ok,t123597_ok,t123598_ok]
  decide +kernel
def t86544 : CertTree := (.advance 5 7 t123594)
theorem t86544_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,9,0,8,7,3] [] [] t86544 = true := by
  dsimp only [t86544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123594_ok]
  decide +kernel
def t86543 : CertTree := (.branch false t123590 [(2,t123591),(4,t123592),(6,t123593)])
theorem t86543_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,0,8,9,7,3] [] [] t86543 = true := by
  dsimp only [t86543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123590_ok,t123591_ok,t123592_ok,t123593_ok]
  decide +kernel
def t86542 : CertTree := (.advance 5 7 t123589)
theorem t86542_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,9,8,0,7,3] [] [] t86542 = true := by
  dsimp only [t86542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123589_ok]
  decide +kernel
def t86541 : CertTree := (.advance 4 6 t123588)
theorem t86541_ok : checkTreeNode 12 85 11 [1,4,0,6,9,2,0,8,0,7,3] [] [] t86541 = true := by
  dsimp only [t86541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123588_ok]
  decide +kernel
def t86540 : CertTree := (.dual 10003 [(556,p 0x22414824418820c2),(1111,p 0x1e314824418820c2)] [])
theorem t86540_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,10,9,7,8,3] [] [] t86540 = true := by
  decide +kernel
def t86539 : CertTree := (.conflictDup 3 6 8 11)
theorem t86539_ok : checkTreeNode 12 85 11 [1,4,0,6,10,2,0,9,7,8,3] [] [] t86539 = true := by
  decide +kernel
def t86538 : CertTree := (.conflictDup 0 3 8 10)
theorem t86538_ok : checkTreeNode 12 85 11 [1,4,10,6,0,2,0,9,7,8,3] [] [] t86538 = true := by
  decide +kernel
def t86537 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86537_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,0,9,7,8,3] [10] [] t86537 = true := by
  decide +kernel
def t86536 : CertTree := (.conflictDup 5 7 9 11)
theorem t86536_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,10,8,7,9,3] [] [] t86536 = true := by
  decide +kernel
def t86535 : CertTree := (.conflictDup 4 6 9 11)
theorem t86535_ok : checkTreeNode 12 85 11 [1,4,0,6,10,2,0,8,7,9,3] [] [] t86535 = true := by
  decide +kernel
def t86534 : CertTree := (.conflictDup 2 4 8 10)
theorem t86534_ok : checkTreeNode 12 85 11 [1,4,10,6,0,2,0,8,7,9,3] [] [] t86534 = true := by
  decide +kernel
def t86533 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86533_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,0,8,7,9,3] [10] [] t86533 = true := by
  decide +kernel
def t86532 : CertTree := (.branch false t123584 [(2,t123585),(4,t123586),(7,t123587)])
theorem t86532_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,8,0,7,9,3] [] [] t86532 = true := by
  dsimp only [t86532, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123584_ok,t123585_ok,t123586_ok,t123587_ok]
  decide +kernel
def t86531 : CertTree := (.conflictDup 6 8 8 10)
theorem t86531_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,10,7,9,8,3] [] [] t86531 = true := by
  decide +kernel
def t86530 : CertTree := (.conflictDup 3 5 7 9)
theorem t86530_ok : checkTreeNode 12 85 11 [1,4,0,6,10,2,0,7,9,8,3] [] [] t86530 = true := by
  decide +kernel
def t86529 : CertTree := (.conflictDup 1 4 8 11)
theorem t86529_ok : checkTreeNode 12 85 11 [1,4,10,6,0,2,0,7,9,8,3] [] [] t86529 = true := by
  decide +kernel
def t86528 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86528_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,0,7,9,8,3] [10] [] t86528 = true := by
  decide +kernel
def t86527 : CertTree := (.conflictDup 5 7 9 11)
theorem t86527_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,10,7,8,9,3] [] [] t86527 = true := by
  decide +kernel
def t86526 : CertTree := (.conflictDup 4 6 9 11)
theorem t86526_ok : checkTreeNode 12 85 11 [1,4,0,6,10,2,0,7,8,9,3] [] [] t86526 = true := by
  decide +kernel
def t86525 : CertTree := (.conflictDup 1 4 8 11)
theorem t86525_ok : checkTreeNode 12 85 11 [1,4,10,6,0,2,0,7,8,9,3] [] [] t86525 = true := by
  decide +kernel
def t86524 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t86524_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,0,7,8,9,3] [10] [] t86524 = true := by
  decide +kernel
def t86523 : CertTree := (.branch false t123580 [(2,t123581),(4,t123582),(8,t123583)])
theorem t86523_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,8,7,0,9,3] [] [] t86523 = true := by
  dsimp only [t86523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123580_ok,t123581_ok,t123582_ok,t123583_ok]
  decide +kernel
def t86522 : CertTree := (.advance 9 11 t123579)
theorem t86522_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,7,0,10,8,3] [] [] t86522 = true := by
  dsimp only [t86522, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123579_ok]
  decide +kernel
def t86521 : CertTree := (.advance 9 11 t123578)
theorem t86521_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,7,10,0,8,3] [] [] t86521 = true := by
  dsimp only [t86521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123578_ok]
  decide +kernel
def t86520 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c2c418820c2),(4285,p 0x264210)] [])
theorem t86520_ok : checkTreeNode 12 85 11 [1,4,0,6,10,2,7,0,0,8,3] [] [] t86520 = true := by
  decide +kernel
def t86519 : CertTree := (.dual 4 [(1,p 0xba2420e21061a3148),(1,p 0x264210)] [])
theorem t86519_ok : checkTreeNode 12 85 11 [1,4,10,6,0,2,7,0,0,8,3] [] [] t86519 = true := by
  decide +kernel
def t86518 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t86518_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,7,0,0,8,3] [10] [] t86518 = true := by
  decide +kernel
def t86517 : CertTree := (.branch false t123574 [(2,t123575),(4,t123576),(7,t123577)])
theorem t86517_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,7,0,8,10,3] [] [] t86517 = true := by
  dsimp only [t86517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123574_ok,t123575_ok,t123576_ok,t123577_ok]
  decide +kernel
def t86516 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t86516_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,7,10,8,0,3] [] [] t86516 = true := by
  decide +kernel
def t86515 : CertTree := (.dual 10004 [(556,p 0xb96a4972d071683094144a083c718838c2),(277,p 0x2e5a924c841c420c24418820c2)] [])
theorem t86515_ok : checkTreeNode 12 85 11 [1,4,0,6,10,2,7,0,8,0,3] [] [] t86515 = true := by
  decide +kernel
def t86514 : CertTree := (.dual 5 [(1,p 0x172d4926420e21061e3148)] [])
theorem t86514_ok : checkTreeNode 12 85 11 [1,4,10,6,0,2,7,0,8,0,3] [] [] t86514 = true := by
  decide +kernel
def t86513 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t86513_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,7,0,8,0,3] [10] [] t86513 = true := by
  decide +kernel
def t86512 : CertTree := (.branch false t123570 [(2,t123571),(4,t123572),(8,t123573)])
theorem t86512_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,7,8,0,10,3] [] [] t86512 = true := by
  dsimp only [t86512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t123570_ok,t123571_ok,t123572_ok,t123573_ok]
  decide +kernel
def t86511 : CertTree := (.dual 10003 [(556,p 0x2e5a922d4822414824418820c2),(1111,p 0x2e5a922d481e314824418820c2)] [])
theorem t86511_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,7,8,10,0,3] [] [] t86511 = true := by
  decide +kernel
def t86510 : CertTree := (.dual 9997 [(833,p 0x5d72d281293894984a4a34618830c2),(2500,p 0x2a4a52)] [])
theorem t86510_ok : checkTreeNode 12 85 11 [1,4,0,6,10,2,7,8,0,0,3] [] [] t86510 = true := by
  decide +kernel
def t86509 : CertTree := (.conflictDup 0 3 6 8)
theorem t86509_ok : checkTreeNode 12 85 11 [1,4,10,6,0,2,7,8,0,0,3] [] [] t86509 = true := by
  decide +kernel
def t86508 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t86508_ok : checkTreeNode 12 85 11 [1,4,0,6,0,2,7,8,0,0,3] [10] [] t86508 = true := by
  decide +kernel
def t50682 : CertTree := (.advance 9 11 t86545)
theorem t50682_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,9,8,7,3] [] [] t50682 = true := by
  dsimp only [t50682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86545_ok]
  decide +kernel
def t50681 : CertTree := (.advance 9 11 t86544)
theorem t50681_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,9,0,8,7,3] [] [] t50681 = true := by
  dsimp only [t50681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86544_ok]
  decide +kernel
def t50680 : CertTree := (.conflictDup 3 5 8 10)
theorem t50680_ok : checkTreeNode 12 85 10 [1,4,0,6,9,2,0,0,8,7,3] [] [] t50680 = true := by
  decide +kernel
def t50679 : CertTree := (.conflictDup 2 4 8 10)
theorem t50679_ok : checkTreeNode 12 85 10 [1,4,9,6,0,2,0,0,8,7,3] [] [] t50679 = true := by
  decide +kernel
def t50678 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50678_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,0,8,7,3] [9] [] t50678 = true := by
  decide +kernel
def t50677 : CertTree := (.advance 9 11 t86543)
theorem t50677_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,8,9,7,3] [] [] t50677 = true := by
  dsimp only [t50677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86543_ok]
  decide +kernel
def t50676 : CertTree := (.advance 9 11 t86542)
theorem t50676_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,9,8,0,7,3] [] [] t50676 = true := by
  dsimp only [t50676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86542_ok]
  decide +kernel
def t50675 : CertTree := (.advance 9 11 t86541)
theorem t50675_ok : checkTreeNode 12 85 10 [1,4,0,6,9,2,0,8,0,7,3] [] [] t50675 = true := by
  dsimp only [t50675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86541_ok]
  decide +kernel
def t50674 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t50674_ok : checkTreeNode 12 85 10 [1,4,9,6,0,2,0,8,0,7,3] [] [] t50674 = true := by
  decide +kernel
def t50673 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50673_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,8,0,7,3] [9] [] t50673 = true := by
  decide +kernel
def t50672 : CertTree := (.branch false t86537 [(2,t86538),(4,t86539),(6,t86540)])
theorem t50672_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,9,7,8,3] [] [] t50672 = true := by
  dsimp only [t50672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86537_ok,t86538_ok,t86539_ok,t86540_ok]
  decide +kernel
def t50671 : CertTree := (.conflictDup 5 7 9 11)
theorem t50671_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,9,0,7,8,3] [] [] t50671 = true := by
  decide +kernel
def t50670 : CertTree := (.conflictDup 4 6 9 11)
theorem t50670_ok : checkTreeNode 12 85 10 [1,4,0,6,9,2,0,0,7,8,3] [] [] t50670 = true := by
  decide +kernel
def t50669 : CertTree := (.conflictDup 2 4 8 10)
theorem t50669_ok : checkTreeNode 12 85 10 [1,4,9,6,0,2,0,0,7,8,3] [] [] t50669 = true := by
  decide +kernel
def t50668 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t50668_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,0,7,8,3] [9] [] t50668 = true := by
  decide +kernel
def t50667 : CertTree := (.branch false t86533 [(2,t86534),(4,t86535),(6,t86536)])
theorem t50667_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,8,7,9,3] [] [] t50667 = true := by
  dsimp only [t50667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86533_ok,t86534_ok,t86535_ok,t86536_ok]
  decide +kernel
def t50666 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50666_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,9,8,7,0,3] [] [] t50666 = true := by
  decide +kernel
def t50665 : CertTree := (.conflictDup 3 5 7 9)
theorem t50665_ok : checkTreeNode 12 85 10 [1,4,0,6,9,2,0,8,7,0,3] [] [] t50665 = true := by
  decide +kernel
def t50664 : CertTree := (.conflictDup 2 4 7 9)
theorem t50664_ok : checkTreeNode 12 85 10 [1,4,9,6,0,2,0,8,7,0,3] [] [] t50664 = true := by
  decide +kernel
def t50663 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50663_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,8,7,0,3] [9] [] t50663 = true := by
  decide +kernel
def t50662 : CertTree := (.advance 5 7 t86532)
theorem t50662_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,8,0,7,9,3] [] [] t50662 = true := by
  dsimp only [t50662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86532_ok]
  decide +kernel
def t50661 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50661_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,8,9,7,0,3] [] [] t50661 = true := by
  decide +kernel
def t50660 : CertTree := (.dual 10004 [(455,p 0xb96a4972d071683094144a083c718838c2),(454,p 0x2e5a9254941c420c2c418820c2)] [])
theorem t50660_ok : checkTreeNode 12 85 10 [1,4,0,6,9,2,8,0,7,0,3] [] [] t50660 = true := by
  decide +kernel
def t50659 : CertTree := (.dual 10001 [(1667,p 0x172d4926420e21061e3148),(833,p 0x5cb5249908388418314a)] [])
theorem t50659_ok : checkTreeNode 12 85 10 [1,4,9,6,0,2,8,0,7,0,3] [] [] t50659 = true := by
  decide +kernel
def t50658 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t50658_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,8,0,7,0,3] [9] [] t50658 = true := by
  decide +kernel
def t50657 : CertTree := (.conflictDup 3 6 8 10)
theorem t50657_ok : checkTreeNode 12 85 10 [1,4,0,6,8,2,0,0,7,9,3] [] [] t50657 = true := by
  decide +kernel
def t50656 : CertTree := (.conflictDup 3 6 7 9)
theorem t50656_ok : checkTreeNode 12 85 10 [1,4,0,6,8,2,0,9,7,0,3] [] [] t50656 = true := by
  decide +kernel
def t50655 : CertTree := (.dual 10004 [(455,p 0xb96a4972d071683094144a083c718838c2),(454,p 0x2e5a9254941c420c2c418820c2)] [])
theorem t50655_ok : checkTreeNode 12 85 10 [1,4,0,6,8,2,9,0,7,0,3] [] [] t50655 = true := by
  decide +kernel
def t50654 : CertTree := (.conflictDup 0 3 3 5)
theorem t50654_ok : checkTreeNode 12 85 10 [1,4,9,6,8,2,0,0,7,0,3] [] [] t50654 = true := by
  decide +kernel
def t50653 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t50653_ok : checkTreeNode 12 85 10 [1,4,0,6,8,2,0,0,7,0,3] [9] [] t50653 = true := by
  decide +kernel
def t50652 : CertTree := (.branch false t86528 [(2,t86529),(4,t86530),(6,t86531)])
theorem t50652_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,7,9,8,3] [] [] t50652 = true := by
  dsimp only [t50652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86528_ok,t86529_ok,t86530_ok,t86531_ok]
  decide +kernel
def t50651 : CertTree := (.conflictDup 5 7 9 11)
theorem t50651_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,9,7,0,8,3] [] [] t50651 = true := by
  decide +kernel
def t50650 : CertTree := (.conflictDup 4 6 9 11)
theorem t50650_ok : checkTreeNode 12 85 10 [1,4,0,6,9,2,0,7,0,8,3] [] [] t50650 = true := by
  decide +kernel
def t50649 : CertTree := (.dual 8 [(1,p 0xb94941120e61a3148),(1,p 0xa92941120e61a3148)] [])
theorem t50649_ok : checkTreeNode 12 85 10 [1,4,9,6,0,2,0,7,0,8,3] [] [] t50649 = true := by
  decide +kernel
def t50648 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t50648_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,7,0,8,3] [9] [] t50648 = true := by
  decide +kernel
def t50647 : CertTree := (.branch false t86524 [(2,t86525),(4,t86526),(6,t86527)])
theorem t50647_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,7,8,9,3] [] [] t50647 = true := by
  dsimp only [t50647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86524_ok,t86525_ok,t86526_ok,t86527_ok]
  decide +kernel
def t50646 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50646_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,9,7,8,0,3] [] [] t50646 = true := by
  decide +kernel
def t50645 : CertTree := (.conflictDup 3 5 7 9)
theorem t50645_ok : checkTreeNode 12 85 10 [1,4,0,6,9,2,0,7,8,0,3] [] [] t50645 = true := by
  decide +kernel
def t50644 : CertTree := (.conflictDup 2 4 7 9)
theorem t50644_ok : checkTreeNode 12 85 10 [1,4,9,6,0,2,0,7,8,0,3] [] [] t50644 = true := by
  decide +kernel
def t50643 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t50643_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,0,7,8,0,3] [9] [] t50643 = true := by
  decide +kernel
def t50642 : CertTree := (.advance 5 7 t86523)
theorem t50642_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,8,7,0,9,3] [] [] t50642 = true := by
  dsimp only [t50642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86523_ok]
  decide +kernel
def t50641 : CertTree := (.dual 6 [(1,p 0x2e5a922d481e394824418820c2)] [])
theorem t50641_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,8,7,9,0,3] [] [] t50641 = true := by
  decide +kernel
def t50640 : CertTree := (.conflictDup 3 5 6 8)
theorem t50640_ok : checkTreeNode 12 85 10 [1,4,0,6,9,2,8,7,0,0,3] [] [] t50640 = true := by
  decide +kernel
def t50639 : CertTree := (.conflictDup 2 4 6 8)
theorem t50639_ok : checkTreeNode 12 85 10 [1,4,9,6,0,2,8,7,0,0,3] [] [] t50639 = true := by
  decide +kernel
def t50638 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t50638_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,8,7,0,0,3] [9] [] t50638 = true := by
  decide +kernel
def t50637 : CertTree := (.branch false t86518 [(2,t86519),(4,t86520),(7,t86521),(8,t86522)])
theorem t50637_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,7,0,0,8,3] [] [] t50637 = true := by
  dsimp only [t50637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86518_ok,t86519_ok,t86520_ok,t86521_ok,t86522_ok]
  decide +kernel
def t50636 : CertTree := (.branch false t86513 [(2,t86514),(4,t86515),(7,t86516),(9,t86517)])
theorem t50636_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,7,0,8,0,3] [] [] t50636 = true := by
  dsimp only [t50636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86513_ok,t86514_ok,t86515_ok,t86516_ok,t86517_ok]
  decide +kernel
def t50635 : CertTree := (.branch false t86508 [(2,t86509),(4,t86510),(8,t86511),(9,t86512)])
theorem t50635_ok : checkTreeNode 12 85 10 [1,4,0,6,0,2,7,8,0,0,3] [] [] t50635 = true := by
  dsimp only [t50635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t86508_ok,t86509_ok,t86510_ok,t86511_ok,t86512_ok]
  decide +kernel
def t50634 : CertTree := (.dual 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] [])
theorem t50634_ok : checkTreeNode 12 85 10 [1,4,6,0,0,2,0,8,7,9,3] [] [] t50634 = true := by
  decide +kernel
def t50633 : CertTree := (.conflictDup 0 3 5 7)
theorem t50633_ok : checkTreeNode 12 85 10 [1,4,6,0,0,2,9,8,7,0,3] [] [] t50633 = true := by
  decide +kernel
def t50632 : CertTree := (.conflictDup 0 3 4 6)
theorem t50632_ok : checkTreeNode 12 85 10 [1,4,6,0,9,2,0,8,7,0,3] [] [] t50632 = true := by
  decide +kernel
def t50631 : CertTree := (.conflictDup 2 4 7 9)
theorem t50631_ok : checkTreeNode 12 85 10 [1,4,6,9,0,2,0,8,7,0,3] [] [] t50631 = true := by
  decide +kernel
def t50630 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t50630_ok : checkTreeNode 12 85 10 [1,4,6,0,0,2,0,8,7,0,3] [9] [] t50630 = true := by
  decide +kernel
def t50629 : CertTree := (.dual 10002 [(1429,p 0x1120e61e68841842082102),(1428,p 0xf1ce61a2108)] [])
theorem t50629_ok : checkTreeNode 12 85 10 [1,4,6,0,0,2,0,7,8,9,3] [] [] t50629 = true := by
  decide +kernel
def t50628 : CertTree := (.conflictDup 0 3 5 7)
theorem t50628_ok : checkTreeNode 12 85 10 [1,4,6,0,0,2,9,7,8,0,3] [] [] t50628 = true := by
  decide +kernel
def t50627 : CertTree := (.conflictDup 0 3 4 6)
theorem t50627_ok : checkTreeNode 12 85 10 [1,4,6,0,9,2,0,7,8,0,3] [] [] t50627 = true := by
  decide +kernel
def t50626 : CertTree := (.conflictDup 2 4 7 9)
theorem t50626_ok : checkTreeNode 12 85 10 [1,4,6,9,0,2,0,7,8,0,3] [] [] t50626 = true := by
  decide +kernel
def t50625 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t50625_ok : checkTreeNode 12 85 10 [1,4,6,0,0,2,0,7,8,0,3] [9] [] t50625 = true := by
  decide +kernel
def t26447 : CertTree := (.branch false t50678 [(2,t50679),(4,t50680),(6,t50681),(7,t50682)])
theorem t26447_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,0,0,8,7,3] [] [] t26447 = true := by
  dsimp only [t26447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50678_ok,t50679_ok,t50680_ok,t50681_ok,t50682_ok]
  decide +kernel
def t26446 : CertTree := (.branch false t50673 [(2,t50674),(4,t50675),(6,t50676),(8,t50677)])
theorem t26446_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,0,8,0,7,3] [] [] t26446 = true := by
  dsimp only [t26446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50673_ok,t50674_ok,t50675_ok,t50676_ok,t50677_ok]
  decide +kernel
def t26445 : CertTree := (.conflictDup 5 7 9 11)
theorem t26445_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,8,0,0,7,3] [] [] t26445 = true := by
  decide +kernel
def t26444 : CertTree := (.conflictDup 4 6 9 11)
theorem t26444_ok : checkTreeNode 12 85 9 [1,4,0,6,8,2,0,0,0,7,3] [] [] t26444 = true := by
  decide +kernel
def t26443 : CertTree := (.dual 5 [(1,p 0x1755120e61e3148)] [])
theorem t26443_ok : checkTreeNode 12 85 9 [1,4,8,6,0,2,0,0,0,7,3] [] [] t26443 = true := by
  decide +kernel
def t26442 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t26442_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,0,0,0,7,3] [8] [] t26442 = true := by
  decide +kernel
def t26441 : CertTree := (.branch false t50668 [(2,t50669),(4,t50670),(6,t50671),(7,t50672)])
theorem t26441_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,0,0,7,8,3] [] [] t26441 = true := by
  dsimp only [t26441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50668_ok,t50669_ok,t50670_ok,t50671_ok,t50672_ok]
  decide +kernel
def t26440 : CertTree := (.branch false t50663 [(2,t50664),(4,t50665),(6,t50666),(9,t50667)])
theorem t26440_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,0,8,7,0,3] [] [] t26440 = true := by
  dsimp only [t26440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50663_ok,t50664_ok,t50665_ok,t50666_ok,t50667_ok]
  decide +kernel
def t26439 : CertTree := (.branch false t50658 [(2,t50659),(4,t50660),(7,t50661),(9,t50662)])
theorem t26439_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,8,0,7,0,3] [] [] t26439 = true := by
  dsimp only [t26439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50658_ok,t50659_ok,t50660_ok,t50661_ok,t50662_ok]
  decide +kernel
def t26438 : CertTree := (.branch false t50653 [(2,t50654),(6,t50655),(7,t50656),(9,t50657)])
theorem t26438_ok : checkTreeNode 12 85 9 [1,4,0,6,8,2,0,0,7,0,3] [] [] t26438 = true := by
  dsimp only [t26438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50653_ok,t50654_ok,t50655_ok,t50656_ok,t50657_ok]
  decide +kernel
def t26437 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26437_ok : checkTreeNode 12 85 9 [1,4,8,6,0,2,0,0,7,0,3] [] [] t26437 = true := by
  decide +kernel
def t26436 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t26436_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,0,0,7,0,3] [8] [] t26436 = true := by
  decide +kernel
def t26435 : CertTree := (.branch false t50648 [(2,t50649),(4,t50650),(6,t50651),(8,t50652)])
theorem t26435_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,0,7,0,8,3] [] [] t26435 = true := by
  dsimp only [t26435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50648_ok,t50649_ok,t50650_ok,t50651_ok,t50652_ok]
  decide +kernel
def t26434 : CertTree := (.branch false t50643 [(2,t50644),(4,t50645),(6,t50646),(9,t50647)])
theorem t26434_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,0,7,8,0,3] [] [] t26434 = true := by
  dsimp only [t26434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50643_ok,t50644_ok,t50645_ok,t50646_ok,t50647_ok]
  decide +kernel
def t26433 : CertTree := (.branch false t50638 [(2,t50639),(4,t50640),(8,t50641),(9,t50642)])
theorem t26433_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,8,7,0,0,3] [] [] t26433 = true := by
  dsimp only [t26433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50638_ok,t50639_ok,t50640_ok,t50641_ok,t50642_ok]
  decide +kernel
def t26432 : CertTree := (.dual 9998 [(500,p 0x175cb4a0b94730939441c834618830c2),(333,p 0x175cb4a0992730839439c834618830c2),(1334,p 0x2a4a52)] [])
theorem t26432_ok : checkTreeNode 12 85 9 [1,4,0,6,8,2,0,7,0,0,3] [] [] t26432 = true := by
  decide +kernel
def t26431 : CertTree := (.dual 4 [(1,p 0x2eb92941120e61a3148)] [])
theorem t26431_ok : checkTreeNode 12 85 9 [1,4,8,6,0,2,0,7,0,0,3] [] [] t26431 = true := by
  decide +kernel
def t26430 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t26430_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,0,7,0,0,3] [8] [] t26430 = true := by
  decide +kernel
def t26429 : CertTree := (.advance 5 7 t50637)
theorem t26429_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,7,0,0,8,3] [] [] t26429 = true := by
  dsimp only [t26429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50637_ok]
  decide +kernel
def t26428 : CertTree := (.advance 5 7 t50636)
theorem t26428_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,7,0,8,0,3] [] [] t26428 = true := by
  dsimp only [t26428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50636_ok]
  decide +kernel
def t26427 : CertTree := (.advance 5 7 t50635)
theorem t26427_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,7,8,0,0,3] [] [] t26427 = true := by
  dsimp only [t26427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50635_ok]
  decide +kernel
def t26426 : CertTree := (.dual 9998 [(294,p 0x175d72d0714830a41442083c618830c2),(294,p 0xbaeb9483894184a0a34618830c2),(294,p 0x2eba6420e1c318818c2),(294,p 0xbae4a101c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t26426_ok : checkTreeNode 12 85 9 [1,4,0,6,8,2,7,0,0,0,3] [] [] t26426 = true := by
  decide +kernel
def t26425 : CertTree := (.dual 4998 [(144,p 0x175d72d0716831120a41051872883942),(529,p 0x2eba2420e21061a2948),(96,p 0x175d121071a2948),(529,p 0x5d344841c294a)] [])
theorem t26425_ok : checkTreeNode 12 85 9 [1,4,8,6,0,2,7,0,0,0,3] [] [] t26425 = true := by
  decide +kernel
def t26424 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t26424_ok : checkTreeNode 12 85 9 [1,4,0,6,0,2,7,0,0,0,3] [8] [] t26424 = true := by
  decide +kernel
def t26423 : CertTree := (.conflictDup 0 3 9 11)
theorem t26423_ok : checkTreeNode 12 85 9 [1,4,6,0,0,2,0,0,7,8,3] [] [] t26423 = true := by
  decide +kernel
def t26422 : CertTree := (.branch false t50630 [(3,t50631),(4,t50632),(6,t50633),(9,t50634)])
theorem t26422_ok : checkTreeNode 12 85 9 [1,4,6,0,0,2,0,8,7,0,3] [] [] t26422 = true := by
  dsimp only [t26422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50630_ok,t50631_ok,t50632_ok,t50633_ok,t50634_ok]
  decide +kernel
def t26421 : CertTree := (.conflictDup 1 3 5 7)
theorem t26421_ok : checkTreeNode 12 85 9 [1,4,6,0,0,2,8,0,7,0,3] [] [] t26421 = true := by
  decide +kernel
def t26420 : CertTree := (.conflictDup 1 3 4 6)
theorem t26420_ok : checkTreeNode 12 85 9 [1,4,6,0,8,2,0,0,7,0,3] [] [] t26420 = true := by
  decide +kernel
def t26419 : CertTree := (.dual 9 [(1,p 0x5cb524aa649cc3c62902946),(1,p 0x2e5a924cf1ce61a2948)] [])
theorem t26419_ok : checkTreeNode 12 85 9 [1,4,6,8,0,2,0,0,7,0,3] [] [] t26419 = true := by
  decide +kernel
def t26418 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e62278c41852082902),(1,p 0x2e5a925d320e61e68a41842082102),(2,p 0x2e5a925d120e61e68841842082102),(3,p 0x2e5a924511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t26418_ok : checkTreeNode 12 85 9 [1,4,6,0,0,2,0,0,7,0,3] [8] [] t26418 = true := by
  decide +kernel
def t26417 : CertTree := (.conflictDup 0 3 9 11)
theorem t26417_ok : checkTreeNode 12 85 9 [1,4,6,0,0,2,0,7,0,8,3] [] [] t26417 = true := by
  decide +kernel
def t26416 : CertTree := (.branch false t50625 [(3,t50626),(4,t50627),(6,t50628),(9,t50629)])
theorem t26416_ok : checkTreeNode 12 85 9 [1,4,6,0,0,2,0,7,8,0,3] [] [] t26416 = true := by
  dsimp only [t26416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t50625_ok,t50626_ok,t50627_ok,t50628_ok,t50629_ok]
  decide +kernel
def t26415 : CertTree := (.conflictDup 1 3 5 7)
theorem t26415_ok : checkTreeNode 12 85 9 [1,4,6,0,0,2,8,7,0,0,3] [] [] t26415 = true := by
  decide +kernel
def t26414 : CertTree := (.conflictDup 1 3 4 6)
theorem t26414_ok : checkTreeNode 12 85 9 [1,4,6,0,8,2,0,7,0,0,3] [] [] t26414 = true := by
  decide +kernel
def t26413 : CertTree := (.dual 10002 [(238,p 0x175cb4a099273111ca40c51862883142),(1191,p 0x2eb96941120e61e3148),(476,p 0xba64a50448398314a)] [])
theorem t26413_ok : checkTreeNode 12 85 9 [1,4,6,8,0,2,0,7,0,0,3] [] [] t26413 = true := by
  decide +kernel
def t26412 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t26412_ok : checkTreeNode 12 85 9 [1,4,6,0,0,2,0,7,0,0,3] [8] [] t26412 = true := by
  decide +kernel
def t13100 : CertTree := (.branch false t26442 [(2,t26443),(4,t26444),(6,t26445),(7,t26446),(8,t26447)])
theorem t13100_ok : checkTreeNode 12 85 8 [1,4,0,6,0,2,0,0,0,7,3] [] [] t13100 = true := by
  dsimp only [t13100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26442_ok,t26443_ok,t26444_ok,t26445_ok,t26446_ok,t26447_ok]
  decide +kernel
def t13099 : CertTree := (.branch false t26436 [(2,t26437),(4,t26438),(6,t26439),(7,t26440),(9,t26441)])
theorem t13099_ok : checkTreeNode 12 85 8 [1,4,0,6,0,2,0,0,7,0,3] [] [] t13099 = true := by
  dsimp only [t13099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26436_ok,t26437_ok,t26438_ok,t26439_ok,t26440_ok,t26441_ok]
  decide +kernel
def t13098 : CertTree := (.branch false t26430 [(2,t26431),(4,t26432),(6,t26433),(8,t26434),(9,t26435)])
theorem t13098_ok : checkTreeNode 12 85 8 [1,4,0,6,0,2,0,7,0,0,3] [] [] t13098 = true := by
  dsimp only [t13098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26430_ok,t26431_ok,t26432_ok,t26433_ok,t26434_ok,t26435_ok]
  decide +kernel
def t13097 : CertTree := (.branch false t26424 [(2,t26425),(4,t26426),(7,t26427),(8,t26428),(9,t26429)])
theorem t13097_ok : checkTreeNode 12 85 8 [1,4,0,6,0,2,7,0,0,0,3] [] [] t13097 = true := by
  dsimp only [t13097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26424_ok,t26425_ok,t26426_ok,t26427_ok,t26428_ok,t26429_ok]
  decide +kernel
def t13096 : CertTree := (.dual 9999 [(833,p 0x2ebae992730839441c834618830c2),(834,p 0xba689e39cc),(833,p 0xba64210),(1667,p 0x2a4a52)] [])
theorem t13096_ok : checkTreeNode 12 85 8 [1,4,0,6,7,2,0,0,0,0,3] [] [] t13096 = true := by
  decide +kernel
def t13095 : CertTree := (.dual 10003 [(167,p 0x2ebae99273111ca40c51862883142),(500,p 0xbaeba641cc3c62902946),(333,p 0x5d75d120e61e3148),(333,p 0x5d74d120e61a2948),(500,p 0x5d74511ce61a2948),(334,p 0x174d1447398314a)] [])
theorem t13095_ok : checkTreeNode 12 85 8 [1,4,7,6,0,2,0,0,0,0,3] [] [] t13095 = true := by
  decide +kernel
def t13094 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t13094_ok : checkTreeNode 12 85 8 [1,4,0,6,0,2,0,0,0,0,3] [7] [] t13094 = true := by
  decide +kernel
def t13093 : CertTree := (.conflictDup 1 3 9 11)
theorem t13093_ok : checkTreeNode 12 85 8 [1,4,6,0,0,2,0,0,0,7,3] [] [] t13093 = true := by
  decide +kernel
def t13092 : CertTree := (.branch false t26418 [(3,t26419),(4,t26420),(6,t26421),(7,t26422),(9,t26423)])
theorem t13092_ok : checkTreeNode 12 85 8 [1,4,6,0,0,2,0,0,7,0,3] [] [] t13092 = true := by
  dsimp only [t13092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26418_ok,t26419_ok,t26420_ok,t26421_ok,t26422_ok,t26423_ok]
  decide +kernel
def t13091 : CertTree := (.branch false t26412 [(3,t26413),(4,t26414),(6,t26415),(8,t26416),(9,t26417)])
theorem t13091_ok : checkTreeNode 12 85 8 [1,4,6,0,0,2,0,7,0,0,3] [] [] t13091 = true := by
  dsimp only [t13091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26412_ok,t26413_ok,t26414_ok,t26415_ok,t26416_ok,t26417_ok]
  decide +kernel
def t13090 : CertTree := (.dual 9996 [(169,p 0x2ebae5a0e2d062688e41872083902),(170,p 0x2eba6420e21061e48841842082102),(1017,p 0x2eaa6420e21061a48841842082102),(169,p 0xbaa99083884186922106),(2034,p 0x5d321081a2108)] [])
theorem t13090_ok : checkTreeNode 12 85 8 [1,4,6,0,0,2,7,0,0,0,3] [] [] t13090 = true := by
  decide +kernel
def t13089 : CertTree := (.dual 9998 [(714,p 0x2ebae992730839478e41862083102),(2857,p 0x2e9a239ce)] [])
theorem t13089_ok : checkTreeNode 12 85 8 [1,4,6,0,7,2,0,0,0,0,3] [] [] t13089 = true := by
  decide +kernel
def t13088 : CertTree := (.dual 10003 [(167,p 0x2ebae99273111ca40c51862883142),(500,p 0xbaeba641cc3c62902946),(333,p 0x5d75d120e61e3148),(333,p 0x5d74d120e61a2948),(500,p 0x5d74511ce61a2948),(334,p 0x174d1447398314a)] [])
theorem t13088_ok : checkTreeNode 12 85 8 [1,4,6,7,0,2,0,0,0,0,3] [] [] t13088 = true := by
  decide +kernel
def t13087 : CertTree := (.dual 48 [(2,p 0x5d75d724e62278c41852082902),(1,p 0x5d75d320e61e68a41842082102),(2,p 0x5d75d120e61e68841842082102),(3,p 0x5d74511ce61a2908),(1,p 0x16a5111ce7162108)] [])
theorem t13087_ok : checkTreeNode 12 85 8 [1,4,6,0,0,2,0,0,0,0,3] [7] [] t13087 = true := by
  decide +kernel
def t5777 : CertTree := (.branch false t13094 [(2,t13095),(4,t13096),(6,t13097),(7,t13098),(8,t13099),(9,t13100)])
theorem t5777_ok : checkTreeNode 12 85 7 [1,4,0,6,0,2,0,0,0,0,3] [] [] t5777 = true := by
  dsimp only [t5777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13094_ok,t13095_ok,t13096_ok,t13097_ok,t13098_ok,t13099_ok,t13100_ok]
  decide +kernel
def t5776 : CertTree := (.branch false t13087 [(3,t13088),(4,t13089),(6,t13090),(7,t13091),(8,t13092),(9,t13093)])
theorem t5776_ok : checkTreeNode 12 85 7 [1,4,6,0,0,2,0,0,0,0,3] [] [] t5776 = true := by
  dsimp only [t5776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13087_ok,t13088_ok,t13089_ok,t13090_ok,t13091_ok,t13092_ok,t13093_ok]
  decide +kernel
end Pure12L85
