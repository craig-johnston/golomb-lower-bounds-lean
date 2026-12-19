import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201624 : CertTree := (.conflictDup 4 7 7 10)
theorem t201624_ok : checkTreeNode 12 85 15 [1,2,0,4,8,9,10,14,7,6,5] [] [] t201624 = true := by
  decide +kernel
def t201623 : CertTree := (.conflictDup 2 4 8 11)
theorem t201623_ok : checkTreeNode 12 85 15 [1,2,14,4,8,9,10,0,7,6,5] [] [] t201623 = true := by
  decide +kernel
def t201622 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t201622_ok : checkTreeNode 12 85 15 [1,2,0,4,8,9,10,0,7,6,5] [14] [] t201622 = true := by
  decide +kernel
def t186573 : CertTree := (.branch false t201622 [(2,t201623),(7,t201624)])
theorem t186573_ok : checkTreeNode 12 85 14 [1,2,0,4,8,9,10,0,7,6,5] [] [] t186573 = true := by
  dsimp only [t186573, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201622_ok,t201623_ok,t201624_ok]
  decide +kernel
def t186572 : CertTree := (.conflictDup 6 8 8 11)
theorem t186572_ok : checkTreeNode 12 85 14 [1,2,0,4,8,10,7,13,9,6,5] [] [] t186572 = true := by
  decide +kernel
def t186571 : CertTree := (.conflictDup 0 4 8 11)
theorem t186571_ok : checkTreeNode 12 85 14 [1,2,13,4,8,10,7,0,9,6,5] [] [] t186571 = true := by
  decide +kernel
def t186570 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t186570_ok : checkTreeNode 12 85 14 [1,2,0,4,8,10,7,0,9,6,5] [13] [] t186570 = true := by
  decide +kernel
def t157730 : CertTree := (.conflictDup 5 7 7 10)
theorem t157730_ok : checkTreeNode 12 85 13 [1,2,0,4,10,9,12,8,7,6,5] [] [] t157730 = true := by
  decide +kernel
def t157729 : CertTree := (.conflictDup 1 4 8 11)
theorem t157729_ok : checkTreeNode 12 85 13 [1,2,12,4,10,9,0,8,7,6,5] [] [] t157729 = true := by
  decide +kernel
def t157728 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157728_ok : checkTreeNode 12 85 13 [1,2,0,4,10,9,0,8,7,6,5] [12] [] t157728 = true := by
  decide +kernel
def t157727 : CertTree := (.conflictDup 4 6 7 9)
theorem t157727_ok : checkTreeNode 12 85 13 [1,2,0,4,10,9,8,12,7,6,5] [] [] t157727 = true := by
  decide +kernel
def t157726 : CertTree := (.conflictDup 1 4 8 11)
theorem t157726_ok : checkTreeNode 12 85 13 [1,2,12,4,10,9,8,0,7,6,5] [] [] t157726 = true := by
  decide +kernel
def t157725 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157725_ok : checkTreeNode 12 85 13 [1,2,0,4,10,9,8,0,7,6,5] [12] [] t157725 = true := by
  decide +kernel
def t157724 : CertTree := (.advance 8 10 t186573)
theorem t157724_ok : checkTreeNode 12 85 13 [1,2,0,4,8,9,10,0,7,6,5] [] [] t157724 = true := by
  dsimp only [t157724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186573_ok]
  decide +kernel
def t157723 : CertTree := (.conflictDup 3 6 8 11)
theorem t157723_ok : checkTreeNode 12 85 13 [1,2,0,4,10,9,8,7,12,6,5] [] [] t157723 = true := by
  decide +kernel
def t157722 : CertTree := (.conflictDup 0 3 6 8)
theorem t157722_ok : checkTreeNode 12 85 13 [1,2,12,4,10,9,8,7,0,6,5] [] [] t157722 = true := by
  decide +kernel
def t157721 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157721_ok : checkTreeNode 12 85 13 [1,2,0,4,10,9,8,7,0,6,5] [12] [] t157721 = true := by
  decide +kernel
def t157720 : CertTree := (.conflictDup 4 6 8 11)
theorem t157720_ok : checkTreeNode 12 85 13 [1,2,0,4,12,8,10,7,9,6,5] [] [] t157720 = true := by
  decide +kernel
def t157719 : CertTree := (.conflictDup 0 3 8 10)
theorem t157719_ok : checkTreeNode 12 85 13 [1,2,12,4,0,8,10,7,9,6,5] [] [] t157719 = true := by
  decide +kernel
def t157718 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157718_ok : checkTreeNode 12 85 13 [1,2,0,4,0,8,10,7,9,6,5] [12] [] t157718 = true := by
  decide +kernel
def t157717 : CertTree := (.conflictDup 4 6 8 10)
theorem t157717_ok : checkTreeNode 12 85 13 [1,2,0,4,10,8,9,7,12,6,5] [] [] t157717 = true := by
  decide +kernel
def t157716 : CertTree := (.conflictDup 2 4 6 8)
theorem t157716_ok : checkTreeNode 12 85 13 [1,2,12,4,10,8,9,7,0,6,5] [] [] t157716 = true := by
  decide +kernel
def t157715 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157715_ok : checkTreeNode 12 85 13 [1,2,0,4,10,8,9,7,0,6,5] [12] [] t157715 = true := by
  decide +kernel
def t157714 : CertTree := (.conflictDup 3 6 6 9)
theorem t157714_ok : checkTreeNode 12 85 13 [1,2,0,4,12,9,7,10,8,6,5] [] [] t157714 = true := by
  decide +kernel
def t157713 : CertTree := (.conflictDup 0 4 8 11)
theorem t157713_ok : checkTreeNode 12 85 13 [1,2,12,4,0,9,7,10,8,6,5] [] [] t157713 = true := by
  decide +kernel
def t157712 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157712_ok : checkTreeNode 12 85 13 [1,2,0,4,0,9,7,10,8,6,5] [12] [] t157712 = true := by
  decide +kernel
def t157711 : CertTree := (.conflictDup 3 6 8 11)
theorem t157711_ok : checkTreeNode 12 85 13 [1,2,0,4,10,9,7,8,12,6,5] [] [] t157711 = true := by
  decide +kernel
def t157710 : CertTree := (.conflictDup 0 3 6 8)
theorem t157710_ok : checkTreeNode 12 85 13 [1,2,12,4,10,9,7,8,0,6,5] [] [] t157710 = true := by
  decide +kernel
def t157709 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157709_ok : checkTreeNode 12 85 13 [1,2,0,4,10,9,7,8,0,6,5] [12] [] t157709 = true := by
  decide +kernel
def t157708 : CertTree := (.conflictDup 4 6 8 10)
theorem t157708_ok : checkTreeNode 12 85 13 [1,2,0,4,10,8,7,9,12,6,5] [] [] t157708 = true := by
  decide +kernel
def t157707 : CertTree := (.conflictDup 2 4 6 8)
theorem t157707_ok : checkTreeNode 12 85 13 [1,2,12,4,10,8,7,9,0,6,5] [] [] t157707 = true := by
  decide +kernel
def t157706 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157706_ok : checkTreeNode 12 85 13 [1,2,0,4,10,8,7,9,0,6,5] [12] [] t157706 = true := by
  decide +kernel
def t157705 : CertTree := (.branch false t186570 [(2,t186571),(7,t186572)])
theorem t157705_ok : checkTreeNode 12 85 13 [1,2,0,4,8,10,7,0,9,6,5] [] [] t157705 = true := by
  dsimp only [t157705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186570_ok,t186571_ok,t186572_ok]
  decide +kernel
def t157704 : CertTree := (.conflictDup 5 7 8 11)
theorem t157704_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,12,10,8,6,5] [] [] t157704 = true := by
  decide +kernel
def t157703 : CertTree := (.conflictDup 0 4 8 11)
theorem t157703_ok : checkTreeNode 12 85 13 [1,2,12,4,9,7,0,10,8,6,5] [] [] t157703 = true := by
  decide +kernel
def t157702 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t157702_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,0,10,8,6,5] [12] [] t157702 = true := by
  decide +kernel
def t157701 : CertTree := (.conflictDup 4 7 7 10)
theorem t157701_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,10,12,8,6,5] [] [] t157701 = true := by
  decide +kernel
def t157700 : CertTree := (.conflictDup 0 4 8 11)
theorem t157700_ok : checkTreeNode 12 85 13 [1,2,12,4,9,7,10,0,8,6,5] [] [] t157700 = true := by
  decide +kernel
def t157699 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t157699_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,10,0,8,6,5] [12] [] t157699 = true := by
  decide +kernel
def t157698 : CertTree := (.conflictDup 6 8 8 10)
theorem t157698_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,10,8,12,6,5] [] [] t157698 = true := by
  decide +kernel
def t157697 : CertTree := (.conflictDup 1 4 6 8)
theorem t157697_ok : checkTreeNode 12 85 13 [1,2,12,4,9,7,10,8,0,6,5] [] [] t157697 = true := by
  decide +kernel
def t157696 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157696_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,10,8,0,6,5] [12] [] t157696 = true := by
  decide +kernel
def t157695 : CertTree := (.conflictDup 3 5 8 10)
theorem t157695_ok : checkTreeNode 12 85 13 [1,2,0,4,12,7,8,9,10,6,5] [] [] t157695 = true := by
  decide +kernel
def t157694 : CertTree := (.conflictDup 2 4 8 10)
theorem t157694_ok : checkTreeNode 12 85 13 [1,2,12,4,0,7,8,9,10,6,5] [] [] t157694 = true := by
  decide +kernel
def t157693 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t157693_ok : checkTreeNode 12 85 13 [1,2,0,4,0,7,8,9,10,6,5] [12] [] t157693 = true := by
  decide +kernel
def t157692 : CertTree := (.conflictDup 6 8 8 10)
theorem t157692_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,8,10,12,6,5] [] [] t157692 = true := by
  decide +kernel
def t157691 : CertTree := (.conflictDup 1 4 6 8)
theorem t157691_ok : checkTreeNode 12 85 13 [1,2,12,4,9,7,8,10,0,6,5] [] [] t157691 = true := by
  decide +kernel
def t157690 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t157690_ok : checkTreeNode 12 85 13 [1,2,0,4,9,7,8,10,0,6,5] [12] [] t157690 = true := by
  decide +kernel
def t117754 : CertTree := (.branch false t157728 [(2,t157729),(6,t157730)])
theorem t117754_ok : checkTreeNode 12 85 12 [1,2,0,4,10,9,0,8,7,6,5] [] [] t117754 = true := by
  dsimp only [t117754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157728_ok,t157729_ok,t157730_ok]
  decide +kernel
def t117753 : CertTree := (.branch false t157725 [(2,t157726),(7,t157727)])
theorem t117753_ok : checkTreeNode 12 85 12 [1,2,0,4,10,9,8,0,7,6,5] [] [] t117753 = true := by
  dsimp only [t117753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157725_ok,t157726_ok,t157727_ok]
  decide +kernel
def t117752 : CertTree := (.advance 3 5 t157724)
theorem t117752_ok : checkTreeNode 12 85 12 [1,2,0,4,8,9,10,0,7,6,5] [] [] t117752 = true := by
  dsimp only [t117752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157724_ok]
  decide +kernel
def t117751 : CertTree := (.branch false t157721 [(2,t157722),(8,t157723)])
theorem t117751_ok : checkTreeNode 12 85 12 [1,2,0,4,10,9,8,7,0,6,5] [] [] t117751 = true := by
  dsimp only [t117751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157721_ok,t157722_ok,t157723_ok]
  decide +kernel
def t117750 : CertTree := (.branch false t157718 [(2,t157719),(4,t157720)])
theorem t117750_ok : checkTreeNode 12 85 12 [1,2,0,4,0,8,10,7,9,6,5] [] [] t117750 = true := by
  dsimp only [t117750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157718_ok,t157719_ok,t157720_ok]
  decide +kernel
def t117749 : CertTree := (.branch false t157715 [(2,t157716),(8,t157717)])
theorem t117749_ok : checkTreeNode 12 85 12 [1,2,0,4,10,8,9,7,0,6,5] [] [] t117749 = true := by
  dsimp only [t117749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157715_ok,t157716_ok,t157717_ok]
  decide +kernel
def t117748 : CertTree := (.branch false t157712 [(2,t157713),(4,t157714)])
theorem t117748_ok : checkTreeNode 12 85 12 [1,2,0,4,0,9,7,10,8,6,5] [] [] t117748 = true := by
  dsimp only [t117748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157712_ok,t157713_ok,t157714_ok]
  decide +kernel
def t117747 : CertTree := (.branch false t157709 [(2,t157710),(8,t157711)])
theorem t117747_ok : checkTreeNode 12 85 12 [1,2,0,4,10,9,7,8,0,6,5] [] [] t117747 = true := by
  dsimp only [t117747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157709_ok,t157710_ok,t157711_ok]
  decide +kernel
def t117746 : CertTree := (.branch false t157706 [(2,t157707),(8,t157708)])
theorem t117746_ok : checkTreeNode 12 85 12 [1,2,0,4,10,8,7,9,0,6,5] [] [] t117746 = true := by
  dsimp only [t117746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157706_ok,t157707_ok,t157708_ok]
  decide +kernel
def t117745 : CertTree := (.advance 3 5 t157705)
theorem t117745_ok : checkTreeNode 12 85 12 [1,2,0,4,8,10,7,0,9,6,5] [] [] t117745 = true := by
  dsimp only [t117745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157705_ok]
  decide +kernel
def t117744 : CertTree := (.branch false t157702 [(2,t157703),(6,t157704)])
theorem t117744_ok : checkTreeNode 12 85 12 [1,2,0,4,9,7,0,10,8,6,5] [] [] t117744 = true := by
  dsimp only [t117744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157702_ok,t157703_ok,t157704_ok]
  decide +kernel
def t117743 : CertTree := (.branch false t157699 [(2,t157700),(7,t157701)])
theorem t117743_ok : checkTreeNode 12 85 12 [1,2,0,4,9,7,10,0,8,6,5] [] [] t117743 = true := by
  dsimp only [t117743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157699_ok,t157700_ok,t157701_ok]
  decide +kernel
def t117742 : CertTree := (.branch false t157696 [(2,t157697),(8,t157698)])
theorem t117742_ok : checkTreeNode 12 85 12 [1,2,0,4,9,7,10,8,0,6,5] [] [] t117742 = true := by
  dsimp only [t117742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157696_ok,t157697_ok,t157698_ok]
  decide +kernel
def t117741 : CertTree := (.branch false t157693 [(2,t157694),(4,t157695)])
theorem t117741_ok : checkTreeNode 12 85 12 [1,2,0,4,0,7,8,9,10,6,5] [] [] t117741 = true := by
  dsimp only [t117741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157693_ok,t157694_ok,t157695_ok]
  decide +kernel
def t117740 : CertTree := (.branch false t157690 [(2,t157691),(8,t157692)])
theorem t117740_ok : checkTreeNode 12 85 12 [1,2,0,4,9,7,8,10,0,6,5] [] [] t117740 = true := by
  dsimp only [t117740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157690_ok,t157691_ok,t157692_ok]
  decide +kernel
def t79245 : CertTree := (.conflictDup 6 8 8 11)
theorem t79245_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,10,8,7,6,5] [] [] t79245 = true := by
  decide +kernel
def t79244 : CertTree := (.advance 9 11 t117754)
theorem t79244_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,0,8,7,6,5] [] [] t79244 = true := by
  dsimp only [t79244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117754_ok]
  decide +kernel
def t79243 : CertTree := (.conflictDup 0 3 8 10)
theorem t79243_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,0,8,7,6,5] [] [] t79243 = true := by
  decide +kernel
def t79242 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79242_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,0,8,7,6,5] [10] [] t79242 = true := by
  decide +kernel
def t79241 : CertTree := (.conflictDup 6 8 8 11)
theorem t79241_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,10,7,6,5] [] [] t79241 = true := by
  decide +kernel
def t79240 : CertTree := (.advance 9 11 t117753)
theorem t79240_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,8,0,7,6,5] [] [] t79240 = true := by
  dsimp only [t79240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117753_ok]
  decide +kernel
def t79239 : CertTree := (.conflictDup 0 3 8 10)
theorem t79239_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,8,0,7,6,5] [] [] t79239 = true := by
  decide +kernel
def t79238 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79238_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,0,7,6,5] [10] [] t79238 = true := by
  decide +kernel
def t79237 : CertTree := (.conflictDup 5 7 8 11)
theorem t79237_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,10,9,7,6,5] [] [] t79237 = true := by
  decide +kernel
def t79236 : CertTree := (.conflictDup 4 6 8 11)
theorem t79236_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,0,9,7,6,5] [] [] t79236 = true := by
  decide +kernel
def t79235 : CertTree := (.conflictDup 0 3 8 10)
theorem t79235_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,0,9,7,6,5] [] [] t79235 = true := by
  decide +kernel
def t79234 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79234_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,0,9,7,6,5] [10] [] t79234 = true := by
  decide +kernel
def t79233 : CertTree := (.conflictDup 5 7 7 9)
theorem t79233_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,10,7,6,5] [] [] t79233 = true := by
  decide +kernel
def t79232 : CertTree := (.conflictDup 4 6 8 11)
theorem t79232_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,9,0,7,6,5] [] [] t79232 = true := by
  decide +kernel
def t79231 : CertTree := (.conflictDup 0 3 8 10)
theorem t79231_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,9,0,7,6,5] [] [] t79231 = true := by
  decide +kernel
def t79230 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79230_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,0,7,6,5] [10] [] t79230 = true := by
  decide +kernel
def t79229 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t79229_ok : checkTreeNode 12 85 11 [1,2,0,4,8,0,10,9,7,6,5] [] [] t79229 = true := by
  decide +kernel
def t79228 : CertTree := (.conflictDup 4 6 8 11)
theorem t79228_ok : checkTreeNode 12 85 11 [1,2,0,4,8,10,0,9,7,6,5] [] [] t79228 = true := by
  decide +kernel
def t79227 : CertTree := (.conflictDup 0 3 8 10)
theorem t79227_ok : checkTreeNode 12 85 11 [1,2,10,4,8,0,0,9,7,6,5] [] [] t79227 = true := by
  decide +kernel
def t79226 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79226_ok : checkTreeNode 12 85 11 [1,2,0,4,8,0,0,9,7,6,5] [10] [] t79226 = true := by
  decide +kernel
def t79225 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t79225_ok : checkTreeNode 12 85 11 [1,2,0,4,8,0,9,10,7,6,5] [] [] t79225 = true := by
  decide +kernel
def t79224 : CertTree := (.conflictDup 4 6 8 11)
theorem t79224_ok : checkTreeNode 12 85 11 [1,2,0,4,8,10,9,0,7,6,5] [] [] t79224 = true := by
  decide +kernel
def t79223 : CertTree := (.conflictDup 0 3 8 10)
theorem t79223_ok : checkTreeNode 12 85 11 [1,2,10,4,8,0,9,0,7,6,5] [] [] t79223 = true := by
  decide +kernel
def t79222 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79222_ok : checkTreeNode 12 85 11 [1,2,0,4,8,0,9,0,7,6,5] [10] [] t79222 = true := by
  decide +kernel
def t79221 : CertTree := (.conflictDup 4 6 7 9)
theorem t79221_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,0,10,7,6,5] [] [] t79221 = true := by
  decide +kernel
def t79220 : CertTree := (.advance 9 11 t117752)
theorem t79220_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,10,0,7,6,5] [] [] t79220 = true := by
  dsimp only [t79220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117752_ok]
  decide +kernel
def t79219 : CertTree := (.conflictDup 0 3 8 10)
theorem t79219_ok : checkTreeNode 12 85 11 [1,2,10,4,8,9,0,0,7,6,5] [] [] t79219 = true := by
  decide +kernel
def t79218 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t79218_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,0,0,7,6,5] [10] [] t79218 = true := by
  decide +kernel
def t79217 : CertTree := (.conflictDup 5 7 8 11)
theorem t79217_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,10,7,8,6,5] [] [] t79217 = true := by
  decide +kernel
def t79216 : CertTree := (.conflictDup 4 6 8 11)
theorem t79216_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,0,7,8,6,5] [] [] t79216 = true := by
  decide +kernel
def t79215 : CertTree := (.conflictDup 2 4 8 10)
theorem t79215_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,0,7,8,6,5] [] [] t79215 = true := by
  decide +kernel
def t79214 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79214_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,0,7,8,6,5] [10] [] t79214 = true := by
  decide +kernel
def t79213 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79213_ok : checkTreeNode 12 85 11 [1,2,0,4,9,0,10,7,8,6,5] [] [] t79213 = true := by
  decide +kernel
def t79212 : CertTree := (.conflictDup 4 6 8 11)
theorem t79212_ok : checkTreeNode 12 85 11 [1,2,0,4,9,10,0,7,8,6,5] [] [] t79212 = true := by
  decide +kernel
def t79211 : CertTree := (.conflictDup 2 4 8 10)
theorem t79211_ok : checkTreeNode 12 85 11 [1,2,10,4,9,0,0,7,8,6,5] [] [] t79211 = true := by
  decide +kernel
def t79210 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79210_ok : checkTreeNode 12 85 11 [1,2,0,4,9,0,0,7,8,6,5] [10] [] t79210 = true := by
  decide +kernel
def t79209 : CertTree := (.conflictDup 5 7 7 9)
theorem t79209_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,7,10,6,5] [] [] t79209 = true := by
  decide +kernel
def t79208 : CertTree := (.advance 9 11 t117751)
theorem t79208_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,8,7,0,6,5] [] [] t79208 = true := by
  dsimp only [t79208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117751_ok]
  decide +kernel
def t79207 : CertTree := (.conflictDup 0 4 5 7)
theorem t79207_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,8,7,0,6,5] [] [] t79207 = true := by
  decide +kernel
def t79206 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79206_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,8,7,0,6,5] [10] [] t79206 = true := by
  decide +kernel
def t79205 : CertTree := (.advance 9 11 t117750)
theorem t79205_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,10,7,9,6,5] [] [] t79205 = true := by
  dsimp only [t79205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117750_ok]
  decide +kernel
def t79204 : CertTree := (.conflictDup 3 6 7 10)
theorem t79204_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,0,7,9,6,5] [] [] t79204 = true := by
  decide +kernel
def t79203 : CertTree := (.conflictDup 1 4 7 9)
theorem t79203_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,0,7,9,6,5] [] [] t79203 = true := by
  decide +kernel
def t79202 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79202_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,0,7,9,6,5] [10] [] t79202 = true := by
  decide +kernel
def t79201 : CertTree := (.conflictDup 6 8 8 10)
theorem t79201_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,7,10,6,5] [] [] t79201 = true := by
  decide +kernel
def t79200 : CertTree := (.advance 9 11 t117749)
theorem t79200_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,9,7,0,6,5] [] [] t79200 = true := by
  dsimp only [t79200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117749_ok]
  decide +kernel
def t79199 : CertTree := (.conflictDup 1 4 6 8)
theorem t79199_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,9,7,0,6,5] [] [] t79199 = true := by
  decide +kernel
def t79198 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79198_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,9,7,0,6,5] [10] [] t79198 = true := by
  decide +kernel
def t79197 : CertTree := (.conflictDup 3 6 8 11)
theorem t79197_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,0,7,10,6,5] [] [] t79197 = true := by
  decide +kernel
def t79196 : CertTree := (.conflictDup 4 6 6 8)
theorem t79196_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,10,7,0,6,5] [] [] t79196 = true := by
  decide +kernel
def t79195 : CertTree := (.conflictDup 0 4 4 6)
theorem t79195_ok : checkTreeNode 12 85 11 [1,2,10,4,9,8,0,7,0,6,5] [] [] t79195 = true := by
  decide +kernel
def t79194 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79194_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,0,7,0,6,5] [10] [] t79194 = true := by
  decide +kernel
def t79193 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79193_ok : checkTreeNode 12 85 11 [1,2,0,4,8,0,10,7,9,6,5] [] [] t79193 = true := by
  decide +kernel
def t79192 : CertTree := (.conflictDup 3 6 7 10)
theorem t79192_ok : checkTreeNode 12 85 11 [1,2,0,4,8,10,0,7,9,6,5] [] [] t79192 = true := by
  decide +kernel
def t79191 : CertTree := (.conflictDup 2 5 7 10)
theorem t79191_ok : checkTreeNode 12 85 11 [1,2,10,4,8,0,0,7,9,6,5] [] [] t79191 = true := by
  decide +kernel
def t79190 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t79190_ok : checkTreeNode 12 85 11 [1,2,0,4,8,0,0,7,9,6,5] [10] [] t79190 = true := by
  decide +kernel
def t79189 : CertTree := (.conflictDup 3 6 8 11)
theorem t79189_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,0,7,10,6,5] [] [] t79189 = true := by
  decide +kernel
def t79188 : CertTree := (.conflictDup 4 6 6 8)
theorem t79188_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,10,7,0,6,5] [] [] t79188 = true := by
  decide +kernel
def t79187 : CertTree := (.conflictDup 0 4 4 6)
theorem t79187_ok : checkTreeNode 12 85 11 [1,2,10,4,8,9,0,7,0,6,5] [] [] t79187 = true := by
  decide +kernel
def t79186 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79186_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,0,7,0,6,5] [10] [] t79186 = true := by
  decide +kernel
def t79185 : CertTree := (.advance 9 11 t117748)
theorem t79185_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,10,8,6,5] [] [] t79185 = true := by
  dsimp only [t79185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117748_ok]
  decide +kernel
def t79184 : CertTree := (.conflictDup 4 6 8 11)
theorem t79184_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,7,0,8,6,5] [] [] t79184 = true := by
  decide +kernel
def t79183 : CertTree := (.conflictDup 2 4 8 10)
theorem t79183_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,7,0,8,6,5] [] [] t79183 = true := by
  decide +kernel
def t79182 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79182_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,0,8,6,5] [10] [] t79182 = true := by
  decide +kernel
def t79181 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79181_ok : checkTreeNode 12 85 11 [1,2,0,4,9,0,7,10,8,6,5] [] [] t79181 = true := by
  decide +kernel
def t79180 : CertTree := (.conflictDup 4 6 8 11)
theorem t79180_ok : checkTreeNode 12 85 11 [1,2,0,4,9,10,7,0,8,6,5] [] [] t79180 = true := by
  decide +kernel
def t79179 : CertTree := (.conflictDup 2 4 8 10)
theorem t79179_ok : checkTreeNode 12 85 11 [1,2,10,4,9,0,7,0,8,6,5] [] [] t79179 = true := by
  decide +kernel
def t79178 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79178_ok : checkTreeNode 12 85 11 [1,2,0,4,9,0,7,0,8,6,5] [10] [] t79178 = true := by
  decide +kernel
def t79177 : CertTree := (.conflictDup 5 7 8 10)
theorem t79177_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,8,10,6,5] [] [] t79177 = true := by
  decide +kernel
def t79176 : CertTree := (.advance 9 11 t117747)
theorem t79176_ok : checkTreeNode 12 85 11 [1,2,0,4,10,9,7,8,0,6,5] [] [] t79176 = true := by
  dsimp only [t79176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117747_ok]
  decide +kernel
def t79175 : CertTree := (.conflictDup 1 4 5 7)
theorem t79175_ok : checkTreeNode 12 85 11 [1,2,10,4,0,9,7,8,0,6,5] [] [] t79175 = true := by
  decide +kernel
def t79174 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79174_ok : checkTreeNode 12 85 11 [1,2,0,4,0,9,7,8,0,6,5] [10] [] t79174 = true := by
  decide +kernel
def t79173 : CertTree := (.conflictDup 6 8 8 10)
theorem t79173_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,7,9,10,6,5] [] [] t79173 = true := by
  decide +kernel
def t79172 : CertTree := (.advance 9 11 t117746)
theorem t79172_ok : checkTreeNode 12 85 11 [1,2,0,4,10,8,7,9,0,6,5] [] [] t79172 = true := by
  dsimp only [t79172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117746_ok]
  decide +kernel
def t79171 : CertTree := (.conflictDup 1 4 6 8)
theorem t79171_ok : checkTreeNode 12 85 11 [1,2,10,4,0,8,7,9,0,6,5] [] [] t79171 = true := by
  decide +kernel
def t79170 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79170_ok : checkTreeNode 12 85 11 [1,2,0,4,0,8,7,9,0,6,5] [10] [] t79170 = true := by
  decide +kernel
def t79169 : CertTree := (.conflictDup 3 6 8 11)
theorem t79169_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,7,0,10,6,5] [] [] t79169 = true := by
  decide +kernel
def t79168 : CertTree := (.conflictDup 4 6 6 8)
theorem t79168_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,7,10,0,6,5] [] [] t79168 = true := by
  decide +kernel
def t79167 : CertTree := (.conflictDup 0 4 4 6)
theorem t79167_ok : checkTreeNode 12 85 11 [1,2,10,4,9,8,7,0,0,6,5] [] [] t79167 = true := by
  decide +kernel
def t79166 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79166_ok : checkTreeNode 12 85 11 [1,2,0,4,9,8,7,0,0,6,5] [10] [] t79166 = true := by
  decide +kernel
def t79165 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t79165_ok : checkTreeNode 12 85 11 [1,2,0,4,8,0,7,10,9,6,5] [] [] t79165 = true := by
  decide +kernel
def t79164 : CertTree := (.advance 9 11 t117745)
theorem t79164_ok : checkTreeNode 12 85 11 [1,2,0,4,8,10,7,0,9,6,5] [] [] t79164 = true := by
  dsimp only [t79164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117745_ok]
  decide +kernel
def t79163 : CertTree := (.conflictDup 1 3 3 5)
theorem t79163_ok : checkTreeNode 12 85 11 [1,2,10,4,8,0,7,0,9,6,5] [] [] t79163 = true := by
  decide +kernel
def t79162 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t79162_ok : checkTreeNode 12 85 11 [1,2,0,4,8,0,7,0,9,6,5] [10] [] t79162 = true := by
  decide +kernel
def t79161 : CertTree := (.conflictDup 3 6 8 11)
theorem t79161_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,7,0,10,6,5] [] [] t79161 = true := by
  decide +kernel
def t79160 : CertTree := (.conflictDup 4 6 6 8)
theorem t79160_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,7,10,0,6,5] [] [] t79160 = true := by
  decide +kernel
def t79159 : CertTree := (.conflictDup 1 4 5 7)
theorem t79159_ok : checkTreeNode 12 85 11 [1,2,10,4,8,9,7,0,0,6,5] [] [] t79159 = true := by
  decide +kernel
def t79158 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79158_ok : checkTreeNode 12 85 11 [1,2,0,4,8,9,7,0,0,6,5] [10] [] t79158 = true := by
  decide +kernel
def t79157 : CertTree := (.conflictDup 6 8 8 11)
theorem t79157_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,10,9,8,6,5] [] [] t79157 = true := by
  decide +kernel
def t79156 : CertTree := (.conflictDup 3 5 8 10)
theorem t79156_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,0,9,8,6,5] [] [] t79156 = true := by
  decide +kernel
def t79155 : CertTree := (.conflictDup 2 4 8 10)
theorem t79155_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,0,9,8,6,5] [] [] t79155 = true := by
  decide +kernel
def t79154 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79154_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,0,9,8,6,5] [10] [] t79154 = true := by
  decide +kernel
def t79153 : CertTree := (.conflictDup 6 8 8 11)
theorem t79153_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,10,8,6,5] [] [] t79153 = true := by
  decide +kernel
def t79152 : CertTree := (.conflictDup 3 5 8 10)
theorem t79152_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,9,0,8,6,5] [] [] t79152 = true := by
  decide +kernel
def t79151 : CertTree := (.conflictDup 2 4 8 10)
theorem t79151_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,9,0,8,6,5] [] [] t79151 = true := by
  decide +kernel
def t79150 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t79150_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,0,8,6,5] [10] [] t79150 = true := by
  decide +kernel
def t79149 : CertTree := (.advance 9 11 t117744)
theorem t79149_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,0,10,8,6,5] [] [] t79149 = true := by
  dsimp only [t79149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117744_ok]
  decide +kernel
def t79148 : CertTree := (.advance 9 11 t117743)
theorem t79148_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,10,0,8,6,5] [] [] t79148 = true := by
  dsimp only [t79148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117743_ok]
  decide +kernel
def t79147 : CertTree := (.conflictDup 2 4 8 10)
theorem t79147_ok : checkTreeNode 12 85 11 [1,2,10,4,9,7,0,0,8,6,5] [] [] t79147 = true := by
  decide +kernel
def t79146 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t79146_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,0,0,8,6,5] [10] [] t79146 = true := by
  decide +kernel
def t79145 : CertTree := (.conflictDup 5 7 7 9)
theorem t79145_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,10,8,9,6,5] [] [] t79145 = true := by
  decide +kernel
def t79144 : CertTree := (.conflictDup 4 6 7 9)
theorem t79144_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,0,8,9,6,5] [] [] t79144 = true := by
  decide +kernel
def t79143 : CertTree := (.conflictDup 0 4 7 9)
theorem t79143_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,0,8,9,6,5] [] [] t79143 = true := by
  decide +kernel
def t79142 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t79142_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,0,8,9,6,5] [10] [] t79142 = true := by
  decide +kernel
def t79141 : CertTree := (.conflictDup 5 7 8 10)
theorem t79141_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,8,10,6,5] [] [] t79141 = true := by
  decide +kernel
def t79140 : CertTree := (.conflictDup 4 6 6 8)
theorem t79140_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,9,8,0,6,5] [] [] t79140 = true := by
  decide +kernel
def t79139 : CertTree := (.conflictDup 0 4 6 8)
theorem t79139_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,9,8,0,6,5] [] [] t79139 = true := by
  decide +kernel
def t79138 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79138_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,9,8,0,6,5] [10] [] t79138 = true := by
  decide +kernel
def t79137 : CertTree := (.conflictDup 4 6 8 10)
theorem t79137_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,0,8,10,6,5] [] [] t79137 = true := by
  decide +kernel
def t79136 : CertTree := (.advance 9 11 t117742)
theorem t79136_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,10,8,0,6,5] [] [] t79136 = true := by
  dsimp only [t79136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117742_ok]
  decide +kernel
def t79135 : CertTree := (.conflictDup 1 4 4 6)
theorem t79135_ok : checkTreeNode 12 85 11 [1,2,10,4,9,7,0,8,0,6,5] [] [] t79135 = true := by
  decide +kernel
def t79134 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79134_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,0,8,0,6,5] [10] [] t79134 = true := by
  decide +kernel
def t79133 : CertTree := (.advance 9 11 t117741)
theorem t79133_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,8,9,10,6,5] [] [] t79133 = true := by
  dsimp only [t79133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117741_ok]
  decide +kernel
def t79132 : CertTree := (.conflictDup 4 6 6 8)
theorem t79132_ok : checkTreeNode 12 85 11 [1,2,0,4,10,7,8,9,0,6,5] [] [] t79132 = true := by
  decide +kernel
def t79131 : CertTree := (.conflictDup 0 4 6 8)
theorem t79131_ok : checkTreeNode 12 85 11 [1,2,10,4,0,7,8,9,0,6,5] [] [] t79131 = true := by
  decide +kernel
def t79130 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t79130_ok : checkTreeNode 12 85 11 [1,2,0,4,0,7,8,9,0,6,5] [10] [] t79130 = true := by
  decide +kernel
def t79129 : CertTree := (.conflictDup 4 6 8 10)
theorem t79129_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,8,0,10,6,5] [] [] t79129 = true := by
  decide +kernel
def t79128 : CertTree := (.advance 9 11 t117740)
theorem t79128_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,8,10,0,6,5] [] [] t79128 = true := by
  dsimp only [t79128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117740_ok]
  decide +kernel
def t79127 : CertTree := (.conflictDup 1 4 4 6)
theorem t79127_ok : checkTreeNode 12 85 11 [1,2,10,4,9,7,8,0,0,6,5] [] [] t79127 = true := by
  decide +kernel
def t79126 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79126_ok : checkTreeNode 12 85 11 [1,2,0,4,9,7,8,0,0,6,5] [10] [] t79126 = true := by
  decide +kernel
def t79125 : CertTree := (.conflictDup 3 6 7 9)
theorem t79125_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,0,9,10,6,5] [] [] t79125 = true := by
  decide +kernel
def t79124 : CertTree := (.conflictDup 3 6 6 8)
theorem t79124_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,10,9,0,6,5] [] [] t79124 = true := by
  decide +kernel
def t79123 : CertTree := (.conflictDup 1 3 3 5)
theorem t79123_ok : checkTreeNode 12 85 11 [1,2,10,4,8,7,0,9,0,6,5] [] [] t79123 = true := by
  decide +kernel
def t79122 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t79122_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,0,9,0,6,5] [10] [] t79122 = true := by
  decide +kernel
def t79121 : CertTree := (.conflictDup 5 7 8 10)
theorem t79121_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,9,0,10,6,5] [] [] t79121 = true := by
  decide +kernel
def t79120 : CertTree := (.conflictDup 3 6 6 8)
theorem t79120_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,9,10,0,6,5] [] [] t79120 = true := by
  decide +kernel
def t79119 : CertTree := (.conflictDup 1 4 5 7)
theorem t79119_ok : checkTreeNode 12 85 11 [1,2,10,4,8,7,9,0,0,6,5] [] [] t79119 = true := by
  decide +kernel
def t79118 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t79118_ok : checkTreeNode 12 85 11 [1,2,0,4,8,7,9,0,0,6,5] [10] [] t79118 = true := by
  decide +kernel
def t43283 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t43283_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,9,8,7,6,5] [] [] t43283 = true := by
  decide +kernel
def t43282 : CertTree := (.branch false t79242 [(2,t79243),(4,t79244),(6,t79245)])
theorem t43282_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,0,8,7,6,5] [] [] t43282 = true := by
  dsimp only [t43282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79242_ok,t79243_ok,t79244_ok,t79245_ok]
  decide +kernel
def t43281 : CertTree := (.conflictDup 3 5 8 10)
theorem t43281_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,0,8,7,6,5] [] [] t43281 = true := by
  decide +kernel
def t43280 : CertTree := (.conflictDup 1 3 9 11)
theorem t43280_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,0,8,7,6,5] [] [] t43280 = true := by
  decide +kernel
def t43279 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t43279_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,0,8,7,6,5] [9] [] t43279 = true := by
  decide +kernel
def t43278 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t43278_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,9,7,6,5] [] [] t43278 = true := by
  decide +kernel
def t43277 : CertTree := (.branch false t79238 [(2,t79239),(4,t79240),(7,t79241)])
theorem t43277_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,8,0,7,6,5] [] [] t43277 = true := by
  dsimp only [t43277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79238_ok,t79239_ok,t79240_ok,t79241_ok]
  decide +kernel
def t43276 : CertTree := (.conflictDup 3 5 8 10)
theorem t43276_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,8,0,7,6,5] [] [] t43276 = true := by
  decide +kernel
def t43275 : CertTree := (.conflictDup 1 3 9 11)
theorem t43275_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,8,0,7,6,5] [] [] t43275 = true := by
  decide +kernel
def t43274 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t43274_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,0,7,6,5] [9] [] t43274 = true := by
  decide +kernel
def t43273 : CertTree := (.branch false t79234 [(2,t79235),(4,t79236),(6,t79237)])
theorem t43273_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,9,7,6,5] [] [] t43273 = true := by
  dsimp only [t43273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79234_ok,t79235_ok,t79236_ok,t79237_ok]
  decide +kernel
def t43272 : CertTree := (.branch false t79230 [(2,t79231),(4,t79232),(7,t79233)])
theorem t43272_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,9,0,7,6,5] [] [] t43272 = true := by
  dsimp only [t43272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79230_ok,t79231_ok,t79232_ok,t79233_ok]
  decide +kernel
def t43271 : CertTree := (.conflictDup 3 5 8 10)
theorem t43271_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,0,0,7,6,5] [] [] t43271 = true := by
  decide +kernel
def t43270 : CertTree := (.conflictDup 1 3 9 11)
theorem t43270_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,0,0,7,6,5] [] [] t43270 = true := by
  decide +kernel
def t43269 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43269_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,0,7,6,5] [9] [] t43269 = true := by
  decide +kernel
def t43268 : CertTree := (.branch false t79226 [(2,t79227),(5,t79228),(6,t79229)])
theorem t43268_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,0,9,7,6,5] [] [] t43268 = true := by
  dsimp only [t43268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79226_ok,t79227_ok,t79228_ok,t79229_ok]
  decide +kernel
def t43267 : CertTree := (.branch false t79222 [(2,t79223),(5,t79224),(7,t79225)])
theorem t43267_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,9,0,7,6,5] [] [] t43267 = true := by
  dsimp only [t43267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79222_ok,t79223_ok,t79224_ok,t79225_ok]
  decide +kernel
def t43266 : CertTree := (.branch false t79218 [(2,t79219),(6,t79220),(7,t79221)])
theorem t43266_ok : checkTreeNode 12 85 10 [1,2,0,4,8,9,0,0,7,6,5] [] [] t43266 = true := by
  dsimp only [t43266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79218_ok,t79219_ok,t79220_ok,t79221_ok]
  decide +kernel
def t43265 : CertTree := (.conflictDup 1 3 9 11)
theorem t43265_ok : checkTreeNode 12 85 10 [1,2,9,4,8,0,0,0,7,6,5] [] [] t43265 = true := by
  decide +kernel
def t43264 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t43264_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,0,0,7,6,5] [9] [] t43264 = true := by
  decide +kernel
def t43263 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t43263_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,9,7,8,6,5] [] [] t43263 = true := by
  decide +kernel
def t43262 : CertTree := (.branch false t79214 [(2,t79215),(4,t79216),(6,t79217)])
theorem t43262_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,0,7,8,6,5] [] [] t43262 = true := by
  dsimp only [t43262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79214_ok,t79215_ok,t79216_ok,t79217_ok]
  decide +kernel
def t43261 : CertTree := (.branch false t79210 [(2,t79211),(5,t79212),(6,t79213)])
theorem t43261_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,0,7,8,6,5] [] [] t43261 = true := by
  dsimp only [t43261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79210_ok,t79211_ok,t79212_ok,t79213_ok]
  decide +kernel
def t43260 : CertTree := (.conflictDup 1 3 9 11)
theorem t43260_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,0,7,8,6,5] [] [] t43260 = true := by
  decide +kernel
def t43259 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t43259_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,0,7,8,6,5] [9] [] t43259 = true := by
  decide +kernel
def t43258 : CertTree := (.conflictDup 6 8 8 10)
theorem t43258_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,7,9,6,5] [] [] t43258 = true := by
  decide +kernel
def t43257 : CertTree := (.branch false t79206 [(2,t79207),(4,t79208),(8,t79209)])
theorem t43257_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,8,7,0,6,5] [] [] t43257 = true := by
  dsimp only [t43257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79206_ok,t79207_ok,t79208_ok,t79209_ok]
  decide +kernel
def t43256 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43256_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,8,7,0,6,5] [] [] t43256 = true := by
  decide +kernel
def t43255 : CertTree := (.conflictDup 1 3 9 11)
theorem t43255_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,8,7,0,6,5] [] [] t43255 = true := by
  decide +kernel
def t43254 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43254_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,8,7,0,6,5] [9] [] t43254 = true := by
  decide +kernel
def t43253 : CertTree := (.branch false t79202 [(2,t79203),(4,t79204),(6,t79205)])
theorem t43253_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,7,9,6,5] [] [] t43253 = true := by
  dsimp only [t43253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79202_ok,t79203_ok,t79204_ok,t79205_ok]
  decide +kernel
def t43252 : CertTree := (.branch false t79198 [(2,t79199),(4,t79200),(8,t79201)])
theorem t43252_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,9,7,0,6,5] [] [] t43252 = true := by
  dsimp only [t43252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79198_ok,t79199_ok,t79200_ok,t79201_ok]
  decide +kernel
def t43251 : CertTree := (.branch false t79194 [(2,t79195),(6,t79196),(8,t79197)])
theorem t43251_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,0,7,0,6,5] [] [] t43251 = true := by
  dsimp only [t43251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79194_ok,t79195_ok,t79196_ok,t79197_ok]
  decide +kernel
def t43250 : CertTree := (.conflictDup 1 3 9 11)
theorem t43250_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,0,7,0,6,5] [] [] t43250 = true := by
  decide +kernel
def t43249 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43249_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,0,7,0,6,5] [9] [] t43249 = true := by
  decide +kernel
def t43248 : CertTree := (.branch false t79190 [(2,t79191),(5,t79192),(6,t79193)])
theorem t43248_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,0,7,9,6,5] [] [] t43248 = true := by
  dsimp only [t43248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79190_ok,t79191_ok,t79192_ok,t79193_ok]
  decide +kernel
def t43247 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43247_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,9,7,0,6,5] [] [] t43247 = true := by
  decide +kernel
def t43246 : CertTree := (.branch false t79186 [(2,t79187),(6,t79188),(8,t79189)])
theorem t43246_ok : checkTreeNode 12 85 10 [1,2,0,4,8,9,0,7,0,6,5] [] [] t43246 = true := by
  dsimp only [t43246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79186_ok,t79187_ok,t79188_ok,t79189_ok]
  decide +kernel
def t43245 : CertTree := (.conflictDup 1 3 9 11)
theorem t43245_ok : checkTreeNode 12 85 10 [1,2,9,4,8,0,0,7,0,6,5] [] [] t43245 = true := by
  decide +kernel
def t43244 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t43244_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,0,7,0,6,5] [9] [] t43244 = true := by
  decide +kernel
def t43243 : CertTree := (.dual 10000 [(667,p 0x9a239482c518828c2),(666,p 0x89e314824418820c2)] [])
theorem t43243_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,9,8,6,5] [] [] t43243 = true := by
  decide +kernel
def t43242 : CertTree := (.branch false t79182 [(2,t79183),(4,t79184),(7,t79185)])
theorem t43242_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,7,0,8,6,5] [] [] t43242 = true := by
  dsimp only [t43242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79182_ok,t79183_ok,t79184_ok,t79185_ok]
  decide +kernel
def t43241 : CertTree := (.branch false t79178 [(2,t79179),(5,t79180),(7,t79181)])
theorem t43241_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,7,0,8,6,5] [] [] t43241 = true := by
  dsimp only [t43241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79178_ok,t79179_ok,t79180_ok,t79181_ok]
  decide +kernel
def t43240 : CertTree := (.conflictDup 1 3 9 11)
theorem t43240_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,7,0,8,6,5] [] [] t43240 = true := by
  decide +kernel
def t43239 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t43239_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,0,8,6,5] [9] [] t43239 = true := by
  decide +kernel
def t43238 : CertTree := (.conflictDup 6 8 8 10)
theorem t43238_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,8,9,6,5] [] [] t43238 = true := by
  decide +kernel
def t43237 : CertTree := (.branch false t79174 [(2,t79175),(4,t79176),(8,t79177)])
theorem t43237_ok : checkTreeNode 12 85 10 [1,2,0,4,0,9,7,8,0,6,5] [] [] t43237 = true := by
  dsimp only [t43237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79174_ok,t79175_ok,t79176_ok,t79177_ok]
  decide +kernel
def t43236 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43236_ok : checkTreeNode 12 85 10 [1,2,0,4,9,0,7,8,0,6,5] [] [] t43236 = true := by
  decide +kernel
def t43235 : CertTree := (.conflictDup 1 3 9 11)
theorem t43235_ok : checkTreeNode 12 85 10 [1,2,9,4,0,0,7,8,0,6,5] [] [] t43235 = true := by
  decide +kernel
def t43234 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43234_ok : checkTreeNode 12 85 10 [1,2,0,4,0,0,7,8,0,6,5] [9] [] t43234 = true := by
  decide +kernel
def t43233 : CertTree := (.conflictDup 5 7 8 10)
theorem t43233_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,7,0,9,6,5] [] [] t43233 = true := by
  decide +kernel
def t43232 : CertTree := (.branch false t79170 [(2,t79171),(4,t79172),(8,t79173)])
theorem t43232_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,7,9,0,6,5] [] [] t43232 = true := by
  dsimp only [t43232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79170_ok,t79171_ok,t79172_ok,t79173_ok]
  decide +kernel
def t43231 : CertTree := (.branch false t79166 [(2,t79167),(7,t79168),(8,t79169)])
theorem t43231_ok : checkTreeNode 12 85 10 [1,2,0,4,9,8,7,0,0,6,5] [] [] t43231 = true := by
  dsimp only [t43231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79166_ok,t79167_ok,t79168_ok,t79169_ok]
  decide +kernel
def t43230 : CertTree := (.conflictDup 1 3 9 11)
theorem t43230_ok : checkTreeNode 12 85 10 [1,2,9,4,0,8,7,0,0,6,5] [] [] t43230 = true := by
  decide +kernel
def t43229 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43229_ok : checkTreeNode 12 85 10 [1,2,0,4,0,8,7,0,0,6,5] [9] [] t43229 = true := by
  decide +kernel
def t43228 : CertTree := (.branch false t79162 [(2,t79163),(5,t79164),(7,t79165)])
theorem t43228_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,7,0,9,6,5] [] [] t43228 = true := by
  dsimp only [t43228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79162_ok,t79163_ok,t79164_ok,t79165_ok]
  decide +kernel
def t43227 : CertTree := (.dual 10000 [(556,p 0x5cb4a05a4e4c831441882c518828c2),(555,p 0x5cb4a0524e44831439882c518828c2)] [])
theorem t43227_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,7,9,0,6,5] [] [] t43227 = true := by
  decide +kernel
def t43226 : CertTree := (.branch false t79158 [(2,t79159),(7,t79160),(8,t79161)])
theorem t43226_ok : checkTreeNode 12 85 10 [1,2,0,4,8,9,7,0,0,6,5] [] [] t43226 = true := by
  dsimp only [t43226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79158_ok,t79159_ok,t79160_ok,t79161_ok]
  decide +kernel
def t43225 : CertTree := (.conflictDup 1 3 9 11)
theorem t43225_ok : checkTreeNode 12 85 10 [1,2,9,4,8,0,7,0,0,6,5] [] [] t43225 = true := by
  decide +kernel
def t43224 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t43224_ok : checkTreeNode 12 85 10 [1,2,0,4,8,0,7,0,0,6,5] [9] [] t43224 = true := by
  decide +kernel
def t43223 : CertTree := (.branch false t79154 [(2,t79155),(4,t79156),(6,t79157)])
theorem t43223_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,9,8,6,5] [] [] t43223 = true := by
  dsimp only [t43223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79154_ok,t79155_ok,t79156_ok,t79157_ok]
  decide +kernel
def t43222 : CertTree := (.branch false t79150 [(2,t79151),(4,t79152),(7,t79153)])
theorem t43222_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,9,0,8,6,5] [] [] t43222 = true := by
  dsimp only [t43222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79150_ok,t79151_ok,t79152_ok,t79153_ok]
  decide +kernel
def t43221 : CertTree := (.branch false t79146 [(2,t79147),(6,t79148),(7,t79149)])
theorem t43221_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,0,0,8,6,5] [] [] t43221 = true := by
  dsimp only [t43221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79146_ok,t79147_ok,t79148_ok,t79149_ok]
  decide +kernel
def t43220 : CertTree := (.conflictDup 1 3 9 11)
theorem t43220_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,0,0,8,6,5] [] [] t43220 = true := by
  decide +kernel
def t43219 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t43219_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,0,8,6,5] [9] [] t43219 = true := by
  decide +kernel
def t43218 : CertTree := (.branch false t79142 [(2,t79143),(4,t79144),(6,t79145)])
theorem t43218_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,8,9,6,5] [] [] t43218 = true := by
  dsimp only [t43218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79142_ok,t79143_ok,t79144_ok,t79145_ok]
  decide +kernel
def t43217 : CertTree := (.branch false t79138 [(2,t79139),(4,t79140),(8,t79141)])
theorem t43217_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,9,8,0,6,5] [] [] t43217 = true := by
  dsimp only [t43217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79138_ok,t79139_ok,t79140_ok,t79141_ok]
  decide +kernel
def t43216 : CertTree := (.branch false t79134 [(2,t79135),(6,t79136),(8,t79137)])
theorem t43216_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,0,8,0,6,5] [] [] t43216 = true := by
  dsimp only [t43216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79134_ok,t79135_ok,t79136_ok,t79137_ok]
  decide +kernel
def t43215 : CertTree := (.conflictDup 1 3 9 11)
theorem t43215_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,0,8,0,6,5] [] [] t43215 = true := by
  decide +kernel
def t43214 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t43214_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,0,8,0,6,5] [9] [] t43214 = true := by
  decide +kernel
def t43213 : CertTree := (.conflictDup 5 7 8 10)
theorem t43213_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,8,0,9,6,5] [] [] t43213 = true := by
  decide +kernel
def t43212 : CertTree := (.branch false t79130 [(2,t79131),(4,t79132),(8,t79133)])
theorem t43212_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,8,9,0,6,5] [] [] t43212 = true := by
  dsimp only [t43212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79130_ok,t79131_ok,t79132_ok,t79133_ok]
  decide +kernel
def t43211 : CertTree := (.branch false t79126 [(2,t79127),(7,t79128),(8,t79129)])
theorem t43211_ok : checkTreeNode 12 85 10 [1,2,0,4,9,7,8,0,0,6,5] [] [] t43211 = true := by
  dsimp only [t43211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79126_ok,t79127_ok,t79128_ok,t79129_ok]
  decide +kernel
def t43210 : CertTree := (.conflictDup 1 3 9 11)
theorem t43210_ok : checkTreeNode 12 85 10 [1,2,9,4,0,7,8,0,0,6,5] [] [] t43210 = true := by
  decide +kernel
def t43209 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t43209_ok : checkTreeNode 12 85 10 [1,2,0,4,0,7,8,0,0,6,5] [9] [] t43209 = true := by
  decide +kernel
def t43208 : CertTree := (.conflictDup 4 6 8 10)
theorem t43208_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,0,0,9,6,5] [] [] t43208 = true := by
  decide +kernel
def t43207 : CertTree := (.branch false t79122 [(2,t79123),(6,t79124),(8,t79125)])
theorem t43207_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,0,9,0,6,5] [] [] t43207 = true := by
  dsimp only [t43207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79122_ok,t79123_ok,t79124_ok,t79125_ok]
  decide +kernel
def t43206 : CertTree := (.branch false t79118 [(2,t79119),(7,t79120),(8,t79121)])
theorem t43206_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,9,0,0,6,5] [] [] t43206 = true := by
  dsimp only [t43206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t79118_ok,t79119_ok,t79120_ok,t79121_ok]
  decide +kernel
def t43205 : CertTree := (.conflictDup 1 3 9 11)
theorem t43205_ok : checkTreeNode 12 85 10 [1,2,9,4,8,7,0,0,0,6,5] [] [] t43205 = true := by
  decide +kernel
def t43204 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t43204_ok : checkTreeNode 12 85 10 [1,2,0,4,8,7,0,0,0,6,5] [9] [] t43204 = true := by
  decide +kernel
def t21758 : CertTree := (.branch false t43279 [(2,t43280),(4,t43281),(5,t43282),(6,t43283)])
theorem t21758_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,8,7,6,5] [] [] t21758 = true := by
  dsimp only [t21758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43279_ok,t43280_ok,t43281_ok,t43282_ok,t43283_ok]
  decide +kernel
def t21757 : CertTree := (.branch false t43274 [(2,t43275),(4,t43276),(5,t43277),(7,t43278)])
theorem t21757_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,8,0,7,6,5] [] [] t21757 = true := by
  dsimp only [t21757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43274_ok,t43275_ok,t43276_ok,t43277_ok,t43278_ok]
  decide +kernel
def t21756 : CertTree := (.branch false t43269 [(2,t43270),(4,t43271),(6,t43272),(7,t43273)])
theorem t21756_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,0,0,7,6,5] [] [] t21756 = true := by
  dsimp only [t21756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43269_ok,t43270_ok,t43271_ok,t43272_ok,t43273_ok]
  decide +kernel
def t21755 : CertTree := (.branch false t43264 [(2,t43265),(5,t43266),(6,t43267),(7,t43268)])
theorem t21755_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,0,0,7,6,5] [] [] t21755 = true := by
  dsimp only [t21755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43264_ok,t43265_ok,t43266_ok,t43267_ok,t43268_ok]
  decide +kernel
def t21754 : CertTree := (.conflictDup 0 3 9 11)
theorem t21754_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,0,0,7,6,5] [] [] t21754 = true := by
  decide +kernel
def t21753 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t21753_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,0,7,6,5] [8] [] t21753 = true := by
  decide +kernel
def t21752 : CertTree := (.branch false t43259 [(2,t43260),(4,t43261),(5,t43262),(6,t43263)])
theorem t21752_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,7,8,6,5] [] [] t21752 = true := by
  dsimp only [t21752, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43259_ok,t43260_ok,t43261_ok,t43262_ok,t43263_ok]
  decide +kernel
def t21751 : CertTree := (.branch false t43254 [(2,t43255),(4,t43256),(5,t43257),(8,t43258)])
theorem t21751_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,8,7,0,6,5] [] [] t21751 = true := by
  dsimp only [t21751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43254_ok,t43255_ok,t43256_ok,t43257_ok,t43258_ok]
  decide +kernel
def t21750 : CertTree := (.branch false t43249 [(2,t43250),(4,t43251),(6,t43252),(8,t43253)])
theorem t21750_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,0,7,0,6,5] [] [] t21750 = true := by
  dsimp only [t21750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43249_ok,t43250_ok,t43251_ok,t43252_ok,t43253_ok]
  decide +kernel
def t21749 : CertTree := (.branch false t43244 [(2,t43245),(5,t43246),(6,t43247),(8,t43248)])
theorem t21749_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,0,7,0,6,5] [] [] t21749 = true := by
  dsimp only [t21749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43244_ok,t43245_ok,t43246_ok,t43247_ok,t43248_ok]
  decide +kernel
def t21748 : CertTree := (.conflictDup 0 3 9 11)
theorem t21748_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,0,7,0,6,5] [] [] t21748 = true := by
  decide +kernel
def t21747 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t21747_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,0,7,0,6,5] [8] [] t21747 = true := by
  decide +kernel
def t21746 : CertTree := (.branch false t43239 [(2,t43240),(4,t43241),(5,t43242),(7,t43243)])
theorem t21746_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,7,0,8,6,5] [] [] t21746 = true := by
  dsimp only [t21746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43239_ok,t43240_ok,t43241_ok,t43242_ok,t43243_ok]
  decide +kernel
def t21745 : CertTree := (.branch false t43234 [(2,t43235),(4,t43236),(5,t43237),(8,t43238)])
theorem t21745_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,7,8,0,6,5] [] [] t21745 = true := by
  dsimp only [t21745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43234_ok,t43235_ok,t43236_ok,t43237_ok,t43238_ok]
  decide +kernel
def t21744 : CertTree := (.branch false t43229 [(2,t43230),(4,t43231),(7,t43232),(8,t43233)])
theorem t21744_ok : checkTreeNode 12 85 9 [1,2,0,4,0,8,7,0,0,6,5] [] [] t21744 = true := by
  dsimp only [t21744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43229_ok,t43230_ok,t43231_ok,t43232_ok,t43233_ok]
  decide +kernel
def t21743 : CertTree := (.branch false t43224 [(2,t43225),(5,t43226),(7,t43227),(8,t43228)])
theorem t21743_ok : checkTreeNode 12 85 9 [1,2,0,4,8,0,7,0,0,6,5] [] [] t21743 = true := by
  dsimp only [t21743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43224_ok,t43225_ok,t43226_ok,t43227_ok,t43228_ok]
  decide +kernel
def t21742 : CertTree := (.conflictDup 0 3 9 11)
theorem t21742_ok : checkTreeNode 12 85 9 [1,2,8,4,0,0,7,0,0,6,5] [] [] t21742 = true := by
  decide +kernel
def t21741 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t21741_ok : checkTreeNode 12 85 9 [1,2,0,4,0,0,7,0,0,6,5] [8] [] t21741 = true := by
  decide +kernel
def t21740 : CertTree := (.branch false t43219 [(2,t43220),(4,t43221),(6,t43222),(7,t43223)])
theorem t21740_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,0,8,6,5] [] [] t21740 = true := by
  dsimp only [t21740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43219_ok,t43220_ok,t43221_ok,t43222_ok,t43223_ok]
  decide +kernel
def t21739 : CertTree := (.branch false t43214 [(2,t43215),(4,t43216),(6,t43217),(8,t43218)])
theorem t21739_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,8,0,6,5] [] [] t21739 = true := by
  dsimp only [t21739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43214_ok,t43215_ok,t43216_ok,t43217_ok,t43218_ok]
  decide +kernel
def t21738 : CertTree := (.branch false t43209 [(2,t43210),(4,t43211),(7,t43212),(8,t43213)])
theorem t21738_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,8,0,0,6,5] [] [] t21738 = true := by
  dsimp only [t21738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43209_ok,t43210_ok,t43211_ok,t43212_ok,t43213_ok]
  decide +kernel
def t21737 : CertTree := (.branch false t43204 [(2,t43205),(6,t43206),(7,t43207),(8,t43208)])
theorem t21737_ok : checkTreeNode 12 85 9 [1,2,0,4,8,7,0,0,0,6,5] [] [] t21737 = true := by
  dsimp only [t21737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43204_ok,t43205_ok,t43206_ok,t43207_ok,t43208_ok]
  decide +kernel
def t21736 : CertTree := (.conflictDup 0 3 9 11)
theorem t21736_ok : checkTreeNode 12 85 9 [1,2,8,4,0,7,0,0,0,6,5] [] [] t21736 = true := by
  decide +kernel
def t21735 : CertTree := (.dual 48 [(2,p 0x175d724e622394834518828c2),(1,p 0x175d320e61e31482c418820c2),(2,p 0x175d120e61e314824418820c2),(3,p 0x174511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t21735_ok : checkTreeNode 12 85 9 [1,2,0,4,0,7,0,0,0,6,5] [8] [] t21735 = true := by
  decide +kernel
def t10503 : CertTree := (.branch false t21753 [(2,t21754),(4,t21755),(5,t21756),(6,t21757),(7,t21758)])
theorem t10503_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,0,7,6,5] [] [] t10503 = true := by
  dsimp only [t10503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21753_ok,t21754_ok,t21755_ok,t21756_ok,t21757_ok,t21758_ok]
  decide +kernel
def t10502 : CertTree := (.branch false t21747 [(2,t21748),(4,t21749),(5,t21750),(6,t21751),(8,t21752)])
theorem t10502_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,7,0,6,5] [] [] t10502 = true := by
  dsimp only [t10502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21747_ok,t21748_ok,t21749_ok,t21750_ok,t21751_ok,t21752_ok]
  decide +kernel
def t10501 : CertTree := (.branch false t21741 [(2,t21742),(4,t21743),(5,t21744),(7,t21745),(8,t21746)])
theorem t10501_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,7,0,0,6,5] [] [] t10501 = true := by
  dsimp only [t10501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21741_ok,t21742_ok,t21743_ok,t21744_ok,t21745_ok,t21746_ok]
  decide +kernel
def t10500 : CertTree := (.branch false t21735 [(2,t21736),(4,t21737),(6,t21738),(7,t21739),(8,t21740)])
theorem t10500_ok : checkTreeNode 12 85 8 [1,2,0,4,0,7,0,0,0,6,5] [] [] t10500 = true := by
  dsimp only [t10500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21735_ok,t21736_ok,t21737_ok,t21738_ok,t21739_ok,t21740_ok]
  decide +kernel
def t10499 : CertTree := (.conflictDup 3 5 9 11)
theorem t10499_ok : checkTreeNode 12 85 8 [1,2,0,4,7,0,0,0,0,6,5] [] [] t10499 = true := by
  decide +kernel
def t10498 : CertTree := (.conflictDup 2 4 9 11)
theorem t10498_ok : checkTreeNode 12 85 8 [1,2,7,4,0,0,0,0,0,6,5] [] [] t10498 = true := by
  decide +kernel
def t10497 : CertTree := (.dual 48 [(2,p 0x2ebae9a2394834518828c2),(1,p 0x2eba689e31482c418820c2),(2,p 0x2eba289e314824418820c2),(3,p 0x2e8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t10497_ok : checkTreeNode 12 85 8 [1,2,0,4,0,0,0,0,0,6,5] [7] [] t10497 = true := by
  decide +kernel
def t4318 : CertTree := (.dual 10003 [(526,p 0x5d75d5448314398834518828c2),(527,p 0x5d75d344731439882c518828c2),(1579,p 0xba689e318c),(526,p 0x4a52)] [])
theorem t4318_ok : checkTreeNode 12 85 7 [1,2,0,6,4,0,0,0,0,0,5] [] [] t4318 = true := by
  decide +kernel
def t4317 : CertTree := (.dual 10001 [(909,p 0x5d75d344831468a41852082902),(455,p 0x175d344f1cc5162906),(909,p 0x2e9a279a318a),(454,p 0x2e9a239ce),(455,p 0x94a439ce)] [])
theorem t4317_ok : checkTreeNode 12 85 7 [1,2,6,0,4,0,0,0,0,0,5] [] [] t4317 = true := by
  decide +kernel
def t4316 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t4316_ok : checkTreeNode 12 85 7 [1,2,0,0,4,0,0,0,0,0,5] [6] [] t4316 = true := by
  decide +kernel
def t4275 : CertTree := (.branch false t10497 [(2,t10498),(4,t10499),(5,t10500),(6,t10501),(7,t10502),(8,t10503)])
theorem t4275_ok : checkTreeNode 12 85 7 [1,2,0,4,0,0,0,0,0,6,5] [] [] t4275 = true := by
  dsimp only [t4275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10497_ok,t10498_ok,t10499_ok,t10500_ok,t10501_ok,t10502_ok,t10503_ok]
  decide +kernel
end Pure12L85
