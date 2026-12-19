import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203435 : CertTree := (.conflictDup 1 4 7 9)
theorem t203435_ok : checkTreeNode 12 85 15 [1,4,12,9,0,7,3,14,11,2,6] [] [] t203435 = true := by
  decide +kernel
def t203434 : CertTree := (.conflictDup 2 4 4 6)
theorem t203434_ok : checkTreeNode 12 85 15 [1,4,12,9,14,7,3,0,11,2,6] [] [] t203434 = true := by
  decide +kernel
def t203433 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t203433_ok : checkTreeNode 12 85 15 [1,4,12,9,0,7,3,0,11,2,6] [14] [] t203433 = true := by
  decide +kernel
def t203432 : CertTree := (.conflictDup 5 8 8 11)
theorem t203432_ok : checkTreeNode 12 85 15 [1,4,0,11,7,10,3,9,14,2,6] [] [] t203432 = true := by
  decide +kernel
def t203431 : CertTree := (.conflictDup 1 4 4 8)
theorem t203431_ok : checkTreeNode 12 85 15 [1,4,14,11,7,10,3,9,0,2,6] [] [] t203431 = true := by
  decide +kernel
def t203430 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203430_ok : checkTreeNode 12 85 15 [1,4,0,11,7,10,3,9,0,2,6] [14] [] t203430 = true := by
  decide +kernel
def t203429 : CertTree := (.conflictDup 5 8 8 11)
theorem t203429_ok : checkTreeNode 12 85 15 [1,4,0,11,7,9,3,10,14,2,6] [] [] t203429 = true := by
  decide +kernel
def t203428 : CertTree := (.conflictDup 1 4 4 8)
theorem t203428_ok : checkTreeNode 12 85 15 [1,4,14,11,7,9,3,10,0,2,6] [] [] t203428 = true := by
  decide +kernel
def t203427 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203427_ok : checkTreeNode 12 85 15 [1,4,0,11,7,9,3,10,0,2,6] [14] [] t203427 = true := by
  decide +kernel
def t203426 : CertTree := (.conflictDup 6 8 8 11)
theorem t203426_ok : checkTreeNode 12 85 15 [1,4,0,7,12,10,3,14,9,2,6] [] [] t203426 = true := by
  decide +kernel
def t203425 : CertTree := (.conflictDup 1 4 4 7)
theorem t203425_ok : checkTreeNode 12 85 15 [1,4,14,7,12,10,3,0,9,2,6] [] [] t203425 = true := by
  decide +kernel
def t203424 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t203424_ok : checkTreeNode 12 85 15 [1,4,0,7,12,10,3,0,9,2,6] [14] [] t203424 = true := by
  decide +kernel
def t203423 : CertTree := (.conflictDup 5 8 8 11)
theorem t203423_ok : checkTreeNode 12 85 15 [1,4,0,7,11,10,3,9,14,2,6] [] [] t203423 = true := by
  decide +kernel
def t203422 : CertTree := (.conflictDup 2 4 4 6)
theorem t203422_ok : checkTreeNode 12 85 15 [1,4,14,7,11,10,3,9,0,2,6] [] [] t203422 = true := by
  decide +kernel
def t203421 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203421_ok : checkTreeNode 12 85 15 [1,4,0,7,11,10,3,9,0,2,6] [14] [] t203421 = true := by
  decide +kernel
def t203420 : CertTree := (.conflictDup 5 8 8 11)
theorem t203420_ok : checkTreeNode 12 85 15 [1,4,0,7,11,9,3,10,14,2,6] [] [] t203420 = true := by
  decide +kernel
def t203419 : CertTree := (.conflictDup 1 3 3 5)
theorem t203419_ok : checkTreeNode 12 85 15 [1,4,14,7,11,9,3,10,0,2,6] [] [] t203419 = true := by
  decide +kernel
def t203418 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203418_ok : checkTreeNode 12 85 15 [1,4,0,7,11,9,3,10,0,2,6] [14] [] t203418 = true := by
  decide +kernel
def t190800 : CertTree := (.conflictDup 6 8 8 10)
theorem t190800_ok : checkTreeNode 12 85 14 [1,4,0,11,9,7,3,12,13,2,6] [] [] t190800 = true := by
  decide +kernel
def t190799 : CertTree := (.dual 2 [(1,p 0x5252)] [])
theorem t190799_ok : checkTreeNode 12 85 14 [1,4,13,11,9,7,3,12,0,2,6] [] [] t190799 = true := by
  decide +kernel
def t190798 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190798_ok : checkTreeNode 12 85 14 [1,4,0,11,9,7,3,12,0,2,6] [13] [] t190798 = true := by
  decide +kernel
def t190797 : CertTree := (.branch false t203433 [(4,t203434),(7,t203435)])
theorem t190797_ok : checkTreeNode 12 85 14 [1,4,12,9,0,7,3,0,11,2,6] [] [] t190797 = true := by
  dsimp only [t190797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203433_ok,t203434_ok,t203435_ok]
  decide +kernel
def t190796 : CertTree := (.conflictDup 4 7 8 11)
theorem t190796_ok : checkTreeNode 12 85 14 [1,4,0,9,11,7,3,12,13,2,6] [] [] t190796 = true := by
  decide +kernel
def t190795 : CertTree := (.conflictDup 2 4 5 8)
theorem t190795_ok : checkTreeNode 12 85 14 [1,4,13,9,11,7,3,12,0,2,6] [] [] t190795 = true := by
  decide +kernel
def t190794 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190794_ok : checkTreeNode 12 85 14 [1,4,0,9,11,7,3,12,0,2,6] [13] [] t190794 = true := by
  decide +kernel
def t190793 : CertTree := (.branch false t203430 [(2,t203431),(8,t203432)])
theorem t190793_ok : checkTreeNode 12 85 14 [1,4,0,11,7,10,3,9,0,2,6] [] [] t190793 = true := by
  dsimp only [t190793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203430_ok,t203431_ok,t203432_ok]
  decide +kernel
def t190792 : CertTree := (.branch false t203427 [(2,t203428),(8,t203429)])
theorem t190792_ok : checkTreeNode 12 85 14 [1,4,0,11,7,9,3,10,0,2,6] [] [] t190792 = true := by
  dsimp only [t190792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203427_ok,t203428_ok,t203429_ok]
  decide +kernel
def t190791 : CertTree := (.conflictDup 3 6 7 10)
theorem t190791_ok : checkTreeNode 12 85 14 [1,4,0,10,7,9,3,11,13,2,6] [] [] t190791 = true := by
  decide +kernel
def t190790 : CertTree := (.conflictDup 2 4 5 8)
theorem t190790_ok : checkTreeNode 12 85 14 [1,4,13,10,7,9,3,11,0,2,6] [] [] t190790 = true := by
  decide +kernel
def t190789 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190789_ok : checkTreeNode 12 85 14 [1,4,0,10,7,9,3,11,0,2,6] [13] [] t190789 = true := by
  decide +kernel
def t190788 : CertTree := (.branch false t203424 [(2,t203425),(7,t203426)])
theorem t190788_ok : checkTreeNode 12 85 14 [1,4,0,7,12,10,3,0,9,2,6] [] [] t190788 = true := by
  dsimp only [t190788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203424_ok,t203425_ok,t203426_ok]
  decide +kernel
def t190787 : CertTree := (.branch false t203421 [(2,t203422),(8,t203423)])
theorem t190787_ok : checkTreeNode 12 85 14 [1,4,0,7,11,10,3,9,0,2,6] [] [] t190787 = true := by
  dsimp only [t190787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203421_ok,t203422_ok,t203423_ok]
  decide +kernel
def t190786 : CertTree := (.branch false t203418 [(2,t203419),(8,t203420)])
theorem t190786_ok : checkTreeNode 12 85 14 [1,4,0,7,11,9,3,10,0,2,6] [] [] t190786 = true := by
  dsimp only [t190786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203418_ok,t203419_ok,t203420_ok]
  decide +kernel
def t190785 : CertTree := (.conflictDup 3 6 7 10)
theorem t190785_ok : checkTreeNode 12 85 14 [1,4,0,7,10,9,3,11,13,2,6] [] [] t190785 = true := by
  decide +kernel
def t190784 : CertTree := (.conflictDup 1 3 3 5)
theorem t190784_ok : checkTreeNode 12 85 14 [1,4,13,7,10,9,3,11,0,2,6] [] [] t190784 = true := by
  decide +kernel
def t190783 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190783_ok : checkTreeNode 12 85 14 [1,4,0,7,10,9,3,11,0,2,6] [13] [] t190783 = true := by
  decide +kernel
def t190782 : CertTree := (.conflictDup 4 7 7 9)
theorem t190782_ok : checkTreeNode 12 85 14 [1,4,0,7,9,11,3,13,10,2,6] [] [] t190782 = true := by
  decide +kernel
def t190781 : CertTree := (.conflictDup 0 3 8 11)
theorem t190781_ok : checkTreeNode 12 85 14 [1,4,13,7,9,11,3,0,10,2,6] [] [] t190781 = true := by
  decide +kernel
def t190780 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t190780_ok : checkTreeNode 12 85 14 [1,4,0,7,9,11,3,0,10,2,6] [13] [] t190780 = true := by
  decide +kernel
def t165743 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t165743_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,3,7,12,2,6] [] [] t165743 = true := by
  decide +kernel
def t165742 : CertTree := (.conflictDup 1 3 5 7)
theorem t165742_ok : checkTreeNode 12 85 13 [1,4,11,0,9,12,3,7,0,2,6] [] [] t165742 = true := by
  decide +kernel
def t165741 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988)] [])
theorem t165741_ok : checkTreeNode 12 85 13 [1,4,11,12,9,0,3,7,0,2,6] [] [] t165741 = true := by
  decide +kernel
def t165740 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t165740_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,3,7,0,2,6] [12] [] t165740 = true := by
  decide +kernel
def t165739 : CertTree := (.conflictDup 3 5 8 11)
theorem t165739_ok : checkTreeNode 12 85 13 [1,4,0,11,9,7,3,0,12,2,6] [] [] t165739 = true := by
  decide +kernel
def t165738 : CertTree := (.branch false t190798 [(2,t190799),(8,t190800)])
theorem t165738_ok : checkTreeNode 12 85 13 [1,4,0,11,9,7,3,12,0,2,6] [] [] t165738 = true := by
  dsimp only [t165738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190798_ok,t190799_ok,t190800_ok]
  decide +kernel
def t165737 : CertTree := (.conflictDup 1 3 4 6)
theorem t165737_ok : checkTreeNode 12 85 13 [1,4,12,11,9,7,3,0,0,2,6] [] [] t165737 = true := by
  decide +kernel
def t165736 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165736_ok : checkTreeNode 12 85 13 [1,4,0,11,9,7,3,0,0,2,6] [12] [] t165736 = true := by
  decide +kernel
def t165735 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t165735_ok : checkTreeNode 12 85 13 [1,4,0,9,0,7,3,12,11,2,6] [] [] t165735 = true := by
  decide +kernel
def t165734 : CertTree := (.conflictDup 4 6 8 11)
theorem t165734_ok : checkTreeNode 12 85 13 [1,4,0,9,12,7,3,0,11,2,6] [] [] t165734 = true := by
  decide +kernel
def t165733 : CertTree := (.advance 8 10 t190797)
theorem t165733_ok : checkTreeNode 12 85 13 [1,4,12,9,0,7,3,0,11,2,6] [] [] t165733 = true := by
  dsimp only [t165733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190797_ok]
  decide +kernel
def t165732 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165732_ok : checkTreeNode 12 85 13 [1,4,0,9,0,7,3,0,11,2,6] [12] [] t165732 = true := by
  decide +kernel
def t165731 : CertTree := (.conflictDup 6 8 8 10)
theorem t165731_ok : checkTreeNode 12 85 13 [1,4,0,9,0,7,3,11,12,2,6] [] [] t165731 = true := by
  decide +kernel
def t165730 : CertTree := (.conflictDup 3 5 5 8)
theorem t165730_ok : checkTreeNode 12 85 13 [1,4,0,9,12,7,3,11,0,2,6] [] [] t165730 = true := by
  decide +kernel
def t165729 : CertTree := (.conflictDup 2 4 5 8)
theorem t165729_ok : checkTreeNode 12 85 13 [1,4,12,9,0,7,3,11,0,2,6] [] [] t165729 = true := by
  decide +kernel
def t165728 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t165728_ok : checkTreeNode 12 85 13 [1,4,0,9,0,7,3,11,0,2,6] [12] [] t165728 = true := by
  decide +kernel
def t165727 : CertTree := (.conflictDup 3 5 8 11)
theorem t165727_ok : checkTreeNode 12 85 13 [1,4,0,9,11,7,3,0,12,2,6] [] [] t165727 = true := by
  decide +kernel
def t165726 : CertTree := (.branch false t190794 [(2,t190795),(8,t190796)])
theorem t165726_ok : checkTreeNode 12 85 13 [1,4,0,9,11,7,3,12,0,2,6] [] [] t165726 = true := by
  dsimp only [t165726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190794_ok,t190795_ok,t190796_ok]
  decide +kernel
def t165725 : CertTree := (.conflictDup 2 4 4 7)
theorem t165725_ok : checkTreeNode 12 85 13 [1,4,12,9,11,7,3,0,0,2,6] [] [] t165725 = true := by
  decide +kernel
def t165724 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165724_ok : checkTreeNode 12 85 13 [1,4,0,9,11,7,3,0,0,2,6] [12] [] t165724 = true := by
  decide +kernel
def t165723 : CertTree := (.conflictDup 2 4 8 11)
theorem t165723_ok : checkTreeNode 12 85 13 [1,4,11,9,0,7,3,0,12,2,6] [] [] t165723 = true := by
  decide +kernel
def t165722 : CertTree := (.conflictDup 1 3 6 8)
theorem t165722_ok : checkTreeNode 12 85 13 [1,4,11,9,0,7,3,12,0,2,6] [] [] t165722 = true := by
  decide +kernel
def t165721 : CertTree := (.dual 3 [(1,p 0x1744841c420c)] [])
theorem t165721_ok : checkTreeNode 12 85 13 [1,4,11,9,12,7,3,0,0,2,6] [] [] t165721 = true := by
  decide +kernel
def t165720 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t165720_ok : checkTreeNode 12 85 13 [1,4,11,9,0,7,3,0,0,2,6] [12] [] t165720 = true := by
  decide +kernel
def t165719 : CertTree := (.advance 5 7 t190793)
theorem t165719_ok : checkTreeNode 12 85 13 [1,4,0,11,7,10,3,9,0,2,6] [] [] t165719 = true := by
  dsimp only [t165719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190793_ok]
  decide +kernel
def t165718 : CertTree := (.advance 6 8 t190792)
theorem t165718_ok : checkTreeNode 12 85 13 [1,4,0,11,7,9,3,10,0,2,6] [] [] t165718 = true := by
  dsimp only [t165718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190792_ok]
  decide +kernel
def t165717 : CertTree := (.branch false t190789 [(2,t190790),(8,t190791)])
theorem t165717_ok : checkTreeNode 12 85 13 [1,4,0,10,7,9,3,11,0,2,6] [] [] t165717 = true := by
  dsimp only [t165717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190789_ok,t190790_ok,t190791_ok]
  decide +kernel
def t165716 : CertTree := (.conflictDup 4 7 8 11)
theorem t165716_ok : checkTreeNode 12 85 13 [1,4,0,9,7,10,3,11,12,2,6] [] [] t165716 = true := by
  decide +kernel
def t165715 : CertTree := (.conflictDup 0 3 4 6)
theorem t165715_ok : checkTreeNode 12 85 13 [1,4,12,9,7,10,3,11,0,2,6] [] [] t165715 = true := by
  decide +kernel
def t165714 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165714_ok : checkTreeNode 12 85 13 [1,4,0,9,7,10,3,11,0,2,6] [12] [] t165714 = true := by
  decide +kernel
def t165713 : CertTree := (.dual 8 [(1,p 0x2239482c418820c2)] [])
theorem t165713_ok : checkTreeNode 12 85 13 [1,4,0,7,0,10,3,12,9,2,6] [] [] t165713 = true := by
  decide +kernel
def t165712 : CertTree := (.advance 5 7 t190788)
theorem t165712_ok : checkTreeNode 12 85 13 [1,4,0,7,12,10,3,0,9,2,6] [] [] t165712 = true := by
  dsimp only [t165712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190788_ok]
  decide +kernel
def t165711 : CertTree := (.conflictDup 0 3 8 11)
theorem t165711_ok : checkTreeNode 12 85 13 [1,4,12,7,0,10,3,0,9,2,6] [] [] t165711 = true := by
  decide +kernel
def t165710 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t165710_ok : checkTreeNode 12 85 13 [1,4,0,7,0,10,3,0,9,2,6] [12] [] t165710 = true := by
  decide +kernel
def t165709 : CertTree := (.advance 5 7 t190787)
theorem t165709_ok : checkTreeNode 12 85 13 [1,4,0,7,11,10,3,9,0,2,6] [] [] t165709 = true := by
  dsimp only [t165709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190787_ok]
  decide +kernel
def t165708 : CertTree := (.advance 6 8 t190786)
theorem t165708_ok : checkTreeNode 12 85 13 [1,4,0,7,11,9,3,10,0,2,6] [] [] t165708 = true := by
  dsimp only [t165708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190786_ok]
  decide +kernel
def t165707 : CertTree := (.branch false t190783 [(2,t190784),(8,t190785)])
theorem t165707_ok : checkTreeNode 12 85 13 [1,4,0,7,10,9,3,11,0,2,6] [] [] t165707 = true := by
  dsimp only [t165707, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190783_ok,t190784_ok,t190785_ok]
  decide +kernel
def t165706 : CertTree := (.branch false t190780 [(2,t190781),(7,t190782)])
theorem t165706_ok : checkTreeNode 12 85 13 [1,4,0,7,9,11,3,0,10,2,6] [] [] t165706 = true := by
  dsimp only [t165706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190780_ok,t190781_ok,t190782_ok]
  decide +kernel
def t165705 : CertTree := (.conflictDup 6 8 8 10)
theorem t165705_ok : checkTreeNode 12 85 13 [1,4,0,7,9,10,3,11,12,2,6] [] [] t165705 = true := by
  decide +kernel
def t165704 : CertTree := (.conflictDup 0 4 5 8)
theorem t165704_ok : checkTreeNode 12 85 13 [1,4,12,7,9,10,3,11,0,2,6] [] [] t165704 = true := by
  decide +kernel
def t165703 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t165703_ok : checkTreeNode 12 85 13 [1,4,0,7,9,10,3,11,0,2,6] [12] [] t165703 = true := by
  decide +kernel
def t129319 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129319_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,3,7,11,2,6] [] [] t129319 = true := by
  decide +kernel
def t129318 : CertTree := (.dual 11 [(1,p 0x2e5a502d2714930f2c518828c2),(1,p 0x1218c6)] [])
theorem t129318_ok : checkTreeNode 12 85 12 [1,4,0,0,9,11,3,7,0,2,6] [] [] t129318 = true := by
  decide +kernel
def t129317 : CertTree := (.dual 10 [(1,p 0x5cb4a05a4e4c831439882c518828c2),(1,p 0x631818c6)] [])
theorem t129317_ok : checkTreeNode 12 85 12 [1,4,0,11,9,0,3,7,0,2,6] [] [] t129317 = true := by
  decide +kernel
def t129316 : CertTree := (.branch false t165740 [(3,t165741),(5,t165742),(8,t165743)])
theorem t129316_ok : checkTreeNode 12 85 12 [1,4,11,0,9,0,3,7,0,2,6] [] [] t129316 = true := by
  dsimp only [t129316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165740_ok,t165741_ok,t165742_ok,t165743_ok]
  decide +kernel
def t129315 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t129315_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,3,7,0,2,6] [11] [] t129315 = true := by
  decide +kernel
def t129314 : CertTree := (.conflictDup 4 7 8 11)
theorem t129314_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,3,0,11,2,6] [] [] t129314 = true := by
  decide +kernel
def t129313 : CertTree := (.dual 3 [(1,p 0x16948b1c318818c2)] [])
theorem t129313_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,3,11,0,2,6] [] [] t129313 = true := by
  decide +kernel
def t129312 : CertTree := (.branch false t165736 [(2,t165737),(7,t165738),(8,t165739)])
theorem t129312_ok : checkTreeNode 12 85 12 [1,4,0,11,9,7,3,0,0,2,6] [] [] t129312 = true := by
  dsimp only [t129312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165736_ok,t165737_ok,t165738_ok,t165739_ok]
  decide +kernel
def t129311 : CertTree := (.conflictDup 0 3 4 6)
theorem t129311_ok : checkTreeNode 12 85 12 [1,4,11,0,9,7,3,0,0,2,6] [] [] t129311 = true := by
  decide +kernel
def t129310 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t129310_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,3,0,0,2,6] [11] [] t129310 = true := by
  decide +kernel
def t129309 : CertTree := (.branch false t165732 [(2,t165733),(4,t165734),(7,t165735)])
theorem t129309_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,3,0,11,2,6] [] [] t129309 = true := by
  dsimp only [t129309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165732_ok,t165733_ok,t165734_ok,t165735_ok]
  decide +kernel
def t129308 : CertTree := (.branch false t165728 [(2,t165729),(4,t165730),(8,t165731)])
theorem t129308_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,3,11,0,2,6] [] [] t129308 = true := by
  dsimp only [t129308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165728_ok,t165729_ok,t165730_ok,t165731_ok]
  decide +kernel
def t129307 : CertTree := (.branch false t165724 [(2,t165725),(7,t165726),(8,t165727)])
theorem t129307_ok : checkTreeNode 12 85 12 [1,4,0,9,11,7,3,0,0,2,6] [] [] t129307 = true := by
  dsimp only [t129307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165724_ok,t165725_ok,t165726_ok,t165727_ok]
  decide +kernel
def t129306 : CertTree := (.branch false t165720 [(4,t165721),(7,t165722),(8,t165723)])
theorem t129306_ok : checkTreeNode 12 85 12 [1,4,11,9,0,7,3,0,0,2,6] [] [] t129306 = true := by
  dsimp only [t129306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165720_ok,t165721_ok,t165722_ok,t165723_ok]
  decide +kernel
def t129305 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t129305_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,3,0,0,2,6] [11] [] t129305 = true := by
  decide +kernel
def t129304 : CertTree := (.conflictDup 5 7 8 10)
theorem t129304_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,3,9,11,2,6] [] [] t129304 = true := by
  decide +kernel
def t129303 : CertTree := (.advance 6 8 t165719)
theorem t129303_ok : checkTreeNode 12 85 12 [1,4,0,11,7,10,3,9,0,2,6] [] [] t129303 = true := by
  dsimp only [t129303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165719_ok]
  decide +kernel
def t129302 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t129302_ok : checkTreeNode 12 85 12 [1,4,11,0,7,10,3,9,0,2,6] [] [] t129302 = true := by
  decide +kernel
def t129301 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129301_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,3,9,0,2,6] [11] [] t129301 = true := by
  decide +kernel
def t129300 : CertTree := (.dual 10003 [(667,p 0x44731468a41852082902),(2000,p 0x3c63142908)] [])
theorem t129300_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,3,9,11,2,6] [] [] t129300 = true := by
  decide +kernel
def t129299 : CertTree := (.conflictDup 1 3 5 7)
theorem t129299_ok : checkTreeNode 12 85 12 [1,4,10,0,7,11,3,9,0,2,6] [] [] t129299 = true := by
  decide +kernel
def t129298 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t129298_ok : checkTreeNode 12 85 12 [1,4,10,11,7,0,3,9,0,2,6] [] [] t129298 = true := by
  decide +kernel
def t129297 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t129297_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,3,9,0,2,6] [11] [] t129297 = true := by
  decide +kernel
def t129296 : CertTree := (.conflictDup 4 7 8 11)
theorem t129296_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,3,10,11,2,6] [] [] t129296 = true := by
  decide +kernel
def t129295 : CertTree := (.advance 5 7 t165718)
theorem t129295_ok : checkTreeNode 12 85 12 [1,4,0,11,7,9,3,10,0,2,6] [] [] t129295 = true := by
  dsimp only [t129295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165718_ok]
  decide +kernel
def t129294 : CertTree := (.conflictDup 0 3 4 6)
theorem t129294_ok : checkTreeNode 12 85 12 [1,4,11,0,7,9,3,10,0,2,6] [] [] t129294 = true := by
  decide +kernel
def t129293 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t129293_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,3,10,0,2,6] [11] [] t129293 = true := by
  decide +kernel
def t129292 : CertTree := (.conflictDup 4 7 8 11)
theorem t129292_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,3,0,11,2,6] [] [] t129292 = true := by
  decide +kernel
def t129291 : CertTree := (.advance 5 7 t165717)
theorem t129291_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,3,11,0,2,6] [] [] t129291 = true := by
  dsimp only [t129291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165717_ok]
  decide +kernel
def t129290 : CertTree := (.conflictDup 0 3 4 6)
theorem t129290_ok : checkTreeNode 12 85 12 [1,4,11,10,7,9,3,0,0,2,6] [] [] t129290 = true := by
  decide +kernel
def t129289 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129289_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,3,0,0,2,6] [11] [] t129289 = true := by
  decide +kernel
def t129288 : CertTree := (.dual 10000 [(556,p 0x54831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t129288_ok : checkTreeNode 12 85 12 [1,4,0,9,7,0,3,11,10,2,6] [] [] t129288 = true := by
  decide +kernel
def t129287 : CertTree := (.conflictDup 4 6 8 11)
theorem t129287_ok : checkTreeNode 12 85 12 [1,4,0,9,7,11,3,0,10,2,6] [] [] t129287 = true := by
  decide +kernel
def t129286 : CertTree := (.conflictDup 0 3 3 5)
theorem t129286_ok : checkTreeNode 12 85 12 [1,4,11,9,7,0,3,0,10,2,6] [] [] t129286 = true := by
  decide +kernel
def t129285 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t129285_ok : checkTreeNode 12 85 12 [1,4,0,9,7,0,3,0,10,2,6] [11] [] t129285 = true := by
  decide +kernel
def t129284 : CertTree := (.conflictDup 5 7 8 10)
theorem t129284_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,3,0,11,2,6] [] [] t129284 = true := by
  decide +kernel
def t129283 : CertTree := (.branch false t165714 [(2,t165715),(8,t165716)])
theorem t129283_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,3,11,0,2,6] [] [] t129283 = true := by
  dsimp only [t129283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165714_ok,t165715_ok,t165716_ok]
  decide +kernel
def t129282 : CertTree := (.conflictDup 2 4 4 7)
theorem t129282_ok : checkTreeNode 12 85 12 [1,4,11,9,7,10,3,0,0,2,6] [] [] t129282 = true := by
  decide +kernel
def t129281 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129281_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,3,0,0,2,6] [11] [] t129281 = true := by
  decide +kernel
def t129280 : CertTree := (.branch false t165710 [(2,t165711),(4,t165712),(7,t165713)])
theorem t129280_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,3,0,9,2,6] [] [] t129280 = true := by
  dsimp only [t129280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165710_ok,t165711_ok,t165712_ok,t165713_ok]
  decide +kernel
def t129279 : CertTree := (.conflictDup 5 7 8 10)
theorem t129279_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,3,9,11,2,6] [] [] t129279 = true := by
  decide +kernel
def t129278 : CertTree := (.advance 6 8 t165709)
theorem t129278_ok : checkTreeNode 12 85 12 [1,4,0,7,11,10,3,9,0,2,6] [] [] t129278 = true := by
  dsimp only [t129278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165709_ok]
  decide +kernel
def t129277 : CertTree := (.conflictDup 1 4 5 8)
theorem t129277_ok : checkTreeNode 12 85 12 [1,4,11,7,0,10,3,9,0,2,6] [] [] t129277 = true := by
  decide +kernel
def t129276 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129276_ok : checkTreeNode 12 85 12 [1,4,0,7,0,10,3,9,0,2,6] [11] [] t129276 = true := by
  decide +kernel
def t129275 : CertTree := (.conflictDup 6 8 8 10)
theorem t129275_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,3,10,11,2,6] [] [] t129275 = true := by
  decide +kernel
def t129274 : CertTree := (.advance 5 7 t165708)
theorem t129274_ok : checkTreeNode 12 85 12 [1,4,0,7,11,9,3,10,0,2,6] [] [] t129274 = true := by
  dsimp only [t129274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165708_ok]
  decide +kernel
def t129273 : CertTree := (.conflictDup 1 4 5 8)
theorem t129273_ok : checkTreeNode 12 85 12 [1,4,11,7,0,9,3,10,0,2,6] [] [] t129273 = true := by
  decide +kernel
def t129272 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t129272_ok : checkTreeNode 12 85 12 [1,4,0,7,0,9,3,10,0,2,6] [11] [] t129272 = true := by
  decide +kernel
def t129271 : CertTree := (.conflictDup 4 6 8 11)
theorem t129271_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,3,0,11,2,6] [] [] t129271 = true := by
  decide +kernel
def t129270 : CertTree := (.advance 5 7 t165707)
theorem t129270_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,3,11,0,2,6] [] [] t129270 = true := by
  dsimp only [t129270, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165707_ok]
  decide +kernel
def t129269 : CertTree := (.conflictDup 1 4 4 7)
theorem t129269_ok : checkTreeNode 12 85 12 [1,4,11,7,10,9,3,0,0,2,6] [] [] t129269 = true := by
  decide +kernel
def t129268 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129268_ok : checkTreeNode 12 85 12 [1,4,0,7,10,9,3,0,0,2,6] [11] [] t129268 = true := by
  decide +kernel
def t129267 : CertTree := (.dual 10000 [(556,p 0x54831439882c518828c2),(555,p 0x44831439882c518828c2)] [])
theorem t129267_ok : checkTreeNode 12 85 12 [1,4,0,7,9,0,3,11,10,2,6] [] [] t129267 = true := by
  decide +kernel
def t129266 : CertTree := (.advance 8 10 t165706)
theorem t129266_ok : checkTreeNode 12 85 12 [1,4,0,7,9,11,3,0,10,2,6] [] [] t129266 = true := by
  dsimp only [t129266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165706_ok]
  decide +kernel
def t129265 : CertTree := (.conflictDup 2 4 8 11)
theorem t129265_ok : checkTreeNode 12 85 12 [1,4,11,7,9,0,3,0,10,2,6] [] [] t129265 = true := by
  decide +kernel
def t129264 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t129264_ok : checkTreeNode 12 85 12 [1,4,0,7,9,0,3,0,10,2,6] [11] [] t129264 = true := by
  decide +kernel
def t129263 : CertTree := (.conflictDup 4 6 8 11)
theorem t129263_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,3,0,11,2,6] [] [] t129263 = true := by
  decide +kernel
def t129262 : CertTree := (.branch false t165703 [(2,t165704),(8,t165705)])
theorem t129262_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,3,11,0,2,6] [] [] t129262 = true := by
  dsimp only [t129262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165703_ok,t165704_ok,t165705_ok]
  decide +kernel
def t129261 : CertTree := (.conflictDup 1 4 4 7)
theorem t129261_ok : checkTreeNode 12 85 12 [1,4,11,7,9,10,3,0,0,2,6] [] [] t129261 = true := by
  decide +kernel
def t129260 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t129260_ok : checkTreeNode 12 85 12 [1,4,0,7,9,10,3,0,0,2,6] [11] [] t129260 = true := by
  decide +kernel
def t91783 : CertTree := (.branch false t129315 [(2,t129316),(3,t129317),(5,t129318),(8,t129319)])
theorem t91783_ok : checkTreeNode 12 85 11 [1,4,0,0,9,0,3,7,0,2,6] [] [] t91783 = true := by
  dsimp only [t91783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129315_ok,t129316_ok,t129317_ok,t129318_ok,t129319_ok]
  decide +kernel
def t91782 : CertTree := (.branch false t129310 [(2,t129311),(3,t129312),(7,t129313),(8,t129314)])
theorem t91782_ok : checkTreeNode 12 85 11 [1,4,0,0,9,7,3,0,0,2,6] [] [] t91782 = true := by
  dsimp only [t91782, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129310_ok,t129311_ok,t129312_ok,t129313_ok,t129314_ok]
  decide +kernel
def t91781 : CertTree := (.branch false t129305 [(2,t129306),(4,t129307),(7,t129308),(8,t129309)])
theorem t91781_ok : checkTreeNode 12 85 11 [1,4,0,9,0,7,3,0,0,2,6] [] [] t91781 = true := by
  dsimp only [t91781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129305_ok,t129306_ok,t129307_ok,t129308_ok,t129309_ok]
  decide +kernel
def t91780 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91780_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,3,10,9,2,6] [] [] t91780 = true := by
  decide +kernel
def t91779 : CertTree := (.conflictDup 4 6 8 11)
theorem t91779_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,3,0,9,2,6] [] [] t91779 = true := by
  decide +kernel
def t91778 : CertTree := (.conflictDup 3 5 8 11)
theorem t91778_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,3,0,9,2,6] [] [] t91778 = true := by
  decide +kernel
def t91777 : CertTree := (.dual 2 [(1,p 0x89083873182908)] [])
theorem t91777_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,3,0,9,2,6] [] [] t91777 = true := by
  decide +kernel
def t91776 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t91776_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,3,0,9,2,6] [10] [] t91776 = true := by
  decide +kernel
def t91775 : CertTree := (.conflictDup 6 8 8 10)
theorem t91775_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,3,9,10,2,6] [] [] t91775 = true := by
  decide +kernel
def t91774 : CertTree := (.branch false t129301 [(2,t129302),(3,t129303),(8,t129304)])
theorem t91774_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,3,9,0,2,6] [] [] t91774 = true := by
  dsimp only [t91774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129301_ok,t129302_ok,t129303_ok,t129304_ok]
  decide +kernel
def t91773 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91773_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,3,9,0,2,6] [] [] t91773 = true := by
  decide +kernel
def t91772 : CertTree := (.branch false t129297 [(3,t129298),(5,t129299),(8,t129300)])
theorem t91772_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,3,9,0,2,6] [] [] t91772 = true := by
  dsimp only [t91772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129297_ok,t129298_ok,t129299_ok,t129300_ok]
  decide +kernel
def t91771 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91771_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,3,9,0,2,6] [10] [] t91771 = true := by
  decide +kernel
def t91770 : CertTree := (.conflictDup 5 7 8 10)
theorem t91770_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,3,0,10,2,6] [] [] t91770 = true := by
  decide +kernel
def t91769 : CertTree := (.branch false t129293 [(2,t129294),(3,t129295),(8,t129296)])
theorem t91769_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,3,10,0,2,6] [] [] t91769 = true := by
  dsimp only [t91769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129293_ok,t129294_ok,t129295_ok,t129296_ok]
  decide +kernel
def t91768 : CertTree := (.branch false t129289 [(2,t129290),(7,t129291),(8,t129292)])
theorem t91768_ok : checkTreeNode 12 85 11 [1,4,0,10,7,9,3,0,0,2,6] [] [] t91768 = true := by
  dsimp only [t91768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129289_ok,t129290_ok,t129291_ok,t129292_ok]
  decide +kernel
def t91767 : CertTree := (.dual 5 [(1,p 0x5d12107162106),(1,p 0x1544841c2908)] [])
theorem t91767_ok : checkTreeNode 12 85 11 [1,4,10,0,7,9,3,0,0,2,6] [] [] t91767 = true := by
  decide +kernel
def t91766 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t91766_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,3,0,0,2,6] [10] [] t91766 = true := by
  decide +kernel
def t91765 : CertTree := (.branch false t129285 [(2,t129286),(5,t129287),(7,t129288)])
theorem t91765_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,3,0,10,2,6] [] [] t91765 = true := by
  dsimp only [t91765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129285_ok,t129286_ok,t129287_ok,t129288_ok]
  decide +kernel
def t91764 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91764_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,3,10,0,2,6] [] [] t91764 = true := by
  decide +kernel
def t91763 : CertTree := (.branch false t129281 [(2,t129282),(7,t129283),(8,t129284)])
theorem t91763_ok : checkTreeNode 12 85 11 [1,4,0,9,7,10,3,0,0,2,6] [] [] t91763 = true := by
  dsimp only [t91763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129281_ok,t129282_ok,t129283_ok,t129284_ok]
  decide +kernel
def t91762 : CertTree := (.dual 10002 [(667,p 0xbae520e4483143988),(333,p 0xbae520e4473143188),(667,p 0x5d121071e398a)] [])
theorem t91762_ok : checkTreeNode 12 85 11 [1,4,10,9,7,0,3,0,0,2,6] [] [] t91762 = true := by
  decide +kernel
def t91761 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91761_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,3,0,0,2,6] [10] [] t91761 = true := by
  decide +kernel
def t91760 : CertTree := (.dual 2 [(1,p 0x89083873182908)] [])
theorem t91760_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,3,0,10,2,6] [] [] t91760 = true := by
  decide +kernel
def t91759 : CertTree := (.conflictDup 1 3 6 8)
theorem t91759_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,3,10,0,2,6] [] [] t91759 = true := by
  decide +kernel
def t91758 : CertTree := (.conflictDup 1 3 5 7)
theorem t91758_ok : checkTreeNode 12 85 11 [1,4,9,0,7,10,3,0,0,2,6] [] [] t91758 = true := by
  decide +kernel
def t91757 : CertTree := (.dual 10002 [(667,p 0xbae520e4483143988),(333,p 0xbae520e4473143188),(667,p 0x5d121071e398a)] [])
theorem t91757_ok : checkTreeNode 12 85 11 [1,4,9,10,7,0,3,0,0,2,6] [] [] t91757 = true := by
  decide +kernel
def t91756 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91756_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,3,0,0,2,6] [10] [] t91756 = true := by
  decide +kernel
def t91755 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91755_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,3,10,9,2,6] [] [] t91755 = true := by
  decide +kernel
def t91754 : CertTree := (.advance 8 10 t129280)
theorem t91754_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,3,0,9,2,6] [] [] t91754 = true := by
  dsimp only [t91754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129280_ok]
  decide +kernel
def t91753 : CertTree := (.conflictDup 3 5 8 11)
theorem t91753_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,3,0,9,2,6] [] [] t91753 = true := by
  decide +kernel
def t91752 : CertTree := (.conflictDup 2 4 8 11)
theorem t91752_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,3,0,9,2,6] [] [] t91752 = true := by
  decide +kernel
def t91751 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t91751_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,3,0,9,2,6] [10] [] t91751 = true := by
  decide +kernel
def t91750 : CertTree := (.conflictDup 6 8 8 10)
theorem t91750_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,3,9,10,2,6] [] [] t91750 = true := by
  decide +kernel
def t91749 : CertTree := (.branch false t129276 [(2,t129277),(4,t129278),(8,t129279)])
theorem t91749_ok : checkTreeNode 12 85 11 [1,4,0,7,0,10,3,9,0,2,6] [] [] t91749 = true := by
  dsimp only [t91749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129276_ok,t129277_ok,t129278_ok,t129279_ok]
  decide +kernel
def t91748 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91748_ok : checkTreeNode 12 85 11 [1,4,0,7,10,0,3,9,0,2,6] [] [] t91748 = true := by
  decide +kernel
def t91747 : CertTree := (.dual 2 [(1,p 0xa4a47962948)] [])
theorem t91747_ok : checkTreeNode 12 85 11 [1,4,10,7,0,0,3,9,0,2,6] [] [] t91747 = true := by
  decide +kernel
def t91746 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t91746_ok : checkTreeNode 12 85 11 [1,4,0,7,0,0,3,9,0,2,6] [10] [] t91746 = true := by
  decide +kernel
def t91745 : CertTree := (.conflictDup 5 7 8 10)
theorem t91745_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,3,0,10,2,6] [] [] t91745 = true := by
  decide +kernel
def t91744 : CertTree := (.branch false t129272 [(2,t129273),(4,t129274),(8,t129275)])
theorem t91744_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,3,10,0,2,6] [] [] t91744 = true := by
  dsimp only [t91744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129272_ok,t129273_ok,t129274_ok,t129275_ok]
  decide +kernel
def t91743 : CertTree := (.branch false t129268 [(2,t129269),(7,t129270),(8,t129271)])
theorem t91743_ok : checkTreeNode 12 85 11 [1,4,0,7,10,9,3,0,0,2,6] [] [] t91743 = true := by
  dsimp only [t91743, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129268_ok,t129269_ok,t129270_ok,t129271_ok]
  decide +kernel
def t91742 : CertTree := (.dual 5 [(1,p 0xba2420e21061e2948),(1,p 0x1544841c294a)] [])
theorem t91742_ok : checkTreeNode 12 85 11 [1,4,10,7,0,9,3,0,0,2,6] [] [] t91742 = true := by
  decide +kernel
def t91741 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t91741_ok : checkTreeNode 12 85 11 [1,4,0,7,0,9,3,0,0,2,6] [10] [] t91741 = true := by
  decide +kernel
def t91740 : CertTree := (.branch false t129264 [(2,t129265),(5,t129266),(7,t129267)])
theorem t91740_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,3,0,10,2,6] [] [] t91740 = true := by
  dsimp only [t91740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129264_ok,t129265_ok,t129266_ok,t129267_ok]
  decide +kernel
def t91739 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91739_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,3,10,0,2,6] [] [] t91739 = true := by
  decide +kernel
def t91738 : CertTree := (.branch false t129260 [(2,t129261),(7,t129262),(8,t129263)])
theorem t91738_ok : checkTreeNode 12 85 11 [1,4,0,7,9,10,3,0,0,2,6] [] [] t91738 = true := by
  dsimp only [t91738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129260_ok,t129261_ok,t129262_ok,t129263_ok]
  decide +kernel
def t91737 : CertTree := (.dual 10002 [(556,p 0x175ca41c89062873103186),(555,p 0xbae4a0e4473143188),(556,p 0x5d121071e318a)] [])
theorem t91737_ok : checkTreeNode 12 85 11 [1,4,10,7,9,0,3,0,0,2,6] [] [] t91737 = true := by
  decide +kernel
def t91736 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91736_ok : checkTreeNode 12 85 11 [1,4,0,7,9,0,3,0,0,2,6] [10] [] t91736 = true := by
  decide +kernel
def t55343 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t55343_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,3,7,9,2,6] [] [] t55343 = true := by
  decide +kernel
def t55342 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c44d2c418820c2),(3,p 0x59218c6)] [])
theorem t55342_ok : checkTreeNode 12 85 10 [1,4,0,0,0,9,3,7,0,2,6] [] [] t55342 = true := by
  decide +kernel
def t55341 : CertTree := (.advance 6 8 t91783)
theorem t55341_ok : checkTreeNode 12 85 10 [1,4,0,0,9,0,3,7,0,2,6] [] [] t55341 = true := by
  dsimp only [t55341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91783_ok]
  decide +kernel
def t55340 : CertTree := (.dual 9998 [(536,p 0xb96940b49caa239482c518828c2),(178,p 0xb96940b49c8a239482c518828c2),(357,p 0xb94940a49c89e294824418820c2),(1429,p 0x34529418c6)] [])
theorem t55340_ok : checkTreeNode 12 85 10 [1,4,0,9,0,0,3,7,0,2,6] [] [] t55340 = true := by
  decide +kernel
def t55339 : CertTree := (.dual 1 [(1,p 0x94a46962108)] [])
theorem t55339_ok : checkTreeNode 12 85 10 [1,4,9,0,0,0,3,7,0,2,6] [] [] t55339 = true := by
  decide +kernel
def t55338 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t55338_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,3,7,0,2,6] [9] [] t55338 = true := by
  decide +kernel
def t55337 : CertTree := (.dual 1 [(1,p 0x842059218c6)] [])
theorem t55337_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,3,0,9,2,6] [] [] t55337 = true := by
  decide +kernel
def t55336 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c44d2c418820c2),(3,p 0x59218c6)] [])
theorem t55336_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,3,9,0,2,6] [] [] t55336 = true := by
  decide +kernel
def t55335 : CertTree := (.advance 5 7 t91782)
theorem t55335_ok : checkTreeNode 12 85 10 [1,4,0,0,9,7,3,0,0,2,6] [] [] t55335 = true := by
  dsimp only [t55335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91782_ok]
  decide +kernel
def t55334 : CertTree := (.advance 5 7 t91781)
theorem t55334_ok : checkTreeNode 12 85 10 [1,4,0,9,0,7,3,0,0,2,6] [] [] t55334 = true := by
  dsimp only [t55334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91781_ok]
  decide +kernel
def t55333 : CertTree := (.dual 2 [(1,p 0x5512107162108),(1,p 0x2108)] [])
theorem t55333_ok : checkTreeNode 12 85 10 [1,4,9,0,0,7,3,0,0,2,6] [] [] t55333 = true := by
  decide +kernel
def t55332 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f34518828c2),(1,p 0x175c941c420c3cd2c418820c2),(2,p 0x175c841c420c3cd24418820c2),(3,p 0xba2420e34b1c318818c2),(1,p 0x2108162108)] [])
theorem t55332_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,3,0,0,2,6] [9] [] t55332 = true := by
  decide +kernel
def t55331 : CertTree := (.branch false t91776 [(2,t91777),(3,t91778),(5,t91779),(7,t91780)])
theorem t55331_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,3,0,9,2,6] [] [] t55331 = true := by
  dsimp only [t55331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91776_ok,t91777_ok,t91778_ok,t91779_ok,t91780_ok]
  decide +kernel
def t55330 : CertTree := (.branch false t91771 [(2,t91772),(3,t91773),(5,t91774),(8,t91775)])
theorem t55330_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,3,9,0,2,6] [] [] t55330 = true := by
  dsimp only [t55330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91771_ok,t91772_ok,t91773_ok,t91774_ok,t91775_ok]
  decide +kernel
def t55329 : CertTree := (.branch false t91766 [(2,t91767),(3,t91768),(7,t91769),(8,t91770)])
theorem t55329_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,3,0,0,2,6] [] [] t55329 = true := by
  dsimp only [t55329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91766_ok,t91767_ok,t91768_ok,t91769_ok,t91770_ok]
  decide +kernel
def t55328 : CertTree := (.branch false t91761 [(2,t91762),(5,t91763),(7,t91764),(8,t91765)])
theorem t55328_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,3,0,0,2,6] [] [] t55328 = true := by
  dsimp only [t55328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91761_ok,t91762_ok,t91763_ok,t91764_ok,t91765_ok]
  decide +kernel
def t55327 : CertTree := (.branch false t91756 [(3,t91757),(5,t91758),(7,t91759),(8,t91760)])
theorem t55327_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,3,0,0,2,6] [] [] t55327 = true := by
  dsimp only [t55327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91756_ok,t91757_ok,t91758_ok,t91759_ok,t91760_ok]
  decide +kernel
def t55326 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t55326_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,3,0,0,2,6] [9] [] t55326 = true := by
  decide +kernel
def t55325 : CertTree := (.branch false t91751 [(2,t91752),(4,t91753),(5,t91754),(7,t91755)])
theorem t55325_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,3,0,9,2,6] [] [] t55325 = true := by
  dsimp only [t55325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91751_ok,t91752_ok,t91753_ok,t91754_ok,t91755_ok]
  decide +kernel
def t55324 : CertTree := (.branch false t91746 [(2,t91747),(4,t91748),(5,t91749),(8,t91750)])
theorem t55324_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,3,9,0,2,6] [] [] t55324 = true := by
  dsimp only [t55324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91746_ok,t91747_ok,t91748_ok,t91749_ok,t91750_ok]
  decide +kernel
def t55323 : CertTree := (.branch false t91741 [(2,t91742),(4,t91743),(7,t91744),(8,t91745)])
theorem t55323_ok : checkTreeNode 12 85 10 [1,4,0,7,0,9,3,0,0,2,6] [] [] t55323 = true := by
  dsimp only [t55323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91741_ok,t91742_ok,t91743_ok,t91744_ok,t91745_ok]
  decide +kernel
def t55322 : CertTree := (.branch false t91736 [(2,t91737),(5,t91738),(7,t91739),(8,t91740)])
theorem t55322_ok : checkTreeNode 12 85 10 [1,4,0,7,9,0,3,0,0,2,6] [] [] t55322 = true := by
  dsimp only [t55322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91736_ok,t91737_ok,t91738_ok,t91739_ok,t91740_ok]
  decide +kernel
def t55321 : CertTree := (.dual 3 [(1,p 0x1744841c79a2948)] [])
theorem t55321_ok : checkTreeNode 12 85 10 [1,4,9,7,0,0,3,0,0,2,6] [] [] t55321 = true := by
  decide +kernel
def t55320 : CertTree := (.dual 48 [(2,p 0x175cb41c9a2394834518828c2),(1,p 0x175c941c89e31482c418820c2),(2,p 0x175c841c89e314824418820c2),(3,p 0x1744841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t55320_ok : checkTreeNode 12 85 10 [1,4,0,7,0,0,3,0,0,2,6] [9] [] t55320 = true := by
  decide +kernel
def t29580 : CertTree := (.branch false t55338 [(2,t55339),(3,t55340),(4,t55341),(5,t55342),(8,t55343)])
theorem t29580_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,3,7,0,2,6] [] [] t29580 = true := by
  dsimp only [t29580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55338_ok,t55339_ok,t55340_ok,t55341_ok,t55342_ok,t55343_ok]
  decide +kernel
def t29579 : CertTree := (.branch false t55332 [(2,t55333),(3,t55334),(4,t55335),(7,t55336),(8,t55337)])
theorem t29579_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,3,0,0,2,6] [] [] t29579 = true := by
  dsimp only [t29579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55332_ok,t55333_ok,t55334_ok,t55335_ok,t55336_ok,t55337_ok]
  decide +kernel
def t29578 : CertTree := (.branch false t55326 [(2,t55327),(3,t55328),(5,t55329),(7,t55330),(8,t55331)])
theorem t29578_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,3,0,0,2,6] [] [] t29578 = true := by
  dsimp only [t29578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55326_ok,t55327_ok,t55328_ok,t55329_ok,t55330_ok,t55331_ok]
  decide +kernel
def t29577 : CertTree := (.branch false t55320 [(2,t55321),(4,t55322),(5,t55323),(7,t55324),(8,t55325)])
theorem t29577_ok : checkTreeNode 12 85 9 [1,4,0,7,0,0,3,0,0,2,6] [] [] t29577 = true := by
  dsimp only [t29577, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55320_ok,t55321_ok,t55322_ok,t55323_ok,t55324_ok,t55325_ok]
  decide +kernel
def t15070 : CertTree := (.dual 9999 [(833,p 0xb9483913cb24418820c2),(1667,p 0x890838f2c91c318818c2),(2500,p 0x6962108),(1667,p 0x162108),(833,p 0x294a)] [])
theorem t15070_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,0,7,2,6] [] [] t15070 = true := by
  decide +kernel
def t15069 : CertTree := (.advance 9 11 t29580)
theorem t15069_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,7,0,2,6] [] [] t15069 = true := by
  dsimp only [t15069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29580_ok]
  decide +kernel
def t15068 : CertTree := (.advance 9 11 t29579)
theorem t15068_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,3,0,0,2,6] [] [] t15068 = true := by
  dsimp only [t15068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29579_ok]
  decide +kernel
def t15067 : CertTree := (.advance 9 11 t29578)
theorem t15067_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,3,0,0,2,6] [] [] t15067 = true := by
  dsimp only [t15067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29578_ok]
  decide +kernel
def t15066 : CertTree := (.advance 9 11 t29577)
theorem t15066_ok : checkTreeNode 12 85 8 [1,4,0,7,0,0,3,0,0,2,6] [] [] t15066 = true := by
  dsimp only [t15066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29577_ok]
  decide +kernel
def t15065 : CertTree := (.dual 9999 [(769,p 0x1754a41c89e78a41852082902),(2308,p 0x1544841c7962108)] [])
theorem t15065_ok : checkTreeNode 12 85 8 [1,4,7,0,0,0,3,0,0,2,6] [] [] t15065 = true := by
  decide +kernel
def t15064 : CertTree := (.dual 48 [(2,p 0x2eb96839344f34518828c2),(1,p 0x2eb9283913cd2c418820c2),(2,p 0x2eb9083913cd24418820c2),(3,p 0x2e890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t15064_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,3,0,0,2,6] [7] [] t15064 = true := by
  decide +kernel
def t7108 : CertTree := (.dual 16 [(1,p 0xb96b5172d282a890628d2c518828c2),(1,p 0xb96b5172d282a890628d2c418820c2),(2,p 0xb5ac318c)] [])
theorem t7108_ok : checkTreeNode 12 85 7 [1,4,0,0,6,0,0,3,0,2,0] [] [] t7108 = true := by
  decide +kernel
def t7107 : CertTree := (.dual 50 [(1,p 0xb96b5172d282eaa2414834618830c2),(1,p 0xb96b5172d282eaa2414834518828c2),(4,p 0xb96b5172d282689e31482c418820c2)] [])
theorem t7107_ok : checkTreeNode 12 85 7 [1,4,0,6,0,0,0,3,0,2,0] [] [] t7107 = true := by
  decide +kernel
def t7106 : CertTree := (.dual 10002 [(208,p 0xb96b5172d282a8a268a41842082102),(834,p 0xb96b5172d282689e68a41842082102),(625,p 0xb96b51529282269a2108),(2083,p 0x172d6a1e6962108),(208,p 0x172d6a1a294a)] [])
theorem t7106_ok : checkTreeNode 12 85 7 [1,4,6,0,0,0,0,3,0,2,0] [] [] t7106 = true := by
  decide +kernel
def t7105 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d344f34518828c2),(1,p 0x172d6a2e5a504d13cd2c418820c2),(2,p 0x172d6a2e5a504513cd24418820c2),(3,p 0x5cb5a85a5244f34b1c318818c2),(1,p 0x172d6a1e6962108),(15,p 0x5ad6)] [])
theorem t7105_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,0,3,0,2,0] [6] [] t7105 = true := by
  decide +kernel
def t7065 : CertTree := (.branch false t15064 [(2,t15065),(3,t15066),(4,t15067),(5,t15068),(7,t15069),(8,t15070)])
theorem t7065_ok : checkTreeNode 12 85 7 [1,4,0,0,0,0,3,0,0,2,6] [] [] t7065 = true := by
  dsimp only [t7065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15064_ok,t15065_ok,t15066_ok,t15067_ok,t15068_ok,t15069_ok,t15070_ok]
  decide +kernel
end Pure12L85
