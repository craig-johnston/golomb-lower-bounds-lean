import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211203 : CertTree := (.conflictDup 3 5 8 11)
theorem t211203_ok : checkTreeNode 12 85 19 [1,10,6,14,9,4,8,7,18,3,2] [] [] t211203 = true := by
  decide +kernel
def t211202 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211202_ok : checkTreeNode 12 85 19 [1,10,6,14,9,4,8,7,0,3,2] [18] [] t211202 = true := by
  decide +kernel
def t211201 : CertTree := (.conflictDup 4 7 8 11)
theorem t211201_ok : checkTreeNode 12 85 19 [1,8,6,13,12,4,7,10,18,3,2] [] [] t211201 = true := by
  decide +kernel
def t211200 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211200_ok : checkTreeNode 12 85 19 [1,8,6,13,12,4,7,10,0,3,2] [18] [] t211200 = true := by
  decide +kernel
def t211083 : CertTree := (.branch false t211202 [(8,t211203)])
theorem t211083_ok : checkTreeNode 12 85 18 [1,10,6,14,9,4,8,7,0,3,2] [] [] t211083 = true := by
  dsimp only [t211083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211202_ok,t211203_ok]
  decide +kernel
def t211082 : CertTree := (.branch false t211200 [(8,t211201)])
theorem t211082_ok : checkTreeNode 12 85 18 [1,8,6,13,12,4,7,10,0,3,2] [] [] t211082 = true := by
  dsimp only [t211082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211200_ok,t211201_ok]
  decide +kernel
def t210779 : CertTree := (.conflictDup 3 6 7 9)
theorem t210779_ok : checkTreeNode 12 85 17 [1,0,6,8,11,4,9,16,7,3,2] [] [] t210779 = true := by
  decide +kernel
def t210778 : CertTree := (.conflictDup 0 3 3 6)
theorem t210778_ok : checkTreeNode 12 85 17 [1,16,6,8,11,4,9,0,7,3,2] [] [] t210778 = true := by
  decide +kernel
def t210777 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t210777_ok : checkTreeNode 12 85 17 [1,0,6,8,11,4,9,0,7,3,2] [16] [] t210777 = true := by
  decide +kernel
def t210776 : CertTree := (.advance 0 3 t211083)
theorem t210776_ok : checkTreeNode 12 85 17 [1,10,6,14,9,4,8,7,0,3,2] [] [] t210776 = true := by
  dsimp only [t210776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211083_ok]
  decide +kernel
def t210775 : CertTree := (.advance 6 8 t211082)
theorem t210775_ok : checkTreeNode 12 85 17 [1,8,6,13,12,4,7,10,0,3,2] [] [] t210775 = true := by
  dsimp only [t210775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211082_ok]
  decide +kernel
def t209868 : CertTree := (.branch false t210777 [(1,t210778),(7,t210779)])
theorem t209868_ok : checkTreeNode 12 85 16 [1,0,6,8,11,4,9,0,7,3,2] [] [] t209868 = true := by
  dsimp only [t209868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210777_ok,t210778_ok,t210779_ok]
  decide +kernel
def t209867 : CertTree := (.advance 1 3 t210776)
theorem t209867_ok : checkTreeNode 12 85 16 [1,10,6,14,9,4,8,7,0,3,2] [] [] t209867 = true := by
  dsimp only [t209867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210776_ok]
  decide +kernel
def t209866 : CertTree := (.advance 4 6 t210775)
theorem t209866_ok : checkTreeNode 12 85 16 [1,8,6,13,12,4,7,10,0,3,2] [] [] t209866 = true := by
  dsimp only [t209866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210775_ok]
  decide +kernel
def t206740 : CertTree := (.advance 4 6 t209868)
theorem t206740_ok : checkTreeNode 12 85 15 [1,0,6,8,11,4,9,0,7,3,2] [] [] t206740 = true := by
  dsimp only [t206740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209868_ok]
  decide +kernel
def t206739 : CertTree := (.conflictDup 5 8 8 11)
theorem t206739_ok : checkTreeNode 12 85 15 [1,10,6,0,9,4,8,7,14,3,2] [] [] t206739 = true := by
  decide +kernel
def t206738 : CertTree := (.advance 6 8 t209867)
theorem t206738_ok : checkTreeNode 12 85 15 [1,10,6,14,9,4,8,7,0,3,2] [] [] t206738 = true := by
  dsimp only [t206738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209867_ok]
  decide +kernel
def t206737 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206737_ok : checkTreeNode 12 85 15 [1,10,6,0,9,4,8,7,0,3,2] [14] [] t206737 = true := by
  decide +kernel
def t206736 : CertTree := (.conflictDup 4 7 8 11)
theorem t206736_ok : checkTreeNode 12 85 15 [1,9,6,0,8,4,7,13,14,3,2] [] [] t206736 = true := by
  decide +kernel
def t206735 : CertTree := (.conflictDup 2 4 6 8)
theorem t206735_ok : checkTreeNode 12 85 15 [1,9,6,14,8,4,7,13,0,3,2] [] [] t206735 = true := by
  decide +kernel
def t206734 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206734_ok : checkTreeNode 12 85 15 [1,9,6,0,8,4,7,13,0,3,2] [14] [] t206734 = true := by
  decide +kernel
def t206733 : CertTree := (.advance 0 3 t209866)
theorem t206733_ok : checkTreeNode 12 85 15 [1,8,6,13,12,4,7,10,0,3,2] [] [] t206733 = true := by
  dsimp only [t206733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209866_ok]
  decide +kernel
def t206732 : CertTree := (.conflictDup 4 7 8 11)
theorem t206732_ok : checkTreeNode 12 85 15 [1,9,6,0,7,4,8,13,14,3,2] [] [] t206732 = true := by
  decide +kernel
def t206731 : CertTree := (.conflictDup 3 5 6 8)
theorem t206731_ok : checkTreeNode 12 85 15 [1,9,6,14,7,4,8,13,0,3,2] [] [] t206731 = true := by
  decide +kernel
def t206730 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206730_ok : checkTreeNode 12 85 15 [1,9,6,0,7,4,8,13,0,3,2] [14] [] t206730 = true := by
  decide +kernel
def t197724 : CertTree := (.advance 2 4 t206740)
theorem t197724_ok : checkTreeNode 12 85 14 [1,0,6,8,11,4,9,0,7,3,2] [] [] t197724 = true := by
  dsimp only [t197724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206740_ok]
  decide +kernel
def t197723 : CertTree := (.branch false t206737 [(3,t206738),(8,t206739)])
theorem t197723_ok : checkTreeNode 12 85 14 [1,10,6,0,9,4,8,7,0,3,2] [] [] t197723 = true := by
  dsimp only [t197723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206737_ok,t206738_ok,t206739_ok]
  decide +kernel
def t197722 : CertTree := (.conflictDup 0 3 8 10)
theorem t197722_ok : checkTreeNode 12 85 14 [1,9,6,11,8,4,0,7,13,3,2] [] [] t197722 = true := by
  decide +kernel
def t197721 : CertTree := (.conflictDup 2 4 5 7)
theorem t197721_ok : checkTreeNode 12 85 14 [1,9,6,11,8,4,13,7,0,3,2] [] [] t197721 = true := by
  decide +kernel
def t197720 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197720_ok : checkTreeNode 12 85 14 [1,9,6,11,8,4,0,7,0,3,2] [13] [] t197720 = true := by
  decide +kernel
def t197719 : CertTree := (.conflictDup 0 3 8 10)
theorem t197719_ok : checkTreeNode 12 85 14 [1,9,6,0,8,4,7,0,13,3,2] [] [] t197719 = true := by
  decide +kernel
def t197718 : CertTree := (.branch false t206734 [(3,t206735),(8,t206736)])
theorem t197718_ok : checkTreeNode 12 85 14 [1,9,6,0,8,4,7,13,0,3,2] [] [] t197718 = true := by
  dsimp only [t197718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206734_ok,t206735_ok,t206736_ok]
  decide +kernel
def t197717 : CertTree := (.conflictDup 2 4 4 7)
theorem t197717_ok : checkTreeNode 12 85 14 [1,9,6,13,8,4,7,0,0,3,2] [] [] t197717 = true := by
  decide +kernel
def t197716 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t197716_ok : checkTreeNode 12 85 14 [1,9,6,0,8,4,7,0,0,3,2] [13] [] t197716 = true := by
  decide +kernel
def t197715 : CertTree := (.conflictDup 4 6 8 10)
theorem t197715_ok : checkTreeNode 12 85 14 [1,8,6,0,12,4,7,10,13,3,2] [] [] t197715 = true := by
  decide +kernel
def t197714 : CertTree := (.advance 1 3 t206733)
theorem t197714_ok : checkTreeNode 12 85 14 [1,8,6,13,12,4,7,10,0,3,2] [] [] t197714 = true := by
  dsimp only [t197714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206733_ok]
  decide +kernel
def t197713 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197713_ok : checkTreeNode 12 85 14 [1,8,6,0,12,4,7,10,0,3,2] [13] [] t197713 = true := by
  decide +kernel
def t197712 : CertTree := (.conflictDup 2 4 8 11)
theorem t197712_ok : checkTreeNode 12 85 14 [1,8,6,12,0,4,7,10,13,3,2] [] [] t197712 = true := by
  decide +kernel
def t197711 : CertTree := (.conflictDup 4 6 6 8)
theorem t197711_ok : checkTreeNode 12 85 14 [1,8,6,12,13,4,7,10,0,3,2] [] [] t197711 = true := by
  decide +kernel
def t197710 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197710_ok : checkTreeNode 12 85 14 [1,8,6,12,0,4,7,10,0,3,2] [13] [] t197710 = true := by
  decide +kernel
def t197709 : CertTree := (.conflictDup 2 4 8 10)
theorem t197709_ok : checkTreeNode 12 85 14 [1,8,6,10,0,4,7,12,13,3,2] [] [] t197709 = true := by
  decide +kernel
def t197708 : CertTree := (.conflictDup 3 5 5 8)
theorem t197708_ok : checkTreeNode 12 85 14 [1,8,6,10,13,4,7,12,0,3,2] [] [] t197708 = true := by
  decide +kernel
def t197707 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t197707_ok : checkTreeNode 12 85 14 [1,8,6,10,0,4,7,12,0,3,2] [13] [] t197707 = true := by
  decide +kernel
def t197706 : CertTree := (.conflictDup 2 4 8 11)
theorem t197706_ok : checkTreeNode 12 85 14 [1,9,6,12,7,4,0,8,13,3,2] [] [] t197706 = true := by
  decide +kernel
def t197705 : CertTree := (.conflictDup 2 5 5 8)
theorem t197705_ok : checkTreeNode 12 85 14 [1,9,6,12,7,4,13,8,0,3,2] [] [] t197705 = true := by
  decide +kernel
def t197704 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197704_ok : checkTreeNode 12 85 14 [1,9,6,12,7,4,0,8,0,3,2] [13] [] t197704 = true := by
  decide +kernel
def t197703 : CertTree := (.conflictDup 0 3 8 10)
theorem t197703_ok : checkTreeNode 12 85 14 [1,9,6,0,7,4,8,0,13,3,2] [] [] t197703 = true := by
  decide +kernel
def t197702 : CertTree := (.branch false t206730 [(3,t206731),(8,t206732)])
theorem t197702_ok : checkTreeNode 12 85 14 [1,9,6,0,7,4,8,13,0,3,2] [] [] t197702 = true := by
  dsimp only [t197702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206730_ok,t206731_ok,t206732_ok]
  decide +kernel
def t197701 : CertTree := (.conflictDup 2 4 4 7)
theorem t197701_ok : checkTreeNode 12 85 14 [1,9,6,13,7,4,8,0,0,3,2] [] [] t197701 = true := by
  decide +kernel
def t197700 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t197700_ok : checkTreeNode 12 85 14 [1,9,6,0,7,4,8,0,0,3,2] [13] [] t197700 = true := by
  decide +kernel
def t197699 : CertTree := (.conflictDup 5 7 8 10)
theorem t197699_ok : checkTreeNode 12 85 14 [1,8,6,0,7,4,12,10,13,3,2] [] [] t197699 = true := by
  decide +kernel
def t197698 : CertTree := (.conflictDup 2 5 5 8)
theorem t197698_ok : checkTreeNode 12 85 14 [1,8,6,13,7,4,12,10,0,3,2] [] [] t197698 = true := by
  decide +kernel
def t197697 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t197697_ok : checkTreeNode 12 85 14 [1,8,6,0,7,4,12,10,0,3,2] [13] [] t197697 = true := by
  decide +kernel
def t197696 : CertTree := (.conflictDup 2 4 8 11)
theorem t197696_ok : checkTreeNode 12 85 14 [1,8,6,12,7,4,0,10,13,3,2] [] [] t197696 = true := by
  decide +kernel
def t197695 : CertTree := (.conflictDup 3 6 6 8)
theorem t197695_ok : checkTreeNode 12 85 14 [1,8,6,12,7,4,13,10,0,3,2] [] [] t197695 = true := by
  decide +kernel
def t197694 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t197694_ok : checkTreeNode 12 85 14 [1,8,6,12,7,4,0,10,0,3,2] [13] [] t197694 = true := by
  decide +kernel
def t178167 : CertTree := (.advance 5 7 t197724)
theorem t178167_ok : checkTreeNode 12 85 13 [1,0,6,8,11,4,9,0,7,3,2] [] [] t178167 = true := by
  dsimp only [t178167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197724_ok]
  decide +kernel
def t178166 : CertTree := (.advance 4 6 t197723)
theorem t178166_ok : checkTreeNode 12 85 13 [1,10,6,0,9,4,8,7,0,3,2] [] [] t178166 = true := by
  dsimp only [t178166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197723_ok]
  decide +kernel
def t178165 : CertTree := (.branch false t197720 [(6,t197721),(8,t197722)])
theorem t178165_ok : checkTreeNode 12 85 13 [1,9,6,11,8,4,0,7,0,3,2] [] [] t178165 = true := by
  dsimp only [t178165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197720_ok,t197721_ok,t197722_ok]
  decide +kernel
def t178164 : CertTree := (.branch false t197716 [(3,t197717),(7,t197718),(8,t197719)])
theorem t178164_ok : checkTreeNode 12 85 13 [1,9,6,0,8,4,7,0,0,3,2] [] [] t178164 = true := by
  dsimp only [t178164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197716_ok,t197717_ok,t197718_ok,t197719_ok]
  decide +kernel
def t178163 : CertTree := (.conflictDup 1 3 8 10)
theorem t178163_ok : checkTreeNode 12 85 13 [1,9,6,8,0,4,7,0,12,3,2] [] [] t178163 = true := by
  decide +kernel
def t178162 : CertTree := (.conflictDup 1 4 5 8)
theorem t178162_ok : checkTreeNode 12 85 13 [1,9,6,8,0,4,7,12,0,3,2] [] [] t178162 = true := by
  decide +kernel
def t178161 : CertTree := (.conflictDup 1 4 4 7)
theorem t178161_ok : checkTreeNode 12 85 13 [1,9,6,8,12,4,7,0,0,3,2] [] [] t178161 = true := by
  decide +kernel
def t178160 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178160_ok : checkTreeNode 12 85 13 [1,9,6,8,0,4,7,0,0,3,2] [12] [] t178160 = true := by
  decide +kernel
def t178159 : CertTree := (.conflictDup 6 8 8 11)
theorem t178159_ok : checkTreeNode 12 85 13 [1,8,6,0,0,4,7,10,12,3,2] [] [] t178159 = true := by
  decide +kernel
def t178158 : CertTree := (.branch false t197713 [(3,t197714),(8,t197715)])
theorem t178158_ok : checkTreeNode 12 85 13 [1,8,6,0,12,4,7,10,0,3,2] [] [] t178158 = true := by
  dsimp only [t178158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197713_ok,t197714_ok,t197715_ok]
  decide +kernel
def t178157 : CertTree := (.branch false t197710 [(4,t197711),(8,t197712)])
theorem t178157_ok : checkTreeNode 12 85 13 [1,8,6,12,0,4,7,10,0,3,2] [] [] t178157 = true := by
  dsimp only [t178157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197710_ok,t197711_ok,t197712_ok]
  decide +kernel
def t178156 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t178156_ok : checkTreeNode 12 85 13 [1,8,6,0,0,4,7,10,0,3,2] [12] [] t178156 = true := by
  decide +kernel
def t178155 : CertTree := (.conflictDup 0 3 8 10)
theorem t178155_ok : checkTreeNode 12 85 13 [1,8,6,10,0,4,7,0,12,3,2] [] [] t178155 = true := by
  decide +kernel
def t178154 : CertTree := (.branch false t197707 [(4,t197708),(8,t197709)])
theorem t178154_ok : checkTreeNode 12 85 13 [1,8,6,10,0,4,7,12,0,3,2] [] [] t178154 = true := by
  dsimp only [t178154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197707_ok,t197708_ok,t197709_ok]
  decide +kernel
def t178153 : CertTree := (.conflictDup 2 4 4 6)
theorem t178153_ok : checkTreeNode 12 85 13 [1,8,6,10,12,4,7,0,0,3,2] [] [] t178153 = true := by
  decide +kernel
def t178152 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t178152_ok : checkTreeNode 12 85 13 [1,8,6,10,0,4,7,0,0,3,2] [12] [] t178152 = true := by
  decide +kernel
def t178151 : CertTree := (.conflictDup 1 3 8 10)
theorem t178151_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,0,8,12,3,2] [] [] t178151 = true := by
  decide +kernel
def t178150 : CertTree := (.conflictDup 0 3 5 7)
theorem t178150_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,12,8,0,3,2] [] [] t178150 = true := by
  decide +kernel
def t178149 : CertTree := (.branch false t197704 [(6,t197705),(8,t197706)])
theorem t178149_ok : checkTreeNode 12 85 13 [1,9,6,12,7,4,0,8,0,3,2] [] [] t178149 = true := by
  dsimp only [t178149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197704_ok,t197705_ok,t197706_ok]
  decide +kernel
def t178148 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t178148_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,0,8,0,3,2] [12] [] t178148 = true := by
  decide +kernel
def t178147 : CertTree := (.branch false t197700 [(3,t197701),(7,t197702),(8,t197703)])
theorem t178147_ok : checkTreeNode 12 85 13 [1,9,6,0,7,4,8,0,0,3,2] [] [] t178147 = true := by
  dsimp only [t178147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197700_ok,t197701_ok,t197702_ok,t197703_ok]
  decide +kernel
def t178146 : CertTree := (.conflictDup 0 3 8 10)
theorem t178146_ok : checkTreeNode 12 85 13 [1,8,6,0,7,4,0,10,12,3,2] [] [] t178146 = true := by
  decide +kernel
def t178145 : CertTree := (.branch false t197697 [(3,t197698),(8,t197699)])
theorem t178145_ok : checkTreeNode 12 85 13 [1,8,6,0,7,4,12,10,0,3,2] [] [] t178145 = true := by
  dsimp only [t178145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197697_ok,t197698_ok,t197699_ok]
  decide +kernel
def t178144 : CertTree := (.branch false t197694 [(6,t197695),(8,t197696)])
theorem t178144_ok : checkTreeNode 12 85 13 [1,8,6,12,7,4,0,10,0,3,2] [] [] t178144 = true := by
  dsimp only [t178144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t197694_ok,t197695_ok,t197696_ok]
  decide +kernel
def t178143 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t178143_ok : checkTreeNode 12 85 13 [1,8,6,0,7,4,0,10,0,3,2] [12] [] t178143 = true := by
  decide +kernel
def t178142 : CertTree := (.conflictDup 4 6 8 10)
theorem t178142_ok : checkTreeNode 12 85 13 [1,7,6,10,11,4,0,9,12,3,2] [] [] t178142 = true := by
  decide +kernel
def t178141 : CertTree := (.conflictDup 3 5 6 8)
theorem t178141_ok : checkTreeNode 12 85 13 [1,7,6,10,11,4,12,9,0,3,2] [] [] t178141 = true := by
  decide +kernel
def t178140 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t178140_ok : checkTreeNode 12 85 13 [1,7,6,10,11,4,0,9,0,3,2] [12] [] t178140 = true := by
  decide +kernel
def t145441 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t145441_ok : checkTreeNode 12 85 12 [1,0,6,8,0,4,9,11,7,3,2] [] [] t145441 = true := by
  decide +kernel
def t145440 : CertTree := (.advance 8 11 t178167)
theorem t145440_ok : checkTreeNode 12 85 12 [1,0,6,8,11,4,9,0,7,3,2] [] [] t145440 = true := by
  dsimp only [t145440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178167_ok]
  decide +kernel
def t145439 : CertTree := (.conflictDup 0 2 8 11)
theorem t145439_ok : checkTreeNode 12 85 12 [1,11,6,8,0,4,9,0,7,3,2] [] [] t145439 = true := by
  decide +kernel
def t145438 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t145438_ok : checkTreeNode 12 85 12 [1,0,6,8,0,4,9,0,7,3,2] [11] [] t145438 = true := by
  decide +kernel
def t145437 : CertTree := (.advance 5 7 t178166)
theorem t145437_ok : checkTreeNode 12 85 12 [1,10,6,0,9,4,8,7,0,3,2] [] [] t145437 = true := by
  dsimp only [t145437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178166_ok]
  decide +kernel
def t145436 : CertTree := (.conflictDup 0 3 8 11)
theorem t145436_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,0,7,11,3,2] [] [] t145436 = true := by
  decide +kernel
def t145435 : CertTree := (.conflictDup 1 3 5 7)
theorem t145435_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,11,7,0,3,2] [] [] t145435 = true := by
  decide +kernel
def t145434 : CertTree := (.advance 4 6 t178165)
theorem t145434_ok : checkTreeNode 12 85 12 [1,9,6,11,8,4,0,7,0,3,2] [] [] t145434 = true := by
  dsimp only [t145434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178165_ok]
  decide +kernel
def t145433 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t145433_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,0,7,0,3,2] [11] [] t145433 = true := by
  decide +kernel
def t145432 : CertTree := (.conflictDup 0 3 8 11)
theorem t145432_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,0,7,11,3,2] [] [] t145432 = true := by
  decide +kernel
def t145431 : CertTree := (.conflictDup 1 3 5 7)
theorem t145431_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,11,7,0,3,2] [] [] t145431 = true := by
  decide +kernel
def t145430 : CertTree := (.conflictDup 1 3 4 6)
theorem t145430_ok : checkTreeNode 12 85 12 [1,9,6,8,11,4,0,7,0,3,2] [] [] t145430 = true := by
  decide +kernel
def t145429 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145429_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,0,7,0,3,2] [11] [] t145429 = true := by
  decide +kernel
def t145428 : CertTree := (.conflictDup 2 4 8 11)
theorem t145428_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,0,7,11,3,2] [] [] t145428 = true := by
  decide +kernel
def t145427 : CertTree := (.conflictDup 0 3 5 7)
theorem t145427_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,11,7,0,3,2] [] [] t145427 = true := by
  decide +kernel
def t145426 : CertTree := (.conflictDup 0 3 4 6)
theorem t145426_ok : checkTreeNode 12 85 12 [1,8,6,10,11,4,0,7,0,3,2] [] [] t145426 = true := by
  decide +kernel
def t145425 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145425_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,0,7,0,3,2] [11] [] t145425 = true := by
  decide +kernel
def t145424 : CertTree := (.advance 4 6 t178164)
theorem t145424_ok : checkTreeNode 12 85 12 [1,9,6,0,8,4,7,0,0,3,2] [] [] t145424 = true := by
  dsimp only [t145424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178164_ok]
  decide +kernel
def t145423 : CertTree := (.branch false t178160 [(4,t178161),(7,t178162),(8,t178163)])
theorem t145423_ok : checkTreeNode 12 85 12 [1,9,6,8,0,4,7,0,0,3,2] [] [] t145423 = true := by
  dsimp only [t145423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178160_ok,t178161_ok,t178162_ok,t178163_ok]
  decide +kernel
def t145422 : CertTree := (.branch false t178156 [(3,t178157),(4,t178158),(8,t178159)])
theorem t145422_ok : checkTreeNode 12 85 12 [1,8,6,0,0,4,7,10,0,3,2] [] [] t145422 = true := by
  dsimp only [t145422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178156_ok,t178157_ok,t178158_ok,t178159_ok]
  decide +kernel
def t145421 : CertTree := (.branch false t178152 [(4,t178153),(7,t178154),(8,t178155)])
theorem t145421_ok : checkTreeNode 12 85 12 [1,8,6,10,0,4,7,0,0,3,2] [] [] t145421 = true := by
  dsimp only [t145421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178152_ok,t178153_ok,t178154_ok,t178155_ok]
  decide +kernel
def t145420 : CertTree := (.branch false t178148 [(3,t178149),(6,t178150),(8,t178151)])
theorem t145420_ok : checkTreeNode 12 85 12 [1,9,6,0,7,4,0,8,0,3,2] [] [] t145420 = true := by
  dsimp only [t145420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178148_ok,t178149_ok,t178150_ok,t178151_ok]
  decide +kernel
def t145419 : CertTree := (.advance 5 7 t178147)
theorem t145419_ok : checkTreeNode 12 85 12 [1,9,6,0,7,4,8,0,0,3,2] [] [] t145419 = true := by
  dsimp only [t145419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178147_ok]
  decide +kernel
def t145418 : CertTree := (.branch false t178143 [(3,t178144),(6,t178145),(8,t178146)])
theorem t145418_ok : checkTreeNode 12 85 12 [1,8,6,0,7,4,0,10,0,3,2] [] [] t145418 = true := by
  dsimp only [t145418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178143_ok,t178144_ok,t178145_ok,t178146_ok]
  decide +kernel
def t145417 : CertTree := (.conflictDup 0 3 8 11)
theorem t145417_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,0,8,11,3,2] [] [] t145417 = true := by
  decide +kernel
def t145416 : CertTree := (.conflictDup 0 4 5 8)
theorem t145416_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,11,8,0,3,2] [] [] t145416 = true := by
  decide +kernel
def t145415 : CertTree := (.conflictDup 1 3 4 6)
theorem t145415_ok : checkTreeNode 12 85 12 [1,9,6,7,11,4,0,8,0,3,2] [] [] t145415 = true := by
  decide +kernel
def t145414 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145414_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,0,8,0,3,2] [11] [] t145414 = true := by
  decide +kernel
def t145413 : CertTree := (.conflictDup 0 3 8 11)
theorem t145413_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,8,0,11,3,2] [] [] t145413 = true := by
  decide +kernel
def t145412 : CertTree := (.conflictDup 0 4 5 8)
theorem t145412_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,8,11,0,3,2] [] [] t145412 = true := by
  decide +kernel
def t145411 : CertTree := (.conflictDup 0 4 4 7)
theorem t145411_ok : checkTreeNode 12 85 12 [1,9,6,7,11,4,8,0,0,3,2] [] [] t145411 = true := by
  decide +kernel
def t145410 : CertTree := (.dual 48 [(2,p 0x5d72d071283111ca40c51852882942),(1,p 0x175c941c420c3c62902946),(2,p 0xbae420e21061e3148),(3,p 0x5d121071a2948),(1,p 0x8420294a)] [])
theorem t145410_ok : checkTreeNode 12 85 12 [1,9,6,7,0,4,8,0,0,3,2] [11] [] t145410 = true := by
  decide +kernel
def t145409 : CertTree := (.conflictDup 1 3 8 10)
theorem t145409_ok : checkTreeNode 12 85 12 [1,8,6,7,0,4,0,10,11,3,2] [] [] t145409 = true := by
  decide +kernel
def t145408 : CertTree := (.conflictDup 1 4 6 8)
theorem t145408_ok : checkTreeNode 12 85 12 [1,8,6,7,0,4,11,10,0,3,2] [] [] t145408 = true := by
  decide +kernel
def t145407 : CertTree := (.conflictDup 0 3 4 6)
theorem t145407_ok : checkTreeNode 12 85 12 [1,8,6,7,11,4,0,10,0,3,2] [] [] t145407 = true := by
  decide +kernel
def t145406 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145406_ok : checkTreeNode 12 85 12 [1,8,6,7,0,4,0,10,0,3,2] [11] [] t145406 = true := by
  decide +kernel
def t145405 : CertTree := (.conflictDup 2 4 8 11)
theorem t145405_ok : checkTreeNode 12 85 12 [1,7,6,10,0,4,0,9,11,3,2] [] [] t145405 = true := by
  decide +kernel
def t145404 : CertTree := (.conflictDup 0 4 5 8)
theorem t145404_ok : checkTreeNode 12 85 12 [1,7,6,10,0,4,11,9,0,3,2] [] [] t145404 = true := by
  decide +kernel
def t145403 : CertTree := (.branch false t178140 [(6,t178141),(8,t178142)])
theorem t145403_ok : checkTreeNode 12 85 12 [1,7,6,10,11,4,0,9,0,3,2] [] [] t145403 = true := by
  dsimp only [t145403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178140_ok,t178141_ok,t178142_ok]
  decide +kernel
def t145402 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145402_ok : checkTreeNode 12 85 12 [1,7,6,10,0,4,0,9,0,3,2] [11] [] t145402 = true := by
  decide +kernel
def t145401 : CertTree := (.conflictDup 0 3 8 10)
theorem t145401_ok : checkTreeNode 12 85 12 [1,7,6,9,0,4,0,10,11,3,2] [] [] t145401 = true := by
  decide +kernel
def t145400 : CertTree := (.conflictDup 2 4 5 7)
theorem t145400_ok : checkTreeNode 12 85 12 [1,7,6,9,0,4,11,10,0,3,2] [] [] t145400 = true := by
  decide +kernel
def t145399 : CertTree := (.conflictDup 2 4 4 6)
theorem t145399_ok : checkTreeNode 12 85 12 [1,7,6,9,11,4,0,10,0,3,2] [] [] t145399 = true := by
  decide +kernel
def t145398 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t145398_ok : checkTreeNode 12 85 12 [1,7,6,9,0,4,0,10,0,3,2] [11] [] t145398 = true := by
  decide +kernel
def t106031 : CertTree := (.branch false t145438 [(1,t145439),(4,t145440),(7,t145441)])
theorem t106031_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,9,0,7,3,2] [] [] t106031 = true := by
  dsimp only [t106031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145438_ok,t145439_ok,t145440_ok,t145441_ok]
  decide +kernel
def t106030 : CertTree := (.conflictDup 6 8 8 11)
theorem t106030_ok : checkTreeNode 12 85 11 [1,0,6,0,9,4,8,7,10,3,2] [] [] t106030 = true := by
  decide +kernel
def t106029 : CertTree := (.conflictDup 3 5 5 8)
theorem t106029_ok : checkTreeNode 12 85 11 [1,0,6,10,9,4,8,7,0,3,2] [] [] t106029 = true := by
  decide +kernel
def t106028 : CertTree := (.advance 0 2 t145437)
theorem t106028_ok : checkTreeNode 12 85 11 [1,10,6,0,9,4,8,7,0,3,2] [] [] t106028 = true := by
  dsimp only [t106028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145437_ok]
  decide +kernel
def t106027 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106027_ok : checkTreeNode 12 85 11 [1,0,6,0,9,4,8,7,0,3,2] [10] [] t106027 = true := by
  decide +kernel
def t106026 : CertTree := (.conflictDup 5 7 8 10)
theorem t106026_ok : checkTreeNode 12 85 11 [1,0,6,0,8,4,9,7,10,3,2] [] [] t106026 = true := by
  decide +kernel
def t106025 : CertTree := (.conflictDup 2 4 6 8)
theorem t106025_ok : checkTreeNode 12 85 11 [1,0,6,10,8,4,9,7,0,3,2] [] [] t106025 = true := by
  decide +kernel
def t106024 : CertTree := (.conflictDup 1 3 6 8)
theorem t106024_ok : checkTreeNode 12 85 11 [1,10,6,0,8,4,9,7,0,3,2] [] [] t106024 = true := by
  decide +kernel
def t106023 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106023_ok : checkTreeNode 12 85 11 [1,0,6,0,8,4,9,7,0,3,2] [10] [] t106023 = true := by
  decide +kernel
def t106022 : CertTree := (.branch false t145433 [(3,t145434),(6,t145435),(8,t145436)])
theorem t106022_ok : checkTreeNode 12 85 11 [1,9,6,0,8,4,0,7,0,3,2] [] [] t106022 = true := by
  dsimp only [t106022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145433_ok,t145434_ok,t145435_ok,t145436_ok]
  decide +kernel
def t106021 : CertTree := (.conflictDup 5 7 8 10)
theorem t106021_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,9,7,10,3,2] [] [] t106021 = true := by
  decide +kernel
def t106020 : CertTree := (.conflictDup 2 4 4 6)
theorem t106020_ok : checkTreeNode 12 85 11 [1,0,6,8,10,4,9,7,0,3,2] [] [] t106020 = true := by
  decide +kernel
def t106019 : CertTree := (.conflictDup 1 3 6 8)
theorem t106019_ok : checkTreeNode 12 85 11 [1,10,6,8,0,4,9,7,0,3,2] [] [] t106019 = true := by
  decide +kernel
def t106018 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106018_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,9,7,0,3,2] [10] [] t106018 = true := by
  decide +kernel
def t106017 : CertTree := (.branch false t145429 [(4,t145430),(6,t145431),(8,t145432)])
theorem t106017_ok : checkTreeNode 12 85 11 [1,9,6,8,0,4,0,7,0,3,2] [] [] t106017 = true := by
  dsimp only [t106017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145429_ok,t145430_ok,t145431_ok,t145432_ok]
  decide +kernel
def t106016 : CertTree := (.conflictDup 0 3 8 11)
theorem t106016_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,0,7,10,3,2] [] [] t106016 = true := by
  decide +kernel
def t106015 : CertTree := (.conflictDup 1 3 5 7)
theorem t106015_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,10,7,0,3,2] [] [] t106015 = true := by
  decide +kernel
def t106014 : CertTree := (.conflictDup 1 3 4 6)
theorem t106014_ok : checkTreeNode 12 85 11 [1,8,6,0,10,4,0,7,0,3,2] [] [] t106014 = true := by
  decide +kernel
def t106013 : CertTree := (.branch false t145425 [(4,t145426),(6,t145427),(8,t145428)])
theorem t106013_ok : checkTreeNode 12 85 11 [1,8,6,10,0,4,0,7,0,3,2] [] [] t106013 = true := by
  dsimp only [t106013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145425_ok,t145426_ok,t145427_ok,t145428_ok]
  decide +kernel
def t106012 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t106012_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,0,7,0,3,2] [10] [] t106012 = true := by
  decide +kernel
def t106011 : CertTree := (.conflictDup 6 8 8 11)
theorem t106011_ok : checkTreeNode 12 85 11 [1,0,6,0,9,4,7,8,10,3,2] [] [] t106011 = true := by
  decide +kernel
def t106010 : CertTree := (.conflictDup 3 5 5 8)
theorem t106010_ok : checkTreeNode 12 85 11 [1,0,6,10,9,4,7,8,0,3,2] [] [] t106010 = true := by
  decide +kernel
def t106009 : CertTree := (.conflictDup 0 2 5 7)
theorem t106009_ok : checkTreeNode 12 85 11 [1,10,6,0,9,4,7,8,0,3,2] [] [] t106009 = true := by
  decide +kernel
def t106008 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106008_ok : checkTreeNode 12 85 11 [1,0,6,0,9,4,7,8,0,3,2] [10] [] t106008 = true := by
  decide +kernel
def t106007 : CertTree := (.conflictDup 4 7 7 9)
theorem t106007_ok : checkTreeNode 12 85 11 [1,0,6,0,8,4,7,9,10,3,2] [] [] t106007 = true := by
  decide +kernel
def t106006 : CertTree := (.conflictDup 2 4 6 8)
theorem t106006_ok : checkTreeNode 12 85 11 [1,0,6,10,8,4,7,9,0,3,2] [] [] t106006 = true := by
  decide +kernel
def t106005 : CertTree := (.conflictDup 1 3 6 8)
theorem t106005_ok : checkTreeNode 12 85 11 [1,10,6,0,8,4,7,9,0,3,2] [] [] t106005 = true := by
  decide +kernel
def t106004 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t106004_ok : checkTreeNode 12 85 11 [1,0,6,0,8,4,7,9,0,3,2] [10] [] t106004 = true := by
  decide +kernel
def t106003 : CertTree := (.advance 5 7 t145424)
theorem t106003_ok : checkTreeNode 12 85 11 [1,9,6,0,8,4,7,0,0,3,2] [] [] t106003 = true := by
  dsimp only [t106003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145424_ok]
  decide +kernel
def t106002 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t106002_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,7,9,10,3,2] [] [] t106002 = true := by
  decide +kernel
def t106001 : CertTree := (.conflictDup 2 4 4 6)
theorem t106001_ok : checkTreeNode 12 85 11 [1,0,6,8,10,4,7,9,0,3,2] [] [] t106001 = true := by
  decide +kernel
def t106000 : CertTree := (.conflictDup 1 3 6 8)
theorem t106000_ok : checkTreeNode 12 85 11 [1,10,6,8,0,4,7,9,0,3,2] [] [] t106000 = true := by
  decide +kernel
def t105999 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105999_ok : checkTreeNode 12 85 11 [1,0,6,8,0,4,7,9,0,3,2] [10] [] t105999 = true := by
  decide +kernel
def t105998 : CertTree := (.advance 5 7 t145423)
theorem t105998_ok : checkTreeNode 12 85 11 [1,9,6,8,0,4,7,0,0,3,2] [] [] t105998 = true := by
  dsimp only [t105998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145423_ok]
  decide +kernel
def t105997 : CertTree := (.conflictDup 0 3 8 11)
theorem t105997_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,7,0,10,3,2] [] [] t105997 = true := by
  decide +kernel
def t105996 : CertTree := (.advance 5 7 t145422)
theorem t105996_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,7,10,0,3,2] [] [] t105996 = true := by
  dsimp only [t105996, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145422_ok]
  decide +kernel
def t105995 : CertTree := (.conflictDup 1 3 4 6)
theorem t105995_ok : checkTreeNode 12 85 11 [1,8,6,0,10,4,7,0,0,3,2] [] [] t105995 = true := by
  decide +kernel
def t105994 : CertTree := (.advance 5 7 t145421)
theorem t105994_ok : checkTreeNode 12 85 11 [1,8,6,10,0,4,7,0,0,3,2] [] [] t105994 = true := by
  dsimp only [t105994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145421_ok]
  decide +kernel
def t105993 : CertTree := (.dual 48 [(2,p 0xbae5a0e25062278c41852082902),(1,p 0xbae4a0e21061e68a41842082102),(2,p 0xbae420e21061e68841842082102),(3,p 0x5d121071a2908),(1,p 0x2108162108)] [])
theorem t105993_ok : checkTreeNode 12 85 11 [1,8,6,0,0,4,7,0,0,3,2] [10] [] t105993 = true := by
  decide +kernel
def t105992 : CertTree := (.conflictDup 5 7 8 10)
theorem t105992_ok : checkTreeNode 12 85 11 [1,0,6,0,7,4,9,8,10,3,2] [] [] t105992 = true := by
  decide +kernel
def t105991 : CertTree := (.conflictDup 3 5 6 8)
theorem t105991_ok : checkTreeNode 12 85 11 [1,0,6,10,7,4,9,8,0,3,2] [] [] t105991 = true := by
  decide +kernel
def t105990 : CertTree := (.conflictDup 0 3 6 8)
theorem t105990_ok : checkTreeNode 12 85 11 [1,10,6,0,7,4,9,8,0,3,2] [] [] t105990 = true := by
  decide +kernel
def t105989 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105989_ok : checkTreeNode 12 85 11 [1,0,6,0,7,4,9,8,0,3,2] [10] [] t105989 = true := by
  decide +kernel
def t105988 : CertTree := (.advance 4 6 t145420)
theorem t105988_ok : checkTreeNode 12 85 11 [1,9,6,0,7,4,0,8,0,3,2] [] [] t105988 = true := by
  dsimp only [t105988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145420_ok]
  decide +kernel
def t105987 : CertTree := (.conflictDup 4 7 7 9)
theorem t105987_ok : checkTreeNode 12 85 11 [1,0,6,0,7,4,8,9,10,3,2] [] [] t105987 = true := by
  decide +kernel
def t105986 : CertTree := (.conflictDup 3 5 6 8)
theorem t105986_ok : checkTreeNode 12 85 11 [1,0,6,10,7,4,8,9,0,3,2] [] [] t105986 = true := by
  decide +kernel
def t105985 : CertTree := (.conflictDup 0 3 6 8)
theorem t105985_ok : checkTreeNode 12 85 11 [1,10,6,0,7,4,8,9,0,3,2] [] [] t105985 = true := by
  decide +kernel
def t105984 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t105984_ok : checkTreeNode 12 85 11 [1,0,6,0,7,4,8,9,0,3,2] [10] [] t105984 = true := by
  decide +kernel
def t105983 : CertTree := (.advance 4 6 t145419)
theorem t105983_ok : checkTreeNode 12 85 11 [1,9,6,0,7,4,8,0,0,3,2] [] [] t105983 = true := by
  dsimp only [t105983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145419_ok]
  decide +kernel
def t105982 : CertTree := (.conflictDup 0 3 8 11)
theorem t105982_ok : checkTreeNode 12 85 11 [1,8,6,0,7,4,0,0,10,3,2] [] [] t105982 = true := by
  decide +kernel
def t105981 : CertTree := (.advance 4 6 t145418)
theorem t105981_ok : checkTreeNode 12 85 11 [1,8,6,0,7,4,0,10,0,3,2] [] [] t105981 = true := by
  dsimp only [t105981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145418_ok]
  decide +kernel
def t105980 : CertTree := (.conflictDup 1 3 5 7)
theorem t105980_ok : checkTreeNode 12 85 11 [1,8,6,0,7,4,10,0,0,3,2] [] [] t105980 = true := by
  decide +kernel
def t105979 : CertTree := (.dual 6 [(1,p 0xbae890730739439c8)] [])
theorem t105979_ok : checkTreeNode 12 85 11 [1,8,6,10,7,4,0,0,0,3,2] [] [] t105979 = true := by
  decide +kernel
def t105978 : CertTree := (.dual 48 [(2,p 0xbaeb92730839478c41852082902),(1,p 0xbae990730739468a41842082102),(2,p 0xbae890730739468841842082102),(3,p 0x5d14473982908),(1,p 0x44739c2108)] [])
theorem t105978_ok : checkTreeNode 12 85 11 [1,8,6,0,7,4,0,0,0,3,2] [10] [] t105978 = true := by
  decide +kernel
def t105977 : CertTree := (.branch false t145414 [(4,t145415),(6,t145416),(8,t145417)])
theorem t105977_ok : checkTreeNode 12 85 11 [1,9,6,7,0,4,0,8,0,3,2] [] [] t105977 = true := by
  dsimp only [t105977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145414_ok,t145415_ok,t145416_ok,t145417_ok]
  decide +kernel
def t105976 : CertTree := (.conflictDup 2 4 8 10)
theorem t105976_ok : checkTreeNode 12 85 11 [1,0,6,7,0,4,8,9,10,3,2] [] [] t105976 = true := by
  decide +kernel
def t105975 : CertTree := (.conflictDup 3 5 6 8)
theorem t105975_ok : checkTreeNode 12 85 11 [1,0,6,7,10,4,8,9,0,3,2] [] [] t105975 = true := by
  decide +kernel
def t105974 : CertTree := (.conflictDup 0 3 6 8)
theorem t105974_ok : checkTreeNode 12 85 11 [1,10,6,7,0,4,8,9,0,3,2] [] [] t105974 = true := by
  decide +kernel
def t105973 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t105973_ok : checkTreeNode 12 85 11 [1,0,6,7,0,4,8,9,0,3,2] [10] [] t105973 = true := by
  decide +kernel
def t105972 : CertTree := (.branch false t145410 [(4,t145411),(7,t145412),(8,t145413)])
theorem t105972_ok : checkTreeNode 12 85 11 [1,9,6,7,0,4,8,0,0,3,2] [] [] t105972 = true := by
  dsimp only [t105972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145410_ok,t145411_ok,t145412_ok,t145413_ok]
  decide +kernel
def t105971 : CertTree := (.conflictDup 0 3 8 11)
theorem t105971_ok : checkTreeNode 12 85 11 [1,8,6,7,0,4,0,0,10,3,2] [] [] t105971 = true := by
  decide +kernel
def t105970 : CertTree := (.branch false t145406 [(4,t145407),(6,t145408),(8,t145409)])
theorem t105970_ok : checkTreeNode 12 85 11 [1,8,6,7,0,4,0,10,0,3,2] [] [] t105970 = true := by
  dsimp only [t105970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145406_ok,t145407_ok,t145408_ok,t145409_ok]
  decide +kernel
def t105969 : CertTree := (.conflictDup 1 3 5 7)
theorem t105969_ok : checkTreeNode 12 85 11 [1,8,6,7,0,4,10,0,0,3,2] [] [] t105969 = true := by
  decide +kernel
def t105968 : CertTree := (.conflictDup 1 3 4 6)
theorem t105968_ok : checkTreeNode 12 85 11 [1,8,6,7,10,4,0,0,0,3,2] [] [] t105968 = true := by
  decide +kernel
def t105967 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t105967_ok : checkTreeNode 12 85 11 [1,8,6,7,0,4,0,0,0,3,2] [10] [] t105967 = true := by
  decide +kernel
def t105966 : CertTree := (.conflictDup 1 3 8 10)
theorem t105966_ok : checkTreeNode 12 85 11 [1,7,6,0,0,4,0,9,10,3,2] [] [] t105966 = true := by
  decide +kernel
def t105965 : CertTree := (.conflictDup 0 3 5 7)
theorem t105965_ok : checkTreeNode 12 85 11 [1,7,6,0,0,4,10,9,0,3,2] [] [] t105965 = true := by
  decide +kernel
def t105964 : CertTree := (.conflictDup 0 3 4 6)
theorem t105964_ok : checkTreeNode 12 85 11 [1,7,6,0,10,4,0,9,0,3,2] [] [] t105964 = true := by
  decide +kernel
def t105963 : CertTree := (.branch false t145402 [(4,t145403),(6,t145404),(8,t145405)])
theorem t105963_ok : checkTreeNode 12 85 11 [1,7,6,10,0,4,0,9,0,3,2] [] [] t105963 = true := by
  dsimp only [t105963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145402_ok,t145403_ok,t145404_ok,t145405_ok]
  decide +kernel
def t105962 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t105962_ok : checkTreeNode 12 85 11 [1,7,6,0,0,4,0,9,0,3,2] [10] [] t105962 = true := by
  decide +kernel
def t105961 : CertTree := (.conflictDup 2 4 8 11)
theorem t105961_ok : checkTreeNode 12 85 11 [1,7,6,9,0,4,0,0,10,3,2] [] [] t105961 = true := by
  decide +kernel
def t105960 : CertTree := (.branch false t145398 [(4,t145399),(6,t145400),(8,t145401)])
theorem t105960_ok : checkTreeNode 12 85 11 [1,7,6,9,0,4,0,10,0,3,2] [] [] t105960 = true := by
  dsimp only [t105960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145398_ok,t145399_ok,t145400_ok,t145401_ok]
  decide +kernel
def t105959 : CertTree := (.conflictDup 0 3 5 7)
theorem t105959_ok : checkTreeNode 12 85 11 [1,7,6,9,0,4,10,0,0,3,2] [] [] t105959 = true := by
  decide +kernel
def t105958 : CertTree := (.conflictDup 0 3 4 6)
theorem t105958_ok : checkTreeNode 12 85 11 [1,7,6,9,10,4,0,0,0,3,2] [] [] t105958 = true := by
  decide +kernel
def t105957 : CertTree := (.dual 48 [(2,p 0xbaeb9273111ca40c51852882942),(1,p 0x2eba641cc3c62902946),(2,p 0x175d120e61e3148),(3,p 0x174511ce61a2948),(1,p 0x44739c294a)] [])
theorem t105957_ok : checkTreeNode 12 85 11 [1,7,6,9,0,4,0,0,0,3,2] [10] [] t105957 = true := by
  decide +kernel
def t68080 : CertTree := (.dual 10002 [(714,p 0x1724e61e314818a3122082),(238,p 0x1120e61a314818a3122082),(477,p 0x1120e61a314814a3122082),(238,p 0x111ce61a314814a3122082)] [])
theorem t68080_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,0,9,7,3,2] [] [] t68080 = true := by
  decide +kernel
def t68079 : CertTree := (.advance 8 10 t106031)
theorem t68079_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,9,0,7,3,2] [] [] t68079 = true := by
  dsimp only [t68079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106031_ok]
  decide +kernel
def t68078 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(833,p 0x99e39cc1ce50e1882),(833,p 0x39ce)] [])
theorem t68078_ok : checkTreeNode 12 85 10 [1,0,6,8,9,4,0,0,7,3,2] [] [] t68078 = true := by
  decide +kernel
def t68077 : CertTree := (.conflictDup 0 2 8 10)
theorem t68077_ok : checkTreeNode 12 85 10 [1,9,6,8,0,4,0,0,7,3,2] [] [] t68077 = true := by
  decide +kernel
def t68076 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t68076_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,0,0,7,3,2] [9] [] t68076 = true := by
  decide +kernel
def t68075 : CertTree := (.conflictDup 5 7 8 10)
theorem t68075_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,8,7,9,3,2] [] [] t68075 = true := by
  decide +kernel
def t68074 : CertTree := (.branch false t106027 [(1,t106028),(3,t106029),(8,t106030)])
theorem t68074_ok : checkTreeNode 12 85 10 [1,0,6,0,9,4,8,7,0,3,2] [] [] t68074 = true := by
  dsimp only [t68074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106027_ok,t106028_ok,t106029_ok,t106030_ok]
  decide +kernel
def t68073 : CertTree := (.conflictDup 2 4 6 8)
theorem t68073_ok : checkTreeNode 12 85 10 [1,0,6,9,0,4,8,7,0,3,2] [] [] t68073 = true := by
  decide +kernel
def t68072 : CertTree := (.conflictDup 1 3 6 8)
theorem t68072_ok : checkTreeNode 12 85 10 [1,9,6,0,0,4,8,7,0,3,2] [] [] t68072 = true := by
  decide +kernel
def t68071 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68071_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,8,7,0,3,2] [9] [] t68071 = true := by
  decide +kernel
def t68070 : CertTree := (.conflictDup 4 6 8 10)
theorem t68070_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,0,7,9,3,2] [] [] t68070 = true := by
  decide +kernel
def t68069 : CertTree := (.branch false t106023 [(1,t106024),(3,t106025),(8,t106026)])
theorem t68069_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,9,7,0,3,2] [] [] t68069 = true := by
  dsimp only [t68069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106023_ok,t106024_ok,t106025_ok,t106026_ok]
  decide +kernel
def t68068 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t68068_ok : checkTreeNode 12 85 10 [1,0,6,9,8,4,0,7,0,3,2] [] [] t68068 = true := by
  decide +kernel
def t68067 : CertTree := (.advance 0 2 t106022)
theorem t68067_ok : checkTreeNode 12 85 10 [1,9,6,0,8,4,0,7,0,3,2] [] [] t68067 = true := by
  dsimp only [t68067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106022_ok]
  decide +kernel
def t68066 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68066_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,0,7,0,3,2] [9] [] t68066 = true := by
  decide +kernel
def t68065 : CertTree := (.conflictDup 2 4 8 11)
theorem t68065_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,0,7,9,3,2] [] [] t68065 = true := by
  decide +kernel
def t68064 : CertTree := (.branch false t106018 [(1,t106019),(4,t106020),(8,t106021)])
theorem t68064_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,9,7,0,3,2] [] [] t68064 = true := by
  dsimp only [t68064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106018_ok,t106019_ok,t106020_ok,t106021_ok]
  decide +kernel
def t68063 : CertTree := (.dual 10002 [(833,p 0x2e5a5044839841ca1ce4122082),(834,p 0x172d282241cc1ce5122082)] [])
theorem t68063_ok : checkTreeNode 12 85 10 [1,0,6,8,9,4,0,7,0,3,2] [] [] t68063 = true := by
  decide +kernel
def t68062 : CertTree := (.advance 0 2 t106017)
theorem t68062_ok : checkTreeNode 12 85 10 [1,9,6,8,0,4,0,7,0,3,2] [] [] t68062 = true := by
  dsimp only [t68062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106017_ok]
  decide +kernel
def t68061 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68061_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,0,7,0,3,2] [9] [] t68061 = true := by
  decide +kernel
def t68060 : CertTree := (.branch false t106012 [(3,t106013),(4,t106014),(6,t106015),(8,t106016)])
theorem t68060_ok : checkTreeNode 12 85 10 [1,8,6,0,0,4,0,7,0,3,2] [] [] t68060 = true := by
  dsimp only [t68060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106012_ok,t106013_ok,t106014_ok,t106015_ok,t106016_ok]
  decide +kernel
def t68059 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t68059_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,7,8,9,3,2] [] [] t68059 = true := by
  decide +kernel
def t68058 : CertTree := (.branch false t106008 [(1,t106009),(3,t106010),(8,t106011)])
theorem t68058_ok : checkTreeNode 12 85 10 [1,0,6,0,9,4,7,8,0,3,2] [] [] t68058 = true := by
  dsimp only [t68058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106008_ok,t106009_ok,t106010_ok,t106011_ok]
  decide +kernel
def t68057 : CertTree := (.conflictDup 2 4 6 8)
theorem t68057_ok : checkTreeNode 12 85 10 [1,0,6,9,0,4,7,8,0,3,2] [] [] t68057 = true := by
  decide +kernel
def t68056 : CertTree := (.conflictDup 1 3 6 8)
theorem t68056_ok : checkTreeNode 12 85 10 [1,9,6,0,0,4,7,8,0,3,2] [] [] t68056 = true := by
  decide +kernel
def t68055 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t68055_ok : checkTreeNode 12 85 10 [1,0,6,0,0,4,7,8,0,3,2] [9] [] t68055 = true := by
  decide +kernel
def t68054 : CertTree := (.conflictDup 4 6 8 10)
theorem t68054_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,7,0,9,3,2] [] [] t68054 = true := by
  decide +kernel
def t68053 : CertTree := (.branch false t106004 [(1,t106005),(3,t106006),(8,t106007)])
theorem t68053_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,7,9,0,3,2] [] [] t68053 = true := by
  dsimp only [t68053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106004_ok,t106005_ok,t106006_ok,t106007_ok]
  decide +kernel
def t68052 : CertTree := (.dual 10000 [(769,p 0x175c941c420c2105122082),(385,p 0xbae420e2106122082),(384,p 0xba2420e21060e1882),(385,p 0x1721080e1882)] [])
theorem t68052_ok : checkTreeNode 12 85 10 [1,0,6,9,8,4,7,0,0,3,2] [] [] t68052 = true := by
  decide +kernel
def t68051 : CertTree := (.advance 0 2 t106003)
theorem t68051_ok : checkTreeNode 12 85 10 [1,9,6,0,8,4,7,0,0,3,2] [] [] t68051 = true := by
  dsimp only [t68051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106003_ok]
  decide +kernel
def t68050 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68050_ok : checkTreeNode 12 85 10 [1,0,6,0,8,4,7,0,0,3,2] [9] [] t68050 = true := by
  decide +kernel
def t68049 : CertTree := (.conflictDup 2 4 8 11)
theorem t68049_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,7,0,9,3,2] [] [] t68049 = true := by
  decide +kernel
def t68048 : CertTree := (.branch false t105999 [(1,t106000),(4,t106001),(8,t106002)])
theorem t68048_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,7,9,0,3,2] [] [] t68048 = true := by
  dsimp only [t68048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105999_ok,t106000_ok,t106001_ok,t106002_ok]
  decide +kernel
def t68047 : CertTree := (.dual 6 [(1,p 0xbae420e2106122082)] [])
theorem t68047_ok : checkTreeNode 12 85 10 [1,0,6,8,9,4,7,0,0,3,2] [] [] t68047 = true := by
  decide +kernel
def t68046 : CertTree := (.advance 0 2 t105998)
theorem t68046_ok : checkTreeNode 12 85 10 [1,9,6,8,0,4,7,0,0,3,2] [] [] t68046 = true := by
  dsimp only [t68046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105998_ok]
  decide +kernel
def t68045 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68045_ok : checkTreeNode 12 85 10 [1,0,6,8,0,4,7,0,0,3,2] [9] [] t68045 = true := by
  decide +kernel
def t68044 : CertTree := (.branch false t105993 [(3,t105994),(4,t105995),(7,t105996),(8,t105997)])
theorem t68044_ok : checkTreeNode 12 85 10 [1,8,6,0,0,4,7,0,0,3,2] [] [] t68044 = true := by
  dsimp only [t68044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105993_ok,t105994_ok,t105995_ok,t105996_ok,t105997_ok]
  decide +kernel
def t68043 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t68043_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,0,8,9,3,2] [] [] t68043 = true := by
  decide +kernel
def t68042 : CertTree := (.branch false t105989 [(1,t105990),(3,t105991),(8,t105992)])
theorem t68042_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,9,8,0,3,2] [] [] t68042 = true := by
  dsimp only [t68042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105989_ok,t105990_ok,t105991_ok,t105992_ok]
  decide +kernel
def t68041 : CertTree := (.dual 10003 [(556,p 0x2e5a5044839841ca20e4122082),(1111,p 0x172d282241cc1ce5122082)] [])
theorem t68041_ok : checkTreeNode 12 85 10 [1,0,6,9,7,4,0,8,0,3,2] [] [] t68041 = true := by
  decide +kernel
def t68040 : CertTree := (.advance 0 2 t105988)
theorem t68040_ok : checkTreeNode 12 85 10 [1,9,6,0,7,4,0,8,0,3,2] [] [] t68040 = true := by
  dsimp only [t68040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105988_ok]
  decide +kernel
def t68039 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t68039_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,0,8,0,3,2] [9] [] t68039 = true := by
  decide +kernel
def t68038 : CertTree := (.conflictDup 5 7 8 10)
theorem t68038_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,8,0,9,3,2] [] [] t68038 = true := by
  decide +kernel
def t68037 : CertTree := (.branch false t105984 [(1,t105985),(3,t105986),(8,t105987)])
theorem t68037_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,8,9,0,3,2] [] [] t68037 = true := by
  dsimp only [t68037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105984_ok,t105985_ok,t105986_ok,t105987_ok]
  decide +kernel
def t68036 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t68036_ok : checkTreeNode 12 85 10 [1,0,6,9,7,4,8,0,0,3,2] [] [] t68036 = true := by
  decide +kernel
def t68035 : CertTree := (.advance 0 2 t105983)
theorem t68035_ok : checkTreeNode 12 85 10 [1,9,6,0,7,4,8,0,0,3,2] [] [] t68035 = true := by
  dsimp only [t68035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105983_ok]
  decide +kernel
def t68034 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t68034_ok : checkTreeNode 12 85 10 [1,0,6,0,7,4,8,0,0,3,2] [9] [] t68034 = true := by
  decide +kernel
def t68033 : CertTree := (.branch false t105978 [(3,t105979),(6,t105980),(7,t105981),(8,t105982)])
theorem t68033_ok : checkTreeNode 12 85 10 [1,8,6,0,7,4,0,0,0,3,2] [] [] t68033 = true := by
  dsimp only [t68033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105978_ok,t105979_ok,t105980_ok,t105981_ok,t105982_ok]
  decide +kernel
def t68032 : CertTree := (.dual 10002 [(714,p 0x1724e61e314818a3122082),(238,p 0x1120e61a314818a3122082),(477,p 0x1120e61a314814a3122082),(238,p 0x111ce61a314814a3122082)] [])
theorem t68032_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,0,8,9,3,2] [] [] t68032 = true := by
  decide +kernel
def t68031 : CertTree := (.conflictDup 2 4 5 7)
theorem t68031_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,9,8,0,3,2] [] [] t68031 = true := by
  decide +kernel
def t68030 : CertTree := (.conflictDup 2 4 4 6)
theorem t68030_ok : checkTreeNode 12 85 10 [1,0,6,7,9,4,0,8,0,3,2] [] [] t68030 = true := by
  decide +kernel
def t68029 : CertTree := (.advance 0 2 t105977)
theorem t68029_ok : checkTreeNode 12 85 10 [1,9,6,7,0,4,0,8,0,3,2] [] [] t68029 = true := by
  dsimp only [t68029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105977_ok]
  decide +kernel
def t68028 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t68028_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,0,8,0,3,2] [9] [] t68028 = true := by
  decide +kernel
def t68027 : CertTree := (.conflictDup 5 7 8 10)
theorem t68027_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,8,0,9,3,2] [] [] t68027 = true := by
  decide +kernel
def t68026 : CertTree := (.branch false t105973 [(1,t105974),(4,t105975),(8,t105976)])
theorem t68026_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,8,9,0,3,2] [] [] t68026 = true := by
  dsimp only [t68026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105973_ok,t105974_ok,t105975_ok,t105976_ok]
  decide +kernel
def t68025 : CertTree := (.conflictDup 2 4 4 6)
theorem t68025_ok : checkTreeNode 12 85 10 [1,0,6,7,9,4,8,0,0,3,2] [] [] t68025 = true := by
  decide +kernel
def t68024 : CertTree := (.advance 0 2 t105972)
theorem t68024_ok : checkTreeNode 12 85 10 [1,9,6,7,0,4,8,0,0,3,2] [] [] t68024 = true := by
  dsimp only [t68024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105972_ok]
  decide +kernel
def t68023 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t68023_ok : checkTreeNode 12 85 10 [1,0,6,7,0,4,8,0,0,3,2] [9] [] t68023 = true := by
  decide +kernel
def t68022 : CertTree := (.branch false t105967 [(4,t105968),(6,t105969),(7,t105970),(8,t105971)])
theorem t68022_ok : checkTreeNode 12 85 10 [1,8,6,7,0,4,0,0,0,3,2] [] [] t68022 = true := by
  dsimp only [t68022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105967_ok,t105968_ok,t105969_ok,t105970_ok,t105971_ok]
  decide +kernel
def t68021 : CertTree := (.conflictDup 0 3 8 11)
theorem t68021_ok : checkTreeNode 12 85 10 [1,7,6,0,0,4,0,0,9,3,2] [] [] t68021 = true := by
  decide +kernel
def t68020 : CertTree := (.branch false t105962 [(3,t105963),(4,t105964),(6,t105965),(8,t105966)])
theorem t68020_ok : checkTreeNode 12 85 10 [1,7,6,0,0,4,0,9,0,3,2] [] [] t68020 = true := by
  dsimp only [t68020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105962_ok,t105963_ok,t105964_ok,t105965_ok,t105966_ok]
  decide +kernel
def t68019 : CertTree := (.conflictDup 1 3 5 7)
theorem t68019_ok : checkTreeNode 12 85 10 [1,7,6,0,0,4,9,0,0,3,2] [] [] t68019 = true := by
  decide +kernel
def t68018 : CertTree := (.conflictDup 1 3 4 6)
theorem t68018_ok : checkTreeNode 12 85 10 [1,7,6,0,9,4,0,0,0,3,2] [] [] t68018 = true := by
  decide +kernel
def t68017 : CertTree := (.branch false t105957 [(4,t105958),(6,t105959),(7,t105960),(8,t105961)])
theorem t68017_ok : checkTreeNode 12 85 10 [1,7,6,9,0,4,0,0,0,3,2] [] [] t68017 = true := by
  dsimp only [t68017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105957_ok,t105958_ok,t105959_ok,t105960_ok,t105961_ok]
  decide +kernel
def t68016 : CertTree := (.dual 48 [(2,p 0x175d724e62278c41852082902),(1,p 0x175d320e61e68a41842082102),(2,p 0x175d120e61e68841842082102),(3,p 0x174511ce61a2908),(1,p 0x111ce7162108)] [])
theorem t68016_ok : checkTreeNode 12 85 10 [1,7,6,0,0,4,0,0,0,3,2] [9] [] t68016 = true := by
  decide +kernel
def t36569 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36569_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,8,7,3,2] [] [] t36569 = true := by
  decide +kernel
def t36568 : CertTree := (.conflictDup 5 7 8 11)
theorem t36568_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,8,0,7,3,2] [] [] t36568 = true := by
  decide +kernel
def t36567 : CertTree := (.conflictDup 4 6 8 11)
theorem t36567_ok : checkTreeNode 12 85 9 [1,0,6,0,8,4,0,0,7,3,2] [] [] t36567 = true := by
  decide +kernel
def t36566 : CertTree := (.branch false t68076 [(1,t68077),(4,t68078),(6,t68079),(7,t68080)])
theorem t36566_ok : checkTreeNode 12 85 9 [1,0,6,8,0,4,0,0,7,3,2] [] [] t36566 = true := by
  dsimp only [t36566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68076_ok,t68077_ok,t68078_ok,t68079_ok,t68080_ok]
  decide +kernel
def t36565 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t36565_ok : checkTreeNode 12 85 9 [1,8,6,0,0,4,0,0,7,3,2] [] [] t36565 = true := by
  decide +kernel
def t36564 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t36564_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,0,7,3,2] [8] [] t36564 = true := by
  decide +kernel
def t36563 : CertTree := (.dual 10001 [(213,p 0x2e51cc44d1883122082),(319,p 0x2641cc3cd1883122082),(319,p 0x2241cc3cd14830e1882),(1383,p 0x2239cc34b10830e1882)] [])
theorem t36563_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,7,8,3,2] [] [] t36563 = true := by
  decide +kernel
def t36562 : CertTree := (.branch false t68071 [(1,t68072),(3,t68073),(4,t68074),(8,t68075)])
theorem t36562_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,8,7,0,3,2] [] [] t36562 = true := by
  dsimp only [t36562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68071_ok,t68072_ok,t68073_ok,t68074_ok,t68075_ok]
  decide +kernel
def t36561 : CertTree := (.branch false t68066 [(1,t68067),(3,t68068),(6,t68069),(8,t68070)])
theorem t36561_ok : checkTreeNode 12 85 9 [1,0,6,0,8,4,0,7,0,3,2] [] [] t36561 = true := by
  dsimp only [t36561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68066_ok,t68067_ok,t68068_ok,t68069_ok,t68070_ok]
  decide +kernel
def t36560 : CertTree := (.branch false t68061 [(1,t68062),(4,t68063),(6,t68064),(8,t68065)])
theorem t36560_ok : checkTreeNode 12 85 9 [1,0,6,8,0,4,0,7,0,3,2] [] [] t36560 = true := by
  dsimp only [t36560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68061_ok,t68062_ok,t68063_ok,t68064_ok,t68065_ok]
  decide +kernel
def t36559 : CertTree := (.advance 0 2 t68060)
theorem t36559_ok : checkTreeNode 12 85 9 [1,8,6,0,0,4,0,7,0,3,2] [] [] t36559 = true := by
  dsimp only [t36559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68060_ok]
  decide +kernel
def t36558 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t36558_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,0,7,0,3,2] [8] [] t36558 = true := by
  decide +kernel
def t36557 : CertTree := (.conflictDup 5 7 8 10)
theorem t36557_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,7,0,8,3,2] [] [] t36557 = true := by
  decide +kernel
def t36556 : CertTree := (.branch false t68055 [(1,t68056),(3,t68057),(4,t68058),(8,t68059)])
theorem t36556_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,7,8,0,3,2] [] [] t36556 = true := by
  dsimp only [t36556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68055_ok,t68056_ok,t68057_ok,t68058_ok,t68059_ok]
  decide +kernel
def t36555 : CertTree := (.branch false t68050 [(1,t68051),(3,t68052),(7,t68053),(8,t68054)])
theorem t36555_ok : checkTreeNode 12 85 9 [1,0,6,0,8,4,7,0,0,3,2] [] [] t36555 = true := by
  dsimp only [t36555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68050_ok,t68051_ok,t68052_ok,t68053_ok,t68054_ok]
  decide +kernel
def t36554 : CertTree := (.branch false t68045 [(1,t68046),(4,t68047),(7,t68048),(8,t68049)])
theorem t36554_ok : checkTreeNode 12 85 9 [1,0,6,8,0,4,7,0,0,3,2] [] [] t36554 = true := by
  dsimp only [t36554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68045_ok,t68046_ok,t68047_ok,t68048_ok,t68049_ok]
  decide +kernel
def t36553 : CertTree := (.advance 0 2 t68044)
theorem t36553_ok : checkTreeNode 12 85 9 [1,8,6,0,0,4,7,0,0,3,2] [] [] t36553 = true := by
  dsimp only [t36553, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68044_ok]
  decide +kernel
def t36552 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t36552_ok : checkTreeNode 12 85 9 [1,0,6,0,0,4,7,0,0,3,2] [8] [] t36552 = true := by
  decide +kernel
def t36551 : CertTree := (.conflictDup 4 6 8 10)
theorem t36551_ok : checkTreeNode 12 85 9 [1,0,6,0,7,4,0,0,8,3,2] [] [] t36551 = true := by
  decide +kernel
def t36550 : CertTree := (.branch false t68039 [(1,t68040),(3,t68041),(6,t68042),(8,t68043)])
theorem t36550_ok : checkTreeNode 12 85 9 [1,0,6,0,7,4,0,8,0,3,2] [] [] t36550 = true := by
  dsimp only [t36550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68039_ok,t68040_ok,t68041_ok,t68042_ok,t68043_ok]
  decide +kernel
def t36549 : CertTree := (.branch false t68034 [(1,t68035),(3,t68036),(7,t68037),(8,t68038)])
theorem t36549_ok : checkTreeNode 12 85 9 [1,0,6,0,7,4,8,0,0,3,2] [] [] t36549 = true := by
  dsimp only [t36549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68034_ok,t68035_ok,t68036_ok,t68037_ok,t68038_ok]
  decide +kernel
def t36548 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36548_ok : checkTreeNode 12 85 9 [1,0,6,8,7,4,0,0,0,3,2] [] [] t36548 = true := by
  decide +kernel
def t36547 : CertTree := (.advance 0 2 t68033)
theorem t36547_ok : checkTreeNode 12 85 9 [1,8,6,0,7,4,0,0,0,3,2] [] [] t36547 = true := by
  dsimp only [t36547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68033_ok]
  decide +kernel
def t36546 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t36546_ok : checkTreeNode 12 85 9 [1,0,6,0,7,4,0,0,0,3,2] [8] [] t36546 = true := by
  decide +kernel
def t36545 : CertTree := (.conflictDup 2 4 8 11)
theorem t36545_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,0,0,8,3,2] [] [] t36545 = true := by
  decide +kernel
def t36544 : CertTree := (.branch false t68028 [(1,t68029),(4,t68030),(6,t68031),(8,t68032)])
theorem t36544_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,0,8,0,3,2] [] [] t36544 = true := by
  dsimp only [t36544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68028_ok,t68029_ok,t68030_ok,t68031_ok,t68032_ok]
  decide +kernel
def t36543 : CertTree := (.branch false t68023 [(1,t68024),(4,t68025),(7,t68026),(8,t68027)])
theorem t36543_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,8,0,0,3,2] [] [] t36543 = true := by
  dsimp only [t36543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68023_ok,t68024_ok,t68025_ok,t68026_ok,t68027_ok]
  decide +kernel
def t36542 : CertTree := (.dual 6 [(1,p 0x5d744839839ca1ce4122082)] [])
theorem t36542_ok : checkTreeNode 12 85 9 [1,0,6,7,8,4,0,0,0,3,2] [] [] t36542 = true := by
  decide +kernel
def t36541 : CertTree := (.advance 0 2 t68022)
theorem t36541_ok : checkTreeNode 12 85 9 [1,8,6,7,0,4,0,0,0,3,2] [] [] t36541 = true := by
  dsimp only [t36541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68022_ok]
  decide +kernel
def t36540 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t36540_ok : checkTreeNode 12 85 9 [1,0,6,7,0,4,0,0,0,3,2] [8] [] t36540 = true := by
  decide +kernel
def t36539 : CertTree := (.branch false t68016 [(3,t68017),(4,t68018),(6,t68019),(7,t68020),(8,t68021)])
theorem t36539_ok : checkTreeNode 12 85 9 [1,7,6,0,0,4,0,0,0,3,2] [] [] t36539 = true := by
  dsimp only [t36539, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68016_ok,t68017_ok,t68018_ok,t68019_ok,t68020_ok,t68021_ok]
  decide +kernel
def t18501 : CertTree := (.branch false t36564 [(1,t36565),(3,t36566),(4,t36567),(6,t36568),(7,t36569)])
theorem t18501_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,0,7,3,2] [] [] t18501 = true := by
  dsimp only [t18501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36564_ok,t36565_ok,t36566_ok,t36567_ok,t36568_ok,t36569_ok]
  decide +kernel
def t18500 : CertTree := (.branch false t36558 [(1,t36559),(3,t36560),(4,t36561),(6,t36562),(8,t36563)])
theorem t18500_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,7,0,3,2] [] [] t18500 = true := by
  dsimp only [t18500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36558_ok,t36559_ok,t36560_ok,t36561_ok,t36562_ok,t36563_ok]
  decide +kernel
def t18499 : CertTree := (.branch false t36552 [(1,t36553),(3,t36554),(4,t36555),(7,t36556),(8,t36557)])
theorem t18499_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,7,0,0,3,2] [] [] t18499 = true := by
  dsimp only [t18499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36552_ok,t36553_ok,t36554_ok,t36555_ok,t36556_ok,t36557_ok]
  decide +kernel
def t18498 : CertTree := (.branch false t36546 [(1,t36547),(3,t36548),(6,t36549),(7,t36550),(8,t36551)])
theorem t18498_ok : checkTreeNode 12 85 8 [1,0,6,0,7,4,0,0,0,3,2] [] [] t18498 = true := by
  dsimp only [t18498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36546_ok,t36547_ok,t36548_ok,t36549_ok,t36550_ok,t36551_ok]
  decide +kernel
def t18497 : CertTree := (.branch false t36540 [(1,t36541),(4,t36542),(6,t36543),(7,t36544),(8,t36545)])
theorem t18497_ok : checkTreeNode 12 85 8 [1,0,6,7,0,4,0,0,0,3,2] [] [] t18497 = true := by
  dsimp only [t18497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36540_ok,t36541_ok,t36542_ok,t36543_ok,t36544_ok,t36545_ok]
  decide +kernel
def t18496 : CertTree := (.advance 0 2 t36539)
theorem t18496_ok : checkTreeNode 12 85 8 [1,7,6,0,0,4,0,0,0,3,2] [] [] t18496 = true := by
  dsimp only [t18496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36539_ok]
  decide +kernel
def t18495 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t18495_ok : checkTreeNode 12 85 8 [1,0,6,0,0,4,0,0,0,3,2] [7] [] t18495 = true := by
  decide +kernel
def t8630 : CertTree := (.branch false t18495 [(1,t18496),(3,t18497),(4,t18498),(6,t18499),(7,t18500),(8,t18501)])
theorem t8630_ok : checkTreeNode 12 85 7 [1,0,6,0,0,4,0,0,0,3,2] [] [] t8630 = true := by
  dsimp only [t8630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18495_ok,t18496_ok,t18497_ok,t18498_ok,t18499_ok,t18500_ok,t18501_ok]
  decide +kernel
end Pure12L85
