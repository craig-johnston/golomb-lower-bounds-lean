import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209112 : CertTree := (.conflictDup 6 8 8 10)
theorem t209112_ok : checkTreeNode 12 85 16 [1,9,3,0,7,4,15,5,14,6,2] [] [] t209112 = true := by
  decide +kernel
def t209111 : CertTree := (.conflictDup 3 5 8 11)
theorem t209111_ok : checkTreeNode 12 85 16 [1,9,3,15,7,4,0,5,14,6,2] [] [] t209111 = true := by
  decide +kernel
def t209110 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209110_ok : checkTreeNode 12 85 16 [1,9,3,0,7,4,0,5,14,6,2] [15] [] t209110 = true := by
  decide +kernel
def t209109 : CertTree := (.conflictDup 5 8 8 11)
theorem t209109_ok : checkTreeNode 12 85 16 [1,9,3,0,7,4,14,5,15,6,2] [] [] t209109 = true := by
  decide +kernel
def t209108 : CertTree := (.conflictDup 2 4 5 7)
theorem t209108_ok : checkTreeNode 12 85 16 [1,9,3,15,7,4,14,5,0,6,2] [] [] t209108 = true := by
  decide +kernel
def t209107 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209107_ok : checkTreeNode 12 85 16 [1,9,3,0,7,4,14,5,0,6,2] [15] [] t209107 = true := by
  decide +kernel
def t209106 : CertTree := (.conflictDup 5 7 7 9)
theorem t209106_ok : checkTreeNode 12 85 16 [1,10,3,0,5,4,15,7,12,6,2] [] [] t209106 = true := by
  decide +kernel
def t209105 : CertTree := (.conflictDup 3 5 8 11)
theorem t209105_ok : checkTreeNode 12 85 16 [1,10,3,15,5,4,0,7,12,6,2] [] [] t209105 = true := by
  decide +kernel
def t209104 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209104_ok : checkTreeNode 12 85 16 [1,10,3,0,5,4,0,7,12,6,2] [15] [] t209104 = true := by
  decide +kernel
def t209103 : CertTree := (.conflictDup 5 8 8 11)
theorem t209103_ok : checkTreeNode 12 85 16 [1,10,3,0,5,4,12,7,15,6,2] [] [] t209103 = true := by
  decide +kernel
def t209102 : CertTree := (.conflictDup 2 5 5 8)
theorem t209102_ok : checkTreeNode 12 85 16 [1,10,3,15,5,4,12,7,0,6,2] [] [] t209102 = true := by
  decide +kernel
def t209101 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t209101_ok : checkTreeNode 12 85 16 [1,10,3,0,5,4,12,7,0,6,2] [15] [] t209101 = true := by
  decide +kernel
def t204726 : CertTree := (.branch false t209110 [(3,t209111),(6,t209112)])
theorem t204726_ok : checkTreeNode 12 85 15 [1,9,3,0,7,4,0,5,14,6,2] [] [] t204726 = true := by
  dsimp only [t204726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209110_ok,t209111_ok,t209112_ok]
  decide +kernel
def t204725 : CertTree := (.branch false t209107 [(3,t209108),(8,t209109)])
theorem t204725_ok : checkTreeNode 12 85 15 [1,9,3,0,7,4,14,5,0,6,2] [] [] t204725 = true := by
  dsimp only [t204725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209107_ok,t209108_ok,t209109_ok]
  decide +kernel
def t204724 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t204724_ok : checkTreeNode 12 85 15 [1,9,3,14,7,4,0,5,0,6,2] [] [] t204724 = true := by
  decide +kernel
def t204723 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t204723_ok : checkTreeNode 12 85 15 [1,9,3,0,7,4,0,5,0,6,2] [14] [] t204723 = true := by
  decide +kernel
def t204722 : CertTree := (.conflictDup 6 8 8 11)
theorem t204722_ok : checkTreeNode 12 85 15 [1,12,3,7,0,4,5,14,11,6,2] [] [] t204722 = true := by
  decide +kernel
def t204721 : CertTree := (.conflictDup 0 4 4 7)
theorem t204721_ok : checkTreeNode 12 85 15 [1,12,3,7,14,4,5,0,11,6,2] [] [] t204721 = true := by
  decide +kernel
def t204720 : CertTree := (.dual 48 [(2,p 0x172d071283111ca40c51852882942),(1,p 0x5c941c420c3c62902946),(2,p 0x2e420e21061e3148),(3,p 0x1121071a2948),(1,p 0x8420294a)] [])
theorem t204720_ok : checkTreeNode 12 85 15 [1,12,3,7,0,4,5,0,11,6,2] [14] [] t204720 = true := by
  decide +kernel
def t204719 : CertTree := (.branch false t209104 [(3,t209105),(6,t209106)])
theorem t204719_ok : checkTreeNode 12 85 15 [1,10,3,0,5,4,0,7,12,6,2] [] [] t204719 = true := by
  dsimp only [t204719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209104_ok,t209105_ok,t209106_ok]
  decide +kernel
def t204718 : CertTree := (.branch false t209101 [(3,t209102),(8,t209103)])
theorem t204718_ok : checkTreeNode 12 85 15 [1,10,3,0,5,4,12,7,0,6,2] [] [] t204718 = true := by
  dsimp only [t204718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209101_ok,t209102_ok,t209103_ok]
  decide +kernel
def t193632 : CertTree := (.branch false t204723 [(3,t204724),(6,t204725),(8,t204726)])
theorem t193632_ok : checkTreeNode 12 85 14 [1,9,3,0,7,4,0,5,0,6,2] [] [] t193632 = true := by
  dsimp only [t193632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204723_ok,t204724_ok,t204725_ok,t204726_ok]
  decide +kernel
def t193631 : CertTree := (.branch false t204720 [(4,t204721),(7,t204722)])
theorem t193631_ok : checkTreeNode 12 85 14 [1,12,3,7,0,4,5,0,11,6,2] [] [] t193631 = true := by
  dsimp only [t193631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204720_ok,t204721_ok,t204722_ok]
  decide +kernel
def t193630 : CertTree := (.conflictDup 5 7 7 9)
theorem t193630_ok : checkTreeNode 12 85 14 [1,11,3,0,5,4,13,7,10,6,2] [] [] t193630 = true := by
  decide +kernel
def t193629 : CertTree := (.conflictDup 3 5 8 11)
theorem t193629_ok : checkTreeNode 12 85 14 [1,11,3,13,5,4,0,7,10,6,2] [] [] t193629 = true := by
  decide +kernel
def t193628 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t193628_ok : checkTreeNode 12 85 14 [1,11,3,0,5,4,0,7,10,6,2] [13] [] t193628 = true := by
  decide +kernel
def t193627 : CertTree := (.advance 0 3 t204719)
theorem t193627_ok : checkTreeNode 12 85 14 [1,10,3,0,5,4,0,7,12,6,2] [] [] t193627 = true := by
  dsimp only [t193627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204719_ok]
  decide +kernel
def t193626 : CertTree := (.advance 0 3 t204718)
theorem t193626_ok : checkTreeNode 12 85 14 [1,10,3,0,5,4,12,7,0,6,2] [] [] t193626 = true := by
  dsimp only [t193626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204718_ok]
  decide +kernel
def t171484 : CertTree := (.advance 0 3 t193632)
theorem t171484_ok : checkTreeNode 12 85 13 [1,9,3,0,7,4,0,5,0,6,2] [] [] t171484 = true := by
  dsimp only [t171484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193632_ok]
  decide +kernel
def t171483 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t171483_ok : checkTreeNode 12 85 13 [1,6,3,0,11,4,0,5,8,12,2] [] [] t171483 = true := by
  decide +kernel
def t171482 : CertTree := (.dual 9998 [(833,p 0xb96a48b52068a41852082902),(2500,p 0xb5282108)] [])
theorem t171482_ok : checkTreeNode 12 85 13 [1,6,3,0,11,4,12,5,8,0,2] [] [] t171482 = true := by
  decide +kernel
def t171481 : CertTree := (.conflictDup 2 4 4 6)
theorem t171481_ok : checkTreeNode 12 85 13 [1,6,3,12,11,4,0,5,8,0,2] [] [] t171481 = true := by
  decide +kernel
def t171480 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839478c41852082902),(1,p 0xb96a48b520990730739468a41842082102),(2,p 0xb96a48b520890730739468841842082102),(3,p 0x2e5a924473982908),(1,p 0x16a50739c2108)] [])
theorem t171480_ok : checkTreeNode 12 85 13 [1,6,3,0,11,4,0,5,8,0,2] [12] [] t171480 = true := by
  decide +kernel
def t171479 : CertTree := (.conflictDup 6 8 8 10)
theorem t171479_ok : checkTreeNode 12 85 13 [1,0,3,7,0,4,5,12,11,6,2] [] [] t171479 = true := by
  decide +kernel
def t171478 : CertTree := (.conflictDup 3 5 8 11)
theorem t171478_ok : checkTreeNode 12 85 13 [1,0,3,7,12,4,5,0,11,6,2] [] [] t171478 = true := by
  decide +kernel
def t171477 : CertTree := (.advance 0 2 t193631)
theorem t171477_ok : checkTreeNode 12 85 13 [1,12,3,7,0,4,5,0,11,6,2] [] [] t171477 = true := by
  dsimp only [t171477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193631_ok]
  decide +kernel
def t171476 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t171476_ok : checkTreeNode 12 85 13 [1,0,3,7,0,4,5,0,11,6,2] [12] [] t171476 = true := by
  decide +kernel
def t171475 : CertTree := (.conflictDup 5 8 8 11)
theorem t171475_ok : checkTreeNode 12 85 13 [1,0,3,7,0,4,5,11,12,6,2] [] [] t171475 = true := by
  decide +kernel
def t171474 : CertTree := (.conflictDup 4 6 6 8)
theorem t171474_ok : checkTreeNode 12 85 13 [1,0,3,7,12,4,5,11,0,6,2] [] [] t171474 = true := by
  decide +kernel
def t171473 : CertTree := (.conflictDup 0 3 6 8)
theorem t171473_ok : checkTreeNode 12 85 13 [1,12,3,7,0,4,5,11,0,6,2] [] [] t171473 = true := by
  decide +kernel
def t171472 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t171472_ok : checkTreeNode 12 85 13 [1,0,3,7,0,4,5,11,0,6,2] [12] [] t171472 = true := by
  decide +kernel
def t171471 : CertTree := (.branch false t193628 [(3,t193629),(6,t193630)])
theorem t171471_ok : checkTreeNode 12 85 13 [1,11,3,0,5,4,0,7,10,6,2] [] [] t171471 = true := by
  dsimp only [t171471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193628_ok,t193629_ok,t193630_ok]
  decide +kernel
def t171470 : CertTree := (.advance 1 3 t193627)
theorem t171470_ok : checkTreeNode 12 85 13 [1,10,3,0,5,4,0,7,12,6,2] [] [] t171470 = true := by
  dsimp only [t171470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193627_ok]
  decide +kernel
def t171469 : CertTree := (.advance 1 3 t193626)
theorem t171469_ok : checkTreeNode 12 85 13 [1,10,3,0,5,4,12,7,0,6,2] [] [] t171469 = true := by
  dsimp only [t171469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193626_ok]
  decide +kernel
def t171468 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t171468_ok : checkTreeNode 12 85 13 [1,10,3,12,5,4,0,7,0,6,2] [] [] t171468 = true := by
  decide +kernel
def t171467 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t171467_ok : checkTreeNode 12 85 13 [1,10,3,0,5,4,0,7,0,6,2] [12] [] t171467 = true := by
  decide +kernel
def t136650 : CertTree := (.advance 1 3 t171484)
theorem t136650_ok : checkTreeNode 12 85 12 [1,9,3,0,7,4,0,5,0,6,2] [] [] t136650 = true := by
  dsimp only [t136650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171484_ok]
  decide +kernel
def t136649 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136649_ok : checkTreeNode 12 85 12 [1,0,3,7,0,4,9,5,11,6,2] [] [] t136649 = true := by
  decide +kernel
def t136648 : CertTree := (.conflictDup 3 5 5 8)
theorem t136648_ok : checkTreeNode 12 85 12 [1,0,3,7,11,4,9,5,0,6,2] [] [] t136648 = true := by
  decide +kernel
def t136647 : CertTree := (.conflictDup 1 3 6 8)
theorem t136647_ok : checkTreeNode 12 85 12 [1,11,3,7,0,4,9,5,0,6,2] [] [] t136647 = true := by
  decide +kernel
def t136646 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t136646_ok : checkTreeNode 12 85 12 [1,0,3,7,0,4,9,5,0,6,2] [11] [] t136646 = true := by
  decide +kernel
def t136645 : CertTree := (.conflictDup 7 9 9 11)
theorem t136645_ok : checkTreeNode 12 85 12 [1,6,3,0,0,4,0,5,8,11,2] [] [] t136645 = true := by
  decide +kernel
def t136644 : CertTree := (.dual 2 [(1,p 0xb5286922106)] [])
theorem t136644_ok : checkTreeNode 12 85 12 [1,6,3,0,0,4,11,5,8,0,2] [] [] t136644 = true := by
  decide +kernel
def t136643 : CertTree := (.branch false t171480 [(3,t171481),(6,t171482),(9,t171483)])
theorem t136643_ok : checkTreeNode 12 85 12 [1,6,3,0,11,4,0,5,8,0,2] [] [] t136643 = true := by
  dsimp only [t136643, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171480_ok,t171481_ok,t171482_ok,t171483_ok]
  decide +kernel
def t136642 : CertTree := (.dual 10003 [(556,p 0xb96a48b520992730f18a40a51852882942),(1111,p 0x2e5a922d482641cc3462902946)] [])
theorem t136642_ok : checkTreeNode 12 85 12 [1,6,3,11,0,4,0,5,8,0,2] [] [] t136642 = true := by
  decide +kernel
def t136641 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e62278c41852082902),(1,p 0x172d4916a41320e61e68a41842082102),(2,p 0x172d4916a41120e61e68841842082102),(3,p 0xb96a4911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t136641_ok : checkTreeNode 12 85 12 [1,6,3,0,0,4,0,5,8,0,2] [11] [] t136641 = true := by
  decide +kernel
def t136640 : CertTree := (.dual 48 [(2,p 0xf1883162882),(1,p 0xd1483122082),(2,p 0xd1083122082),(3,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t136640_ok : checkTreeNode 12 85 12 [1,0,3,0,10,4,5,11,7,6,2] [] [] t136640 = true := by
  decide +kernel
def t136639 : CertTree := (.conflictDup 2 4 4 6)
theorem t136639_ok : checkTreeNode 12 85 12 [1,0,3,11,10,4,5,0,7,6,2] [] [] t136639 = true := by
  decide +kernel
def t136638 : CertTree := (.conflictDup 0 3 8 11)
theorem t136638_ok : checkTreeNode 12 85 12 [1,11,3,0,10,4,5,0,7,6,2] [] [] t136638 = true := by
  decide +kernel
def t136637 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t136637_ok : checkTreeNode 12 85 12 [1,0,3,0,10,4,5,0,7,6,2] [11] [] t136637 = true := by
  decide +kernel
def t136636 : CertTree := (.branch false t171476 [(1,t171477),(4,t171478),(7,t171479)])
theorem t136636_ok : checkTreeNode 12 85 12 [1,0,3,7,0,4,5,0,11,6,2] [] [] t136636 = true := by
  dsimp only [t136636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171476_ok,t171477_ok,t171478_ok,t171479_ok]
  decide +kernel
def t136635 : CertTree := (.branch false t171472 [(1,t171473),(4,t171474),(8,t171475)])
theorem t136635_ok : checkTreeNode 12 85 12 [1,0,3,7,0,4,5,11,0,6,2] [] [] t136635 = true := by
  dsimp only [t136635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171472_ok,t171473_ok,t171474_ok,t171475_ok]
  decide +kernel
def t136634 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t136634_ok : checkTreeNode 12 85 12 [1,0,3,7,11,4,5,0,0,6,2] [] [] t136634 = true := by
  decide +kernel
def t136633 : CertTree := (.dual 10003 [(1429,p 0x174c841c420c3c62903146),(4285,p 0x264210)] [])
theorem t136633_ok : checkTreeNode 12 85 12 [1,11,3,7,0,4,5,0,0,6,2] [] [] t136633 = true := by
  decide +kernel
def t136632 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t136632_ok : checkTreeNode 12 85 12 [1,0,3,7,0,4,5,0,0,6,2] [11] [] t136632 = true := by
  decide +kernel
def t136631 : CertTree := (.conflictDup 5 7 8 11)
theorem t136631_ok : checkTreeNode 12 85 12 [1,0,3,0,5,4,11,10,7,6,2] [] [] t136631 = true := by
  decide +kernel
def t136630 : CertTree := (.conflictDup 2 6 7 10)
theorem t136630_ok : checkTreeNode 12 85 12 [1,0,3,11,5,4,0,10,7,6,2] [] [] t136630 = true := by
  decide +kernel
def t136629 : CertTree := (.conflictDup 0 3 8 11)
theorem t136629_ok : checkTreeNode 12 85 12 [1,11,3,0,5,4,0,10,7,6,2] [] [] t136629 = true := by
  decide +kernel
def t136628 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t136628_ok : checkTreeNode 12 85 12 [1,0,3,0,5,4,0,10,7,6,2] [11] [] t136628 = true := by
  decide +kernel
def t136627 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t136627_ok : checkTreeNode 12 85 12 [1,0,3,0,5,4,10,11,7,6,2] [] [] t136627 = true := by
  decide +kernel
def t136626 : CertTree := (.conflictDup 2 4 5 7)
theorem t136626_ok : checkTreeNode 12 85 12 [1,0,3,11,5,4,10,0,7,6,2] [] [] t136626 = true := by
  decide +kernel
def t136625 : CertTree := (.conflictDup 0 3 8 11)
theorem t136625_ok : checkTreeNode 12 85 12 [1,11,3,0,5,4,10,0,7,6,2] [] [] t136625 = true := by
  decide +kernel
def t136624 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t136624_ok : checkTreeNode 12 85 12 [1,0,3,0,5,4,10,0,7,6,2] [11] [] t136624 = true := by
  decide +kernel
def t136623 : CertTree := (.conflictDup 6 8 8 11)
theorem t136623_ok : checkTreeNode 12 85 12 [1,0,3,0,5,4,11,7,10,6,2] [] [] t136623 = true := by
  decide +kernel
def t136622 : CertTree := (.conflictDup 3 5 8 10)
theorem t136622_ok : checkTreeNode 12 85 12 [1,0,3,11,5,4,0,7,10,6,2] [] [] t136622 = true := by
  decide +kernel
def t136621 : CertTree := (.advance 0 2 t171471)
theorem t136621_ok : checkTreeNode 12 85 12 [1,11,3,0,5,4,0,7,10,6,2] [] [] t136621 = true := by
  dsimp only [t136621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171471_ok]
  decide +kernel
def t136620 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t136620_ok : checkTreeNode 12 85 12 [1,0,3,0,5,4,0,7,10,6,2] [11] [] t136620 = true := by
  decide +kernel
def t136619 : CertTree := (.conflictDup 4 7 8 11)
theorem t136619_ok : checkTreeNode 12 85 12 [1,0,3,0,5,4,10,7,11,6,2] [] [] t136619 = true := by
  decide +kernel
def t136618 : CertTree := (.conflictDup 2 4 5 7)
theorem t136618_ok : checkTreeNode 12 85 12 [1,0,3,11,5,4,10,7,0,6,2] [] [] t136618 = true := by
  decide +kernel
def t136617 : CertTree := (.conflictDup 1 3 5 7)
theorem t136617_ok : checkTreeNode 12 85 12 [1,11,3,0,5,4,10,7,0,6,2] [] [] t136617 = true := by
  decide +kernel
def t136616 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t136616_ok : checkTreeNode 12 85 12 [1,0,3,0,5,4,10,7,0,6,2] [11] [] t136616 = true := by
  decide +kernel
def t136615 : CertTree := (.branch false t171467 [(3,t171468),(6,t171469),(8,t171470)])
theorem t136615_ok : checkTreeNode 12 85 12 [1,10,3,0,5,4,0,7,0,6,2] [] [] t136615 = true := by
  dsimp only [t136615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171467_ok,t171468_ok,t171469_ok,t171470_ok]
  decide +kernel
def t98060 : CertTree := (.conflictDup 5 8 8 11)
theorem t98060_ok : checkTreeNode 12 85 11 [1,0,3,0,7,4,9,5,10,6,2] [] [] t98060 = true := by
  decide +kernel
def t98059 : CertTree := (.conflictDup 2 4 5 7)
theorem t98059_ok : checkTreeNode 12 85 11 [1,0,3,10,7,4,9,5,0,6,2] [] [] t98059 = true := by
  decide +kernel
def t98058 : CertTree := (.conflictDup 0 3 6 8)
theorem t98058_ok : checkTreeNode 12 85 11 [1,10,3,0,7,4,9,5,0,6,2] [] [] t98058 = true := by
  decide +kernel
def t98057 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t98057_ok : checkTreeNode 12 85 11 [1,0,3,0,7,4,9,5,0,6,2] [10] [] t98057 = true := by
  decide +kernel
def t98056 : CertTree := (.advance 4 6 t136650)
theorem t98056_ok : checkTreeNode 12 85 11 [1,9,3,0,7,4,0,5,0,6,2] [] [] t98056 = true := by
  dsimp only [t98056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136650_ok]
  decide +kernel
def t98055 : CertTree := (.branch false t136646 [(1,t136647),(4,t136648),(8,t136649)])
theorem t98055_ok : checkTreeNode 12 85 11 [1,0,3,7,0,4,9,5,0,6,2] [] [] t98055 = true := by
  dsimp only [t98055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136646_ok,t136647_ok,t136648_ok,t136649_ok]
  decide +kernel
def t98054 : CertTree := (.branch false t136641 [(3,t136642),(4,t136643),(6,t136644),(9,t136645)])
theorem t98054_ok : checkTreeNode 12 85 11 [1,6,3,0,0,4,0,5,8,0,2] [] [] t98054 = true := by
  dsimp only [t98054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136641_ok,t136642_ok,t136643_ok,t136644_ok,t136645_ok]
  decide +kernel
def t98053 : CertTree := (.conflictDup 6 8 8 11)
theorem t98053_ok : checkTreeNode 12 85 11 [1,0,3,0,0,4,5,10,7,6,2] [] [] t98053 = true := by
  decide +kernel
def t98052 : CertTree := (.branch false t136637 [(1,t136638),(3,t136639),(7,t136640)])
theorem t98052_ok : checkTreeNode 12 85 11 [1,0,3,0,10,4,5,0,7,6,2] [] [] t98052 = true := by
  dsimp only [t98052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136637_ok,t136638_ok,t136639_ok,t136640_ok]
  decide +kernel
def t98051 : CertTree := (.conflictDup 2 4 8 10)
theorem t98051_ok : checkTreeNode 12 85 11 [1,0,3,10,0,4,5,0,7,6,2] [] [] t98051 = true := by
  decide +kernel
def t98050 : CertTree := (.conflictDup 1 3 8 10)
theorem t98050_ok : checkTreeNode 12 85 11 [1,10,3,0,0,4,5,0,7,6,2] [] [] t98050 = true := by
  decide +kernel
def t98049 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t98049_ok : checkTreeNode 12 85 11 [1,0,3,0,0,4,5,0,7,6,2] [10] [] t98049 = true := by
  decide +kernel
def t98048 : CertTree := (.branch false t136632 [(1,t136633),(4,t136634),(7,t136635),(8,t136636)])
theorem t98048_ok : checkTreeNode 12 85 11 [1,0,3,7,0,4,5,0,0,6,2] [] [] t98048 = true := by
  dsimp only [t98048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136632_ok,t136633_ok,t136634_ok,t136635_ok,t136636_ok]
  decide +kernel
def t98047 : CertTree := (.branch false t136628 [(1,t136629),(3,t136630),(6,t136631)])
theorem t98047_ok : checkTreeNode 12 85 11 [1,0,3,0,5,4,0,10,7,6,2] [] [] t98047 = true := by
  dsimp only [t98047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136628_ok,t136629_ok,t136630_ok,t136631_ok]
  decide +kernel
def t98046 : CertTree := (.branch false t136624 [(1,t136625),(3,t136626),(7,t136627)])
theorem t98046_ok : checkTreeNode 12 85 11 [1,0,3,0,5,4,10,0,7,6,2] [] [] t98046 = true := by
  dsimp only [t98046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136624_ok,t136625_ok,t136626_ok,t136627_ok]
  decide +kernel
def t98045 : CertTree := (.conflictDup 3 5 8 11)
theorem t98045_ok : checkTreeNode 12 85 11 [1,0,3,10,5,4,0,0,7,6,2] [] [] t98045 = true := by
  decide +kernel
def t98044 : CertTree := (.conflictDup 1 3 8 10)
theorem t98044_ok : checkTreeNode 12 85 11 [1,10,3,0,5,4,0,0,7,6,2] [] [] t98044 = true := by
  decide +kernel
def t98043 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t98043_ok : checkTreeNode 12 85 11 [1,0,3,0,5,4,0,0,7,6,2] [10] [] t98043 = true := by
  decide +kernel
def t98042 : CertTree := (.branch false t136620 [(1,t136621),(3,t136622),(6,t136623)])
theorem t98042_ok : checkTreeNode 12 85 11 [1,0,3,0,5,4,0,7,10,6,2] [] [] t98042 = true := by
  dsimp only [t98042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136620_ok,t136621_ok,t136622_ok,t136623_ok]
  decide +kernel
def t98041 : CertTree := (.branch false t136616 [(1,t136617),(3,t136618),(8,t136619)])
theorem t98041_ok : checkTreeNode 12 85 11 [1,0,3,0,5,4,10,7,0,6,2] [] [] t98041 = true := by
  dsimp only [t98041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136616_ok,t136617_ok,t136618_ok,t136619_ok]
  decide +kernel
def t98040 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t98040_ok : checkTreeNode 12 85 11 [1,0,3,10,5,4,0,7,0,6,2] [] [] t98040 = true := by
  decide +kernel
def t98039 : CertTree := (.advance 0 2 t136615)
theorem t98039_ok : checkTreeNode 12 85 11 [1,10,3,0,5,4,0,7,0,6,2] [] [] t98039 = true := by
  dsimp only [t98039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t136615_ok]
  decide +kernel
def t98038 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t98038_ok : checkTreeNode 12 85 11 [1,0,3,0,5,4,0,7,0,6,2] [10] [] t98038 = true := by
  decide +kernel
def t98037 : CertTree := (.conflictDup 4 7 8 10)
theorem t98037_ok : checkTreeNode 12 85 11 [1,0,3,0,5,4,7,0,10,6,2] [] [] t98037 = true := by
  decide +kernel
def t98036 : CertTree := (.dual 10008 [(556,p 0x5cb4a05a4e2d2616929120831e3882),(833,p 0x29290e1882)] [])
theorem t98036_ok : checkTreeNode 12 85 11 [1,0,3,0,5,4,7,10,0,6,2] [] [] t98036 = true := by
  decide +kernel
def t98035 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t98035_ok : checkTreeNode 12 85 11 [1,0,3,10,5,4,7,0,0,6,2] [] [] t98035 = true := by
  decide +kernel
def t98034 : CertTree := (.conflictDup 0 2 5 7)
theorem t98034_ok : checkTreeNode 12 85 11 [1,10,3,0,5,4,7,0,0,6,2] [] [] t98034 = true := by
  decide +kernel
def t98033 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t98033_ok : checkTreeNode 12 85 11 [1,0,3,0,5,4,7,0,0,6,2] [10] [] t98033 = true := by
  decide +kernel
def t60153 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t60153_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,7,5,9,6,2] [] [] t60153 = true := by
  decide +kernel
def t60152 : CertTree := (.dual 9999 [(283,p 0x5cb4a05a4e2d2614929120831a3082),(566,p 0x2e5a50292712930d1883122082),(943,p 0x4a5210840e1882)] [])
theorem t60152_ok : checkTreeNode 12 85 10 [1,0,3,0,9,4,7,5,0,6,2] [] [] t60152 = true := by
  decide +kernel
def t60151 : CertTree := (.conflictDup 2 4 6 8)
theorem t60151_ok : checkTreeNode 12 85 10 [1,0,3,9,0,4,7,5,0,6,2] [] [] t60151 = true := by
  decide +kernel
def t60150 : CertTree := (.conflictDup 1 3 6 8)
theorem t60150_ok : checkTreeNode 12 85 10 [1,9,3,0,0,4,7,5,0,6,2] [] [] t60150 = true := by
  decide +kernel
def t60149 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t60149_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,7,5,0,6,2] [9] [] t60149 = true := by
  decide +kernel
def t60148 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t60148_ok : checkTreeNode 12 85 10 [1,0,3,0,7,4,0,5,9,6,2] [] [] t60148 = true := by
  decide +kernel
def t60147 : CertTree := (.branch false t98057 [(1,t98058),(3,t98059),(8,t98060)])
theorem t60147_ok : checkTreeNode 12 85 10 [1,0,3,0,7,4,9,5,0,6,2] [] [] t60147 = true := by
  dsimp only [t60147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98057_ok,t98058_ok,t98059_ok,t98060_ok]
  decide +kernel
def t60146 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t60146_ok : checkTreeNode 12 85 10 [1,0,3,9,7,4,0,5,0,6,2] [] [] t60146 = true := by
  decide +kernel
def t60145 : CertTree := (.advance 0 2 t98056)
theorem t60145_ok : checkTreeNode 12 85 10 [1,9,3,0,7,4,0,5,0,6,2] [] [] t60145 = true := by
  dsimp only [t60145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98056_ok]
  decide +kernel
def t60144 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t60144_ok : checkTreeNode 12 85 10 [1,0,3,0,7,4,0,5,0,6,2] [9] [] t60144 = true := by
  decide +kernel
def t60143 : CertTree := (.dual 10000 [(60,p 0x1320e61e39481ca3162882),(181,p 0x1320e61e39481ca3122082),(1024,p 0x1320e61e314814a3122082),(181,p 0x1120e61e314814a3122082),(120,p 0x88e730d14a4122082),(121,p 0x2239cc14a50e1882)] [])
theorem t60143_ok : checkTreeNode 12 85 10 [1,0,3,7,0,4,0,5,9,6,2] [] [] t60143 = true := by
  decide +kernel
def t60142 : CertTree := (.advance 2 4 t98055)
theorem t60142_ok : checkTreeNode 12 85 10 [1,0,3,7,0,4,9,5,0,6,2] [] [] t60142 = true := by
  dsimp only [t60142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98055_ok]
  decide +kernel
def t60141 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t60141_ok : checkTreeNode 12 85 10 [1,0,3,7,9,4,0,5,0,6,2] [] [] t60141 = true := by
  decide +kernel
def t60140 : CertTree := (.conflictDup 0 2 2 4)
theorem t60140_ok : checkTreeNode 12 85 10 [1,9,3,7,0,4,0,5,0,6,2] [] [] t60140 = true := by
  decide +kernel
def t60139 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t60139_ok : checkTreeNode 12 85 10 [1,0,3,7,0,4,0,5,0,6,2] [9] [] t60139 = true := by
  decide +kernel
def t60138 : CertTree := (.advance 0 3 t98054)
theorem t60138_ok : checkTreeNode 12 85 10 [1,6,3,0,0,4,0,5,8,0,2] [] [] t60138 = true := by
  dsimp only [t60138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98054_ok]
  decide +kernel
def t60137 : CertTree := (.branch false t98049 [(1,t98050),(3,t98051),(4,t98052),(7,t98053)])
theorem t60137_ok : checkTreeNode 12 85 10 [1,0,3,0,0,4,5,0,7,6,2] [] [] t60137 = true := by
  dsimp only [t60137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98049_ok,t98050_ok,t98051_ok,t98052_ok,t98053_ok]
  decide +kernel
def t60136 : CertTree := (.advance 2 4 t98048)
theorem t60136_ok : checkTreeNode 12 85 10 [1,0,3,7,0,4,5,0,0,6,2] [] [] t60136 = true := by
  dsimp only [t60136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98048_ok]
  decide +kernel
def t60135 : CertTree := (.branch false t98043 [(1,t98044),(3,t98045),(6,t98046),(7,t98047)])
theorem t60135_ok : checkTreeNode 12 85 10 [1,0,3,0,5,4,0,0,7,6,2] [] [] t60135 = true := by
  dsimp only [t60135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98043_ok,t98044_ok,t98045_ok,t98046_ok,t98047_ok]
  decide +kernel
def t60134 : CertTree := (.branch false t98038 [(1,t98039),(3,t98040),(6,t98041),(8,t98042)])
theorem t60134_ok : checkTreeNode 12 85 10 [1,0,3,0,5,4,0,7,0,6,2] [] [] t60134 = true := by
  dsimp only [t60134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98038_ok,t98039_ok,t98040_ok,t98041_ok,t98042_ok]
  decide +kernel
def t60133 : CertTree := (.branch false t98033 [(1,t98034),(3,t98035),(7,t98036),(8,t98037)])
theorem t60133_ok : checkTreeNode 12 85 10 [1,0,3,0,5,4,7,0,0,6,2] [] [] t60133 = true := by
  dsimp only [t60133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98033_ok,t98034_ok,t98035_ok,t98036_ok,t98037_ok]
  decide +kernel
def t31843 : CertTree := (.branch false t60149 [(1,t60150),(3,t60151),(4,t60152),(8,t60153)])
theorem t31843_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,7,5,0,6,2] [] [] t31843 = true := by
  dsimp only [t31843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60149_ok,t60150_ok,t60151_ok,t60152_ok,t60153_ok]
  decide +kernel
def t31842 : CertTree := (.branch false t60144 [(1,t60145),(3,t60146),(6,t60147),(8,t60148)])
theorem t31842_ok : checkTreeNode 12 85 9 [1,0,3,0,7,4,0,5,0,6,2] [] [] t31842 = true := by
  dsimp only [t31842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60144_ok,t60145_ok,t60146_ok,t60147_ok,t60148_ok]
  decide +kernel
def t31841 : CertTree := (.branch false t60139 [(1,t60140),(4,t60141),(6,t60142),(8,t60143)])
theorem t31841_ok : checkTreeNode 12 85 9 [1,0,3,7,0,4,0,5,0,6,2] [] [] t31841 = true := by
  dsimp only [t31841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60139_ok,t60140_ok,t60141_ok,t60142_ok,t60143_ok]
  decide +kernel
def t31840 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t31840_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,5,8,7,2] [] [] t31840 = true := by
  decide +kernel
def t31839 : CertTree := (.dual 10002 [(265,p 0x5cb4a05a4e2d2616929120831e3882),(114,p 0x5cb4a05a4e252612928b14830e1882),(1591,p 0xa92940b10830e1882)] [])
theorem t31839_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,8,5,0,7,2] [] [] t31839 = true := by
  decide +kernel
def t31838 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t31838_ok : checkTreeNode 12 85 9 [1,0,3,8,6,4,0,5,0,7,2] [] [] t31838 = true := by
  decide +kernel
def t31837 : CertTree := (.conflictDup 0 2 9 11)
theorem t31837_ok : checkTreeNode 12 85 9 [1,8,3,0,6,4,0,5,0,7,2] [] [] t31837 = true := by
  decide +kernel
def t31836 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t31836_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,5,0,7,2] [8] [] t31836 = true := by
  decide +kernel
def t31835 : CertTree := (.conflictDup 4 6 9 11)
theorem t31835_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,5,7,8,2] [] [] t31835 = true := by
  decide +kernel
def t31834 : CertTree := (.conflictDup 5 7 7 9)
theorem t31834_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,8,5,7,0,2] [] [] t31834 = true := by
  decide +kernel
def t31833 : CertTree := (.dual 48 [(2,p 0x5cb5245a905c939841ca1ce4162882),(1,p 0x2e5a922d482641cc1ce5122082),(2,p 0x2e5a922d482241cc1ce5122082),(3,p 0xb96a4911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t31833_ok : checkTreeNode 12 85 9 [1,0,3,8,6,4,0,5,7,0,2] [] [] t31833 = true := by
  decide +kernel
def t31832 : CertTree := (.conflictDup 0 3 7 9)
theorem t31832_ok : checkTreeNode 12 85 9 [1,8,3,0,6,4,0,5,7,0,2] [] [] t31832 = true := by
  decide +kernel
def t31831 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t31831_ok : checkTreeNode 12 85 9 [1,0,3,0,6,4,0,5,7,0,2] [8] [] t31831 = true := by
  decide +kernel
def t31830 : CertTree := (.conflictDup 0 3 9 11)
theorem t31830_ok : checkTreeNode 12 85 9 [1,6,3,0,0,4,0,5,0,8,2] [] [] t31830 = true := by
  decide +kernel
def t31829 : CertTree := (.advance 1 3 t60138)
theorem t31829_ok : checkTreeNode 12 85 9 [1,6,3,0,0,4,0,5,8,0,2] [] [] t31829 = true := by
  dsimp only [t31829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60138_ok]
  decide +kernel
def t31828 : CertTree := (.dual 2 [(1,p 0x174c94a06922106)] [])
theorem t31828_ok : checkTreeNode 12 85 9 [1,6,3,0,0,4,8,5,0,0,2] [] [] t31828 = true := by
  decide +kernel
def t31827 : CertTree := (.dual 10 [(1,p 0x175cb4a0992730839468c41852082902),(2,p 0x5c94a439ce)] [])
theorem t31827_ok : checkTreeNode 12 85 9 [1,6,3,0,8,4,0,5,0,0,2] [] [] t31827 = true := by
  decide +kernel
def t31826 : CertTree := (.dual 10000 [(238,p 0x175cb4a0990730f18a40c51862883142),(952,p 0x2eb92941120e61a2948),(477,p 0x2ea92941120e61a2948),(952,p 0x2ea9294111ce61a2948),(238,p 0x5c94a4294a)] [])
theorem t31826_ok : checkTreeNode 12 85 9 [1,6,3,8,0,4,0,5,0,0,2] [] [] t31826 = true := by
  decide +kernel
def t31825 : CertTree := (.dual 48 [(2,p 0x2eb96941724e62278c41852082902),(1,p 0x2eb96941320e61e68a41842082102),(2,p 0x2eb96941120e61e68841842082102),(3,p 0xb9694911ce61a2908),(1,p 0x5a941ce7162108)] [])
theorem t31825_ok : checkTreeNode 12 85 9 [1,6,3,0,0,4,0,5,0,0,2] [8] [] t31825 = true := by
  decide +kernel
def t31824 : CertTree := (.advance 5 7 t60137)
theorem t31824_ok : checkTreeNode 12 85 9 [1,0,3,0,0,4,5,0,7,6,2] [] [] t31824 = true := by
  dsimp only [t31824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60137_ok]
  decide +kernel
def t31823 : CertTree := (.advance 5 7 t60136)
theorem t31823_ok : checkTreeNode 12 85 9 [1,0,3,7,0,4,5,0,0,6,2] [] [] t31823 = true := by
  dsimp only [t31823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60136_ok]
  decide +kernel
def t31822 : CertTree := (.advance 4 6 t60135)
theorem t31822_ok : checkTreeNode 12 85 9 [1,0,3,0,5,4,0,0,7,6,2] [] [] t31822 = true := by
  dsimp only [t31822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60135_ok]
  decide +kernel
def t31821 : CertTree := (.advance 4 6 t60134)
theorem t31821_ok : checkTreeNode 12 85 9 [1,0,3,0,5,4,0,7,0,6,2] [] [] t31821 = true := by
  dsimp only [t31821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60134_ok]
  decide +kernel
def t31820 : CertTree := (.advance 4 6 t60133)
theorem t31820_ok : checkTreeNode 12 85 9 [1,0,3,0,5,4,7,0,0,6,2] [] [] t31820 = true := by
  dsimp only [t31820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60133_ok]
  decide +kernel
def t31819 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t31819_ok : checkTreeNode 12 85 9 [1,0,3,0,5,4,0,7,6,8,2] [] [] t31819 = true := by
  decide +kernel
def t31818 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t31818_ok : checkTreeNode 12 85 9 [1,0,3,0,5,4,8,7,6,0,2] [] [] t31818 = true := by
  decide +kernel
def t31817 : CertTree := (.conflictDup 3 5 7 9)
theorem t31817_ok : checkTreeNode 12 85 9 [1,0,3,8,5,4,0,7,6,0,2] [] [] t31817 = true := by
  decide +kernel
def t31816 : CertTree := (.conflictDup 0 2 4 6)
theorem t31816_ok : checkTreeNode 12 85 9 [1,8,3,0,5,4,0,7,6,0,2] [] [] t31816 = true := by
  decide +kernel
def t31815 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t31815_ok : checkTreeNode 12 85 9 [1,0,3,0,5,4,0,7,6,0,2] [8] [] t31815 = true := by
  decide +kernel
def t31814 : CertTree := (.dual 16 [(3,p 0x1120e60e728d14830e1882),(1,p 0x39ce10840e1882)] [])
theorem t31814_ok : checkTreeNode 12 85 9 [1,0,3,0,5,4,0,6,7,8,2] [] [] t31814 = true := by
  decide +kernel
def t31813 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f1883162882),(1,p 0x172d4916a40d1483122082),(2,p 0x172d4916a40d1083122082),(3,p 0x2e5a9214840e1882),(1,p 0x5a9410840a1082)] [])
theorem t31813_ok : checkTreeNode 12 85 9 [1,0,3,0,5,4,8,6,7,0,2] [] [] t31813 = true := by
  decide +kernel
def t31812 : CertTree := (.conflictDup 3 5 7 9)
theorem t31812_ok : checkTreeNode 12 85 9 [1,0,3,8,5,4,0,6,7,0,2] [] [] t31812 = true := by
  decide +kernel
def t31811 : CertTree := (.conflictDup 0 2 4 6)
theorem t31811_ok : checkTreeNode 12 85 9 [1,8,3,0,5,4,0,6,7,0,2] [] [] t31811 = true := by
  decide +kernel
def t31810 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f1883162882),(1,p 0x172d4916a41320e60e728d1483122082),(2,p 0x172d4916a41120e60e728d1083122082),(3,p 0x172d492239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t31810_ok : checkTreeNode 12 85 9 [1,0,3,0,5,4,0,6,7,0,2] [8] [] t31810 = true := by
  decide +kernel
def t15872 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t15872_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,5,7,6,2] [] [] t15872 = true := by
  decide +kernel
def t15871 : CertTree := (.advance 9 11 t31843)
theorem t15871_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,7,5,0,6,2] [] [] t15871 = true := by
  dsimp only [t15871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31843_ok]
  decide +kernel
def t15870 : CertTree := (.advance 9 11 t31842)
theorem t15870_ok : checkTreeNode 12 85 8 [1,0,3,0,7,4,0,5,0,6,2] [] [] t15870 = true := by
  dsimp only [t15870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31842_ok]
  decide +kernel
def t15869 : CertTree := (.advance 9 11 t31841)
theorem t15869_ok : checkTreeNode 12 85 8 [1,0,3,7,0,4,0,5,0,6,2] [] [] t15869 = true := by
  dsimp only [t15869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31841_ok]
  decide +kernel
def t15868 : CertTree := (.conflictDup 0 2 9 11)
theorem t15868_ok : checkTreeNode 12 85 8 [1,7,3,0,0,4,0,5,0,6,2] [] [] t15868 = true := by
  decide +kernel
def t15867 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t15867_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,5,0,6,2] [7] [] t15867 = true := by
  decide +kernel
def t15866 : CertTree := (.dual 10000 [(556,p 0x2641cc3cd1483122082),(555,p 0x2641cc3cd14830e1882),(1111,p 0x2239cc34b10830e1882)] [])
theorem t15866_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,5,6,7,2] [] [] t15866 = true := by
  decide +kernel
def t15865 : CertTree := (.conflictDup 5 7 7 9)
theorem t15865_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,7,5,6,0,2] [] [] t15865 = true := by
  decide +kernel
def t15864 : CertTree := (.conflictDup 4 6 7 9)
theorem t15864_ok : checkTreeNode 12 85 8 [1,0,3,0,7,4,0,5,6,0,2] [] [] t15864 = true := by
  decide +kernel
def t15863 : CertTree := (.dual 6 [(1,p 0x172d4916a41320e61e314814a3122082)] [])
theorem t15863_ok : checkTreeNode 12 85 8 [1,0,3,7,0,4,0,5,6,0,2] [] [] t15863 = true := by
  decide +kernel
def t15862 : CertTree := (.conflictDup 0 3 7 9)
theorem t15862_ok : checkTreeNode 12 85 8 [1,7,3,0,0,4,0,5,6,0,2] [] [] t15862 = true := by
  decide +kernel
def t15861 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f1883162882),(1,p 0x2e5a922d482641cc3cd1483122082),(2,p 0x2e5a922d482241cc3cd1083122082),(3,p 0x5cb52488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t15861_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,0,5,6,0,2] [7] [] t15861 = true := by
  decide +kernel
def t15860 : CertTree := (.branch false t31836 [(1,t31837),(3,t31838),(6,t31839),(8,t31840)])
theorem t15860_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,0,5,0,7,2] [] [] t15860 = true := by
  dsimp only [t15860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31836_ok,t31837_ok,t31838_ok,t31839_ok,t31840_ok]
  decide +kernel
def t15859 : CertTree := (.branch false t31831 [(1,t31832),(3,t31833),(6,t31834),(9,t31835)])
theorem t15859_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,0,5,7,0,2] [] [] t15859 = true := by
  dsimp only [t15859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31831_ok,t31832_ok,t31833_ok,t31834_ok,t31835_ok]
  decide +kernel
def t15858 : CertTree := (.dual 10006 [(417,p 0x175cb4a05a4e2d2616929120831e3882),(1250,p 0x2e5a5214840e1882)] [])
theorem t15858_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,7,5,0,0,2] [] [] t15858 = true := by
  decide +kernel
def t15857 : CertTree := (.conflictDup 2 4 4 6)
theorem t15857_ok : checkTreeNode 12 85 8 [1,0,3,7,6,4,0,5,0,0,2] [] [] t15857 = true := by
  decide +kernel
def t15856 : CertTree := (.conflictDup 1 3 4 6)
theorem t15856_ok : checkTreeNode 12 85 8 [1,7,3,0,6,4,0,5,0,0,2] [] [] t15856 = true := by
  decide +kernel
def t15855 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t15855_ok : checkTreeNode 12 85 8 [1,0,3,0,6,4,0,5,0,0,2] [7] [] t15855 = true := by
  decide +kernel
def t15854 : CertTree := (.branch false t31825 [(3,t31826),(4,t31827),(6,t31828),(8,t31829),(9,t31830)])
theorem t15854_ok : checkTreeNode 12 85 8 [1,6,3,0,0,4,0,5,0,0,2] [] [] t15854 = true := by
  dsimp only [t15854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31825_ok,t31826_ok,t31827_ok,t31828_ok,t31829_ok,t31830_ok]
  decide +kernel
def t15853 : CertTree := (.advance 9 11 t31824)
theorem t15853_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,5,0,7,6,2] [] [] t15853 = true := by
  dsimp only [t15853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31824_ok]
  decide +kernel
def t15852 : CertTree := (.dual 9998 [(312,p 0xb96940b49c5a4c44f1c83162882),(417,p 0xb96940b49c5a4c44f1883122082),(1250,p 0x4a5234910830e1882)] [])
theorem t15852_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,5,7,0,6,2] [] [] t15852 = true := by
  decide +kernel
def t15851 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0x2e890838910830e1882)] [])
theorem t15851_ok : checkTreeNode 12 85 8 [1,0,3,0,7,4,5,0,0,6,2] [] [] t15851 = true := by
  decide +kernel
def t15850 : CertTree := (.advance 9 11 t31823)
theorem t15850_ok : checkTreeNode 12 85 8 [1,0,3,7,0,4,5,0,0,6,2] [] [] t15850 = true := by
  dsimp only [t15850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31823_ok]
  decide +kernel
def t15849 : CertTree := (.conflictDup 0 2 9 11)
theorem t15849_ok : checkTreeNode 12 85 8 [1,7,3,0,0,4,5,0,0,6,2] [] [] t15849 = true := by
  decide +kernel
def t15848 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t15848_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,5,0,0,6,2] [7] [] t15848 = true := by
  decide +kernel
def t15847 : CertTree := (.conflictDup 5 7 9 11)
theorem t15847_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,5,0,6,7,2] [] [] t15847 = true := by
  decide +kernel
def t15846 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f1883162882),(1,p 0x5cb5245a903cd1483122082),(2,p 0x5cb5245a903cd1083122082),(3,p 0xb96a48d14840e1882),(1,p 0x16a50b10840a1082)] [])
theorem t15846_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,5,7,6,0,2] [] [] t15846 = true := by
  decide +kernel
def t15845 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15845_ok : checkTreeNode 12 85 8 [1,0,3,0,7,4,5,0,6,0,2] [] [] t15845 = true := by
  decide +kernel
def t15844 : CertTree := (.dual 10001 [(1154,p 0x172d492e4a0e25061e394818a3122082),(769,p 0x5cb524421014a50e1882)] [])
theorem t15844_ok : checkTreeNode 12 85 8 [1,0,3,7,0,4,5,0,6,0,2] [] [] t15844 = true := by
  decide +kernel
def t15843 : CertTree := (.dual 10001 [(1667,p 0x172d49264a0e21061e58841842082102),(555,p 0x2e5a924c841c7922106),(556,p 0x2d4a1a2108),(555,p 0x294a)] [])
theorem t15843_ok : checkTreeNode 12 85 8 [1,7,3,0,0,4,5,0,6,0,2] [] [] t15843 = true := by
  decide +kernel
def t15842 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c4a0c44f1883162882),(1,p 0x2e5a925c941c420c3cd1483122082),(2,p 0x2e5a925c841c420c3cd1083122082),(3,p 0x5cb524890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t15842_ok : checkTreeNode 12 85 8 [1,0,3,0,0,4,5,0,6,0,2] [7] [] t15842 = true := by
  decide +kernel
def t15841 : CertTree := (.advance 9 11 t31822)
theorem t15841_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,0,0,7,6,2] [] [] t15841 = true := by
  dsimp only [t15841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31822_ok]
  decide +kernel
def t15840 : CertTree := (.advance 9 11 t31821)
theorem t15840_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,0,7,0,6,2] [] [] t15840 = true := by
  dsimp only [t15840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31821_ok]
  decide +kernel
def t15839 : CertTree := (.advance 9 11 t31820)
theorem t15839_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,7,0,0,6,2] [] [] t15839 = true := by
  dsimp only [t15839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31820_ok]
  decide +kernel
def t15838 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t15838_ok : checkTreeNode 12 85 8 [1,0,3,7,5,4,0,0,0,6,2] [] [] t15838 = true := by
  decide +kernel
def t15837 : CertTree := (.conflictDup 0 2 9 11)
theorem t15837_ok : checkTreeNode 12 85 8 [1,7,3,0,5,4,0,0,0,6,2] [] [] t15837 = true := by
  decide +kernel
def t15836 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t15836_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,0,0,0,6,2] [7] [] t15836 = true := by
  decide +kernel
def t15835 : CertTree := (.conflictDup 4 6 9 11)
theorem t15835_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,0,0,6,7,2] [] [] t15835 = true := by
  decide +kernel
def t15834 : CertTree := (.branch false t31815 [(1,t31816),(3,t31817),(6,t31818),(9,t31819)])
theorem t15834_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,0,7,6,0,2] [] [] t15834 = true := by
  dsimp only [t15834, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31815_ok,t31816_ok,t31817_ok,t31818_ok,t31819_ok]
  decide +kernel
def t15833 : CertTree := (.dual 10004 [(192,p 0x172d492e5a0e2d0616828f1c831a3082),(193,p 0x172d492e5a0e250612828f1c831a3082),(1538,p 0x5cb524990838b10830e1882)] [])
theorem t15833_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,7,0,6,0,2] [] [] t15833 = true := by
  decide +kernel
def t15832 : CertTree := (.dual 48 [(2,p 0xb96a4975c939841ca1ce4162882),(1,p 0x5cb524ba641cc1ce5122082),(2,p 0x5cb524ba241cc1ce5122082),(3,p 0x2e5a924511ce60e1882),(1,p 0x16a5111ce70a1082)] [])
theorem t15832_ok : checkTreeNode 12 85 8 [1,0,3,7,5,4,0,0,6,0,2] [] [] t15832 = true := by
  decide +kernel
def t15831 : CertTree := (.dual 9999 [(588,p 0x172d492e992730939478c41862083102),(2353,p 0x5a9444739c2108),(1765,p 0x294a2239ce)] [])
theorem t15831_ok : checkTreeNode 12 85 8 [1,7,3,0,5,4,0,0,6,0,2] [] [] t15831 = true := by
  decide +kernel
def t15830 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f1883162882),(1,p 0x2e5a925d320e60e728d1483122082),(2,p 0x2e5a925d120e60e728d1083122082),(3,p 0x5cb5248a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t15830_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,0,0,6,0,2] [7] [] t15830 = true := by
  decide +kernel
def t15829 : CertTree := (.conflictDup 4 6 9 11)
theorem t15829_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,0,6,0,7,2] [] [] t15829 = true := by
  decide +kernel
def t15828 : CertTree := (.branch false t31810 [(1,t31811),(3,t31812),(6,t31813),(9,t31814)])
theorem t15828_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,0,6,7,0,2] [] [] t15828 = true := by
  dsimp only [t15828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31810_ok,t31811_ok,t31812_ok,t31813_ok,t31814_ok]
  decide +kernel
def t15827 : CertTree := (.dual 10006 [(417,p 0x175cb4a05a4e2d2616929120831e3882),(1250,p 0x2e5a5214840e1882)] [])
theorem t15827_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,7,6,0,0,2] [] [] t15827 = true := by
  decide +kernel
def t15826 : CertTree := (.dual 48 [(2,p 0xbae5a505c939841ca1ce4162882),(1,p 0x5d72d282641cc1ce5122082),(2,p 0x5d72d282241cc1ce5122082),(3,p 0xb9694911ce60e1882),(1,p 0x5a941ce70a1082)] [])
theorem t15826_ok : checkTreeNode 12 85 8 [1,0,3,7,5,4,0,6,0,0,2] [] [] t15826 = true := by
  decide +kernel
def t15825 : CertTree := (.dual 10 [(1,p 0x175cb4a0992730839468c41852082902),(2,p 0x5c94a439ce)] [])
theorem t15825_ok : checkTreeNode 12 85 8 [1,7,3,0,5,4,0,6,0,0,2] [] [] t15825 = true := by
  decide +kernel
def t15824 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f1883162882),(1,p 0x2eb96941320e60e728d1483122082),(2,p 0x2eb96941120e60e728d1083122082),(3,p 0x172d292239cc14840e1882),(1,p 0xb52839ce10840a1082)] [])
theorem t15824_ok : checkTreeNode 12 85 8 [1,0,3,0,5,4,0,6,0,0,2] [7] [] t15824 = true := by
  decide +kernel
def t7319 : CertTree := (.branch false t15867 [(1,t15868),(3,t15869),(4,t15870),(6,t15871),(8,t15872)])
theorem t7319_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,5,0,6,2] [] [] t7319 = true := by
  dsimp only [t7319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15867_ok,t15868_ok,t15869_ok,t15870_ok,t15871_ok,t15872_ok]
  decide +kernel
def t7318 : CertTree := (.branch false t15861 [(1,t15862),(3,t15863),(4,t15864),(6,t15865),(9,t15866)])
theorem t7318_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,5,6,0,2] [] [] t7318 = true := by
  dsimp only [t7318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15861_ok,t15862_ok,t15863_ok,t15864_ok,t15865_ok,t15866_ok]
  decide +kernel
def t7317 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7317_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,6,5,0,0,2] [] [] t7317 = true := by
  decide +kernel
def t7316 : CertTree := (.branch false t15855 [(1,t15856),(3,t15857),(6,t15858),(8,t15859),(9,t15860)])
theorem t7316_ok : checkTreeNode 12 85 7 [1,0,3,0,6,4,0,5,0,0,2] [] [] t7316 = true := by
  dsimp only [t7316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15855_ok,t15856_ok,t15857_ok,t15858_ok,t15859_ok,t15860_ok]
  decide +kernel
def t7315 : CertTree := (.dual 10005 [(31,p 0x2eb9694172ce622414820a31a3082),(1227,p 0x2eb96941320e61e314818a3122082),(184,p 0x2eb92941120e61a314814a3122082),(306,p 0xb9294911ce60e1882),(491,p 0xb52839ce)] [])
theorem t7315_ok : checkTreeNode 12 85 7 [1,0,3,6,0,4,0,5,0,0,2] [] [] t7315 = true := by
  decide +kernel
def t7314 : CertTree := (.advance 0 2 t15854)
theorem t7314_ok : checkTreeNode 12 85 7 [1,6,3,0,0,4,0,5,0,0,2] [] [] t7314 = true := by
  dsimp only [t7314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15854_ok]
  decide +kernel
def t7313 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f1883162882),(1,p 0x5d72d282641cc3cd1483122082),(2,p 0x5d72d282241cc3cd1083122082),(3,p 0x5cb4a488e730d14840e1882),(1,p 0x2d4a0e738b10840a1082)] [])
theorem t7313_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,0,5,0,0,2] [6] [] t7313 = true := by
  decide +kernel
def t7312 : CertTree := (.branch false t15848 [(1,t15849),(3,t15850),(4,t15851),(7,t15852),(8,t15853)])
theorem t7312_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,5,0,0,6,2] [] [] t7312 = true := by
  dsimp only [t7312, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15848_ok,t15849_ok,t15850_ok,t15851_ok,t15852_ok,t15853_ok]
  decide +kernel
def t7311 : CertTree := (.branch false t15842 [(1,t15843),(3,t15844),(4,t15845),(7,t15846),(9,t15847)])
theorem t7311_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,5,0,6,0,2] [] [] t7311 = true := by
  dsimp only [t7311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15842_ok,t15843_ok,t15844_ok,t15845_ok,t15846_ok,t15847_ok]
  decide +kernel
def t7310 : CertTree := (.dual 10000 [(273,p 0x2eb96940b49c5a4c4512083162882),(454,p 0x2eb96940b49c5a4c44d1883122082),(1273,p 0x2e4a5234910830e1882)] [])
theorem t7310_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,5,6,0,0,2] [] [] t7310 = true := by
  decide +kernel
def t7309 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7309_ok : checkTreeNode 12 85 7 [1,0,3,0,6,4,5,0,0,0,2] [] [] t7309 = true := by
  decide +kernel
def t7308 : CertTree := (.conflictDup 2 4 5 7)
theorem t7308_ok : checkTreeNode 12 85 7 [1,0,3,6,0,4,5,0,0,0,2] [] [] t7308 = true := by
  decide +kernel
def t7307 : CertTree := (.conflictDup 1 3 5 7)
theorem t7307_ok : checkTreeNode 12 85 7 [1,6,3,0,0,4,5,0,0,0,2] [] [] t7307 = true := by
  decide +kernel
def t7306 : CertTree := (.dual 48 [(2,p 0x5d75cb41c4a0c44f1883162882),(1,p 0x5d75c941c420c3cd1483122082),(2,p 0x5d75c841c420c3cd1083122082),(3,p 0xbae890838d14840e1882),(1,p 0x2d4a10840b10840a1082)] [])
theorem t7306_ok : checkTreeNode 12 85 7 [1,0,3,0,0,4,5,0,0,0,2] [6] [] t7306 = true := by
  decide +kernel
def t7305 : CertTree := (.branch false t15836 [(1,t15837),(3,t15838),(6,t15839),(7,t15840),(8,t15841)])
theorem t7305_ok : checkTreeNode 12 85 7 [1,0,3,0,5,4,0,0,0,6,2] [] [] t7305 = true := by
  dsimp only [t7305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15836_ok,t15837_ok,t15838_ok,t15839_ok,t15840_ok,t15841_ok]
  decide +kernel
def t7304 : CertTree := (.branch false t15830 [(1,t15831),(3,t15832),(6,t15833),(7,t15834),(9,t15835)])
theorem t7304_ok : checkTreeNode 12 85 7 [1,0,3,0,5,4,0,0,6,0,2] [] [] t7304 = true := by
  dsimp only [t7304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15830_ok,t15831_ok,t15832_ok,t15833_ok,t15834_ok,t15835_ok]
  decide +kernel
def t7303 : CertTree := (.branch false t15824 [(1,t15825),(3,t15826),(6,t15827),(8,t15828),(9,t15829)])
theorem t7303_ok : checkTreeNode 12 85 7 [1,0,3,0,5,4,0,6,0,0,2] [] [] t7303 = true := by
  dsimp only [t7303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15824_ok,t15825_ok,t15826_ok,t15827_ok,t15828_ok,t15829_ok]
  decide +kernel
def t7302 : CertTree := (.dual 10006 [(417,p 0x2ebae5a0e2d0616829120831e3882),(1250,p 0x2eba2420e14840e1882)] [])
theorem t7302_ok : checkTreeNode 12 85 7 [1,0,3,0,5,4,6,0,0,0,2] [] [] t7302 = true := by
  decide +kernel
def t7301 : CertTree := (.conflictDup 2 4 4 6)
theorem t7301_ok : checkTreeNode 12 85 7 [1,0,3,6,5,4,0,0,0,0,2] [] [] t7301 = true := by
  decide +kernel
def t7300 : CertTree := (.conflictDup 1 3 4 6)
theorem t7300_ok : checkTreeNode 12 85 7 [1,6,3,0,5,4,0,0,0,0,2] [] [] t7300 = true := by
  decide +kernel
def t7299 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f1883162882),(1,p 0x5d75d320e60e728d1483122082),(2,p 0x5d75d120e60e728d1083122082),(3,p 0xbae8a239cc14840e1882),(1,p 0x2d4a2239ce10840a1082)] [])
theorem t7299_ok : checkTreeNode 12 85 7 [1,0,3,0,5,4,0,0,0,0,2] [6] [] t7299 = true := by
  decide +kernel
def t2861 : CertTree := (.branch false t7313 [(1,t7314),(3,t7315),(4,t7316),(6,t7317),(8,t7318),(9,t7319)])
theorem t2861_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,0,5,0,0,2] [] [] t2861 = true := by
  dsimp only [t2861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7313_ok,t7314_ok,t7315_ok,t7316_ok,t7317_ok,t7318_ok,t7319_ok]
  decide +kernel
def t2860 : CertTree := (.branch false t7306 [(1,t7307),(3,t7308),(4,t7309),(7,t7310),(8,t7311),(9,t7312)])
theorem t2860_ok : checkTreeNode 12 85 6 [1,0,3,0,0,4,5,0,0,0,2] [] [] t2860 = true := by
  dsimp only [t2860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7306_ok,t7307_ok,t7308_ok,t7309_ok,t7310_ok,t7311_ok,t7312_ok]
  decide +kernel
def t2859 : CertTree := (.branch false t7299 [(1,t7300),(3,t7301),(6,t7302),(7,t7303),(8,t7304),(9,t7305)])
theorem t2859_ok : checkTreeNode 12 85 6 [1,0,3,0,5,4,0,0,0,0,2] [] [] t2859 = true := by
  dsimp only [t2859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7299_ok,t7300_ok,t7301_ok,t7302_ok,t7303_ok,t7304_ok,t7305_ok]
  decide +kernel
end Pure12L85
