import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229852 : CertTree := (.conflictDup 0 4 8 10)
theorem t229852_ok : checkTreeNode 11 72 18 [1,6,2,12,11,5,10,3,17,4] [] [] t229852 = true := by
  decide +kernel
def t229851 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t229851_ok : checkTreeNode 11 72 18 [1,6,2,12,11,5,10,3,0,4] [17] [] t229851 = true := by
  decide +kernel
def t228521 : CertTree := (.branch false t229851 [(8,t229852)])
theorem t228521_ok : checkTreeNode 11 72 17 [1,6,2,12,11,5,10,3,0,4] [] [] t228521 = true := by
  dsimp only [t228521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229851_ok,t229852_ok]
  decide +kernel
def t228520 : CertTree := (.conflictDup 2 4 7 10)
theorem t228520_ok : checkTreeNode 11 72 17 [1,6,2,16,5,12,10,3,11,4] [] [] t228520 = true := by
  decide +kernel
def t228519 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228519_ok : checkTreeNode 11 72 17 [1,6,2,0,5,12,10,3,11,4] [16] [] t228519 = true := by
  decide +kernel
def t225929 : CertTree := (.advance 4 6 t228521)
theorem t225929_ok : checkTreeNode 11 72 16 [1,6,2,12,11,5,10,3,0,4] [] [] t225929 = true := by
  dsimp only [t225929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228521_ok]
  decide +kernel
def t225928 : CertTree := (.branch false t228519 [(3,t228520)])
theorem t225928_ok : checkTreeNode 11 72 16 [1,6,2,0,5,12,10,3,11,4] [] [] t225928 = true := by
  dsimp only [t225928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228519_ok,t228520_ok]
  decide +kernel
def t220521 : CertTree := (.advance 5 7 t225929)
theorem t220521_ok : checkTreeNode 11 72 15 [1,6,2,12,11,5,10,3,0,4] [] [] t220521 = true := by
  dsimp only [t220521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225929_ok]
  decide +kernel
def t220520 : CertTree := (.conflictDup 2 4 7 9)
theorem t220520_ok : checkTreeNode 11 72 15 [1,7,2,14,5,6,12,3,13,4] [] [] t220520 = true := by
  decide +kernel
def t220519 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220519_ok : checkTreeNode 11 72 15 [1,7,2,0,5,6,12,3,13,4] [14] [] t220519 = true := by
  decide +kernel
def t220518 : CertTree := (.advance 8 10 t225928)
theorem t220518_ok : checkTreeNode 11 72 15 [1,6,2,0,5,12,10,3,11,4] [] [] t220518 = true := by
  dsimp only [t220518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225928_ok]
  decide +kernel
def t208128 : CertTree := (.conflictDup 6 8 8 10)
theorem t208128_ok : checkTreeNode 11 72 14 [1,7,2,0,6,5,13,3,12,4] [] [] t208128 = true := by
  decide +kernel
def t208127 : CertTree := (.conflictDup 3 5 7 10)
theorem t208127_ok : checkTreeNode 11 72 14 [1,7,2,13,6,5,0,3,12,4] [] [] t208127 = true := by
  decide +kernel
def t208126 : CertTree := (.dual 10 [(1,p 0x890730839468c41852082902)] [])
theorem t208126_ok : checkTreeNode 11 72 14 [1,7,2,0,6,5,0,3,12,4] [13] [] t208126 = true := by
  decide +kernel
def t208125 : CertTree := (.conflictDup 5 7 8 10)
theorem t208125_ok : checkTreeNode 11 72 14 [1,7,2,0,6,5,12,3,13,4] [] [] t208125 = true := by
  decide +kernel
def t208124 : CertTree := (.conflictDup 2 4 6 8)
theorem t208124_ok : checkTreeNode 11 72 14 [1,7,2,13,6,5,12,3,0,4] [] [] t208124 = true := by
  decide +kernel
def t208123 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208123_ok : checkTreeNode 11 72 14 [1,7,2,0,6,5,12,3,0,4] [13] [] t208123 = true := by
  decide +kernel
def t208122 : CertTree := (.advance 2 4 t220521)
theorem t208122_ok : checkTreeNode 11 72 14 [1,6,2,12,11,5,10,3,0,4] [] [] t208122 = true := by
  dsimp only [t208122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220521_ok]
  decide +kernel
def t208121 : CertTree := (.conflictDup 6 8 8 10)
theorem t208121_ok : checkTreeNode 11 72 14 [1,7,2,0,5,6,13,3,12,4] [] [] t208121 = true := by
  decide +kernel
def t208120 : CertTree := (.conflictDup 2 4 7 9)
theorem t208120_ok : checkTreeNode 11 72 14 [1,7,2,13,5,6,0,3,12,4] [] [] t208120 = true := by
  decide +kernel
def t208119 : CertTree := (.dual 10 [(1,p 0x890730839468c41852082902)] [])
theorem t208119_ok : checkTreeNode 11 72 14 [1,7,2,0,5,6,0,3,12,4] [13] [] t208119 = true := by
  decide +kernel
def t208118 : CertTree := (.branch false t220519 [(3,t220520)])
theorem t208118_ok : checkTreeNode 11 72 14 [1,7,2,0,5,6,12,3,13,4] [] [] t208118 = true := by
  dsimp only [t208118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220519_ok,t220520_ok]
  decide +kernel
def t208117 : CertTree := (.conflictDup 2 4 6 8)
theorem t208117_ok : checkTreeNode 11 72 14 [1,7,2,13,5,6,12,3,0,4] [] [] t208117 = true := by
  decide +kernel
def t208116 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208116_ok : checkTreeNode 11 72 14 [1,7,2,0,5,6,12,3,0,4] [13] [] t208116 = true := by
  decide +kernel
def t208115 : CertTree := (.advance 7 9 t220518)
theorem t208115_ok : checkTreeNode 11 72 14 [1,6,2,0,5,12,10,3,11,4] [] [] t208115 = true := by
  dsimp only [t208115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220518_ok]
  decide +kernel
def t184747 : CertTree := (.branch false t208126 [(3,t208127),(6,t208128)])
theorem t184747_ok : checkTreeNode 11 72 13 [1,7,2,0,6,5,0,3,12,4] [] [] t184747 = true := by
  dsimp only [t184747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208126_ok,t208127_ok,t208128_ok]
  decide +kernel
def t184746 : CertTree := (.branch false t208123 [(3,t208124),(8,t208125)])
theorem t184746_ok : checkTreeNode 11 72 13 [1,7,2,0,6,5,12,3,0,4] [] [] t184746 = true := by
  dsimp only [t184746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208123_ok,t208124_ok,t208125_ok]
  decide +kernel
def t184745 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t184745_ok : checkTreeNode 11 72 13 [1,7,2,12,6,5,0,3,0,4] [] [] t184745 = true := by
  decide +kernel
def t184744 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730839478c41852082902)] [])
theorem t184744_ok : checkTreeNode 11 72 13 [1,7,2,0,6,5,0,3,0,4] [12] [] t184744 = true := by
  decide +kernel
def t184743 : CertTree := (.conflictDup 4 6 8 10)
theorem t184743_ok : checkTreeNode 11 72 13 [1,6,2,0,11,5,10,3,12,4] [] [] t184743 = true := by
  decide +kernel
def t184742 : CertTree := (.advance 6 8 t208122)
theorem t184742_ok : checkTreeNode 11 72 13 [1,6,2,12,11,5,10,3,0,4] [] [] t184742 = true := by
  dsimp only [t184742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208122_ok]
  decide +kernel
def t184741 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184741_ok : checkTreeNode 11 72 13 [1,6,2,0,11,5,10,3,0,4] [12] [] t184741 = true := by
  decide +kernel
def t184740 : CertTree := (.conflictDup 5 7 8 10)
theorem t184740_ok : checkTreeNode 11 72 13 [1,6,2,0,10,5,11,3,12,4] [] [] t184740 = true := by
  decide +kernel
def t184739 : CertTree := (.conflictDup 2 4 6 8)
theorem t184739_ok : checkTreeNode 11 72 13 [1,6,2,12,10,5,11,3,0,4] [] [] t184739 = true := by
  decide +kernel
def t184738 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184738_ok : checkTreeNode 11 72 13 [1,6,2,0,10,5,11,3,0,4] [12] [] t184738 = true := by
  decide +kernel
def t184737 : CertTree := (.branch false t208119 [(3,t208120),(6,t208121)])
theorem t184737_ok : checkTreeNode 11 72 13 [1,7,2,0,5,6,0,3,12,4] [] [] t184737 = true := by
  dsimp only [t184737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208119_ok,t208120_ok,t208121_ok]
  decide +kernel
def t184736 : CertTree := (.branch false t208116 [(3,t208117),(8,t208118)])
theorem t184736_ok : checkTreeNode 11 72 13 [1,7,2,0,5,6,12,3,0,4] [] [] t184736 = true := by
  dsimp only [t184736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208116_ok,t208117_ok,t208118_ok]
  decide +kernel
def t184735 : CertTree := (.dual 7 [(1,p 0x2a52504c839841ca)] [])
theorem t184735_ok : checkTreeNode 11 72 13 [1,7,2,12,5,6,0,3,0,4] [] [] t184735 = true := by
  decide +kernel
def t184734 : CertTree := (.dual 10000 [(667,p 0x54a4a0a90730839468a41852082902),(666,p 0x2a52504c739839ca2c520c2904),(1334,p 0xa4a439ce)] [])
theorem t184734_ok : checkTreeNode 11 72 13 [1,7,2,0,5,6,0,3,0,4] [12] [] t184734 = true := by
  decide +kernel
def t184733 : CertTree := (.advance 6 8 t208115)
theorem t184733_ok : checkTreeNode 11 72 13 [1,6,2,0,5,12,10,3,11,4] [] [] t184733 = true := by
  dsimp only [t184733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208115_ok]
  decide +kernel
def t184732 : CertTree := (.conflictDup 2 4 7 9)
theorem t184732_ok : checkTreeNode 11 72 13 [1,6,2,12,5,0,10,3,11,4] [] [] t184732 = true := by
  decide +kernel
def t184731 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t184731_ok : checkTreeNode 11 72 13 [1,6,2,0,5,0,10,3,11,4] [12] [] t184731 = true := by
  decide +kernel
def t184730 : CertTree := (.conflictDup 4 6 8 10)
theorem t184730_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,10,3,12,4] [] [] t184730 = true := by
  decide +kernel
def t184729 : CertTree := (.conflictDup 0 4 5 7)
theorem t184729_ok : checkTreeNode 11 72 13 [1,6,2,12,5,11,10,3,0,4] [] [] t184729 = true := by
  decide +kernel
def t184728 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184728_ok : checkTreeNode 11 72 13 [1,6,2,0,5,11,10,3,0,4] [12] [] t184728 = true := by
  decide +kernel
def t184727 : CertTree := (.conflictDup 4 6 7 9)
theorem t184727_ok : checkTreeNode 11 72 13 [1,6,2,0,5,10,11,3,12,4] [] [] t184727 = true := by
  decide +kernel
def t184726 : CertTree := (.conflictDup 2 4 6 8)
theorem t184726_ok : checkTreeNode 11 72 13 [1,6,2,12,5,10,11,3,0,4] [] [] t184726 = true := by
  decide +kernel
def t184725 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184725_ok : checkTreeNode 11 72 13 [1,6,2,0,5,10,11,3,0,4] [12] [] t184725 = true := by
  decide +kernel
def t184724 : CertTree := (.conflictDup 4 6 7 10)
theorem t184724_ok : checkTreeNode 11 72 13 [1,5,2,0,10,9,11,3,12,4] [] [] t184724 = true := by
  decide +kernel
def t184723 : CertTree := (.conflictDup 2 4 6 8)
theorem t184723_ok : checkTreeNode 11 72 13 [1,5,2,12,10,9,11,3,0,4] [] [] t184723 = true := by
  decide +kernel
def t184722 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184722_ok : checkTreeNode 11 72 13 [1,5,2,0,10,9,11,3,0,4] [12] [] t184722 = true := by
  decide +kernel
def t184721 : CertTree := (.dual 2 [(1,p 0x122106)] [])
theorem t184721_ok : checkTreeNode 11 72 13 [1,5,2,0,9,11,10,3,12,4] [] [] t184721 = true := by
  decide +kernel
def t184720 : CertTree := (.conflictDup 3 5 5 7)
theorem t184720_ok : checkTreeNode 11 72 13 [1,5,2,12,9,11,10,3,0,4] [] [] t184720 = true := by
  decide +kernel
def t184719 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184719_ok : checkTreeNode 11 72 13 [1,5,2,0,9,11,10,3,0,4] [12] [] t184719 = true := by
  decide +kernel
def t184718 : CertTree := (.conflictDup 4 6 7 10)
theorem t184718_ok : checkTreeNode 11 72 13 [1,5,2,0,9,10,11,3,12,4] [] [] t184718 = true := by
  decide +kernel
def t184717 : CertTree := (.conflictDup 2 4 6 8)
theorem t184717_ok : checkTreeNode 11 72 13 [1,5,2,12,9,10,11,3,0,4] [] [] t184717 = true := by
  decide +kernel
def t184716 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t184716_ok : checkTreeNode 11 72 13 [1,5,2,0,9,10,11,3,0,4] [12] [] t184716 = true := by
  decide +kernel
def t152733 : CertTree := (.branch false t184744 [(3,t184745),(6,t184746),(8,t184747)])
theorem t152733_ok : checkTreeNode 11 72 12 [1,7,2,0,6,5,0,3,0,4] [] [] t152733 = true := by
  dsimp only [t152733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184744_ok,t184745_ok,t184746_ok,t184747_ok]
  decide +kernel
def t152732 : CertTree := (.conflictDup 5 7 8 10)
theorem t152732_ok : checkTreeNode 11 72 12 [1,6,2,0,0,5,10,3,11,4] [] [] t152732 = true := by
  decide +kernel
def t152731 : CertTree := (.branch false t184741 [(3,t184742),(8,t184743)])
theorem t152731_ok : checkTreeNode 11 72 12 [1,6,2,0,11,5,10,3,0,4] [] [] t152731 = true := by
  dsimp only [t152731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184741_ok,t184742_ok,t184743_ok]
  decide +kernel
def t152730 : CertTree := (.conflictDup 2 4 6 8)
theorem t152730_ok : checkTreeNode 11 72 12 [1,6,2,11,0,5,10,3,0,4] [] [] t152730 = true := by
  decide +kernel
def t152729 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152729_ok : checkTreeNode 11 72 12 [1,6,2,0,0,5,10,3,0,4] [11] [] t152729 = true := by
  decide +kernel
def t152728 : CertTree := (.conflictDup 4 6 8 10)
theorem t152728_ok : checkTreeNode 11 72 12 [1,6,2,0,10,5,0,3,11,4] [] [] t152728 = true := by
  decide +kernel
def t152727 : CertTree := (.branch false t184738 [(3,t184739),(8,t184740)])
theorem t152727_ok : checkTreeNode 11 72 12 [1,6,2,0,10,5,11,3,0,4] [] [] t152727 = true := by
  dsimp only [t152727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184738_ok,t184739_ok,t184740_ok]
  decide +kernel
def t152726 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t152726_ok : checkTreeNode 11 72 12 [1,6,2,11,10,5,0,3,0,4] [] [] t152726 = true := by
  decide +kernel
def t152725 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152725_ok : checkTreeNode 11 72 12 [1,6,2,0,10,5,0,3,0,4] [11] [] t152725 = true := by
  decide +kernel
def t152724 : CertTree := (.branch false t184734 [(3,t184735),(6,t184736),(8,t184737)])
theorem t152724_ok : checkTreeNode 11 72 12 [1,7,2,0,5,6,0,3,0,4] [] [] t152724 = true := by
  dsimp only [t152724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184734_ok,t184735_ok,t184736_ok,t184737_ok]
  decide +kernel
def t152723 : CertTree := (.branch false t184731 [(3,t184732),(5,t184733)])
theorem t152723_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,10,3,11,4] [] [] t152723 = true := by
  dsimp only [t152723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184731_ok,t184732_ok,t184733_ok]
  decide +kernel
def t152722 : CertTree := (.branch false t184728 [(3,t184729),(8,t184730)])
theorem t152722_ok : checkTreeNode 11 72 12 [1,6,2,0,5,11,10,3,0,4] [] [] t152722 = true := by
  dsimp only [t152722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184728_ok,t184729_ok,t184730_ok]
  decide +kernel
def t152721 : CertTree := (.conflictDup 2 4 6 8)
theorem t152721_ok : checkTreeNode 11 72 12 [1,6,2,11,5,0,10,3,0,4] [] [] t152721 = true := by
  decide +kernel
def t152720 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152720_ok : checkTreeNode 11 72 12 [1,6,2,0,5,0,10,3,0,4] [11] [] t152720 = true := by
  decide +kernel
def t152719 : CertTree := (.conflictDup 4 6 8 10)
theorem t152719_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,0,3,11,4] [] [] t152719 = true := by
  decide +kernel
def t152718 : CertTree := (.branch false t184725 [(3,t184726),(8,t184727)])
theorem t152718_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,11,3,0,4] [] [] t152718 = true := by
  dsimp only [t152718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184725_ok,t184726_ok,t184727_ok]
  decide +kernel
def t152717 : CertTree := (.dual 10003 [(1429,p 0x2a52504c839841ca),(2857,p 0x4a52)] [])
theorem t152717_ok : checkTreeNode 11 72 12 [1,6,2,11,5,10,0,3,0,4] [] [] t152717 = true := by
  decide +kernel
def t152716 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152716_ok : checkTreeNode 11 72 12 [1,6,2,0,5,10,0,3,0,4] [11] [] t152716 = true := by
  decide +kernel
def t152715 : CertTree := (.dual 2 [(1,p 0x20e7122106)] [])
theorem t152715_ok : checkTreeNode 11 72 12 [1,5,2,0,10,9,0,3,11,4] [] [] t152715 = true := by
  decide +kernel
def t152714 : CertTree := (.branch false t184722 [(3,t184723),(8,t184724)])
theorem t152714_ok : checkTreeNode 11 72 12 [1,5,2,0,10,9,11,3,0,4] [] [] t152714 = true := by
  dsimp only [t152714, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184722_ok,t184723_ok,t184724_ok]
  decide +kernel
def t152713 : CertTree := (.conflictDup 0 4 4 6)
theorem t152713_ok : checkTreeNode 11 72 12 [1,5,2,11,10,9,0,3,0,4] [] [] t152713 = true := by
  decide +kernel
def t152712 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152712_ok : checkTreeNode 11 72 12 [1,5,2,0,10,9,0,3,0,4] [11] [] t152712 = true := by
  decide +kernel
def t152711 : CertTree := (.dual 2 [(1,p 0x18c6122106),(1,p 0x318c)] [])
theorem t152711_ok : checkTreeNode 11 72 12 [1,5,2,0,9,0,10,3,11,4] [] [] t152711 = true := by
  decide +kernel
def t152710 : CertTree := (.branch false t184719 [(3,t184720),(8,t184721)])
theorem t152710_ok : checkTreeNode 11 72 12 [1,5,2,0,9,11,10,3,0,4] [] [] t152710 = true := by
  dsimp only [t152710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184719_ok,t184720_ok,t184721_ok]
  decide +kernel
def t152709 : CertTree := (.conflictDup 2 4 6 8)
theorem t152709_ok : checkTreeNode 11 72 12 [1,5,2,11,9,0,10,3,0,4] [] [] t152709 = true := by
  decide +kernel
def t152708 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t152708_ok : checkTreeNode 11 72 12 [1,5,2,0,9,0,10,3,0,4] [11] [] t152708 = true := by
  decide +kernel
def t152707 : CertTree := (.dual 2 [(1,p 0x20e7122106)] [])
theorem t152707_ok : checkTreeNode 11 72 12 [1,5,2,0,9,10,0,3,11,4] [] [] t152707 = true := by
  decide +kernel
def t152706 : CertTree := (.branch false t184716 [(3,t184717),(8,t184718)])
theorem t152706_ok : checkTreeNode 11 72 12 [1,5,2,0,9,10,11,3,0,4] [] [] t152706 = true := by
  dsimp only [t152706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184716_ok,t184717_ok,t184718_ok]
  decide +kernel
def t152705 : CertTree := (.conflictDup 0 4 4 6)
theorem t152705_ok : checkTreeNode 11 72 12 [1,5,2,11,9,10,0,3,0,4] [] [] t152705 = true := by
  decide +kernel
def t152704 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t152704_ok : checkTreeNode 11 72 12 [1,5,2,0,9,10,0,3,0,4] [11] [] t152704 = true := by
  decide +kernel
def t114592 : CertTree := (.conflictDup 4 6 6 8)
theorem t114592_ok : checkTreeNode 11 72 11 [1,0,2,0,7,6,10,3,5,4] [] [] t114592 = true := by
  decide +kernel
def t114591 : CertTree := (.conflictDup 2 4 7 10)
theorem t114591_ok : checkTreeNode 11 72 11 [1,0,2,10,7,6,0,3,5,4] [] [] t114591 = true := by
  decide +kernel
def t114590 : CertTree := (.conflictDup 1 3 7 10)
theorem t114590_ok : checkTreeNode 11 72 11 [1,10,2,0,7,6,0,3,5,4] [] [] t114590 = true := by
  decide +kernel
def t114589 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114589_ok : checkTreeNode 11 72 11 [1,0,2,0,7,6,0,3,5,4] [10] [] t114589 = true := by
  decide +kernel
def t114588 : CertTree := (.conflictDup 4 6 6 8)
theorem t114588_ok : checkTreeNode 11 72 11 [1,0,2,0,6,7,10,3,5,4] [] [] t114588 = true := by
  decide +kernel
def t114587 : CertTree := (.conflictDup 2 4 7 10)
theorem t114587_ok : checkTreeNode 11 72 11 [1,0,2,10,6,7,0,3,5,4] [] [] t114587 = true := by
  decide +kernel
def t114586 : CertTree := (.conflictDup 1 3 7 10)
theorem t114586_ok : checkTreeNode 11 72 11 [1,10,2,0,6,7,0,3,5,4] [] [] t114586 = true := by
  decide +kernel
def t114585 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t114585_ok : checkTreeNode 11 72 11 [1,0,2,0,6,7,0,3,5,4] [10] [] t114585 = true := by
  decide +kernel
def t114584 : CertTree := (.advance 4 6 t152733)
theorem t114584_ok : checkTreeNode 11 72 11 [1,7,2,0,6,5,0,3,0,4] [] [] t114584 = true := by
  dsimp only [t114584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152733_ok]
  decide +kernel
def t114583 : CertTree := (.dual 2 [(1,p 0x839c6922106)] [])
theorem t114583_ok : checkTreeNode 11 72 11 [1,6,2,0,0,5,0,3,10,4] [] [] t114583 = true := by
  decide +kernel
def t114582 : CertTree := (.branch false t152729 [(3,t152730),(4,t152731),(8,t152732)])
theorem t114582_ok : checkTreeNode 11 72 11 [1,6,2,0,0,5,10,3,0,4] [] [] t114582 = true := by
  dsimp only [t114582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152729_ok,t152730_ok,t152731_ok,t152732_ok]
  decide +kernel
def t114581 : CertTree := (.branch false t152725 [(3,t152726),(6,t152727),(8,t152728)])
theorem t114581_ok : checkTreeNode 11 72 11 [1,6,2,0,10,5,0,3,0,4] [] [] t114581 = true := by
  dsimp only [t114581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152725_ok,t152726_ok,t152727_ok,t152728_ok]
  decide +kernel
def t114580 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t114580_ok : checkTreeNode 11 72 11 [1,6,2,10,0,5,0,3,0,4] [] [] t114580 = true := by
  decide +kernel
def t114579 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t114579_ok : checkTreeNode 11 72 11 [1,6,2,0,0,5,0,3,0,4] [10] [] t114579 = true := by
  decide +kernel
def t114578 : CertTree := (.advance 4 6 t152724)
theorem t114578_ok : checkTreeNode 11 72 11 [1,7,2,0,5,6,0,3,0,4] [] [] t114578 = true := by
  dsimp only [t114578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152724_ok]
  decide +kernel
def t114577 : CertTree := (.dual 2 [(1,p 0x44d18c5122106)] [])
theorem t114577_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,0,3,10,4] [] [] t114577 = true := by
  decide +kernel
def t114576 : CertTree := (.branch false t152720 [(3,t152721),(5,t152722),(8,t152723)])
theorem t114576_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,10,3,0,4] [] [] t114576 = true := by
  dsimp only [t114576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152720_ok,t152721_ok,t152722_ok,t152723_ok]
  decide +kernel
def t114575 : CertTree := (.branch false t152716 [(3,t152717),(6,t152718),(8,t152719)])
theorem t114575_ok : checkTreeNode 11 72 11 [1,6,2,0,5,10,0,3,0,4] [] [] t114575 = true := by
  dsimp only [t114575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152716_ok,t152717_ok,t152718_ok,t152719_ok]
  decide +kernel
def t114574 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x1e318c)] [])
theorem t114574_ok : checkTreeNode 11 72 11 [1,6,2,10,5,0,0,3,0,4] [] [] t114574 = true := by
  decide +kernel
def t114573 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t114573_ok : checkTreeNode 11 72 11 [1,6,2,0,5,0,0,3,0,4] [10] [] t114573 = true := by
  decide +kernel
def t114572 : CertTree := (.dual 4 [(1,p 0x1120e61a48841842082102)] [])
theorem t114572_ok : checkTreeNode 11 72 11 [1,5,2,0,0,9,0,3,10,4] [] [] t114572 = true := by
  decide +kernel
def t114571 : CertTree := (.dual 10001 [(1429,p 0x1529281a58841842082102),(1428,p 0x5494a05922106)] [])
theorem t114571_ok : checkTreeNode 11 72 11 [1,5,2,0,0,9,10,3,0,4] [] [] t114571 = true := by
  decide +kernel
def t114570 : CertTree := (.branch false t152712 [(3,t152713),(6,t152714),(8,t152715)])
theorem t114570_ok : checkTreeNode 11 72 11 [1,5,2,0,10,9,0,3,0,4] [] [] t114570 = true := by
  dsimp only [t114570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152712_ok,t152713_ok,t152714_ok,t152715_ok]
  decide +kernel
def t114569 : CertTree := (.dual 4 [(1,p 0xa94941120e61a2948)] [])
theorem t114569_ok : checkTreeNode 11 72 11 [1,5,2,10,0,9,0,3,0,4] [] [] t114569 = true := by
  decide +kernel
def t114568 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t114568_ok : checkTreeNode 11 72 11 [1,5,2,0,0,9,0,3,0,4] [10] [] t114568 = true := by
  decide +kernel
def t114567 : CertTree := (.dual 1 [(1,p 0x3c63182108)] [])
theorem t114567_ok : checkTreeNode 11 72 11 [1,5,2,0,9,0,0,3,10,4] [] [] t114567 = true := by
  decide +kernel
def t114566 : CertTree := (.branch false t152708 [(3,t152709),(5,t152710),(8,t152711)])
theorem t114566_ok : checkTreeNode 11 72 11 [1,5,2,0,9,0,10,3,0,4] [] [] t114566 = true := by
  dsimp only [t114566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152708_ok,t152709_ok,t152710_ok,t152711_ok]
  decide +kernel
def t114565 : CertTree := (.branch false t152704 [(3,t152705),(6,t152706),(8,t152707)])
theorem t114565_ok : checkTreeNode 11 72 11 [1,5,2,0,9,10,0,3,0,4] [] [] t114565 = true := by
  dsimp only [t114565, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152704_ok,t152705_ok,t152706_ok,t152707_ok]
  decide +kernel
def t114564 : CertTree := (.dual 4 [(1,p 0x54a4a089e318a),(1,p 0x1e318c)] [])
theorem t114564_ok : checkTreeNode 11 72 11 [1,5,2,10,9,0,0,3,0,4] [] [] t114564 = true := by
  decide +kernel
def t114563 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t114563_ok : checkTreeNode 11 72 11 [1,5,2,0,9,0,0,3,0,4] [10] [] t114563 = true := by
  decide +kernel
def t75825 : CertTree := (.branch false t114589 [(1,t114590),(3,t114591),(6,t114592)])
theorem t75825_ok : checkTreeNode 11 72 10 [1,0,2,0,7,6,0,3,5,4] [] [] t75825 = true := by
  dsimp only [t75825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114589_ok,t114590_ok,t114591_ok,t114592_ok]
  decide +kernel
def t75824 : CertTree := (.branch false t114585 [(1,t114586),(3,t114587),(6,t114588)])
theorem t75824_ok : checkTreeNode 11 72 10 [1,0,2,0,6,7,0,3,5,4] [] [] t75824 = true := by
  dsimp only [t75824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114585_ok,t114586_ok,t114587_ok,t114588_ok]
  decide +kernel
def t75823 : CertTree := (.advance 0 3 t114584)
theorem t75823_ok : checkTreeNode 11 72 10 [1,7,2,0,6,5,0,3,0,4] [] [] t75823 = true := by
  dsimp only [t75823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114584_ok]
  decide +kernel
def t75822 : CertTree := (.conflictDup 5 7 7 10)
theorem t75822_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,9,3,7,4] [] [] t75822 = true := by
  decide +kernel
def t75821 : CertTree := (.conflictDup 4 6 7 10)
theorem t75821_ok : checkTreeNode 11 72 10 [1,0,2,6,9,5,0,3,7,4] [] [] t75821 = true := by
  decide +kernel
def t75820 : CertTree := (.conflictDup 1 3 8 10)
theorem t75820_ok : checkTreeNode 11 72 10 [1,9,2,6,0,5,0,3,7,4] [] [] t75820 = true := by
  decide +kernel
def t75819 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t75819_ok : checkTreeNode 11 72 10 [1,0,2,6,0,5,0,3,7,4] [9] [] t75819 = true := by
  decide +kernel
def t75818 : CertTree := (.branch false t114579 [(3,t114580),(4,t114581),(6,t114582),(8,t114583)])
theorem t75818_ok : checkTreeNode 11 72 10 [1,6,2,0,0,5,0,3,0,4] [] [] t75818 = true := by
  dsimp only [t75818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114579_ok,t114580_ok,t114581_ok,t114582_ok,t114583_ok]
  decide +kernel
def t75817 : CertTree := (.advance 0 3 t114578)
theorem t75817_ok : checkTreeNode 11 72 10 [1,7,2,0,5,6,0,3,0,4] [] [] t75817 = true := by
  dsimp only [t75817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114578_ok]
  decide +kernel
def t75816 : CertTree := (.branch false t114573 [(3,t114574),(5,t114575),(6,t114576),(8,t114577)])
theorem t75816_ok : checkTreeNode 11 72 10 [1,6,2,0,5,0,0,3,0,4] [] [] t75816 = true := by
  dsimp only [t75816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114573_ok,t114574_ok,t114575_ok,t114576_ok,t114577_ok]
  decide +kernel
def t75815 : CertTree := (.dual 8 [(1,p 0x2279a58a41842082102),(1,p 0x89e6922106),(2,p 0x79a294a)] [])
theorem t75815_ok : checkTreeNode 11 72 10 [1,5,2,0,0,0,0,3,9,4] [] [] t75815 = true := by
  decide +kernel
def t75814 : CertTree := (.dual 2 [(1,p 0x25291a5922106),(1,p 0x25291a294a)] [])
theorem t75814_ok : checkTreeNode 11 72 10 [1,5,2,0,0,0,9,3,0,4] [] [] t75814 = true := by
  decide +kernel
def t75813 : CertTree := (.branch false t114568 [(3,t114569),(4,t114570),(6,t114571),(8,t114572)])
theorem t75813_ok : checkTreeNode 11 72 10 [1,5,2,0,0,9,0,3,0,4] [] [] t75813 = true := by
  dsimp only [t75813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114568_ok,t114569_ok,t114570_ok,t114571_ok,t114572_ok]
  decide +kernel
def t75812 : CertTree := (.branch false t114563 [(3,t114564),(5,t114565),(6,t114566),(8,t114567)])
theorem t75812_ok : checkTreeNode 11 72 10 [1,5,2,0,9,0,0,3,0,4] [] [] t75812 = true := by
  dsimp only [t75812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t114563_ok,t114564_ok,t114565_ok,t114566_ok,t114567_ok]
  decide +kernel
def t75811 : CertTree := (.dual 8 [(1,p 0x2a525044f3452902946),(1,p 0xa4a489e314a),(2,p 0x94a479a294a)] [])
theorem t75811_ok : checkTreeNode 11 72 10 [1,5,2,9,0,0,0,3,0,4] [] [] t75811 = true := by
  decide +kernel
def t75810 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t75810_ok : checkTreeNode 11 72 10 [1,5,2,0,0,0,0,3,0,4] [9] [] t75810 = true := by
  decide +kernel
def t42915 : CertTree := (.advance 8 10 t75825)
theorem t42915_ok : checkTreeNode 11 72 9 [1,0,2,0,7,6,0,3,5,4] [] [] t42915 = true := by
  dsimp only [t42915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75825_ok]
  decide +kernel
def t42914 : CertTree := (.advance 8 10 t75824)
theorem t42914_ok : checkTreeNode 11 72 9 [1,0,2,0,6,7,0,3,5,4] [] [] t42914 = true := by
  dsimp only [t42914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75824_ok]
  decide +kernel
def t42913 : CertTree := (.conflictDup 5 7 7 10)
theorem t42913_ok : checkTreeNode 11 72 9 [1,0,2,0,7,5,8,3,6,4] [] [] t42913 = true := by
  decide +kernel
def t42912 : CertTree := (.conflictDup 2 4 8 10)
theorem t42912_ok : checkTreeNode 11 72 9 [1,0,2,8,7,5,0,3,6,4] [] [] t42912 = true := by
  decide +kernel
def t42911 : CertTree := (.conflictDup 1 3 8 10)
theorem t42911_ok : checkTreeNode 11 72 9 [1,8,2,0,7,5,0,3,6,4] [] [] t42911 = true := by
  decide +kernel
def t42910 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42910_ok : checkTreeNode 11 72 9 [1,0,2,0,7,5,0,3,6,4] [8] [] t42910 = true := by
  decide +kernel
def t42909 : CertTree := (.advance 1 3 t75823)
theorem t42909_ok : checkTreeNode 11 72 9 [1,7,2,0,6,5,0,3,0,4] [] [] t42909 = true := by
  dsimp only [t42909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75823_ok]
  decide +kernel
def t42908 : CertTree := (.branch false t75819 [(1,t75820),(4,t75821),(6,t75822)])
theorem t42908_ok : checkTreeNode 11 72 9 [1,0,2,6,0,5,0,3,7,4] [] [] t42908 = true := by
  dsimp only [t42908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75819_ok,t75820_ok,t75821_ok,t75822_ok]
  decide +kernel
def t42907 : CertTree := (.advance 0 3 t75818)
theorem t42907_ok : checkTreeNode 11 72 9 [1,6,2,0,0,5,0,3,0,4] [] [] t42907 = true := by
  dsimp only [t42907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75818_ok]
  decide +kernel
def t42906 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t42906_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,8,3,6,4] [] [] t42906 = true := by
  decide +kernel
def t42905 : CertTree := (.conflictDup 2 4 8 10)
theorem t42905_ok : checkTreeNode 11 72 9 [1,0,2,8,5,7,0,3,6,4] [] [] t42905 = true := by
  decide +kernel
def t42904 : CertTree := (.conflictDup 1 3 8 10)
theorem t42904_ok : checkTreeNode 11 72 9 [1,8,2,0,5,7,0,3,6,4] [] [] t42904 = true := by
  decide +kernel
def t42903 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t42903_ok : checkTreeNode 11 72 9 [1,0,2,0,5,7,0,3,6,4] [8] [] t42903 = true := by
  decide +kernel
def t42902 : CertTree := (.advance 1 3 t75817)
theorem t42902_ok : checkTreeNode 11 72 9 [1,7,2,0,5,6,0,3,0,4] [] [] t42902 = true := by
  dsimp only [t42902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75817_ok]
  decide +kernel
def t42901 : CertTree := (.advance 0 3 t75816)
theorem t42901_ok : checkTreeNode 11 72 9 [1,6,2,0,5,0,0,3,0,4] [] [] t42901 = true := by
  dsimp only [t42901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75816_ok]
  decide +kernel
def t42900 : CertTree := (.branch false t75810 [(3,t75811),(4,t75812),(5,t75813),(6,t75814),(8,t75815)])
theorem t42900_ok : checkTreeNode 11 72 9 [1,5,2,0,0,0,0,3,0,4] [] [] t42900 = true := by
  dsimp only [t42900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75810_ok,t75811_ok,t75812_ok,t75813_ok,t75814_ok,t75815_ok]
  decide +kernel
def t20724 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t20724_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,7,3,5,4] [] [] t20724 = true := by
  decide +kernel
def t20723 : CertTree := (.advance 7 9 t42915)
theorem t20723_ok : checkTreeNode 11 72 8 [1,0,2,0,7,6,0,3,5,4] [] [] t20723 = true := by
  dsimp only [t20723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42915_ok]
  decide +kernel
def t20722 : CertTree := (.conflictDup 2 4 8 10)
theorem t20722_ok : checkTreeNode 11 72 8 [1,0,2,7,0,6,0,3,5,4] [] [] t20722 = true := by
  decide +kernel
def t20721 : CertTree := (.conflictDup 1 3 8 10)
theorem t20721_ok : checkTreeNode 11 72 8 [1,7,2,0,0,6,0,3,5,4] [] [] t20721 = true := by
  decide +kernel
def t20720 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20720_ok : checkTreeNode 11 72 8 [1,0,2,0,0,6,0,3,5,4] [7] [] t20720 = true := by
  decide +kernel
def t20719 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20719_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,7,3,5,4] [] [] t20719 = true := by
  decide +kernel
def t20718 : CertTree := (.advance 7 9 t42914)
theorem t20718_ok : checkTreeNode 11 72 8 [1,0,2,0,6,7,0,3,5,4] [] [] t20718 = true := by
  dsimp only [t20718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42914_ok]
  decide +kernel
def t20717 : CertTree := (.conflictDup 2 4 8 10)
theorem t20717_ok : checkTreeNode 11 72 8 [1,0,2,7,6,0,0,3,5,4] [] [] t20717 = true := by
  decide +kernel
def t20716 : CertTree := (.conflictDup 1 3 8 10)
theorem t20716_ok : checkTreeNode 11 72 8 [1,7,2,0,6,0,0,3,5,4] [] [] t20716 = true := by
  decide +kernel
def t20715 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20715_ok : checkTreeNode 11 72 8 [1,0,2,0,6,0,0,3,5,4] [7] [] t20715 = true := by
  decide +kernel
def t20714 : CertTree := (.conflictDup 6 8 8 10)
theorem t20714_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,7,3,6,4] [] [] t20714 = true := by
  decide +kernel
def t20713 : CertTree := (.branch false t42910 [(1,t42911),(3,t42912),(6,t42913)])
theorem t20713_ok : checkTreeNode 11 72 8 [1,0,2,0,7,5,0,3,6,4] [] [] t20713 = true := by
  dsimp only [t20713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42910_ok,t42911_ok,t42912_ok,t42913_ok]
  decide +kernel
def t20712 : CertTree := (.conflictDup 2 4 7 9)
theorem t20712_ok : checkTreeNode 11 72 8 [1,0,2,7,0,5,0,3,6,4] [] [] t20712 = true := by
  decide +kernel
def t20711 : CertTree := (.conflictDup 0 3 8 10)
theorem t20711_ok : checkTreeNode 11 72 8 [1,7,2,0,0,5,0,3,6,4] [] [] t20711 = true := by
  decide +kernel
def t20710 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t20710_ok : checkTreeNode 11 72 8 [1,0,2,0,0,5,0,3,6,4] [7] [] t20710 = true := by
  decide +kernel
def t20709 : CertTree := (.conflictDup 4 6 8 10)
theorem t20709_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,0,3,7,4] [] [] t20709 = true := by
  decide +kernel
def t20708 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20708_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,7,3,0,4] [] [] t20708 = true := by
  decide +kernel
def t20707 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t20707_ok : checkTreeNode 11 72 8 [1,0,2,7,6,5,0,3,0,4] [] [] t20707 = true := by
  decide +kernel
def t20706 : CertTree := (.advance 0 2 t42909)
theorem t20706_ok : checkTreeNode 11 72 8 [1,7,2,0,6,5,0,3,0,4] [] [] t20706 = true := by
  dsimp only [t20706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42909_ok]
  decide +kernel
def t20705 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20705_ok : checkTreeNode 11 72 8 [1,0,2,0,6,5,0,3,0,4] [7] [] t20705 = true := by
  decide +kernel
def t20704 : CertTree := (.advance 2 4 t42908)
theorem t20704_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,0,3,7,4] [] [] t20704 = true := by
  dsimp only [t20704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42908_ok]
  decide +kernel
def t20703 : CertTree := (.dual 10000 [(135,p 0x54a4a0524e292622394818a3162882),(1216,p 0x54a4a0524e25261e314818a3122082),(406,p 0x25290e1882)] [])
theorem t20703_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,7,3,0,4] [] [] t20703 = true := by
  decide +kernel
def t20702 : CertTree := (.dual 16 [(2,p 0x1529282a41cc1ce5122082),(1,p 0xa94940f1ce60e1882)] [])
theorem t20702_ok : checkTreeNode 11 72 8 [1,0,2,6,7,5,0,3,0,4] [] [] t20702 = true := by
  decide +kernel
def t20701 : CertTree := (.conflictDup 0 2 2 4)
theorem t20701_ok : checkTreeNode 11 72 8 [1,7,2,6,0,5,0,3,0,4] [] [] t20701 = true := by
  decide +kernel
def t20700 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t20700_ok : checkTreeNode 11 72 8 [1,0,2,6,0,5,0,3,0,4] [7] [] t20700 = true := by
  decide +kernel
def t20699 : CertTree := (.advance 1 3 t42907)
theorem t20699_ok : checkTreeNode 11 72 8 [1,6,2,0,0,5,0,3,0,4] [] [] t20699 = true := by
  dsimp only [t20699, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42907_ok]
  decide +kernel
def t20698 : CertTree := (.conflictDup 6 8 8 10)
theorem t20698_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,7,3,6,4] [] [] t20698 = true := by
  decide +kernel
def t20697 : CertTree := (.branch false t42903 [(1,t42904),(3,t42905),(6,t42906)])
theorem t20697_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,0,3,6,4] [] [] t20697 = true := by
  dsimp only [t20697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42903_ok,t42904_ok,t42905_ok,t42906_ok]
  decide +kernel
def t20696 : CertTree := (.conflictDup 2 4 7 9)
theorem t20696_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,0,3,6,4] [] [] t20696 = true := by
  decide +kernel
def t20695 : CertTree := (.conflictDup 0 3 8 10)
theorem t20695_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,0,3,6,4] [] [] t20695 = true := by
  decide +kernel
def t20694 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t20694_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,0,3,6,4] [7] [] t20694 = true := by
  decide +kernel
def t20693 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t20693_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,6,3,7,4] [] [] t20693 = true := by
  decide +kernel
def t20692 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20692_ok : checkTreeNode 11 72 8 [1,0,2,0,5,7,6,3,0,4] [] [] t20692 = true := by
  decide +kernel
def t20691 : CertTree := (.conflictDup 2 4 6 8)
theorem t20691_ok : checkTreeNode 11 72 8 [1,0,2,7,5,0,6,3,0,4] [] [] t20691 = true := by
  decide +kernel
def t20690 : CertTree := (.conflictDup 1 3 6 8)
theorem t20690_ok : checkTreeNode 11 72 8 [1,7,2,0,5,0,6,3,0,4] [] [] t20690 = true := by
  decide +kernel
def t20689 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t20689_ok : checkTreeNode 11 72 8 [1,0,2,0,5,0,6,3,0,4] [7] [] t20689 = true := by
  decide +kernel
def t20688 : CertTree := (.conflictDup 4 6 8 10)
theorem t20688_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,0,3,7,4] [] [] t20688 = true := by
  decide +kernel
def t20687 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t20687_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,7,3,0,4] [] [] t20687 = true := by
  decide +kernel
def t20686 : CertTree := (.dual 20 [(2,p 0x2a525054839841ca1ce4162882),(1,p 0x2a525020e70e1882),(4,p 0x4a52)] [])
theorem t20686_ok : checkTreeNode 11 72 8 [1,0,2,7,5,6,0,3,0,4] [] [] t20686 = true := by
  decide +kernel
def t20685 : CertTree := (.advance 0 2 t42902)
theorem t20685_ok : checkTreeNode 11 72 8 [1,7,2,0,5,6,0,3,0,4] [] [] t20685 = true := by
  dsimp only [t20685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42902_ok]
  decide +kernel
def t20684 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t20684_ok : checkTreeNode 11 72 8 [1,0,2,0,5,6,0,3,0,4] [7] [] t20684 = true := by
  decide +kernel
def t20683 : CertTree := (.conflictDup 3 5 8 10)
theorem t20683_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,0,3,7,4] [] [] t20683 = true := by
  decide +kernel
def t20682 : CertTree := (.dual 20 [(2,p 0x54a4a0524e448314398818c3162882),(1,p 0xa94940d18c50e1882),(4,p 0x4a52)] [])
theorem t20682_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,7,3,0,4] [] [] t20682 = true := by
  decide +kernel
def t20681 : CertTree := (.dual 20 [(2,p 0x2a525054839841ca1ce4162882),(1,p 0x2a525020e70e1882),(4,p 0x4a52)] [])
theorem t20681_ok : checkTreeNode 11 72 8 [1,0,2,6,5,7,0,3,0,4] [] [] t20681 = true := by
  decide +kernel
def t20680 : CertTree := (.conflictDup 0 2 2 4)
theorem t20680_ok : checkTreeNode 11 72 8 [1,7,2,6,5,0,0,3,0,4] [] [] t20680 = true := by
  decide +kernel
def t20679 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t20679_ok : checkTreeNode 11 72 8 [1,0,2,6,5,0,0,3,0,4] [7] [] t20679 = true := by
  decide +kernel
def t20678 : CertTree := (.advance 1 3 t42901)
theorem t20678_ok : checkTreeNode 11 72 8 [1,6,2,0,5,0,0,3,0,4] [] [] t20678 = true := by
  dsimp only [t20678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42901_ok]
  decide +kernel
def t20677 : CertTree := (.advance 0 3 t42900)
theorem t20677_ok : checkTreeNode 11 72 8 [1,5,2,0,0,0,0,3,0,4] [] [] t20677 = true := by
  dsimp only [t20677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42900_ok]
  decide +kernel
def t7570 : CertTree := (.conflictDup 6 8 8 10)
theorem t7570_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,6,3,5,4] [] [] t7570 = true := by
  decide +kernel
def t7569 : CertTree := (.branch false t20720 [(1,t20721),(3,t20722),(4,t20723),(6,t20724)])
theorem t7569_ok : checkTreeNode 11 72 7 [1,0,2,0,0,6,0,3,5,4] [] [] t7569 = true := by
  dsimp only [t7569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20720_ok,t20721_ok,t20722_ok,t20723_ok,t20724_ok]
  decide +kernel
def t7568 : CertTree := (.branch false t20715 [(1,t20716),(3,t20717),(5,t20718),(6,t20719)])
theorem t7568_ok : checkTreeNode 11 72 7 [1,0,2,0,6,0,0,3,5,4] [] [] t7568 = true := by
  dsimp only [t7568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20715_ok,t20716_ok,t20717_ok,t20718_ok,t20719_ok]
  decide +kernel
def t7567 : CertTree := (.conflictDup 2 4 7 9)
theorem t7567_ok : checkTreeNode 11 72 7 [1,0,2,6,0,0,0,3,5,4] [] [] t7567 = true := by
  decide +kernel
def t7566 : CertTree := (.conflictDup 0 3 8 10)
theorem t7566_ok : checkTreeNode 11 72 7 [1,6,2,0,0,0,0,3,5,4] [] [] t7566 = true := by
  decide +kernel
def t7565 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t7565_ok : checkTreeNode 11 72 7 [1,0,2,0,0,0,0,3,5,4] [6] [] t7565 = true := by
  decide +kernel
def t7564 : CertTree := (.branch false t20710 [(1,t20711),(3,t20712),(4,t20713),(6,t20714)])
theorem t7564_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,3,6,4] [] [] t7564 = true := by
  dsimp only [t7564, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20710_ok,t20711_ok,t20712_ok,t20713_ok,t20714_ok]
  decide +kernel
def t7563 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t7563_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,6,3,0,4] [] [] t7563 = true := by
  decide +kernel
def t7562 : CertTree := (.branch false t20705 [(1,t20706),(3,t20707),(6,t20708),(8,t20709)])
theorem t7562_ok : checkTreeNode 11 72 7 [1,0,2,0,6,5,0,3,0,4] [] [] t7562 = true := by
  dsimp only [t7562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20705_ok,t20706_ok,t20707_ok,t20708_ok,t20709_ok]
  decide +kernel
def t7561 : CertTree := (.branch false t20700 [(1,t20701),(4,t20702),(6,t20703),(8,t20704)])
theorem t7561_ok : checkTreeNode 11 72 7 [1,0,2,6,0,5,0,3,0,4] [] [] t7561 = true := by
  dsimp only [t7561, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20700_ok,t20701_ok,t20702_ok,t20703_ok,t20704_ok]
  decide +kernel
def t7560 : CertTree := (.advance 0 2 t20699)
theorem t7560_ok : checkTreeNode 11 72 7 [1,6,2,0,0,5,0,3,0,4] [] [] t7560 = true := by
  dsimp only [t7560, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20699_ok]
  decide +kernel
def t7559 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t7559_ok : checkTreeNode 11 72 7 [1,0,2,0,0,5,0,3,0,4] [6] [] t7559 = true := by
  decide +kernel
def t7558 : CertTree := (.branch false t20694 [(1,t20695),(3,t20696),(5,t20697),(6,t20698)])
theorem t7558_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,3,6,4] [] [] t7558 = true := by
  dsimp only [t7558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20694_ok,t20695_ok,t20696_ok,t20697_ok,t20698_ok]
  decide +kernel
def t7557 : CertTree := (.branch false t20689 [(1,t20690),(3,t20691),(5,t20692),(8,t20693)])
theorem t7557_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,6,3,0,4] [] [] t7557 = true := by
  dsimp only [t7557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20689_ok,t20690_ok,t20691_ok,t20692_ok,t20693_ok]
  decide +kernel
def t7556 : CertTree := (.branch false t20684 [(1,t20685),(3,t20686),(6,t20687),(8,t20688)])
theorem t7556_ok : checkTreeNode 11 72 7 [1,0,2,0,5,6,0,3,0,4] [] [] t7556 = true := by
  dsimp only [t7556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20684_ok,t20685_ok,t20686_ok,t20687_ok,t20688_ok]
  decide +kernel
def t7555 : CertTree := (.branch false t20679 [(1,t20680),(5,t20681),(6,t20682),(8,t20683)])
theorem t7555_ok : checkTreeNode 11 72 7 [1,0,2,6,5,0,0,3,0,4] [] [] t7555 = true := by
  dsimp only [t7555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20679_ok,t20680_ok,t20681_ok,t20682_ok,t20683_ok]
  decide +kernel
def t7554 : CertTree := (.advance 0 2 t20678)
theorem t7554_ok : checkTreeNode 11 72 7 [1,6,2,0,5,0,0,3,0,4] [] [] t7554 = true := by
  dsimp only [t7554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20678_ok]
  decide +kernel
def t7553 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t7553_ok : checkTreeNode 11 72 7 [1,0,2,0,5,0,0,3,0,4] [6] [] t7553 = true := by
  decide +kernel
def t7552 : CertTree := (.advance 1 3 t20677)
theorem t7552_ok : checkTreeNode 11 72 7 [1,5,2,0,0,0,0,3,0,4] [] [] t7552 = true := by
  dsimp only [t7552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20677_ok]
  decide +kernel
def t2171 : CertTree := (.branch false t7565 [(1,t7566),(3,t7567),(4,t7568),(5,t7569),(6,t7570)])
theorem t2171_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,3,5,4] [] [] t2171 = true := by
  dsimp only [t2171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7565_ok,t7566_ok,t7567_ok,t7568_ok,t7569_ok,t7570_ok]
  decide +kernel
def t2170 : CertTree := (.dual 6 [(1,p 0x15292814939144b1483122082)] [])
theorem t2170_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,5,3,0,4] [] [] t2170 = true := by
  decide +kernel
def t2169 : CertTree := (.branch false t7559 [(1,t7560),(3,t7561),(4,t7562),(6,t7563),(8,t7564)])
theorem t2169_ok : checkTreeNode 11 72 6 [1,0,2,0,0,5,0,3,0,4] [] [] t2169 = true := by
  dsimp only [t2169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7559_ok,t7560_ok,t7561_ok,t7562_ok,t7563_ok,t7564_ok]
  decide +kernel
def t2168 : CertTree := (.branch false t7553 [(1,t7554),(3,t7555),(5,t7556),(6,t7557),(8,t7558)])
theorem t2168_ok : checkTreeNode 11 72 6 [1,0,2,0,5,0,0,3,0,4] [] [] t2168 = true := by
  dsimp only [t2168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7553_ok,t7554_ok,t7555_ok,t7556_ok,t7557_ok,t7558_ok]
  decide +kernel
def t2167 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t2167_ok : checkTreeNode 11 72 6 [1,0,2,5,0,0,0,3,0,4] [] [] t2167 = true := by
  decide +kernel
def t2166 : CertTree := (.advance 0 2 t7552)
theorem t2166_ok : checkTreeNode 11 72 6 [1,5,2,0,0,0,0,3,0,4] [] [] t2166 = true := by
  dsimp only [t2166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7552_ok]
  decide +kernel
def t2165 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t2165_ok : checkTreeNode 11 72 6 [1,0,2,0,0,0,0,3,0,4] [5] [] t2165 = true := by
  decide +kernel
def t433 : CertTree := (.dual 8 [(1,p 0x54a524aa279a58a41842082102),(1,p 0x1529492289e6922106),(2,p 0x294a2279a294a),(1,p 0x5294)] [])
theorem t433_ok : checkTreeNode 11 72 5 [1,4,2,0,0,0,0,0,3,0] [] [] t433 = true := by
  decide +kernel
def t432 : CertTree := (.dual 30 [(1,p 0xa94a49555544f1883162882),(2,p 0xa94a4955513cd1483122082),(2,p 0x2a529254f3cd14840e1882),(1,p 0xa94a48f34b10840a1082),(9,p 0x5294)] [])
theorem t432_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,0,0,3,0] [4] [] t432 = true := by
  decide +kernel
def t431 : CertTree := (.branch false t2165 [(1,t2166),(3,t2167),(4,t2168),(5,t2169),(6,t2170),(8,t2171)])
theorem t431_ok : checkTreeNode 11 72 5 [1,0,2,0,0,0,0,3,0,4] [] [] t431 = true := by
  dsimp only [t431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2165_ok,t2166_ok,t2167_ok,t2168_ok,t2169_ok,t2170_ok,t2171_ok]
  decide +kernel
end Pure11L72
