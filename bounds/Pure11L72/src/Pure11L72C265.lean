import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230237 : CertTree := (.conflictDup 2 4 7 10)
theorem t230237_ok : checkTreeNode 11 72 18 [3,6,1,17,5,8,11,4,12,2] [] [] t230237 = true := by
  decide +kernel
def t230236 : CertTree := (.dual 1 [(1,p 0x2108)] [])
theorem t230236_ok : checkTreeNode 11 72 18 [3,6,1,0,5,8,11,4,12,2] [17] [] t230236 = true := by
  decide +kernel
def t229611 : CertTree := (.conflictDup 2 4 7 10)
theorem t229611_ok : checkTreeNode 11 72 17 [3,6,1,16,5,14,8,4,11,2] [] [] t229611 = true := by
  decide +kernel
def t229610 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t229610_ok : checkTreeNode 11 72 17 [3,6,1,0,5,14,8,4,11,2] [16] [] t229610 = true := by
  decide +kernel
def t229609 : CertTree := (.branch false t230236 [(3,t230237)])
theorem t229609_ok : checkTreeNode 11 72 17 [3,6,1,0,5,8,11,4,12,2] [] [] t229609 = true := by
  dsimp only [t229609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230236_ok,t230237_ok]
  decide +kernel
def t228027 : CertTree := (.branch false t229610 [(3,t229611)])
theorem t228027_ok : checkTreeNode 11 72 16 [3,6,1,0,5,14,8,4,11,2] [] [] t228027 = true := by
  dsimp only [t228027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229610_ok,t229611_ok]
  decide +kernel
def t228026 : CertTree := (.advance 7 9 t229609)
theorem t228026_ok : checkTreeNode 11 72 16 [3,6,1,0,5,8,11,4,12,2] [] [] t228026 = true := by
  dsimp only [t228026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229609_ok]
  decide +kernel
def t224931 : CertTree := (.advance 7 9 t228027)
theorem t224931_ok : checkTreeNode 11 72 15 [3,6,1,0,5,14,8,4,11,2] [] [] t224931 = true := by
  dsimp only [t224931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228027_ok]
  decide +kernel
def t224930 : CertTree := (.conflictDup 2 4 7 9)
theorem t224930_ok : checkTreeNode 11 72 15 [3,6,1,14,5,0,8,4,11,2] [] [] t224930 = true := by
  decide +kernel
def t224929 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t224929_ok : checkTreeNode 11 72 15 [3,6,1,0,5,0,8,4,11,2] [14] [] t224929 = true := by
  decide +kernel
def t224928 : CertTree := (.advance 6 8 t228026)
theorem t224928_ok : checkTreeNode 11 72 15 [3,6,1,0,5,8,11,4,12,2] [] [] t224928 = true := by
  dsimp only [t224928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228026_ok]
  decide +kernel
def t218049 : CertTree := (.conflictDup 5 7 7 10)
theorem t218049_ok : checkTreeNode 11 72 14 [3,7,1,0,6,13,5,4,12,2] [] [] t218049 = true := by
  decide +kernel
def t218048 : CertTree := (.conflictDup 2 4 8 10)
theorem t218048_ok : checkTreeNode 11 72 14 [3,7,1,13,6,0,5,4,12,2] [] [] t218048 = true := by
  decide +kernel
def t218047 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t218047_ok : checkTreeNode 11 72 14 [3,7,1,0,6,0,5,4,12,2] [13] [] t218047 = true := by
  decide +kernel
def t218046 : CertTree := (.conflictDup 5 7 7 9)
theorem t218046_ok : checkTreeNode 11 72 14 [3,7,1,0,6,12,5,4,13,2] [] [] t218046 = true := by
  decide +kernel
def t218045 : CertTree := (.conflictDup 1 4 5 8)
theorem t218045_ok : checkTreeNode 11 72 14 [3,7,1,13,6,12,5,4,0,2] [] [] t218045 = true := by
  decide +kernel
def t218044 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t218044_ok : checkTreeNode 11 72 14 [3,7,1,0,6,12,5,4,0,2] [13] [] t218044 = true := by
  decide +kernel
def t218043 : CertTree := (.branch false t224929 [(3,t224930),(5,t224931)])
theorem t218043_ok : checkTreeNode 11 72 14 [3,6,1,0,5,0,8,4,11,2] [] [] t218043 = true := by
  dsimp only [t218043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224929_ok,t224930_ok,t224931_ok]
  decide +kernel
def t218042 : CertTree := (.conflictDup 5 7 7 10)
theorem t218042_ok : checkTreeNode 11 72 14 [3,6,1,0,5,11,8,4,13,2] [] [] t218042 = true := by
  decide +kernel
def t218041 : CertTree := (.conflictDup 0 4 5 8)
theorem t218041_ok : checkTreeNode 11 72 14 [3,6,1,13,5,11,8,4,0,2] [] [] t218041 = true := by
  decide +kernel
def t218040 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t218040_ok : checkTreeNode 11 72 14 [3,6,1,0,5,11,8,4,0,2] [13] [] t218040 = true := by
  decide +kernel
def t218039 : CertTree := (.advance 8 10 t224928)
theorem t218039_ok : checkTreeNode 11 72 14 [3,6,1,0,5,8,11,4,12,2] [] [] t218039 = true := by
  dsimp only [t218039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224928_ok]
  decide +kernel
def t218038 : CertTree := (.conflictDup 2 4 8 10)
theorem t218038_ok : checkTreeNode 11 72 14 [3,5,1,13,7,10,11,4,12,2] [] [] t218038 = true := by
  decide +kernel
def t218037 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t218037_ok : checkTreeNode 11 72 14 [3,5,1,0,7,10,11,4,12,2] [13] [] t218037 = true := by
  decide +kernel
def t203690 : CertTree := (.branch false t218047 [(3,t218048),(5,t218049)])
theorem t203690_ok : checkTreeNode 11 72 13 [3,7,1,0,6,0,5,4,12,2] [] [] t203690 = true := by
  dsimp only [t203690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218047_ok,t218048_ok,t218049_ok]
  decide +kernel
def t203689 : CertTree := (.branch false t218044 [(3,t218045),(8,t218046)])
theorem t203689_ok : checkTreeNode 11 72 13 [3,7,1,0,6,12,5,4,0,2] [] [] t203689 = true := by
  dsimp only [t203689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218044_ok,t218045_ok,t218046_ok]
  decide +kernel
def t203688 : CertTree := (.dual 7 [(1,p 0x54a4a0524e4483143188)] [])
theorem t203688_ok : checkTreeNode 11 72 13 [3,7,1,12,6,0,5,4,0,2] [] [] t203688 = true := by
  decide +kernel
def t203687 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t203687_ok : checkTreeNode 11 72 13 [3,7,1,0,6,0,5,4,0,2] [12] [] t203687 = true := by
  decide +kernel
def t203686 : CertTree := (.conflictDup 5 7 7 9)
theorem t203686_ok : checkTreeNode 11 72 13 [3,6,1,0,8,5,11,4,12,2] [] [] t203686 = true := by
  decide +kernel
def t203685 : CertTree := (.conflictDup 3 5 5 8)
theorem t203685_ok : checkTreeNode 11 72 13 [3,6,1,12,8,5,11,4,0,2] [] [] t203685 = true := by
  decide +kernel
def t203684 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203684_ok : checkTreeNode 11 72 13 [3,6,1,0,8,5,11,4,0,2] [12] [] t203684 = true := by
  decide +kernel
def t203683 : CertTree := (.advance 8 10 t218043)
theorem t203683_ok : checkTreeNode 11 72 13 [3,6,1,0,5,0,8,4,11,2] [] [] t203683 = true := by
  dsimp only [t203683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218043_ok]
  decide +kernel
def t203682 : CertTree := (.branch false t218040 [(3,t218041),(8,t218042)])
theorem t203682_ok : checkTreeNode 11 72 13 [3,6,1,0,5,11,8,4,0,2] [] [] t203682 = true := by
  dsimp only [t203682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218040_ok,t218041_ok,t218042_ok]
  decide +kernel
def t203681 : CertTree := (.advance 4 6 t218039)
theorem t203681_ok : checkTreeNode 11 72 13 [3,6,1,0,5,8,11,4,12,2] [] [] t203681 = true := by
  dsimp only [t203681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218039_ok]
  decide +kernel
def t203680 : CertTree := (.conflictDup 1 4 5 7)
theorem t203680_ok : checkTreeNode 11 72 13 [3,6,1,12,5,8,11,4,0,2] [] [] t203680 = true := by
  decide +kernel
def t203679 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203679_ok : checkTreeNode 11 72 13 [3,6,1,0,5,8,11,4,0,2] [12] [] t203679 = true := by
  decide +kernel
def t203678 : CertTree := (.conflictDup 6 8 8 10)
theorem t203678_ok : checkTreeNode 11 72 13 [3,5,1,0,11,7,10,4,12,2] [] [] t203678 = true := by
  decide +kernel
def t203677 : CertTree := (.conflictDup 0 4 5 8)
theorem t203677_ok : checkTreeNode 11 72 13 [3,5,1,12,11,7,10,4,0,2] [] [] t203677 = true := by
  decide +kernel
def t203676 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203676_ok : checkTreeNode 11 72 13 [3,5,1,0,11,7,10,4,0,2] [12] [] t203676 = true := by
  decide +kernel
def t203675 : CertTree := (.conflictDup 5 7 7 10)
theorem t203675_ok : checkTreeNode 11 72 13 [3,5,1,0,10,7,11,4,12,2] [] [] t203675 = true := by
  decide +kernel
def t203674 : CertTree := (.conflictDup 3 5 5 8)
theorem t203674_ok : checkTreeNode 11 72 13 [3,5,1,12,10,7,11,4,0,2] [] [] t203674 = true := by
  decide +kernel
def t203673 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203673_ok : checkTreeNode 11 72 13 [3,5,1,0,10,7,11,4,0,2] [12] [] t203673 = true := by
  decide +kernel
def t203672 : CertTree := (.conflictDup 6 8 8 10)
theorem t203672_ok : checkTreeNode 11 72 13 [3,5,1,0,7,11,10,4,12,2] [] [] t203672 = true := by
  decide +kernel
def t203671 : CertTree := (.conflictDup 1 5 5 8)
theorem t203671_ok : checkTreeNode 11 72 13 [3,5,1,12,7,11,10,4,0,2] [] [] t203671 = true := by
  decide +kernel
def t203670 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203670_ok : checkTreeNode 11 72 13 [3,5,1,0,7,11,10,4,0,2] [12] [] t203670 = true := by
  decide +kernel
def t203669 : CertTree := (.branch false t218037 [(3,t218038)])
theorem t203669_ok : checkTreeNode 11 72 13 [3,5,1,0,7,10,11,4,12,2] [] [] t203669 = true := by
  dsimp only [t203669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218037_ok,t218038_ok]
  decide +kernel
def t203668 : CertTree := (.conflictDup 1 5 5 8)
theorem t203668_ok : checkTreeNode 11 72 13 [3,5,1,12,7,10,11,4,0,2] [] [] t203668 = true := by
  decide +kernel
def t203667 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203667_ok : checkTreeNode 11 72 13 [3,5,1,0,7,10,11,4,0,2] [12] [] t203667 = true := by
  decide +kernel
def t177751 : CertTree := (.branch false t203687 [(3,t203688),(5,t203689),(8,t203690)])
theorem t177751_ok : checkTreeNode 11 72 12 [3,7,1,0,6,0,5,4,0,2] [] [] t177751 = true := by
  dsimp only [t177751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203687_ok,t203688_ok,t203689_ok,t203690_ok]
  decide +kernel
def t177750 : CertTree := (.conflictDup 4 6 8 10)
theorem t177750_ok : checkTreeNode 11 72 12 [3,6,1,0,8,5,0,4,11,2] [] [] t177750 = true := by
  decide +kernel
def t177749 : CertTree := (.branch false t203684 [(3,t203685),(8,t203686)])
theorem t177749_ok : checkTreeNode 11 72 12 [3,6,1,0,8,5,11,4,0,2] [] [] t177749 = true := by
  dsimp only [t177749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203684_ok,t203685_ok,t203686_ok]
  decide +kernel
def t177748 : CertTree := (.dual 5 [(1,p 0x2a525044839839ca)] [])
theorem t177748_ok : checkTreeNode 11 72 12 [3,6,1,11,8,5,0,4,0,2] [] [] t177748 = true := by
  decide +kernel
def t177747 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177747_ok : checkTreeNode 11 72 12 [3,6,1,0,8,5,0,4,0,2] [11] [] t177747 = true := by
  decide +kernel
def t177746 : CertTree := (.advance 6 8 t203683)
theorem t177746_ok : checkTreeNode 11 72 12 [3,6,1,0,5,0,8,4,11,2] [] [] t177746 = true := by
  dsimp only [t177746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203683_ok]
  decide +kernel
def t177745 : CertTree := (.advance 6 8 t203682)
theorem t177745_ok : checkTreeNode 11 72 12 [3,6,1,0,5,11,8,4,0,2] [] [] t177745 = true := by
  dsimp only [t177745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203682_ok]
  decide +kernel
def t177744 : CertTree := (.conflictDup 2 4 6 8)
theorem t177744_ok : checkTreeNode 11 72 12 [3,6,1,11,5,0,8,4,0,2] [] [] t177744 = true := by
  decide +kernel
def t177743 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177743_ok : checkTreeNode 11 72 12 [3,6,1,0,5,0,8,4,0,2] [11] [] t177743 = true := by
  decide +kernel
def t177742 : CertTree := (.conflictDup 4 6 8 10)
theorem t177742_ok : checkTreeNode 11 72 12 [3,6,1,0,5,8,0,4,11,2] [] [] t177742 = true := by
  decide +kernel
def t177741 : CertTree := (.branch false t203679 [(3,t203680),(8,t203681)])
theorem t177741_ok : checkTreeNode 11 72 12 [3,6,1,0,5,8,11,4,0,2] [] [] t177741 = true := by
  dsimp only [t177741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203679_ok,t203680_ok,t203681_ok]
  decide +kernel
def t177740 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t177740_ok : checkTreeNode 11 72 12 [3,6,1,11,5,8,0,4,0,2] [] [] t177740 = true := by
  decide +kernel
def t177739 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177739_ok : checkTreeNode 11 72 12 [3,6,1,0,5,8,0,4,0,2] [11] [] t177739 = true := by
  decide +kernel
def t177738 : CertTree := (.conflictDup 5 7 7 10)
theorem t177738_ok : checkTreeNode 11 72 12 [3,5,1,0,0,7,10,4,11,2] [] [] t177738 = true := by
  decide +kernel
def t177737 : CertTree := (.branch false t203676 [(3,t203677),(8,t203678)])
theorem t177737_ok : checkTreeNode 11 72 12 [3,5,1,0,11,7,10,4,0,2] [] [] t177737 = true := by
  dsimp only [t177737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203676_ok,t203677_ok,t203678_ok]
  decide +kernel
def t177736 : CertTree := (.conflictDup 1 4 5 7)
theorem t177736_ok : checkTreeNode 11 72 12 [3,5,1,11,0,7,10,4,0,2] [] [] t177736 = true := by
  decide +kernel
def t177735 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t177735_ok : checkTreeNode 11 72 12 [3,5,1,0,0,7,10,4,0,2] [11] [] t177735 = true := by
  decide +kernel
def t177734 : CertTree := (.conflictDup 4 6 7 10)
theorem t177734_ok : checkTreeNode 11 72 12 [3,5,1,0,10,7,0,4,11,2] [] [] t177734 = true := by
  decide +kernel
def t177733 : CertTree := (.branch false t203673 [(3,t203674),(8,t203675)])
theorem t177733_ok : checkTreeNode 11 72 12 [3,5,1,0,10,7,11,4,0,2] [] [] t177733 = true := by
  dsimp only [t177733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203673_ok,t203674_ok,t203675_ok]
  decide +kernel
def t177732 : CertTree := (.conflictDup 1 4 4 6)
theorem t177732_ok : checkTreeNode 11 72 12 [3,5,1,11,10,7,0,4,0,2] [] [] t177732 = true := by
  decide +kernel
def t177731 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177731_ok : checkTreeNode 11 72 12 [3,5,1,0,10,7,0,4,0,2] [11] [] t177731 = true := by
  decide +kernel
def t177730 : CertTree := (.dual 2 [(1,p 0x18c6122106)] [])
theorem t177730_ok : checkTreeNode 11 72 12 [3,5,1,0,7,0,10,4,11,2] [] [] t177730 = true := by
  decide +kernel
def t177729 : CertTree := (.branch false t203670 [(3,t203671),(8,t203672)])
theorem t177729_ok : checkTreeNode 11 72 12 [3,5,1,0,7,11,10,4,0,2] [] [] t177729 = true := by
  dsimp only [t177729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203670_ok,t203671_ok,t203672_ok]
  decide +kernel
def t177728 : CertTree := (.dual 10002 [(1667,p 0x2a5250292722318a),(3333,p 0x318c)] [])
theorem t177728_ok : checkTreeNode 11 72 12 [3,5,1,11,7,0,10,4,0,2] [] [] t177728 = true := by
  decide +kernel
def t177727 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177727_ok : checkTreeNode 11 72 12 [3,5,1,0,7,0,10,4,0,2] [11] [] t177727 = true := by
  decide +kernel
def t177726 : CertTree := (.conflictDup 4 6 7 10)
theorem t177726_ok : checkTreeNode 11 72 12 [3,5,1,0,7,10,0,4,11,2] [] [] t177726 = true := by
  decide +kernel
def t177725 : CertTree := (.branch false t203667 [(3,t203668),(8,t203669)])
theorem t177725_ok : checkTreeNode 11 72 12 [3,5,1,0,7,10,11,4,0,2] [] [] t177725 = true := by
  dsimp only [t177725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203667_ok,t203668_ok,t203669_ok]
  decide +kernel
def t177724 : CertTree := (.conflictDup 1 4 4 6)
theorem t177724_ok : checkTreeNode 11 72 12 [3,5,1,11,7,10,0,4,0,2] [] [] t177724 = true := by
  decide +kernel
def t177723 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t177723_ok : checkTreeNode 11 72 12 [3,5,1,0,7,10,0,4,0,2] [11] [] t177723 = true := by
  decide +kernel
def t143618 : CertTree := (.conflictDup 4 6 6 8)
theorem t143618_ok : checkTreeNode 11 72 11 [3,0,1,0,8,6,10,4,5,2] [] [] t143618 = true := by
  decide +kernel
def t143617 : CertTree := (.conflictDup 2 4 7 10)
theorem t143617_ok : checkTreeNode 11 72 11 [3,0,1,10,8,6,0,4,5,2] [] [] t143617 = true := by
  decide +kernel
def t143616 : CertTree := (.conflictDup 1 3 7 10)
theorem t143616_ok : checkTreeNode 11 72 11 [3,10,1,0,8,6,0,4,5,2] [] [] t143616 = true := by
  decide +kernel
def t143615 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143615_ok : checkTreeNode 11 72 11 [3,0,1,0,8,6,0,4,5,2] [10] [] t143615 = true := by
  decide +kernel
def t143614 : CertTree := (.conflictDup 4 6 6 8)
theorem t143614_ok : checkTreeNode 11 72 11 [3,0,1,0,6,8,10,4,5,2] [] [] t143614 = true := by
  decide +kernel
def t143613 : CertTree := (.conflictDup 2 4 7 10)
theorem t143613_ok : checkTreeNode 11 72 11 [3,0,1,10,6,8,0,4,5,2] [] [] t143613 = true := by
  decide +kernel
def t143612 : CertTree := (.conflictDup 1 3 7 10)
theorem t143612_ok : checkTreeNode 11 72 11 [3,10,1,0,6,8,0,4,5,2] [] [] t143612 = true := by
  decide +kernel
def t143611 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143611_ok : checkTreeNode 11 72 11 [3,0,1,0,6,8,0,4,5,2] [10] [] t143611 = true := by
  decide +kernel
def t143610 : CertTree := (.advance 0 3 t177751)
theorem t143610_ok : checkTreeNode 11 72 11 [3,7,1,0,6,0,5,4,0,2] [] [] t143610 = true := by
  dsimp only [t143610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177751_ok]
  decide +kernel
def t143609 : CertTree := (.branch false t177747 [(3,t177748),(6,t177749),(8,t177750)])
theorem t143609_ok : checkTreeNode 11 72 11 [3,6,1,0,8,5,0,4,0,2] [] [] t143609 = true := by
  dsimp only [t143609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177747_ok,t177748_ok,t177749_ok,t177750_ok]
  decide +kernel
def t143608 : CertTree := (.branch false t177743 [(3,t177744),(5,t177745),(8,t177746)])
theorem t143608_ok : checkTreeNode 11 72 11 [3,6,1,0,5,0,8,4,0,2] [] [] t143608 = true := by
  dsimp only [t143608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177743_ok,t177744_ok,t177745_ok,t177746_ok]
  decide +kernel
def t143607 : CertTree := (.branch false t177739 [(3,t177740),(6,t177741),(8,t177742)])
theorem t143607_ok : checkTreeNode 11 72 11 [3,6,1,0,5,8,0,4,0,2] [] [] t143607 = true := by
  dsimp only [t143607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177739_ok,t177740_ok,t177741_ok,t177742_ok]
  decide +kernel
def t143606 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t143606_ok : checkTreeNode 11 72 11 [3,5,1,0,0,7,0,4,10,2] [] [] t143606 = true := by
  decide +kernel
def t143605 : CertTree := (.branch false t177735 [(3,t177736),(4,t177737),(8,t177738)])
theorem t143605_ok : checkTreeNode 11 72 11 [3,5,1,0,0,7,10,4,0,2] [] [] t143605 = true := by
  dsimp only [t143605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177735_ok,t177736_ok,t177737_ok,t177738_ok]
  decide +kernel
def t143604 : CertTree := (.branch false t177731 [(3,t177732),(6,t177733),(8,t177734)])
theorem t143604_ok : checkTreeNode 11 72 11 [3,5,1,0,10,7,0,4,0,2] [] [] t143604 = true := by
  dsimp only [t143604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177731_ok,t177732_ok,t177733_ok,t177734_ok]
  decide +kernel
def t143603 : CertTree := (.dual 10000 [(769,p 0x2a525044839878c520628c2944),(385,p 0xa94941120e61a2948),(961,p 0x2a5250448398314a),(385,p 0x2a52503c7398314a)] [])
theorem t143603_ok : checkTreeNode 11 72 11 [3,5,1,10,0,7,0,4,0,2] [] [] t143603 = true := by
  decide +kernel
def t143602 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t143602_ok : checkTreeNode 11 72 11 [3,5,1,0,0,7,0,4,0,2] [10] [] t143602 = true := by
  decide +kernel
def t143601 : CertTree := (.dual 2 [(1,p 0x1118c6122106)] [])
theorem t143601_ok : checkTreeNode 11 72 11 [3,5,1,0,7,0,0,4,10,2] [] [] t143601 = true := by
  decide +kernel
def t143600 : CertTree := (.branch false t177727 [(3,t177728),(5,t177729),(8,t177730)])
theorem t143600_ok : checkTreeNode 11 72 11 [3,5,1,0,7,0,10,4,0,2] [] [] t143600 = true := by
  dsimp only [t143600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177727_ok,t177728_ok,t177729_ok,t177730_ok]
  decide +kernel
def t143599 : CertTree := (.branch false t177723 [(3,t177724),(6,t177725),(8,t177726)])
theorem t143599_ok : checkTreeNode 11 72 11 [3,5,1,0,7,10,0,4,0,2] [] [] t143599 = true := by
  dsimp only [t143599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177723_ok,t177724_ok,t177725_ok,t177726_ok]
  decide +kernel
def t143598 : CertTree := (.dual 10001 [(833,p 0x1529282a98c62863103186),(834,p 0xa9494134463143188)] [])
theorem t143598_ok : checkTreeNode 11 72 11 [3,5,1,10,7,0,0,4,0,2] [] [] t143598 = true := by
  decide +kernel
def t143597 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t143597_ok : checkTreeNode 11 72 11 [3,5,1,0,7,0,0,4,0,2] [10] [] t143597 = true := by
  decide +kernel
def t104221 : CertTree := (.branch false t143615 [(1,t143616),(3,t143617),(6,t143618)])
theorem t104221_ok : checkTreeNode 11 72 10 [3,0,1,0,8,6,0,4,5,2] [] [] t104221 = true := by
  dsimp only [t104221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143615_ok,t143616_ok,t143617_ok,t143618_ok]
  decide +kernel
def t104220 : CertTree := (.branch false t143611 [(1,t143612),(3,t143613),(6,t143614)])
theorem t104220_ok : checkTreeNode 11 72 10 [3,0,1,0,6,8,0,4,5,2] [] [] t104220 = true := by
  dsimp only [t104220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143611_ok,t143612_ok,t143613_ok,t143614_ok]
  decide +kernel
def t104219 : CertTree := (.advance 0 2 t143610)
theorem t104219_ok : checkTreeNode 11 72 10 [3,7,1,0,6,0,5,4,0,2] [] [] t104219 = true := by
  dsimp only [t104219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143610_ok]
  decide +kernel
def t104218 : CertTree := (.advance 0 3 t143609)
theorem t104218_ok : checkTreeNode 11 72 10 [3,6,1,0,8,5,0,4,0,2] [] [] t104218 = true := by
  dsimp only [t104218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143609_ok]
  decide +kernel
def t104217 : CertTree := (.advance 0 3 t143608)
theorem t104217_ok : checkTreeNode 11 72 10 [3,6,1,0,5,0,8,4,0,2] [] [] t104217 = true := by
  dsimp only [t104217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143608_ok]
  decide +kernel
def t104216 : CertTree := (.advance 0 3 t143607)
theorem t104216_ok : checkTreeNode 11 72 10 [3,6,1,0,5,8,0,4,0,2] [] [] t104216 = true := by
  dsimp only [t104216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143607_ok]
  decide +kernel
def t104215 : CertTree := (.branch false t143602 [(3,t143603),(4,t143604),(6,t143605),(8,t143606)])
theorem t104215_ok : checkTreeNode 11 72 10 [3,5,1,0,0,7,0,4,0,2] [] [] t104215 = true := by
  dsimp only [t104215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143602_ok,t143603_ok,t143604_ok,t143605_ok,t143606_ok]
  decide +kernel
def t104214 : CertTree := (.branch false t143597 [(3,t143598),(5,t143599),(6,t143600),(8,t143601)])
theorem t104214_ok : checkTreeNode 11 72 10 [3,5,1,0,7,0,0,4,0,2] [] [] t104214 = true := by
  dsimp only [t104214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143597_ok,t143598_ok,t143599_ok,t143600_ok,t143601_ok]
  decide +kernel
def t65225 : CertTree := (.dual 9999 [(278,p 0x44d1483122082),(833,p 0x3cd1483122082),(278,p 0x3cb14830e1882),(555,p 0x3c910830e1882)] [])
theorem t65225_ok : checkTreeNode 11 72 9 [3,0,1,0,0,6,8,4,5,2] [] [] t65225 = true := by
  decide +kernel
def t65224 : CertTree := (.advance 7 9 t104221)
theorem t65224_ok : checkTreeNode 11 72 9 [3,0,1,0,8,6,0,4,5,2] [] [] t65224 = true := by
  dsimp only [t65224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104221_ok]
  decide +kernel
def t65223 : CertTree := (.conflictDup 2 4 7 9)
theorem t65223_ok : checkTreeNode 11 72 9 [3,0,1,8,0,6,0,4,5,2] [] [] t65223 = true := by
  decide +kernel
def t65222 : CertTree := (.conflictDup 0 2 7 10)
theorem t65222_ok : checkTreeNode 11 72 9 [3,8,1,0,0,6,0,4,5,2] [] [] t65222 = true := by
  decide +kernel
def t65221 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t65221_ok : checkTreeNode 11 72 9 [3,0,1,0,0,6,0,4,5,2] [8] [] t65221 = true := by
  decide +kernel
def t65220 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65220_ok : checkTreeNode 11 72 9 [3,0,1,0,6,0,8,4,5,2] [] [] t65220 = true := by
  decide +kernel
def t65219 : CertTree := (.advance 7 9 t104220)
theorem t65219_ok : checkTreeNode 11 72 9 [3,0,1,0,6,8,0,4,5,2] [] [] t65219 = true := by
  dsimp only [t65219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104220_ok]
  decide +kernel
def t65218 : CertTree := (.conflictDup 2 4 7 9)
theorem t65218_ok : checkTreeNode 11 72 9 [3,0,1,8,6,0,0,4,5,2] [] [] t65218 = true := by
  decide +kernel
def t65217 : CertTree := (.conflictDup 0 2 7 10)
theorem t65217_ok : checkTreeNode 11 72 9 [3,8,1,0,6,0,0,4,5,2] [] [] t65217 = true := by
  decide +kernel
def t65216 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65216_ok : checkTreeNode 11 72 9 [3,0,1,0,6,0,0,4,5,2] [8] [] t65216 = true := by
  decide +kernel
def t65215 : CertTree := (.advance 6 8 t104219)
theorem t65215_ok : checkTreeNode 11 72 9 [3,7,1,0,6,0,5,4,0,2] [] [] t65215 = true := by
  dsimp only [t65215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104219_ok]
  decide +kernel
def t65214 : CertTree := (.conflictDup 0 3 8 10)
theorem t65214_ok : checkTreeNode 11 72 9 [3,6,1,0,0,5,0,4,8,2] [] [] t65214 = true := by
  decide +kernel
def t65213 : CertTree := (.dual 2 [(1,p 0xa4a46922106)] [])
theorem t65213_ok : checkTreeNode 11 72 9 [3,6,1,0,0,5,8,4,0,2] [] [] t65213 = true := by
  decide +kernel
def t65212 : CertTree := (.advance 0 2 t104218)
theorem t65212_ok : checkTreeNode 11 72 9 [3,6,1,0,8,5,0,4,0,2] [] [] t65212 = true := by
  dsimp only [t65212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104218_ok]
  decide +kernel
def t65211 : CertTree := (.conflictDup 0 2 2 4)
theorem t65211_ok : checkTreeNode 11 72 9 [3,6,1,8,0,5,0,4,0,2] [] [] t65211 = true := by
  decide +kernel
def t65210 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t65210_ok : checkTreeNode 11 72 9 [3,6,1,0,0,5,0,4,0,2] [8] [] t65210 = true := by
  decide +kernel
def t65209 : CertTree := (.conflictDup 0 3 8 10)
theorem t65209_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,0,4,8,2] [] [] t65209 = true := by
  decide +kernel
def t65208 : CertTree := (.advance 0 2 t104217)
theorem t65208_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,8,4,0,2] [] [] t65208 = true := by
  dsimp only [t65208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104217_ok]
  decide +kernel
def t65207 : CertTree := (.advance 0 2 t104216)
theorem t65207_ok : checkTreeNode 11 72 9 [3,6,1,0,5,8,0,4,0,2] [] [] t65207 = true := by
  dsimp only [t65207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104216_ok]
  decide +kernel
def t65206 : CertTree := (.conflictDup 0 2 2 4)
theorem t65206_ok : checkTreeNode 11 72 9 [3,6,1,8,5,0,0,4,0,2] [] [] t65206 = true := by
  decide +kernel
def t65205 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65205_ok : checkTreeNode 11 72 9 [3,6,1,0,5,0,0,4,0,2] [8] [] t65205 = true := by
  decide +kernel
def t65204 : CertTree := (.advance 0 3 t104215)
theorem t65204_ok : checkTreeNode 11 72 9 [3,5,1,0,0,7,0,4,0,2] [] [] t65204 = true := by
  dsimp only [t65204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104215_ok]
  decide +kernel
def t65203 : CertTree := (.advance 0 3 t104214)
theorem t65203_ok : checkTreeNode 11 72 9 [3,5,1,0,7,0,0,4,0,2] [] [] t65203 = true := by
  dsimp only [t65203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104214_ok]
  decide +kernel
def t34285 : CertTree := (.branch false t65221 [(1,t65222),(3,t65223),(4,t65224),(6,t65225)])
theorem t34285_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,0,4,5,2] [] [] t34285 = true := by
  dsimp only [t34285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65221_ok,t65222_ok,t65223_ok,t65224_ok,t65225_ok]
  decide +kernel
def t34284 : CertTree := (.branch false t65216 [(1,t65217),(3,t65218),(5,t65219),(6,t65220)])
theorem t34284_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,0,4,5,2] [] [] t34284 = true := by
  dsimp only [t34284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65216_ok,t65217_ok,t65218_ok,t65219_ok,t65220_ok]
  decide +kernel
def t34283 : CertTree := (.conflictDup 6 8 8 10)
theorem t34283_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,5,4,7,2] [] [] t34283 = true := by
  decide +kernel
def t34282 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34282_ok : checkTreeNode 11 72 8 [3,0,1,0,7,6,5,4,0,2] [] [] t34282 = true := by
  decide +kernel
def t34281 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t34281_ok : checkTreeNode 11 72 8 [3,0,1,7,0,6,5,4,0,2] [] [] t34281 = true := by
  decide +kernel
def t34280 : CertTree := (.conflictDup 0 3 5 7)
theorem t34280_ok : checkTreeNode 11 72 8 [3,7,1,0,0,6,5,4,0,2] [] [] t34280 = true := by
  decide +kernel
def t34279 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t34279_ok : checkTreeNode 11 72 8 [3,0,1,0,0,6,5,4,0,2] [7] [] t34279 = true := by
  decide +kernel
def t34278 : CertTree := (.conflictDup 6 8 8 10)
theorem t34278_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,5,4,7,2] [] [] t34278 = true := by
  decide +kernel
def t34277 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34277_ok : checkTreeNode 11 72 8 [3,0,1,0,6,7,5,4,0,2] [] [] t34277 = true := by
  decide +kernel
def t34276 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t34276_ok : checkTreeNode 11 72 8 [3,0,1,7,6,0,5,4,0,2] [] [] t34276 = true := by
  decide +kernel
def t34275 : CertTree := (.advance 1 3 t65215)
theorem t34275_ok : checkTreeNode 11 72 8 [3,7,1,0,6,0,5,4,0,2] [] [] t34275 = true := by
  dsimp only [t34275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65215_ok]
  decide +kernel
def t34274 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t34274_ok : checkTreeNode 11 72 8 [3,0,1,0,6,0,5,4,0,2] [7] [] t34274 = true := by
  decide +kernel
def t34273 : CertTree := (.conflictDup 5 7 7 10)
theorem t34273_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,7,4,6,2] [] [] t34273 = true := by
  decide +kernel
def t34272 : CertTree := (.conflictDup 4 6 7 10)
theorem t34272_ok : checkTreeNode 11 72 8 [3,0,1,0,7,5,0,4,6,2] [] [] t34272 = true := by
  decide +kernel
def t34271 : CertTree := (.conflictDup 2 4 8 10)
theorem t34271_ok : checkTreeNode 11 72 8 [3,0,1,7,0,5,0,4,6,2] [] [] t34271 = true := by
  decide +kernel
def t34270 : CertTree := (.conflictDup 1 3 8 10)
theorem t34270_ok : checkTreeNode 11 72 8 [3,7,1,0,0,5,0,4,6,2] [] [] t34270 = true := by
  decide +kernel
def t34269 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t34269_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,0,4,6,2] [7] [] t34269 = true := by
  decide +kernel
def t34268 : CertTree := (.conflictDup 5 7 7 9)
theorem t34268_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,6,4,7,2] [] [] t34268 = true := by
  decide +kernel
def t34267 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t34267_ok : checkTreeNode 11 72 8 [3,0,1,0,7,5,6,4,0,2] [] [] t34267 = true := by
  decide +kernel
def t34266 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e292622314818a3122082),(500,p 0x54a4a0524e252622314818a3122082),(334,p 0x54a4a0524e25261e314818a3122082),(500,p 0x2a4a5018a5122082)] [])
theorem t34266_ok : checkTreeNode 11 72 8 [3,0,1,7,0,5,6,4,0,2] [] [] t34266 = true := by
  decide +kernel
def t34265 : CertTree := (.conflictDup 0 2 6 8)
theorem t34265_ok : checkTreeNode 11 72 8 [3,7,1,0,0,5,6,4,0,2] [] [] t34265 = true := by
  decide +kernel
def t34264 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t34264_ok : checkTreeNode 11 72 8 [3,0,1,0,0,5,6,4,0,2] [7] [] t34264 = true := by
  decide +kernel
def t34263 : CertTree := (.conflictDup 4 6 7 9)
theorem t34263_ok : checkTreeNode 11 72 8 [3,0,1,0,6,5,0,4,7,2] [] [] t34263 = true := by
  decide +kernel
def t34262 : CertTree := (.conflictDup 4 6 6 8)
theorem t34262_ok : checkTreeNode 11 72 8 [3,0,1,0,6,5,7,4,0,2] [] [] t34262 = true := by
  decide +kernel
def t34261 : CertTree := (.dual 16 [(2,p 0x1529282a41cc1ce5122082),(1,p 0xa94940f1ce60e1882)] [])
theorem t34261_ok : checkTreeNode 11 72 8 [3,0,1,7,6,5,0,4,0,2] [] [] t34261 = true := by
  decide +kernel
def t34260 : CertTree := (.conflictDup 0 3 4 6)
theorem t34260_ok : checkTreeNode 11 72 8 [3,7,1,0,6,5,0,4,0,2] [] [] t34260 = true := by
  decide +kernel
def t34259 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34259_ok : checkTreeNode 11 72 8 [3,0,1,0,6,5,0,4,0,2] [7] [] t34259 = true := by
  decide +kernel
def t34258 : CertTree := (.branch false t65210 [(3,t65211),(4,t65212),(6,t65213),(8,t65214)])
theorem t34258_ok : checkTreeNode 11 72 8 [3,6,1,0,0,5,0,4,0,2] [] [] t34258 = true := by
  dsimp only [t34258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65210_ok,t65211_ok,t65212_ok,t65213_ok,t65214_ok]
  decide +kernel
def t34257 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34257_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,7,4,6,2] [] [] t34257 = true := by
  decide +kernel
def t34256 : CertTree := (.conflictDup 4 6 7 10)
theorem t34256_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,0,4,6,2] [] [] t34256 = true := by
  decide +kernel
def t34255 : CertTree := (.conflictDup 2 4 8 10)
theorem t34255_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,0,4,6,2] [] [] t34255 = true := by
  decide +kernel
def t34254 : CertTree := (.conflictDup 1 3 8 10)
theorem t34254_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,0,4,6,2] [] [] t34254 = true := by
  decide +kernel
def t34253 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34253_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,0,4,6,2] [7] [] t34253 = true := by
  decide +kernel
def t34252 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34252_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,6,4,7,2] [] [] t34252 = true := by
  decide +kernel
def t34251 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t34251_ok : checkTreeNode 11 72 8 [3,0,1,0,5,7,6,4,0,2] [] [] t34251 = true := by
  decide +kernel
def t34250 : CertTree := (.dual 6 [(1,p 0x2a5250292722398a18c4122082)] [])
theorem t34250_ok : checkTreeNode 11 72 8 [3,0,1,7,5,0,6,4,0,2] [] [] t34250 = true := by
  decide +kernel
def t34249 : CertTree := (.conflictDup 0 2 6 8)
theorem t34249_ok : checkTreeNode 11 72 8 [3,7,1,0,5,0,6,4,0,2] [] [] t34249 = true := by
  decide +kernel
def t34248 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t34248_ok : checkTreeNode 11 72 8 [3,0,1,0,5,0,6,4,0,2] [7] [] t34248 = true := by
  decide +kernel
def t34247 : CertTree := (.conflictDup 4 6 7 9)
theorem t34247_ok : checkTreeNode 11 72 8 [3,0,1,0,5,6,0,4,7,2] [] [] t34247 = true := by
  decide +kernel
def t34246 : CertTree := (.conflictDup 4 6 6 8)
theorem t34246_ok : checkTreeNode 11 72 8 [3,0,1,0,5,6,7,4,0,2] [] [] t34246 = true := by
  decide +kernel
def t34245 : CertTree := (.dual 16 [(2,p 0x1529282a41cc1ce5122082),(1,p 0xa94940f1ce60e1882)] [])
theorem t34245_ok : checkTreeNode 11 72 8 [3,0,1,7,5,6,0,4,0,2] [] [] t34245 = true := by
  decide +kernel
def t34244 : CertTree := (.conflictDup 0 3 4 6)
theorem t34244_ok : checkTreeNode 11 72 8 [3,7,1,0,5,6,0,4,0,2] [] [] t34244 = true := by
  decide +kernel
def t34243 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34243_ok : checkTreeNode 11 72 8 [3,0,1,0,5,6,0,4,0,2] [7] [] t34243 = true := by
  decide +kernel
def t34242 : CertTree := (.branch false t65205 [(3,t65206),(5,t65207),(6,t65208),(8,t65209)])
theorem t34242_ok : checkTreeNode 11 72 8 [3,6,1,0,5,0,0,4,0,2] [] [] t34242 = true := by
  dsimp only [t34242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65205_ok,t65206_ok,t65207_ok,t65208_ok,t65209_ok]
  decide +kernel
def t34241 : CertTree := (.conflictDup 0 3 8 10)
theorem t34241_ok : checkTreeNode 11 72 8 [3,5,1,0,0,0,0,4,7,2] [] [] t34241 = true := by
  decide +kernel
def t34240 : CertTree := (.dual 2 [(1,p 0x29291a5922106),(1,p 0x1a294a)] [])
theorem t34240_ok : checkTreeNode 11 72 8 [3,5,1,0,0,0,7,4,0,2] [] [] t34240 = true := by
  decide +kernel
def t34239 : CertTree := (.advance 0 2 t65204)
theorem t34239_ok : checkTreeNode 11 72 8 [3,5,1,0,0,7,0,4,0,2] [] [] t34239 = true := by
  dsimp only [t34239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65204_ok]
  decide +kernel
def t34238 : CertTree := (.advance 0 2 t65203)
theorem t34238_ok : checkTreeNode 11 72 8 [3,5,1,0,7,0,0,4,0,2] [] [] t34238 = true := by
  dsimp only [t34238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65203_ok]
  decide +kernel
def t34237 : CertTree := (.conflictDup 0 2 2 4)
theorem t34237_ok : checkTreeNode 11 72 8 [3,5,1,7,0,0,0,4,0,2] [] [] t34237 = true := by
  decide +kernel
def t34236 : CertTree := (.dual 30 [(1,p 0x1529282aaa278c41852082902),(2,p 0x1529282a89e68a41842082102),(2,p 0x1529281e79a2908),(1,p 0x29291e6962108)] [])
theorem t34236_ok : checkTreeNode 11 72 8 [3,5,1,0,0,0,0,4,0,2] [7] [] t34236 = true := by
  decide +kernel
def t15188 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t15188_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,6,4,5,2] [] [] t15188 = true := by
  decide +kernel
def t15187 : CertTree := (.advance 8 10 t34285)
theorem t15187_ok : checkTreeNode 11 72 7 [3,0,1,0,0,6,0,4,5,2] [] [] t15187 = true := by
  dsimp only [t15187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34285_ok]
  decide +kernel
def t15186 : CertTree := (.advance 8 10 t34284)
theorem t15186_ok : checkTreeNode 11 72 7 [3,0,1,0,6,0,0,4,5,2] [] [] t15186 = true := by
  dsimp only [t15186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34284_ok]
  decide +kernel
def t15185 : CertTree := (.conflictDup 2 4 8 10)
theorem t15185_ok : checkTreeNode 11 72 7 [3,0,1,6,0,0,0,4,5,2] [] [] t15185 = true := by
  decide +kernel
def t15184 : CertTree := (.conflictDup 1 3 8 10)
theorem t15184_ok : checkTreeNode 11 72 7 [3,6,1,0,0,0,0,4,5,2] [] [] t15184 = true := by
  decide +kernel
def t15183 : CertTree := (.dual 30 [(1,p 0x55544f1883162882),(2,p 0x5513cd1483122082),(2,p 0xf3cd14840e1882),(1,p 0xf34b10840a1082)] [])
theorem t15183_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,0,4,5,2] [6] [] t15183 = true := by
  decide +kernel
def t15182 : CertTree := (.dual 10001 [(102,p 0x153cb1483122082),(408,p 0x113cb1483122082),(1225,p 0x113cb14830e1882),(102,p 0x112cb14830e1882),(306,p 0xf2cb14830e1882),(102,p 0xf2c910830e1882)] [])
theorem t15182_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,5,4,6,2] [] [] t15182 = true := by
  decide +kernel
def t15181 : CertTree := (.branch false t34279 [(1,t34280),(3,t34281),(4,t34282),(8,t34283)])
theorem t15181_ok : checkTreeNode 11 72 7 [3,0,1,0,0,6,5,4,0,2] [] [] t15181 = true := by
  dsimp only [t15181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34279_ok,t34280_ok,t34281_ok,t34282_ok,t34283_ok]
  decide +kernel
def t15180 : CertTree := (.branch false t34274 [(1,t34275),(3,t34276),(5,t34277),(8,t34278)])
theorem t15180_ok : checkTreeNode 11 72 7 [3,0,1,0,6,0,5,4,0,2] [] [] t15180 = true := by
  dsimp only [t15180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34274_ok,t34275_ok,t34276_ok,t34277_ok,t34278_ok]
  decide +kernel
def t15179 : CertTree := (.dual 6 [(1,p 0xa94940a49c89e314814a3122082)] [])
theorem t15179_ok : checkTreeNode 11 72 7 [3,0,1,6,0,0,5,4,0,2] [] [] t15179 = true := by
  decide +kernel
def t15178 : CertTree := (.conflictDup 0 2 6 8)
theorem t15178_ok : checkTreeNode 11 72 7 [3,6,1,0,0,0,5,4,0,2] [] [] t15178 = true := by
  decide +kernel
def t15177 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t15177_ok : checkTreeNode 11 72 7 [3,0,1,0,0,0,5,4,0,2] [6] [] t15177 = true := by
  decide +kernel
def t15176 : CertTree := (.branch false t34269 [(1,t34270),(3,t34271),(4,t34272),(6,t34273)])
theorem t15176_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,0,4,6,2] [] [] t15176 = true := by
  dsimp only [t15176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34269_ok,t34270_ok,t34271_ok,t34272_ok,t34273_ok]
  decide +kernel
def t15175 : CertTree := (.branch false t34264 [(1,t34265),(3,t34266),(4,t34267),(8,t34268)])
theorem t15175_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,6,4,0,2] [] [] t15175 = true := by
  dsimp only [t15175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34264_ok,t34265_ok,t34266_ok,t34267_ok,t34268_ok]
  decide +kernel
def t15174 : CertTree := (.branch false t34259 [(1,t34260),(3,t34261),(6,t34262),(8,t34263)])
theorem t15174_ok : checkTreeNode 11 72 7 [3,0,1,0,6,5,0,4,0,2] [] [] t15174 = true := by
  dsimp only [t15174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34259_ok,t34260_ok,t34261_ok,t34262_ok,t34263_ok]
  decide +kernel
def t15173 : CertTree := (.dual 6 [(1,p 0xa94941520e61a314818a3122082)] [])
theorem t15173_ok : checkTreeNode 11 72 7 [3,0,1,6,0,5,0,4,0,2] [] [] t15173 = true := by
  decide +kernel
def t15172 : CertTree := (.advance 1 3 t34258)
theorem t15172_ok : checkTreeNode 11 72 7 [3,6,1,0,0,5,0,4,0,2] [] [] t15172 = true := by
  dsimp only [t15172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34258_ok]
  decide +kernel
def t15171 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t15171_ok : checkTreeNode 11 72 7 [3,0,1,0,0,5,0,4,0,2] [6] [] t15171 = true := by
  decide +kernel
def t15170 : CertTree := (.branch false t34253 [(1,t34254),(3,t34255),(5,t34256),(6,t34257)])
theorem t15170_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,0,4,6,2] [] [] t15170 = true := by
  dsimp only [t15170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34253_ok,t34254_ok,t34255_ok,t34256_ok,t34257_ok]
  decide +kernel
def t15169 : CertTree := (.branch false t34248 [(1,t34249),(3,t34250),(5,t34251),(8,t34252)])
theorem t15169_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,6,4,0,2] [] [] t15169 = true := by
  dsimp only [t15169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34248_ok,t34249_ok,t34250_ok,t34251_ok,t34252_ok]
  decide +kernel
def t15168 : CertTree := (.branch false t34243 [(1,t34244),(3,t34245),(6,t34246),(8,t34247)])
theorem t15168_ok : checkTreeNode 11 72 7 [3,0,1,0,5,6,0,4,0,2] [] [] t15168 = true := by
  dsimp only [t15168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34243_ok,t34244_ok,t34245_ok,t34246_ok,t34247_ok]
  decide +kernel
def t15167 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t15167_ok : checkTreeNode 11 72 7 [3,0,1,6,5,0,0,4,0,2] [] [] t15167 = true := by
  decide +kernel
def t15166 : CertTree := (.advance 1 3 t34242)
theorem t15166_ok : checkTreeNode 11 72 7 [3,6,1,0,5,0,0,4,0,2] [] [] t15166 = true := by
  dsimp only [t15166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34242_ok]
  decide +kernel
def t15165 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t15165_ok : checkTreeNode 11 72 7 [3,0,1,0,5,0,0,4,0,2] [6] [] t15165 = true := by
  decide +kernel
def t15164 : CertTree := (.branch false t34236 [(3,t34237),(4,t34238),(5,t34239),(6,t34240),(8,t34241)])
theorem t15164_ok : checkTreeNode 11 72 7 [3,5,1,0,0,0,0,4,0,2] [] [] t15164 = true := by
  dsimp only [t15164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34236_ok,t34237_ok,t34238_ok,t34239_ok,t34240_ok,t34241_ok]
  decide +kernel
def t5164 : CertTree := (.branch false t15183 [(1,t15184),(3,t15185),(4,t15186),(5,t15187),(6,t15188)])
theorem t5164_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,4,5,2] [] [] t5164 = true := by
  dsimp only [t5164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15183_ok,t15184_ok,t15185_ok,t15186_ok,t15187_ok,t15188_ok]
  decide +kernel
def t5163 : CertTree := (.branch false t15177 [(1,t15178),(3,t15179),(4,t15180),(5,t15181),(8,t15182)])
theorem t5163_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,5,4,0,2] [] [] t5163 = true := by
  dsimp only [t5163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15177_ok,t15178_ok,t15179_ok,t15180_ok,t15181_ok,t15182_ok]
  decide +kernel
def t5162 : CertTree := (.branch false t15171 [(1,t15172),(3,t15173),(4,t15174),(6,t15175),(8,t15176)])
theorem t5162_ok : checkTreeNode 11 72 6 [3,0,1,0,0,5,0,4,0,2] [] [] t5162 = true := by
  dsimp only [t5162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15171_ok,t15172_ok,t15173_ok,t15174_ok,t15175_ok,t15176_ok]
  decide +kernel
def t5161 : CertTree := (.branch false t15165 [(1,t15166),(3,t15167),(5,t15168),(6,t15169),(8,t15170)])
theorem t5161_ok : checkTreeNode 11 72 6 [3,0,1,0,5,0,0,4,0,2] [] [] t5161 = true := by
  dsimp only [t5161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15165_ok,t15166_ok,t15167_ok,t15168_ok,t15169_ok,t15170_ok]
  decide +kernel
def t5160 : CertTree := (.dual 6 [(1,p 0x1529282a89a314818a3122082)] [])
theorem t5160_ok : checkTreeNode 11 72 6 [3,0,1,5,0,0,0,4,0,2] [] [] t5160 = true := by
  decide +kernel
def t5159 : CertTree := (.advance 1 3 t15164)
theorem t5159_ok : checkTreeNode 11 72 6 [3,5,1,0,0,0,0,4,0,2] [] [] t5159 = true := by
  dsimp only [t5159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15164_ok]
  decide +kernel
def t5158 : CertTree := (.dual 30 [(1,p 0x2a525055544f1883162882),(2,p 0x2a52505513cd1483122082),(2,p 0xa94940f3cd14840e1882),(1,p 0x14948f34b10840a1082)] [])
theorem t5158_ok : checkTreeNode 11 72 6 [3,0,1,0,0,0,0,4,0,2] [5] [] t5158 = true := by
  decide +kernel
def t1369 : CertTree := (.dual 30 [(1,p 0x55555520c51e31062cb),(2,p 0x5555511cc51a2906249),(2,p 0x1554f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t1369_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,0,0,0,2] [4] [] t1369 = true := by
  decide +kernel
def t1366 : CertTree := (.branch false t5158 [(1,t5159),(3,t5160),(4,t5161),(5,t5162),(6,t5163),(8,t5164)])
theorem t1366_ok : checkTreeNode 11 72 5 [3,0,1,0,0,0,0,4,0,2] [] [] t1366 = true := by
  dsimp only [t1366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5158_ok,t5159_ok,t5160_ok,t5161_ok,t5162_ok,t5163_ok,t5164_ok]
  decide +kernel
end Pure11L72
