import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228050 : CertTree := (.conflictDup 2 4 8 10)
theorem t228050_ok : checkTreeNode 11 72 16 [4,6,1,15,3,9,8,5,14,2] [] [] t228050 = true := by
  decide +kernel
def t228049 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t228049_ok : checkTreeNode 11 72 16 [4,6,1,0,3,9,8,5,14,2] [15] [] t228049 = true := by
  decide +kernel
def t228048 : CertTree := (.conflictDup 4 7 8 10)
theorem t228048_ok : checkTreeNode 11 72 16 [4,6,1,0,3,9,5,8,15,2] [] [] t228048 = true := by
  decide +kernel
def t228047 : CertTree := (.conflictDup 1 4 5 8)
theorem t228047_ok : checkTreeNode 11 72 16 [4,6,1,15,3,9,5,8,0,2] [] [] t228047 = true := by
  decide +kernel
def t228046 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t228046_ok : checkTreeNode 11 72 16 [4,6,1,0,3,9,5,8,0,2] [15] [] t228046 = true := by
  decide +kernel
def t224955 : CertTree := (.branch false t228049 [(3,t228050)])
theorem t224955_ok : checkTreeNode 11 72 15 [4,6,1,0,3,9,8,5,14,2] [] [] t224955 = true := by
  dsimp only [t224955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228049_ok,t228050_ok]
  decide +kernel
def t224954 : CertTree := (.conflictDup 3 5 5 7)
theorem t224954_ok : checkTreeNode 11 72 15 [4,6,1,14,3,9,8,5,0,2] [] [] t224954 = true := by
  decide +kernel
def t224953 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t224953_ok : checkTreeNode 11 72 15 [4,6,1,0,3,9,8,5,0,2] [14] [] t224953 = true := by
  decide +kernel
def t224952 : CertTree := (.branch false t228046 [(3,t228047),(8,t228048)])
theorem t224952_ok : checkTreeNode 11 72 15 [4,6,1,0,3,9,5,8,0,2] [] [] t224952 = true := by
  dsimp only [t224952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228046_ok,t228047_ok,t228048_ok]
  decide +kernel
def t218106 : CertTree := (.conflictDup 6 8 8 10)
theorem t218106_ok : checkTreeNode 11 72 14 [4,7,1,0,3,6,10,5,13,2] [] [] t218106 = true := by
  decide +kernel
def t218105 : CertTree := (.conflictDup 1 4 5 8)
theorem t218105_ok : checkTreeNode 11 72 14 [4,7,1,13,3,6,10,5,0,2] [] [] t218105 = true := by
  decide +kernel
def t218104 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t218104_ok : checkTreeNode 11 72 14 [4,7,1,0,3,6,10,5,0,2] [13] [] t218104 = true := by
  decide +kernel
def t218103 : CertTree := (.branch false t224953 [(3,t224954),(8,t224955)])
theorem t218103_ok : checkTreeNode 11 72 14 [4,6,1,0,3,9,8,5,0,2] [] [] t218103 = true := by
  dsimp only [t218103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224953_ok,t224954_ok,t224955_ok]
  decide +kernel
def t218102 : CertTree := (.advance 5 7 t224952)
theorem t218102_ok : checkTreeNode 11 72 14 [4,6,1,0,3,9,5,8,0,2] [] [] t218102 = true := by
  dsimp only [t218102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224952_ok]
  decide +kernel
def t218101 : CertTree := (.conflictDup 5 7 7 10)
theorem t218101_ok : checkTreeNode 11 72 14 [4,5,1,0,3,8,13,7,12,2] [] [] t218101 = true := by
  decide +kernel
def t218100 : CertTree := (.conflictDup 2 4 8 10)
theorem t218100_ok : checkTreeNode 11 72 14 [4,5,1,13,3,8,0,7,12,2] [] [] t218100 = true := by
  decide +kernel
def t218099 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t218099_ok : checkTreeNode 11 72 14 [4,5,1,0,3,8,0,7,12,2] [13] [] t218099 = true := by
  decide +kernel
def t218098 : CertTree := (.conflictDup 5 7 7 9)
theorem t218098_ok : checkTreeNode 11 72 14 [4,5,1,0,3,8,12,7,13,2] [] [] t218098 = true := by
  decide +kernel
def t218097 : CertTree := (.conflictDup 1 4 6 8)
theorem t218097_ok : checkTreeNode 11 72 14 [4,5,1,13,3,8,12,7,0,2] [] [] t218097 = true := by
  decide +kernel
def t218096 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t218096_ok : checkTreeNode 11 72 14 [4,5,1,0,3,8,12,7,0,2] [13] [] t218096 = true := by
  decide +kernel
def t203774 : CertTree := (.branch false t218104 [(3,t218105),(8,t218106)])
theorem t203774_ok : checkTreeNode 11 72 13 [4,7,1,0,3,6,10,5,0,2] [] [] t203774 = true := by
  dsimp only [t203774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218104_ok,t218105_ok,t218106_ok]
  decide +kernel
def t203773 : CertTree := (.advance 6 8 t218103)
theorem t203773_ok : checkTreeNode 11 72 13 [4,6,1,0,3,9,8,5,0,2] [] [] t203773 = true := by
  dsimp only [t203773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218103_ok]
  decide +kernel
def t203772 : CertTree := (.advance 6 8 t218102)
theorem t203772_ok : checkTreeNode 11 72 13 [4,6,1,0,3,9,5,8,0,2] [] [] t203772 = true := by
  dsimp only [t203772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218102_ok]
  decide +kernel
def t203771 : CertTree := (.conflictDup 5 7 7 10)
theorem t203771_ok : checkTreeNode 11 72 13 [4,5,1,0,3,12,8,7,11,2] [] [] t203771 = true := by
  decide +kernel
def t203770 : CertTree := (.conflictDup 2 4 8 10)
theorem t203770_ok : checkTreeNode 11 72 13 [4,5,1,12,3,0,8,7,11,2] [] [] t203770 = true := by
  decide +kernel
def t203769 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203769_ok : checkTreeNode 11 72 13 [4,5,1,0,3,0,8,7,11,2] [12] [] t203769 = true := by
  decide +kernel
def t203768 : CertTree := (.conflictDup 4 6 8 10)
theorem t203768_ok : checkTreeNode 11 72 13 [4,5,1,0,3,11,8,7,12,2] [] [] t203768 = true := by
  decide +kernel
def t203767 : CertTree := (.conflictDup 3 5 6 8)
theorem t203767_ok : checkTreeNode 11 72 13 [4,5,1,12,3,11,8,7,0,2] [] [] t203767 = true := by
  decide +kernel
def t203766 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203766_ok : checkTreeNode 11 72 13 [4,5,1,0,3,11,8,7,0,2] [12] [] t203766 = true := by
  decide +kernel
def t203765 : CertTree := (.branch false t218099 [(3,t218100),(6,t218101)])
theorem t203765_ok : checkTreeNode 11 72 13 [4,5,1,0,3,8,0,7,12,2] [] [] t203765 = true := by
  dsimp only [t203765, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218099_ok,t218100_ok,t218101_ok]
  decide +kernel
def t203764 : CertTree := (.branch false t218096 [(3,t218097),(8,t218098)])
theorem t203764_ok : checkTreeNode 11 72 13 [4,5,1,0,3,8,12,7,0,2] [] [] t203764 = true := by
  dsimp only [t203764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218096_ok,t218097_ok,t218098_ok]
  decide +kernel
def t203763 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t203763_ok : checkTreeNode 11 72 13 [4,5,1,12,3,8,0,7,0,2] [] [] t203763 = true := by
  decide +kernel
def t203762 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t203762_ok : checkTreeNode 11 72 13 [4,5,1,0,3,8,0,7,0,2] [12] [] t203762 = true := by
  decide +kernel
def t203761 : CertTree := (.conflictDup 5 7 7 9)
theorem t203761_ok : checkTreeNode 11 72 13 [4,5,1,0,3,12,7,8,11,2] [] [] t203761 = true := by
  decide +kernel
def t203760 : CertTree := (.conflictDup 2 4 8 10)
theorem t203760_ok : checkTreeNode 11 72 13 [4,5,1,12,3,0,7,8,11,2] [] [] t203760 = true := by
  decide +kernel
def t203759 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t203759_ok : checkTreeNode 11 72 13 [4,5,1,0,3,0,7,8,11,2] [12] [] t203759 = true := by
  decide +kernel
def t203758 : CertTree := (.conflictDup 4 6 8 10)
theorem t203758_ok : checkTreeNode 11 72 13 [4,5,1,0,3,11,7,8,12,2] [] [] t203758 = true := by
  decide +kernel
def t203757 : CertTree := (.conflictDup 3 5 6 8)
theorem t203757_ok : checkTreeNode 11 72 13 [4,5,1,12,3,11,7,8,0,2] [] [] t203757 = true := by
  decide +kernel
def t203756 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t203756_ok : checkTreeNode 11 72 13 [4,5,1,0,3,11,7,8,0,2] [12] [] t203756 = true := by
  decide +kernel
def t177876 : CertTree := (.conflictDup 5 7 7 10)
theorem t177876_ok : checkTreeNode 11 72 12 [4,8,1,0,3,11,6,10,5,2] [] [] t177876 = true := by
  decide +kernel
def t177875 : CertTree := (.conflictDup 2 5 7 9)
theorem t177875_ok : checkTreeNode 11 72 12 [4,8,1,11,3,0,6,10,5,2] [] [] t177875 = true := by
  decide +kernel
def t177874 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t177874_ok : checkTreeNode 11 72 12 [4,8,1,0,3,0,6,10,5,2] [11] [] t177874 = true := by
  decide +kernel
def t177873 : CertTree := (.conflictDup 2 5 7 10)
theorem t177873_ok : checkTreeNode 11 72 12 [4,0,1,11,3,6,10,8,5,2] [] [] t177873 = true := by
  decide +kernel
def t177872 : CertTree := (.conflictDup 0 2 7 10)
theorem t177872_ok : checkTreeNode 11 72 12 [4,11,1,0,3,6,10,8,5,2] [] [] t177872 = true := by
  decide +kernel
def t177871 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t177871_ok : checkTreeNode 11 72 12 [4,0,1,0,3,6,10,8,5,2] [11] [] t177871 = true := by
  decide +kernel
def t177870 : CertTree := (.advance 0 3 t203774)
theorem t177870_ok : checkTreeNode 11 72 12 [4,7,1,0,3,6,10,5,0,2] [] [] t177870 = true := by
  dsimp only [t177870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203774_ok]
  decide +kernel
def t177869 : CertTree := (.advance 4 6 t203773)
theorem t177869_ok : checkTreeNode 11 72 12 [4,6,1,0,3,9,8,5,0,2] [] [] t177869 = true := by
  dsimp only [t177869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203773_ok]
  decide +kernel
def t177868 : CertTree := (.advance 4 6 t203772)
theorem t177868_ok : checkTreeNode 11 72 12 [4,6,1,0,3,9,5,8,0,2] [] [] t177868 = true := by
  dsimp only [t177868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203772_ok]
  decide +kernel
def t177867 : CertTree := (.branch false t203769 [(3,t203770),(5,t203771)])
theorem t177867_ok : checkTreeNode 11 72 12 [4,5,1,0,3,0,8,7,11,2] [] [] t177867 = true := by
  dsimp only [t177867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203769_ok,t203770_ok,t203771_ok]
  decide +kernel
def t177866 : CertTree := (.branch false t203766 [(3,t203767),(8,t203768)])
theorem t177866_ok : checkTreeNode 11 72 12 [4,5,1,0,3,11,8,7,0,2] [] [] t177866 = true := by
  dsimp only [t177866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203766_ok,t203767_ok,t203768_ok]
  decide +kernel
def t177865 : CertTree := (.conflictDup 2 5 6 8)
theorem t177865_ok : checkTreeNode 11 72 12 [4,5,1,11,3,0,8,7,0,2] [] [] t177865 = true := by
  decide +kernel
def t177864 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177864_ok : checkTreeNode 11 72 12 [4,5,1,0,3,0,8,7,0,2] [11] [] t177864 = true := by
  decide +kernel
def t177863 : CertTree := (.branch false t203762 [(3,t203763),(6,t203764),(8,t203765)])
theorem t177863_ok : checkTreeNode 11 72 12 [4,5,1,0,3,8,0,7,0,2] [] [] t177863 = true := by
  dsimp only [t177863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203762_ok,t203763_ok,t203764_ok,t203765_ok]
  decide +kernel
def t177862 : CertTree := (.branch false t203759 [(3,t203760),(5,t203761)])
theorem t177862_ok : checkTreeNode 11 72 12 [4,5,1,0,3,0,7,8,11,2] [] [] t177862 = true := by
  dsimp only [t177862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203759_ok,t203760_ok,t203761_ok]
  decide +kernel
def t177861 : CertTree := (.branch false t203756 [(3,t203757),(8,t203758)])
theorem t177861_ok : checkTreeNode 11 72 12 [4,5,1,0,3,11,7,8,0,2] [] [] t177861 = true := by
  dsimp only [t177861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203756_ok,t203757_ok,t203758_ok]
  decide +kernel
def t177860 : CertTree := (.conflictDup 2 5 6 8)
theorem t177860_ok : checkTreeNode 11 72 12 [4,5,1,11,3,0,7,8,0,2] [] [] t177860 = true := by
  decide +kernel
def t177859 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t177859_ok : checkTreeNode 11 72 12 [4,5,1,0,3,0,7,8,0,2] [11] [] t177859 = true := by
  decide +kernel
def t143758 : CertTree := (.branch false t177874 [(3,t177875),(5,t177876)])
theorem t143758_ok : checkTreeNode 11 72 11 [4,8,1,0,3,0,6,10,5,2] [] [] t143758 = true := by
  dsimp only [t143758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177874_ok,t177875_ok,t177876_ok]
  decide +kernel
def t143757 : CertTree := (.conflictDup 0 3 4 6)
theorem t143757_ok : checkTreeNode 11 72 11 [4,8,1,0,3,10,6,0,5,2] [] [] t143757 = true := by
  decide +kernel
def t143756 : CertTree := (.conflictDup 0 3 3 5)
theorem t143756_ok : checkTreeNode 11 72 11 [4,8,1,10,3,0,6,0,5,2] [] [] t143756 = true := by
  decide +kernel
def t143755 : CertTree := (.dual 10001 [(667,p 0x2a520e44831468a41852082902),(666,p 0x1525071e398a2c520c2904),(1334,p 0x21081a318a)] [])
theorem t143755_ok : checkTreeNode 11 72 11 [4,8,1,0,3,0,6,0,5,2] [10] [] t143755 = true := by
  decide +kernel
def t143754 : CertTree := (.branch false t177871 [(1,t177872),(3,t177873)])
theorem t143754_ok : checkTreeNode 11 72 11 [4,0,1,0,3,6,10,8,5,2] [] [] t143754 = true := by
  dsimp only [t143754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177871_ok,t177872_ok,t177873_ok]
  decide +kernel
def t143753 : CertTree := (.conflictDup 3 5 7 9)
theorem t143753_ok : checkTreeNode 11 72 11 [4,0,1,10,3,6,0,8,5,2] [] [] t143753 = true := by
  decide +kernel
def t143752 : CertTree := (.conflictDup 0 3 7 10)
theorem t143752_ok : checkTreeNode 11 72 11 [4,10,1,0,3,6,0,8,5,2] [] [] t143752 = true := by
  decide +kernel
def t143751 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143751_ok : checkTreeNode 11 72 11 [4,0,1,0,3,6,0,8,5,2] [10] [] t143751 = true := by
  decide +kernel
def t143750 : CertTree := (.conflictDup 4 7 7 10)
theorem t143750_ok : checkTreeNode 11 72 11 [4,0,1,0,3,6,8,10,5,2] [] [] t143750 = true := by
  decide +kernel
def t143749 : CertTree := (.conflictDup 2 5 5 7)
theorem t143749_ok : checkTreeNode 11 72 11 [4,0,1,10,3,6,8,0,5,2] [] [] t143749 = true := by
  decide +kernel
def t143748 : CertTree := (.conflictDup 0 2 5 7)
theorem t143748_ok : checkTreeNode 11 72 11 [4,10,1,0,3,6,8,0,5,2] [] [] t143748 = true := by
  decide +kernel
def t143747 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143747_ok : checkTreeNode 11 72 11 [4,0,1,0,3,6,8,0,5,2] [10] [] t143747 = true := by
  decide +kernel
def t143746 : CertTree := (.conflictDup 0 3 8 10)
theorem t143746_ok : checkTreeNode 11 72 11 [4,7,1,0,3,6,0,5,10,2] [] [] t143746 = true := by
  decide +kernel
def t143745 : CertTree := (.advance 0 2 t177870)
theorem t143745_ok : checkTreeNode 11 72 11 [4,7,1,0,3,6,10,5,0,2] [] [] t143745 = true := by
  dsimp only [t143745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177870_ok]
  decide +kernel
def t143744 : CertTree := (.conflictDup 0 2 2 4)
theorem t143744_ok : checkTreeNode 11 72 11 [4,7,1,10,3,6,0,5,0,2] [] [] t143744 = true := by
  decide +kernel
def t143743 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t143743_ok : checkTreeNode 11 72 11 [4,7,1,0,3,6,0,5,0,2] [10] [] t143743 = true := by
  decide +kernel
def t143742 : CertTree := (.advance 0 3 t177869)
theorem t143742_ok : checkTreeNode 11 72 11 [4,6,1,0,3,9,8,5,0,2] [] [] t143742 = true := by
  dsimp only [t143742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177869_ok]
  decide +kernel
def t143741 : CertTree := (.advance 0 3 t177868)
theorem t143741_ok : checkTreeNode 11 72 11 [4,6,1,0,3,9,5,8,0,2] [] [] t143741 = true := by
  dsimp only [t143741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177868_ok]
  decide +kernel
def t143740 : CertTree := (.conflictDup 5 7 7 10)
theorem t143740_ok : checkTreeNode 11 72 11 [4,0,1,0,3,5,10,6,7,2] [] [] t143740 = true := by
  decide +kernel
def t143739 : CertTree := (.conflictDup 3 5 7 9)
theorem t143739_ok : checkTreeNode 11 72 11 [4,0,1,10,3,5,0,6,7,2] [] [] t143739 = true := by
  decide +kernel
def t143738 : CertTree := (.conflictDup 0 3 7 10)
theorem t143738_ok : checkTreeNode 11 72 11 [4,10,1,0,3,5,0,6,7,2] [] [] t143738 = true := by
  decide +kernel
def t143737 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t143737_ok : checkTreeNode 11 72 11 [4,0,1,0,3,5,0,6,7,2] [10] [] t143737 = true := by
  decide +kernel
def t143736 : CertTree := (.dual 10002 [(417,p 0xd1883122082),(1458,p 0xb14830e1882),(417,p 0x910830e1882)] [])
theorem t143736_ok : checkTreeNode 11 72 11 [4,0,1,0,3,5,6,10,7,2] [] [] t143736 = true := by
  decide +kernel
def t143735 : CertTree := (.conflictDup 2 4 5 7)
theorem t143735_ok : checkTreeNode 11 72 11 [4,0,1,10,3,5,6,0,7,2] [] [] t143735 = true := by
  decide +kernel
def t143734 : CertTree := (.conflictDup 1 3 5 7)
theorem t143734_ok : checkTreeNode 11 72 11 [4,10,1,0,3,5,6,0,7,2] [] [] t143734 = true := by
  decide +kernel
def t143733 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t143733_ok : checkTreeNode 11 72 11 [4,0,1,0,3,5,6,0,7,2] [10] [] t143733 = true := by
  decide +kernel
def t143732 : CertTree := (.branch false t177864 [(3,t177865),(5,t177866),(8,t177867)])
theorem t143732_ok : checkTreeNode 11 72 11 [4,5,1,0,3,0,8,7,0,2] [] [] t143732 = true := by
  dsimp only [t143732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177864_ok,t177865_ok,t177866_ok,t177867_ok]
  decide +kernel
def t143731 : CertTree := (.advance 4 6 t177863)
theorem t143731_ok : checkTreeNode 11 72 11 [4,5,1,0,3,8,0,7,0,2] [] [] t143731 = true := by
  dsimp only [t143731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177863_ok]
  decide +kernel
def t143730 : CertTree := (.branch false t177859 [(3,t177860),(5,t177861),(8,t177862)])
theorem t143730_ok : checkTreeNode 11 72 11 [4,5,1,0,3,0,7,8,0,2] [] [] t143730 = true := by
  dsimp only [t143730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177859_ok,t177860_ok,t177861_ok,t177862_ok]
  decide +kernel
def t104349 : CertTree := (.conflictDup 5 7 7 9)
theorem t104349_ok : checkTreeNode 11 72 10 [4,0,1,0,3,8,6,9,5,2] [] [] t104349 = true := by
  decide +kernel
def t104348 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t104348_ok : checkTreeNode 11 72 10 [4,0,1,9,3,8,6,0,5,2] [] [] t104348 = true := by
  decide +kernel
def t104347 : CertTree := (.conflictDup 0 3 5 7)
theorem t104347_ok : checkTreeNode 11 72 10 [4,9,1,0,3,8,6,0,5,2] [] [] t104347 = true := by
  decide +kernel
def t104346 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104346_ok : checkTreeNode 11 72 10 [4,0,1,0,3,8,6,0,5,2] [9] [] t104346 = true := by
  decide +kernel
def t104345 : CertTree := (.branch false t143755 [(3,t143756),(5,t143757),(7,t143758)])
theorem t104345_ok : checkTreeNode 11 72 10 [4,8,1,0,3,0,6,0,5,2] [] [] t104345 = true := by
  dsimp only [t104345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143755_ok,t143756_ok,t143757_ok,t143758_ok]
  decide +kernel
def t104344 : CertTree := (.branch false t143751 [(1,t143752),(3,t143753),(6,t143754)])
theorem t104344_ok : checkTreeNode 11 72 10 [4,0,1,0,3,6,0,8,5,2] [] [] t104344 = true := by
  dsimp only [t104344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143751_ok,t143752_ok,t143753_ok,t143754_ok]
  decide +kernel
def t104343 : CertTree := (.branch false t143747 [(1,t143748),(3,t143749),(7,t143750)])
theorem t104343_ok : checkTreeNode 11 72 10 [4,0,1,0,3,6,8,0,5,2] [] [] t104343 = true := by
  dsimp only [t104343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143747_ok,t143748_ok,t143749_ok,t143750_ok]
  decide +kernel
def t104342 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t104342_ok : checkTreeNode 11 72 10 [4,0,1,0,3,7,9,5,6,2] [] [] t104342 = true := by
  decide +kernel
def t104341 : CertTree := (.conflictDup 2 5 7 10)
theorem t104341_ok : checkTreeNode 11 72 10 [4,0,1,9,3,7,0,5,6,2] [] [] t104341 = true := by
  decide +kernel
def t104340 : CertTree := (.conflictDup 0 2 7 10)
theorem t104340_ok : checkTreeNode 11 72 10 [4,9,1,0,3,7,0,5,6,2] [] [] t104340 = true := by
  decide +kernel
def t104339 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t104339_ok : checkTreeNode 11 72 10 [4,0,1,0,3,7,0,5,6,2] [9] [] t104339 = true := by
  decide +kernel
def t104338 : CertTree := (.branch false t143743 [(3,t143744),(6,t143745),(8,t143746)])
theorem t104338_ok : checkTreeNode 11 72 10 [4,7,1,0,3,6,0,5,0,2] [] [] t104338 = true := by
  dsimp only [t104338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143743_ok,t143744_ok,t143745_ok,t143746_ok]
  decide +kernel
def t104337 : CertTree := (.conflictDup 0 3 8 10)
theorem t104337_ok : checkTreeNode 11 72 10 [4,6,1,0,3,0,8,5,9,2] [] [] t104337 = true := by
  decide +kernel
def t104336 : CertTree := (.advance 0 2 t143742)
theorem t104336_ok : checkTreeNode 11 72 10 [4,6,1,0,3,9,8,5,0,2] [] [] t104336 = true := by
  dsimp only [t104336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143742_ok]
  decide +kernel
def t104335 : CertTree := (.conflictDup 2 5 6 8)
theorem t104335_ok : checkTreeNode 11 72 10 [4,6,1,9,3,0,8,5,0,2] [] [] t104335 = true := by
  decide +kernel
def t104334 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t104334_ok : checkTreeNode 11 72 10 [4,6,1,0,3,0,8,5,0,2] [9] [] t104334 = true := by
  decide +kernel
def t104333 : CertTree := (.conflictDup 4 7 7 9)
theorem t104333_ok : checkTreeNode 11 72 10 [4,0,1,0,3,7,5,9,6,2] [] [] t104333 = true := by
  decide +kernel
def t104332 : CertTree := (.conflictDup 3 5 5 7)
theorem t104332_ok : checkTreeNode 11 72 10 [4,0,1,9,3,7,5,0,6,2] [] [] t104332 = true := by
  decide +kernel
def t104331 : CertTree := (.conflictDup 1 3 4 6)
theorem t104331_ok : checkTreeNode 11 72 10 [4,9,1,0,3,7,5,0,6,2] [] [] t104331 = true := by
  decide +kernel
def t104330 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t104330_ok : checkTreeNode 11 72 10 [4,0,1,0,3,7,5,0,6,2] [9] [] t104330 = true := by
  decide +kernel
def t104329 : CertTree := (.conflictDup 0 3 8 10)
theorem t104329_ok : checkTreeNode 11 72 10 [4,6,1,0,3,0,5,8,9,2] [] [] t104329 = true := by
  decide +kernel
def t104328 : CertTree := (.advance 0 2 t143741)
theorem t104328_ok : checkTreeNode 11 72 10 [4,6,1,0,3,9,5,8,0,2] [] [] t104328 = true := by
  dsimp only [t104328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143741_ok]
  decide +kernel
def t104327 : CertTree := (.conflictDup 2 5 6 8)
theorem t104327_ok : checkTreeNode 11 72 10 [4,6,1,9,3,0,5,8,0,2] [] [] t104327 = true := by
  decide +kernel
def t104326 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t104326_ok : checkTreeNode 11 72 10 [4,6,1,0,3,0,5,8,0,2] [9] [] t104326 = true := by
  decide +kernel
def t104325 : CertTree := (.branch false t143737 [(1,t143738),(3,t143739),(6,t143740)])
theorem t104325_ok : checkTreeNode 11 72 10 [4,0,1,0,3,5,0,6,7,2] [] [] t104325 = true := by
  dsimp only [t104325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143737_ok,t143738_ok,t143739_ok,t143740_ok]
  decide +kernel
def t104324 : CertTree := (.branch false t143733 [(1,t143734),(3,t143735),(7,t143736)])
theorem t104324_ok : checkTreeNode 11 72 10 [4,0,1,0,3,5,6,0,7,2] [] [] t104324 = true := by
  dsimp only [t104324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143733_ok,t143734_ok,t143735_ok,t143736_ok]
  decide +kernel
def t104323 : CertTree := (.advance 0 3 t143732)
theorem t104323_ok : checkTreeNode 11 72 10 [4,5,1,0,3,0,8,7,0,2] [] [] t104323 = true := by
  dsimp only [t104323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143732_ok]
  decide +kernel
def t104322 : CertTree := (.advance 0 3 t143731)
theorem t104322_ok : checkTreeNode 11 72 10 [4,5,1,0,3,8,0,7,0,2] [] [] t104322 = true := by
  dsimp only [t104322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143731_ok]
  decide +kernel
def t104321 : CertTree := (.advance 0 3 t143730)
theorem t104321_ok : checkTreeNode 11 72 10 [4,5,1,0,3,0,7,8,0,2] [] [] t104321 = true := by
  dsimp only [t104321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143730_ok]
  decide +kernel
def t65397 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t65397_ok : checkTreeNode 11 72 9 [4,0,1,0,3,0,8,6,5,2] [] [] t65397 = true := by
  decide +kernel
def t65396 : CertTree := (.conflictDup 4 6 7 9)
theorem t65396_ok : checkTreeNode 11 72 9 [4,0,1,0,3,8,0,6,5,2] [] [] t65396 = true := by
  decide +kernel
def t65395 : CertTree := (.conflictDup 3 5 7 9)
theorem t65395_ok : checkTreeNode 11 72 9 [4,0,1,8,3,0,0,6,5,2] [] [] t65395 = true := by
  decide +kernel
def t65394 : CertTree := (.conflictDup 0 3 7 10)
theorem t65394_ok : checkTreeNode 11 72 9 [4,8,1,0,3,0,0,6,5,2] [] [] t65394 = true := by
  decide +kernel
def t65393 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t65393_ok : checkTreeNode 11 72 9 [4,0,1,0,3,0,0,6,5,2] [8] [] t65393 = true := by
  decide +kernel
def t65392 : CertTree := (.dual 8 [(1,p 0x88e628b14830e1882),(1,p 0x78c628b14830e1882)] [])
theorem t65392_ok : checkTreeNode 11 72 9 [4,0,1,0,3,0,6,8,5,2] [] [] t65392 = true := by
  decide +kernel
def t65391 : CertTree := (.branch false t104346 [(1,t104347),(3,t104348),(7,t104349)])
theorem t65391_ok : checkTreeNode 11 72 9 [4,0,1,0,3,8,6,0,5,2] [] [] t65391 = true := by
  dsimp only [t65391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104346_ok,t104347_ok,t104348_ok,t104349_ok]
  decide +kernel
def t65390 : CertTree := (.dual 7 [(1,p 0x2a520e447314318818c3162082)] [])
theorem t65390_ok : checkTreeNode 11 72 9 [4,0,1,8,3,0,6,0,5,2] [] [] t65390 = true := by
  decide +kernel
def t65389 : CertTree := (.advance 1 3 t104345)
theorem t65389_ok : checkTreeNode 11 72 9 [4,8,1,0,3,0,6,0,5,2] [] [] t65389 = true := by
  dsimp only [t65389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104345_ok]
  decide +kernel
def t65388 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t65388_ok : checkTreeNode 11 72 9 [4,0,1,0,3,0,6,0,5,2] [8] [] t65388 = true := by
  decide +kernel
def t65387 : CertTree := (.advance 4 6 t104344)
theorem t65387_ok : checkTreeNode 11 72 9 [4,0,1,0,3,6,0,8,5,2] [] [] t65387 = true := by
  dsimp only [t65387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104344_ok]
  decide +kernel
def t65386 : CertTree := (.advance 4 6 t104343)
theorem t65386_ok : checkTreeNode 11 72 9 [4,0,1,0,3,6,8,0,5,2] [] [] t65386 = true := by
  dsimp only [t65386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104343_ok]
  decide +kernel
def t65385 : CertTree := (.conflictDup 2 4 4 6)
theorem t65385_ok : checkTreeNode 11 72 9 [4,0,1,8,3,6,0,0,5,2] [] [] t65385 = true := by
  decide +kernel
def t65384 : CertTree := (.conflictDup 1 3 4 6)
theorem t65384_ok : checkTreeNode 11 72 9 [4,8,1,0,3,6,0,0,5,2] [] [] t65384 = true := by
  decide +kernel
def t65383 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t65383_ok : checkTreeNode 11 72 9 [4,0,1,0,3,6,0,0,5,2] [8] [] t65383 = true := by
  decide +kernel
def t65382 : CertTree := (.branch false t104339 [(1,t104340),(3,t104341),(6,t104342)])
theorem t65382_ok : checkTreeNode 11 72 9 [4,0,1,0,3,7,0,5,6,2] [] [] t65382 = true := by
  dsimp only [t65382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104339_ok,t104340_ok,t104341_ok,t104342_ok]
  decide +kernel
def t65381 : CertTree := (.advance 4 6 t104338)
theorem t65381_ok : checkTreeNode 11 72 9 [4,7,1,0,3,6,0,5,0,2] [] [] t65381 = true := by
  dsimp only [t65381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104338_ok]
  decide +kernel
def t65380 : CertTree := (.conflictDup 0 2 8 10)
theorem t65380_ok : checkTreeNode 11 72 9 [4,6,1,0,3,0,0,5,8,2] [] [] t65380 = true := by
  decide +kernel
def t65379 : CertTree := (.branch false t104334 [(3,t104335),(5,t104336),(8,t104337)])
theorem t65379_ok : checkTreeNode 11 72 9 [4,6,1,0,3,0,8,5,0,2] [] [] t65379 = true := by
  dsimp only [t65379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104334_ok,t104335_ok,t104336_ok,t104337_ok]
  decide +kernel
def t65378 : CertTree := (.conflictDup 0 3 4 6)
theorem t65378_ok : checkTreeNode 11 72 9 [4,6,1,0,3,8,0,5,0,2] [] [] t65378 = true := by
  decide +kernel
def t65377 : CertTree := (.conflictDup 0 3 3 5)
theorem t65377_ok : checkTreeNode 11 72 9 [4,6,1,8,3,0,0,5,0,2] [] [] t65377 = true := by
  decide +kernel
def t65376 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65376_ok : checkTreeNode 11 72 9 [4,6,1,0,3,0,0,5,0,2] [8] [] t65376 = true := by
  decide +kernel
def t65375 : CertTree := (.branch false t104330 [(1,t104331),(3,t104332),(7,t104333)])
theorem t65375_ok : checkTreeNode 11 72 9 [4,0,1,0,3,7,5,0,6,2] [] [] t65375 = true := by
  dsimp only [t65375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104330_ok,t104331_ok,t104332_ok,t104333_ok]
  decide +kernel
def t65374 : CertTree := (.conflictDup 0 2 8 10)
theorem t65374_ok : checkTreeNode 11 72 9 [4,6,1,0,3,0,5,0,8,2] [] [] t65374 = true := by
  decide +kernel
def t65373 : CertTree := (.branch false t104326 [(3,t104327),(5,t104328),(8,t104329)])
theorem t65373_ok : checkTreeNode 11 72 9 [4,6,1,0,3,0,5,8,0,2] [] [] t65373 = true := by
  dsimp only [t65373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104326_ok,t104327_ok,t104328_ok,t104329_ok]
  decide +kernel
def t65372 : CertTree := (.conflictDup 0 3 4 6)
theorem t65372_ok : checkTreeNode 11 72 9 [4,6,1,0,3,8,5,0,0,2] [] [] t65372 = true := by
  decide +kernel
def t65371 : CertTree := (.conflictDup 0 3 3 5)
theorem t65371_ok : checkTreeNode 11 72 9 [4,6,1,8,3,0,5,0,0,2] [] [] t65371 = true := by
  decide +kernel
def t65370 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65370_ok : checkTreeNode 11 72 9 [4,6,1,0,3,0,5,0,0,2] [8] [] t65370 = true := by
  decide +kernel
def t65369 : CertTree := (.advance 8 10 t104325)
theorem t65369_ok : checkTreeNode 11 72 9 [4,0,1,0,3,5,0,6,7,2] [] [] t65369 = true := by
  dsimp only [t65369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104325_ok]
  decide +kernel
def t65368 : CertTree := (.advance 8 10 t104324)
theorem t65368_ok : checkTreeNode 11 72 9 [4,0,1,0,3,5,6,0,7,2] [] [] t65368 = true := by
  dsimp only [t65368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104324_ok]
  decide +kernel
def t65367 : CertTree := (.conflictDup 0 3 8 10)
theorem t65367_ok : checkTreeNode 11 72 9 [4,5,1,0,3,0,0,7,8,2] [] [] t65367 = true := by
  decide +kernel
def t65366 : CertTree := (.advance 0 2 t104323)
theorem t65366_ok : checkTreeNode 11 72 9 [4,5,1,0,3,0,8,7,0,2] [] [] t65366 = true := by
  dsimp only [t65366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104323_ok]
  decide +kernel
def t65365 : CertTree := (.advance 0 2 t104322)
theorem t65365_ok : checkTreeNode 11 72 9 [4,5,1,0,3,8,0,7,0,2] [] [] t65365 = true := by
  dsimp only [t65365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104322_ok]
  decide +kernel
def t65364 : CertTree := (.conflictDup 0 2 2 4)
theorem t65364_ok : checkTreeNode 11 72 9 [4,5,1,8,3,0,0,7,0,2] [] [] t65364 = true := by
  decide +kernel
def t65363 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t65363_ok : checkTreeNode 11 72 9 [4,5,1,0,3,0,0,7,0,2] [8] [] t65363 = true := by
  decide +kernel
def t65362 : CertTree := (.conflictDup 0 3 8 10)
theorem t65362_ok : checkTreeNode 11 72 9 [4,5,1,0,3,0,7,0,8,2] [] [] t65362 = true := by
  decide +kernel
def t65361 : CertTree := (.advance 0 2 t104321)
theorem t65361_ok : checkTreeNode 11 72 9 [4,5,1,0,3,0,7,8,0,2] [] [] t65361 = true := by
  dsimp only [t65361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104321_ok]
  decide +kernel
def t65360 : CertTree := (.dual 4 [(1,p 0x5512107162906),(2,p 0x264210)] [])
theorem t65360_ok : checkTreeNode 11 72 9 [4,5,1,0,3,8,7,0,0,2] [] [] t65360 = true := by
  decide +kernel
def t65359 : CertTree := (.conflictDup 0 2 2 4)
theorem t65359_ok : checkTreeNode 11 72 9 [4,5,1,8,3,0,7,0,0,2] [] [] t65359 = true := by
  decide +kernel
def t65358 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t65358_ok : checkTreeNode 11 72 9 [4,5,1,0,3,0,7,0,0,2] [8] [] t65358 = true := by
  decide +kernel
def t34439 : CertTree := (.branch false t65393 [(1,t65394),(3,t65395),(5,t65396),(6,t65397)])
theorem t34439_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,0,6,5,2] [] [] t34439 = true := by
  dsimp only [t34439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65393_ok,t65394_ok,t65395_ok,t65396_ok,t65397_ok]
  decide +kernel
def t34438 : CertTree := (.branch false t65388 [(1,t65389),(3,t65390),(5,t65391),(7,t65392)])
theorem t34438_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,6,0,5,2] [] [] t34438 = true := by
  dsimp only [t34438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65388_ok,t65389_ok,t65390_ok,t65391_ok,t65392_ok]
  decide +kernel
def t34437 : CertTree := (.branch false t65383 [(1,t65384),(3,t65385),(6,t65386),(7,t65387)])
theorem t34437_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,0,0,5,2] [] [] t34437 = true := by
  dsimp only [t34437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65383_ok,t65384_ok,t65385_ok,t65386_ok,t65387_ok]
  decide +kernel
def t34436 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34436_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,7,5,6,2] [] [] t34436 = true := by
  decide +kernel
def t34435 : CertTree := (.advance 8 10 t65382)
theorem t34435_ok : checkTreeNode 11 72 8 [4,0,1,0,3,7,0,5,6,2] [] [] t34435 = true := by
  dsimp only [t34435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65382_ok]
  decide +kernel
def t34434 : CertTree := (.conflictDup 2 4 8 10)
theorem t34434_ok : checkTreeNode 11 72 8 [4,0,1,7,3,0,0,5,6,2] [] [] t34434 = true := by
  decide +kernel
def t34433 : CertTree := (.conflictDup 1 3 8 10)
theorem t34433_ok : checkTreeNode 11 72 8 [4,7,1,0,3,0,0,5,6,2] [] [] t34433 = true := by
  decide +kernel
def t34432 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t34432_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,0,5,6,2] [7] [] t34432 = true := by
  decide +kernel
def t34431 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34431_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,6,5,7,2] [] [] t34431 = true := by
  decide +kernel
def t34430 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34430_ok : checkTreeNode 11 72 8 [4,0,1,0,3,7,6,5,0,2] [] [] t34430 = true := by
  decide +kernel
def t34429 : CertTree := (.conflictDup 2 5 6 8)
theorem t34429_ok : checkTreeNode 11 72 8 [4,0,1,7,3,0,6,5,0,2] [] [] t34429 = true := by
  decide +kernel
def t34428 : CertTree := (.conflictDup 0 2 6 8)
theorem t34428_ok : checkTreeNode 11 72 8 [4,7,1,0,3,0,6,5,0,2] [] [] t34428 = true := by
  decide +kernel
def t34427 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t34427_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,6,5,0,2] [7] [] t34427 = true := by
  decide +kernel
def t34426 : CertTree := (.conflictDup 4 6 8 10)
theorem t34426_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,0,5,7,2] [] [] t34426 = true := by
  decide +kernel
def t34425 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34425_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,7,5,0,2] [] [] t34425 = true := by
  decide +kernel
def t34424 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t34424_ok : checkTreeNode 11 72 8 [4,0,1,7,3,6,0,5,0,2] [] [] t34424 = true := by
  decide +kernel
def t34423 : CertTree := (.advance 1 3 t65381)
theorem t34423_ok : checkTreeNode 11 72 8 [4,7,1,0,3,6,0,5,0,2] [] [] t34423 = true := by
  dsimp only [t34423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65381_ok]
  decide +kernel
def t34422 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34422_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,0,5,0,2] [7] [] t34422 = true := by
  decide +kernel
def t34421 : CertTree := (.branch false t65376 [(3,t65377),(5,t65378),(6,t65379),(8,t65380)])
theorem t34421_ok : checkTreeNode 11 72 8 [4,6,1,0,3,0,0,5,0,2] [] [] t34421 = true := by
  dsimp only [t34421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65376_ok,t65377_ok,t65378_ok,t65379_ok,t65380_ok]
  decide +kernel
def t34420 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t34420_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,5,7,6,2] [] [] t34420 = true := by
  decide +kernel
def t34419 : CertTree := (.advance 8 10 t65375)
theorem t34419_ok : checkTreeNode 11 72 8 [4,0,1,0,3,7,5,0,6,2] [] [] t34419 = true := by
  dsimp only [t34419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65375_ok]
  decide +kernel
def t34418 : CertTree := (.conflictDup 2 4 8 10)
theorem t34418_ok : checkTreeNode 11 72 8 [4,0,1,7,3,0,5,0,6,2] [] [] t34418 = true := by
  decide +kernel
def t34417 : CertTree := (.conflictDup 1 3 8 10)
theorem t34417_ok : checkTreeNode 11 72 8 [4,7,1,0,3,0,5,0,6,2] [] [] t34417 = true := by
  decide +kernel
def t34416 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t34416_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,5,0,6,2] [7] [] t34416 = true := by
  decide +kernel
def t34415 : CertTree := (.dual 9 [(1,p 0x98e628b1483121882),(1,p 0x78c628b14830e1882)] [])
theorem t34415_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,5,6,7,2] [] [] t34415 = true := by
  decide +kernel
def t34414 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34414_ok : checkTreeNode 11 72 8 [4,0,1,0,3,7,5,6,0,2] [] [] t34414 = true := by
  decide +kernel
def t34413 : CertTree := (.conflictDup 2 5 6 8)
theorem t34413_ok : checkTreeNode 11 72 8 [4,0,1,7,3,0,5,6,0,2] [] [] t34413 = true := by
  decide +kernel
def t34412 : CertTree := (.conflictDup 0 2 6 8)
theorem t34412_ok : checkTreeNode 11 72 8 [4,7,1,0,3,0,5,6,0,2] [] [] t34412 = true := by
  decide +kernel
def t34411 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t34411_ok : checkTreeNode 11 72 8 [4,0,1,0,3,0,5,6,0,2] [7] [] t34411 = true := by
  decide +kernel
def t34410 : CertTree := (.conflictDup 4 6 8 10)
theorem t34410_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,5,0,7,2] [] [] t34410 = true := by
  decide +kernel
def t34409 : CertTree := (.dual 9999 [(909,p 0x15292814938d1483122082),(909,p 0x15292812938b14830e1882),(227,p 0xe1882)] [])
theorem t34409_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,5,7,0,2] [] [] t34409 = true := by
  decide +kernel
def t34408 : CertTree := (.conflictDup 2 5 5 7)
theorem t34408_ok : checkTreeNode 11 72 8 [4,0,1,7,3,6,5,0,0,2] [] [] t34408 = true := by
  decide +kernel
def t34407 : CertTree := (.conflictDup 0 2 5 7)
theorem t34407_ok : checkTreeNode 11 72 8 [4,7,1,0,3,6,5,0,0,2] [] [] t34407 = true := by
  decide +kernel
def t34406 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34406_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,5,0,0,2] [7] [] t34406 = true := by
  decide +kernel
def t34405 : CertTree := (.branch false t65370 [(3,t65371),(5,t65372),(7,t65373),(8,t65374)])
theorem t34405_ok : checkTreeNode 11 72 8 [4,6,1,0,3,0,5,0,0,2] [] [] t34405 = true := by
  dsimp only [t34405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65370_ok,t65371_ok,t65372_ok,t65373_ok,t65374_ok]
  decide +kernel
def t34404 : CertTree := (.advance 4 6 t65369)
theorem t34404_ok : checkTreeNode 11 72 8 [4,0,1,0,3,5,0,6,7,2] [] [] t34404 = true := by
  dsimp only [t34404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65369_ok]
  decide +kernel
def t34403 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t34403_ok : checkTreeNode 11 72 8 [4,0,1,0,3,5,7,6,0,2] [] [] t34403 = true := by
  decide +kernel
def t34402 : CertTree := (.conflictDup 2 4 4 6)
theorem t34402_ok : checkTreeNode 11 72 8 [4,0,1,7,3,5,0,6,0,2] [] [] t34402 = true := by
  decide +kernel
def t34401 : CertTree := (.conflictDup 1 3 4 6)
theorem t34401_ok : checkTreeNode 11 72 8 [4,7,1,0,3,5,0,6,0,2] [] [] t34401 = true := by
  decide +kernel
def t34400 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t34400_ok : checkTreeNode 11 72 8 [4,0,1,0,3,5,0,6,0,2] [7] [] t34400 = true := by
  decide +kernel
def t34399 : CertTree := (.advance 4 6 t65368)
theorem t34399_ok : checkTreeNode 11 72 8 [4,0,1,0,3,5,6,0,7,2] [] [] t34399 = true := by
  dsimp only [t34399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65368_ok]
  decide +kernel
def t34398 : CertTree := (.dual 10006 [(455,p 0x54a4a0524e292614929120831a3082),(1363,p 0xa94940910830e1882)] [])
theorem t34398_ok : checkTreeNode 11 72 8 [4,0,1,0,3,5,6,7,0,2] [] [] t34398 = true := by
  decide +kernel
def t34397 : CertTree := (.conflictDup 2 5 5 7)
theorem t34397_ok : checkTreeNode 11 72 8 [4,0,1,7,3,5,6,0,0,2] [] [] t34397 = true := by
  decide +kernel
def t34396 : CertTree := (.conflictDup 0 2 5 7)
theorem t34396_ok : checkTreeNode 11 72 8 [4,7,1,0,3,5,6,0,0,2] [] [] t34396 = true := by
  decide +kernel
def t34395 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t34395_ok : checkTreeNode 11 72 8 [4,0,1,0,3,5,6,0,0,2] [7] [] t34395 = true := by
  decide +kernel
def t34394 : CertTree := (.conflictDup 0 2 8 10)
theorem t34394_ok : checkTreeNode 11 72 8 [4,5,1,0,3,0,0,0,7,2] [] [] t34394 = true := by
  decide +kernel
def t34393 : CertTree := (.branch false t65363 [(3,t65364),(5,t65365),(6,t65366),(8,t65367)])
theorem t34393_ok : checkTreeNode 11 72 8 [4,5,1,0,3,0,0,7,0,2] [] [] t34393 = true := by
  dsimp only [t34393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65363_ok,t65364_ok,t65365_ok,t65366_ok,t65367_ok]
  decide +kernel
def t34392 : CertTree := (.branch false t65358 [(3,t65359),(5,t65360),(7,t65361),(8,t65362)])
theorem t34392_ok : checkTreeNode 11 72 8 [4,5,1,0,3,0,7,0,0,2] [] [] t34392 = true := by
  dsimp only [t34392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65358_ok,t65359_ok,t65360_ok,t65361_ok,t65362_ok]
  decide +kernel
def t34391 : CertTree := (.conflictDup 0 3 4 6)
theorem t34391_ok : checkTreeNode 11 72 8 [4,5,1,0,3,7,0,0,0,2] [] [] t34391 = true := by
  decide +kernel
def t34390 : CertTree := (.conflictDup 0 3 3 5)
theorem t34390_ok : checkTreeNode 11 72 8 [4,5,1,7,3,0,0,0,0,2] [] [] t34390 = true := by
  decide +kernel
def t34389 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t34389_ok : checkTreeNode 11 72 8 [4,5,1,0,3,0,0,0,0,2] [7] [] t34389 = true := by
  decide +kernel
def t15259 : CertTree := (.advance 8 10 t34439)
theorem t15259_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,0,6,5,2] [] [] t15259 = true := by
  dsimp only [t15259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34439_ok]
  decide +kernel
def t15258 : CertTree := (.advance 8 10 t34438)
theorem t15258_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,6,0,5,2] [] [] t15258 = true := by
  dsimp only [t15258, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34438_ok]
  decide +kernel
def t15257 : CertTree := (.advance 8 10 t34437)
theorem t15257_ok : checkTreeNode 11 72 7 [4,0,1,0,3,6,0,0,5,2] [] [] t15257 = true := by
  dsimp only [t15257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34437_ok]
  decide +kernel
def t15256 : CertTree := (.conflictDup 2 4 8 10)
theorem t15256_ok : checkTreeNode 11 72 7 [4,0,1,6,3,0,0,0,5,2] [] [] t15256 = true := by
  decide +kernel
def t15255 : CertTree := (.conflictDup 1 3 8 10)
theorem t15255_ok : checkTreeNode 11 72 7 [4,6,1,0,3,0,0,0,5,2] [] [] t15255 = true := by
  decide +kernel
def t15254 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t15254_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,0,0,5,2] [6] [] t15254 = true := by
  decide +kernel
def t15253 : CertTree := (.branch false t34432 [(1,t34433),(3,t34434),(5,t34435),(6,t34436)])
theorem t15253_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,0,5,6,2] [] [] t15253 = true := by
  dsimp only [t15253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34432_ok,t34433_ok,t34434_ok,t34435_ok,t34436_ok]
  decide +kernel
def t15252 : CertTree := (.branch false t34427 [(1,t34428),(3,t34429),(5,t34430),(8,t34431)])
theorem t15252_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,6,5,0,2] [] [] t15252 = true := by
  dsimp only [t15252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34427_ok,t34428_ok,t34429_ok,t34430_ok,t34431_ok]
  decide +kernel
def t15251 : CertTree := (.branch false t34422 [(1,t34423),(3,t34424),(6,t34425),(8,t34426)])
theorem t15251_ok : checkTreeNode 11 72 7 [4,0,1,0,3,6,0,5,0,2] [] [] t15251 = true := by
  dsimp only [t15251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34422_ok,t34423_ok,t34424_ok,t34425_ok,t34426_ok]
  decide +kernel
def t15250 : CertTree := (.dual 10002 [(313,p 0xa949415548314398818c3162882),(937,p 0xa949415447314318818c3162882),(1875,p 0x4a52)] [])
theorem t15250_ok : checkTreeNode 11 72 7 [4,0,1,6,3,0,0,5,0,2] [] [] t15250 = true := by
  decide +kernel
def t15249 : CertTree := (.advance 1 3 t34421)
theorem t15249_ok : checkTreeNode 11 72 7 [4,6,1,0,3,0,0,5,0,2] [] [] t15249 = true := by
  dsimp only [t15249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34421_ok]
  decide +kernel
def t15248 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t15248_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,0,5,0,2] [6] [] t15248 = true := by
  decide +kernel
def t15247 : CertTree := (.branch false t34416 [(1,t34417),(3,t34418),(5,t34419),(7,t34420)])
theorem t15247_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,5,0,6,2] [] [] t15247 = true := by
  dsimp only [t15247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34416_ok,t34417_ok,t34418_ok,t34419_ok,t34420_ok]
  decide +kernel
def t15246 : CertTree := (.branch false t34411 [(1,t34412),(3,t34413),(5,t34414),(8,t34415)])
theorem t15246_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,5,6,0,2] [] [] t15246 = true := by
  dsimp only [t15246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34411_ok,t34412_ok,t34413_ok,t34414_ok,t34415_ok]
  decide +kernel
def t15245 : CertTree := (.branch false t34406 [(1,t34407),(3,t34408),(7,t34409),(8,t34410)])
theorem t15245_ok : checkTreeNode 11 72 7 [4,0,1,0,3,6,5,0,0,2] [] [] t15245 = true := by
  dsimp only [t15245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34406_ok,t34407_ok,t34408_ok,t34409_ok,t34410_ok]
  decide +kernel
def t15244 : CertTree := (.dual 8 [(1,p 0xaaa520e3c731439881cc3162882),(1,p 0xaa2420e)] [])
theorem t15244_ok : checkTreeNode 11 72 7 [4,0,1,6,3,0,5,0,0,2] [] [] t15244 = true := by
  decide +kernel
def t15243 : CertTree := (.advance 1 3 t34405)
theorem t15243_ok : checkTreeNode 11 72 7 [4,6,1,0,3,0,5,0,0,2] [] [] t15243 = true := by
  dsimp only [t15243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34405_ok]
  decide +kernel
def t15242 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t15242_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,5,0,0,2] [6] [] t15242 = true := by
  decide +kernel
def t15241 : CertTree := (.conflictDup 4 6 8 10)
theorem t15241_ok : checkTreeNode 11 72 7 [4,0,1,0,3,5,0,0,6,2] [] [] t15241 = true := by
  decide +kernel
def t15240 : CertTree := (.branch false t34400 [(1,t34401),(3,t34402),(6,t34403),(8,t34404)])
theorem t15240_ok : checkTreeNode 11 72 7 [4,0,1,0,3,5,0,6,0,2] [] [] t15240 = true := by
  dsimp only [t15240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34400_ok,t34401_ok,t34402_ok,t34403_ok,t34404_ok]
  decide +kernel
def t15239 : CertTree := (.branch false t34395 [(1,t34396),(3,t34397),(7,t34398),(8,t34399)])
theorem t15239_ok : checkTreeNode 11 72 7 [4,0,1,0,3,5,6,0,0,2] [] [] t15239 = true := by
  dsimp only [t15239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34395_ok,t34396_ok,t34397_ok,t34398_ok,t34399_ok]
  decide +kernel
def t15238 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t15238_ok : checkTreeNode 11 72 7 [4,0,1,6,3,5,0,0,0,2] [] [] t15238 = true := by
  decide +kernel
def t15237 : CertTree := (.dual 10000 [(909,p 0xaaa890730839468c41862082902),(1818,p 0xaa239ce),(2728,p 0x9a239ce)] [])
theorem t15237_ok : checkTreeNode 11 72 7 [4,6,1,0,3,5,0,0,0,2] [] [] t15237 = true := by
  decide +kernel
def t15236 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t15236_ok : checkTreeNode 11 72 7 [4,0,1,0,3,5,0,0,0,2] [6] [] t15236 = true := by
  decide +kernel
def t15235 : CertTree := (.branch false t34389 [(3,t34390),(5,t34391),(6,t34392),(7,t34393),(8,t34394)])
theorem t15235_ok : checkTreeNode 11 72 7 [4,5,1,0,3,0,0,0,0,2] [] [] t15235 = true := by
  dsimp only [t15235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t34389_ok,t34390_ok,t34391_ok,t34392_ok,t34393_ok,t34394_ok]
  decide +kernel
def t5186 : CertTree := (.branch false t15254 [(1,t15255),(3,t15256),(5,t15257),(6,t15258),(7,t15259)])
theorem t5186_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,0,0,5,2] [] [] t5186 = true := by
  dsimp only [t5186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15254_ok,t15255_ok,t15256_ok,t15257_ok,t15258_ok,t15259_ok]
  decide +kernel
def t5185 : CertTree := (.branch false t15248 [(1,t15249),(3,t15250),(5,t15251),(6,t15252),(8,t15253)])
theorem t5185_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,0,5,0,2] [] [] t5185 = true := by
  dsimp only [t5185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15248_ok,t15249_ok,t15250_ok,t15251_ok,t15252_ok,t15253_ok]
  decide +kernel
def t5184 : CertTree := (.branch false t15242 [(1,t15243),(3,t15244),(5,t15245),(7,t15246),(8,t15247)])
theorem t5184_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,5,0,0,2] [] [] t5184 = true := by
  dsimp only [t5184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15242_ok,t15243_ok,t15244_ok,t15245_ok,t15246_ok,t15247_ok]
  decide +kernel
def t5183 : CertTree := (.branch false t15236 [(1,t15237),(3,t15238),(6,t15239),(7,t15240),(8,t15241)])
theorem t5183_ok : checkTreeNode 11 72 6 [4,0,1,0,3,5,0,0,0,2] [] [] t5183 = true := by
  dsimp only [t5183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15236_ok,t15237_ok,t15238_ok,t15239_ok,t15240_ok,t15241_ok]
  decide +kernel
def t5182 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t5182_ok : checkTreeNode 11 72 6 [4,0,1,5,3,0,0,0,0,2] [] [] t5182 = true := by
  decide +kernel
def t5181 : CertTree := (.advance 1 3 t15235)
theorem t5181_ok : checkTreeNode 11 72 6 [4,5,1,0,3,0,0,0,0,2] [] [] t5181 = true := by
  dsimp only [t5181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t15235_ok]
  decide +kernel
def t5180 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t5180_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,0,0,0,2] [5] [] t5180 = true := by
  decide +kernel
def t1370 : CertTree := (.branch false t5180 [(1,t5181),(3,t5182),(5,t5183),(6,t5184),(7,t5185),(8,t5186)])
theorem t1370_ok : checkTreeNode 11 72 5 [4,0,1,0,3,0,0,0,0,2] [] [] t1370 = true := by
  dsimp only [t1370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5180_ok,t5181_ok,t5182_ok,t5183_ok,t5184_ok,t5185_ok,t5186_ok]
  decide +kernel
end Pure11L72
