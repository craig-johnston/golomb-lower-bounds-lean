import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206694 : CertTree := (.conflictDup 4 6 8 10)
theorem t206694_ok : checkTreeNode 11 72 13 [5,4,2,0,1,12,8,7,10,3] [] [] t206694 = true := by
  decide +kernel
def t206693 : CertTree := (.conflictDup 3 5 8 10)
theorem t206693_ok : checkTreeNode 11 72 13 [5,4,2,12,1,0,8,7,10,3] [] [] t206693 = true := by
  decide +kernel
def t206692 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206692_ok : checkTreeNode 11 72 13 [5,4,2,0,1,0,8,7,10,3] [12] [] t206692 = true := by
  decide +kernel
def t206691 : CertTree := (.conflictDup 4 6 8 10)
theorem t206691_ok : checkTreeNode 11 72 13 [5,4,2,0,1,12,7,8,10,3] [] [] t206691 = true := by
  decide +kernel
def t206690 : CertTree := (.conflictDup 3 5 8 10)
theorem t206690_ok : checkTreeNode 11 72 13 [5,4,2,12,1,0,7,8,10,3] [] [] t206690 = true := by
  decide +kernel
def t206689 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206689_ok : checkTreeNode 11 72 13 [5,4,2,0,1,0,7,8,10,3] [12] [] t206689 = true := by
  decide +kernel
def t206688 : CertTree := (.conflictDup 5 7 7 10)
theorem t206688_ok : checkTreeNode 11 72 13 [4,7,2,0,1,12,6,10,5,3] [] [] t206688 = true := by
  decide +kernel
def t206687 : CertTree := (.conflictDup 2 5 7 9)
theorem t206687_ok : checkTreeNode 11 72 13 [4,7,2,12,1,0,6,10,5,3] [] [] t206687 = true := by
  decide +kernel
def t206686 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206686_ok : checkTreeNode 11 72 13 [4,7,2,0,1,0,6,10,5,3] [12] [] t206686 = true := by
  decide +kernel
def t206685 : CertTree := (.conflictDup 4 7 7 9)
theorem t206685_ok : checkTreeNode 11 72 13 [4,9,2,0,1,6,10,12,5,3] [] [] t206685 = true := by
  decide +kernel
def t206684 : CertTree := (.conflictDup 0 2 3 5)
theorem t206684_ok : checkTreeNode 11 72 13 [4,9,2,12,1,6,10,0,5,3] [] [] t206684 = true := by
  decide +kernel
def t206683 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206683_ok : checkTreeNode 11 72 13 [4,9,2,0,1,6,10,0,5,3] [12] [] t206683 = true := by
  decide +kernel
def t206682 : CertTree := (.conflictDup 4 6 8 10)
theorem t206682_ok : checkTreeNode 11 72 13 [4,5,2,0,1,12,8,6,10,3] [] [] t206682 = true := by
  decide +kernel
def t206681 : CertTree := (.conflictDup 3 5 8 10)
theorem t206681_ok : checkTreeNode 11 72 13 [4,5,2,12,1,0,8,6,10,3] [] [] t206681 = true := by
  decide +kernel
def t206680 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206680_ok : checkTreeNode 11 72 13 [4,5,2,0,1,0,8,6,10,3] [12] [] t206680 = true := by
  decide +kernel
def t206679 : CertTree := (.conflictDup 4 6 8 10)
theorem t206679_ok : checkTreeNode 11 72 13 [4,5,2,0,1,12,6,8,10,3] [] [] t206679 = true := by
  decide +kernel
def t206678 : CertTree := (.conflictDup 3 5 8 10)
theorem t206678_ok : checkTreeNode 11 72 13 [4,5,2,12,1,0,6,8,10,3] [] [] t206678 = true := by
  decide +kernel
def t206677 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206677_ok : checkTreeNode 11 72 13 [4,5,2,0,1,0,6,8,10,3] [12] [] t206677 = true := by
  decide +kernel
def t182032 : CertTree := (.branch false t206692 [(3,t206693),(5,t206694)])
theorem t182032_ok : checkTreeNode 11 72 12 [5,4,2,0,1,0,8,7,10,3] [] [] t182032 = true := by
  dsimp only [t182032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206692_ok,t206693_ok,t206694_ok]
  decide +kernel
def t182031 : CertTree := (.branch false t206689 [(3,t206690),(5,t206691)])
theorem t182031_ok : checkTreeNode 11 72 12 [5,4,2,0,1,0,7,8,10,3] [] [] t182031 = true := by
  dsimp only [t182031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206689_ok,t206690_ok,t206691_ok]
  decide +kernel
def t182030 : CertTree := (.branch false t206686 [(3,t206687),(5,t206688)])
theorem t182030_ok : checkTreeNode 11 72 12 [4,7,2,0,1,0,6,10,5,3] [] [] t182030 = true := by
  dsimp only [t182030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206686_ok,t206687_ok,t206688_ok]
  decide +kernel
def t182029 : CertTree := (.branch false t206683 [(3,t206684),(7,t206685)])
theorem t182029_ok : checkTreeNode 11 72 12 [4,9,2,0,1,6,10,0,5,3] [] [] t182029 = true := by
  dsimp only [t182029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206683_ok,t206684_ok,t206685_ok]
  decide +kernel
def t182028 : CertTree := (.branch false t206680 [(3,t206681),(5,t206682)])
theorem t182028_ok : checkTreeNode 11 72 12 [4,5,2,0,1,0,8,6,10,3] [] [] t182028 = true := by
  dsimp only [t182028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206680_ok,t206681_ok,t206682_ok]
  decide +kernel
def t182027 : CertTree := (.branch false t206677 [(3,t206678),(5,t206679)])
theorem t182027_ok : checkTreeNode 11 72 12 [4,5,2,0,1,0,6,8,10,3] [] [] t182027 = true := by
  dsimp only [t182027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206677_ok,t206678_ok,t206679_ok]
  decide +kernel
def t148772 : CertTree := (.advance 0 3 t182032)
theorem t148772_ok : checkTreeNode 11 72 11 [5,4,2,0,1,0,8,7,10,3] [] [] t148772 = true := by
  dsimp only [t148772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182032_ok]
  decide +kernel
def t148771 : CertTree := (.conflictDup 0 3 4 6)
theorem t148771_ok : checkTreeNode 11 72 11 [5,4,2,0,1,10,8,7,0,3] [] [] t148771 = true := by
  decide +kernel
def t148770 : CertTree := (.conflictDup 0 3 3 5)
theorem t148770_ok : checkTreeNode 11 72 11 [5,4,2,10,1,0,8,7,0,3] [] [] t148770 = true := by
  decide +kernel
def t148769 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148769_ok : checkTreeNode 11 72 11 [5,4,2,0,1,0,8,7,0,3] [10] [] t148769 = true := by
  decide +kernel
def t148768 : CertTree := (.advance 0 3 t182031)
theorem t148768_ok : checkTreeNode 11 72 11 [5,4,2,0,1,0,7,8,10,3] [] [] t148768 = true := by
  dsimp only [t148768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182031_ok]
  decide +kernel
def t148767 : CertTree := (.conflictDup 0 3 4 6)
theorem t148767_ok : checkTreeNode 11 72 11 [5,4,2,0,1,10,7,8,0,3] [] [] t148767 = true := by
  decide +kernel
def t148766 : CertTree := (.conflictDup 0 3 3 5)
theorem t148766_ok : checkTreeNode 11 72 11 [5,4,2,10,1,0,7,8,0,3] [] [] t148766 = true := by
  decide +kernel
def t148765 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148765_ok : checkTreeNode 11 72 11 [5,4,2,0,1,0,7,8,0,3] [10] [] t148765 = true := by
  decide +kernel
def t148764 : CertTree := (.advance 0 2 t182030)
theorem t148764_ok : checkTreeNode 11 72 11 [4,7,2,0,1,0,6,10,5,3] [] [] t148764 = true := by
  dsimp only [t148764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182030_ok]
  decide +kernel
def t148763 : CertTree := (.conflictDup 0 2 4 6)
theorem t148763_ok : checkTreeNode 11 72 11 [4,7,2,0,1,10,6,0,5,3] [] [] t148763 = true := by
  decide +kernel
def t148762 : CertTree := (.conflictDup 0 2 3 5)
theorem t148762_ok : checkTreeNode 11 72 11 [4,7,2,10,1,0,6,0,5,3] [] [] t148762 = true := by
  decide +kernel
def t148761 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148761_ok : checkTreeNode 11 72 11 [4,7,2,0,1,0,6,0,5,3] [10] [] t148761 = true := by
  decide +kernel
def t148760 : CertTree := (.conflictDup 4 7 7 10)
theorem t148760_ok : checkTreeNode 11 72 11 [4,0,2,0,1,6,10,9,5,3] [] [] t148760 = true := by
  decide +kernel
def t148759 : CertTree := (.conflictDup 3 6 7 10)
theorem t148759_ok : checkTreeNode 11 72 11 [4,0,2,10,1,6,0,9,5,3] [] [] t148759 = true := by
  decide +kernel
def t148758 : CertTree := (.conflictDup 0 2 7 9)
theorem t148758_ok : checkTreeNode 11 72 11 [4,10,2,0,1,6,0,9,5,3] [] [] t148758 = true := by
  decide +kernel
def t148757 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148757_ok : checkTreeNode 11 72 11 [4,0,2,0,1,6,0,9,5,3] [10] [] t148757 = true := by
  decide +kernel
def t148756 : CertTree := (.conflictDup 5 7 7 9)
theorem t148756_ok : checkTreeNode 11 72 11 [4,0,2,0,1,6,9,10,5,3] [] [] t148756 = true := by
  decide +kernel
def t148755 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t148755_ok : checkTreeNode 11 72 11 [4,0,2,10,1,6,9,0,5,3] [] [] t148755 = true := by
  decide +kernel
def t148754 : CertTree := (.conflictDup 0 3 4 7)
theorem t148754_ok : checkTreeNode 11 72 11 [4,10,2,0,1,6,9,0,5,3] [] [] t148754 = true := by
  decide +kernel
def t148753 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t148753_ok : checkTreeNode 11 72 11 [4,0,2,0,1,6,9,0,5,3] [10] [] t148753 = true := by
  decide +kernel
def t148752 : CertTree := (.conflictDup 0 3 7 9)
theorem t148752_ok : checkTreeNode 11 72 11 [4,9,2,0,1,6,0,10,5,3] [] [] t148752 = true := by
  decide +kernel
def t148751 : CertTree := (.advance 1 3 t182029)
theorem t148751_ok : checkTreeNode 11 72 11 [4,9,2,0,1,6,10,0,5,3] [] [] t148751 = true := by
  dsimp only [t148751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182029_ok]
  decide +kernel
def t148750 : CertTree := (.conflictDup 1 3 3 5)
theorem t148750_ok : checkTreeNode 11 72 11 [4,9,2,10,1,6,0,0,5,3] [] [] t148750 = true := by
  decide +kernel
def t148749 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t148749_ok : checkTreeNode 11 72 11 [4,9,2,0,1,6,0,0,5,3] [10] [] t148749 = true := by
  decide +kernel
def t148748 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t148748_ok : checkTreeNode 11 72 11 [4,0,2,0,1,7,10,5,6,3] [] [] t148748 = true := by
  decide +kernel
def t148747 : CertTree := (.conflictDup 3 5 7 9)
theorem t148747_ok : checkTreeNode 11 72 11 [4,0,2,10,1,7,0,5,6,3] [] [] t148747 = true := by
  decide +kernel
def t148746 : CertTree := (.conflictDup 0 2 7 10)
theorem t148746_ok : checkTreeNode 11 72 11 [4,10,2,0,1,7,0,5,6,3] [] [] t148746 = true := by
  decide +kernel
def t148745 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148745_ok : checkTreeNode 11 72 11 [4,0,2,0,1,7,0,5,6,3] [10] [] t148745 = true := by
  decide +kernel
def t148744 : CertTree := (.conflictDup 0 3 8 10)
theorem t148744_ok : checkTreeNode 11 72 11 [4,7,2,0,1,5,0,8,10,3] [] [] t148744 = true := by
  decide +kernel
def t148743 : CertTree := (.dual 9997 [(714,p 0x2a5250292714930a49478e41862083102),(2857,p 0x4a52)] [])
theorem t148743_ok : checkTreeNode 11 72 11 [4,7,2,0,1,5,10,8,0,3] [] [] t148743 = true := by
  decide +kernel
def t148742 : CertTree := (.conflictDup 0 2 3 5)
theorem t148742_ok : checkTreeNode 11 72 11 [4,7,2,10,1,5,0,8,0,3] [] [] t148742 = true := by
  decide +kernel
def t148741 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t148741_ok : checkTreeNode 11 72 11 [4,7,2,0,1,5,0,8,0,3] [10] [] t148741 = true := by
  decide +kernel
def t148740 : CertTree := (.advance 0 3 t182028)
theorem t148740_ok : checkTreeNode 11 72 11 [4,5,2,0,1,0,8,6,10,3] [] [] t148740 = true := by
  dsimp only [t148740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182028_ok]
  decide +kernel
def t148739 : CertTree := (.conflictDup 0 3 4 6)
theorem t148739_ok : checkTreeNode 11 72 11 [4,5,2,0,1,10,8,6,0,3] [] [] t148739 = true := by
  decide +kernel
def t148738 : CertTree := (.conflictDup 0 3 3 5)
theorem t148738_ok : checkTreeNode 11 72 11 [4,5,2,10,1,0,8,6,0,3] [] [] t148738 = true := by
  decide +kernel
def t148737 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148737_ok : checkTreeNode 11 72 11 [4,5,2,0,1,0,8,6,0,3] [10] [] t148737 = true := by
  decide +kernel
def t148736 : CertTree := (.advance 0 3 t182027)
theorem t148736_ok : checkTreeNode 11 72 11 [4,5,2,0,1,0,6,8,10,3] [] [] t148736 = true := by
  dsimp only [t148736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182027_ok]
  decide +kernel
def t148735 : CertTree := (.conflictDup 0 3 4 6)
theorem t148735_ok : checkTreeNode 11 72 11 [4,5,2,0,1,10,6,8,0,3] [] [] t148735 = true := by
  decide +kernel
def t148734 : CertTree := (.conflictDup 0 3 3 5)
theorem t148734_ok : checkTreeNode 11 72 11 [4,5,2,10,1,0,6,8,0,3] [] [] t148734 = true := by
  decide +kernel
def t148733 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t148733_ok : checkTreeNode 11 72 11 [4,5,2,0,1,0,6,8,0,3] [10] [] t148733 = true := by
  decide +kernel
def t109438 : CertTree := (.branch false t148769 [(3,t148770),(5,t148771),(8,t148772)])
theorem t109438_ok : checkTreeNode 11 72 10 [5,4,2,0,1,0,8,7,0,3] [] [] t109438 = true := by
  dsimp only [t109438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148769_ok,t148770_ok,t148771_ok,t148772_ok]
  decide +kernel
def t109437 : CertTree := (.branch false t148765 [(3,t148766),(5,t148767),(8,t148768)])
theorem t109437_ok : checkTreeNode 11 72 10 [5,4,2,0,1,0,7,8,0,3] [] [] t109437 = true := by
  dsimp only [t109437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148765_ok,t148766_ok,t148767_ok,t148768_ok]
  decide +kernel
def t109436 : CertTree := (.branch false t148761 [(3,t148762),(5,t148763),(7,t148764)])
theorem t109436_ok : checkTreeNode 11 72 10 [4,7,2,0,1,0,6,0,5,3] [] [] t109436 = true := by
  dsimp only [t109436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148761_ok,t148762_ok,t148763_ok,t148764_ok]
  decide +kernel
def t109435 : CertTree := (.branch false t148757 [(1,t148758),(3,t148759),(6,t148760)])
theorem t109435_ok : checkTreeNode 11 72 10 [4,0,2,0,1,6,0,9,5,3] [] [] t109435 = true := by
  dsimp only [t109435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148757_ok,t148758_ok,t148759_ok,t148760_ok]
  decide +kernel
def t109434 : CertTree := (.branch false t148753 [(1,t148754),(3,t148755),(7,t148756)])
theorem t109434_ok : checkTreeNode 11 72 10 [4,0,2,0,1,6,9,0,5,3] [] [] t109434 = true := by
  dsimp only [t109434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148753_ok,t148754_ok,t148755_ok,t148756_ok]
  decide +kernel
def t109433 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t109433_ok : checkTreeNode 11 72 10 [4,0,2,9,1,6,0,0,5,3] [] [] t109433 = true := by
  decide +kernel
def t109432 : CertTree := (.branch false t148749 [(3,t148750),(6,t148751),(7,t148752)])
theorem t109432_ok : checkTreeNode 11 72 10 [4,9,2,0,1,6,0,0,5,3] [] [] t109432 = true := by
  dsimp only [t109432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148749_ok,t148750_ok,t148751_ok,t148752_ok]
  decide +kernel
def t109431 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109431_ok : checkTreeNode 11 72 10 [4,0,2,0,1,6,0,0,5,3] [9] [] t109431 = true := by
  decide +kernel
def t109430 : CertTree := (.branch false t148745 [(1,t148746),(3,t148747),(6,t148748)])
theorem t109430_ok : checkTreeNode 11 72 10 [4,0,2,0,1,7,0,5,6,3] [] [] t109430 = true := by
  dsimp only [t109430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148745_ok,t148746_ok,t148747_ok,t148748_ok]
  decide +kernel
def t109429 : CertTree := (.conflictDup 4 7 7 10)
theorem t109429_ok : checkTreeNode 11 72 10 [4,0,2,0,1,6,9,5,8,3] [] [] t109429 = true := by
  decide +kernel
def t109428 : CertTree := (.conflictDup 2 4 8 10)
theorem t109428_ok : checkTreeNode 11 72 10 [4,0,2,9,1,6,0,5,8,3] [] [] t109428 = true := by
  decide +kernel
def t109427 : CertTree := (.conflictDup 1 3 8 10)
theorem t109427_ok : checkTreeNode 11 72 10 [4,9,2,0,1,6,0,5,8,3] [] [] t109427 = true := by
  decide +kernel
def t109426 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109426_ok : checkTreeNode 11 72 10 [4,0,2,0,1,6,0,5,8,3] [9] [] t109426 = true := by
  decide +kernel
def t109425 : CertTree := (.conflictDup 0 2 8 10)
theorem t109425_ok : checkTreeNode 11 72 10 [4,8,2,0,1,6,0,5,9,3] [] [] t109425 = true := by
  decide +kernel
def t109424 : CertTree := (.conflictDup 0 3 6 8)
theorem t109424_ok : checkTreeNode 11 72 10 [4,8,2,0,1,6,9,5,0,3] [] [] t109424 = true := by
  decide +kernel
def t109423 : CertTree := (.conflictDup 1 3 3 5)
theorem t109423_ok : checkTreeNode 11 72 10 [4,8,2,9,1,6,0,5,0,3] [] [] t109423 = true := by
  decide +kernel
def t109422 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109422_ok : checkTreeNode 11 72 10 [4,8,2,0,1,6,0,5,0,3] [9] [] t109422 = true := by
  decide +kernel
def t109421 : CertTree := (.conflictDup 4 7 7 9)
theorem t109421_ok : checkTreeNode 11 72 10 [4,0,2,0,1,5,9,8,7,3] [] [] t109421 = true := by
  decide +kernel
def t109420 : CertTree := (.conflictDup 3 5 8 10)
theorem t109420_ok : checkTreeNode 11 72 10 [4,0,2,9,1,5,0,8,7,3] [] [] t109420 = true := by
  decide +kernel
def t109419 : CertTree := (.conflictDup 0 3 7 9)
theorem t109419_ok : checkTreeNode 11 72 10 [4,9,2,0,1,5,0,8,7,3] [] [] t109419 = true := by
  decide +kernel
def t109418 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109418_ok : checkTreeNode 11 72 10 [4,0,2,0,1,5,0,8,7,3] [9] [] t109418 = true := by
  decide +kernel
def t109417 : CertTree := (.conflictDup 4 7 7 9)
theorem t109417_ok : checkTreeNode 11 72 10 [4,0,2,0,1,5,9,7,8,3] [] [] t109417 = true := by
  decide +kernel
def t109416 : CertTree := (.conflictDup 2 4 8 10)
theorem t109416_ok : checkTreeNode 11 72 10 [4,0,2,9,1,5,0,7,8,3] [] [] t109416 = true := by
  decide +kernel
def t109415 : CertTree := (.conflictDup 1 3 8 10)
theorem t109415_ok : checkTreeNode 11 72 10 [4,9,2,0,1,5,0,7,8,3] [] [] t109415 = true := by
  decide +kernel
def t109414 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109414_ok : checkTreeNode 11 72 10 [4,0,2,0,1,5,0,7,8,3] [9] [] t109414 = true := by
  decide +kernel
def t109413 : CertTree := (.conflictDup 0 2 8 10)
theorem t109413_ok : checkTreeNode 11 72 10 [4,8,2,0,1,5,0,7,9,3] [] [] t109413 = true := by
  decide +kernel
def t109412 : CertTree := (.conflictDup 0 3 5 7)
theorem t109412_ok : checkTreeNode 11 72 10 [4,8,2,0,1,5,9,7,0,3] [] [] t109412 = true := by
  decide +kernel
def t109411 : CertTree := (.conflictDup 1 3 3 5)
theorem t109411_ok : checkTreeNode 11 72 10 [4,8,2,9,1,5,0,7,0,3] [] [] t109411 = true := by
  decide +kernel
def t109410 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t109410_ok : checkTreeNode 11 72 10 [4,8,2,0,1,5,0,7,0,3] [9] [] t109410 = true := by
  decide +kernel
def t109409 : CertTree := (.branch false t148741 [(3,t148742),(6,t148743),(8,t148744)])
theorem t109409_ok : checkTreeNode 11 72 10 [4,7,2,0,1,5,0,8,0,3] [] [] t109409 = true := by
  dsimp only [t109409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148741_ok,t148742_ok,t148743_ok,t148744_ok]
  decide +kernel
def t109408 : CertTree := (.branch false t148737 [(3,t148738),(5,t148739),(8,t148740)])
theorem t109408_ok : checkTreeNode 11 72 10 [4,5,2,0,1,0,8,6,0,3] [] [] t109408 = true := by
  dsimp only [t109408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148737_ok,t148738_ok,t148739_ok,t148740_ok]
  decide +kernel
def t109407 : CertTree := (.branch false t148733 [(3,t148734),(5,t148735),(8,t148736)])
theorem t109407_ok : checkTreeNode 11 72 10 [4,5,2,0,1,0,6,8,0,3] [] [] t109407 = true := by
  dsimp only [t109407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148733_ok,t148734_ok,t148735_ok,t148736_ok]
  decide +kernel
def t69814 : CertTree := (.conflictDup 0 2 8 10)
theorem t69814_ok : checkTreeNode 11 72 9 [7,4,2,0,1,0,5,0,8,3] [] [] t69814 = true := by
  decide +kernel
def t69813 : CertTree := (.conflictDup 0 3 6 8)
theorem t69813_ok : checkTreeNode 11 72 9 [7,4,2,0,1,0,5,8,0,3] [] [] t69813 = true := by
  decide +kernel
def t69812 : CertTree := (.conflictDup 0 3 5 7)
theorem t69812_ok : checkTreeNode 11 72 9 [7,4,2,0,1,8,5,0,0,3] [] [] t69812 = true := by
  decide +kernel
def t69811 : CertTree := (.conflictDup 0 2 2 5)
theorem t69811_ok : checkTreeNode 11 72 9 [7,4,2,8,1,0,5,0,0,3] [] [] t69811 = true := by
  decide +kernel
def t69810 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69810_ok : checkTreeNode 11 72 9 [7,4,2,0,1,0,5,0,0,3] [8] [] t69810 = true := by
  decide +kernel
def t69809 : CertTree := (.conflictDup 0 3 8 10)
theorem t69809_ok : checkTreeNode 11 72 9 [5,4,2,0,1,0,0,7,8,3] [] [] t69809 = true := by
  decide +kernel
def t69808 : CertTree := (.advance 0 2 t109438)
theorem t69808_ok : checkTreeNode 11 72 9 [5,4,2,0,1,0,8,7,0,3] [] [] t69808 = true := by
  dsimp only [t69808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109438_ok]
  decide +kernel
def t69807 : CertTree := (.conflictDup 0 2 4 6)
theorem t69807_ok : checkTreeNode 11 72 9 [5,4,2,0,1,8,0,7,0,3] [] [] t69807 = true := by
  decide +kernel
def t69806 : CertTree := (.conflictDup 0 2 3 5)
theorem t69806_ok : checkTreeNode 11 72 9 [5,4,2,8,1,0,0,7,0,3] [] [] t69806 = true := by
  decide +kernel
def t69805 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69805_ok : checkTreeNode 11 72 9 [5,4,2,0,1,0,0,7,0,3] [8] [] t69805 = true := by
  decide +kernel
def t69804 : CertTree := (.conflictDup 0 3 8 10)
theorem t69804_ok : checkTreeNode 11 72 9 [5,4,2,0,1,0,7,0,8,3] [] [] t69804 = true := by
  decide +kernel
def t69803 : CertTree := (.advance 0 2 t109437)
theorem t69803_ok : checkTreeNode 11 72 9 [5,4,2,0,1,0,7,8,0,3] [] [] t69803 = true := by
  dsimp only [t69803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109437_ok]
  decide +kernel
def t69802 : CertTree := (.conflictDup 0 2 4 6)
theorem t69802_ok : checkTreeNode 11 72 9 [5,4,2,0,1,8,7,0,0,3] [] [] t69802 = true := by
  decide +kernel
def t69801 : CertTree := (.conflictDup 0 2 3 5)
theorem t69801_ok : checkTreeNode 11 72 9 [5,4,2,8,1,0,7,0,0,3] [] [] t69801 = true := by
  decide +kernel
def t69800 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69800_ok : checkTreeNode 11 72 9 [5,4,2,0,1,0,7,0,0,3] [8] [] t69800 = true := by
  decide +kernel
def t69799 : CertTree := (.advance 1 3 t109436)
theorem t69799_ok : checkTreeNode 11 72 9 [4,7,2,0,1,0,6,0,5,3] [] [] t69799 = true := by
  dsimp only [t69799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109436_ok]
  decide +kernel
def t69798 : CertTree := (.branch false t109431 [(1,t109432),(3,t109433),(6,t109434),(7,t109435)])
theorem t69798_ok : checkTreeNode 11 72 9 [4,0,2,0,1,6,0,0,5,3] [] [] t69798 = true := by
  dsimp only [t69798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109431_ok,t109432_ok,t109433_ok,t109434_ok,t109435_ok]
  decide +kernel
def t69797 : CertTree := (.advance 8 10 t109430)
theorem t69797_ok : checkTreeNode 11 72 9 [4,0,2,0,1,7,0,5,6,3] [] [] t69797 = true := by
  dsimp only [t69797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109430_ok]
  decide +kernel
def t69796 : CertTree := (.branch false t109426 [(1,t109427),(3,t109428),(6,t109429)])
theorem t69796_ok : checkTreeNode 11 72 9 [4,0,2,0,1,6,0,5,8,3] [] [] t69796 = true := by
  dsimp only [t69796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109426_ok,t109427_ok,t109428_ok,t109429_ok]
  decide +kernel
def t69795 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69795_ok : checkTreeNode 11 72 9 [4,0,2,0,1,6,8,5,0,3] [] [] t69795 = true := by
  decide +kernel
def t69794 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t69794_ok : checkTreeNode 11 72 9 [4,0,2,8,1,6,0,5,0,3] [] [] t69794 = true := by
  decide +kernel
def t69793 : CertTree := (.branch false t109422 [(3,t109423),(6,t109424),(8,t109425)])
theorem t69793_ok : checkTreeNode 11 72 9 [4,8,2,0,1,6,0,5,0,3] [] [] t69793 = true := by
  dsimp only [t69793, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109422_ok,t109423_ok,t109424_ok,t109425_ok]
  decide +kernel
def t69792 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69792_ok : checkTreeNode 11 72 9 [4,0,2,0,1,6,0,5,0,3] [8] [] t69792 = true := by
  decide +kernel
def t69791 : CertTree := (.branch false t109418 [(1,t109419),(3,t109420),(6,t109421)])
theorem t69791_ok : checkTreeNode 11 72 9 [4,0,2,0,1,5,0,8,7,3] [] [] t69791 = true := by
  dsimp only [t69791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109418_ok,t109419_ok,t109420_ok,t109421_ok]
  decide +kernel
def t69790 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c831a2882),(385,p 0x25080e1882),(1538,p 0x1084)] [])
theorem t69790_ok : checkTreeNode 11 72 9 [4,0,2,0,1,5,8,0,7,3] [] [] t69790 = true := by
  decide +kernel
def t69789 : CertTree := (.conflictDup 2 4 8 10)
theorem t69789_ok : checkTreeNode 11 72 9 [4,0,2,8,1,5,0,0,7,3] [] [] t69789 = true := by
  decide +kernel
def t69788 : CertTree := (.conflictDup 1 3 8 10)
theorem t69788_ok : checkTreeNode 11 72 9 [4,8,2,0,1,5,0,0,7,3] [] [] t69788 = true := by
  decide +kernel
def t69787 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t69787_ok : checkTreeNode 11 72 9 [4,0,2,0,1,5,0,0,7,3] [8] [] t69787 = true := by
  decide +kernel
def t69786 : CertTree := (.branch false t109414 [(1,t109415),(3,t109416),(6,t109417)])
theorem t69786_ok : checkTreeNode 11 72 9 [4,0,2,0,1,5,0,7,8,3] [] [] t69786 = true := by
  dsimp only [t69786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109414_ok,t109415_ok,t109416_ok,t109417_ok]
  decide +kernel
def t69785 : CertTree := (.dual 80 [(2,p 0x54a4a0524e29261492911c831a3082),(10,p 0x15292812938d14830e1882),(5,p 0x29290e1882)] [])
theorem t69785_ok : checkTreeNode 11 72 9 [4,0,2,0,1,5,8,7,0,3] [] [] t69785 = true := by
  decide +kernel
def t69784 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t69784_ok : checkTreeNode 11 72 9 [4,0,2,8,1,5,0,7,0,3] [] [] t69784 = true := by
  decide +kernel
def t69783 : CertTree := (.branch false t109410 [(3,t109411),(6,t109412),(8,t109413)])
theorem t69783_ok : checkTreeNode 11 72 9 [4,8,2,0,1,5,0,7,0,3] [] [] t69783 = true := by
  dsimp only [t69783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109410_ok,t109411_ok,t109412_ok,t109413_ok]
  decide +kernel
def t69782 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t69782_ok : checkTreeNode 11 72 9 [4,0,2,0,1,5,0,7,0,3] [8] [] t69782 = true := by
  decide +kernel
def t69781 : CertTree := (.conflictDup 0 2 8 10)
theorem t69781_ok : checkTreeNode 11 72 9 [4,7,2,0,1,5,0,0,8,3] [] [] t69781 = true := by
  decide +kernel
def t69780 : CertTree := (.advance 1 3 t109409)
theorem t69780_ok : checkTreeNode 11 72 9 [4,7,2,0,1,5,0,8,0,3] [] [] t69780 = true := by
  dsimp only [t69780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109409_ok]
  decide +kernel
def t69779 : CertTree := (.conflictDup 0 3 5 7)
theorem t69779_ok : checkTreeNode 11 72 9 [4,7,2,0,1,5,8,0,0,3] [] [] t69779 = true := by
  decide +kernel
def t69778 : CertTree := (.conflictDup 1 3 3 5)
theorem t69778_ok : checkTreeNode 11 72 9 [4,7,2,8,1,5,0,0,0,3] [] [] t69778 = true := by
  decide +kernel
def t69777 : CertTree := (.dual 30 [(1,p 0xaaaa94730839478c41852082902),(2,p 0xaaaa90730739468a41842082102),(2,p 0x5553c73982908),(1,p 0x14948739c2108)] [])
theorem t69777_ok : checkTreeNode 11 72 9 [4,7,2,0,1,5,0,0,0,3] [8] [] t69777 = true := by
  decide +kernel
def t69776 : CertTree := (.conflictDup 0 3 8 10)
theorem t69776_ok : checkTreeNode 11 72 9 [4,5,2,0,1,0,0,6,8,3] [] [] t69776 = true := by
  decide +kernel
def t69775 : CertTree := (.advance 0 2 t109408)
theorem t69775_ok : checkTreeNode 11 72 9 [4,5,2,0,1,0,8,6,0,3] [] [] t69775 = true := by
  dsimp only [t69775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109408_ok]
  decide +kernel
def t69774 : CertTree := (.conflictDup 0 2 4 6)
theorem t69774_ok : checkTreeNode 11 72 9 [4,5,2,0,1,8,0,6,0,3] [] [] t69774 = true := by
  decide +kernel
def t69773 : CertTree := (.conflictDup 0 2 3 5)
theorem t69773_ok : checkTreeNode 11 72 9 [4,5,2,8,1,0,0,6,0,3] [] [] t69773 = true := by
  decide +kernel
def t69772 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t69772_ok : checkTreeNode 11 72 9 [4,5,2,0,1,0,0,6,0,3] [8] [] t69772 = true := by
  decide +kernel
def t69771 : CertTree := (.conflictDup 0 3 8 10)
theorem t69771_ok : checkTreeNode 11 72 9 [4,5,2,0,1,0,6,0,8,3] [] [] t69771 = true := by
  decide +kernel
def t69770 : CertTree := (.advance 0 2 t109407)
theorem t69770_ok : checkTreeNode 11 72 9 [4,5,2,0,1,0,6,8,0,3] [] [] t69770 = true := by
  dsimp only [t69770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109407_ok]
  decide +kernel
def t69769 : CertTree := (.conflictDup 0 2 4 6)
theorem t69769_ok : checkTreeNode 11 72 9 [4,5,2,0,1,8,6,0,0,3] [] [] t69769 = true := by
  decide +kernel
def t69768 : CertTree := (.conflictDup 0 2 3 5)
theorem t69768_ok : checkTreeNode 11 72 9 [4,5,2,8,1,0,6,0,0,3] [] [] t69768 = true := by
  decide +kernel
def t69767 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69767_ok : checkTreeNode 11 72 9 [4,5,2,0,1,0,6,0,0,3] [8] [] t69767 = true := by
  decide +kernel
def t37962 : CertTree := (.dual 10005 [(385,p 0x54a41ca94628f1c830e410b),(769,p 0x54a41c88e628b14830a4107)] [])
theorem t37962_ok : checkTreeNode 11 72 8 [0,4,2,0,1,0,5,0,7,3] [] [] t37962 = true := by
  decide +kernel
def t37961 : CertTree := (.dual 10002 [(833,p 0xa94940a49c890628d1483084109),(834,p 0xa94940a49c88e628b1483084107)] [])
theorem t37961_ok : checkTreeNode 11 72 8 [0,4,2,0,1,0,5,7,0,3] [] [] t37961 = true := by
  decide +kernel
def t37960 : CertTree := (.dual 10001 [(667,p 0xaaa520e210610828d14830a410b),(666,p 0x2aa92838b14830a4107),(1334,p 0xa908407),(666,p 0x3)] [])
theorem t37960_ok : checkTreeNode 11 72 8 [0,4,2,0,1,7,5,0,0,3] [] [] t37960 = true := by
  decide +kernel
def t37959 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t37959_ok : checkTreeNode 11 72 8 [0,4,2,7,1,0,5,0,0,3] [] [] t37959 = true := by
  decide +kernel
def t37958 : CertTree := (.branch false t69810 [(3,t69811),(5,t69812),(7,t69813),(8,t69814)])
theorem t37958_ok : checkTreeNode 11 72 8 [7,4,2,0,1,0,5,0,0,3] [] [] t37958 = true := by
  dsimp only [t37958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69810_ok,t69811_ok,t69812_ok,t69813_ok,t69814_ok]
  decide +kernel
def t37957 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t37957_ok : checkTreeNode 11 72 8 [0,4,2,0,1,0,5,0,0,3] [7] [] t37957 = true := by
  decide +kernel
def t37956 : CertTree := (.dual 10002 [(1667,p 0x2a89e398a2c520c2904),(3333,p 0x89e318c)] [])
theorem t37956_ok : checkTreeNode 11 72 8 [5,4,2,0,1,0,0,0,7,3] [] [] t37956 = true := by
  decide +kernel
def t37955 : CertTree := (.branch false t69805 [(3,t69806),(5,t69807),(6,t69808),(8,t69809)])
theorem t37955_ok : checkTreeNode 11 72 8 [5,4,2,0,1,0,0,7,0,3] [] [] t37955 = true := by
  dsimp only [t37955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69805_ok,t69806_ok,t69807_ok,t69808_ok,t69809_ok]
  decide +kernel
def t37954 : CertTree := (.branch false t69800 [(3,t69801),(5,t69802),(7,t69803),(8,t69804)])
theorem t37954_ok : checkTreeNode 11 72 8 [5,4,2,0,1,0,7,0,0,3] [] [] t37954 = true := by
  dsimp only [t37954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69800_ok,t69801_ok,t69802_ok,t69803_ok,t69804_ok]
  decide +kernel
def t37953 : CertTree := (.dual 9999 [(833,p 0xaaa990730839468c41862083102),(1667,p 0xaa239ce),(2500,p 0x9a239ce)] [])
theorem t37953_ok : checkTreeNode 11 72 8 [5,4,2,0,1,7,0,0,0,3] [] [] t37953 = true := by
  decide +kernel
def t37952 : CertTree := (.conflictDup 0 2 2 4)
theorem t37952_ok : checkTreeNode 11 72 8 [5,4,2,7,1,0,0,0,0,3] [] [] t37952 = true := by
  decide +kernel
def t37951 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37951_ok : checkTreeNode 11 72 8 [5,4,2,0,1,0,0,0,0,3] [7] [] t37951 = true := by
  decide +kernel
def t37950 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37950_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,7,6,5,3] [] [] t37950 = true := by
  decide +kernel
def t37949 : CertTree := (.conflictDup 4 6 8 10)
theorem t37949_ok : checkTreeNode 11 72 8 [4,0,2,0,1,7,0,6,5,3] [] [] t37949 = true := by
  decide +kernel
def t37948 : CertTree := (.conflictDup 3 5 8 10)
theorem t37948_ok : checkTreeNode 11 72 8 [4,0,2,7,1,0,0,6,5,3] [] [] t37948 = true := by
  decide +kernel
def t37947 : CertTree := (.conflictDup 0 2 7 9)
theorem t37947_ok : checkTreeNode 11 72 8 [4,7,2,0,1,0,0,6,5,3] [] [] t37947 = true := by
  decide +kernel
def t37946 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37946_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,0,6,5,3] [7] [] t37946 = true := by
  decide +kernel
def t37945 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37945_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,6,7,5,3] [] [] t37945 = true := by
  decide +kernel
def t37944 : CertTree := (.conflictDup 4 6 8 10)
theorem t37944_ok : checkTreeNode 11 72 8 [4,0,2,0,1,7,6,0,5,3] [] [] t37944 = true := by
  decide +kernel
def t37943 : CertTree := (.conflictDup 3 5 8 10)
theorem t37943_ok : checkTreeNode 11 72 8 [4,0,2,7,1,0,6,0,5,3] [] [] t37943 = true := by
  decide +kernel
def t37942 : CertTree := (.advance 8 10 t69799)
theorem t37942_ok : checkTreeNode 11 72 8 [4,7,2,0,1,0,6,0,5,3] [] [] t37942 = true := by
  dsimp only [t37942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69799_ok]
  decide +kernel
def t37941 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37941_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,6,0,5,3] [7] [] t37941 = true := by
  decide +kernel
def t37940 : CertTree := (.advance 8 10 t69798)
theorem t37940_ok : checkTreeNode 11 72 8 [4,0,2,0,1,6,0,0,5,3] [] [] t37940 = true := by
  dsimp only [t37940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69798_ok]
  decide +kernel
def t37939 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37939_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,7,5,6,3] [] [] t37939 = true := by
  decide +kernel
def t37938 : CertTree := (.advance 4 6 t69797)
theorem t37938_ok : checkTreeNode 11 72 8 [4,0,2,0,1,7,0,5,6,3] [] [] t37938 = true := by
  dsimp only [t37938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69797_ok]
  decide +kernel
def t37937 : CertTree := (.conflictDup 2 4 8 10)
theorem t37937_ok : checkTreeNode 11 72 8 [4,0,2,7,1,0,0,5,6,3] [] [] t37937 = true := by
  decide +kernel
def t37936 : CertTree := (.conflictDup 1 3 8 10)
theorem t37936_ok : checkTreeNode 11 72 8 [4,7,2,0,1,0,0,5,6,3] [] [] t37936 = true := by
  decide +kernel
def t37935 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37935_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,0,5,6,3] [7] [] t37935 = true := by
  decide +kernel
def t37934 : CertTree := (.branch false t69792 [(1,t69793),(3,t69794),(6,t69795),(8,t69796)])
theorem t37934_ok : checkTreeNode 11 72 8 [4,0,2,0,1,6,0,5,0,3] [] [] t37934 = true := by
  dsimp only [t37934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69792_ok,t69793_ok,t69794_ok,t69795_ok,t69796_ok]
  decide +kernel
def t37933 : CertTree := (.conflictDup 0 2 8 10)
theorem t37933_ok : checkTreeNode 11 72 8 [4,6,2,0,1,0,0,5,7,3] [] [] t37933 = true := by
  decide +kernel
def t37932 : CertTree := (.conflictDup 0 3 6 8)
theorem t37932_ok : checkTreeNode 11 72 8 [4,6,2,0,1,0,7,5,0,3] [] [] t37932 = true := by
  decide +kernel
def t37931 : CertTree := (.conflictDup 1 3 4 6)
theorem t37931_ok : checkTreeNode 11 72 8 [4,6,2,0,1,7,0,5,0,3] [] [] t37931 = true := by
  decide +kernel
def t37930 : CertTree := (.conflictDup 1 3 3 5)
theorem t37930_ok : checkTreeNode 11 72 8 [4,6,2,7,1,0,0,5,0,3] [] [] t37930 = true := by
  decide +kernel
def t37929 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t37929_ok : checkTreeNode 11 72 8 [4,6,2,0,1,0,0,5,0,3] [7] [] t37929 = true := by
  decide +kernel
def t37928 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37928_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,5,7,6,3] [] [] t37928 = true := by
  decide +kernel
def t37927 : CertTree := (.dual 9998 [(385,p 0x2a520e290614828f1c831a3082),(384,p 0x2a520e290614828f1c83162882),(769,p 0x21080e1882)] [])
theorem t37927_ok : checkTreeNode 11 72 8 [4,0,2,0,1,7,5,0,6,3] [] [] t37927 = true := by
  decide +kernel
def t37926 : CertTree := (.conflictDup 2 4 8 10)
theorem t37926_ok : checkTreeNode 11 72 8 [4,0,2,7,1,0,5,0,6,3] [] [] t37926 = true := by
  decide +kernel
def t37925 : CertTree := (.conflictDup 1 3 8 10)
theorem t37925_ok : checkTreeNode 11 72 8 [4,7,2,0,1,0,5,0,6,3] [] [] t37925 = true := by
  decide +kernel
def t37924 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37924_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,5,0,6,3] [7] [] t37924 = true := by
  decide +kernel
def t37923 : CertTree := (.conflictDup 0 2 8 10)
theorem t37923_ok : checkTreeNode 11 72 8 [4,6,2,0,1,0,5,0,7,3] [] [] t37923 = true := by
  decide +kernel
def t37922 : CertTree := (.conflictDup 0 3 6 8)
theorem t37922_ok : checkTreeNode 11 72 8 [4,6,2,0,1,0,5,7,0,3] [] [] t37922 = true := by
  decide +kernel
def t37921 : CertTree := (.conflictDup 0 3 5 7)
theorem t37921_ok : checkTreeNode 11 72 8 [4,6,2,0,1,7,5,0,0,3] [] [] t37921 = true := by
  decide +kernel
def t37920 : CertTree := (.conflictDup 1 3 3 5)
theorem t37920_ok : checkTreeNode 11 72 8 [4,6,2,7,1,0,5,0,0,3] [] [] t37920 = true := by
  decide +kernel
def t37919 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t37919_ok : checkTreeNode 11 72 8 [4,6,2,0,1,0,5,0,0,3] [7] [] t37919 = true := by
  decide +kernel
def t37918 : CertTree := (.branch false t69787 [(1,t69788),(3,t69789),(6,t69790),(7,t69791)])
theorem t37918_ok : checkTreeNode 11 72 8 [4,0,2,0,1,5,0,0,7,3] [] [] t37918 = true := by
  dsimp only [t37918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69787_ok,t69788_ok,t69789_ok,t69790_ok,t69791_ok]
  decide +kernel
def t37917 : CertTree := (.branch false t69782 [(1,t69783),(3,t69784),(6,t69785),(8,t69786)])
theorem t37917_ok : checkTreeNode 11 72 8 [4,0,2,0,1,5,0,7,0,3] [] [] t37917 = true := by
  dsimp only [t37917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69782_ok,t69783_ok,t69784_ok,t69785_ok,t69786_ok]
  decide +kernel
def t37916 : CertTree := (.dual 9996 [(616,p 0xaaa520e290614828f1c831a3082),(274,p 0xaaa4a0e210610828d14830e1882),(685,p 0x1521080e1882)] [])
theorem t37916_ok : checkTreeNode 11 72 8 [4,0,2,0,1,5,7,0,0,3] [] [] t37916 = true := by
  decide +kernel
def t37915 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t37915_ok : checkTreeNode 11 72 8 [4,0,2,7,1,5,0,0,0,3] [] [] t37915 = true := by
  decide +kernel
def t37914 : CertTree := (.branch false t69777 [(3,t69778),(6,t69779),(7,t69780),(8,t69781)])
theorem t37914_ok : checkTreeNode 11 72 8 [4,7,2,0,1,5,0,0,0,3] [] [] t37914 = true := by
  dsimp only [t37914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69777_ok,t69778_ok,t69779_ok,t69780_ok,t69781_ok]
  decide +kernel
def t37913 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t37913_ok : checkTreeNode 11 72 8 [4,0,2,0,1,5,0,0,0,3] [7] [] t37913 = true := by
  decide +kernel
def t37912 : CertTree := (.branch false t69772 [(3,t69773),(5,t69774),(6,t69775),(8,t69776)])
theorem t37912_ok : checkTreeNode 11 72 8 [4,5,2,0,1,0,0,6,0,3] [] [] t37912 = true := by
  dsimp only [t37912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69772_ok,t69773_ok,t69774_ok,t69775_ok,t69776_ok]
  decide +kernel
def t37911 : CertTree := (.branch false t69767 [(3,t69768),(5,t69769),(7,t69770),(8,t69771)])
theorem t37911_ok : checkTreeNode 11 72 8 [4,5,2,0,1,0,6,0,0,3] [] [] t37911 = true := by
  dsimp only [t37911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69767_ok,t69768_ok,t69769_ok,t69770_ok,t69771_ok]
  decide +kernel
def t17919 : CertTree := (.branch false t37957 [(0,t37958),(3,t37959),(5,t37960),(7,t37961),(8,t37962)])
theorem t17919_ok : checkTreeNode 11 72 7 [0,4,2,0,1,0,5,0,0,3] [] [] t17919 = true := by
  dsimp only [t17919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37957_ok,t37958_ok,t37959_ok,t37960_ok,t37961_ok,t37962_ok]
  decide +kernel
def t17918 : CertTree := (.branch false t37951 [(3,t37952),(5,t37953),(6,t37954),(7,t37955),(8,t37956)])
theorem t17918_ok : checkTreeNode 11 72 7 [5,4,2,0,1,0,0,0,0,3] [] [] t17918 = true := by
  dsimp only [t17918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37951_ok,t37952_ok,t37953_ok,t37954_ok,t37955_ok,t37956_ok]
  decide +kernel
def t17917 : CertTree := (.branch false t37946 [(1,t37947),(3,t37948),(5,t37949),(6,t37950)])
theorem t17917_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,0,6,5,3] [] [] t17917 = true := by
  dsimp only [t17917, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37946_ok,t37947_ok,t37948_ok,t37949_ok,t37950_ok]
  decide +kernel
def t17916 : CertTree := (.branch false t37941 [(1,t37942),(3,t37943),(5,t37944),(7,t37945)])
theorem t17916_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,6,0,5,3] [] [] t17916 = true := by
  dsimp only [t17916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37941_ok,t37942_ok,t37943_ok,t37944_ok,t37945_ok]
  decide +kernel
def t17915 : CertTree := (.advance 4 6 t37940)
theorem t17915_ok : checkTreeNode 11 72 7 [4,0,2,0,1,6,0,0,5,3] [] [] t17915 = true := by
  dsimp only [t17915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37940_ok]
  decide +kernel
def t17914 : CertTree := (.conflictDup 2 4 8 10)
theorem t17914_ok : checkTreeNode 11 72 7 [4,0,2,6,1,0,0,0,5,3] [] [] t17914 = true := by
  decide +kernel
def t17913 : CertTree := (.conflictDup 1 3 8 10)
theorem t17913_ok : checkTreeNode 11 72 7 [4,6,2,0,1,0,0,0,5,3] [] [] t17913 = true := by
  decide +kernel
def t17912 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17912_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,0,0,5,3] [6] [] t17912 = true := by
  decide +kernel
def t17911 : CertTree := (.branch false t37935 [(1,t37936),(3,t37937),(5,t37938),(6,t37939)])
theorem t17911_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,0,5,6,3] [] [] t17911 = true := by
  dsimp only [t17911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37935_ok,t37936_ok,t37937_ok,t37938_ok,t37939_ok]
  decide +kernel
def t17910 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17910_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,6,5,0,3] [] [] t17910 = true := by
  decide +kernel
def t17909 : CertTree := (.advance 4 6 t37934)
theorem t17909_ok : checkTreeNode 11 72 7 [4,0,2,0,1,6,0,5,0,3] [] [] t17909 = true := by
  dsimp only [t17909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37934_ok]
  decide +kernel
def t17908 : CertTree := (.dual 20 [(2,p 0xa949415448314398818c3162882),(1,p 0x2a525044d18c50e1882),(4,p 0x4a52)] [])
theorem t17908_ok : checkTreeNode 11 72 7 [4,0,2,6,1,0,0,5,0,3] [] [] t17908 = true := by
  decide +kernel
def t17907 : CertTree := (.branch false t37929 [(3,t37930),(5,t37931),(6,t37932),(8,t37933)])
theorem t17907_ok : checkTreeNode 11 72 7 [4,6,2,0,1,0,0,5,0,3] [] [] t17907 = true := by
  dsimp only [t17907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37929_ok,t37930_ok,t37931_ok,t37932_ok,t37933_ok]
  decide +kernel
def t17906 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t17906_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,0,5,0,3] [6] [] t17906 = true := by
  decide +kernel
def t17905 : CertTree := (.branch false t37924 [(1,t37925),(3,t37926),(5,t37927),(7,t37928)])
theorem t17905_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,5,0,6,3] [] [] t17905 = true := by
  dsimp only [t17905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37924_ok,t37925_ok,t37926_ok,t37927_ok,t37928_ok]
  decide +kernel
def t17904 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t17904_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,5,6,0,3] [] [] t17904 = true := by
  decide +kernel
def t17903 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t17903_ok : checkTreeNode 11 72 7 [4,0,2,0,1,6,5,0,0,3] [] [] t17903 = true := by
  decide +kernel
def t17902 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t17902_ok : checkTreeNode 11 72 7 [4,0,2,6,1,0,5,0,0,3] [] [] t17902 = true := by
  decide +kernel
def t17901 : CertTree := (.branch false t37919 [(3,t37920),(5,t37921),(7,t37922),(8,t37923)])
theorem t17901_ok : checkTreeNode 11 72 7 [4,6,2,0,1,0,5,0,0,3] [] [] t17901 = true := by
  dsimp only [t17901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37919_ok,t37920_ok,t37921_ok,t37922_ok,t37923_ok]
  decide +kernel
def t17900 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t17900_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,5,0,0,3] [6] [] t17900 = true := by
  decide +kernel
def t17899 : CertTree := (.branch false t37913 [(1,t37914),(3,t37915),(6,t37916),(7,t37917),(8,t37918)])
theorem t17899_ok : checkTreeNode 11 72 7 [4,0,2,0,1,5,0,0,0,3] [] [] t17899 = true := by
  dsimp only [t17899, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37913_ok,t37914_ok,t37915_ok,t37916_ok,t37917_ok,t37918_ok]
  decide +kernel
def t17898 : CertTree := (.conflictDup 0 2 8 10)
theorem t17898_ok : checkTreeNode 11 72 7 [4,5,2,0,1,0,0,0,6,3] [] [] t17898 = true := by
  decide +kernel
def t17897 : CertTree := (.advance 1 3 t37912)
theorem t17897_ok : checkTreeNode 11 72 7 [4,5,2,0,1,0,0,6,0,3] [] [] t17897 = true := by
  dsimp only [t17897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37912_ok]
  decide +kernel
def t17896 : CertTree := (.advance 1 3 t37911)
theorem t17896_ok : checkTreeNode 11 72 7 [4,5,2,0,1,0,6,0,0,3] [] [] t17896 = true := by
  dsimp only [t17896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37911_ok]
  decide +kernel
def t17895 : CertTree := (.conflictDup 1 3 4 6)
theorem t17895_ok : checkTreeNode 11 72 7 [4,5,2,0,1,6,0,0,0,3] [] [] t17895 = true := by
  decide +kernel
def t17894 : CertTree := (.conflictDup 1 3 3 5)
theorem t17894_ok : checkTreeNode 11 72 7 [4,5,2,6,1,0,0,0,0,3] [] [] t17894 = true := by
  decide +kernel
def t17893 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t17893_ok : checkTreeNode 11 72 7 [4,5,2,0,1,0,0,0,0,3] [6] [] t17893 = true := by
  decide +kernel
def t6433 : CertTree := (.dual 10002 [(1667,p 0xaa678e628b14830a4107),(1666,p 0x89e68c6287)] [])
theorem t6433_ok : checkTreeNode 11 72 6 [0,4,2,0,1,0,0,0,5,3] [] [] t6433 = true := by
  decide +kernel
def t6432 : CertTree := (.dual 10 [(1,p 0x1529282a890628d18830a410b),(1,p 0x1529282268c6287),(2,p 0x3)] [])
theorem t6432_ok : checkTreeNode 11 72 6 [0,4,2,0,1,0,0,5,0,3] [] [] t6432 = true := by
  decide +kernel
def t6431 : CertTree := (.advance 1 3 t17919)
theorem t6431_ok : checkTreeNode 11 72 6 [0,4,2,0,1,0,5,0,0,3] [] [] t6431 = true := by
  dsimp only [t6431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17919_ok]
  decide +kernel
def t6430 : CertTree := (.conflictDup 1 3 4 6)
theorem t6430_ok : checkTreeNode 11 72 6 [0,4,2,0,1,5,0,0,0,3] [] [] t6430 = true := by
  decide +kernel
def t6429 : CertTree := (.conflictDup 1 3 3 5)
theorem t6429_ok : checkTreeNode 11 72 6 [0,4,2,5,1,0,0,0,0,3] [] [] t6429 = true := by
  decide +kernel
def t6428 : CertTree := (.advance 1 3 t17918)
theorem t6428_ok : checkTreeNode 11 72 6 [5,4,2,0,1,0,0,0,0,3] [] [] t6428 = true := by
  dsimp only [t6428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17918_ok]
  decide +kernel
def t6427 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f18830a410b),(2,p 0x2aaaa88e628d1483084109),(2,p 0x5553cf18c50a4207),(1,p 0x14948f18c6084205),(9,p 0x3)] [])
theorem t6427_ok : checkTreeNode 11 72 6 [0,4,2,0,1,0,0,0,0,3] [5] [] t6427 = true := by
  decide +kernel
def t6426 : CertTree := (.branch false t17912 [(1,t17913),(3,t17914),(5,t17915),(6,t17916),(7,t17917)])
theorem t6426_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,0,0,5,3] [] [] t6426 = true := by
  dsimp only [t6426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17912_ok,t17913_ok,t17914_ok,t17915_ok,t17916_ok,t17917_ok]
  decide +kernel
def t6425 : CertTree := (.branch false t17906 [(1,t17907),(3,t17908),(5,t17909),(6,t17910),(8,t17911)])
theorem t6425_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,0,5,0,3] [] [] t6425 = true := by
  dsimp only [t6425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17906_ok,t17907_ok,t17908_ok,t17909_ok,t17910_ok,t17911_ok]
  decide +kernel
def t6424 : CertTree := (.branch false t17900 [(1,t17901),(3,t17902),(5,t17903),(7,t17904),(8,t17905)])
theorem t6424_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,5,0,0,3] [] [] t6424 = true := by
  dsimp only [t6424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17900_ok,t17901_ok,t17902_ok,t17903_ok,t17904_ok,t17905_ok]
  decide +kernel
def t6423 : CertTree := (.advance 4 6 t17899)
theorem t6423_ok : checkTreeNode 11 72 6 [4,0,2,0,1,5,0,0,0,3] [] [] t6423 = true := by
  dsimp only [t6423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17899_ok]
  decide +kernel
def t6422 : CertTree := (.dual 10000 [(312,p 0x15555548314398818c3162882),(938,p 0x155553c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t6422_ok : checkTreeNode 11 72 6 [4,0,2,5,1,0,0,0,0,3] [] [] t6422 = true := by
  decide +kernel
def t6421 : CertTree := (.branch false t17893 [(3,t17894),(5,t17895),(6,t17896),(7,t17897),(8,t17898)])
theorem t6421_ok : checkTreeNode 11 72 6 [4,5,2,0,1,0,0,0,0,3] [] [] t6421 = true := by
  dsimp only [t6421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17893_ok,t17894_ok,t17895_ok,t17896_ok,t17897_ok,t17898_ok]
  decide +kernel
def t6420 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f1883162882),(2,p 0x2aaaa88e628d1483122082),(2,p 0xaaa79e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t6420_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,0,0,0,3] [5] [] t6420 = true := by
  decide +kernel
def t1809 : CertTree := (.dual 9998 [(714,p 0x2aaaa51cc28e51e390634d),(1429,p 0x2a42101c3)] [])
theorem t1809_ok : checkTreeNode 11 72 5 [0,0,2,0,1,4,0,0,0,3] [] [] t1809 = true := by
  decide +kernel
def t1808 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628731031862cb),(2,p 0x155554473143188249),(2,p 0xaaa79e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t1808_ok : checkTreeNode 11 72 5 [0,0,2,4,1,0,0,0,0,3] [] [] t1808 = true := by
  decide +kernel
def t1807 : CertTree := (.branch false t6427 [(0,t6428),(3,t6429),(5,t6430),(6,t6431),(7,t6432),(8,t6433)])
theorem t1807_ok : checkTreeNode 11 72 5 [0,4,2,0,1,0,0,0,0,3] [] [] t1807 = true := by
  dsimp only [t1807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6427_ok,t6428_ok,t6429_ok,t6430_ok,t6431_ok,t6432_ok,t6433_ok]
  decide +kernel
def t1806 : CertTree := (.branch false t6420 [(1,t6421),(3,t6422),(5,t6423),(6,t6424),(7,t6425),(8,t6426)])
theorem t1806_ok : checkTreeNode 11 72 5 [4,0,2,0,1,0,0,0,0,3] [] [] t1806 = true := by
  dsimp only [t1806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6420_ok,t6421_ok,t6422_ok,t6423_ok,t6424_ok,t6425_ok,t6426_ok]
  decide +kernel
end Pure11L72
