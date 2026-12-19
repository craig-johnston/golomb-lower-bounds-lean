import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203465 : CertTree := (.conflictDup 4 7 7 10)
theorem t203465_ok : checkTreeNode 11 72 13 [5,9,1,0,11,6,2,12,3,4] [] [] t203465 = true := by
  decide +kernel
def t203464 : CertTree := (.dual 9 [(1,p 0x54a41c520c)] [])
theorem t203464_ok : checkTreeNode 11 72 13 [5,9,1,12,11,6,2,0,3,4] [] [] t203464 = true := by
  decide +kernel
def t203463 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t203463_ok : checkTreeNode 11 72 13 [5,9,1,0,11,6,2,0,3,4] [12] [] t203463 = true := by
  decide +kernel
def t177421 : CertTree := (.conflictDup 0 2 7 9)
theorem t177421_ok : checkTreeNode 11 72 12 [5,9,1,0,0,6,2,11,3,4] [] [] t177421 = true := by
  decide +kernel
def t177420 : CertTree := (.branch false t203463 [(3,t203464),(7,t203465)])
theorem t177420_ok : checkTreeNode 11 72 12 [5,9,1,0,11,6,2,0,3,4] [] [] t177420 = true := by
  dsimp only [t177420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203463_ok,t203464_ok,t203465_ok]
  decide +kernel
def t177419 : CertTree := (.dual 10001 [(857,p 0xa94838a41878e520728c2944),(286,p 0x54a41c4a0c3c52902946)] [])
theorem t177419_ok : checkTreeNode 11 72 12 [5,9,1,11,0,6,2,0,3,4] [] [] t177419 = true := by
  decide +kernel
def t177418 : CertTree := (.dual 30 [(1,p 0x2a520e29062278c41852082902),(2,p 0x2a520e21061e68a41842082102),(2,p 0x29081a2908),(1,p 0x162108)] [])
theorem t177418_ok : checkTreeNode 11 72 12 [5,9,1,0,0,6,2,0,3,4] [11] [] t177418 = true := by
  decide +kernel
def t177417 : CertTree := (.conflictDup 4 7 7 10)
theorem t177417_ok : checkTreeNode 11 72 12 [5,8,1,0,6,10,2,11,3,4] [] [] t177417 = true := by
  decide +kernel
def t177416 : CertTree := (.conflictDup 2 4 5 7)
theorem t177416_ok : checkTreeNode 11 72 12 [5,8,1,11,6,10,2,0,3,4] [] [] t177416 = true := by
  decide +kernel
def t177415 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t177415_ok : checkTreeNode 11 72 12 [5,8,1,0,6,10,2,0,3,4] [11] [] t177415 = true := by
  decide +kernel
def t143114 : CertTree := (.conflictDup 0 3 6 9)
theorem t143114_ok : checkTreeNode 11 72 11 [6,8,1,0,5,0,2,10,3,4] [] [] t143114 = true := by
  decide +kernel
def t143113 : CertTree := (.conflictDup 0 3 4 6)
theorem t143113_ok : checkTreeNode 11 72 11 [6,8,1,0,5,10,2,0,3,4] [] [] t143113 = true := by
  decide +kernel
def t143112 : CertTree := (.conflictDup 0 3 3 5)
theorem t143112_ok : checkTreeNode 11 72 11 [6,8,1,10,5,0,2,0,3,4] [] [] t143112 = true := by
  decide +kernel
def t143111 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143111_ok : checkTreeNode 11 72 11 [6,8,1,0,5,0,2,0,3,4] [10] [] t143111 = true := by
  decide +kernel
def t143110 : CertTree := (.branch false t177418 [(3,t177419),(4,t177420),(7,t177421)])
theorem t143110_ok : checkTreeNode 11 72 11 [5,9,1,0,0,6,2,0,3,4] [] [] t143110 = true := by
  dsimp only [t143110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177418_ok,t177419_ok,t177420_ok,t177421_ok]
  decide +kernel
def t143109 : CertTree := (.conflictDup 0 2 7 9)
theorem t143109_ok : checkTreeNode 11 72 11 [5,8,1,0,6,0,2,10,3,4] [] [] t143109 = true := by
  decide +kernel
def t143108 : CertTree := (.branch false t177415 [(3,t177416),(7,t177417)])
theorem t143108_ok : checkTreeNode 11 72 11 [5,8,1,0,6,10,2,0,3,4] [] [] t143108 = true := by
  dsimp only [t143108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177415_ok,t177416_ok,t177417_ok]
  decide +kernel
def t143107 : CertTree := (.dual 10002 [(1667,p 0x2a520e3c73143188),(1666,p 0x318c)] [])
theorem t143107_ok : checkTreeNode 11 72 11 [5,8,1,10,6,0,2,0,3,4] [] [] t143107 = true := by
  decide +kernel
def t143106 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143106_ok : checkTreeNode 11 72 11 [5,8,1,0,6,0,2,0,3,4] [10] [] t143106 = true := by
  decide +kernel
def t143105 : CertTree := (.conflictDup 0 3 6 8)
theorem t143105_ok : checkTreeNode 11 72 11 [4,7,1,0,5,0,2,10,3,6] [] [] t143105 = true := by
  decide +kernel
def t143104 : CertTree := (.conflictDup 0 3 5 7)
theorem t143104_ok : checkTreeNode 11 72 11 [4,7,1,0,5,10,2,0,3,6] [] [] t143104 = true := by
  decide +kernel
def t143103 : CertTree := (.conflictDup 0 2 2 4)
theorem t143103_ok : checkTreeNode 11 72 11 [4,7,1,10,5,0,2,0,3,6] [] [] t143103 = true := by
  decide +kernel
def t143102 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t143102_ok : checkTreeNode 11 72 11 [4,7,1,0,5,0,2,0,3,6] [10] [] t143102 = true := by
  decide +kernel
def t103697 : CertTree := (.branch false t143111 [(3,t143112),(5,t143113),(7,t143114)])
theorem t103697_ok : checkTreeNode 11 72 10 [6,8,1,0,5,0,2,0,3,4] [] [] t103697 = true := by
  dsimp only [t103697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143111_ok,t143112_ok,t143113_ok,t143114_ok]
  decide +kernel
def t103696 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t103696_ok : checkTreeNode 11 72 10 [5,0,1,0,0,6,2,9,3,4] [] [] t103696 = true := by
  decide +kernel
def t103695 : CertTree := (.dual 11 [(1,p 0x2a520e290612828f1c83162082)] [])
theorem t103695_ok : checkTreeNode 11 72 10 [5,0,1,0,9,6,2,0,3,4] [] [] t103695 = true := by
  decide +kernel
def t103694 : CertTree := (.dual 10000 [(1111,p 0x2a520e29061e39481ca3122082),(1667,p 0x1884)] [])
theorem t103694_ok : checkTreeNode 11 72 10 [5,0,1,9,0,6,2,0,3,4] [] [] t103694 = true := by
  decide +kernel
def t103693 : CertTree := (.advance 1 3 t143110)
theorem t103693_ok : checkTreeNode 11 72 10 [5,9,1,0,0,6,2,0,3,4] [] [] t103693 = true := by
  dsimp only [t103693, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143110_ok]
  decide +kernel
def t103692 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f1883162882),(2,p 0x54a41c420c3cd1483122082),(2,p 0x14840d14840e1882),(1,p 0xb10840a1082)] [])
theorem t103692_ok : checkTreeNode 11 72 10 [5,0,1,0,0,6,2,0,3,4] [9] [] t103692 = true := by
  decide +kernel
def t103691 : CertTree := (.conflictDup 4 7 7 10)
theorem t103691_ok : checkTreeNode 11 72 10 [5,0,1,0,6,8,2,9,3,4] [] [] t103691 = true := by
  decide +kernel
def t103690 : CertTree := (.conflictDup 2 4 5 7)
theorem t103690_ok : checkTreeNode 11 72 10 [5,0,1,9,6,8,2,0,3,4] [] [] t103690 = true := by
  decide +kernel
def t103689 : CertTree := (.conflictDup 1 3 5 7)
theorem t103689_ok : checkTreeNode 11 72 10 [5,9,1,0,6,8,2,0,3,4] [] [] t103689 = true := by
  decide +kernel
def t103688 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t103688_ok : checkTreeNode 11 72 10 [5,0,1,0,6,8,2,0,3,4] [9] [] t103688 = true := by
  decide +kernel
def t103687 : CertTree := (.branch false t143106 [(3,t143107),(5,t143108),(7,t143109)])
theorem t103687_ok : checkTreeNode 11 72 10 [5,8,1,0,6,0,2,0,3,4] [] [] t103687 = true := by
  dsimp only [t103687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143106_ok,t143107_ok,t143108_ok,t143109_ok]
  decide +kernel
def t103686 : CertTree := (.branch false t143102 [(3,t143103),(5,t143104),(7,t143105)])
theorem t103686_ok : checkTreeNode 11 72 10 [4,7,1,0,5,0,2,0,3,6] [] [] t103686 = true := by
  dsimp only [t103686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143102_ok,t143103_ok,t143104_ok,t143105_ok]
  decide +kernel
def t64628 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64628_ok : checkTreeNode 11 72 9 [6,0,1,0,5,0,2,8,3,4] [] [] t64628 = true := by
  decide +kernel
def t64627 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c831a2082),(1667,p 0x1884)] [])
theorem t64627_ok : checkTreeNode 11 72 9 [6,0,1,0,5,8,2,0,3,4] [] [] t64627 = true := by
  decide +kernel
def t64626 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64626_ok : checkTreeNode 11 72 9 [6,0,1,8,5,0,2,0,3,4] [] [] t64626 = true := by
  decide +kernel
def t64625 : CertTree := (.advance 1 3 t103697)
theorem t64625_ok : checkTreeNode 11 72 9 [6,8,1,0,5,0,2,0,3,4] [] [] t64625 = true := by
  dsimp only [t64625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103697_ok]
  decide +kernel
def t64624 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64624_ok : checkTreeNode 11 72 9 [6,0,1,0,5,0,2,0,3,4] [8] [] t64624 = true := by
  decide +kernel
def t64623 : CertTree := (.branch false t103692 [(1,t103693),(3,t103694),(4,t103695),(7,t103696)])
theorem t64623_ok : checkTreeNode 11 72 9 [5,0,1,0,0,6,2,0,3,4] [] [] t64623 = true := by
  dsimp only [t64623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103692_ok,t103693_ok,t103694_ok,t103695_ok,t103696_ok]
  decide +kernel
def t64622 : CertTree := (.dual 16 [(1,p 0x990628b14830e1882),(3,p 0x78c628b14830e1882)] [])
theorem t64622_ok : checkTreeNode 11 72 9 [5,0,1,0,6,0,2,8,3,4] [] [] t64622 = true := by
  decide +kernel
def t64621 : CertTree := (.branch false t103688 [(1,t103689),(3,t103690),(7,t103691)])
theorem t64621_ok : checkTreeNode 11 72 9 [5,0,1,0,6,8,2,0,3,4] [] [] t64621 = true := by
  dsimp only [t64621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103688_ok,t103689_ok,t103690_ok,t103691_ok]
  decide +kernel
def t64620 : CertTree := (.dual 10000 [(833,p 0x2a520e4c731439881cc3162882),(556,p 0xa94838f18c5122082)] [])
theorem t64620_ok : checkTreeNode 11 72 9 [5,0,1,8,6,0,2,0,3,4] [] [] t64620 = true := by
  decide +kernel
def t64619 : CertTree := (.advance 1 3 t103687)
theorem t64619_ok : checkTreeNode 11 72 9 [5,8,1,0,6,0,2,0,3,4] [] [] t64619 = true := by
  dsimp only [t64619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103687_ok]
  decide +kernel
def t64618 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t64618_ok : checkTreeNode 11 72 9 [5,0,1,0,6,0,2,0,3,4] [8] [] t64618 = true := by
  decide +kernel
def t64617 : CertTree := (.advance 8 10 t103686)
theorem t64617_ok : checkTreeNode 11 72 9 [4,7,1,0,5,0,2,0,3,6] [] [] t64617 = true := by
  dsimp only [t64617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103686_ok]
  decide +kernel
def t33797 : CertTree := (.conflictDup 4 6 7 9)
theorem t33797_ok : checkTreeNode 11 72 8 [5,0,1,0,3,6,0,2,7,4] [] [] t33797 = true := by
  decide +kernel
def t33796 : CertTree := (.conflictDup 4 6 6 8)
theorem t33796_ok : checkTreeNode 11 72 8 [5,0,1,0,3,6,7,2,0,4] [] [] t33796 = true := by
  decide +kernel
def t33795 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33795_ok : checkTreeNode 11 72 8 [5,0,1,7,3,6,0,2,0,4] [] [] t33795 = true := by
  decide +kernel
def t33794 : CertTree := (.dual 11 [(1,p 0x54a4a0a94730939468c41862082902),(2,p 0x4a52)] [])
theorem t33794_ok : checkTreeNode 11 72 8 [5,7,1,0,3,6,0,2,0,4] [] [] t33794 = true := by
  decide +kernel
def t33793 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33793_ok : checkTreeNode 11 72 8 [5,0,1,0,3,6,0,2,0,4] [7] [] t33793 = true := by
  decide +kernel
def t33792 : CertTree := (.conflictDup 4 6 7 9)
theorem t33792_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,0,2,7,5] [] [] t33792 = true := by
  decide +kernel
def t33791 : CertTree := (.conflictDup 4 6 6 8)
theorem t33791_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,7,2,0,5] [] [] t33791 = true := by
  decide +kernel
def t33790 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t33790_ok : checkTreeNode 11 72 8 [4,0,1,7,3,6,0,2,0,5] [] [] t33790 = true := by
  decide +kernel
def t33789 : CertTree := (.dual 9998 [(882,p 0x54a4a0a92730839468c41852082902),(294,p 0x1529282641cc20e5162906),(1177,p 0x264a50)] [])
theorem t33789_ok : checkTreeNode 11 72 8 [4,7,1,0,3,6,0,2,0,5] [] [] t33789 = true := by
  decide +kernel
def t33788 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t33788_ok : checkTreeNode 11 72 8 [4,0,1,0,3,6,0,2,0,5] [7] [] t33788 = true := by
  decide +kernel
def t33679 : CertTree := (.branch false t64624 [(1,t64625),(3,t64626),(5,t64627),(7,t64628)])
theorem t33679_ok : checkTreeNode 11 72 8 [6,0,1,0,5,0,2,0,3,4] [] [] t33679 = true := by
  dsimp only [t33679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64624_ok,t64625_ok,t64626_ok,t64627_ok,t64628_ok]
  decide +kernel
def t33678 : CertTree := (.advance 5 7 t64623)
theorem t33678_ok : checkTreeNode 11 72 8 [5,0,1,0,0,6,2,0,3,4] [] [] t33678 = true := by
  dsimp only [t33678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64623_ok]
  decide +kernel
def t33677 : CertTree := (.branch false t64618 [(1,t64619),(3,t64620),(5,t64621),(7,t64622)])
theorem t33677_ok : checkTreeNode 11 72 8 [5,0,1,0,6,0,2,0,3,4] [] [] t33677 = true := by
  dsimp only [t33677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64618_ok,t64619_ok,t64620_ok,t64621_ok,t64622_ok]
  decide +kernel
def t33676 : CertTree := (.dual 10000 [(417,p 0x88e628b1483162882),(1250,p 0x88e628b14830e1882),(416,p 0x78e628b14830e1882)] [])
theorem t33676_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,2,7,3,5] [] [] t33676 = true := by
  decide +kernel
def t33675 : CertTree := (.dual 10000 [(714,p 0x2a520e290612828f1c83162882),(715,p 0x990838910830e1882),(357,p 0xe1882)] [])
theorem t33675_ok : checkTreeNode 11 72 8 [4,0,1,0,6,7,2,0,3,5] [] [] t33675 = true := by
  decide +kernel
def t33674 : CertTree := (.conflictDup 2 4 8 10)
theorem t33674_ok : checkTreeNode 11 72 8 [4,0,1,7,6,0,2,0,3,5] [] [] t33674 = true := by
  decide +kernel
def t33673 : CertTree := (.conflictDup 1 3 8 10)
theorem t33673_ok : checkTreeNode 11 72 8 [4,7,1,0,6,0,2,0,3,5] [] [] t33673 = true := by
  decide +kernel
def t33672 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33672_ok : checkTreeNode 11 72 8 [4,0,1,0,6,0,2,0,3,5] [7] [] t33672 = true := by
  decide +kernel
def t33671 : CertTree := (.conflictDup 6 8 8 10)
theorem t33671_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,2,7,3,6] [] [] t33671 = true := by
  decide +kernel
def t33670 : CertTree := (.conflictDup 5 7 8 10)
theorem t33670_ok : checkTreeNode 11 72 8 [4,0,1,0,5,7,2,0,3,6] [] [] t33670 = true := by
  decide +kernel
def t33669 : CertTree := (.dual 10000 [(833,p 0x2a520e44731439881cc3162882),(417,p 0x2a520e3c7314318818c3162882),(1667,p 0x4210)] [])
theorem t33669_ok : checkTreeNode 11 72 8 [4,0,1,7,5,0,2,0,3,6] [] [] t33669 = true := by
  decide +kernel
def t33668 : CertTree := (.advance 1 3 t64617)
theorem t33668_ok : checkTreeNode 11 72 8 [4,7,1,0,5,0,2,0,3,6] [] [] t33668 = true := by
  dsimp only [t33668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t64617_ok]
  decide +kernel
def t33667 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t33667_ok : checkTreeNode 11 72 8 [4,0,1,0,5,0,2,0,3,6] [7] [] t33667 = true := by
  decide +kernel
def t14875 : CertTree := (.dual 9999 [(769,p 0x2a992628d1883162082),(385,p 0x2268c628b14830e1882),(769,p 0x2268c628910830e1882)] [])
theorem t14875_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,0,2,6,4] [] [] t14875 = true := by
  decide +kernel
def t14874 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14874_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,6,2,0,4] [] [] t14874 = true := by
  decide +kernel
def t14873 : CertTree := (.branch false t33793 [(1,t33794),(3,t33795),(6,t33796),(8,t33797)])
theorem t14873_ok : checkTreeNode 11 72 7 [5,0,1,0,3,6,0,2,0,4] [] [] t14873 = true := by
  dsimp only [t14873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33793_ok,t33794_ok,t33795_ok,t33796_ok,t33797_ok]
  decide +kernel
def t14872 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t14872_ok : checkTreeNode 11 72 7 [5,0,1,6,3,0,0,2,0,4] [] [] t14872 = true := by
  decide +kernel
def t14871 : CertTree := (.dual 10 [(1,p 0xa94941544831468c41852082902),(1,p 0x54a4a089a318a)] [])
theorem t14871_ok : checkTreeNode 11 72 7 [5,6,1,0,3,0,0,2,0,4] [] [] t14871 = true := by
  decide +kernel
def t14870 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14870_ok : checkTreeNode 11 72 7 [5,0,1,0,3,0,0,2,0,4] [6] [] t14870 = true := by
  decide +kernel
def t14869 : CertTree := (.dual 9999 [(769,p 0x2a992628d1883162082),(385,p 0x2268c628b14830e1882),(769,p 0x2268c628910830e1882)] [])
theorem t14869_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,0,2,6,5] [] [] t14869 = true := by
  decide +kernel
def t14868 : CertTree := (.dual 10002 [(1111,p 0xa94940a49c890628b1483162082),(556,p 0xa94940a49c890628b14830e1882)] [])
theorem t14868_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,6,2,0,5] [] [] t14868 = true := by
  decide +kernel
def t14867 : CertTree := (.branch false t33788 [(1,t33789),(3,t33790),(6,t33791),(8,t33792)])
theorem t14867_ok : checkTreeNode 11 72 7 [4,0,1,0,3,6,0,2,0,5] [] [] t14867 = true := by
  dsimp only [t14867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33788_ok,t33789_ok,t33790_ok,t33791_ok,t33792_ok]
  decide +kernel
def t14866 : CertTree := (.dual 30 [(1,p 0xa949415548314398818c3162882),(2,p 0x54a4a0aa2398a18c4122082),(2,p 0x2a52503cf18c50e1882),(1,p 0x14948f18c60a1082)] [])
theorem t14866_ok : checkTreeNode 11 72 7 [4,0,1,6,3,0,0,2,0,5] [] [] t14866 = true := by
  decide +kernel
def t14865 : CertTree := (.dual 9999 [(882,p 0xa94941544831468c41852082902),(294,p 0x2a525044d18c5162906),(1177,p 0x5494a089a318a)] [])
theorem t14865_ok : checkTreeNode 11 72 7 [4,6,1,0,3,0,0,2,0,5] [] [] t14865 = true := by
  decide +kernel
def t14864 : CertTree := (.dual 30 [(1,p 0x1529282aa90628f1883162882),(2,p 0x1529282a88e628d1483122082),(2,p 0x54a4a079e318a14840e1882),(1,p 0x29291e318c10840a1082)] [])
theorem t14864_ok : checkTreeNode 11 72 7 [4,0,1,0,3,0,0,2,0,5] [6] [] t14864 = true := by
  decide +kernel
def t14775 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14775_ok : checkTreeNode 11 72 7 [0,0,1,0,5,0,2,6,3,4] [] [] t14775 = true := by
  decide +kernel
def t14774 : CertTree := (.dual 10005 [(556,p 0x54a41c520c21051e3906349),(1111,p 0x26420e2106122106247),(4444,p 0x3)] [])
theorem t14774_ok : checkTreeNode 11 72 7 [0,0,1,0,5,6,2,0,3,4] [] [] t14774 = true := by
  decide +kernel
def t14773 : CertTree := (.conflictDup 2 4 8 10)
theorem t14773_ok : checkTreeNode 11 72 7 [0,0,1,6,5,0,2,0,3,4] [] [] t14773 = true := by
  decide +kernel
def t14772 : CertTree := (.conflictDup 1 3 8 10)
theorem t14772_ok : checkTreeNode 11 72 7 [0,6,1,0,5,0,2,0,3,4] [] [] t14772 = true := by
  decide +kernel
def t14771 : CertTree := (.advance 8 10 t33679)
theorem t14771_ok : checkTreeNode 11 72 7 [6,0,1,0,5,0,2,0,3,4] [] [] t14771 = true := by
  dsimp only [t14771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33679_ok]
  decide +kernel
def t14770 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t14770_ok : checkTreeNode 11 72 7 [0,0,1,0,5,0,2,0,3,4] [6] [] t14770 = true := by
  decide +kernel
def t14769 : CertTree := (.dual 30 [(1,p 0x1544f1883162882),(2,p 0x113cd1483122082),(2,p 0x3cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14769_ok : checkTreeNode 11 72 7 [5,0,1,0,0,0,2,6,3,4] [] [] t14769 = true := by
  decide +kernel
def t14768 : CertTree := (.advance 8 10 t33678)
theorem t14768_ok : checkTreeNode 11 72 7 [5,0,1,0,0,6,2,0,3,4] [] [] t14768 = true := by
  dsimp only [t14768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33678_ok]
  decide +kernel
def t14767 : CertTree := (.advance 8 10 t33677)
theorem t14767_ok : checkTreeNode 11 72 7 [5,0,1,0,6,0,2,0,3,4] [] [] t14767 = true := by
  dsimp only [t14767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33677_ok]
  decide +kernel
def t14766 : CertTree := (.conflictDup 2 4 8 10)
theorem t14766_ok : checkTreeNode 11 72 7 [5,0,1,6,0,0,2,0,3,4] [] [] t14766 = true := by
  decide +kernel
def t14765 : CertTree := (.conflictDup 1 3 8 10)
theorem t14765_ok : checkTreeNode 11 72 7 [5,6,1,0,0,0,2,0,3,4] [] [] t14765 = true := by
  decide +kernel
def t14764 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14764_ok : checkTreeNode 11 72 7 [5,0,1,0,0,0,2,0,3,4] [6] [] t14764 = true := by
  decide +kernel
def t14763 : CertTree := (.conflictDup 6 8 8 10)
theorem t14763_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,2,6,3,5] [] [] t14763 = true := by
  decide +kernel
def t14762 : CertTree := (.conflictDup 5 7 8 10)
theorem t14762_ok : checkTreeNode 11 72 7 [4,0,1,0,0,6,2,0,3,5] [] [] t14762 = true := by
  decide +kernel
def t14761 : CertTree := (.branch false t33672 [(1,t33673),(3,t33674),(5,t33675),(7,t33676)])
theorem t14761_ok : checkTreeNode 11 72 7 [4,0,1,0,6,0,2,0,3,5] [] [] t14761 = true := by
  dsimp only [t14761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33672_ok,t33673_ok,t33674_ok,t33675_ok,t33676_ok]
  decide +kernel
def t14760 : CertTree := (.dual 10000 [(526,p 0x54a41c99e39481ca3162882),(827,p 0x54a41c89e294814a3122082),(76,p 0xf14a5121882),(225,p 0x73181884)] [])
theorem t14760_ok : checkTreeNode 11 72 7 [4,0,1,6,0,0,2,0,3,5] [] [] t14760 = true := by
  decide +kernel
def t14759 : CertTree := (.dual 10002 [(1667,p 0x54a41c79e58a41842082102),(1666,p 0x1e294a)] [])
theorem t14759_ok : checkTreeNode 11 72 7 [4,6,1,0,0,0,2,0,3,5] [] [] t14759 = true := by
  decide +kernel
def t14758 : CertTree := (.dual 30 [(1,p 0xa94839544f1883162882),(2,p 0xa9483913cd1483122082),(2,p 0x52103cd14840e1882),(1,p 0x34b10840a1082)] [])
theorem t14758_ok : checkTreeNode 11 72 7 [4,0,1,0,0,0,2,0,3,5] [6] [] t14758 = true := by
  decide +kernel
def t14757 : CertTree := (.branch false t33667 [(1,t33668),(3,t33669),(5,t33670),(7,t33671)])
theorem t14757_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,2,0,3,6] [] [] t14757 = true := by
  dsimp only [t14757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33667_ok,t33668_ok,t33669_ok,t33670_ok,t33671_ok]
  decide +kernel
def t14756 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f1883162882),(2,p 0x15294914a40a51c88e628d1483122082),(2,p 0x2a529229481e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14756_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,2,6,3,0] [] [] t14756 = true := by
  decide +kernel
def t14755 : CertTree := (.dual 9998 [(385,p 0x1529492a520e290614828f1c831a3082),(384,p 0x1529492a520e290614828f1c83162882),(769,p 0x2a529221080e1882)] [])
theorem t14755_ok : checkTreeNode 11 72 7 [4,0,1,0,5,6,2,0,3,0] [] [] t14755 = true := by
  decide +kernel
def t14754 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t14754_ok : checkTreeNode 11 72 7 [4,0,1,6,5,0,2,0,3,0] [] [] t14754 = true := by
  decide +kernel
def t14753 : CertTree := (.dual 10 [(1,p 0x1529492a520e4c931468c41852082902),(6,p 0x5294)] [])
theorem t14753_ok : checkTreeNode 11 72 7 [4,6,1,0,5,0,2,0,3,0] [] [] t14753 = true := by
  decide +kernel
def t14752 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t14752_ok : checkTreeNode 11 72 7 [4,0,1,0,5,0,2,0,3,0] [6] [] t14752 = true := by
  decide +kernel
def t5019 : CertTree := (.dual 10004 [(556,p 0x55528c51a31062cb),(555,p 0x4cf18c51629061c7),(278,p 0x44d18c51629061c7),(278,p 0x3cd18c51629061c7),(277,p 0x79a318a1c7)] [])
theorem t5019_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,0,2,5,4] [] [] t5019 = true := by
  decide +kernel
def t5018 : CertTree := (.dual 10002 [(333,p 0x15292814939120c51a2906249),(1000,p 0x1529281493911cc51a2906249),(334,p 0x54a4a0524e44731429081c5),(3333,p 0x3)] [])
theorem t5018_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,5,2,0,4] [] [] t5018 = true := by
  decide +kernel
def t5017 : CertTree := (.dual 20 [(2,p 0x1529282a51cc20e51a3106349),(1,p 0x2a4a501c3),(1,p 0x4a521c3)] [])
theorem t5017_ok : checkTreeNode 11 72 6 [0,0,1,0,3,5,0,2,0,4] [] [] t5017 = true := by
  decide +kernel
def t5016 : CertTree := (.dual 30 [(1,p 0x1529282aa90628731031862cb),(2,p 0xa9494154473143188249),(2,p 0x54a4a079e318a1c7),(1,p 0x29291e318c145),(9,p 0x3)] [])
theorem t5016_ok : checkTreeNode 11 72 6 [0,0,1,5,3,0,0,2,0,4] [] [] t5016 = true := by
  decide +kernel
def t5015 : CertTree := (.dual 10 [(1,p 0x1529282a890628d18830a410b),(1,p 0x1529282268c6287),(2,p 0x3)] [])
theorem t5015_ok : checkTreeNode 11 72 6 [0,5,1,0,3,0,0,2,0,4] [] [] t5015 = true := by
  decide +kernel
def t5014 : CertTree := (.branch false t14870 [(1,t14871),(3,t14872),(5,t14873),(6,t14874),(8,t14875)])
theorem t5014_ok : checkTreeNode 11 72 6 [5,0,1,0,3,0,0,2,0,4] [] [] t5014 = true := by
  dsimp only [t5014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14870_ok,t14871_ok,t14872_ok,t14873_ok,t14874_ok,t14875_ok]
  decide +kernel
def t5013 : CertTree := (.dual 30 [(1,p 0x2a525055520c51e31062cb),(2,p 0x2a52505511cc51a2906249),(2,p 0xa94940f3c631429081c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t5013_ok : checkTreeNode 11 72 6 [0,0,1,0,3,0,0,2,0,4] [5] [] t5013 = true := by
  decide +kernel
def t5012 : CertTree := (.branch false t14864 [(1,t14865),(3,t14866),(5,t14867),(6,t14868),(8,t14869)])
theorem t5012_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,0,2,0,5] [] [] t5012 = true := by
  dsimp only [t5012, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14864_ok,t14865_ok,t14866_ok,t14867_ok,t14868_ok,t14869_ok]
  decide +kernel
def t5011 : CertTree := (.dual 10001 [(1667,p 0x2a529229482688c628b14830e1882),(833,p 0x2a529229482268c628b14830e1882),(1667,p 0xa528318c)] [])
theorem t5011_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,0,2,5,0] [] [] t5011 = true := by
  decide +kernel
def t5010 : CertTree := (.dual 10002 [(833,p 0x2aa94940a49c890628b1483162882),(834,p 0x2aa94940a49c890628b14830e1882)] [])
theorem t5010_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,5,2,0,0] [] [] t5010 = true := by
  decide +kernel
def t5009 : CertTree := (.dual 11 [(1,p 0x2aa94941528e612728d18831a2882),(1,p 0x154c94a01884)] [])
theorem t5009_ok : checkTreeNode 11 72 6 [4,0,1,0,3,5,0,2,0,0] [] [] t5009 = true := by
  decide +kernel
def t5008 : CertTree := (.dual 30 [(1,p 0x2aa949415548314398818c3162882),(2,p 0x1554a4a0aa2398a18c4122082),(2,p 0xaaa52503cf18c50e1882),(1,p 0xa94948f18c60a1082),(9,p 0x5294)] [])
theorem t5008_ok : checkTreeNode 11 72 6 [4,0,1,5,3,0,0,2,0,0] [] [] t5008 = true := by
  decide +kernel
def t5007 : CertTree := (.dual 16 [(1,p 0x2aa94941544831468c41852082902),(1,p 0xaaa525044d18c5162106),(3,p 0x2a99294113463142108),(6,p 0x5294)] [])
theorem t5007_ok : checkTreeNode 11 72 6 [4,5,1,0,3,0,0,2,0,0] [] [] t5007 = true := by
  decide +kernel
def t5006 : CertTree := (.dual 30 [(1,p 0x55529282aa90628f1883162882),(2,p 0x55529282a88e628d1483122082),(2,p 0x1554a4a079e318a14840e1882),(1,p 0x1529291e318c10840a1082),(9,p 0x5294)] [])
theorem t5006_ok : checkTreeNode 11 72 6 [4,0,1,0,3,0,0,2,0,0] [5] [] t5006 = true := by
  decide +kernel
def t4949 : CertTree := (.conflictDup 6 8 8 10)
theorem t4949_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,2,5,3,4] [] [] t4949 = true := by
  decide +kernel
def t4948 : CertTree := (.conflictDup 5 7 8 10)
theorem t4948_ok : checkTreeNode 11 72 6 [0,0,1,0,0,5,2,0,3,4] [] [] t4948 = true := by
  decide +kernel
def t4947 : CertTree := (.branch false t14770 [(0,t14771),(1,t14772),(3,t14773),(5,t14774),(7,t14775)])
theorem t4947_ok : checkTreeNode 11 72 6 [0,0,1,0,5,0,2,0,3,4] [] [] t4947 = true := by
  dsimp only [t4947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14770_ok,t14771_ok,t14772_ok,t14773_ok,t14774_ok,t14775_ok]
  decide +kernel
def t4946 : CertTree := (.dual 9999 [(667,p 0xa9483933c729029462c9),(666,p 0xa9483913c72902946249),(1334,p 0x143),(3333,p 0x3)] [])
theorem t4946_ok : checkTreeNode 11 72 6 [0,0,1,5,0,0,2,0,3,4] [] [] t4946 = true := by
  decide +kernel
def t4945 : CertTree := (.dual 10003 [(1429,p 0xa9483913cb14830a4109),(1428,p 0x78a5283),(2857,p 0x3)] [])
theorem t4945_ok : checkTreeNode 11 72 6 [0,5,1,0,0,0,2,0,3,4] [] [] t4945 = true := by
  decide +kernel
def t4944 : CertTree := (.branch false t14764 [(1,t14765),(3,t14766),(4,t14767),(5,t14768),(7,t14769)])
theorem t4944_ok : checkTreeNode 11 72 6 [5,0,1,0,0,0,2,0,3,4] [] [] t4944 = true := by
  dsimp only [t4944, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14764_ok,t14765_ok,t14766_ok,t14767_ok,t14768_ok,t14769_ok]
  decide +kernel
def t4943 : CertTree := (.dual 30 [(1,p 0x1529072a89e31062cb),(2,p 0x1529072279a2906249),(2,p 0xa42079a29081c7),(1,p 0x6962108145),(9,p 0x3)] [])
theorem t4943_ok : checkTreeNode 11 72 6 [0,0,1,0,0,0,2,0,3,4] [5] [] t4943 = true := by
  decide +kernel
def t4942 : CertTree := (.branch false t14758 [(1,t14759),(3,t14760),(4,t14761),(5,t14762),(7,t14763)])
theorem t4942_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,2,0,3,5] [] [] t4942 = true := by
  dsimp only [t4942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14758_ok,t14759_ok,t14760_ok,t14761_ok,t14762_ok,t14763_ok]
  decide +kernel
def t4941 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39544f1883162882),(2,p 0x2a5292294814a3913cd1483122082),(2,p 0x54a52452903cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t4941_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,2,5,3,0] [] [] t4941 = true := by
  decide +kernel
def t4940 : CertTree := (.dual 10003 [(513,p 0x2a529254a41c520c4cf1c83162082),(256,p 0x2a529254a41c520c3cf1c83162082),(257,p 0x2a529254a41c4a0c3cb1483122082),(1538,p 0x54a5241884)] [])
theorem t4940_ok : checkTreeNode 11 72 6 [4,0,1,0,0,5,2,0,3,0] [] [] t4940 = true := by
  decide +kernel
def t4939 : CertTree := (.branch false t14752 [(1,t14753),(3,t14754),(5,t14755),(7,t14756),(9,t14757)])
theorem t4939_ok : checkTreeNode 11 72 6 [4,0,1,0,5,0,2,0,3,0] [] [] t4939 = true := by
  dsimp only [t4939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14752_ok,t14753_ok,t14754_ok,t14755_ok,t14756_ok,t14757_ok]
  decide +kernel
def t4938 : CertTree := (.dual 10000 [(385,p 0x2a529254a41c99e39481ca3162882),(1153,p 0x2a529254941c89a314814a3122082),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t4938_ok : checkTreeNode 11 72 6 [4,0,1,5,0,0,2,0,3,0] [] [] t4938 = true := by
  decide +kernel
def t4937 : CertTree := (.dual 9 [(1,p 0x2a529254941c79e58a41842082102),(1,p 0xa94a49325071e6922106),(1,p 0x54a5246962108),(1,p 0x1529491a294a)] [])
theorem t4937_ok : checkTreeNode 11 72 6 [4,5,1,0,0,0,2,0,3,0] [] [] t4937 = true := by
  decide +kernel
def t4936 : CertTree := (.dual 30 [(1,p 0x54a524a94839544f1883162882),(2,p 0x54a524a9483913cd1483122082),(2,p 0x54a52452103cd14840e1882),(1,p 0x2a529234b10840a1082),(9,p 0x5294)] [])
theorem t4936_ok : checkTreeNode 11 72 6 [4,0,1,0,0,0,2,0,3,0] [5] [] t4936 = true := by
  decide +kernel
def t1303 : CertTree := (.branch false t5013 [(0,t5014),(1,t5015),(3,t5016),(5,t5017),(6,t5018),(8,t5019)])
theorem t1303_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,0,2,0,4] [] [] t1303 = true := by
  dsimp only [t1303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5013_ok,t5014_ok,t5015_ok,t5016_ok,t5017_ok,t5018_ok,t5019_ok]
  decide +kernel
def t1302 : CertTree := (.dual 10000 [(652,p 0x54a524529055524c51a31062cb),(435,p 0x54a52452904cf18c51629061c7),(326,p 0x54a524529044d18c51629061c7),(109,p 0x54a52452903cd18c51629061c7),(326,p 0xa94a48a52079a318a1c7),(3152,p 0x14a503)] [])
theorem t1302_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,0,2,4,0] [] [] t1302 = true := by
  decide +kernel
def t1301 : CertTree := (.dual 30 [(1,p 0x555292814939520c51e31062cb),(2,p 0x55529281493911cc51a2906249),(2,p 0xaaa52503c631429081c7),(1,p 0xa9494863182108145),(9,p 0x14a503)] [])
theorem t1301_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,4,2,0,0] [] [] t1301 = true := by
  decide +kernel
def t1300 : CertTree := (.dual 10000 [(714,p 0x55529282a51cc28e51e390634d),(715,p 0xaaa4a501c7),(3571,p 0x14a503)] [])
theorem t1300_ok : checkTreeNode 11 72 5 [0,0,1,0,3,4,0,2,0,0] [] [] t1300 = true := by
  decide +kernel
def t1299 : CertTree := (.dual 30 [(1,p 0x55529282aa90628731031862cb),(2,p 0x2aa9494154473143188249),(2,p 0x1554a4a079e318a1c7),(1,p 0x1529291e318c145),(9,p 0x14a503)] [])
theorem t1299_ok : checkTreeNode 11 72 5 [0,0,1,4,3,0,0,2,0,0] [] [] t1299 = true := by
  decide +kernel
def t1298 : CertTree := (.dual 10001 [(667,p 0x55529282a890628d14830a410b),(666,p 0x55529282678e628b14830a4107),(1334,p 0x1529291e68c6287),(666,p 0x14a503)] [])
theorem t1298_ok : checkTreeNode 11 72 5 [0,4,1,0,3,0,0,2,0,0] [] [] t1298 = true := by
  decide +kernel
def t1297 : CertTree := (.branch false t5006 [(1,t5007),(3,t5008),(5,t5009),(6,t5010),(8,t5011),(9,t5012)])
theorem t1297_ok : checkTreeNode 11 72 5 [4,0,1,0,3,0,0,2,0,0] [] [] t1297 = true := by
  dsimp only [t1297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t5006_ok,t5007_ok,t5008_ok,t5009_ok,t5010_ok,t5011_ok,t5012_ok]
  decide +kernel
def t1296 : CertTree := (.dual 30 [(1,p 0xaaa525055520c51e31062cb),(2,p 0xaaa52505511cc51a2906249),(2,p 0x2aa94940f3c631429081c7),(1,p 0x2a52523c63182108145),(9,p 0x14a503)] [])
theorem t1296_ok : checkTreeNode 11 72 5 [0,0,1,0,3,0,0,2,0,0] [4] [] t1296 = true := by
  decide +kernel
def t1279 : CertTree := (.branch false t4943 [(0,t4944),(1,t4945),(3,t4946),(4,t4947),(5,t4948),(7,t4949)])
theorem t1279_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,2,0,3,4] [] [] t1279 = true := by
  dsimp only [t1279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4943_ok,t4944_ok,t4945_ok,t4946_ok,t4947_ok,t4948_ok,t4949_ok]
  decide +kernel
def t1278 : CertTree := (.dual 30 [(1,p 0x54a524529029472a89e31062cb),(2,p 0x54a524529029472279a2906249),(2,p 0xa94a48a52079a29081c7),(1,p 0x54a5246962108145),(9,p 0x14a503)] [])
theorem t1278_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,2,4,3,0] [] [] t1278 = true := by
  decide +kernel
def t1277 : CertTree := (.dual 10005 [(556,p 0x54a524a94838a41889e3906349),(1111,p 0x54a52499083884187922106247),(4444,p 0x14a503)] [])
theorem t1277_ok : checkTreeNode 11 72 5 [0,0,1,0,0,4,2,0,3,0] [] [] t1277 = true := by
  decide +kernel
def t1276 : CertTree := (.dual 9998 [(588,p 0x54a524a94839524c51e39062cb),(588,p 0x54a524a94838f1cc5162906247),(1177,p 0x52941c3),(3529,p 0x14a503)] [])
theorem t1276_ok : checkTreeNode 11 72 5 [0,0,1,0,4,0,2,0,3,0] [] [] t1276 = true := by
  decide +kernel
def t1275 : CertTree := (.dual 30 [(1,p 0x54a524a94839544729031462cb),(2,p 0x54a524a9483913c62902946249),(2,p 0xa94a48a42079a29481c7),(1,p 0x1529491a294a145),(9,p 0x14a503)] [])
theorem t1275_ok : checkTreeNode 11 72 5 [0,0,1,4,0,0,2,0,3,0] [] [] t1275 = true := by
  decide +kernel
def t1274 : CertTree := (.dual 16 [(2,p 0x54a524a9483913cb14830a4107),(1,p 0x54a524890838f3c91083084107),(1,p 0x1529491e5884207),(4,p 0x14a503)] [])
theorem t1274_ok : checkTreeNode 11 72 5 [0,4,1,0,0,0,2,0,3,0] [] [] t1274 = true := by
  decide +kernel
def t1273 : CertTree := (.branch false t4936 [(1,t4937),(3,t4938),(4,t4939),(5,t4940),(7,t4941),(9,t4942)])
theorem t1273_ok : checkTreeNode 11 72 5 [4,0,1,0,0,0,2,0,3,0] [] [] t1273 = true := by
  dsimp only [t1273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4936_ok,t4937_ok,t4938_ok,t4939_ok,t4940_ok,t4941_ok,t4942_ok]
  decide +kernel
def t1272 : CertTree := (.dual 30 [(1,p 0xa94a49529072a89e31062cb),(2,p 0xa94a49529072279a2906249),(2,p 0xa94a48a42079a29081c7),(1,p 0x54a5246962108145),(9,p 0x14a503)] [])
theorem t1272_ok : checkTreeNode 11 72 5 [0,0,1,0,0,0,2,0,3,0] [4] [] t1272 = true := by
  decide +kernel
def t234 : CertTree := (.branch false t1296 [(0,t1297),(1,t1298),(3,t1299),(5,t1300),(6,t1301),(8,t1302),(9,t1303)])
theorem t234_ok : checkTreeNode 11 72 4 [0,0,1,0,3,0,0,2,0,0] [] [] t234 = true := by
  dsimp only [t234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1296_ok,t1297_ok,t1298_ok,t1299_ok,t1300_ok,t1301_ok,t1302_ok,t1303_ok]
  decide +kernel
def t233 : CertTree := (.dual 30 [(1,p 0xaaa525055544729031462cb),(2,p 0xaaa52505513c62902946249),(2,p 0x55529281e79a29481c7),(1,p 0x54a4a479a294a145),(9,p 0x14a503)] [])
theorem t233_ok : checkTreeNode 11 72 4 [0,0,1,3,0,0,0,2,0,0] [] [] t233 = true := by
  decide +kernel
def t232 : CertTree := (.dual 10002 [(395,p 0xaaa525055544d14830a4109),(789,p 0xaaa525055134b14830a4109),(132,p 0xaaa52504513491083084107),(263,p 0xaaa525044d3491083084107),(132,p 0x1554a4a089a6884207),(1842,p 0xa52868a5285),(131,p 0xa528318c),(1316,p 0x5294)] [])
theorem t232_ok : checkTreeNode 11 72 4 [0,3,1,0,0,0,0,2,0,0] [] [] t232 = true := by
  decide +kernel
def t230 : CertTree := (.dual 30 [(1,p 0x1554a4a0aaa89e31062cb),(2,p 0x1554a4a0aa279a2906249),(2,p 0x55529281e79a29081c7),(1,p 0x1529291e6962108145),(9,p 0x14a503)] [])
theorem t230_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,0,2,0,0] [3] [] t230 = true := by
  decide +kernel
def t228 : CertTree := (.branch false t1272 [(0,t1273),(1,t1274),(3,t1275),(4,t1276),(5,t1277),(7,t1278),(9,t1279)])
theorem t228_ok : checkTreeNode 11 72 4 [0,0,1,0,0,0,2,0,3,0] [] [] t228 = true := by
  dsimp only [t228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1272_ok,t1273_ok,t1274_ok,t1275_ok,t1276_ok,t1277_ok,t1278_ok,t1279_ok]
  decide +kernel
end Pure11L72
