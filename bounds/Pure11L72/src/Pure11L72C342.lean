import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t230298 : CertTree := (.conflictDup 2 6 6 10)
theorem t230298_ok : checkTreeNode 11 72 18 [3,11,2,17,1,7,12,6,4,5] [] [] t230298 = true := by
  decide +kernel
def t230297 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t230297_ok : checkTreeNode 11 72 18 [3,11,2,0,1,7,12,6,4,5] [17] [] t230297 = true := by
  decide +kernel
def t229783 : CertTree := (.branch false t230297 [(3,t230298)])
theorem t229783_ok : checkTreeNode 11 72 17 [3,11,2,0,1,7,12,6,4,5] [] [] t229783 = true := by
  dsimp only [t229783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t230297_ok,t230298_ok]
  decide +kernel
def t228372 : CertTree := (.advance 0 3 t229783)
theorem t228372_ok : checkTreeNode 11 72 16 [3,11,2,0,1,7,12,6,4,5] [] [] t228372 = true := by
  dsimp only [t228372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229783_ok]
  decide +kernel
def t225541 : CertTree := (.advance 7 10 t228372)
theorem t225541_ok : checkTreeNode 11 72 15 [3,11,2,0,1,7,12,6,4,5] [] [] t225541 = true := by
  dsimp only [t225541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228372_ok]
  decide +kernel
def t225540 : CertTree := (.conflictDup 4 7 7 10)
theorem t225540_ok : checkTreeNode 11 72 15 [3,8,2,0,1,6,14,12,4,5] [] [] t225540 = true := by
  decide +kernel
def t225539 : CertTree := (.conflictDup 3 6 7 10)
theorem t225539_ok : checkTreeNode 11 72 15 [3,8,2,14,1,6,0,12,4,5] [] [] t225539 = true := by
  decide +kernel
def t225538 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t225538_ok : checkTreeNode 11 72 15 [3,8,2,0,1,6,0,12,4,5] [14] [] t225538 = true := by
  decide +kernel
def t219723 : CertTree := (.advance 0 2 t225541)
theorem t219723_ok : checkTreeNode 11 72 14 [3,11,2,0,1,7,12,6,4,5] [] [] t219723 = true := by
  dsimp only [t219723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225541_ok]
  decide +kernel
def t219722 : CertTree := (.branch false t225538 [(3,t225539),(6,t225540)])
theorem t219722_ok : checkTreeNode 11 72 14 [3,8,2,0,1,6,0,12,4,5] [] [] t219722 = true := by
  dsimp only [t219722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225538_ok,t225539_ok,t225540_ok]
  decide +kernel
def t206661 : CertTree := (.advance 1 3 t219723)
theorem t206661_ok : checkTreeNode 11 72 13 [3,11,2,0,1,7,12,6,4,5] [] [] t206661 = true := by
  dsimp only [t206661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219723_ok]
  decide +kernel
def t206660 : CertTree := (.conflictDup 2 5 7 10)
theorem t206660_ok : checkTreeNode 11 72 13 [3,11,2,12,1,7,0,6,4,5] [] [] t206660 = true := by
  decide +kernel
def t206659 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206659_ok : checkTreeNode 11 72 13 [3,11,2,0,1,7,0,6,4,5] [12] [] t206659 = true := by
  decide +kernel
def t206658 : CertTree := (.advance 0 3 t219722)
theorem t206658_ok : checkTreeNode 11 72 13 [3,8,2,0,1,6,0,12,4,5] [] [] t206658 = true := by
  dsimp only [t206658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219722_ok]
  decide +kernel
def t206657 : CertTree := (.dual 4 [(1,p 0x2508162906),(2,p 0x4210)] [])
theorem t206657_ok : checkTreeNode 11 72 13 [3,8,2,0,1,6,12,0,4,5] [] [] t206657 = true := by
  decide +kernel
def t206656 : CertTree := (.conflictDup 0 3 3 5)
theorem t206656_ok : checkTreeNode 11 72 13 [3,8,2,12,1,6,0,0,4,5] [] [] t206656 = true := by
  decide +kernel
def t206655 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t206655_ok : checkTreeNode 11 72 13 [3,8,2,0,1,6,0,0,4,5] [12] [] t206655 = true := by
  decide +kernel
def t206654 : CertTree := (.dual 11 [(1,p 0x68c41862082902)] [])
theorem t206654_ok : checkTreeNode 11 72 13 [3,11,2,0,1,7,12,5,4,6] [] [] t206654 = true := by
  decide +kernel
def t206653 : CertTree := (.conflictDup 2 5 7 10)
theorem t206653_ok : checkTreeNode 11 72 13 [3,11,2,12,1,7,0,5,4,6] [] [] t206653 = true := by
  decide +kernel
def t206652 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t206652_ok : checkTreeNode 11 72 13 [3,11,2,0,1,7,0,5,4,6] [12] [] t206652 = true := by
  decide +kernel
def t182006 : CertTree := (.dual 7 [(1,p 0xd1883121882)] [])
theorem t182006_ok : checkTreeNode 11 72 12 [3,0,2,0,1,7,11,6,4,5] [] [] t182006 = true := by
  decide +kernel
def t182005 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t182005_ok : checkTreeNode 11 72 12 [3,0,2,11,1,7,0,6,4,5] [] [] t182005 = true := by
  decide +kernel
def t182004 : CertTree := (.branch false t206659 [(3,t206660),(6,t206661)])
theorem t182004_ok : checkTreeNode 11 72 12 [3,11,2,0,1,7,0,6,4,5] [] [] t182004 = true := by
  dsimp only [t182004, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206659_ok,t206660_ok,t206661_ok]
  decide +kernel
def t182003 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t182003_ok : checkTreeNode 11 72 12 [3,0,2,0,1,7,0,6,4,5] [11] [] t182003 = true := by
  decide +kernel
def t182002 : CertTree := (.branch false t206655 [(3,t206656),(6,t206657),(7,t206658)])
theorem t182002_ok : checkTreeNode 11 72 12 [3,8,2,0,1,6,0,0,4,5] [] [] t182002 = true := by
  dsimp only [t182002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206655_ok,t206656_ok,t206657_ok,t206658_ok]
  decide +kernel
def t182001 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t182001_ok : checkTreeNode 11 72 12 [3,0,2,0,1,7,11,5,4,6] [] [] t182001 = true := by
  decide +kernel
def t182000 : CertTree := (.dual 30 [(1,p 0x54a39841ca1ce4162882),(2,p 0x2a41cc1ce5122082),(2,p 0xf1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t182000_ok : checkTreeNode 11 72 12 [3,0,2,11,1,7,0,5,4,6] [] [] t182000 = true := by
  decide +kernel
def t181999 : CertTree := (.branch false t206652 [(3,t206653),(6,t206654)])
theorem t181999_ok : checkTreeNode 11 72 12 [3,11,2,0,1,7,0,5,4,6] [] [] t181999 = true := by
  dsimp only [t181999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206652_ok,t206653_ok,t206654_ok]
  decide +kernel
def t181998 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t181998_ok : checkTreeNode 11 72 12 [3,0,2,0,1,7,0,5,4,6] [11] [] t181998 = true := by
  decide +kernel
def t148687 : CertTree := (.branch false t182003 [(1,t182004),(3,t182005),(6,t182006)])
theorem t148687_ok : checkTreeNode 11 72 11 [3,0,2,0,1,7,0,6,4,5] [] [] t148687 = true := by
  dsimp only [t148687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182003_ok,t182004_ok,t182005_ok,t182006_ok]
  decide +kernel
def t148686 : CertTree := (.conflictDup 4 7 7 10)
theorem t148686_ok : checkTreeNode 11 72 11 [3,0,2,0,1,6,10,8,4,5] [] [] t148686 = true := by
  decide +kernel
def t148685 : CertTree := (.conflictDup 3 6 7 10)
theorem t148685_ok : checkTreeNode 11 72 11 [3,0,2,10,1,6,0,8,4,5] [] [] t148685 = true := by
  decide +kernel
def t148684 : CertTree := (.conflictDup 1 3 7 9)
theorem t148684_ok : checkTreeNode 11 72 11 [3,10,2,0,1,6,0,8,4,5] [] [] t148684 = true := by
  decide +kernel
def t148683 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148683_ok : checkTreeNode 11 72 11 [3,0,2,0,1,6,0,8,4,5] [10] [] t148683 = true := by
  decide +kernel
def t148682 : CertTree := (.advance 0 2 t182002)
theorem t148682_ok : checkTreeNode 11 72 11 [3,8,2,0,1,6,0,0,4,5] [] [] t148682 = true := by
  dsimp only [t148682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182002_ok]
  decide +kernel
def t148681 : CertTree := (.branch false t181998 [(1,t181999),(3,t182000),(6,t182001)])
theorem t148681_ok : checkTreeNode 11 72 11 [3,0,2,0,1,7,0,5,4,6] [] [] t148681 = true := by
  dsimp only [t148681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t181998_ok,t181999_ok,t182000_ok,t182001_ok]
  decide +kernel
def t109346 : CertTree := (.advance 7 9 t148687)
theorem t109346_ok : checkTreeNode 11 72 10 [3,0,2,0,1,7,0,6,4,5] [] [] t109346 = true := by
  dsimp only [t109346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148687_ok]
  decide +kernel
def t109345 : CertTree := (.branch false t148683 [(1,t148684),(3,t148685),(6,t148686)])
theorem t109345_ok : checkTreeNode 11 72 10 [3,0,2,0,1,6,0,8,4,5] [] [] t109345 = true := by
  dsimp only [t109345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148683_ok,t148684_ok,t148685_ok,t148686_ok]
  decide +kernel
def t109344 : CertTree := (.advance 1 3 t148682)
theorem t109344_ok : checkTreeNode 11 72 10 [3,8,2,0,1,6,0,0,4,5] [] [] t109344 = true := by
  dsimp only [t109344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148682_ok]
  decide +kernel
def t109343 : CertTree := (.advance 8 10 t148681)
theorem t109343_ok : checkTreeNode 11 72 10 [3,0,2,0,1,7,0,5,4,6] [] [] t109343 = true := by
  dsimp only [t109343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148681_ok]
  decide +kernel
def t69717 : CertTree := (.advance 8 10 t109346)
theorem t69717_ok : checkTreeNode 11 72 9 [3,0,2,0,1,7,0,6,4,5] [] [] t69717 = true := by
  dsimp only [t69717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109346_ok]
  decide +kernel
def t69716 : CertTree := (.advance 8 10 t109345)
theorem t69716_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,0,8,4,5] [] [] t69716 = true := by
  dsimp only [t69716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109345_ok]
  decide +kernel
def t69715 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c831a2882),(385,p 0x25080e1882),(1538,p 0x1084)] [])
theorem t69715_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,8,0,4,5] [] [] t69715 = true := by
  decide +kernel
def t69714 : CertTree := (.conflictDup 3 5 8 10)
theorem t69714_ok : checkTreeNode 11 72 9 [3,0,2,8,1,6,0,0,4,5] [] [] t69714 = true := by
  decide +kernel
def t69713 : CertTree := (.advance 8 10 t109344)
theorem t69713_ok : checkTreeNode 11 72 9 [3,8,2,0,1,6,0,0,4,5] [] [] t69713 = true := by
  dsimp only [t69713, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109344_ok]
  decide +kernel
def t69712 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t69712_ok : checkTreeNode 11 72 9 [3,0,2,0,1,6,0,0,4,5] [8] [] t69712 = true := by
  decide +kernel
def t69711 : CertTree := (.advance 7 9 t109343)
theorem t69711_ok : checkTreeNode 11 72 9 [3,0,2,0,1,7,0,5,4,6] [] [] t69711 = true := by
  dsimp only [t69711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109343_ok]
  decide +kernel
def t37815 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37815_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,7,6,4,5] [] [] t37815 = true := by
  decide +kernel
def t37814 : CertTree := (.advance 4 6 t69717)
theorem t37814_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,0,6,4,5] [] [] t37814 = true := by
  dsimp only [t37814, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69717_ok]
  decide +kernel
def t37813 : CertTree := (.conflictDup 2 4 8 10)
theorem t37813_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,0,6,4,5] [] [] t37813 = true := by
  decide +kernel
def t37812 : CertTree := (.conflictDup 1 3 8 10)
theorem t37812_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,0,6,4,5] [] [] t37812 = true := by
  decide +kernel
def t37811 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37811_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,0,6,4,5] [7] [] t37811 = true := by
  decide +kernel
def t37810 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37810_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,6,7,4,5] [] [] t37810 = true := by
  decide +kernel
def t37809 : CertTree := (.dual 9998 [(385,p 0x2a520e290614828f1c831a3082),(384,p 0x2a520e290614828f1c83162882),(769,p 0x21080e1882)] [])
theorem t37809_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,6,0,4,5] [] [] t37809 = true := by
  decide +kernel
def t37808 : CertTree := (.conflictDup 2 4 8 10)
theorem t37808_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,6,0,4,5] [] [] t37808 = true := by
  decide +kernel
def t37807 : CertTree := (.conflictDup 1 3 8 10)
theorem t37807_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,6,0,4,5] [] [] t37807 = true := by
  decide +kernel
def t37806 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37806_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,6,0,4,5] [7] [] t37806 = true := by
  decide +kernel
def t37805 : CertTree := (.branch false t69712 [(1,t69713),(3,t69714),(6,t69715),(7,t69716)])
theorem t37805_ok : checkTreeNode 11 72 8 [3,0,2,0,1,6,0,0,4,5] [] [] t37805 = true := by
  dsimp only [t37805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69712_ok,t69713_ok,t69714_ok,t69715_ok,t69716_ok]
  decide +kernel
def t37804 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37804_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,7,5,4,6] [] [] t37804 = true := by
  decide +kernel
def t37803 : CertTree := (.advance 4 6 t69711)
theorem t37803_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,0,5,4,6] [] [] t37803 = true := by
  dsimp only [t37803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69711_ok]
  decide +kernel
def t37802 : CertTree := (.conflictDup 2 5 8 10)
theorem t37802_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,0,5,4,6] [] [] t37802 = true := by
  decide +kernel
def t37801 : CertTree := (.conflictDup 0 2 8 10)
theorem t37801_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,0,5,4,6] [] [] t37801 = true := by
  decide +kernel
def t37800 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37800_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,0,5,4,6] [7] [] t37800 = true := by
  decide +kernel
def t37799 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37799_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,5,7,4,6] [] [] t37799 = true := by
  decide +kernel
def t37798 : CertTree := (.dual 9998 [(385,p 0x2a520e290614828f1c831a3082),(384,p 0x2a520e290614828f1c83162882),(769,p 0x21080e1882)] [])
theorem t37798_ok : checkTreeNode 11 72 8 [3,0,2,0,1,7,5,0,4,6] [] [] t37798 = true := by
  decide +kernel
def t37797 : CertTree := (.conflictDup 2 5 8 10)
theorem t37797_ok : checkTreeNode 11 72 8 [3,0,2,7,1,0,5,0,4,6] [] [] t37797 = true := by
  decide +kernel
def t37796 : CertTree := (.conflictDup 0 2 8 10)
theorem t37796_ok : checkTreeNode 11 72 8 [3,7,2,0,1,0,5,0,4,6] [] [] t37796 = true := by
  decide +kernel
def t37795 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37795_ok : checkTreeNode 11 72 8 [3,0,2,0,1,0,5,0,4,6] [7] [] t37795 = true := by
  decide +kernel
def t17819 : CertTree := (.branch false t37811 [(1,t37812),(3,t37813),(5,t37814),(6,t37815)])
theorem t17819_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,6,4,5] [] [] t17819 = true := by
  dsimp only [t17819, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37811_ok,t37812_ok,t37813_ok,t37814_ok,t37815_ok]
  decide +kernel
def t17818 : CertTree := (.branch false t37806 [(1,t37807),(3,t37808),(5,t37809),(7,t37810)])
theorem t17818_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,6,0,4,5] [] [] t17818 = true := by
  dsimp only [t17818, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37806_ok,t37807_ok,t37808_ok,t37809_ok,t37810_ok]
  decide +kernel
def t17817 : CertTree := (.advance 4 6 t37805)
theorem t17817_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,0,0,4,5] [] [] t17817 = true := by
  dsimp only [t17817, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37805_ok]
  decide +kernel
def t17816 : CertTree := (.conflictDup 2 5 8 10)
theorem t17816_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,0,0,4,5] [] [] t17816 = true := by
  decide +kernel
def t17815 : CertTree := (.conflictDup 0 2 8 10)
theorem t17815_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,0,0,4,5] [] [] t17815 = true := by
  decide +kernel
def t17814 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17814_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,0,4,5] [6] [] t17814 = true := by
  decide +kernel
def t17813 : CertTree := (.branch false t37800 [(1,t37801),(3,t37802),(5,t37803),(6,t37804)])
theorem t17813_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,5,4,6] [] [] t17813 = true := by
  dsimp only [t17813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37800_ok,t37801_ok,t37802_ok,t37803_ok,t37804_ok]
  decide +kernel
def t17812 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17812_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,6,5,4,0] [] [] t17812 = true := by
  decide +kernel
def t17811 : CertTree := (.dual 10000 [(238,p 0x15294914a41524e612728d18831a3082),(714,p 0x15294914a41524e612728d1883162882),(477,p 0x2a52921ce70e1882),(5238,p 0x5294)] [])
theorem t17811_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,0,5,4,0] [] [] t17811 = true := by
  decide +kernel
def t17810 : CertTree := (.conflictDup 2 5 7 9)
theorem t17810_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,0,5,4,0] [] [] t17810 = true := by
  decide +kernel
def t17809 : CertTree := (.conflictDup 0 2 7 9)
theorem t17809_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,0,5,4,0] [] [] t17809 = true := by
  decide +kernel
def t17808 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f1883162882),(2,p 0x2a529229482a88e628d1483122082),(2,p 0xa94a48a52079e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t17808_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,0,5,4,0] [6] [] t17808 = true := by
  decide +kernel
def t17807 : CertTree := (.branch false t37795 [(1,t37796),(3,t37797),(5,t37798),(7,t37799)])
theorem t17807_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,5,0,4,6] [] [] t17807 = true := by
  dsimp only [t17807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37795_ok,t37796_ok,t37797_ok,t37798_ok,t37799_ok]
  decide +kernel
def t17806 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17806_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,5,6,4,0] [] [] t17806 = true := by
  decide +kernel
def t17805 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t17805_ok : checkTreeNode 11 72 7 [3,0,2,0,1,6,5,0,4,0] [] [] t17805 = true := by
  decide +kernel
def t17804 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t17804_ok : checkTreeNode 11 72 7 [3,0,2,6,1,0,5,0,4,0] [] [] t17804 = true := by
  decide +kernel
def t17803 : CertTree := (.dual 8 [(1,p 0x54a524a92838f1cc5162906),(1,p 0x54a524990838f1cc5162906)] [])
theorem t17803_ok : checkTreeNode 11 72 7 [3,6,2,0,1,0,5,0,4,0] [] [] t17803 = true := by
  decide +kernel
def t17802 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17802_ok : checkTreeNode 11 72 7 [3,0,2,0,1,0,5,0,4,0] [6] [] t17802 = true := by
  decide +kernel
def t6370 : CertTree := (.branch false t17814 [(1,t17815),(3,t17816),(5,t17817),(6,t17818),(7,t17819)])
theorem t6370_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,0,0,4,5] [] [] t6370 = true := by
  dsimp only [t6370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17814_ok,t17815_ok,t17816_ok,t17817_ok,t17818_ok,t17819_ok]
  decide +kernel
def t6369 : CertTree := (.branch false t17808 [(1,t17809),(3,t17810),(5,t17811),(6,t17812),(9,t17813)])
theorem t6369_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,0,5,4,0] [] [] t6369 = true := by
  dsimp only [t6369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17808_ok,t17809_ok,t17810_ok,t17811_ok,t17812_ok,t17813_ok]
  decide +kernel
def t6368 : CertTree := (.branch false t17802 [(1,t17803),(3,t17804),(5,t17805),(7,t17806),(9,t17807)])
theorem t6368_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,5,0,4,0] [] [] t6368 = true := by
  dsimp only [t6368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17802_ok,t17803_ok,t17804_ok,t17805_ok,t17806_ok,t17807_ok]
  decide +kernel
def t6367 : CertTree := (.dual 10000 [(714,p 0x2a529255528e614728f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t6367_ok : checkTreeNode 11 72 6 [3,0,2,0,1,5,0,0,4,0] [] [] t6367 = true := by
  decide +kernel
def t6366 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398818c3162882),(2,p 0x1529492aaa2398a18c4122082),(2,p 0xa94a4953cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t6366_ok : checkTreeNode 11 72 6 [3,0,2,5,1,0,0,0,4,0] [] [] t6366 = true := by
  decide +kernel
def t6365 : CertTree := (.dual 10000 [(152,p 0x2a52925533c731468c41852082902),(757,p 0x2a52925533c731458a41852082902),(606,p 0xa94a49344f1cc5162906),(1818,p 0x1529492679a318a),(1212,p 0x54a52439ce)] [])
theorem t6365_ok : checkTreeNode 11 72 6 [3,5,2,0,1,0,0,0,4,0] [] [] t6365 = true := by
  decide +kernel
def t6364 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6364_ok : checkTreeNode 11 72 6 [3,0,2,0,1,0,0,0,4,0] [5] [] t6364 = true := by
  decide +kernel
def t1779 : CertTree := (.branch false t6364 [(1,t6365),(3,t6366),(5,t6367),(6,t6368),(7,t6369),(9,t6370)])
theorem t1779_ok : checkTreeNode 11 72 5 [3,0,2,0,1,0,0,0,4,0] [] [] t1779 = true := by
  dsimp only [t1779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6364_ok,t6365_ok,t6366_ok,t6367_ok,t6368_ok,t6369_ok,t6370_ok]
  decide +kernel
end Pure11L72
