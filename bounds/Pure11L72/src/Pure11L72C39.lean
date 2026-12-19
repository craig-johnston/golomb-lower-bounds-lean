import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t206676 : CertTree := (.conflictDup 0 3 7 9)
theorem t206676_ok : checkTreeNode 11 72 13 [4,9,2,0,1,6,10,12,3,5] [] [] t206676 = true := by
  decide +kernel
def t206675 : CertTree := (.conflictDup 0 2 3 5)
theorem t206675_ok : checkTreeNode 11 72 13 [4,9,2,12,1,6,10,0,3,5] [] [] t206675 = true := by
  decide +kernel
def t206674 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t206674_ok : checkTreeNode 11 72 13 [4,9,2,0,1,6,10,0,3,5] [12] [] t206674 = true := by
  decide +kernel
def t182026 : CertTree := (.branch false t206674 [(3,t206675),(7,t206676)])
theorem t182026_ok : checkTreeNode 11 72 12 [4,9,2,0,1,6,10,0,3,5] [] [] t182026 = true := by
  dsimp only [t182026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206674_ok,t206675_ok,t206676_ok]
  decide +kernel
def t148732 : CertTree := (.conflictDup 0 3 7 9)
theorem t148732_ok : checkTreeNode 11 72 11 [5,6,2,0,1,0,9,10,3,4] [] [] t148732 = true := by
  decide +kernel
def t148731 : CertTree := (.conflictDup 0 2 4 6)
theorem t148731_ok : checkTreeNode 11 72 11 [5,6,2,0,1,10,9,0,3,4] [] [] t148731 = true := by
  decide +kernel
def t148730 : CertTree := (.conflictDup 0 2 3 5)
theorem t148730_ok : checkTreeNode 11 72 11 [5,6,2,10,1,0,9,0,3,4] [] [] t148730 = true := by
  decide +kernel
def t148729 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148729_ok : checkTreeNode 11 72 11 [5,6,2,0,1,0,9,0,3,4] [10] [] t148729 = true := by
  decide +kernel
def t148728 : CertTree := (.conflictDup 0 3 7 9)
theorem t148728_ok : checkTreeNode 11 72 11 [4,7,2,0,1,0,6,10,3,5] [] [] t148728 = true := by
  decide +kernel
def t148727 : CertTree := (.conflictDup 0 2 4 6)
theorem t148727_ok : checkTreeNode 11 72 11 [4,7,2,0,1,10,6,0,3,5] [] [] t148727 = true := by
  decide +kernel
def t148726 : CertTree := (.conflictDup 0 2 3 5)
theorem t148726_ok : checkTreeNode 11 72 11 [4,7,2,10,1,0,6,0,3,5] [] [] t148726 = true := by
  decide +kernel
def t148725 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148725_ok : checkTreeNode 11 72 11 [4,7,2,0,1,0,6,0,3,5] [10] [] t148725 = true := by
  decide +kernel
def t148724 : CertTree := (.conflictDup 4 7 7 10)
theorem t148724_ok : checkTreeNode 11 72 11 [4,0,2,0,1,6,10,9,3,5] [] [] t148724 = true := by
  decide +kernel
def t148723 : CertTree := (.conflictDup 3 6 7 10)
theorem t148723_ok : checkTreeNode 11 72 11 [4,0,2,10,1,6,0,9,3,5] [] [] t148723 = true := by
  decide +kernel
def t148722 : CertTree := (.conflictDup 1 3 7 9)
theorem t148722_ok : checkTreeNode 11 72 11 [4,10,2,0,1,6,0,9,3,5] [] [] t148722 = true := by
  decide +kernel
def t148721 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t148721_ok : checkTreeNode 11 72 11 [4,0,2,0,1,6,0,9,3,5] [10] [] t148721 = true := by
  decide +kernel
def t148720 : CertTree := (.conflictDup 0 2 7 9)
theorem t148720_ok : checkTreeNode 11 72 11 [4,9,2,0,1,6,0,10,3,5] [] [] t148720 = true := by
  decide +kernel
def t148719 : CertTree := (.advance 1 3 t182026)
theorem t148719_ok : checkTreeNode 11 72 11 [4,9,2,0,1,6,10,0,3,5] [] [] t148719 = true := by
  dsimp only [t148719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182026_ok]
  decide +kernel
def t148718 : CertTree := (.conflictDup 1 3 3 5)
theorem t148718_ok : checkTreeNode 11 72 11 [4,9,2,10,1,6,0,0,3,5] [] [] t148718 = true := by
  decide +kernel
def t148717 : CertTree := (.dual 30 [(1,p 0x2aa94730839478c41852082902),(2,p 0x2aa90730739468a41842082102),(2,p 0x153c73982908),(1,p 0x739c2108)] [])
theorem t148717_ok : checkTreeNode 11 72 11 [4,9,2,0,1,6,0,0,3,5] [10] [] t148717 = true := by
  decide +kernel
def t109406 : CertTree := (.conflictDup 0 3 7 10)
theorem t109406_ok : checkTreeNode 11 72 10 [6,8,2,0,1,0,5,9,3,4] [] [] t109406 = true := by
  decide +kernel
def t109405 : CertTree := (.conflictDup 0 2 5 7)
theorem t109405_ok : checkTreeNode 11 72 10 [6,8,2,0,1,9,5,0,3,4] [] [] t109405 = true := by
  decide +kernel
def t109404 : CertTree := (.conflictDup 1 3 3 5)
theorem t109404_ok : checkTreeNode 11 72 10 [6,8,2,9,1,0,5,0,3,4] [] [] t109404 = true := by
  decide +kernel
def t109403 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109403_ok : checkTreeNode 11 72 10 [6,8,2,0,1,0,5,0,3,4] [9] [] t109403 = true := by
  decide +kernel
def t109402 : CertTree := (.conflictDup 0 3 6 8)
theorem t109402_ok : checkTreeNode 11 72 10 [5,8,2,0,1,0,6,9,3,4] [] [] t109402 = true := by
  decide +kernel
def t109401 : CertTree := (.conflictDup 0 3 5 7)
theorem t109401_ok : checkTreeNode 11 72 10 [5,8,2,0,1,9,6,0,3,4] [] [] t109401 = true := by
  decide +kernel
def t109400 : CertTree := (.conflictDup 1 3 3 5)
theorem t109400_ok : checkTreeNode 11 72 10 [5,8,2,9,1,0,6,0,3,4] [] [] t109400 = true := by
  decide +kernel
def t109399 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109399_ok : checkTreeNode 11 72 10 [5,8,2,0,1,0,6,0,3,4] [9] [] t109399 = true := by
  decide +kernel
def t109398 : CertTree := (.dual 4 [(1,p 0x44d18c5162906),(1,p 0x79a318a),(1,p 0x39ce)] [])
theorem t109398_ok : checkTreeNode 11 72 10 [5,6,2,0,1,0,0,9,3,4] [] [] t109398 = true := by
  decide +kernel
def t109397 : CertTree := (.branch false t148729 [(3,t148730),(5,t148731),(7,t148732)])
theorem t109397_ok : checkTreeNode 11 72 10 [5,6,2,0,1,0,9,0,3,4] [] [] t109397 = true := by
  dsimp only [t109397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148729_ok,t148730_ok,t148731_ok,t148732_ok]
  decide +kernel
def t109396 : CertTree := (.dual 4 [(1,p 0xa9e39cc1ce5162906),(1,p 0x2239ce)] [])
theorem t109396_ok : checkTreeNode 11 72 10 [5,6,2,0,1,9,0,0,3,4] [] [] t109396 = true := by
  decide +kernel
def t109395 : CertTree := (.conflictDup 0 2 2 4)
theorem t109395_ok : checkTreeNode 11 72 10 [5,6,2,9,1,0,0,0,3,4] [] [] t109395 = true := by
  decide +kernel
def t109394 : CertTree := (.dual 30 [(1,p 0x55554831478c41852082902),(2,p 0x55544731468a41842082102),(2,p 0x54f3c63142908),(1,p 0x3c63182108)] [])
theorem t109394_ok : checkTreeNode 11 72 10 [5,6,2,0,1,0,0,0,3,4] [9] [] t109394 = true := by
  decide +kernel
def t109393 : CertTree := (.branch false t148725 [(3,t148726),(5,t148727),(7,t148728)])
theorem t109393_ok : checkTreeNode 11 72 10 [4,7,2,0,1,0,6,0,3,5] [] [] t109393 = true := by
  dsimp only [t109393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148725_ok,t148726_ok,t148727_ok,t148728_ok]
  decide +kernel
def t109392 : CertTree := (.branch false t148721 [(1,t148722),(3,t148723),(6,t148724)])
theorem t109392_ok : checkTreeNode 11 72 10 [4,0,2,0,1,6,0,9,3,5] [] [] t109392 = true := by
  dsimp only [t109392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148721_ok,t148722_ok,t148723_ok,t148724_ok]
  decide +kernel
def t109391 : CertTree := (.dual 13 [(1,p 0x2a520e290614828f1c831a2882),(1,p 0x84201884)] [])
theorem t109391_ok : checkTreeNode 11 72 10 [4,0,2,0,1,6,9,0,3,5] [] [] t109391 = true := by
  decide +kernel
def t109390 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t109390_ok : checkTreeNode 11 72 10 [4,0,2,9,1,6,0,0,3,5] [] [] t109390 = true := by
  decide +kernel
def t109389 : CertTree := (.branch false t148717 [(3,t148718),(6,t148719),(7,t148720)])
theorem t109389_ok : checkTreeNode 11 72 10 [4,9,2,0,1,6,0,0,3,5] [] [] t109389 = true := by
  dsimp only [t109389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148717_ok,t148718_ok,t148719_ok,t148720_ok]
  decide +kernel
def t109388 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t109388_ok : checkTreeNode 11 72 10 [4,0,2,0,1,6,0,0,3,5] [9] [] t109388 = true := by
  decide +kernel
def t69766 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69766_ok : checkTreeNode 11 72 9 [6,0,2,0,1,0,5,8,3,4] [] [] t69766 = true := by
  decide +kernel
def t69765 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c831a2882),(385,p 0x25080e1882),(1538,p 0x1084)] [])
theorem t69765_ok : checkTreeNode 11 72 9 [6,0,2,0,1,8,5,0,3,4] [] [] t69765 = true := by
  decide +kernel
def t69764 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69764_ok : checkTreeNode 11 72 9 [6,0,2,8,1,0,5,0,3,4] [] [] t69764 = true := by
  decide +kernel
def t69763 : CertTree := (.branch false t109403 [(3,t109404),(5,t109405),(7,t109406)])
theorem t69763_ok : checkTreeNode 11 72 9 [6,8,2,0,1,0,5,0,3,4] [] [] t69763 = true := by
  dsimp only [t69763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109403_ok,t109404_ok,t109405_ok,t109406_ok]
  decide +kernel
def t69762 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69762_ok : checkTreeNode 11 72 9 [6,0,2,0,1,0,5,0,3,4] [8] [] t69762 = true := by
  decide +kernel
def t69761 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69761_ok : checkTreeNode 11 72 9 [5,0,2,0,1,0,8,6,3,4] [] [] t69761 = true := by
  decide +kernel
def t69760 : CertTree := (.conflictDup 4 6 7 9)
theorem t69760_ok : checkTreeNode 11 72 9 [5,0,2,0,1,8,0,6,3,4] [] [] t69760 = true := by
  decide +kernel
def t69759 : CertTree := (.conflictDup 3 5 7 9)
theorem t69759_ok : checkTreeNode 11 72 9 [5,0,2,8,1,0,0,6,3,4] [] [] t69759 = true := by
  decide +kernel
def t69758 : CertTree := (.conflictDup 0 2 7 10)
theorem t69758_ok : checkTreeNode 11 72 9 [5,8,2,0,1,0,0,6,3,4] [] [] t69758 = true := by
  decide +kernel
def t69757 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t69757_ok : checkTreeNode 11 72 9 [5,0,2,0,1,0,0,6,3,4] [8] [] t69757 = true := by
  decide +kernel
def t69756 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t69756_ok : checkTreeNode 11 72 9 [5,0,2,0,1,0,6,8,3,4] [] [] t69756 = true := by
  decide +kernel
def t69755 : CertTree := (.dual 9999 [(769,p 0x2a520e290614828f1c831a2882),(385,p 0x25080e1882),(1538,p 0x1084)] [])
theorem t69755_ok : checkTreeNode 11 72 9 [5,0,2,0,1,8,6,0,3,4] [] [] t69755 = true := by
  decide +kernel
def t69754 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69754_ok : checkTreeNode 11 72 9 [5,0,2,8,1,0,6,0,3,4] [] [] t69754 = true := by
  decide +kernel
def t69753 : CertTree := (.branch false t109399 [(3,t109400),(5,t109401),(7,t109402)])
theorem t69753_ok : checkTreeNode 11 72 9 [5,8,2,0,1,0,6,0,3,4] [] [] t69753 = true := by
  dsimp only [t69753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109399_ok,t109400_ok,t109401_ok,t109402_ok]
  decide +kernel
def t69752 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t69752_ok : checkTreeNode 11 72 9 [5,0,2,0,1,0,6,0,3,4] [8] [] t69752 = true := by
  decide +kernel
def t69751 : CertTree := (.branch false t109394 [(3,t109395),(5,t109396),(6,t109397),(7,t109398)])
theorem t69751_ok : checkTreeNode 11 72 9 [5,6,2,0,1,0,0,0,3,4] [] [] t69751 = true := by
  dsimp only [t69751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109394_ok,t109395_ok,t109396_ok,t109397_ok,t109398_ok]
  decide +kernel
def t69750 : CertTree := (.advance 1 3 t109393)
theorem t69750_ok : checkTreeNode 11 72 9 [4,7,2,0,1,0,6,0,3,5] [] [] t69750 = true := by
  dsimp only [t69750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109393_ok]
  decide +kernel
def t69749 : CertTree := (.branch false t109388 [(1,t109389),(3,t109390),(6,t109391),(7,t109392)])
theorem t69749_ok : checkTreeNode 11 72 9 [4,0,2,0,1,6,0,0,3,5] [] [] t69749 = true := by
  dsimp only [t69749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109388_ok,t109389_ok,t109390_ok,t109391_ok,t109392_ok]
  decide +kernel
def t37910 : CertTree := (.branch false t69762 [(1,t69763),(3,t69764),(5,t69765),(7,t69766)])
theorem t37910_ok : checkTreeNode 11 72 8 [6,0,2,0,1,0,5,0,3,4] [] [] t37910 = true := by
  dsimp only [t37910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69762_ok,t69763_ok,t69764_ok,t69765_ok,t69766_ok]
  decide +kernel
def t37909 : CertTree := (.branch false t69757 [(1,t69758),(3,t69759),(5,t69760),(6,t69761)])
theorem t37909_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,0,6,3,4] [] [] t37909 = true := by
  dsimp only [t37909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69757_ok,t69758_ok,t69759_ok,t69760_ok,t69761_ok]
  decide +kernel
def t37908 : CertTree := (.branch false t69752 [(1,t69753),(3,t69754),(5,t69755),(7,t69756)])
theorem t37908_ok : checkTreeNode 11 72 8 [5,0,2,0,1,0,6,0,3,4] [] [] t37908 = true := by
  dsimp only [t37908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69752_ok,t69753_ok,t69754_ok,t69755_ok,t69756_ok]
  decide +kernel
def t37907 : CertTree := (.advance 1 3 t69751)
theorem t37907_ok : checkTreeNode 11 72 8 [5,6,2,0,1,0,0,0,3,4] [] [] t37907 = true := by
  dsimp only [t37907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69751_ok]
  decide +kernel
def t37906 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37906_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,7,6,3,5] [] [] t37906 = true := by
  decide +kernel
def t37905 : CertTree := (.conflictDup 4 6 8 10)
theorem t37905_ok : checkTreeNode 11 72 8 [4,0,2,0,1,7,0,6,3,5] [] [] t37905 = true := by
  decide +kernel
def t37904 : CertTree := (.conflictDup 3 5 8 10)
theorem t37904_ok : checkTreeNode 11 72 8 [4,0,2,7,1,0,0,6,3,5] [] [] t37904 = true := by
  decide +kernel
def t37903 : CertTree := (.conflictDup 1 3 7 9)
theorem t37903_ok : checkTreeNode 11 72 8 [4,7,2,0,1,0,0,6,3,5] [] [] t37903 = true := by
  decide +kernel
def t37902 : CertTree := (.dual 30 [(1,p 0x2aa90628f1883162882),(2,p 0x2a88e628d1483122082),(2,p 0x79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t37902_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,0,6,3,5] [7] [] t37902 = true := by
  decide +kernel
def t37901 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37901_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,6,7,3,5] [] [] t37901 = true := by
  decide +kernel
def t37900 : CertTree := (.conflictDup 4 6 8 10)
theorem t37900_ok : checkTreeNode 11 72 8 [4,0,2,0,1,7,6,0,3,5] [] [] t37900 = true := by
  decide +kernel
def t37899 : CertTree := (.conflictDup 3 5 8 10)
theorem t37899_ok : checkTreeNode 11 72 8 [4,0,2,7,1,0,6,0,3,5] [] [] t37899 = true := by
  decide +kernel
def t37898 : CertTree := (.advance 8 10 t69750)
theorem t37898_ok : checkTreeNode 11 72 8 [4,7,2,0,1,0,6,0,3,5] [] [] t37898 = true := by
  dsimp only [t37898, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69750_ok]
  decide +kernel
def t37897 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37897_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,6,0,3,5] [7] [] t37897 = true := by
  decide +kernel
def t37896 : CertTree := (.advance 8 10 t69749)
theorem t37896_ok : checkTreeNode 11 72 8 [4,0,2,0,1,6,0,0,3,5] [] [] t37896 = true := by
  dsimp only [t37896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69749_ok]
  decide +kernel
def t37895 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t37895_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,5,7,3,6] [] [] t37895 = true := by
  decide +kernel
def t37894 : CertTree := (.dual 9998 [(625,p 0x2a520e290614828f1c831a3082),(208,p 0x2a520e290614828f14830e1882),(834,p 0xa1082)] [])
theorem t37894_ok : checkTreeNode 11 72 8 [4,0,2,0,1,7,5,0,3,6] [] [] t37894 = true := by
  decide +kernel
def t37893 : CertTree := (.conflictDup 2 4 8 10)
theorem t37893_ok : checkTreeNode 11 72 8 [4,0,2,7,1,0,5,0,3,6] [] [] t37893 = true := by
  decide +kernel
def t37892 : CertTree := (.conflictDup 1 3 8 10)
theorem t37892_ok : checkTreeNode 11 72 8 [4,7,2,0,1,0,5,0,3,6] [] [] t37892 = true := by
  decide +kernel
def t37891 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t37891_ok : checkTreeNode 11 72 8 [4,0,2,0,1,0,5,0,3,6] [7] [] t37891 = true := by
  decide +kernel
def t17892 : CertTree := (.dual 30 [(1,p 0x1520c51e31062cb),(2,p 0x111cc51a2906249),(2,p 0x3c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t17892_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,5,6,3,4] [] [] t17892 = true := by
  decide +kernel
def t17891 : CertTree := (.conflictDup 4 6 8 10)
theorem t17891_ok : checkTreeNode 11 72 7 [0,0,2,0,1,6,5,0,3,4] [] [] t17891 = true := by
  decide +kernel
def t17890 : CertTree := (.conflictDup 3 5 8 10)
theorem t17890_ok : checkTreeNode 11 72 7 [0,0,2,6,1,0,5,0,3,4] [] [] t17890 = true := by
  decide +kernel
def t17889 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f18830c410b),(555,p 0x54a41c78e628b14830a4107),(5556,p 0x3)] [])
theorem t17889_ok : checkTreeNode 11 72 7 [0,6,2,0,1,0,5,0,3,4] [] [] t17889 = true := by
  decide +kernel
def t17888 : CertTree := (.advance 8 10 t37910)
theorem t17888_ok : checkTreeNode 11 72 7 [6,0,2,0,1,0,5,0,3,4] [] [] t17888 = true := by
  dsimp only [t17888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37910_ok]
  decide +kernel
def t17887 : CertTree := (.dual 30 [(1,p 0xa94839520c51e31062cb),(2,p 0xa9483911cc51a2906249),(2,p 0x52103c631429081c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t17887_ok : checkTreeNode 11 72 7 [0,0,2,0,1,0,5,0,3,4] [6] [] t17887 = true := by
  decide +kernel
def t17886 : CertTree := (.advance 8 10 t37909)
theorem t17886_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,0,6,3,4] [] [] t17886 = true := by
  dsimp only [t17886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37909_ok]
  decide +kernel
def t17885 : CertTree := (.advance 8 10 t37908)
theorem t17885_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,6,0,3,4] [] [] t17885 = true := by
  dsimp only [t17885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37908_ok]
  decide +kernel
def t17884 : CertTree := (.conflictDup 4 6 8 10)
theorem t17884_ok : checkTreeNode 11 72 7 [5,0,2,0,1,6,0,0,3,4] [] [] t17884 = true := by
  decide +kernel
def t17883 : CertTree := (.conflictDup 3 5 8 10)
theorem t17883_ok : checkTreeNode 11 72 7 [5,0,2,6,1,0,0,0,3,4] [] [] t17883 = true := by
  decide +kernel
def t17882 : CertTree := (.advance 8 10 t37907)
theorem t17882_ok : checkTreeNode 11 72 7 [5,6,2,0,1,0,0,0,3,4] [] [] t17882 = true := by
  dsimp only [t17882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37907_ok]
  decide +kernel
def t17881 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17881_ok : checkTreeNode 11 72 7 [5,0,2,0,1,0,0,0,3,4] [6] [] t17881 = true := by
  decide +kernel
def t17880 : CertTree := (.branch false t37902 [(1,t37903),(3,t37904),(5,t37905),(6,t37906)])
theorem t17880_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,0,6,3,5] [] [] t17880 = true := by
  dsimp only [t17880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37902_ok,t37903_ok,t37904_ok,t37905_ok,t37906_ok]
  decide +kernel
def t17879 : CertTree := (.branch false t37897 [(1,t37898),(3,t37899),(5,t37900),(7,t37901)])
theorem t17879_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,6,0,3,5] [] [] t17879 = true := by
  dsimp only [t17879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37897_ok,t37898_ok,t37899_ok,t37900_ok,t37901_ok]
  decide +kernel
def t17878 : CertTree := (.advance 4 6 t37896)
theorem t17878_ok : checkTreeNode 11 72 7 [4,0,2,0,1,6,0,0,3,5] [] [] t17878 = true := by
  dsimp only [t17878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37896_ok]
  decide +kernel
def t17877 : CertTree := (.conflictDup 2 4 8 10)
theorem t17877_ok : checkTreeNode 11 72 7 [4,0,2,6,1,0,0,0,3,5] [] [] t17877 = true := by
  decide +kernel
def t17876 : CertTree := (.conflictDup 1 3 8 10)
theorem t17876_ok : checkTreeNode 11 72 7 [4,6,2,0,1,0,0,0,3,5] [] [] t17876 = true := by
  decide +kernel
def t17875 : CertTree := (.dual 30 [(1,p 0xaaaa90628f1883162882),(2,p 0xaaa88e628d1483122082),(2,p 0x2a79e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t17875_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,0,0,3,5] [6] [] t17875 = true := by
  decide +kernel
def t17874 : CertTree := (.branch false t37891 [(1,t37892),(3,t37893),(5,t37894),(7,t37895)])
theorem t17874_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,5,0,3,6] [] [] t17874 = true := by
  dsimp only [t17874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t37891_ok,t37892_ok,t37893_ok,t37894_ok,t37895_ok]
  decide +kernel
def t17873 : CertTree := (.dual 9998 [(247,p 0x15294914a40a51c990628d1483162882),(185,p 0x15294914a40a51c990628b1483162882),(617,p 0x15294914a40a51c990628b1483122082),(247,p 0x15294914a40a51c890628b1483122082),(185,p 0x15294914a40a51c88e628b1483122082),(62,p 0x294a0e1882)] [])
theorem t17873_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,5,6,3,0] [] [] t17873 = true := by
  decide +kernel
def t17872 : CertTree := (.dual 10000 [(714,p 0x1529492a520e290614828f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t17872_ok : checkTreeNode 11 72 7 [4,0,2,0,1,6,5,0,3,0] [] [] t17872 = true := by
  decide +kernel
def t17871 : CertTree := (.dual 30 [(1,p 0x1529492a520e548314398818c3162882),(2,p 0xa94a495290722398a18c4122082),(2,p 0x15294914840f18c50e1882),(1,p 0x2a529218c60a1082),(9,p 0x5294)] [])
theorem t17871_ok : checkTreeNode 11 72 7 [4,0,2,6,1,0,5,0,3,0] [] [] t17871 = true := by
  decide +kernel
def t17870 : CertTree := (.dual 8 [(1,p 0x54a524a92838f1cc5162906),(1,p 0x54a524990838f1cc5162906)] [])
theorem t17870_ok : checkTreeNode 11 72 7 [4,6,2,0,1,0,5,0,3,0] [] [] t17870 = true := by
  decide +kernel
def t17869 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t17869_ok : checkTreeNode 11 72 7 [4,0,2,0,1,0,5,0,3,0] [6] [] t17869 = true := by
  decide +kernel
def t6419 : CertTree := (.dual 10000 [(392,p 0x55528c51a31062c9),(196,p 0x55320c51a31062c9),(1177,p 0x4cd18c51629061c7),(588,p 0x1a318a1c3)] [])
theorem t6419_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,0,5,3,4] [] [] t6419 = true := by
  decide +kernel
def t6418 : CertTree := (.branch false t17887 [(0,t17888),(1,t17889),(3,t17890),(5,t17891),(7,t17892)])
theorem t6418_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,5,0,3,4] [] [] t6418 = true := by
  dsimp only [t6418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17887_ok,t17888_ok,t17889_ok,t17890_ok,t17891_ok,t17892_ok]
  decide +kernel
def t6417 : CertTree := (.dual 10000 [(278,p 0xaaa51cc24e51e390634d),(555,p 0xaaa51cc24e51a3106349),(278,p 0x151ce71221061c7),(833,p 0x1c3),(4445,p 0x3)] [])
theorem t6417_ok : checkTreeNode 11 72 6 [0,0,2,0,1,5,0,0,3,4] [] [] t6417 = true := by
  decide +kernel
def t6416 : CertTree := (.conflictDup 2 4 8 10)
theorem t6416_ok : checkTreeNode 11 72 6 [0,0,2,5,1,0,0,0,3,4] [] [] t6416 = true := by
  decide +kernel
def t6415 : CertTree := (.conflictDup 1 3 8 10)
theorem t6415_ok : checkTreeNode 11 72 6 [0,5,2,0,1,0,0,0,3,4] [] [] t6415 = true := by
  decide +kernel
def t6414 : CertTree := (.branch false t17881 [(1,t17882),(3,t17883),(5,t17884),(6,t17885),(7,t17886)])
theorem t6414_ok : checkTreeNode 11 72 6 [5,0,2,0,1,0,0,0,3,4] [] [] t6414 = true := by
  dsimp only [t6414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17881_ok,t17882_ok,t17883_ok,t17884_ok,t17885_ok,t17886_ok]
  decide +kernel
def t6413 : CertTree := (.dual 30 [(1,p 0x1555520c51e31062cb),(2,p 0x155511cc51a2906249),(2,p 0x54f3c631429081c7),(1,p 0x3c63182108145),(9,p 0x3)] [])
theorem t6413_ok : checkTreeNode 11 72 6 [0,0,2,0,1,0,0,0,3,4] [5] [] t6413 = true := by
  decide +kernel
def t6412 : CertTree := (.branch false t17875 [(1,t17876),(3,t17877),(5,t17878),(6,t17879),(7,t17880)])
theorem t6412_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,0,0,3,5] [] [] t6412 = true := by
  dsimp only [t6412, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17875_ok,t17876_ok,t17877_ok,t17878_ok,t17879_ok,t17880_ok]
  decide +kernel
def t6411 : CertTree := (.dual 10000 [(789,p 0x2a529229482a992628d1883162882),(264,p 0x2a529229482678c628b14830e1882),(263,p 0x2a529229482268c628b14830e1882),(131,p 0x54a524529044d18c50e1882),(264,p 0x54a52452903cd18c50e1882)] [])
theorem t6411_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,0,5,3,0] [] [] t6411 = true := by
  decide +kernel
def t6410 : CertTree := (.branch false t17869 [(1,t17870),(3,t17871),(5,t17872),(7,t17873),(9,t17874)])
theorem t6410_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,5,0,3,0] [] [] t6410 = true := by
  dsimp only [t6410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t17869_ok,t17870_ok,t17871_ok,t17872_ok,t17873_ok,t17874_ok]
  decide +kernel
def t6409 : CertTree := (.dual 10000 [(714,p 0x2a529255528e614728f1c831a3082),(715,p 0x2a529225080e1882),(3571,p 0x5294)] [])
theorem t6409_ok : checkTreeNode 11 72 6 [4,0,2,0,1,5,0,0,3,0] [] [] t6409 = true := by
  decide +kernel
def t6408 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398818c3162882),(2,p 0x1529492aaa2398a18c4122082),(2,p 0xa94a4953cf18c50e1882),(1,p 0xa94a48f18c60a1082),(9,p 0x5294)] [])
theorem t6408_ok : checkTreeNode 11 72 6 [4,0,2,5,1,0,0,0,3,0] [] [] t6408 = true := by
  decide +kernel
def t6407 : CertTree := (.dual 10000 [(152,p 0x2a52925533c731468c41852082902),(757,p 0x2a52925533c731458a41852082902),(606,p 0xa94a49344f1cc5162906),(1818,p 0x1529492679a318a),(1212,p 0x54a52439ce)] [])
theorem t6407_ok : checkTreeNode 11 72 6 [4,5,2,0,1,0,0,0,3,0] [] [] t6407 = true := by
  decide +kernel
def t6406 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628f1883162882),(2,p 0x54a524aaa88e628d1483122082),(2,p 0x1529492a79e318a14840e1882),(1,p 0x1529491e318c10840a1082),(9,p 0x5294)] [])
theorem t6406_ok : checkTreeNode 11 72 6 [4,0,2,0,1,0,0,0,3,0] [5] [] t6406 = true := by
  decide +kernel
def t1804 : CertTree := (.branch false t6413 [(0,t6414),(1,t6415),(3,t6416),(5,t6417),(6,t6418),(7,t6419)])
theorem t1804_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,0,0,3,4] [] [] t1804 = true := by
  dsimp only [t1804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6413_ok,t6414_ok,t6415_ok,t6416_ok,t6417_ok,t6418_ok,t6419_ok]
  decide +kernel
def t1803 : CertTree := (.dual 10000 [(652,p 0x54a524529055524c51a31062cb),(435,p 0x54a52452904cf18c51629061c7),(326,p 0x54a524529044d18c51629061c7),(109,p 0x54a52452903cd18c51629061c7),(326,p 0xa94a48a52079a318a1c7),(3152,p 0x14a503)] [])
theorem t1803_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,0,4,3,0] [] [] t1803 = true := by
  decide +kernel
def t1802 : CertTree := (.dual 10003 [(417,p 0x54a524a94839524c51e390634b),(277,p 0x54a524a9483911cc5162906247),(417,p 0x54a524a92838f1cc5162906247),(278,p 0x54a524a92838f1cc51629061c7),(833,p 0x2a52921c3),(3056,p 0x14a503)] [])
theorem t1802_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,4,0,3,0] [] [] t1802 = true := by
  decide +kernel
def t1801 : CertTree := (.dual 10000 [(714,p 0x54a524aaa51cc28e51e390634d),(715,p 0x54a5244a101c7),(3571,p 0x14a503)] [])
theorem t1801_ok : checkTreeNode 11 72 5 [0,0,2,0,1,4,0,0,3,0] [] [] t1801 = true := by
  decide +kernel
def t1800 : CertTree := (.dual 30 [(1,p 0x54a524aaaa90628731031862cb),(2,p 0x2a52925554473143188249),(2,p 0x1529492a79e318a1c7),(1,p 0x1529491e318c145),(9,p 0x14a503)] [])
theorem t1800_ok : checkTreeNode 11 72 5 [0,0,2,4,1,0,0,0,3,0] [] [] t1800 = true := by
  decide +kernel
def t1799 : CertTree := (.dual 10001 [(667,p 0x54a524aaa890628d14830a410b),(666,p 0x54a524aa678e628b14830a4107),(1334,p 0x54a52489e68c6287),(666,p 0x14a503)] [])
theorem t1799_ok : checkTreeNode 11 72 5 [0,4,2,0,1,0,0,0,3,0] [] [] t1799 = true := by
  decide +kernel
def t1798 : CertTree := (.branch false t6406 [(1,t6407),(3,t6408),(5,t6409),(6,t6410),(7,t6411),(9,t6412)])
theorem t1798_ok : checkTreeNode 11 72 5 [4,0,2,0,1,0,0,0,3,0] [] [] t1798 = true := by
  dsimp only [t1798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6406_ok,t6407_ok,t6408_ok,t6409_ok,t6410_ok,t6411_ok,t6412_ok]
  decide +kernel
def t1797 : CertTree := (.dual 30 [(1,p 0xa94a49555520c51e31062cb),(2,p 0xa94a4955511cc51a2906249),(2,p 0x2a529254f3c631429081c7),(1,p 0x2a52923c63182108145),(9,p 0x14a503)] [])
theorem t1797_ok : checkTreeNode 11 72 5 [0,0,2,0,1,0,0,0,3,0] [4] [] t1797 = true := by
  decide +kernel
def t347 : CertTree := (.dual 30 [(1,p 0x1555529072a418a3cd2cb),(2,p 0x15555290722398a34b249),(2,p 0x55529081e318a2c71c7),(1,p 0xa9494863182108145),(9,p 0x14a503)] [])
theorem t347_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,2,0,0,0] [3] [] t347 = true := by
  decide +kernel
def t345 : CertTree := (.branch false t1797 [(0,t1798),(1,t1799),(3,t1800),(5,t1801),(6,t1802),(7,t1803),(9,t1804)])
theorem t345_ok : checkTreeNode 11 72 4 [0,0,2,0,1,0,0,0,3,0] [] [] t345 = true := by
  dsimp only [t345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1797_ok,t1798_ok,t1799_ok,t1800_ok,t1801_ok,t1802_ok,t1803_ok,t1804_ok]
  decide +kernel
end Pure11L72
