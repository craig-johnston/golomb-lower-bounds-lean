import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t148818 : CertTree := (.dual 10 [(2,p 0x1e398a2c520c2104),(1,p 0x1a318a)] [])
theorem t148818_ok : checkTreeNode 11 72 11 [6,3,5,0,1,0,2,10,7,4] [] [] t148818 = true := by
  decide +kernel
def t148817 : CertTree := (.conflictDup 4 6 8 10)
theorem t148817_ok : checkTreeNode 11 72 11 [6,3,5,0,1,10,2,0,7,4] [] [] t148817 = true := by
  decide +kernel
def t148816 : CertTree := (.conflictDup 3 5 8 10)
theorem t148816_ok : checkTreeNode 11 72 11 [6,3,5,10,1,0,2,0,7,4] [] [] t148816 = true := by
  decide +kernel
def t148815 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148815_ok : checkTreeNode 11 72 11 [6,3,5,0,1,0,2,0,7,4] [10] [] t148815 = true := by
  decide +kernel
def t148814 : CertTree := (.dual 4 [(1,p 0xf1cc5162906)] [])
theorem t148814_ok : checkTreeNode 11 72 11 [5,3,6,0,1,0,2,10,7,4] [] [] t148814 = true := by
  decide +kernel
def t148813 : CertTree := (.conflictDup 4 6 8 10)
theorem t148813_ok : checkTreeNode 11 72 11 [5,3,6,0,1,10,2,0,7,4] [] [] t148813 = true := by
  decide +kernel
def t148812 : CertTree := (.conflictDup 3 5 8 10)
theorem t148812_ok : checkTreeNode 11 72 11 [5,3,6,10,1,0,2,0,7,4] [] [] t148812 = true := by
  decide +kernel
def t148811 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t148811_ok : checkTreeNode 11 72 11 [5,3,6,0,1,0,2,0,7,4] [10] [] t148811 = true := by
  decide +kernel
def t109507 : CertTree := (.branch false t148815 [(3,t148816),(5,t148817),(7,t148818)])
theorem t109507_ok : checkTreeNode 11 72 10 [6,3,5,0,1,0,2,0,7,4] [] [] t109507 = true := by
  dsimp only [t109507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148815_ok,t148816_ok,t148817_ok,t148818_ok]
  decide +kernel
def t109506 : CertTree := (.branch false t148811 [(3,t148812),(5,t148813),(7,t148814)])
theorem t109506_ok : checkTreeNode 11 72 10 [5,3,6,0,1,0,2,0,7,4] [] [] t109506 = true := by
  dsimp only [t109506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148811_ok,t148812_ok,t148813_ok,t148814_ok]
  decide +kernel
def t109505 : CertTree := (.conflictDup 5 7 8 10)
theorem t109505_ok : checkTreeNode 11 72 10 [4,3,0,0,1,9,2,8,6,5] [] [] t109505 = true := by
  decide +kernel
def t109504 : CertTree := (.conflictDup 3 5 6 8)
theorem t109504_ok : checkTreeNode 11 72 10 [4,3,0,9,1,0,2,8,6,5] [] [] t109504 = true := by
  decide +kernel
def t109503 : CertTree := (.conflictDup 0 3 6 9)
theorem t109503_ok : checkTreeNode 11 72 10 [4,3,9,0,1,0,2,8,6,5] [] [] t109503 = true := by
  decide +kernel
def t109502 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t109502_ok : checkTreeNode 11 72 10 [4,3,0,0,1,0,2,8,6,5] [9] [] t109502 = true := by
  decide +kernel
def t69925 : CertTree := (.conflictDup 0 2 6 8)
theorem t69925_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,2,8,7,5] [] [] t69925 = true := by
  decide +kernel
def t69924 : CertTree := (.conflictDup 0 2 5 7)
theorem t69924_ok : checkTreeNode 11 72 9 [4,6,3,0,1,8,2,0,7,5] [] [] t69924 = true := by
  decide +kernel
def t69923 : CertTree := (.conflictDup 2 5 8 10)
theorem t69923_ok : checkTreeNode 11 72 9 [4,6,3,8,1,0,2,0,7,5] [] [] t69923 = true := by
  decide +kernel
def t69922 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69922_ok : checkTreeNode 11 72 9 [4,6,3,0,1,0,2,0,7,5] [8] [] t69922 = true := by
  decide +kernel
def t69921 : CertTree := (.advance 0 2 t109507)
theorem t69921_ok : checkTreeNode 11 72 9 [6,3,5,0,1,0,2,0,7,4] [] [] t69921 = true := by
  dsimp only [t69921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109507_ok]
  decide +kernel
def t69920 : CertTree := (.advance 1 3 t109506)
theorem t69920_ok : checkTreeNode 11 72 9 [5,3,6,0,1,0,2,0,7,4] [] [] t69920 = true := by
  dsimp only [t69920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109506_ok]
  decide +kernel
def t69919 : CertTree := (.branch false t109502 [(2,t109503),(3,t109504),(5,t109505)])
theorem t69919_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,2,8,6,5] [] [] t69919 = true := by
  dsimp only [t69919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109502_ok,t109503_ok,t109504_ok,t109505_ok]
  decide +kernel
def t69918 : CertTree := (.conflictDup 4 7 8 10)
theorem t69918_ok : checkTreeNode 11 72 9 [4,3,0,0,1,8,2,0,6,5] [] [] t69918 = true := by
  decide +kernel
def t69917 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t69917_ok : checkTreeNode 11 72 9 [4,3,0,8,1,0,2,0,6,5] [] [] t69917 = true := by
  decide +kernel
def t69916 : CertTree := (.conflictDup 1 3 8 10)
theorem t69916_ok : checkTreeNode 11 72 9 [4,3,8,0,1,0,2,0,6,5] [] [] t69916 = true := by
  decide +kernel
def t69915 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69915_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,2,0,6,5] [8] [] t69915 = true := by
  decide +kernel
def t69914 : CertTree := (.conflictDup 0 3 8 10)
theorem t69914_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,2,0,8,5] [] [] t69914 = true := by
  decide +kernel
def t69913 : CertTree := (.dual 10002 [(714,p 0x54a4a0524e44831478a41852082902),(715,p 0x15292814939120c5162906),(1428,p 0x4a52)] [])
theorem t69913_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,2,8,0,5] [] [] t69913 = true := by
  decide +kernel
def t69912 : CertTree := (.conflictDup 1 3 4 6)
theorem t69912_ok : checkTreeNode 11 72 9 [4,3,6,0,1,8,2,0,0,5] [] [] t69912 = true := by
  decide +kernel
def t69911 : CertTree := (.conflictDup 1 3 3 5)
theorem t69911_ok : checkTreeNode 11 72 9 [4,3,6,8,1,0,2,0,0,5] [] [] t69911 = true := by
  decide +kernel
def t69910 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t69910_ok : checkTreeNode 11 72 9 [4,3,6,0,1,0,2,0,0,5] [8] [] t69910 = true := by
  decide +kernel
def t69909 : CertTree := (.dual 10000 [(833,p 0x890628f2c518828c2),(834,p 0x78e628b1c318818c2)] [])
theorem t69909_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,2,8,5,6] [] [] t69909 = true := by
  decide +kernel
def t69908 : CertTree := (.conflictDup 4 7 8 10)
theorem t69908_ok : checkTreeNode 11 72 9 [4,3,0,0,1,8,2,0,5,6] [] [] t69908 = true := by
  decide +kernel
def t69907 : CertTree := (.dual 10000 [(556,p 0x2a520e4c931439882c518828c2),(555,p 0x2a520e44831439882c518828c2)] [])
theorem t69907_ok : checkTreeNode 11 72 9 [4,3,0,8,1,0,2,0,5,6] [] [] t69907 = true := by
  decide +kernel
def t69906 : CertTree := (.conflictDup 1 3 8 10)
theorem t69906_ok : checkTreeNode 11 72 9 [4,3,8,0,1,0,2,0,5,6] [] [] t69906 = true := by
  decide +kernel
def t69905 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t69905_ok : checkTreeNode 11 72 9 [4,3,0,0,1,0,2,0,5,6] [8] [] t69905 = true := by
  decide +kernel
def t38116 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38116_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,2,7,6,4] [] [] t38116 = true := by
  decide +kernel
def t38115 : CertTree := (.conflictDup 4 7 8 10)
theorem t38115_ok : checkTreeNode 11 72 8 [5,0,3,0,1,7,2,0,6,4] [] [] t38115 = true := by
  decide +kernel
def t38114 : CertTree := (.conflictDup 2 4 8 10)
theorem t38114_ok : checkTreeNode 11 72 8 [5,0,3,7,1,0,2,0,6,4] [] [] t38114 = true := by
  decide +kernel
def t38113 : CertTree := (.conflictDup 1 3 8 10)
theorem t38113_ok : checkTreeNode 11 72 8 [5,7,3,0,1,0,2,0,6,4] [] [] t38113 = true := by
  decide +kernel
def t38112 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38112_ok : checkTreeNode 11 72 8 [5,0,3,0,1,0,2,0,6,4] [7] [] t38112 = true := by
  decide +kernel
def t38111 : CertTree := (.conflictDup 0 2 8 10)
theorem t38111_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,2,0,7,4] [] [] t38111 = true := by
  decide +kernel
def t38110 : CertTree := (.conflictDup 1 3 6 8)
theorem t38110_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,2,7,0,4] [] [] t38110 = true := by
  decide +kernel
def t38109 : CertTree := (.conflictDup 1 3 5 7)
theorem t38109_ok : checkTreeNode 11 72 8 [5,6,3,0,1,7,2,0,0,4] [] [] t38109 = true := by
  decide +kernel
def t38108 : CertTree := (.conflictDup 0 2 2 5)
theorem t38108_ok : checkTreeNode 11 72 8 [5,6,3,7,1,0,2,0,0,4] [] [] t38108 = true := by
  decide +kernel
def t38107 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38107_ok : checkTreeNode 11 72 8 [5,6,3,0,1,0,2,0,0,4] [7] [] t38107 = true := by
  decide +kernel
def t38106 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38106_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,2,7,6,5] [] [] t38106 = true := by
  decide +kernel
def t38105 : CertTree := (.dual 9998 [(625,p 0x2a520e290614828f1c831a3082),(208,p 0x2a520e290614828f14830e1882),(834,p 0xa1082)] [])
theorem t38105_ok : checkTreeNode 11 72 8 [4,0,3,0,1,7,2,0,6,5] [] [] t38105 = true := by
  decide +kernel
def t38104 : CertTree := (.conflictDup 2 5 8 10)
theorem t38104_ok : checkTreeNode 11 72 8 [4,0,3,7,1,0,2,0,6,5] [] [] t38104 = true := by
  decide +kernel
def t38103 : CertTree := (.conflictDup 0 2 8 10)
theorem t38103_ok : checkTreeNode 11 72 8 [4,7,3,0,1,0,2,0,6,5] [] [] t38103 = true := by
  decide +kernel
def t38102 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38102_ok : checkTreeNode 11 72 8 [4,0,3,0,1,0,2,0,6,5] [7] [] t38102 = true := by
  decide +kernel
def t38101 : CertTree := (.branch false t69922 [(3,t69923),(5,t69924),(7,t69925)])
theorem t38101_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,2,0,7,5] [] [] t38101 = true := by
  dsimp only [t38101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69922_ok,t69923_ok,t69924_ok,t69925_ok]
  decide +kernel
def t38100 : CertTree := (.conflictDup 1 3 6 8)
theorem t38100_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,2,7,0,5] [] [] t38100 = true := by
  decide +kernel
def t38099 : CertTree := (.conflictDup 1 3 5 7)
theorem t38099_ok : checkTreeNode 11 72 8 [4,6,3,0,1,7,2,0,0,5] [] [] t38099 = true := by
  decide +kernel
def t38098 : CertTree := (.conflictDup 0 2 2 4)
theorem t38098_ok : checkTreeNode 11 72 8 [4,6,3,7,1,0,2,0,0,5] [] [] t38098 = true := by
  decide +kernel
def t38097 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38097_ok : checkTreeNode 11 72 8 [4,6,3,0,1,0,2,0,0,5] [7] [] t38097 = true := by
  decide +kernel
def t38096 : CertTree := (.advance 1 3 t69921)
theorem t38096_ok : checkTreeNode 11 72 8 [6,3,5,0,1,0,2,0,7,4] [] [] t38096 = true := by
  dsimp only [t38096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69921_ok]
  decide +kernel
def t38095 : CertTree := (.conflictDup 0 2 6 8)
theorem t38095_ok : checkTreeNode 11 72 8 [6,3,5,0,1,0,2,7,0,4] [] [] t38095 = true := by
  decide +kernel
def t38094 : CertTree := (.conflictDup 0 2 5 7)
theorem t38094_ok : checkTreeNode 11 72 8 [6,3,5,0,1,7,2,0,0,4] [] [] t38094 = true := by
  decide +kernel
def t38093 : CertTree := (.conflictDup 1 3 3 5)
theorem t38093_ok : checkTreeNode 11 72 8 [6,3,5,7,1,0,2,0,0,4] [] [] t38093 = true := by
  decide +kernel
def t38092 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38092_ok : checkTreeNode 11 72 8 [6,3,5,0,1,0,2,0,0,4] [7] [] t38092 = true := by
  decide +kernel
def t38091 : CertTree := (.dual 4 [(1,p 0x78e628b1c318818c2),(1,p 0x1618c6)] [])
theorem t38091_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,2,7,6,4] [] [] t38091 = true := by
  decide +kernel
def t38090 : CertTree := (.conflictDup 4 7 8 10)
theorem t38090_ok : checkTreeNode 11 72 8 [5,3,0,0,1,7,2,0,6,4] [] [] t38090 = true := by
  decide +kernel
def t38089 : CertTree := (.conflictDup 0 2 3 5)
theorem t38089_ok : checkTreeNode 11 72 8 [5,3,0,7,1,0,2,0,6,4] [] [] t38089 = true := by
  decide +kernel
def t38088 : CertTree := (.conflictDup 1 3 8 10)
theorem t38088_ok : checkTreeNode 11 72 8 [5,3,7,0,1,0,2,0,6,4] [] [] t38088 = true := by
  decide +kernel
def t38087 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38087_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,2,0,6,4] [7] [] t38087 = true := by
  decide +kernel
def t38086 : CertTree := (.advance 0 2 t69920)
theorem t38086_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,2,0,7,4] [] [] t38086 = true := by
  dsimp only [t38086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69920_ok]
  decide +kernel
def t38085 : CertTree := (.conflictDup 1 3 6 8)
theorem t38085_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,2,7,0,4] [] [] t38085 = true := by
  decide +kernel
def t38084 : CertTree := (.conflictDup 1 3 5 7)
theorem t38084_ok : checkTreeNode 11 72 8 [5,3,6,0,1,7,2,0,0,4] [] [] t38084 = true := by
  decide +kernel
def t38083 : CertTree := (.conflictDup 0 2 3 5)
theorem t38083_ok : checkTreeNode 11 72 8 [5,3,6,7,1,0,2,0,0,4] [] [] t38083 = true := by
  decide +kernel
def t38082 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38082_ok : checkTreeNode 11 72 8 [5,3,6,0,1,0,2,0,0,4] [7] [] t38082 = true := by
  decide +kernel
def t38081 : CertTree := (.dual 11 [(1,p 0x88e628d2c418820c2),(1,p 0x78c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t38081_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,2,7,4,6] [] [] t38081 = true := by
  decide +kernel
def t38080 : CertTree := (.conflictDup 4 7 8 10)
theorem t38080_ok : checkTreeNode 11 72 8 [5,3,0,0,1,7,2,0,4,6] [] [] t38080 = true := by
  decide +kernel
def t38079 : CertTree := (.conflictDup 0 2 3 5)
theorem t38079_ok : checkTreeNode 11 72 8 [5,3,0,7,1,0,2,0,4,6] [] [] t38079 = true := by
  decide +kernel
def t38078 : CertTree := (.conflictDup 1 3 8 10)
theorem t38078_ok : checkTreeNode 11 72 8 [5,3,7,0,1,0,2,0,4,6] [] [] t38078 = true := by
  decide +kernel
def t38077 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38077_ok : checkTreeNode 11 72 8 [5,3,0,0,1,0,2,0,4,6] [7] [] t38077 = true := by
  decide +kernel
def t38076 : CertTree := (.branch false t69915 [(2,t69916),(3,t69917),(5,t69918),(7,t69919)])
theorem t38076_ok : checkTreeNode 11 72 8 [4,3,0,0,1,0,2,0,6,5] [] [] t38076 = true := by
  dsimp only [t38076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69915_ok,t69916_ok,t69917_ok,t69918_ok,t69919_ok]
  decide +kernel
def t38075 : CertTree := (.branch false t69910 [(3,t69911),(5,t69912),(7,t69913),(8,t69914)])
theorem t38075_ok : checkTreeNode 11 72 8 [4,3,6,0,1,0,2,0,0,5] [] [] t38075 = true := by
  dsimp only [t38075, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69910_ok,t69911_ok,t69912_ok,t69913_ok,t69914_ok]
  decide +kernel
def t38074 : CertTree := (.branch false t69905 [(2,t69906),(3,t69907),(5,t69908),(7,t69909)])
theorem t38074_ok : checkTreeNode 11 72 8 [4,3,0,0,1,0,2,0,5,6] [] [] t38074 = true := by
  dsimp only [t38074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69905_ok,t69906_ok,t69907_ok,t69908_ok,t69909_ok]
  decide +kernel
def t18105 : CertTree := (.branch false t38112 [(1,t38113),(3,t38114),(5,t38115),(7,t38116)])
theorem t18105_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,2,0,6,4] [] [] t18105 = true := by
  dsimp only [t18105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38112_ok,t38113_ok,t38114_ok,t38115_ok,t38116_ok]
  decide +kernel
def t18104 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18104_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,2,6,0,4] [] [] t18104 = true := by
  decide +kernel
def t18103 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18103_ok : checkTreeNode 11 72 7 [5,0,3,0,1,6,2,0,0,4] [] [] t18103 = true := by
  decide +kernel
def t18102 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t18102_ok : checkTreeNode 11 72 7 [5,0,3,6,1,0,2,0,0,4] [] [] t18102 = true := by
  decide +kernel
def t18101 : CertTree := (.branch false t38107 [(3,t38108),(5,t38109),(7,t38110),(8,t38111)])
theorem t18101_ok : checkTreeNode 11 72 7 [5,6,3,0,1,0,2,0,0,4] [] [] t18101 = true := by
  dsimp only [t18101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38107_ok,t38108_ok,t38109_ok,t38110_ok,t38111_ok]
  decide +kernel
def t18100 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18100_ok : checkTreeNode 11 72 7 [5,0,3,0,1,0,2,0,0,4] [6] [] t18100 = true := by
  decide +kernel
def t18099 : CertTree := (.branch false t38102 [(1,t38103),(3,t38104),(5,t38105),(7,t38106)])
theorem t18099_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,2,0,6,5] [] [] t18099 = true := by
  dsimp only [t18099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38102_ok,t38103_ok,t38104_ok,t38105_ok,t38106_ok]
  decide +kernel
def t18098 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18098_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,2,6,0,5] [] [] t18098 = true := by
  decide +kernel
def t18097 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18097_ok : checkTreeNode 11 72 7 [4,0,3,0,1,6,2,0,0,5] [] [] t18097 = true := by
  decide +kernel
def t18096 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t18096_ok : checkTreeNode 11 72 7 [4,0,3,6,1,0,2,0,0,5] [] [] t18096 = true := by
  decide +kernel
def t18095 : CertTree := (.branch false t38097 [(3,t38098),(5,t38099),(7,t38100),(8,t38101)])
theorem t18095_ok : checkTreeNode 11 72 7 [4,6,3,0,1,0,2,0,0,5] [] [] t18095 = true := by
  dsimp only [t18095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38097_ok,t38098_ok,t38099_ok,t38100_ok,t38101_ok]
  decide +kernel
def t18094 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18094_ok : checkTreeNode 11 72 7 [4,0,3,0,1,0,2,0,0,5] [6] [] t18094 = true := by
  decide +kernel
def t18093 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18093_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,2,6,5,4] [] [] t18093 = true := by
  decide +kernel
def t18092 : CertTree := (.conflictDup 4 7 8 10)
theorem t18092_ok : checkTreeNode 11 72 7 [0,3,0,0,1,6,2,0,5,4] [] [] t18092 = true := by
  decide +kernel
def t18091 : CertTree := (.dual 10 [(1,p 0x54a41c890628831068a310b),(1,p 0x108403)] [])
theorem t18091_ok : checkTreeNode 11 72 7 [0,3,0,6,1,0,2,0,5,4] [] [] t18091 = true := by
  decide +kernel
def t18090 : CertTree := (.conflictDup 1 3 8 10)
theorem t18090_ok : checkTreeNode 11 72 7 [0,3,6,0,1,0,2,0,5,4] [] [] t18090 = true := by
  decide +kernel
def t18089 : CertTree := (.conflictDup 0 2 8 10)
theorem t18089_ok : checkTreeNode 11 72 7 [6,3,0,0,1,0,2,0,5,4] [] [] t18089 = true := by
  decide +kernel
def t18088 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18088_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,2,0,5,4] [6] [] t18088 = true := by
  decide +kernel
def t18087 : CertTree := (.dual 10004 [(385,p 0x54a41ca94628f1c830e410b),(384,p 0x54a41c890628b14830a4107),(385,p 0x54a41c78e628b14830a4107)] [])
theorem t18087_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,2,0,6,4] [] [] t18087 = true := by
  decide +kernel
def t18086 : CertTree := (.conflictDup 1 3 6 8)
theorem t18086_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,2,6,0,4] [] [] t18086 = true := by
  decide +kernel
def t18085 : CertTree := (.conflictDup 1 3 5 7)
theorem t18085_ok : checkTreeNode 11 72 7 [0,3,5,0,1,6,2,0,0,4] [] [] t18085 = true := by
  decide +kernel
def t18084 : CertTree := (.dual 30 [(1,p 0x55529072a418a1cc40c618b),(2,p 0x2aa9483911cc50c6209),(2,p 0x54a42078c6287),(1,p 0x29290c6305),(9,p 0x3)] [])
theorem t18084_ok : checkTreeNode 11 72 7 [0,3,5,6,1,0,2,0,0,4] [] [] t18084 = true := by
  decide +kernel
def t18083 : CertTree := (.branch false t38092 [(3,t38093),(5,t38094),(7,t38095),(8,t38096)])
theorem t18083_ok : checkTreeNode 11 72 7 [6,3,5,0,1,0,2,0,0,4] [] [] t18083 = true := by
  dsimp only [t18083, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38092_ok,t38093_ok,t38094_ok,t38095_ok,t38096_ok]
  decide +kernel
def t18082 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f18830a410b),(2,p 0x1554a41c88e628d1483084109),(2,p 0xa94840f18c50a4207),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t18082_ok : checkTreeNode 11 72 7 [0,3,5,0,1,0,2,0,0,4] [6] [] t18082 = true := by
  decide +kernel
def t18081 : CertTree := (.branch false t38087 [(2,t38088),(3,t38089),(5,t38090),(7,t38091)])
theorem t18081_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,2,0,6,4] [] [] t18081 = true := by
  dsimp only [t18081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38087_ok,t38088_ok,t38089_ok,t38090_ok,t38091_ok]
  decide +kernel
def t18080 : CertTree := (.conflictDup 0 2 6 8)
theorem t18080_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,2,6,0,4] [] [] t18080 = true := by
  decide +kernel
def t18079 : CertTree := (.conflictDup 0 2 5 7)
theorem t18079_ok : checkTreeNode 11 72 7 [5,3,0,0,1,6,2,0,0,4] [] [] t18079 = true := by
  decide +kernel
def t18078 : CertTree := (.dual 9 [(1,p 0xaaa520e44831441882c518828c2),(1,p 0x4a52)] [])
theorem t18078_ok : checkTreeNode 11 72 7 [5,3,0,6,1,0,2,0,0,4] [] [] t18078 = true := by
  decide +kernel
def t18077 : CertTree := (.branch false t38082 [(3,t38083),(5,t38084),(7,t38085),(8,t38086)])
theorem t18077_ok : checkTreeNode 11 72 7 [5,3,6,0,1,0,2,0,0,4] [] [] t18077 = true := by
  dsimp only [t18077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38082_ok,t38083_ok,t38084_ok,t38085_ok,t38086_ok]
  decide +kernel
def t18076 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t18076_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,2,0,0,4] [6] [] t18076 = true := by
  decide +kernel
def t18075 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18075_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,2,6,4,5] [] [] t18075 = true := by
  decide +kernel
def t18074 : CertTree := (.conflictDup 4 7 8 10)
theorem t18074_ok : checkTreeNode 11 72 7 [0,3,0,0,1,6,2,0,4,5] [] [] t18074 = true := by
  decide +kernel
def t18073 : CertTree := (.dual 10 [(1,p 0x54a41c890628831068a310b),(1,p 0x108403)] [])
theorem t18073_ok : checkTreeNode 11 72 7 [0,3,0,6,1,0,2,0,4,5] [] [] t18073 = true := by
  decide +kernel
def t18072 : CertTree := (.conflictDup 1 3 8 10)
theorem t18072_ok : checkTreeNode 11 72 7 [0,3,6,0,1,0,2,0,4,5] [] [] t18072 = true := by
  decide +kernel
def t18071 : CertTree := (.conflictDup 0 2 8 10)
theorem t18071_ok : checkTreeNode 11 72 7 [6,3,0,0,1,0,2,0,4,5] [] [] t18071 = true := by
  decide +kernel
def t18070 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18070_ok : checkTreeNode 11 72 7 [0,3,0,0,1,0,2,0,4,5] [6] [] t18070 = true := by
  decide +kernel
def t18069 : CertTree := (.branch false t38077 [(2,t38078),(3,t38079),(5,t38080),(7,t38081)])
theorem t18069_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,2,0,4,6] [] [] t18069 = true := by
  dsimp only [t18069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38077_ok,t38078_ok,t38079_ok,t38080_ok,t38081_ok]
  decide +kernel
def t18068 : CertTree := (.conflictDup 0 2 6 8)
theorem t18068_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,2,6,4,0] [] [] t18068 = true := by
  decide +kernel
def t18067 : CertTree := (.conflictDup 0 2 5 7)
theorem t18067_ok : checkTreeNode 11 72 7 [5,3,0,0,1,6,2,0,4,0] [] [] t18067 = true := by
  decide +kernel
def t18066 : CertTree := (.dual 9999 [(833,p 0x1529492a520e44831439882c518828c2),(278,p 0x1529492a4a0e3c731439882c518828c2),(833,p 0x2a529225081a318a),(278,p 0xa5284210),(3889,p 0x5294)] [])
theorem t18066_ok : checkTreeNode 11 72 7 [5,3,0,6,1,0,2,0,4,0] [] [] t18066 = true := by
  decide +kernel
def t18065 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906)] [])
theorem t18065_ok : checkTreeNode 11 72 7 [5,3,6,0,1,0,2,0,4,0] [] [] t18065 = true := by
  decide +kernel
def t18064 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18064_ok : checkTreeNode 11 72 7 [5,3,0,0,1,0,2,0,4,0] [6] [] t18064 = true := by
  decide +kernel
def t18063 : CertTree := (.advance 0 2 t38076)
theorem t18063_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,2,0,6,5] [] [] t18063 = true := by
  dsimp only [t18063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38076_ok]
  decide +kernel
def t18062 : CertTree := (.dual 16 [(1,p 0xa94940a49c992628f2c518828c2),(1,p 0xa94940a49c890628b2c518818c2),(2,p 0x4a52)] [])
theorem t18062_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,2,6,0,5] [] [] t18062 = true := by
  decide +kernel
def t18061 : CertTree := (.conflictDup 0 2 4 6)
theorem t18061_ok : checkTreeNode 11 72 7 [4,3,0,0,1,6,2,0,0,5] [] [] t18061 = true := by
  decide +kernel
def t18060 : CertTree := (.conflictDup 0 2 3 5)
theorem t18060_ok : checkTreeNode 11 72 7 [4,3,0,6,1,0,2,0,0,5] [] [] t18060 = true := by
  decide +kernel
def t18059 : CertTree := (.advance 0 2 t38075)
theorem t18059_ok : checkTreeNode 11 72 7 [4,3,6,0,1,0,2,0,0,5] [] [] t18059 = true := by
  dsimp only [t18059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38075_ok]
  decide +kernel
def t18058 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t18058_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,2,0,0,5] [6] [] t18058 = true := by
  decide +kernel
def t18057 : CertTree := (.advance 0 2 t38074)
theorem t18057_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,2,0,5,6] [] [] t18057 = true := by
  dsimp only [t18057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38074_ok]
  decide +kernel
def t18056 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18056_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,2,6,5,0] [] [] t18056 = true := by
  decide +kernel
def t18055 : CertTree := (.conflictDup 0 2 4 6)
theorem t18055_ok : checkTreeNode 11 72 7 [4,3,0,0,1,6,2,0,5,0] [] [] t18055 = true := by
  decide +kernel
def t18054 : CertTree := (.conflictDup 0 2 3 5)
theorem t18054_ok : checkTreeNode 11 72 7 [4,3,0,6,1,0,2,0,5,0] [] [] t18054 = true := by
  decide +kernel
def t18053 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906)] [])
theorem t18053_ok : checkTreeNode 11 72 7 [4,3,6,0,1,0,2,0,5,0] [] [] t18053 = true := by
  decide +kernel
def t18052 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18052_ok : checkTreeNode 11 72 7 [4,3,0,0,1,0,2,0,5,0] [6] [] t18052 = true := by
  decide +kernel
def t6517 : CertTree := (.dual 9998 [(476,p 0xa94839528c51e390634b),(476,p 0xa94838f1cc51629062c7),(238,p 0xa94838f1cc51629061c7),(953,p 0x1c3)] [])
theorem t6517_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,2,0,5,4] [] [] t6517 = true := by
  decide +kernel
def t6516 : CertTree := (.dual 10002 [(833,p 0x15292814939120c51a2906249),(834,p 0x1529281493911cc5162906247)] [])
theorem t6516_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,2,5,0,4] [] [] t6516 = true := by
  decide +kernel
def t6515 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e31062cb),(2,p 0xaaa520e21061a2906249),(2,p 0x54a42029081c7),(1,p 0xa4a42108145),(9,p 0x3)] [])
theorem t6515_ok : checkTreeNode 11 72 6 [0,0,3,0,1,5,2,0,0,4] [] [] t6515 = true := by
  decide +kernel
def t6514 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628731031862cb),(2,p 0xaaa520e4473143188249),(2,p 0x1529081e318a1c7),(1,p 0xa4a4318c145),(9,p 0x3)] [])
theorem t6514_ok : checkTreeNode 11 72 6 [0,0,3,5,1,0,2,0,0,4] [] [] t6514 = true := by
  decide +kernel
def t6513 : CertTree := (.dual 10002 [(345,p 0x1554a41ca94628f1c830e410b),(517,p 0x1554a41c890628b14830a4107),(345,p 0x1554941c78e628b14830a4107),(1724,p 0x129483),(3966,p 0x3)] [])
theorem t6513_ok : checkTreeNode 11 72 6 [0,5,3,0,1,0,2,0,0,4] [] [] t6513 = true := by
  decide +kernel
def t6512 : CertTree := (.branch false t18100 [(1,t18101),(3,t18102),(5,t18103),(7,t18104),(8,t18105)])
theorem t6512_ok : checkTreeNode 11 72 6 [5,0,3,0,1,0,2,0,0,4] [] [] t6512 = true := by
  dsimp only [t6512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18100_ok,t18101_ok,t18102_ok,t18103_ok,t18104_ok,t18105_ok]
  decide +kernel
def t6511 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e31062cb),(2,p 0x2aa9483911cc51a2906249),(2,p 0x2a52103c631429081c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t6511_ok : checkTreeNode 11 72 6 [0,0,3,0,1,0,2,0,0,4] [5] [] t6511 = true := by
  decide +kernel
def t6510 : CertTree := (.branch false t18094 [(1,t18095),(3,t18096),(5,t18097),(7,t18098),(8,t18099)])
theorem t6510_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,2,0,0,5] [] [] t6510 = true := by
  dsimp only [t6510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18094_ok,t18095_ok,t18096_ok,t18097_ok,t18098_ok,t18099_ok]
  decide +kernel
def t6509 : CertTree := (.dual 20 [(1,p 0x2a529254a41c992628f1c83162882),(2,p 0x2a529254941c78e628b14830e1882),(2,p 0xa5281884)] [])
theorem t6509_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,2,0,5,0] [] [] t6509 = true := by
  decide +kernel
def t6508 : CertTree := (.dual 9998 [(247,p 0x2aa94940a49c990628d1483162882),(185,p 0x2aa94940a49c990628b1483162882),(617,p 0x2aa94940a49c990628b1483122082),(247,p 0x2aa94940a49c890628b1483122082),(185,p 0x2aa94940a49c88e628b1483122082),(62,p 0x1525290e1882)] [])
theorem t6508_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,2,5,0,0] [] [] t6508 = true := by
  decide +kernel
def t6507 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290610828f1883162882),(2,p 0x15555290710830d1483122082),(2,p 0xaaa521014840e1882),(1,p 0x2a525210840a1082),(9,p 0x5294)] [])
theorem t6507_ok : checkTreeNode 11 72 6 [4,0,3,0,1,5,2,0,0,0] [] [] t6507 = true := by
  decide +kernel
def t6506 : CertTree := (.dual 30 [(1,p 0x2aaaa520e548314398818c3162882),(2,p 0x15555290722398a18c4122082),(2,p 0x2aa94840f18c50e1882),(1,p 0x2a525218c60a1082),(9,p 0x5294)] [])
theorem t6506_ok : checkTreeNode 11 72 6 [4,0,3,5,1,0,2,0,0,0] [] [] t6506 = true := by
  decide +kernel
def t6505 : CertTree := (.dual 10001 [(455,p 0x2aaaa520e4c931478e41862082902),(681,p 0x15555290722418a2c520c2904),(2273,p 0x2a4a52)] [])
theorem t6505_ok : checkTreeNode 11 72 6 [4,5,3,0,1,0,2,0,0,0] [] [] t6505 = true := by
  decide +kernel
def t6504 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f1883162882),(2,p 0x55554a41c88e628d1483122082),(2,p 0x55529081e318a14840e1882),(1,p 0x54a4a4318c10840a1082),(9,p 0x5294)] [])
theorem t6504_ok : checkTreeNode 11 72 6 [4,0,3,0,1,0,2,0,0,0] [5] [] t6504 = true := by
  decide +kernel
def t6503 : CertTree := (.branch false t18088 [(0,t18089),(2,t18090),(3,t18091),(5,t18092),(7,t18093)])
theorem t6503_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,2,0,5,4] [] [] t6503 = true := by
  dsimp only [t6503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18088_ok,t18089_ok,t18090_ok,t18091_ok,t18092_ok,t18093_ok]
  decide +kernel
def t6502 : CertTree := (.dual 10002 [(1333,p 0x15292814939120c51a58a3107),(334,p 0x15292814938d18c5163863105)] [])
theorem t6502_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,2,5,0,4] [] [] t6502 = true := by
  decide +kernel
def t6501 : CertTree := (.dual 9999 [(571,p 0x1554a41c520c29051e68c310d),(858,p 0x1529081a3863107),(285,p 0x5484203863105),(286,p 0x9908405),(2857,p 0x3)] [])
theorem t6501_ok : checkTreeNode 11 72 6 [0,3,0,0,1,5,2,0,0,4] [] [] t6501 = true := by
  decide +kernel
def t6500 : CertTree := (.dual 8 [(1,p 0x1554a41c890628731058a3109),(2,p 0x129485)] [])
theorem t6500_ok : checkTreeNode 11 72 6 [0,3,0,5,1,0,2,0,0,4] [] [] t6500 = true := by
  decide +kernel
def t6499 : CertTree := (.branch false t18082 [(0,t18083),(3,t18084),(5,t18085),(7,t18086),(8,t18087)])
theorem t6499_ok : checkTreeNode 11 72 6 [0,3,5,0,1,0,2,0,0,4] [] [] t6499 = true := by
  dsimp only [t6499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18082_ok,t18083_ok,t18084_ok,t18085_ok,t18086_ok,t18087_ok]
  decide +kernel
def t6498 : CertTree := (.branch false t18076 [(2,t18077),(3,t18078),(5,t18079),(7,t18080),(8,t18081)])
theorem t6498_ok : checkTreeNode 11 72 6 [5,3,0,0,1,0,2,0,0,4] [] [] t6498 = true := by
  dsimp only [t6498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18076_ok,t18077_ok,t18078_ok,t18079_ok,t18080_ok,t18081_ok]
  decide +kernel
def t6497 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e68a310b),(2,p 0x2aa9483911cc51a5883109),(2,p 0xa94840f18c5163863107),(1,p 0x525218c6084205),(9,p 0x3)] [])
theorem t6497_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,2,0,0,4] [5] [] t6497 = true := by
  decide +kernel
def t6496 : CertTree := (.branch false t18070 [(0,t18071),(2,t18072),(3,t18073),(5,t18074),(7,t18075)])
theorem t6496_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,2,0,4,5] [] [] t6496 = true := by
  dsimp only [t6496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18070_ok,t18071_ok,t18072_ok,t18073_ok,t18074_ok,t18075_ok]
  decide +kernel
def t6495 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6495_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,2,5,4,0] [] [] t6495 = true := by
  decide +kernel
def t6494 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c21051e68a310b),(2,p 0x1529492a520e21061a5883109),(2,p 0x2a52922908163863107),(1,p 0x152949084205),(9,p 0x14a503)] [])
theorem t6494_ok : checkTreeNode 11 72 6 [0,3,0,0,1,5,2,0,4,0] [] [] t6494 = true := by
  decide +kernel
def t6493 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t6493_ok : checkTreeNode 11 72 6 [0,3,0,5,1,0,2,0,4,0] [] [] t6493 = true := by
  decide +kernel
def t6492 : CertTree := (.dual 10002 [(156,p 0x2a529254a41ca92628f18830a410b),(469,p 0x2a529254a41ca90628f18830a410b),(156,p 0x2a529254a41c990628d14830a4109),(157,p 0x2a529254a41c88e628d1483084109),(156,p 0x2a529254a41c88e628b1483084107),(5000,p 0x14a503)] [])
theorem t6492_ok : checkTreeNode 11 72 6 [0,3,5,0,1,0,2,0,4,0] [] [] t6492 = true := by
  decide +kernel
def t6491 : CertTree := (.branch false t18064 [(2,t18065),(3,t18066),(5,t18067),(7,t18068),(9,t18069)])
theorem t6491_ok : checkTreeNode 11 72 6 [5,3,0,0,1,0,2,0,4,0] [] [] t6491 = true := by
  dsimp only [t6491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18064_ok,t18065_ok,t18066_ok,t18067_ok,t18068_ok,t18069_ok]
  decide +kernel
def t6490 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6490_ok : checkTreeNode 11 72 6 [0,3,0,0,1,0,2,0,4,0] [5] [] t6490 = true := by
  decide +kernel
def t6489 : CertTree := (.branch false t18058 [(2,t18059),(3,t18060),(5,t18061),(7,t18062),(8,t18063)])
theorem t6489_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,2,0,0,5] [] [] t6489 = true := by
  dsimp only [t6489, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18058_ok,t18059_ok,t18060_ok,t18061_ok,t18062_ok,t18063_ok]
  decide +kernel
def t6488 : CertTree := (.branch false t18052 [(2,t18053),(3,t18054),(5,t18055),(7,t18056),(9,t18057)])
theorem t6488_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,2,0,5,0] [] [] t6488 = true := by
  dsimp only [t6488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18052_ok,t18053_ok,t18054_ok,t18055_ok,t18056_ok,t18057_ok]
  decide +kernel
def t6487 : CertTree := (.conflictDup 0 2 6 8)
theorem t6487_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,2,5,0,0] [] [] t6487 = true := by
  decide +kernel
def t6486 : CertTree := (.conflictDup 0 2 5 7)
theorem t6486_ok : checkTreeNode 11 72 6 [4,3,0,0,1,5,2,0,0,0] [] [] t6486 = true := by
  decide +kernel
def t6485 : CertTree := (.dual 9999 [(667,p 0x2aaaa520e4c731439882c518820c2),(666,p 0x2aaaa520e44731439882c418820c2),(1334,p 0x2a4a52),(3333,p 0x5294)] [])
theorem t6485_ok : checkTreeNode 11 72 6 [4,3,0,5,1,0,2,0,0,0] [] [] t6485 = true := by
  decide +kernel
def t6484 : CertTree := (.dual 10001 [(455,p 0x2aaaa520e4c931478e41862082902),(681,p 0x15555290722418a2c520c2904),(2273,p 0x2a4a52)] [])
theorem t6484_ok : checkTreeNode 11 72 6 [4,3,5,0,1,0,2,0,0,0] [] [] t6484 = true := by
  decide +kernel
def t6483 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628f34518828c2),(2,p 0x55554a41c88e628d2c418820c2),(2,p 0x1554a42078c628b1c318818c2),(1,p 0xa9494863182108),(9,p 0x5294)] [])
theorem t6483_ok : checkTreeNode 11 72 6 [4,3,0,0,1,0,2,0,0,0] [5] [] t6483 = true := by
  decide +kernel
def t1836 : CertTree := (.branch false t6511 [(0,t6512),(1,t6513),(3,t6514),(5,t6515),(7,t6516),(8,t6517)])
theorem t1836_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,2,0,0,4] [] [] t1836 = true := by
  dsimp only [t1836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6511_ok,t6512_ok,t6513_ok,t6514_ok,t6515_ok,t6516_ok,t6517_ok]
  decide +kernel
def t1835 : CertTree := (.dual 10003 [(417,p 0x54a524a94839524c51e390634b),(277,p 0x54a524a9483911cc5162906247),(417,p 0x54a524a92838f1cc5162906247),(278,p 0x54a524a92838f1cc51629061c7),(833,p 0x2a52921c3),(3056,p 0x14a503)] [])
theorem t1835_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,2,0,4,0] [] [] t1835 = true := by
  decide +kernel
def t1834 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a2906249),(1000,p 0x55529281493911cc51a2906249),(334,p 0x1554a4a0524e44731429081c5),(3333,p 0x14a503)] [])
theorem t1834_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,2,4,0,0] [] [] t1834 = true := by
  decide +kernel
def t1833 : CertTree := (.dual 30 [(1,p 0x55554a41c520c21051e31062cb),(2,p 0x2aaaa520e21061a2906249),(2,p 0x1554a42029081c7),(1,p 0x54a4a42108145),(9,p 0x14a503)] [])
theorem t1833_ok : checkTreeNode 11 72 5 [0,0,3,0,1,4,2,0,0,0] [] [] t1833 = true := by
  decide +kernel
def t1832 : CertTree := (.dual 30 [(1,p 0x55554a41ca90628731031862cb),(2,p 0x2aaaa520e4473143188249),(2,p 0x55529081e318a1c7),(1,p 0x54a4a4318c145),(9,p 0x14a503)] [])
theorem t1832_ok : checkTreeNode 11 72 5 [0,0,3,4,1,0,2,0,0,0] [] [] t1832 = true := by
  decide +kernel
def t1831 : CertTree := (.dual 9999 [(714,p 0x55554a41ca90628f18830a410b),(357,p 0x55554a41c890628b14830a4107),(2143,p 0xa929485),(1072,p 0x14a503)] [])
theorem t1831_ok : checkTreeNode 11 72 5 [0,4,3,0,1,0,2,0,0,0] [] [] t1831 = true := by
  decide +kernel
def t1830 : CertTree := (.branch false t6504 [(1,t6505),(3,t6506),(5,t6507),(7,t6508),(8,t6509),(9,t6510)])
theorem t1830_ok : checkTreeNode 11 72 5 [4,0,3,0,1,0,2,0,0,0] [] [] t1830 = true := by
  dsimp only [t1830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6504_ok,t6505_ok,t6506_ok,t6507_ok,t6508_ok,t6509_ok,t6510_ok]
  decide +kernel
def t1829 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e31062cb),(2,p 0xaaaa9483911cc51a2906249),(2,p 0xaaa52103c631429081c7),(1,p 0xa9494863182108145),(9,p 0x14a503)] [])
theorem t1829_ok : checkTreeNode 11 72 5 [0,0,3,0,1,0,2,0,0,0] [4] [] t1829 = true := by
  decide +kernel
def t1828 : CertTree := (.branch false t6497 [(0,t6498),(2,t6499),(3,t6500),(5,t6501),(7,t6502),(8,t6503)])
theorem t1828_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,2,0,0,4] [] [] t1828 = true := by
  dsimp only [t1828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6497_ok,t6498_ok,t6499_ok,t6500_ok,t6501_ok,t6502_ok,t6503_ok]
  decide +kernel
def t1827 : CertTree := (.branch false t6490 [(0,t6491),(2,t6492),(3,t6493),(5,t6494),(7,t6495),(9,t6496)])
theorem t1827_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,2,0,4,0] [] [] t1827 = true := by
  dsimp only [t1827, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6490_ok,t6491_ok,t6492_ok,t6493_ok,t6494_ok,t6495_ok,t6496_ok]
  decide +kernel
def t1826 : CertTree := (.dual 10002 [(333,p 0x555292814939120c51a5883109),(1000,p 0x55529281493911cc51a5883109),(334,p 0x55529281493911cc5163863105),(3333,p 0x14a503)] [])
theorem t1826_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,2,4,0,0] [] [] t1826 = true := by
  decide +kernel
def t1825 : CertTree := (.dual 30 [(1,p 0x55554a41c520c21051e68a310b),(2,p 0x2aaaa520e21061a5883109),(2,p 0x5552908163863107),(1,p 0x152929084205),(9,p 0x14a503)] [])
theorem t1825_ok : checkTreeNode 11 72 5 [0,3,0,0,1,4,2,0,0,0] [] [] t1825 = true := by
  decide +kernel
def t1824 : CertTree := (.dual 9999 [(667,p 0x55554a41c98e628731058a3109),(666,p 0x55554a41c88e62873105883109),(1334,p 0xa929483),(3333,p 0x14a503)] [])
theorem t1824_ok : checkTreeNode 11 72 5 [0,3,0,4,1,0,2,0,0,0] [] [] t1824 = true := by
  decide +kernel
def t1823 : CertTree := (.dual 9999 [(714,p 0x55554a41ca90628f18830a410b),(357,p 0x55554a41c890628b14830a4107),(2143,p 0xa929485),(1072,p 0x14a503)] [])
theorem t1823_ok : checkTreeNode 11 72 5 [0,3,4,0,1,0,2,0,0,0] [] [] t1823 = true := by
  decide +kernel
def t1822 : CertTree := (.branch false t6483 [(2,t6484),(3,t6485),(5,t6486),(7,t6487),(8,t6488),(9,t6489)])
theorem t1822_ok : checkTreeNode 11 72 5 [4,3,0,0,1,0,2,0,0,0] [] [] t1822 = true := by
  dsimp only [t1822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6483_ok,t6484_ok,t6485_ok,t6486_ok,t6487_ok,t6488_ok,t6489_ok]
  decide +kernel
def t1821 : CertTree := (.dual 30 [(1,p 0xaaaa94839520c51e68a310b),(2,p 0xaaaa9483911cc51a5883109),(2,p 0x2aa94840f18c5163863107),(1,p 0x2a525218c6084205),(9,p 0x14a503)] [])
theorem t1821_ok : checkTreeNode 11 72 5 [0,3,0,0,1,0,2,0,0,0] [4] [] t1821 = true := by
  decide +kernel
def t353 : CertTree := (.dual 10002 [(333,p 0xaaa5250292722418a34b249),(1000,p 0xaaa5250292722398a34b249),(334,p 0xaaa5250292722398a2c71c5),(3333,p 0x14a503)] [])
theorem t353_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,2,3,0,0] [] [] t353 = true := by
  decide +kernel
def t352 : CertTree := (.dual 30 [(1,p 0xaaaa94838a418420a3cd2cb),(2,p 0x55554a41c420c34b249),(2,p 0xaaa52102c71c7),(1,p 0x54a4a42108145),(9,p 0x14a503)] [])
theorem t352_ok : checkTreeNode 11 72 4 [0,0,0,0,1,3,2,0,0,0] [] [] t352 = true := by
  decide +kernel
def t351 : CertTree := (.dual 50 [(2,p 0xaaaa94839524c512620d34b),(1,p 0xaaaa9483911cc50e620d2cb),(2,p 0xaaaa94838f1cc50e620b2cb),(3,p 0xaaa4210143),(2,p 0xaa64210143),(3,p 0x2a4a52143),(17,p 0x14a503)] [])
theorem t351_ok : checkTreeNode 11 72 4 [0,0,0,3,1,0,2,0,0,0] [] [] t351 = true := by
  decide +kernel
def t350 : CertTree := (.branch false t1829 [(0,t1830),(1,t1831),(3,t1832),(5,t1833),(7,t1834),(8,t1835),(9,t1836)])
theorem t350_ok : checkTreeNode 11 72 4 [0,0,3,0,1,0,2,0,0,0] [] [] t350 = true := by
  dsimp only [t350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1829_ok,t1830_ok,t1831_ok,t1832_ok,t1833_ok,t1834_ok,t1835_ok,t1836_ok]
  decide +kernel
def t349 : CertTree := (.branch false t1821 [(0,t1822),(2,t1823),(3,t1824),(5,t1825),(7,t1826),(8,t1827),(9,t1828)])
theorem t349_ok : checkTreeNode 11 72 4 [0,3,0,0,1,0,2,0,0,0] [] [] t349 = true := by
  dsimp only [t349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1821_ok,t1822_ok,t1823_ok,t1824_ok,t1825_ok,t1826_ok,t1827_ok,t1828_ok]
  decide +kernel
end Pure11L72
