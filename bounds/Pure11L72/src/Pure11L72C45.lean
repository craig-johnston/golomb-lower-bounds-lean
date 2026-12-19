import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228383 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t228383_ok : checkTreeNode 11 72 16 [4,5,7,0,1,10,3,15,2,6] [] [] t228383 = true := by
  decide +kernel
def t228382 : CertTree := (.conflictDup 0 3 3 5)
theorem t228382_ok : checkTreeNode 11 72 16 [4,5,7,15,1,10,3,0,2,6] [] [] t228382 = true := by
  decide +kernel
def t228381 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t228381_ok : checkTreeNode 11 72 16 [4,5,7,0,1,10,3,0,2,6] [15] [] t228381 = true := by
  decide +kernel
def t225569 : CertTree := (.branch false t228381 [(3,t228382),(7,t228383)])
theorem t225569_ok : checkTreeNode 11 72 15 [4,5,7,0,1,10,3,0,2,6] [] [] t225569 = true := by
  dsimp only [t225569, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228381_ok,t228382_ok,t228383_ok]
  decide +kernel
def t219824 : CertTree := (.conflictDup 3 6 7 10)
theorem t219824_ok : checkTreeNode 11 72 14 [4,6,0,8,1,11,3,13,2,5] [] [] t219824 = true := by
  decide +kernel
def t219823 : CertTree := (.conflictDup 0 3 3 7)
theorem t219823_ok : checkTreeNode 11 72 14 [4,6,13,8,1,11,3,0,2,5] [] [] t219823 = true := by
  decide +kernel
def t219822 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t219822_ok : checkTreeNode 11 72 14 [4,6,0,8,1,11,3,0,2,5] [13] [] t219822 = true := by
  decide +kernel
def t219821 : CertTree := (.advance 4 7 t225569)
theorem t219821_ok : checkTreeNode 11 72 14 [4,5,7,0,1,10,3,0,2,6] [] [] t219821 = true := by
  dsimp only [t219821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225569_ok]
  decide +kernel
def t206816 : CertTree := (.conflictDup 4 6 7 9)
theorem t206816_ok : checkTreeNode 11 72 13 [4,6,0,8,1,12,3,11,2,5] [] [] t206816 = true := by
  decide +kernel
def t206815 : CertTree := (.conflictDup 1 3 7 10)
theorem t206815_ok : checkTreeNode 11 72 13 [4,6,12,8,1,0,3,11,2,5] [] [] t206815 = true := by
  decide +kernel
def t206814 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t206814_ok : checkTreeNode 11 72 13 [4,6,0,8,1,0,3,11,2,5] [12] [] t206814 = true := by
  decide +kernel
def t206813 : CertTree := (.branch false t219822 [(2,t219823),(7,t219824)])
theorem t206813_ok : checkTreeNode 11 72 13 [4,6,0,8,1,11,3,0,2,5] [] [] t206813 = true := by
  dsimp only [t206813, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219822_ok,t219823_ok,t219824_ok]
  decide +kernel
def t206812 : CertTree := (.advance 5 7 t219821)
theorem t206812_ok : checkTreeNode 11 72 13 [4,5,7,0,1,10,3,0,2,6] [] [] t206812 = true := by
  dsimp only [t206812, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219821_ok]
  decide +kernel
def t182210 : CertTree := (.branch false t206814 [(2,t206815),(5,t206816)])
theorem t182210_ok : checkTreeNode 11 72 12 [4,6,0,8,1,0,3,11,2,5] [] [] t182210 = true := by
  dsimp only [t182210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206814_ok,t206815_ok,t206816_ok]
  decide +kernel
def t182209 : CertTree := (.advance 4 6 t206813)
theorem t182209_ok : checkTreeNode 11 72 12 [4,6,0,8,1,11,3,0,2,5] [] [] t182209 = true := by
  dsimp only [t182209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206813_ok]
  decide +kernel
def t182208 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t182208_ok : checkTreeNode 11 72 12 [4,6,11,8,1,0,3,0,2,5] [] [] t182208 = true := by
  decide +kernel
def t182207 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t182207_ok : checkTreeNode 11 72 12 [4,6,0,8,1,0,3,0,2,5] [11] [] t182207 = true := by
  decide +kernel
def t182206 : CertTree := (.advance 1 3 t206812)
theorem t182206_ok : checkTreeNode 11 72 12 [4,5,7,0,1,10,3,0,2,6] [] [] t182206 = true := by
  dsimp only [t182206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206812_ok]
  decide +kernel
def t149069 : CertTree := (.conflictDup 0 2 7 9)
theorem t149069_ok : checkTreeNode 11 72 11 [5,7,0,8,1,0,3,10,2,4] [] [] t149069 = true := by
  decide +kernel
def t149068 : CertTree := (.dual 5003 [(278,p 0x15290714830a4144a083c618830c2),(1111,p 0x842018c6)] [])
theorem t149068_ok : checkTreeNode 11 72 11 [5,7,0,8,1,10,3,0,2,4] [] [] t149068 = true := by
  decide +kernel
def t149067 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t149067_ok : checkTreeNode 11 72 11 [5,7,10,8,1,0,3,0,2,4] [] [] t149067 = true := by
  decide +kernel
def t149066 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t149066_ok : checkTreeNode 11 72 11 [5,7,0,8,1,0,3,0,2,4] [10] [] t149066 = true := by
  decide +kernel
def t149065 : CertTree := (.dual 10 [(2,p 0x1e398a2c520c2104),(1,p 0x1a318a)] [])
theorem t149065_ok : checkTreeNode 11 72 11 [5,4,7,0,1,0,3,10,2,6] [] [] t149065 = true := by
  decide +kernel
def t149064 : CertTree := (.conflictDup 1 3 4 6)
theorem t149064_ok : checkTreeNode 11 72 11 [5,4,7,0,1,10,3,0,2,6] [] [] t149064 = true := by
  decide +kernel
def t149063 : CertTree := (.conflictDup 1 3 3 5)
theorem t149063_ok : checkTreeNode 11 72 11 [5,4,7,10,1,0,3,0,2,6] [] [] t149063 = true := by
  decide +kernel
def t149062 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149062_ok : checkTreeNode 11 72 11 [5,4,7,0,1,0,3,0,2,6] [10] [] t149062 = true := by
  decide +kernel
def t149061 : CertTree := (.branch false t182207 [(2,t182208),(5,t182209),(7,t182210)])
theorem t149061_ok : checkTreeNode 11 72 11 [4,6,0,8,1,0,3,0,2,5] [] [] t149061 = true := by
  dsimp only [t149061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182207_ok,t182208_ok,t182209_ok,t182210_ok]
  decide +kernel
def t149060 : CertTree := (.conflictDup 1 3 7 9)
theorem t149060_ok : checkTreeNode 11 72 11 [4,5,7,0,1,0,3,10,2,6] [] [] t149060 = true := by
  decide +kernel
def t149059 : CertTree := (.advance 4 6 t182206)
theorem t149059_ok : checkTreeNode 11 72 11 [4,5,7,0,1,10,3,0,2,6] [] [] t149059 = true := by
  dsimp only [t149059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182206_ok]
  decide +kernel
def t149058 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t149058_ok : checkTreeNode 11 72 11 [4,5,7,10,1,0,3,0,2,6] [] [] t149058 = true := by
  decide +kernel
def t149057 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t149057_ok : checkTreeNode 11 72 11 [4,5,7,0,1,0,3,0,2,6] [10] [] t149057 = true := by
  decide +kernel
def t109894 : CertTree := (.conflictDup 0 2 6 8)
theorem t109894_ok : checkTreeNode 11 72 10 [7,5,8,0,1,0,3,9,2,4] [] [] t109894 = true := by
  decide +kernel
def t109893 : CertTree := (.conflictDup 0 2 5 7)
theorem t109893_ok : checkTreeNode 11 72 10 [7,5,8,0,1,9,3,0,2,4] [] [] t109893 = true := by
  decide +kernel
def t109892 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109892_ok : checkTreeNode 11 72 10 [7,5,8,9,1,0,3,0,2,4] [] [] t109892 = true := by
  decide +kernel
def t109891 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109891_ok : checkTreeNode 11 72 10 [7,5,8,0,1,0,3,0,2,4] [9] [] t109891 = true := by
  decide +kernel
def t109890 : CertTree := (.conflictDup 1 3 7 10)
theorem t109890_ok : checkTreeNode 11 72 10 [5,8,7,0,1,0,3,9,2,4] [] [] t109890 = true := by
  decide +kernel
def t109889 : CertTree := (.conflictDup 0 2 4 7)
theorem t109889_ok : checkTreeNode 11 72 10 [5,8,7,0,1,9,3,0,2,4] [] [] t109889 = true := by
  decide +kernel
def t109888 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109888_ok : checkTreeNode 11 72 10 [5,8,7,9,1,0,3,0,2,4] [] [] t109888 = true := by
  decide +kernel
def t109887 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109887_ok : checkTreeNode 11 72 10 [5,8,7,0,1,0,3,0,2,4] [9] [] t109887 = true := by
  decide +kernel
def t109886 : CertTree := (.branch false t149066 [(2,t149067),(5,t149068),(7,t149069)])
theorem t109886_ok : checkTreeNode 11 72 10 [5,7,0,8,1,0,3,0,2,4] [] [] t109886 = true := by
  dsimp only [t109886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149066_ok,t149067_ok,t149068_ok,t149069_ok]
  decide +kernel
def t109885 : CertTree := (.conflictDup 1 3 7 10)
theorem t109885_ok : checkTreeNode 11 72 10 [5,7,8,0,1,0,3,9,2,4] [] [] t109885 = true := by
  decide +kernel
def t109884 : CertTree := (.conflictDup 0 2 5 7)
theorem t109884_ok : checkTreeNode 11 72 10 [5,7,8,0,1,9,3,0,2,4] [] [] t109884 = true := by
  decide +kernel
def t109883 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109883_ok : checkTreeNode 11 72 10 [5,7,8,9,1,0,3,0,2,4] [] [] t109883 = true := by
  decide +kernel
def t109882 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109882_ok : checkTreeNode 11 72 10 [5,7,8,0,1,0,3,0,2,4] [9] [] t109882 = true := by
  decide +kernel
def t109881 : CertTree := (.conflictDup 1 3 6 8)
theorem t109881_ok : checkTreeNode 11 72 10 [6,4,8,0,1,0,3,9,2,5] [] [] t109881 = true := by
  decide +kernel
def t109880 : CertTree := (.conflictDup 1 3 5 7)
theorem t109880_ok : checkTreeNode 11 72 10 [6,4,8,0,1,9,3,0,2,5] [] [] t109880 = true := by
  decide +kernel
def t109879 : CertTree := (.conflictDup 0 2 3 5)
theorem t109879_ok : checkTreeNode 11 72 10 [6,4,8,9,1,0,3,0,2,5] [] [] t109879 = true := by
  decide +kernel
def t109878 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109878_ok : checkTreeNode 11 72 10 [6,4,8,0,1,0,3,0,2,5] [9] [] t109878 = true := by
  decide +kernel
def t109877 : CertTree := (.branch false t149062 [(3,t149063),(5,t149064),(7,t149065)])
theorem t109877_ok : checkTreeNode 11 72 10 [5,4,7,0,1,0,3,0,2,6] [] [] t109877 = true := by
  dsimp only [t109877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149062_ok,t149063_ok,t149064_ok,t149065_ok]
  decide +kernel
def t109876 : CertTree := (.conflictDup 1 3 6 9)
theorem t109876_ok : checkTreeNode 11 72 10 [4,8,6,0,1,0,3,9,2,5] [] [] t109876 = true := by
  decide +kernel
def t109875 : CertTree := (.conflictDup 0 2 5 7)
theorem t109875_ok : checkTreeNode 11 72 10 [4,8,6,0,1,9,3,0,2,5] [] [] t109875 = true := by
  decide +kernel
def t109874 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109874_ok : checkTreeNode 11 72 10 [4,8,6,9,1,0,3,0,2,5] [] [] t109874 = true := by
  decide +kernel
def t109873 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109873_ok : checkTreeNode 11 72 10 [4,8,6,0,1,0,3,0,2,5] [9] [] t109873 = true := by
  decide +kernel
def t109872 : CertTree := (.advance 0 2 t149061)
theorem t109872_ok : checkTreeNode 11 72 10 [4,6,0,8,1,0,3,0,2,5] [] [] t109872 = true := by
  dsimp only [t109872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149061_ok]
  decide +kernel
def t109871 : CertTree := (.conflictDup 1 3 6 9)
theorem t109871_ok : checkTreeNode 11 72 10 [4,6,8,0,1,0,3,9,2,5] [] [] t109871 = true := by
  decide +kernel
def t109870 : CertTree := (.conflictDup 0 2 4 6)
theorem t109870_ok : checkTreeNode 11 72 10 [4,6,8,0,1,9,3,0,2,5] [] [] t109870 = true := by
  decide +kernel
def t109869 : CertTree := (.conflictDup 0 2 3 5)
theorem t109869_ok : checkTreeNode 11 72 10 [4,6,8,9,1,0,3,0,2,5] [] [] t109869 = true := by
  decide +kernel
def t109868 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109868_ok : checkTreeNode 11 72 10 [4,6,8,0,1,0,3,0,2,5] [9] [] t109868 = true := by
  decide +kernel
def t109867 : CertTree := (.conflictDup 0 2 7 9)
theorem t109867_ok : checkTreeNode 11 72 10 [4,7,5,0,1,0,3,9,2,6] [] [] t109867 = true := by
  decide +kernel
def t109866 : CertTree := (.conflictDup 1 3 5 7)
theorem t109866_ok : checkTreeNode 11 72 10 [4,7,5,0,1,9,3,0,2,6] [] [] t109866 = true := by
  decide +kernel
def t109865 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109865_ok : checkTreeNode 11 72 10 [4,7,5,9,1,0,3,0,2,6] [] [] t109865 = true := by
  decide +kernel
def t109864 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109864_ok : checkTreeNode 11 72 10 [4,7,5,0,1,0,3,0,2,6] [9] [] t109864 = true := by
  decide +kernel
def t109863 : CertTree := (.branch false t149057 [(3,t149058),(5,t149059),(7,t149060)])
theorem t109863_ok : checkTreeNode 11 72 10 [4,5,7,0,1,0,3,0,2,6] [] [] t109863 = true := by
  dsimp only [t109863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t149057_ok,t149058_ok,t149059_ok,t149060_ok]
  decide +kernel
def t70297 : CertTree := (.dual 10002 [(1667,p 0x890628b2c318818c2),(1666,p 0x1618c6)] [])
theorem t70297_ok : checkTreeNode 11 72 9 [7,5,0,0,1,0,3,8,2,4] [] [] t70297 = true := by
  decide +kernel
def t70296 : CertTree := (.conflictDup 0 2 4 7)
theorem t70296_ok : checkTreeNode 11 72 9 [7,5,0,0,1,8,3,0,2,4] [] [] t70296 = true := by
  decide +kernel
def t70295 : CertTree := (.dual 10003 [(714,p 0x2a520e44831439882c518818c2),(715,p 0x2a520e3c731439882c518818c2)] [])
theorem t70295_ok : checkTreeNode 11 72 9 [7,5,0,8,1,0,3,0,2,4] [] [] t70295 = true := by
  decide +kernel
def t70294 : CertTree := (.branch false t109891 [(3,t109892),(5,t109893),(7,t109894)])
theorem t70294_ok : checkTreeNode 11 72 9 [7,5,8,0,1,0,3,0,2,4] [] [] t70294 = true := by
  dsimp only [t70294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109891_ok,t109892_ok,t109893_ok,t109894_ok]
  decide +kernel
def t70293 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70293_ok : checkTreeNode 11 72 9 [7,5,0,0,1,0,3,0,2,4] [8] [] t70293 = true := by
  decide +kernel
def t70292 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70292_ok : checkTreeNode 11 72 9 [5,0,7,0,1,0,3,8,2,4] [] [] t70292 = true := by
  decide +kernel
def t70291 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70291_ok : checkTreeNode 11 72 9 [5,0,7,0,1,8,3,0,2,4] [] [] t70291 = true := by
  decide +kernel
def t70290 : CertTree := (.dual 10004 [(455,p 0x2a520e4c9314398818c3162882),(681,p 0x1529071e398a1cc4162882),(228,p 0xa94838f1cc50e1882)] [])
theorem t70290_ok : checkTreeNode 11 72 9 [5,0,7,8,1,0,3,0,2,4] [] [] t70290 = true := by
  decide +kernel
def t70289 : CertTree := (.branch false t109887 [(3,t109888),(5,t109889),(7,t109890)])
theorem t70289_ok : checkTreeNode 11 72 9 [5,8,7,0,1,0,3,0,2,4] [] [] t70289 = true := by
  dsimp only [t70289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109887_ok,t109888_ok,t109889_ok,t109890_ok]
  decide +kernel
def t70288 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70288_ok : checkTreeNode 11 72 9 [5,0,7,0,1,0,3,0,2,4] [8] [] t70288 = true := by
  decide +kernel
def t70287 : CertTree := (.dual 10002 [(1667,p 0x890628b2c318818c2),(1666,p 0x1618c6)] [])
theorem t70287_ok : checkTreeNode 11 72 9 [5,7,0,0,1,0,3,8,2,4] [] [] t70287 = true := by
  decide +kernel
def t70286 : CertTree := (.conflictDup 0 2 4 7)
theorem t70286_ok : checkTreeNode 11 72 9 [5,7,0,0,1,8,3,0,2,4] [] [] t70286 = true := by
  decide +kernel
def t70285 : CertTree := (.advance 3 5 t109886)
theorem t70285_ok : checkTreeNode 11 72 9 [5,7,0,8,1,0,3,0,2,4] [] [] t70285 = true := by
  dsimp only [t70285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109886_ok]
  decide +kernel
def t70284 : CertTree := (.branch false t109882 [(3,t109883),(5,t109884),(7,t109885)])
theorem t70284_ok : checkTreeNode 11 72 9 [5,7,8,0,1,0,3,0,2,4] [] [] t70284 = true := by
  dsimp only [t70284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109882_ok,t109883_ok,t109884_ok,t109885_ok]
  decide +kernel
def t70283 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70283_ok : checkTreeNode 11 72 9 [5,7,0,0,1,0,3,0,2,4] [8] [] t70283 = true := by
  decide +kernel
def t70282 : CertTree := (.conflictDup 0 2 7 9)
theorem t70282_ok : checkTreeNode 11 72 9 [6,4,0,0,1,0,3,8,2,5] [] [] t70282 = true := by
  decide +kernel
def t70281 : CertTree := (.dual 9997 [(833,p 0x2a520e290614828f3c518828c2),(834,p 0x18c6)] [])
theorem t70281_ok : checkTreeNode 11 72 9 [6,4,0,0,1,8,3,0,2,5] [] [] t70281 = true := by
  decide +kernel
def t70280 : CertTree := (.dual 10003 [(714,p 0x2a520e44831439882c518818c2),(715,p 0x2a520e3c731439882c518818c2)] [])
theorem t70280_ok : checkTreeNode 11 72 9 [6,4,0,8,1,0,3,0,2,5] [] [] t70280 = true := by
  decide +kernel
def t70279 : CertTree := (.branch false t109878 [(3,t109879),(5,t109880),(7,t109881)])
theorem t70279_ok : checkTreeNode 11 72 9 [6,4,8,0,1,0,3,0,2,5] [] [] t70279 = true := by
  dsimp only [t70279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109878_ok,t109879_ok,t109880_ok,t109881_ok]
  decide +kernel
def t70278 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70278_ok : checkTreeNode 11 72 9 [6,4,0,0,1,0,3,0,2,5] [8] [] t70278 = true := by
  decide +kernel
def t70277 : CertTree := (.advance 0 2 t109877)
theorem t70277_ok : checkTreeNode 11 72 9 [5,4,7,0,1,0,3,0,2,6] [] [] t70277 = true := by
  dsimp only [t70277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109877_ok]
  decide +kernel
def t70276 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t70276_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,3,8,2,5] [] [] t70276 = true := by
  decide +kernel
def t70275 : CertTree := (.dual 9998 [(833,p 0x2a520e290614828f1c83162882),(3334,p 0x1084)] [])
theorem t70275_ok : checkTreeNode 11 72 9 [4,0,6,0,1,8,3,0,2,5] [] [] t70275 = true := by
  decide +kernel
def t70274 : CertTree := (.dual 10004 [(455,p 0x2a520e4c9314398818c3162882),(681,p 0x1529071e398a1cc4162882),(228,p 0xa94838f1cc50e1882)] [])
theorem t70274_ok : checkTreeNode 11 72 9 [4,0,6,8,1,0,3,0,2,5] [] [] t70274 = true := by
  decide +kernel
def t70273 : CertTree := (.branch false t109873 [(3,t109874),(5,t109875),(7,t109876)])
theorem t70273_ok : checkTreeNode 11 72 9 [4,8,6,0,1,0,3,0,2,5] [] [] t70273 = true := by
  dsimp only [t70273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109873_ok,t109874_ok,t109875_ok,t109876_ok]
  decide +kernel
def t70272 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t70272_ok : checkTreeNode 11 72 9 [4,0,6,0,1,0,3,0,2,5] [8] [] t70272 = true := by
  decide +kernel
def t70271 : CertTree := (.conflictDup 0 2 7 9)
theorem t70271_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,3,8,2,5] [] [] t70271 = true := by
  decide +kernel
def t70270 : CertTree := (.dual 9997 [(833,p 0x2a520e290614828f3c518828c2),(834,p 0x18c6)] [])
theorem t70270_ok : checkTreeNode 11 72 9 [4,6,0,0,1,8,3,0,2,5] [] [] t70270 = true := by
  decide +kernel
def t70269 : CertTree := (.advance 3 5 t109872)
theorem t70269_ok : checkTreeNode 11 72 9 [4,6,0,8,1,0,3,0,2,5] [] [] t70269 = true := by
  dsimp only [t70269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109872_ok]
  decide +kernel
def t70268 : CertTree := (.branch false t109868 [(3,t109869),(5,t109870),(7,t109871)])
theorem t70268_ok : checkTreeNode 11 72 9 [4,6,8,0,1,0,3,0,2,5] [] [] t70268 = true := by
  dsimp only [t70268, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109868_ok,t109869_ok,t109870_ok,t109871_ok]
  decide +kernel
def t70267 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t70267_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,3,0,2,5] [8] [] t70267 = true := by
  decide +kernel
def t70266 : CertTree := (.branch false t109864 [(3,t109865),(5,t109866),(7,t109867)])
theorem t70266_ok : checkTreeNode 11 72 9 [4,7,5,0,1,0,3,0,2,6] [] [] t70266 = true := by
  dsimp only [t70266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109864_ok,t109865_ok,t109866_ok,t109867_ok]
  decide +kernel
def t70265 : CertTree := (.advance 0 2 t109863)
theorem t70265_ok : checkTreeNode 11 72 9 [4,5,7,0,1,0,3,0,2,6] [] [] t70265 = true := by
  dsimp only [t70265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109863_ok]
  decide +kernel
def t38519 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t38519_ok : checkTreeNode 11 72 8 [0,5,0,0,1,0,3,7,2,4] [] [] t38519 = true := by
  decide +kernel
def t38518 : CertTree := (.dual 9999 [(571,p 0x54a41c520c29051e68c310d),(858,p 0x29081a3863107),(285,p 0x84203863105),(286,p 0x108405),(2857,p 0x3)] [])
theorem t38518_ok : checkTreeNode 11 72 8 [0,5,0,0,1,7,3,0,2,4] [] [] t38518 = true := by
  decide +kernel
def t38517 : CertTree := (.dual 9999 [(667,p 0x54a41c98e628731058a3109),(666,p 0x54a41c88e62873105883109),(4667,p 0x3)] [])
theorem t38517_ok : checkTreeNode 11 72 8 [0,5,0,7,1,0,3,0,2,4] [] [] t38517 = true := by
  decide +kernel
def t38516 : CertTree := (.dual 10003 [(417,p 0x54a41ca94628f1c830c410b),(416,p 0x54a41c78e628d14830a4107),(417,p 0x2a520e3c731458a4187),(5417,p 0x3)] [])
theorem t38516_ok : checkTreeNode 11 72 8 [0,5,7,0,1,0,3,0,2,4] [] [] t38516 = true := by
  decide +kernel
def t38515 : CertTree := (.branch false t70293 [(2,t70294),(3,t70295),(5,t70296),(7,t70297)])
theorem t38515_ok : checkTreeNode 11 72 8 [7,5,0,0,1,0,3,0,2,4] [] [] t38515 = true := by
  dsimp only [t38515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70293_ok,t70294_ok,t70295_ok,t70296_ok,t70297_ok]
  decide +kernel
def t38514 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t38514_ok : checkTreeNode 11 72 8 [0,5,0,0,1,0,3,0,2,4] [7] [] t38514 = true := by
  decide +kernel
def t38513 : CertTree := (.dual 10001 [(741,p 0xf1cc51658e1882),(1111,p 0xf1cc51658e1082),(741,p 0xf18c51638e1082),(370,p 0x18c61638a1082),(370,p 0x10840a1082)] [])
theorem t38513_ok : checkTreeNode 11 72 8 [5,0,0,0,1,0,3,7,2,4] [] [] t38513 = true := by
  decide +kernel
def t38512 : CertTree := (.dual 9999 [(625,p 0x54a41c520c29051e79a3082),(208,p 0x54a41c520c29051e58e1882),(834,p 0x38a1082)] [])
theorem t38512_ok : checkTreeNode 11 72 8 [5,0,0,0,1,7,3,0,2,4] [] [] t38512 = true := by
  decide +kernel
def t38511 : CertTree := (.dual 80 [(2,p 0x54a41ca9462883106962882),(8,p 0x54a41c78e62873105961882),(1,p 0x2a520e3c731458e1082),(13,p 0x1084)] [])
theorem t38511_ok : checkTreeNode 11 72 8 [5,0,0,7,1,0,3,0,2,4] [] [] t38511 = true := by
  decide +kernel
def t38510 : CertTree := (.branch false t70288 [(1,t70289),(3,t70290),(5,t70291),(7,t70292)])
theorem t38510_ok : checkTreeNode 11 72 8 [5,0,7,0,1,0,3,0,2,4] [] [] t38510 = true := by
  dsimp only [t38510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70288_ok,t70289_ok,t70290_ok,t70291_ok,t70292_ok]
  decide +kernel
def t38509 : CertTree := (.branch false t70283 [(2,t70284),(3,t70285),(5,t70286),(7,t70287)])
theorem t38509_ok : checkTreeNode 11 72 8 [5,7,0,0,1,0,3,0,2,4] [] [] t38509 = true := by
  dsimp only [t38509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70283_ok,t70284_ok,t70285_ok,t70286_ok,t70287_ok]
  decide +kernel
def t38508 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t38508_ok : checkTreeNode 11 72 8 [5,0,0,0,1,0,3,0,2,4] [7] [] t38508 = true := by
  decide +kernel
def t38507 : CertTree := (.branch false t70278 [(2,t70279),(3,t70280),(5,t70281),(7,t70282)])
theorem t38507_ok : checkTreeNode 11 72 8 [6,4,0,0,1,0,3,0,2,5] [] [] t38507 = true := by
  dsimp only [t38507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70278_ok,t70279_ok,t70280_ok,t70281_ok,t70282_ok]
  decide +kernel
def t38506 : CertTree := (.conflictDup 0 2 7 9)
theorem t38506_ok : checkTreeNode 11 72 8 [5,4,0,0,1,0,3,7,2,6] [] [] t38506 = true := by
  decide +kernel
def t38505 : CertTree := (.conflictDup 4 6 8 10)
theorem t38505_ok : checkTreeNode 11 72 8 [5,4,0,0,1,7,3,0,2,6] [] [] t38505 = true := by
  decide +kernel
def t38504 : CertTree := (.conflictDup 3 5 8 10)
theorem t38504_ok : checkTreeNode 11 72 8 [5,4,0,7,1,0,3,0,2,6] [] [] t38504 = true := by
  decide +kernel
def t38503 : CertTree := (.advance 8 10 t70277)
theorem t38503_ok : checkTreeNode 11 72 8 [5,4,7,0,1,0,3,0,2,6] [] [] t38503 = true := by
  dsimp only [t38503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70277_ok]
  decide +kernel
def t38502 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38502_ok : checkTreeNode 11 72 8 [5,4,0,0,1,0,3,0,2,6] [7] [] t38502 = true := by
  decide +kernel
def t38501 : CertTree := (.branch false t70272 [(1,t70273),(3,t70274),(5,t70275),(7,t70276)])
theorem t38501_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,3,0,2,5] [] [] t38501 = true := by
  dsimp only [t38501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70272_ok,t70273_ok,t70274_ok,t70275_ok,t70276_ok]
  decide +kernel
def t38500 : CertTree := (.branch false t70267 [(2,t70268),(3,t70269),(5,t70270),(7,t70271)])
theorem t38500_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,3,0,2,5] [] [] t38500 = true := by
  dsimp only [t38500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70267_ok,t70268_ok,t70269_ok,t70270_ok,t70271_ok]
  decide +kernel
def t38499 : CertTree := (.dual 10001 [(741,p 0x78e628b14830e1882),(1111,p 0x78e628b14830e1082),(741,p 0x1e318a14840e1082),(370,p 0x318c14840a1082),(370,p 0x10840a1082)] [])
theorem t38499_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,3,7,2,6] [] [] t38499 = true := by
  decide +kernel
def t38498 : CertTree := (.conflictDup 4 6 8 10)
theorem t38498_ok : checkTreeNode 11 72 8 [4,0,5,0,1,7,3,0,2,6] [] [] t38498 = true := by
  decide +kernel
def t38497 : CertTree := (.conflictDup 3 5 8 10)
theorem t38497_ok : checkTreeNode 11 72 8 [4,0,5,7,1,0,3,0,2,6] [] [] t38497 = true := by
  decide +kernel
def t38496 : CertTree := (.advance 8 10 t70266)
theorem t38496_ok : checkTreeNode 11 72 8 [4,7,5,0,1,0,3,0,2,6] [] [] t38496 = true := by
  dsimp only [t38496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70266_ok]
  decide +kernel
def t38495 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38495_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,3,0,2,6] [7] [] t38495 = true := by
  decide +kernel
def t38494 : CertTree := (.conflictDup 0 2 7 9)
theorem t38494_ok : checkTreeNode 11 72 8 [4,5,0,0,1,0,3,7,2,6] [] [] t38494 = true := by
  decide +kernel
def t38493 : CertTree := (.conflictDup 4 6 8 10)
theorem t38493_ok : checkTreeNode 11 72 8 [4,5,0,0,1,7,3,0,2,6] [] [] t38493 = true := by
  decide +kernel
def t38492 : CertTree := (.conflictDup 3 5 8 10)
theorem t38492_ok : checkTreeNode 11 72 8 [4,5,0,7,1,0,3,0,2,6] [] [] t38492 = true := by
  decide +kernel
def t38491 : CertTree := (.advance 8 10 t70265)
theorem t38491_ok : checkTreeNode 11 72 8 [4,5,7,0,1,0,3,0,2,6] [] [] t38491 = true := by
  dsimp only [t38491, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t70265_ok]
  decide +kernel
def t38490 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38490_ok : checkTreeNode 11 72 8 [4,5,0,0,1,0,3,0,2,6] [7] [] t38490 = true := by
  decide +kernel
def t38489 : CertTree := (.conflictDup 0 2 8 10)
theorem t38489_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,3,0,2,7] [] [] t38489 = true := by
  decide +kernel
def t38488 : CertTree := (.conflictDup 0 2 7 9)
theorem t38488_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,3,7,2,0] [] [] t38488 = true := by
  decide +kernel
def t38487 : CertTree := (.conflictDup 1 3 4 7)
theorem t38487_ok : checkTreeNode 11 72 8 [4,5,6,0,1,7,3,0,2,0] [] [] t38487 = true := by
  decide +kernel
def t38486 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t38486_ok : checkTreeNode 11 72 8 [4,5,6,7,1,0,3,0,2,0] [] [] t38486 = true := by
  decide +kernel
def t38485 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t38485_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,3,0,2,0] [7] [] t38485 = true := by
  decide +kernel
def t18480 : CertTree := (.branch false t38514 [(0,t38515),(2,t38516),(3,t38517),(5,t38518),(7,t38519)])
theorem t18480_ok : checkTreeNode 11 72 7 [0,5,0,0,1,0,3,0,2,4] [] [] t18480 = true := by
  dsimp only [t18480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38514_ok,t38515_ok,t38516_ok,t38517_ok,t38518_ok,t38519_ok]
  decide +kernel
def t18479 : CertTree := (.branch false t38508 [(1,t38509),(2,t38510),(3,t38511),(5,t38512),(7,t38513)])
theorem t18479_ok : checkTreeNode 11 72 7 [5,0,0,0,1,0,3,0,2,4] [] [] t18479 = true := by
  dsimp only [t18479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38508_ok,t38509_ok,t38510_ok,t38511_ok,t38512_ok,t38513_ok]
  decide +kernel
def t18478 : CertTree := (.dual 30 [(1,p 0x1520c51e68a310b),(2,p 0x111cc51a5883109),(2,p 0xf18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18478_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,3,6,2,5] [] [] t18478 = true := by
  decide +kernel
def t18477 : CertTree := (.conflictDup 4 6 8 10)
theorem t18477_ok : checkTreeNode 11 72 7 [0,4,0,0,1,6,3,0,2,5] [] [] t18477 = true := by
  decide +kernel
def t18476 : CertTree := (.conflictDup 3 5 8 10)
theorem t18476_ok : checkTreeNode 11 72 7 [0,4,0,6,1,0,3,0,2,5] [] [] t18476 = true := by
  decide +kernel
def t18475 : CertTree := (.dual 10004 [(556,p 0x54a41ca94628f1c830a410b),(555,p 0x54a41c78e628b14830a4107)] [])
theorem t18475_ok : checkTreeNode 11 72 7 [0,4,6,0,1,0,3,0,2,5] [] [] t18475 = true := by
  decide +kernel
def t18474 : CertTree := (.advance 8 10 t38507)
theorem t18474_ok : checkTreeNode 11 72 7 [6,4,0,0,1,0,3,0,2,5] [] [] t18474 = true := by
  dsimp only [t18474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38507_ok]
  decide +kernel
def t18473 : CertTree := (.dual 30 [(1,p 0xa94839520c51e68a310b),(2,p 0xa9483911cc51a5883109),(2,p 0x14840f18c5163863107),(1,p 0x18c6084205),(9,p 0x3)] [])
theorem t18473_ok : checkTreeNode 11 72 7 [0,4,0,0,1,0,3,0,2,5] [6] [] t18473 = true := by
  decide +kernel
def t18472 : CertTree := (.branch false t38502 [(2,t38503),(3,t38504),(5,t38505),(7,t38506)])
theorem t18472_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,3,0,2,6] [] [] t18472 = true := by
  dsimp only [t18472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38502_ok,t38503_ok,t38504_ok,t38505_ok,t38506_ok]
  decide +kernel
def t18471 : CertTree := (.conflictDup 0 2 6 8)
theorem t18471_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,3,6,2,0] [] [] t18471 = true := by
  decide +kernel
def t18470 : CertTree := (.conflictDup 0 2 5 7)
theorem t18470_ok : checkTreeNode 11 72 7 [5,4,0,0,1,6,3,0,2,0] [] [] t18470 = true := by
  decide +kernel
def t18469 : CertTree := (.dual 9999 [(833,p 0x1529492a520e44831439882c518828c2),(278,p 0x1529492a4a0e3c731439882c518828c2),(833,p 0x2a529225081a318a),(278,p 0xa5284210),(3889,p 0x5294)] [])
theorem t18469_ok : checkTreeNode 11 72 7 [5,4,0,6,1,0,3,0,2,0] [] [] t18469 = true := by
  decide +kernel
def t18468 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906)] [])
theorem t18468_ok : checkTreeNode 11 72 7 [5,4,6,0,1,0,3,0,2,0] [] [] t18468 = true := by
  decide +kernel
def t18467 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18467_ok : checkTreeNode 11 72 7 [5,4,0,0,1,0,3,0,2,0] [6] [] t18467 = true := by
  decide +kernel
def t18466 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18466_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,3,6,2,5] [] [] t18466 = true := by
  decide +kernel
def t18465 : CertTree := (.conflictDup 4 6 8 10)
theorem t18465_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,3,0,2,5] [] [] t18465 = true := by
  decide +kernel
def t18464 : CertTree := (.conflictDup 3 5 8 10)
theorem t18464_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,3,0,2,5] [] [] t18464 = true := by
  decide +kernel
def t18463 : CertTree := (.advance 8 10 t38501)
theorem t18463_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,3,0,2,5] [] [] t18463 = true := by
  dsimp only [t18463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38501_ok]
  decide +kernel
def t18462 : CertTree := (.advance 8 10 t38500)
theorem t18462_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,3,0,2,5] [] [] t18462 = true := by
  dsimp only [t18462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38500_ok]
  decide +kernel
def t18461 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18461_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,3,0,2,5] [6] [] t18461 = true := by
  decide +kernel
def t18460 : CertTree := (.branch false t38495 [(1,t38496),(3,t38497),(5,t38498),(7,t38499)])
theorem t18460_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,3,0,2,6] [] [] t18460 = true := by
  dsimp only [t18460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38495_ok,t38496_ok,t38497_ok,t38498_ok,t38499_ok]
  decide +kernel
def t18459 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f1883162882),(2,p 0x15294914a40a51c88e628d1483122082),(2,p 0x2a529229481e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t18459_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,3,6,2,0] [] [] t18459 = true := by
  decide +kernel
def t18458 : CertTree := (.dual 10003 [(270,p 0x1529492a520e290614828f18831a3082),(271,p 0x1529492a520e290614828f18831a2882),(270,p 0x1529492a520e250612828f18831a2882),(811,p 0x2a529221080a1082),(810,p 0xa5281084)] [])
theorem t18458_ok : checkTreeNode 11 72 7 [4,0,5,0,1,6,3,0,2,0] [] [] t18458 = true := by
  decide +kernel
def t18457 : CertTree := (.dual 9998 [(357,p 0x1529492a520e549314498818c3162882),(714,p 0xa94a495290722398a1cc4162882),(358,p 0x2a529221080a1082),(714,p 0xa5281084)] [])
theorem t18457_ok : checkTreeNode 11 72 7 [4,0,5,6,1,0,3,0,2,0] [] [] t18457 = true := by
  decide +kernel
def t18456 : CertTree := (.dual 4 [(1,p 0x54a524992838f1cc5162906)] [])
theorem t18456_ok : checkTreeNode 11 72 7 [4,6,5,0,1,0,3,0,2,0] [] [] t18456 = true := by
  decide +kernel
def t18455 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f1883162882),(2,p 0x2a529254a41c88e628d1483122082),(2,p 0x2a529229081e318a14840e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t18455_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,3,0,2,0] [6] [] t18455 = true := by
  decide +kernel
def t18454 : CertTree := (.branch false t38490 [(2,t38491),(3,t38492),(5,t38493),(7,t38494)])
theorem t18454_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,3,0,2,6] [] [] t18454 = true := by
  dsimp only [t18454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38490_ok,t38491_ok,t38492_ok,t38493_ok,t38494_ok]
  decide +kernel
def t18453 : CertTree := (.conflictDup 0 2 6 8)
theorem t18453_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,3,6,2,0] [] [] t18453 = true := by
  decide +kernel
def t18452 : CertTree := (.conflictDup 0 2 5 7)
theorem t18452_ok : checkTreeNode 11 72 7 [4,5,0,0,1,6,3,0,2,0] [] [] t18452 = true := by
  decide +kernel
def t18451 : CertTree := (.dual 9999 [(833,p 0x1529492a520e44831439882c518828c2),(278,p 0x1529492a4a0e3c731439882c518828c2),(833,p 0x2a529225081a318a),(278,p 0xa5284210),(3889,p 0x5294)] [])
theorem t18451_ok : checkTreeNode 11 72 7 [4,5,0,6,1,0,3,0,2,0] [] [] t18451 = true := by
  decide +kernel
def t18450 : CertTree := (.branch false t38485 [(3,t38486),(5,t38487),(7,t38488),(9,t38489)])
theorem t18450_ok : checkTreeNode 11 72 7 [4,5,6,0,1,0,3,0,2,0] [] [] t18450 = true := by
  dsimp only [t18450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38485_ok,t38486_ok,t38487_ok,t38488_ok,t38489_ok]
  decide +kernel
def t18449 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t18449_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,3,0,2,0] [6] [] t18449 = true := by
  decide +kernel
def t6736 : CertTree := (.dual 30 [(1,p 0x2a418a3cd2cb),(2,p 0x22398a34b249),(2,p 0x1e318a2c71c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t6736_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,3,5,2,4] [] [] t6736 = true := by
  decide +kernel
def t6735 : CertTree := (.conflictDup 4 6 8 10)
theorem t6735_ok : checkTreeNode 11 72 6 [0,0,0,0,1,5,3,0,2,4] [] [] t6735 = true := by
  decide +kernel
def t6734 : CertTree := (.conflictDup 3 5 8 10)
theorem t6734_ok : checkTreeNode 11 72 6 [0,0,0,5,1,0,3,0,2,4] [] [] t6734 = true := by
  decide +kernel
def t6733 : CertTree := (.dual 10003 [(417,p 0xa94839528c51e390634b),(416,p 0xa94838f1cc51a29062c7),(417,p 0xa94838f1cc51629061c7),(2083,p 0x143),(3334,p 0x3)] [])
theorem t6733_ok : checkTreeNode 11 72 6 [0,0,5,0,1,0,3,0,2,4] [] [] t6733 = true := by
  decide +kernel
def t6732 : CertTree := (.advance 8 10 t18480)
theorem t6732_ok : checkTreeNode 11 72 6 [0,5,0,0,1,0,3,0,2,4] [] [] t6732 = true := by
  dsimp only [t6732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18480_ok]
  decide +kernel
def t6731 : CertTree := (.advance 8 10 t18479)
theorem t6731_ok : checkTreeNode 11 72 6 [5,0,0,0,1,0,3,0,2,4] [] [] t6731 = true := by
  dsimp only [t6731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18479_ok]
  decide +kernel
def t6730 : CertTree := (.dual 30 [(1,p 0x1529072a418a3cd2cb),(2,p 0x15290722398a34b249),(2,p 0x29081e318a2c71c7),(1,p 0x63182108145),(9,p 0x3)] [])
theorem t6730_ok : checkTreeNode 11 72 6 [0,0,0,0,1,0,3,0,2,4] [5] [] t6730 = true := by
  decide +kernel
def t6729 : CertTree := (.branch false t18473 [(0,t18474),(2,t18475),(3,t18476),(5,t18477),(7,t18478)])
theorem t6729_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,3,0,2,5] [] [] t6729 = true := by
  dsimp only [t6729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18473_ok,t18474_ok,t18475_ok,t18476_ok,t18477_ok,t18478_ok]
  decide +kernel
def t6728 : CertTree := (.dual 30 [(1,p 0x2a5292294814a39520c51e68a310b),(2,p 0x2a5292294814a3911cc51a5883109),(2,p 0x15294914a40f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6728_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,3,5,2,0] [] [] t6728 = true := by
  decide +kernel
def t6727 : CertTree := (.dual 30 [(1,p 0x2a529254a41c520c21051e68a310b),(2,p 0x1529492a520e21061a5883109),(2,p 0x2a52922908163863107),(1,p 0x152949084205),(9,p 0x14a503)] [])
theorem t6727_ok : checkTreeNode 11 72 6 [0,4,0,0,1,5,3,0,2,0] [] [] t6727 = true := by
  decide +kernel
def t6726 : CertTree := (.dual 9999 [(667,p 0x2a529254a41c98e628731058a3109),(666,p 0x2a529254a41c88e62873105883109),(4667,p 0x14a503)] [])
theorem t6726_ok : checkTreeNode 11 72 6 [0,4,0,5,1,0,3,0,2,0] [] [] t6726 = true := by
  decide +kernel
def t6725 : CertTree := (.dual 10002 [(156,p 0x2a529254a41ca92628f18830a410b),(469,p 0x2a529254a41ca90628f18830a410b),(156,p 0x2a529254a41c990628d14830a4109),(157,p 0x2a529254a41c88e628d1483084109),(156,p 0x2a529254a41c88e628b1483084107),(5000,p 0x14a503)] [])
theorem t6725_ok : checkTreeNode 11 72 6 [0,4,5,0,1,0,3,0,2,0] [] [] t6725 = true := by
  decide +kernel
def t6724 : CertTree := (.branch false t18467 [(2,t18468),(3,t18469),(5,t18470),(7,t18471),(9,t18472)])
theorem t6724_ok : checkTreeNode 11 72 6 [5,4,0,0,1,0,3,0,2,0] [] [] t6724 = true := by
  dsimp only [t6724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18467_ok,t18468_ok,t18469_ok,t18470_ok,t18471_ok,t18472_ok]
  decide +kernel
def t6723 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e68a310b),(2,p 0x54a524a9483911cc51a5883109),(2,p 0x15294914840f18c5163863107),(1,p 0x2a529218c6084205),(9,p 0x14a503)] [])
theorem t6723_ok : checkTreeNode 11 72 6 [0,4,0,0,1,0,3,0,2,0] [5] [] t6723 = true := by
  decide +kernel
def t6722 : CertTree := (.branch false t18461 [(1,t18462),(2,t18463),(3,t18464),(5,t18465),(7,t18466)])
theorem t6722_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,3,0,2,5] [] [] t6722 = true := by
  dsimp only [t6722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18461_ok,t18462_ok,t18463_ok,t18464_ok,t18465_ok,t18466_ok]
  decide +kernel
def t6721 : CertTree := (.dual 10001 [(259,p 0x2a5292294814a39120c51a5922082),(689,p 0x2a5292294814a39120c51a58e1882),(259,p 0x2a5292294814a3911cc51a58e1882),(603,p 0x15294914a40f18c51638e1882),(1121,p 0x2a529229481638a1082)] [])
theorem t6721_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,3,5,2,0] [] [] t6721 = true := by
  decide +kernel
def t6720 : CertTree := (.dual 10003 [(448,p 0x2a529254a41c520c29051e79e3882),(385,p 0x2a529254a41c520c29051e58e1882),(525,p 0x1529491238e1082),(154,p 0x54a52438e1082),(525,p 0x1529490a1082),(2593,p 0x5294)] [])
theorem t6720_ok : checkTreeNode 11 72 6 [4,0,0,0,1,5,3,0,2,0] [] [] t6720 = true := by
  decide +kernel
def t6719 : CertTree := (.dual 10000 [(1111,p 0x2a529254a41c99062873105962882),(5556,p 0x5294)] [])
theorem t6719_ok : checkTreeNode 11 72 6 [4,0,0,5,1,0,3,0,2,0] [] [] t6719 = true := by
  decide +kernel
def t6718 : CertTree := (.branch false t18455 [(1,t18456),(3,t18457),(5,t18458),(7,t18459),(9,t18460)])
theorem t6718_ok : checkTreeNode 11 72 6 [4,0,5,0,1,0,3,0,2,0] [] [] t6718 = true := by
  dsimp only [t6718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18455_ok,t18456_ok,t18457_ok,t18458_ok,t18459_ok,t18460_ok]
  decide +kernel
def t6717 : CertTree := (.branch false t18449 [(2,t18450),(3,t18451),(5,t18452),(7,t18453),(9,t18454)])
theorem t6717_ok : checkTreeNode 11 72 6 [4,5,0,0,1,0,3,0,2,0] [] [] t6717 = true := by
  dsimp only [t6717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18449_ok,t18450_ok,t18451_ok,t18452_ok,t18453_ok,t18454_ok]
  decide +kernel
def t6716 : CertTree := (.dual 30 [(1,p 0x54a524a94839520c51e6962882),(2,p 0x54a524a9483911cc51a5922082),(2,p 0x15294914840f18c51638e1882),(1,p 0x54a524318c10840a1082),(9,p 0x5294)] [])
theorem t6716_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,3,0,2,0] [5] [] t6716 = true := by
  decide +kernel
def t1916 : CertTree := (.branch false t6730 [(0,t6731),(1,t6732),(2,t6733),(3,t6734),(5,t6735),(7,t6736)])
theorem t1916_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,3,0,2,4] [] [] t1916 = true := by
  dsimp only [t1916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6730_ok,t6731_ok,t6732_ok,t6733_ok,t6734_ok,t6735_ok,t6736_ok]
  decide +kernel
def t1915 : CertTree := (.dual 30 [(1,p 0x54a524529029472a418a3cd2cb),(2,p 0x54a5245290294722398a34b249),(2,p 0x2a529229481e318a2c71c7),(1,p 0xa94a4863182108145),(9,p 0x14a503)] [])
theorem t1915_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,3,4,2,0] [] [] t1915 = true := by
  decide +kernel
def t1914 : CertTree := (.dual 30 [(1,p 0x54a524a94838a418420a3cd2cb),(2,p 0x2a529254a41c420c34b249),(2,p 0x54a52452102c71c7),(1,p 0x54a5242108145),(9,p 0x14a503)] [])
theorem t1914_ok : checkTreeNode 11 72 5 [0,0,0,0,1,4,3,0,2,0] [] [] t1914 = true := by
  decide +kernel
def t1913 : CertTree := (.dual 9999 [(667,p 0x54a524a9483931cc50e620b2c9),(666,p 0x54a524a9483911cc50e620b249),(1334,p 0x5294143),(3333,p 0x14a503)] [])
theorem t1913_ok : checkTreeNode 11 72 5 [0,0,0,4,1,0,3,0,2,0] [] [] t1913 = true := by
  decide +kernel
def t1912 : CertTree := (.dual 10000 [(769,p 0x54a524a94839324c51e31062cb),(385,p 0x54a524a94838f1cc51629061c7),(2308,p 0x5294143),(2692,p 0x14a503)] [])
theorem t1912_ok : checkTreeNode 11 72 5 [0,0,4,0,1,0,3,0,2,0] [] [] t1912 = true := by
  decide +kernel
def t1911 : CertTree := (.branch false t6723 [(0,t6724),(2,t6725),(3,t6726),(5,t6727),(7,t6728),(9,t6729)])
theorem t1911_ok : checkTreeNode 11 72 5 [0,4,0,0,1,0,3,0,2,0] [] [] t1911 = true := by
  dsimp only [t1911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6723_ok,t6724_ok,t6725_ok,t6726_ok,t6727_ok,t6728_ok,t6729_ok]
  decide +kernel
def t1910 : CertTree := (.branch false t6716 [(1,t6717),(2,t6718),(3,t6719),(5,t6720),(7,t6721),(9,t6722)])
theorem t1910_ok : checkTreeNode 11 72 5 [4,0,0,0,1,0,3,0,2,0] [] [] t1910 = true := by
  dsimp only [t1910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6716_ok,t6717_ok,t6718_ok,t6719_ok,t6720_ok,t6721_ok,t6722_ok]
  decide +kernel
def t1909 : CertTree := (.dual 30 [(1,p 0xa94a49529072a418a3cd2cb),(2,p 0xa94a495290722398a34b249),(2,p 0x2a529229081e318a2c71c7),(1,p 0xa94a4863182108145),(9,p 0x14a503)] [])
theorem t1909_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,3,0,2,0] [4] [] t1909 = true := by
  decide +kernel
def t374 : CertTree := (.dual 30 [(1,p 0xaaaaaa418a3cd2cb),(2,p 0xaaaaa2398a34b249),(2,p 0xaaa79e318a2c71c7),(1,p 0x52523c63182108145),(9,p 0x3)] [])
theorem t374_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,0,0,0,2] [3] [] t374 = true := by
  decide +kernel
def t372 : CertTree := (.dual 16 [(1,p 0xa94a48a520aa6498a34d2cb),(2,p 0xa94a48a52099a318a2c71c5),(1,p 0x2a529229481a318a2c7145),(1,p 0x294a063183),(2,p 0x14a503)] [])
theorem t372_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,0,3,2,0] [] [] t372 = true := by
  decide +kernel
def t371 : CertTree := (.branch false t1909 [(0,t1910),(1,t1911),(2,t1912),(3,t1913),(5,t1914),(7,t1915),(9,t1916)])
theorem t371_ok : checkTreeNode 11 72 4 [0,0,0,0,1,0,3,0,2,0] [] [] t371 = true := by
  dsimp only [t371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t1909_ok,t1910_ok,t1911_ok,t1912_ok,t1913_ok,t1914_ok,t1915_ok,t1916_ok]
  decide +kernel
end Pure11L72
