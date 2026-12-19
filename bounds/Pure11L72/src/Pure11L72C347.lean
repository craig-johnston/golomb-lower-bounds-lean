import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t219743 : CertTree := (.conflictDup 3 6 6 9)
theorem t219743_ok : checkTreeNode 11 72 14 [4,5,0,6,1,13,2,10,8,3] [] [] t219743 = true := by
  decide +kernel
def t219742 : CertTree := (.conflictDup 1 3 7 9)
theorem t219742_ok : checkTreeNode 11 72 14 [4,5,13,6,1,0,2,10,8,3] [] [] t219742 = true := by
  decide +kernel
def t219741 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219741_ok : checkTreeNode 11 72 14 [4,5,0,6,1,0,2,10,8,3] [13] [] t219741 = true := by
  decide +kernel
def t219740 : CertTree := (.conflictDup 5 7 7 9)
theorem t219740_ok : checkTreeNode 11 72 14 [3,8,0,6,1,13,2,10,5,4] [] [] t219740 = true := by
  decide +kernel
def t219739 : CertTree := (.conflictDup 2 4 7 10)
theorem t219739_ok : checkTreeNode 11 72 14 [3,8,13,6,1,0,2,10,5,4] [] [] t219739 = true := by
  decide +kernel
def t219738 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219738_ok : checkTreeNode 11 72 14 [3,8,0,6,1,0,2,10,5,4] [13] [] t219738 = true := by
  decide +kernel
def t206701 : CertTree := (.branch false t219741 [(2,t219742),(5,t219743)])
theorem t206701_ok : checkTreeNode 11 72 13 [4,5,0,6,1,0,2,10,8,3] [] [] t206701 = true := by
  dsimp only [t206701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219741_ok,t219742_ok,t219743_ok]
  decide +kernel
def t206700 : CertTree := (.branch false t219738 [(2,t219739),(5,t219740)])
theorem t206700_ok : checkTreeNode 11 72 13 [3,8,0,6,1,0,2,10,5,4] [] [] t206700 = true := by
  dsimp only [t206700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219738_ok,t219739_ok,t219740_ok]
  decide +kernel
def t182048 : CertTree := (.conflictDup 3 6 7 10)
theorem t182048_ok : checkTreeNode 11 72 12 [4,9,0,6,1,11,2,10,5,3] [] [] t182048 = true := by
  decide +kernel
def t182047 : CertTree := (.conflictDup 2 5 7 10)
theorem t182047_ok : checkTreeNode 11 72 12 [4,9,11,6,1,0,2,10,5,3] [] [] t182047 = true := by
  decide +kernel
def t182046 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t182046_ok : checkTreeNode 11 72 12 [4,9,0,6,1,0,2,10,5,3] [11] [] t182046 = true := by
  decide +kernel
def t182045 : CertTree := (.advance 6 8 t206701)
theorem t182045_ok : checkTreeNode 11 72 12 [4,5,0,6,1,0,2,10,8,3] [] [] t182045 = true := by
  dsimp only [t182045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206701_ok]
  decide +kernel
def t182044 : CertTree := (.advance 6 8 t206700)
theorem t182044_ok : checkTreeNode 11 72 12 [3,8,0,6,1,0,2,10,5,4] [] [] t182044 = true := by
  dsimp only [t182044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206700_ok]
  decide +kernel
def t148830 : CertTree := (.branch false t182046 [(2,t182047),(5,t182048)])
theorem t148830_ok : checkTreeNode 11 72 11 [4,9,0,6,1,0,2,10,5,3] [] [] t148830 = true := by
  dsimp only [t148830, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182046_ok,t182047_ok,t182048_ok]
  decide +kernel
def t148829 : CertTree := (.conflictDup 0 2 4 7)
theorem t148829_ok : checkTreeNode 11 72 11 [4,9,0,6,1,10,2,0,5,3] [] [] t148829 = true := by
  decide +kernel
def t148828 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t148828_ok : checkTreeNode 11 72 11 [4,9,10,6,1,0,2,0,5,3] [] [] t148828 = true := by
  decide +kernel
def t148827 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t148827_ok : checkTreeNode 11 72 11 [4,9,0,6,1,0,2,0,5,3] [10] [] t148827 = true := by
  decide +kernel
def t148826 : CertTree := (.advance 8 10 t182045)
theorem t148826_ok : checkTreeNode 11 72 11 [4,5,0,6,1,0,2,10,8,3] [] [] t148826 = true := by
  dsimp only [t148826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182045_ok]
  decide +kernel
def t148825 : CertTree := (.conflictDup 4 6 8 10)
theorem t148825_ok : checkTreeNode 11 72 11 [4,5,0,6,1,10,2,0,8,3] [] [] t148825 = true := by
  decide +kernel
def t148824 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148824_ok : checkTreeNode 11 72 11 [4,5,10,6,1,0,2,0,8,3] [] [] t148824 = true := by
  decide +kernel
def t148823 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t148823_ok : checkTreeNode 11 72 11 [4,5,0,6,1,0,2,0,8,3] [10] [] t148823 = true := by
  decide +kernel
def t148810 : CertTree := (.advance 0 2 t182044)
theorem t148810_ok : checkTreeNode 11 72 11 [3,8,0,6,1,0,2,10,5,4] [] [] t148810 = true := by
  dsimp only [t148810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182044_ok]
  decide +kernel
def t148809 : CertTree := (.conflictDup 0 2 4 6)
theorem t148809_ok : checkTreeNode 11 72 11 [3,8,0,6,1,10,2,0,5,4] [] [] t148809 = true := by
  decide +kernel
def t148808 : CertTree := (.dual 11 [(1,p 0x2a520e3c73143988),(1,p 0x2a4a0e3c73143188)] [])
theorem t148808_ok : checkTreeNode 11 72 11 [3,8,10,6,1,0,2,0,5,4] [] [] t148808 = true := by
  decide +kernel
def t148807 : CertTree := (.dual 8 [(1,p 0x2a520e44731431882c518820c2),(1,p 0x8420318c)] [])
theorem t148807_ok : checkTreeNode 11 72 11 [3,8,0,6,1,0,2,0,5,4] [10] [] t148807 = true := by
  decide +kernel
def t109546 : CertTree := (.dual 4 [(1,p 0x3c731458e1082)] [])
theorem t109546_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,2,9,5,3] [] [] t109546 = true := by
  decide +kernel
def t109545 : CertTree := (.dual 9998 [(769,p 0x2a520e290614828841079a3082),(1154,p 0xa1082)] [])
theorem t109545_ok : checkTreeNode 11 72 10 [4,0,0,6,1,9,2,0,5,3] [] [] t109545 = true := by
  decide +kernel
def t109544 : CertTree := (.dual 6 [(1,p 0x1529071e398a1cc4161882)] [])
theorem t109544_ok : checkTreeNode 11 72 10 [4,0,9,6,1,0,2,0,5,3] [] [] t109544 = true := by
  decide +kernel
def t109543 : CertTree := (.branch false t148827 [(2,t148828),(5,t148829),(7,t148830)])
theorem t109543_ok : checkTreeNode 11 72 10 [4,9,0,6,1,0,2,0,5,3] [] [] t109543 = true := by
  dsimp only [t109543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148827_ok,t148828_ok,t148829_ok,t148830_ok]
  decide +kernel
def t109542 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t109542_ok : checkTreeNode 11 72 10 [4,0,0,6,1,0,2,0,5,3] [9] [] t109542 = true := by
  decide +kernel
def t109541 : CertTree := (.conflictDup 0 3 7 10)
theorem t109541_ok : checkTreeNode 11 72 10 [4,7,6,0,1,0,2,9,5,3] [] [] t109541 = true := by
  decide +kernel
def t109540 : CertTree := (.conflictDup 0 2 5 7)
theorem t109540_ok : checkTreeNode 11 72 10 [4,7,6,0,1,9,2,0,5,3] [] [] t109540 = true := by
  decide +kernel
def t109539 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t109539_ok : checkTreeNode 11 72 10 [4,7,6,9,1,0,2,0,5,3] [] [] t109539 = true := by
  decide +kernel
def t109538 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109538_ok : checkTreeNode 11 72 10 [4,7,6,0,1,0,2,0,5,3] [9] [] t109538 = true := by
  decide +kernel
def t109537 : CertTree := (.conflictDup 0 3 7 10)
theorem t109537_ok : checkTreeNode 11 72 10 [4,6,7,0,1,0,2,9,5,3] [] [] t109537 = true := by
  decide +kernel
def t109536 : CertTree := (.conflictDup 0 2 4 6)
theorem t109536_ok : checkTreeNode 11 72 10 [4,6,7,0,1,9,2,0,5,3] [] [] t109536 = true := by
  decide +kernel
def t109535 : CertTree := (.conflictDup 0 2 3 5)
theorem t109535_ok : checkTreeNode 11 72 10 [4,6,7,9,1,0,2,0,5,3] [] [] t109535 = true := by
  decide +kernel
def t109534 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109534_ok : checkTreeNode 11 72 10 [4,6,7,0,1,0,2,0,5,3] [9] [] t109534 = true := by
  decide +kernel
def t109533 : CertTree := (.branch false t148823 [(2,t148824),(5,t148825),(7,t148826)])
theorem t109533_ok : checkTreeNode 11 72 10 [4,5,0,6,1,0,2,0,8,3] [] [] t109533 = true := by
  dsimp only [t109533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148823_ok,t148824_ok,t148825_ok,t148826_ok]
  decide +kernel
def t109501 : CertTree := (.branch false t148807 [(2,t148808),(5,t148809),(7,t148810)])
theorem t109501_ok : checkTreeNode 11 72 10 [3,8,0,6,1,0,2,0,5,4] [] [] t109501 = true := by
  dsimp only [t109501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t148807_ok,t148808_ok,t148809_ok,t148810_ok]
  decide +kernel
def t109500 : CertTree := (.conflictDup 0 3 7 9)
theorem t109500_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,2,9,6,4] [] [] t109500 = true := by
  decide +kernel
def t109499 : CertTree := (.conflictDup 4 6 8 10)
theorem t109499_ok : checkTreeNode 11 72 10 [3,5,7,0,1,9,2,0,6,4] [] [] t109499 = true := by
  decide +kernel
def t109498 : CertTree := (.conflictDup 3 5 8 10)
theorem t109498_ok : checkTreeNode 11 72 10 [3,5,7,9,1,0,2,0,6,4] [] [] t109498 = true := by
  decide +kernel
def t109497 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t109497_ok : checkTreeNode 11 72 10 [3,5,7,0,1,0,2,0,6,4] [9] [] t109497 = true := by
  decide +kernel
def t69964 : CertTree := (.branch false t109542 [(1,t109543),(2,t109544),(5,t109545),(7,t109546)])
theorem t69964_ok : checkTreeNode 11 72 9 [4,0,0,6,1,0,2,0,5,3] [] [] t69964 = true := by
  dsimp only [t69964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109542_ok,t109543_ok,t109544_ok,t109545_ok,t109546_ok]
  decide +kernel
def t69963 : CertTree := (.branch false t109538 [(3,t109539),(5,t109540),(7,t109541)])
theorem t69963_ok : checkTreeNode 11 72 9 [4,7,6,0,1,0,2,0,5,3] [] [] t69963 = true := by
  dsimp only [t69963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109538_ok,t109539_ok,t109540_ok,t109541_ok]
  decide +kernel
def t69962 : CertTree := (.branch false t109534 [(3,t109535),(5,t109536),(7,t109537)])
theorem t69962_ok : checkTreeNode 11 72 9 [4,6,7,0,1,0,2,0,5,3] [] [] t69962 = true := by
  dsimp only [t69962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109534_ok,t109535_ok,t109536_ok,t109537_ok]
  decide +kernel
def t69961 : CertTree := (.dual 10002 [(1667,p 0x890628b2c318818c2),(1666,p 0x1618c6)] [])
theorem t69961_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,2,5,8,3] [] [] t69961 = true := by
  decide +kernel
def t69960 : CertTree := (.conflictDup 0 2 5 7)
theorem t69960_ok : checkTreeNode 11 72 9 [4,6,0,0,1,8,2,5,0,3] [] [] t69960 = true := by
  decide +kernel
def t69959 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69959_ok : checkTreeNode 11 72 9 [4,6,0,8,1,0,2,5,0,3] [] [] t69959 = true := by
  decide +kernel
def t69958 : CertTree := (.dual 10002 [(833,p 0x54a4a0524e44831458a41852082902),(834,p 0x15292814939120c5162906)] [])
theorem t69958_ok : checkTreeNode 11 72 9 [4,6,8,0,1,0,2,5,0,3] [] [] t69958 = true := by
  decide +kernel
def t69957 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69957_ok : checkTreeNode 11 72 9 [4,6,0,0,1,0,2,5,0,3] [8] [] t69957 = true := by
  decide +kernel
def t69956 : CertTree := (.conflictDup 0 3 6 9)
theorem t69956_ok : checkTreeNode 11 72 9 [4,7,5,0,1,0,2,8,6,3] [] [] t69956 = true := by
  decide +kernel
def t69955 : CertTree := (.conflictDup 4 6 8 10)
theorem t69955_ok : checkTreeNode 11 72 9 [4,7,5,0,1,8,2,0,6,3] [] [] t69955 = true := by
  decide +kernel
def t69954 : CertTree := (.conflictDup 3 5 8 10)
theorem t69954_ok : checkTreeNode 11 72 9 [4,7,5,8,1,0,2,0,6,3] [] [] t69954 = true := by
  decide +kernel
def t69953 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69953_ok : checkTreeNode 11 72 9 [4,7,5,0,1,0,2,0,6,3] [8] [] t69953 = true := by
  decide +kernel
def t69952 : CertTree := (.advance 0 2 t109533)
theorem t69952_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,2,0,8,3] [] [] t69952 = true := by
  dsimp only [t69952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109533_ok]
  decide +kernel
def t69951 : CertTree := (.dual 9 [(1,p 0x54a4a0524e44831441882c518828c2),(3,p 0x4a52)] [])
theorem t69951_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,2,8,0,3] [] [] t69951 = true := by
  decide +kernel
def t69950 : CertTree := (.conflictDup 0 2 4 6)
theorem t69950_ok : checkTreeNode 11 72 9 [4,5,0,6,1,8,2,0,0,3] [] [] t69950 = true := by
  decide +kernel
def t69949 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t69949_ok : checkTreeNode 11 72 9 [4,5,8,6,1,0,2,0,0,3] [] [] t69949 = true := by
  decide +kernel
def t69948 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t69948_ok : checkTreeNode 11 72 9 [4,5,0,6,1,0,2,0,0,3] [8] [] t69948 = true := by
  decide +kernel
def t69947 : CertTree := (.conflictDup 6 8 8 10)
theorem t69947_ok : checkTreeNode 11 72 9 [4,5,6,0,1,0,2,8,7,3] [] [] t69947 = true := by
  decide +kernel
def t69946 : CertTree := (.conflictDup 5 7 8 10)
theorem t69946_ok : checkTreeNode 11 72 9 [4,5,6,0,1,8,2,0,7,3] [] [] t69946 = true := by
  decide +kernel
def t69945 : CertTree := (.conflictDup 0 2 3 5)
theorem t69945_ok : checkTreeNode 11 72 9 [4,5,6,8,1,0,2,0,7,3] [] [] t69945 = true := by
  decide +kernel
def t69944 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69944_ok : checkTreeNode 11 72 9 [4,5,6,0,1,0,2,0,7,3] [8] [] t69944 = true := by
  decide +kernel
def t69904 : CertTree := (.dual 10004 [(278,p 0xa9462893107962882),(1389,p 0x3c731458e1882),(2222,p 0x1084)] [])
theorem t69904_ok : checkTreeNode 11 72 9 [3,0,0,6,1,0,2,8,5,4] [] [] t69904 = true := by
  decide +kernel
def t69903 : CertTree := (.conflictDup 4 6 8 10)
theorem t69903_ok : checkTreeNode 11 72 9 [3,0,0,6,1,8,2,0,5,4] [] [] t69903 = true := by
  decide +kernel
def t69902 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882)] [])
theorem t69902_ok : checkTreeNode 11 72 9 [3,0,8,6,1,0,2,0,5,4] [] [] t69902 = true := by
  decide +kernel
def t69901 : CertTree := (.advance 8 10 t109501)
theorem t69901_ok : checkTreeNode 11 72 9 [3,8,0,6,1,0,2,0,5,4] [] [] t69901 = true := by
  dsimp only [t69901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109501_ok]
  decide +kernel
def t69900 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873106962882),(2,p 0x54a41c88e62863105922082),(2,p 0x52103c631438e1882),(1,p 0x18c60a1082)] [])
theorem t69900_ok : checkTreeNode 11 72 9 [3,0,0,6,1,0,2,0,5,4] [8] [] t69900 = true := by
  decide +kernel
def t69899 : CertTree := (.conflictDup 1 3 7 9)
theorem t69899_ok : checkTreeNode 11 72 9 [3,7,6,0,1,0,2,8,5,4] [] [] t69899 = true := by
  decide +kernel
def t69898 : CertTree := (.conflictDup 4 6 8 10)
theorem t69898_ok : checkTreeNode 11 72 9 [3,7,6,0,1,8,2,0,5,4] [] [] t69898 = true := by
  decide +kernel
def t69897 : CertTree := (.conflictDup 3 5 8 10)
theorem t69897_ok : checkTreeNode 11 72 9 [3,7,6,8,1,0,2,0,5,4] [] [] t69897 = true := by
  decide +kernel
def t69896 : CertTree := (.dual 30 [(1,p 0x2a520e54831478c41852082902),(2,p 0x2a520e44731468a41842082102),(2,p 0x52103c63142908),(1,p 0x63182108)] [])
theorem t69896_ok : checkTreeNode 11 72 9 [3,7,6,0,1,0,2,0,5,4] [8] [] t69896 = true := by
  decide +kernel
def t69895 : CertTree := (.dual 10002 [(1667,p 0x890628b2c318818c2),(1666,p 0x1618c6)] [])
theorem t69895_ok : checkTreeNode 11 72 9 [3,6,0,0,1,0,2,5,8,4] [] [] t69895 = true := by
  decide +kernel
def t69894 : CertTree := (.conflictDup 0 2 4 6)
theorem t69894_ok : checkTreeNode 11 72 9 [3,6,0,0,1,8,2,5,0,4] [] [] t69894 = true := by
  decide +kernel
def t69893 : CertTree := (.conflictDup 0 2 3 5)
theorem t69893_ok : checkTreeNode 11 72 9 [3,6,0,8,1,0,2,5,0,4] [] [] t69893 = true := by
  decide +kernel
def t69892 : CertTree := (.dual 10002 [(714,p 0x54a4a0524e44831478a41852082902),(715,p 0x15292814939120c5162906),(1428,p 0x4a52)] [])
theorem t69892_ok : checkTreeNode 11 72 9 [3,6,8,0,1,0,2,5,0,4] [] [] t69892 = true := by
  decide +kernel
def t69891 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t69891_ok : checkTreeNode 11 72 9 [3,6,0,0,1,0,2,5,0,4] [8] [] t69891 = true := by
  decide +kernel
def t69890 : CertTree := (.branch false t109497 [(3,t109498),(5,t109499),(7,t109500)])
theorem t69890_ok : checkTreeNode 11 72 9 [3,5,7,0,1,0,2,0,6,4] [] [] t69890 = true := by
  dsimp only [t69890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t109497_ok,t109498_ok,t109499_ok,t109500_ok]
  decide +kernel
def t38167 : CertTree := (.advance 8 10 t69964)
theorem t38167_ok : checkTreeNode 11 72 8 [4,0,0,6,1,0,2,0,5,3] [] [] t38167 = true := by
  dsimp only [t38167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69964_ok]
  decide +kernel
def t38166 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38166_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,2,7,5,3] [] [] t38166 = true := by
  decide +kernel
def t38165 : CertTree := (.conflictDup 4 6 8 10)
theorem t38165_ok : checkTreeNode 11 72 8 [4,0,6,0,1,7,2,0,5,3] [] [] t38165 = true := by
  decide +kernel
def t38164 : CertTree := (.conflictDup 3 5 8 10)
theorem t38164_ok : checkTreeNode 11 72 8 [4,0,6,7,1,0,2,0,5,3] [] [] t38164 = true := by
  decide +kernel
def t38163 : CertTree := (.advance 8 10 t69963)
theorem t38163_ok : checkTreeNode 11 72 8 [4,7,6,0,1,0,2,0,5,3] [] [] t38163 = true := by
  dsimp only [t38163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69963_ok]
  decide +kernel
def t38162 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38162_ok : checkTreeNode 11 72 8 [4,0,6,0,1,0,2,0,5,3] [7] [] t38162 = true := by
  decide +kernel
def t38161 : CertTree := (.dual 4 [(1,p 0x68c628b1c318818c2),(1,p 0xd18c51618c6)] [])
theorem t38161_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,2,7,5,3] [] [] t38161 = true := by
  decide +kernel
def t38160 : CertTree := (.conflictDup 4 6 8 10)
theorem t38160_ok : checkTreeNode 11 72 8 [4,6,0,0,1,7,2,0,5,3] [] [] t38160 = true := by
  decide +kernel
def t38159 : CertTree := (.conflictDup 3 5 8 10)
theorem t38159_ok : checkTreeNode 11 72 8 [4,6,0,7,1,0,2,0,5,3] [] [] t38159 = true := by
  decide +kernel
def t38158 : CertTree := (.advance 8 10 t69962)
theorem t38158_ok : checkTreeNode 11 72 8 [4,6,7,0,1,0,2,0,5,3] [] [] t38158 = true := by
  dsimp only [t38158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69962_ok]
  decide +kernel
def t38157 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38157_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,2,0,5,3] [7] [] t38157 = true := by
  decide +kernel
def t38156 : CertTree := (.branch false t69957 [(2,t69958),(3,t69959),(5,t69960),(8,t69961)])
theorem t38156_ok : checkTreeNode 11 72 8 [4,6,0,0,1,0,2,5,0,3] [] [] t38156 = true := by
  dsimp only [t38156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69957_ok,t69958_ok,t69959_ok,t69960_ok,t69961_ok]
  decide +kernel
def t38155 : CertTree := (.conflictDup 6 8 8 10)
theorem t38155_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,2,7,6,3] [] [] t38155 = true := by
  decide +kernel
def t38154 : CertTree := (.conflictDup 5 7 8 10)
theorem t38154_ok : checkTreeNode 11 72 8 [4,0,5,0,1,7,2,0,6,3] [] [] t38154 = true := by
  decide +kernel
def t38153 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t38153_ok : checkTreeNode 11 72 8 [4,0,5,7,1,0,2,0,6,3] [] [] t38153 = true := by
  decide +kernel
def t38152 : CertTree := (.branch false t69953 [(3,t69954),(5,t69955),(7,t69956)])
theorem t38152_ok : checkTreeNode 11 72 8 [4,7,5,0,1,0,2,0,6,3] [] [] t38152 = true := by
  dsimp only [t38152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69953_ok,t69954_ok,t69955_ok,t69956_ok]
  decide +kernel
def t38151 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38151_ok : checkTreeNode 11 72 8 [4,0,5,0,1,0,2,0,6,3] [7] [] t38151 = true := by
  decide +kernel
def t38150 : CertTree := (.conflictDup 0 2 8 10)
theorem t38150_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,2,0,7,3] [] [] t38150 = true := by
  decide +kernel
def t38149 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38149_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,2,7,0,3] [] [] t38149 = true := by
  decide +kernel
def t38148 : CertTree := (.conflictDup 0 2 4 7)
theorem t38148_ok : checkTreeNode 11 72 8 [4,6,5,0,1,7,2,0,0,3] [] [] t38148 = true := by
  decide +kernel
def t38147 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t38147_ok : checkTreeNode 11 72 8 [4,6,5,7,1,0,2,0,0,3] [] [] t38147 = true := by
  decide +kernel
def t38146 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38146_ok : checkTreeNode 11 72 8 [4,6,5,0,1,0,2,0,0,3] [7] [] t38146 = true := by
  decide +kernel
def t38145 : CertTree := (.dual 4 [(1,p 0x78e628b1c318818c2),(1,p 0x1618c6)] [])
theorem t38145_ok : checkTreeNode 11 72 8 [4,5,0,0,1,0,2,6,7,3] [] [] t38145 = true := by
  decide +kernel
def t38144 : CertTree := (.conflictDup 4 6 6 8)
theorem t38144_ok : checkTreeNode 11 72 8 [4,5,0,0,1,7,2,6,0,3] [] [] t38144 = true := by
  decide +kernel
def t38143 : CertTree := (.conflictDup 3 5 6 8)
theorem t38143_ok : checkTreeNode 11 72 8 [4,5,0,7,1,0,2,6,0,3] [] [] t38143 = true := by
  decide +kernel
def t38142 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38142_ok : checkTreeNode 11 72 8 [4,5,7,0,1,0,2,6,0,3] [] [] t38142 = true := by
  decide +kernel
def t38141 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t38141_ok : checkTreeNode 11 72 8 [4,5,0,0,1,0,2,6,0,3] [7] [] t38141 = true := by
  decide +kernel
def t38140 : CertTree := (.branch false t69948 [(2,t69949),(5,t69950),(7,t69951),(8,t69952)])
theorem t38140_ok : checkTreeNode 11 72 8 [4,5,0,6,1,0,2,0,0,3] [] [] t38140 = true := by
  dsimp only [t38140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69948_ok,t69949_ok,t69950_ok,t69951_ok,t69952_ok]
  decide +kernel
def t38139 : CertTree := (.branch false t69944 [(3,t69945),(5,t69946),(7,t69947)])
theorem t38139_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,2,0,7,3] [] [] t38139 = true := by
  dsimp only [t38139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69944_ok,t69945_ok,t69946_ok,t69947_ok]
  decide +kernel
def t38138 : CertTree := (.conflictDup 0 2 6 8)
theorem t38138_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,2,7,0,3] [] [] t38138 = true := by
  decide +kernel
def t38137 : CertTree := (.conflictDup 0 2 5 7)
theorem t38137_ok : checkTreeNode 11 72 8 [4,5,6,0,1,7,2,0,0,3] [] [] t38137 = true := by
  decide +kernel
def t38136 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t38136_ok : checkTreeNode 11 72 8 [4,5,6,7,1,0,2,0,0,3] [] [] t38136 = true := by
  decide +kernel
def t38135 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38135_ok : checkTreeNode 11 72 8 [4,5,6,0,1,0,2,0,0,3] [7] [] t38135 = true := by
  decide +kernel
def t38073 : CertTree := (.branch false t69900 [(1,t69901),(2,t69902),(5,t69903),(7,t69904)])
theorem t38073_ok : checkTreeNode 11 72 8 [3,0,0,6,1,0,2,0,5,4] [] [] t38073 = true := by
  dsimp only [t38073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69900_ok,t69901_ok,t69902_ok,t69903_ok,t69904_ok]
  decide +kernel
def t38072 : CertTree := (.conflictDup 6 8 8 10)
theorem t38072_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,2,7,5,4] [] [] t38072 = true := by
  decide +kernel
def t38071 : CertTree := (.conflictDup 5 7 8 10)
theorem t38071_ok : checkTreeNode 11 72 8 [3,0,6,0,1,7,2,0,5,4] [] [] t38071 = true := by
  decide +kernel
def t38070 : CertTree := (.dual 10000 [(833,p 0x2a520e448314398818c3162882),(417,p 0x1529071e398a1cc4162882),(833,p 0x4210)] [])
theorem t38070_ok : checkTreeNode 11 72 8 [3,0,6,7,1,0,2,0,5,4] [] [] t38070 = true := by
  decide +kernel
def t38069 : CertTree := (.branch false t69896 [(3,t69897),(5,t69898),(7,t69899)])
theorem t38069_ok : checkTreeNode 11 72 8 [3,7,6,0,1,0,2,0,5,4] [] [] t38069 = true := by
  dsimp only [t38069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69896_ok,t69897_ok,t69898_ok,t69899_ok]
  decide +kernel
def t38068 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38068_ok : checkTreeNode 11 72 8 [3,0,6,0,1,0,2,0,5,4] [7] [] t38068 = true := by
  decide +kernel
def t38067 : CertTree := (.branch false t69891 [(2,t69892),(3,t69893),(5,t69894),(8,t69895)])
theorem t38067_ok : checkTreeNode 11 72 8 [3,6,0,0,1,0,2,5,0,4] [] [] t38067 = true := by
  dsimp only [t38067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69891_ok,t69892_ok,t69893_ok,t69894_ok,t69895_ok]
  decide +kernel
def t38066 : CertTree := (.dual 8 [(1,p 0x890628b14830e1882),(1,p 0x68c628b14830e1882)] [])
theorem t38066_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,2,7,6,4] [] [] t38066 = true := by
  decide +kernel
def t38065 : CertTree := (.conflictDup 4 7 8 10)
theorem t38065_ok : checkTreeNode 11 72 8 [3,0,5,0,1,7,2,0,6,4] [] [] t38065 = true := by
  decide +kernel
def t38064 : CertTree := (.dual 5000 [(156,p 0x2a520e548314398818c3162882),(469,p 0x2a520e3c7314398818c3162882)] [])
theorem t38064_ok : checkTreeNode 11 72 8 [3,0,5,7,1,0,2,0,6,4] [] [] t38064 = true := by
  decide +kernel
def t38063 : CertTree := (.conflictDup 0 2 8 10)
theorem t38063_ok : checkTreeNode 11 72 8 [3,7,5,0,1,0,2,0,6,4] [] [] t38063 = true := by
  decide +kernel
def t38062 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t38062_ok : checkTreeNode 11 72 8 [3,0,5,0,1,0,2,0,6,4] [7] [] t38062 = true := by
  decide +kernel
def t38061 : CertTree := (.conflictDup 1 3 8 10)
theorem t38061_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,2,0,7,4] [] [] t38061 = true := by
  decide +kernel
def t38060 : CertTree := (.conflictDup 0 2 6 8)
theorem t38060_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,2,7,0,4] [] [] t38060 = true := by
  decide +kernel
def t38059 : CertTree := (.conflictDup 0 2 5 7)
theorem t38059_ok : checkTreeNode 11 72 8 [3,6,5,0,1,7,2,0,0,4] [] [] t38059 = true := by
  decide +kernel
def t38058 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t38058_ok : checkTreeNode 11 72 8 [3,6,5,7,1,0,2,0,0,4] [] [] t38058 = true := by
  decide +kernel
def t38057 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38057_ok : checkTreeNode 11 72 8 [3,6,5,0,1,0,2,0,0,4] [7] [] t38057 = true := by
  decide +kernel
def t38056 : CertTree := (.dual 4 [(1,p 0x78e628b1c318818c2),(1,p 0x1618c6)] [])
theorem t38056_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,2,7,6,4] [] [] t38056 = true := by
  decide +kernel
def t38055 : CertTree := (.conflictDup 4 7 8 10)
theorem t38055_ok : checkTreeNode 11 72 8 [3,5,0,0,1,7,2,0,6,4] [] [] t38055 = true := by
  decide +kernel
def t38054 : CertTree := (.conflictDup 0 2 3 5)
theorem t38054_ok : checkTreeNode 11 72 8 [3,5,0,7,1,0,2,0,6,4] [] [] t38054 = true := by
  decide +kernel
def t38053 : CertTree := (.advance 0 2 t69890)
theorem t38053_ok : checkTreeNode 11 72 8 [3,5,7,0,1,0,2,0,6,4] [] [] t38053 = true := by
  dsimp only [t38053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t69890_ok]
  decide +kernel
def t38052 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t38052_ok : checkTreeNode 11 72 8 [3,5,0,0,1,0,2,0,6,4] [7] [] t38052 = true := by
  decide +kernel
def t38051 : CertTree := (.conflictDup 1 3 8 10)
theorem t38051_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,2,0,7,4] [] [] t38051 = true := by
  decide +kernel
def t38050 : CertTree := (.dual 6 [(1,p 0x2a5250292722418a2c520c2904)] [])
theorem t38050_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,2,7,0,4] [] [] t38050 = true := by
  decide +kernel
def t38049 : CertTree := (.conflictDup 0 2 4 6)
theorem t38049_ok : checkTreeNode 11 72 8 [3,5,6,0,1,7,2,0,0,4] [] [] t38049 = true := by
  decide +kernel
def t38048 : CertTree := (.conflictDup 0 2 3 5)
theorem t38048_ok : checkTreeNode 11 72 8 [3,5,6,7,1,0,2,0,0,4] [] [] t38048 = true := by
  decide +kernel
def t38047 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t38047_ok : checkTreeNode 11 72 8 [3,5,6,0,1,0,2,0,0,4] [7] [] t38047 = true := by
  decide +kernel
def t18165 : CertTree := (.conflictDup 6 8 8 10)
theorem t18165_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,2,6,5,3] [] [] t18165 = true := by
  decide +kernel
def t18164 : CertTree := (.conflictDup 5 7 8 10)
theorem t18164_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,2,0,5,3] [] [] t18164 = true := by
  decide +kernel
def t18163 : CertTree := (.advance 3 5 t38167)
theorem t18163_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,2,0,5,3] [] [] t18163 = true := by
  dsimp only [t18163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38167_ok]
  decide +kernel
def t18162 : CertTree := (.branch false t38162 [(1,t38163),(3,t38164),(5,t38165),(7,t38166)])
theorem t18162_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,2,0,5,3] [] [] t18162 = true := by
  dsimp only [t18162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38162_ok,t38163_ok,t38164_ok,t38165_ok,t38166_ok]
  decide +kernel
def t18161 : CertTree := (.branch false t38157 [(2,t38158),(3,t38159),(5,t38160),(7,t38161)])
theorem t18161_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,2,0,5,3] [] [] t18161 = true := by
  dsimp only [t18161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38157_ok,t38158_ok,t38159_ok,t38160_ok,t38161_ok]
  decide +kernel
def t18160 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18160_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,2,0,5,3] [6] [] t18160 = true := by
  decide +kernel
def t18159 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18159_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,2,5,6,3] [] [] t18159 = true := by
  decide +kernel
def t18158 : CertTree := (.conflictDup 4 6 6 8)
theorem t18158_ok : checkTreeNode 11 72 7 [4,0,0,0,1,6,2,5,0,3] [] [] t18158 = true := by
  decide +kernel
def t18157 : CertTree := (.conflictDup 3 5 6 8)
theorem t18157_ok : checkTreeNode 11 72 7 [4,0,0,6,1,0,2,5,0,3] [] [] t18157 = true := by
  decide +kernel
def t18156 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18156_ok : checkTreeNode 11 72 7 [4,0,6,0,1,0,2,5,0,3] [] [] t18156 = true := by
  decide +kernel
def t18155 : CertTree := (.advance 6 8 t38156)
theorem t18155_ok : checkTreeNode 11 72 7 [4,6,0,0,1,0,2,5,0,3] [] [] t18155 = true := by
  dsimp only [t18155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38156_ok]
  decide +kernel
def t18154 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18154_ok : checkTreeNode 11 72 7 [4,0,0,0,1,0,2,5,0,3] [6] [] t18154 = true := by
  decide +kernel
def t18153 : CertTree := (.branch false t38151 [(1,t38152),(3,t38153),(5,t38154),(7,t38155)])
theorem t18153_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,2,0,6,3] [] [] t18153 = true := by
  dsimp only [t18153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38151_ok,t38152_ok,t38153_ok,t38154_ok,t38155_ok]
  decide +kernel
def t18152 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18152_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,2,6,0,3] [] [] t18152 = true := by
  decide +kernel
def t18151 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18151_ok : checkTreeNode 11 72 7 [4,0,5,0,1,6,2,0,0,3] [] [] t18151 = true := by
  decide +kernel
def t18150 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t18150_ok : checkTreeNode 11 72 7 [4,0,5,6,1,0,2,0,0,3] [] [] t18150 = true := by
  decide +kernel
def t18149 : CertTree := (.branch false t38146 [(3,t38147),(5,t38148),(7,t38149),(8,t38150)])
theorem t18149_ok : checkTreeNode 11 72 7 [4,6,5,0,1,0,2,0,0,3] [] [] t18149 = true := by
  dsimp only [t18149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38146_ok,t38147_ok,t38148_ok,t38149_ok,t38150_ok]
  decide +kernel
def t18148 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18148_ok : checkTreeNode 11 72 7 [4,0,5,0,1,0,2,0,0,3] [6] [] t18148 = true := by
  decide +kernel
def t18147 : CertTree := (.conflictDup 0 2 8 10)
theorem t18147_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,2,0,6,3] [] [] t18147 = true := by
  decide +kernel
def t18146 : CertTree := (.branch false t38141 [(2,t38142),(3,t38143),(5,t38144),(8,t38145)])
theorem t18146_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,2,6,0,3] [] [] t18146 = true := by
  dsimp only [t18146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38141_ok,t38142_ok,t38143_ok,t38144_ok,t38145_ok]
  decide +kernel
def t18145 : CertTree := (.conflictDup 0 2 4 7)
theorem t18145_ok : checkTreeNode 11 72 7 [4,5,0,0,1,6,2,0,0,3] [] [] t18145 = true := by
  decide +kernel
def t18144 : CertTree := (.advance 3 5 t38140)
theorem t18144_ok : checkTreeNode 11 72 7 [4,5,0,6,1,0,2,0,0,3] [] [] t18144 = true := by
  dsimp only [t18144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38140_ok]
  decide +kernel
def t18143 : CertTree := (.branch false t38135 [(3,t38136),(5,t38137),(7,t38138),(8,t38139)])
theorem t18143_ok : checkTreeNode 11 72 7 [4,5,6,0,1,0,2,0,0,3] [] [] t18143 = true := by
  dsimp only [t18143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38135_ok,t38136_ok,t38137_ok,t38138_ok,t38139_ok]
  decide +kernel
def t18142 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t18142_ok : checkTreeNode 11 72 7 [4,5,0,0,1,0,2,0,0,3] [6] [] t18142 = true := by
  decide +kernel
def t18051 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18051_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,2,6,5,4] [] [] t18051 = true := by
  decide +kernel
def t18050 : CertTree := (.conflictDup 4 7 8 10)
theorem t18050_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,2,0,5,4] [] [] t18050 = true := by
  decide +kernel
def t18049 : CertTree := (.advance 3 5 t38073)
theorem t18049_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,2,0,5,4] [] [] t18049 = true := by
  dsimp only [t18049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38073_ok]
  decide +kernel
def t18048 : CertTree := (.branch false t38068 [(1,t38069),(3,t38070),(5,t38071),(7,t38072)])
theorem t18048_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,2,0,5,4] [] [] t18048 = true := by
  dsimp only [t18048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38068_ok,t38069_ok,t38070_ok,t38071_ok,t38072_ok]
  decide +kernel
def t18047 : CertTree := (.conflictDup 0 2 8 10)
theorem t18047_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,2,0,5,4] [] [] t18047 = true := by
  decide +kernel
def t18046 : CertTree := (.dual 30 [(1,p 0xa94839520c51e6962882),(2,p 0xa9483911cc51a5922082),(2,p 0x14840f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t18046_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,2,0,5,4] [6] [] t18046 = true := by
  decide +kernel
def t18045 : CertTree := (.dual 10001 [(1667,p 0xf1cc51658e1882),(1666,p 0xd18c51638a1082)] [])
theorem t18045_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,2,5,6,4] [] [] t18045 = true := by
  decide +kernel
def t18044 : CertTree := (.conflictDup 4 6 6 8)
theorem t18044_ok : checkTreeNode 11 72 7 [3,0,0,0,1,6,2,5,0,4] [] [] t18044 = true := by
  decide +kernel
def t18043 : CertTree := (.conflictDup 3 5 6 8)
theorem t18043_ok : checkTreeNode 11 72 7 [3,0,0,6,1,0,2,5,0,4] [] [] t18043 = true := by
  decide +kernel
def t18042 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18042_ok : checkTreeNode 11 72 7 [3,0,6,0,1,0,2,5,0,4] [] [] t18042 = true := by
  decide +kernel
def t18041 : CertTree := (.advance 6 8 t38067)
theorem t18041_ok : checkTreeNode 11 72 7 [3,6,0,0,1,0,2,5,0,4] [] [] t18041 = true := by
  dsimp only [t18041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38067_ok]
  decide +kernel
def t18040 : CertTree := (.dual 30 [(1,p 0x15292814939520c51e6962882),(2,p 0x1529281493911cc51a5922082),(2,p 0xa94940f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18040_ok : checkTreeNode 11 72 7 [3,0,0,0,1,0,2,5,0,4] [6] [] t18040 = true := by
  decide +kernel
def t18039 : CertTree := (.branch false t38062 [(1,t38063),(3,t38064),(5,t38065),(7,t38066)])
theorem t18039_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,2,0,6,4] [] [] t18039 = true := by
  dsimp only [t18039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38062_ok,t38063_ok,t38064_ok,t38065_ok,t38066_ok]
  decide +kernel
def t18038 : CertTree := (.dual 6 [(1,p 0xa94940a49c890628b1483161882)] [])
theorem t18038_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,2,6,0,4] [] [] t18038 = true := by
  decide +kernel
def t18037 : CertTree := (.dual 9998 [(769,p 0xaaa520e290614828f1c831a2882),(769,p 0x1521080e1082),(385,p 0x29290a1082)] [])
theorem t18037_ok : checkTreeNode 11 72 7 [3,0,5,0,1,6,2,0,0,4] [] [] t18037 = true := by
  decide +kernel
def t18036 : CertTree := (.dual 9 [(1,p 0x555290722418a20c4162882),(1,p 0x94a41084)] [])
theorem t18036_ok : checkTreeNode 11 72 7 [3,0,5,6,1,0,2,0,0,4] [] [] t18036 = true := by
  decide +kernel
def t18035 : CertTree := (.branch false t38057 [(3,t38058),(5,t38059),(7,t38060),(8,t38061)])
theorem t18035_ok : checkTreeNode 11 72 7 [3,6,5,0,1,0,2,0,0,4] [] [] t18035 = true := by
  dsimp only [t18035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38057_ok,t38058_ok,t38059_ok,t38060_ok,t38061_ok]
  decide +kernel
def t18034 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t18034_ok : checkTreeNode 11 72 7 [3,0,5,0,1,0,2,0,0,4] [6] [] t18034 = true := by
  decide +kernel
def t18033 : CertTree := (.branch false t38052 [(2,t38053),(3,t38054),(5,t38055),(7,t38056)])
theorem t18033_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,2,0,6,4] [] [] t18033 = true := by
  dsimp only [t18033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38052_ok,t38053_ok,t38054_ok,t38055_ok,t38056_ok]
  decide +kernel
def t18032 : CertTree := (.conflictDup 0 2 6 8)
theorem t18032_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,2,6,0,4] [] [] t18032 = true := by
  decide +kernel
def t18031 : CertTree := (.conflictDup 0 2 5 7)
theorem t18031_ok : checkTreeNode 11 72 7 [3,5,0,0,1,6,2,0,0,4] [] [] t18031 = true := by
  decide +kernel
def t18030 : CertTree := (.dual 9997 [(588,p 0xaaa520e4c831441882c518828c2),(588,p 0xaaa520e44731439882c518820c2),(2353,p 0x4a52)] [])
theorem t18030_ok : checkTreeNode 11 72 7 [3,5,0,6,1,0,2,0,0,4] [] [] t18030 = true := by
  decide +kernel
def t18029 : CertTree := (.branch false t38047 [(3,t38048),(5,t38049),(7,t38050),(8,t38051)])
theorem t18029_ok : checkTreeNode 11 72 7 [3,5,6,0,1,0,2,0,0,4] [] [] t18029 = true := by
  dsimp only [t18029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t38047_ok,t38048_ok,t38049_ok,t38050_ok,t38051_ok]
  decide +kernel
def t18028 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f34518828c2),(2,p 0x1554a41c88e628d2c418820c2),(2,p 0x54a42078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t18028_ok : checkTreeNode 11 72 7 [3,5,0,0,1,0,2,0,0,4] [6] [] t18028 = true := by
  decide +kernel
def t6545 : CertTree := (.branch false t18160 [(1,t18161),(2,t18162),(3,t18163),(5,t18164),(7,t18165)])
theorem t6545_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,2,0,5,3] [] [] t6545 = true := by
  dsimp only [t6545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18160_ok,t18161_ok,t18162_ok,t18163_ok,t18164_ok,t18165_ok]
  decide +kernel
def t6544 : CertTree := (.branch false t18154 [(1,t18155),(2,t18156),(3,t18157),(5,t18158),(8,t18159)])
theorem t6544_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,2,5,0,3] [] [] t6544 = true := by
  dsimp only [t6544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18154_ok,t18155_ok,t18156_ok,t18157_ok,t18158_ok,t18159_ok]
  decide +kernel
def t6543 : CertTree := (.dual 10004 [(702,p 0x1554a41c520c29052279a2882),(44,p 0x1554a41c520c29051e38e1882),(87,p 0x551210710830841438e1882),(1185,p 0xa4a438a1082)] [])
theorem t6543_ok : checkTreeNode 11 72 6 [4,0,0,0,1,5,2,0,0,3] [] [] t6543 = true := by
  decide +kernel
def t6542 : CertTree := (.dual 10002 [(154,p 0x1554a41ca94628a3107962882),(923,p 0x1554a41c89062873105962882),(154,p 0x55121070a1082),(1077,p 0x94a41084)] [])
theorem t6542_ok : checkTreeNode 11 72 6 [4,0,0,5,1,0,2,0,0,3] [] [] t6542 = true := by
  decide +kernel
def t6541 : CertTree := (.branch false t18148 [(1,t18149),(3,t18150),(5,t18151),(7,t18152),(8,t18153)])
theorem t6541_ok : checkTreeNode 11 72 6 [4,0,5,0,1,0,2,0,0,3] [] [] t6541 = true := by
  dsimp only [t6541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18148_ok,t18149_ok,t18150_ok,t18151_ok,t18152_ok,t18153_ok]
  decide +kernel
def t6540 : CertTree := (.branch false t18142 [(2,t18143),(3,t18144),(5,t18145),(7,t18146),(8,t18147)])
theorem t6540_ok : checkTreeNode 11 72 6 [4,5,0,0,1,0,2,0,0,3] [] [] t6540 = true := by
  dsimp only [t6540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18142_ok,t18143_ok,t18144_ok,t18145_ok,t18146_ok,t18147_ok]
  decide +kernel
def t6539 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e6962882),(2,p 0x2aa9483911cc51a5922082),(2,p 0xa94840f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t6539_ok : checkTreeNode 11 72 6 [4,0,0,0,1,0,2,0,0,3] [5] [] t6539 = true := by
  decide +kernel
def t6482 : CertTree := (.branch false t18046 [(1,t18047),(2,t18048),(3,t18049),(5,t18050),(7,t18051)])
theorem t6482_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,2,0,5,4] [] [] t6482 = true := by
  dsimp only [t6482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18046_ok,t18047_ok,t18048_ok,t18049_ok,t18050_ok,t18051_ok]
  decide +kernel
def t6481 : CertTree := (.branch false t18040 [(1,t18041),(2,t18042),(3,t18043),(5,t18044),(8,t18045)])
theorem t6481_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,2,5,0,4] [] [] t6481 = true := by
  dsimp only [t6481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18040_ok,t18041_ok,t18042_ok,t18043_ok,t18044_ok,t18045_ok]
  decide +kernel
def t6480 : CertTree := (.dual 10004 [(702,p 0x1554a41c520c29052279a2882),(44,p 0x1554a41c520c29051e38e1882),(87,p 0x551210710830841438e1882),(1185,p 0xa4a438a1082)] [])
theorem t6480_ok : checkTreeNode 11 72 6 [3,0,0,0,1,5,2,0,0,4] [] [] t6480 = true := by
  decide +kernel
def t6479 : CertTree := (.dual 10002 [(154,p 0x1554a41ca94628a3107962882),(923,p 0x1554a41c89062873105962882),(154,p 0x55121070a1082),(1077,p 0x94a41084)] [])
theorem t6479_ok : checkTreeNode 11 72 6 [3,0,0,5,1,0,2,0,0,4] [] [] t6479 = true := by
  decide +kernel
def t6478 : CertTree := (.branch false t18034 [(1,t18035),(3,t18036),(5,t18037),(7,t18038),(8,t18039)])
theorem t6478_ok : checkTreeNode 11 72 6 [3,0,5,0,1,0,2,0,0,4] [] [] t6478 = true := by
  dsimp only [t6478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18034_ok,t18035_ok,t18036_ok,t18037_ok,t18038_ok,t18039_ok]
  decide +kernel
def t6477 : CertTree := (.branch false t18028 [(2,t18029),(3,t18030),(5,t18031),(7,t18032),(8,t18033)])
theorem t6477_ok : checkTreeNode 11 72 6 [3,5,0,0,1,0,2,0,0,4] [] [] t6477 = true := by
  dsimp only [t6477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18028_ok,t18029_ok,t18030_ok,t18031_ok,t18032_ok,t18033_ok]
  decide +kernel
def t6476 : CertTree := (.dual 30 [(1,p 0x2aa94839520c51e6962882),(2,p 0x2aa9483911cc51a5922082),(2,p 0xa94840f18c51638e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t6476_ok : checkTreeNode 11 72 6 [3,0,0,0,1,0,2,0,0,4] [5] [] t6476 = true := by
  decide +kernel
def t1846 : CertTree := (.branch false t6539 [(1,t6540),(2,t6541),(3,t6542),(5,t6543),(7,t6544),(8,t6545)])
theorem t1846_ok : checkTreeNode 11 72 5 [4,0,0,0,1,0,2,0,0,3] [] [] t1846 = true := by
  dsimp only [t1846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6539_ok,t6540_ok,t6541_ok,t6542_ok,t6543_ok,t6544_ok,t6545_ok]
  decide +kernel
def t1845 : CertTree := (.dual 30 [(1,p 0x55529072a418a3cd2cb),(2,p 0x555290722398a34b249),(2,p 0x1529081e318a2c71c7),(1,p 0x1494863182108145),(9,p 0x3)] [])
theorem t1845_ok : checkTreeNode 11 72 5 [0,0,0,0,1,0,2,0,0,3] [4] [] t1845 = true := by
  decide +kernel
def t1820 : CertTree := (.branch false t6476 [(1,t6477),(2,t6478),(3,t6479),(5,t6480),(7,t6481),(8,t6482)])
theorem t1820_ok : checkTreeNode 11 72 5 [3,0,0,0,1,0,2,0,0,4] [] [] t1820 = true := by
  dsimp only [t1820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6476_ok,t6477_ok,t6478_ok,t6479_ok,t6480_ok,t6481_ok,t6482_ok]
  decide +kernel
end Pure11L72
