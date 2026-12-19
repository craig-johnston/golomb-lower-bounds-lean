import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226080 : CertTree := (.conflictDup 1 5 7 10)
theorem t226080_ok : checkTreeNode 11 72 16 [1,6,3,15,2,11,5,14,8,4] [] [] t226080 = true := by
  decide +kernel
def t226079 : CertTree := (.dual 4 [(1,p 0x162906)] [])
theorem t226079_ok : checkTreeNode 11 72 16 [1,6,3,0,2,11,5,14,8,4] [15] [] t226079 = true := by
  decide +kernel
def t226078 : CertTree := (.conflictDup 3 5 7 9)
theorem t226078_ok : checkTreeNode 11 72 16 [1,5,3,15,2,11,12,7,10,4] [] [] t226078 = true := by
  decide +kernel
def t226077 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226077_ok : checkTreeNode 11 72 16 [1,5,3,0,2,11,12,7,10,4] [15] [] t226077 = true := by
  decide +kernel
def t226076 : CertTree := (.conflictDup 0 5 7 10)
theorem t226076_ok : checkTreeNode 11 72 16 [1,5,3,15,2,11,7,12,10,4] [] [] t226076 = true := by
  decide +kernel
def t226075 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t226075_ok : checkTreeNode 11 72 16 [1,5,3,0,2,11,7,12,10,4] [15] [] t226075 = true := by
  decide +kernel
def t220857 : CertTree := (.conflictDup 1 4 7 10)
theorem t220857_ok : checkTreeNode 11 72 15 [1,6,3,14,2,13,5,11,8,4] [] [] t220857 = true := by
  decide +kernel
def t220856 : CertTree := (.dual 6 [(1,p 0x58a41842082102)] [])
theorem t220856_ok : checkTreeNode 11 72 15 [1,6,3,0,2,13,5,11,8,4] [14] [] t220856 = true := by
  decide +kernel
def t220855 : CertTree := (.branch false t226079 [(3,t226080)])
theorem t220855_ok : checkTreeNode 11 72 15 [1,6,3,0,2,11,5,14,8,4] [] [] t220855 = true := by
  dsimp only [t220855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226079_ok,t226080_ok]
  decide +kernel
def t220854 : CertTree := (.conflictDup 3 5 5 7)
theorem t220854_ok : checkTreeNode 11 72 15 [1,6,3,14,2,11,5,0,8,4] [] [] t220854 = true := by
  decide +kernel
def t220853 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t220853_ok : checkTreeNode 11 72 15 [1,6,3,0,2,11,5,0,8,4] [14] [] t220853 = true := by
  decide +kernel
def t220852 : CertTree := (.conflictDup 5 7 7 9)
theorem t220852_ok : checkTreeNode 11 72 15 [1,8,3,0,2,5,14,13,6,4] [] [] t220852 = true := by
  decide +kernel
def t220851 : CertTree := (.conflictDup 2 5 7 9)
theorem t220851_ok : checkTreeNode 11 72 15 [1,8,3,14,2,5,0,13,6,4] [] [] t220851 = true := by
  decide +kernel
def t220850 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t220850_ok : checkTreeNode 11 72 15 [1,8,3,0,2,5,0,13,6,4] [14] [] t220850 = true := by
  decide +kernel
def t220849 : CertTree := (.conflictDup 4 7 7 9)
theorem t220849_ok : checkTreeNode 11 72 15 [1,8,3,0,2,5,13,14,6,4] [] [] t220849 = true := by
  decide +kernel
def t220848 : CertTree := (.dual 4 [(1,p 0x4a10),(2,p 0x4210)] [])
theorem t220848_ok : checkTreeNode 11 72 15 [1,8,3,14,2,5,13,0,6,4] [] [] t220848 = true := by
  decide +kernel
def t220847 : CertTree := (.dual 2 [(1,p 0x2908)] [])
theorem t220847_ok : checkTreeNode 11 72 15 [1,8,3,0,2,5,13,0,6,4] [14] [] t220847 = true := by
  decide +kernel
def t220846 : CertTree := (.branch false t226077 [(3,t226078)])
theorem t220846_ok : checkTreeNode 11 72 15 [1,5,3,0,2,11,12,7,10,4] [] [] t220846 = true := by
  dsimp only [t220846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226077_ok,t226078_ok]
  decide +kernel
def t220845 : CertTree := (.conflictDup 1 4 7 10)
theorem t220845_ok : checkTreeNode 11 72 15 [1,5,3,14,2,10,13,7,11,4] [] [] t220845 = true := by
  decide +kernel
def t220844 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220844_ok : checkTreeNode 11 72 15 [1,5,3,0,2,10,13,7,11,4] [14] [] t220844 = true := by
  decide +kernel
def t220843 : CertTree := (.conflictDup 2 4 8 10)
theorem t220843_ok : checkTreeNode 11 72 15 [1,5,3,14,2,10,11,7,13,4] [] [] t220843 = true := by
  decide +kernel
def t220842 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220842_ok : checkTreeNode 11 72 15 [1,5,3,0,2,10,11,7,13,4] [14] [] t220842 = true := by
  decide +kernel
def t220841 : CertTree := (.branch false t226075 [(3,t226076)])
theorem t220841_ok : checkTreeNode 11 72 15 [1,5,3,0,2,11,7,12,10,4] [] [] t220841 = true := by
  dsimp only [t220841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226075_ok,t226076_ok]
  decide +kernel
def t220840 : CertTree := (.conflictDup 3 5 8 10)
theorem t220840_ok : checkTreeNode 11 72 15 [1,5,3,14,2,11,7,10,12,4] [] [] t220840 = true := by
  decide +kernel
def t220839 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220839_ok : checkTreeNode 11 72 15 [1,5,3,0,2,11,7,10,12,4] [14] [] t220839 = true := by
  decide +kernel
def t220838 : CertTree := (.conflictDup 1 5 7 9)
theorem t220838_ok : checkTreeNode 11 72 15 [1,5,3,14,2,10,7,13,11,4] [] [] t220838 = true := by
  decide +kernel
def t220837 : CertTree := (.dual 30 [(1,p 0x78c41852082902),(2,p 0x68a41842082102),(2,p 0x2908),(1,p 0x2108)] [])
theorem t220837_ok : checkTreeNode 11 72 15 [1,5,3,0,2,10,7,13,11,4] [14] [] t220837 = true := by
  decide +kernel
def t208926 : CertTree := (.branch false t220856 [(3,t220857)])
theorem t208926_ok : checkTreeNode 11 72 14 [1,6,3,0,2,13,5,11,8,4] [] [] t208926 = true := by
  dsimp only [t208926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220856_ok,t220857_ok]
  decide +kernel
def t208925 : CertTree := (.conflictDup 0 4 7 10)
theorem t208925_ok : checkTreeNode 11 72 14 [1,6,3,13,2,0,5,11,8,4] [] [] t208925 = true := by
  decide +kernel
def t208924 : CertTree := (.dual 5 [(1,p 0x1e398a2c520c2104)] [])
theorem t208924_ok : checkTreeNode 11 72 14 [1,6,3,0,2,0,5,11,8,4] [13] [] t208924 = true := by
  decide +kernel
def t208923 : CertTree := (.branch false t220853 [(3,t220854),(7,t220855)])
theorem t208923_ok : checkTreeNode 11 72 14 [1,6,3,0,2,11,5,0,8,4] [] [] t208923 = true := by
  dsimp only [t208923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220853_ok,t220854_ok,t220855_ok]
  decide +kernel
def t208922 : CertTree := (.branch false t220850 [(3,t220851),(6,t220852)])
theorem t208922_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,0,13,6,4] [] [] t208922 = true := by
  dsimp only [t208922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220850_ok,t220851_ok,t220852_ok]
  decide +kernel
def t208921 : CertTree := (.branch false t220847 [(3,t220848),(7,t220849)])
theorem t208921_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,13,0,6,4] [] [] t208921 = true := by
  dsimp only [t208921, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220847_ok,t220848_ok,t220849_ok]
  decide +kernel
def t208920 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t208920_ok : checkTreeNode 11 72 14 [1,8,3,13,2,5,0,0,6,4] [] [] t208920 = true := by
  decide +kernel
def t208919 : CertTree := (.dual 9998 [(714,p 0x2aa94730a39478e41862083102),(715,p 0x4a10)] [])
theorem t208919_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,0,0,6,4] [13] [] t208919 = true := by
  decide +kernel
def t208918 : CertTree := (.conflictDup 4 7 7 10)
theorem t208918_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,13,6,10,4] [] [] t208918 = true := by
  decide +kernel
def t208917 : CertTree := (.conflictDup 3 6 7 10)
theorem t208917_ok : checkTreeNode 11 72 14 [1,8,3,13,2,5,0,6,10,4] [] [] t208917 = true := by
  decide +kernel
def t208916 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t208916_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,0,6,10,4] [13] [] t208916 = true := by
  decide +kernel
def t208915 : CertTree := (.conflictDup 4 7 8 10)
theorem t208915_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,10,6,13,4] [] [] t208915 = true := by
  decide +kernel
def t208914 : CertTree := (.conflictDup 2 4 6 8)
theorem t208914_ok : checkTreeNode 11 72 14 [1,8,3,13,2,5,10,6,0,4] [] [] t208914 = true := by
  decide +kernel
def t208913 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t208913_ok : checkTreeNode 11 72 14 [1,8,3,0,2,5,10,6,0,4] [13] [] t208913 = true := by
  decide +kernel
def t208912 : CertTree := (.conflictDup 5 7 7 10)
theorem t208912_ok : checkTreeNode 11 72 14 [1,5,3,0,2,13,10,12,7,4] [] [] t208912 = true := by
  decide +kernel
def t208911 : CertTree := (.conflictDup 1 5 7 10)
theorem t208911_ok : checkTreeNode 11 72 14 [1,5,3,13,2,0,10,12,7,4] [] [] t208911 = true := by
  decide +kernel
def t208910 : CertTree := (.dual 2 [(1,p 0x1a318a)] [])
theorem t208910_ok : checkTreeNode 11 72 14 [1,5,3,0,2,0,10,12,7,4] [13] [] t208910 = true := by
  decide +kernel
def t208909 : CertTree := (.advance 8 10 t220846)
theorem t208909_ok : checkTreeNode 11 72 14 [1,5,3,0,2,11,12,7,10,4] [] [] t208909 = true := by
  dsimp only [t208909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220846_ok]
  decide +kernel
def t208908 : CertTree := (.branch false t220844 [(3,t220845)])
theorem t208908_ok : checkTreeNode 11 72 14 [1,5,3,0,2,10,13,7,11,4] [] [] t208908 = true := by
  dsimp only [t208908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220844_ok,t220845_ok]
  decide +kernel
def t208907 : CertTree := (.conflictDup 3 5 8 10)
theorem t208907_ok : checkTreeNode 11 72 14 [1,5,3,13,2,10,0,7,11,4] [] [] t208907 = true := by
  decide +kernel
def t208906 : CertTree := (.dual 10 [(1,p 0x990730839468c41852082902)] [])
theorem t208906_ok : checkTreeNode 11 72 14 [1,5,3,0,2,10,0,7,11,4] [13] [] t208906 = true := by
  decide +kernel
def t208905 : CertTree := (.branch false t220842 [(3,t220843)])
theorem t208905_ok : checkTreeNode 11 72 14 [1,5,3,0,2,10,11,7,13,4] [] [] t208905 = true := by
  dsimp only [t208905, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220842_ok,t220843_ok]
  decide +kernel
def t208904 : CertTree := (.conflictDup 2 5 6 8)
theorem t208904_ok : checkTreeNode 11 72 14 [1,5,3,13,2,10,11,7,0,4] [] [] t208904 = true := by
  decide +kernel
def t208903 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t208903_ok : checkTreeNode 11 72 14 [1,5,3,0,2,10,11,7,0,4] [13] [] t208903 = true := by
  decide +kernel
def t208902 : CertTree := (.advance 8 10 t220841)
theorem t208902_ok : checkTreeNode 11 72 14 [1,5,3,0,2,11,7,12,10,4] [] [] t208902 = true := by
  dsimp only [t208902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220841_ok]
  decide +kernel
def t208901 : CertTree := (.branch false t220839 [(3,t220840)])
theorem t208901_ok : checkTreeNode 11 72 14 [1,5,3,0,2,11,7,10,12,4] [] [] t208901 = true := by
  dsimp only [t208901, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220839_ok,t220840_ok]
  decide +kernel
def t208900 : CertTree := (.branch false t220837 [(3,t220838)])
theorem t208900_ok : checkTreeNode 11 72 14 [1,5,3,0,2,10,7,13,11,4] [] [] t208900 = true := by
  dsimp only [t208900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220837_ok,t220838_ok]
  decide +kernel
def t208899 : CertTree := (.conflictDup 3 5 8 10)
theorem t208899_ok : checkTreeNode 11 72 14 [1,5,3,13,2,10,7,0,11,4] [] [] t208899 = true := by
  decide +kernel
def t208898 : CertTree := (.dual 6 [(1,p 0x54941c58a41842082102)] [])
theorem t208898_ok : checkTreeNode 11 72 14 [1,5,3,0,2,10,7,0,11,4] [13] [] t208898 = true := by
  decide +kernel
def t208897 : CertTree := (.conflictDup 5 7 8 10)
theorem t208897_ok : checkTreeNode 11 72 14 [1,5,3,0,2,10,7,11,13,4] [] [] t208897 = true := by
  decide +kernel
def t208896 : CertTree := (.conflictDup 2 5 6 8)
theorem t208896_ok : checkTreeNode 11 72 14 [1,5,3,13,2,10,7,11,0,4] [] [] t208896 = true := by
  decide +kernel
def t208895 : CertTree := (.dual 11 [(1,p 0x54a4a068c41862082902)] [])
theorem t208895_ok : checkTreeNode 11 72 14 [1,5,3,0,2,10,7,11,0,4] [13] [] t208895 = true := by
  decide +kernel
def t186160 : CertTree := (.branch false t208924 [(3,t208925),(5,t208926)])
theorem t186160_ok : checkTreeNode 11 72 13 [1,6,3,0,2,0,5,11,8,4] [] [] t186160 = true := by
  dsimp only [t186160, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208924_ok,t208925_ok,t208926_ok]
  decide +kernel
def t186159 : CertTree := (.advance 4 6 t208923)
theorem t186159_ok : checkTreeNode 11 72 13 [1,6,3,0,2,11,5,0,8,4] [] [] t186159 = true := by
  dsimp only [t186159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208923_ok]
  decide +kernel
def t186158 : CertTree := (.conflictDup 4 7 7 9)
theorem t186158_ok : checkTreeNode 11 72 13 [1,6,3,0,2,12,5,8,11,4] [] [] t186158 = true := by
  decide +kernel
def t186157 : CertTree := (.conflictDup 2 4 8 10)
theorem t186157_ok : checkTreeNode 11 72 13 [1,6,3,12,2,0,5,8,11,4] [] [] t186157 = true := by
  decide +kernel
def t186156 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186156_ok : checkTreeNode 11 72 13 [1,6,3,0,2,0,5,8,11,4] [12] [] t186156 = true := by
  decide +kernel
def t186155 : CertTree := (.branch false t208919 [(3,t208920),(6,t208921),(7,t208922)])
theorem t186155_ok : checkTreeNode 11 72 13 [1,8,3,0,2,5,0,0,6,4] [] [] t186155 = true := by
  dsimp only [t186155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208919_ok,t208920_ok,t208921_ok,t208922_ok]
  decide +kernel
def t186154 : CertTree := (.branch false t208916 [(3,t208917),(6,t208918)])
theorem t186154_ok : checkTreeNode 11 72 13 [1,8,3,0,2,5,0,6,10,4] [] [] t186154 = true := by
  dsimp only [t186154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208916_ok,t208917_ok,t208918_ok]
  decide +kernel
def t186153 : CertTree := (.branch false t208913 [(3,t208914),(8,t208915)])
theorem t186153_ok : checkTreeNode 11 72 13 [1,8,3,0,2,5,10,6,0,4] [] [] t186153 = true := by
  dsimp only [t186153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208913_ok,t208914_ok,t208915_ok]
  decide +kernel
def t186152 : CertTree := (.branch false t208910 [(3,t208911),(5,t208912)])
theorem t186152_ok : checkTreeNode 11 72 13 [1,5,3,0,2,0,10,12,7,4] [] [] t186152 = true := by
  dsimp only [t186152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208910_ok,t208911_ok,t208912_ok]
  decide +kernel
def t186151 : CertTree := (.dual 2 [(1,p 0x84202908)] [])
theorem t186151_ok : checkTreeNode 11 72 13 [1,5,3,0,2,12,10,0,7,4] [] [] t186151 = true := by
  decide +kernel
def t186150 : CertTree := (.dual 11 [(1,p 0x2a520e4473143188),(1,p 0x2a420e3c73143188)] [])
theorem t186150_ok : checkTreeNode 11 72 13 [1,5,3,12,2,0,10,0,7,4] [] [] t186150 = true := by
  decide +kernel
def t186149 : CertTree := (.dual 2 [(1,p 0x42103463142908)] [])
theorem t186149_ok : checkTreeNode 11 72 13 [1,5,3,0,2,0,10,0,7,4] [12] [] t186149 = true := by
  decide +kernel
def t186148 : CertTree := (.conflictDup 4 6 8 10)
theorem t186148_ok : checkTreeNode 11 72 13 [1,5,3,0,2,12,11,7,10,4] [] [] t186148 = true := by
  decide +kernel
def t186147 : CertTree := (.conflictDup 3 5 8 10)
theorem t186147_ok : checkTreeNode 11 72 13 [1,5,3,12,2,0,11,7,10,4] [] [] t186147 = true := by
  decide +kernel
def t186146 : CertTree := (.dual 10002 [(1667,p 0x1e398a2c520c2904),(1666,p 0x1a318a)] [])
theorem t186146_ok : checkTreeNode 11 72 13 [1,5,3,0,2,0,11,7,10,4] [12] [] t186146 = true := by
  decide +kernel
def t186145 : CertTree := (.advance 4 6 t208909)
theorem t186145_ok : checkTreeNode 11 72 13 [1,5,3,0,2,11,12,7,10,4] [] [] t186145 = true := by
  dsimp only [t186145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208909_ok]
  decide +kernel
def t186144 : CertTree := (.conflictDup 3 5 8 10)
theorem t186144_ok : checkTreeNode 11 72 13 [1,5,3,12,2,11,0,7,10,4] [] [] t186144 = true := by
  decide +kernel
def t186143 : CertTree := (.dual 10 [(1,p 0x890730839468c41852082902)] [])
theorem t186143_ok : checkTreeNode 11 72 13 [1,5,3,0,2,11,0,7,10,4] [12] [] t186143 = true := by
  decide +kernel
def t186142 : CertTree := (.conflictDup 5 7 7 10)
theorem t186142_ok : checkTreeNode 11 72 13 [1,5,3,0,2,12,10,7,11,4] [] [] t186142 = true := by
  decide +kernel
def t186141 : CertTree := (.conflictDup 2 4 8 10)
theorem t186141_ok : checkTreeNode 11 72 13 [1,5,3,12,2,0,10,7,11,4] [] [] t186141 = true := by
  decide +kernel
def t186140 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186140_ok : checkTreeNode 11 72 13 [1,5,3,0,2,0,10,7,11,4] [12] [] t186140 = true := by
  decide +kernel
def t186139 : CertTree := (.conflictDup 4 7 7 10)
theorem t186139_ok : checkTreeNode 11 72 13 [1,5,3,0,2,11,10,7,12,4] [] [] t186139 = true := by
  decide +kernel
def t186138 : CertTree := (.conflictDup 2 5 6 8)
theorem t186138_ok : checkTreeNode 11 72 13 [1,5,3,12,2,11,10,7,0,4] [] [] t186138 = true := by
  decide +kernel
def t186137 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t186137_ok : checkTreeNode 11 72 13 [1,5,3,0,2,11,10,7,0,4] [12] [] t186137 = true := by
  decide +kernel
def t186136 : CertTree := (.branch false t208906 [(3,t208907),(6,t208908)])
theorem t186136_ok : checkTreeNode 11 72 13 [1,5,3,0,2,10,0,7,11,4] [] [] t186136 = true := by
  dsimp only [t186136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208906_ok,t208907_ok,t208908_ok]
  decide +kernel
def t186135 : CertTree := (.branch false t208903 [(3,t208904),(8,t208905)])
theorem t186135_ok : checkTreeNode 11 72 13 [1,5,3,0,2,10,11,7,0,4] [] [] t186135 = true := by
  dsimp only [t186135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208903_ok,t208904_ok,t208905_ok]
  decide +kernel
def t186134 : CertTree := (.conflictDup 4 6 8 10)
theorem t186134_ok : checkTreeNode 11 72 13 [1,5,3,0,2,12,7,11,10,4] [] [] t186134 = true := by
  decide +kernel
def t186133 : CertTree := (.conflictDup 3 5 8 10)
theorem t186133_ok : checkTreeNode 11 72 13 [1,5,3,12,2,0,7,11,10,4] [] [] t186133 = true := by
  decide +kernel
def t186132 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186132_ok : checkTreeNode 11 72 13 [1,5,3,0,2,0,7,11,10,4] [12] [] t186132 = true := by
  decide +kernel
def t186131 : CertTree := (.advance 4 6 t208902)
theorem t186131_ok : checkTreeNode 11 72 13 [1,5,3,0,2,11,7,12,10,4] [] [] t186131 = true := by
  dsimp only [t186131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208902_ok]
  decide +kernel
def t186130 : CertTree := (.conflictDup 3 5 8 10)
theorem t186130_ok : checkTreeNode 11 72 13 [1,5,3,12,2,11,7,0,10,4] [] [] t186130 = true := by
  decide +kernel
def t186129 : CertTree := (.dual 4 [(1,p 0x112107162906),(2,p 0x4210)] [])
theorem t186129_ok : checkTreeNode 11 72 13 [1,5,3,0,2,11,7,0,10,4] [12] [] t186129 = true := by
  decide +kernel
def t186128 : CertTree := (.conflictDup 4 7 7 9)
theorem t186128_ok : checkTreeNode 11 72 13 [1,5,3,0,2,12,7,10,11,4] [] [] t186128 = true := by
  decide +kernel
def t186127 : CertTree := (.conflictDup 2 4 8 10)
theorem t186127_ok : checkTreeNode 11 72 13 [1,5,3,12,2,0,7,10,11,4] [] [] t186127 = true := by
  decide +kernel
def t186126 : CertTree := (.dual 30 [(1,p 0x54831478c41852082902),(2,p 0x44731468a41842082102),(2,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t186126_ok : checkTreeNode 11 72 13 [1,5,3,0,2,0,7,10,11,4] [12] [] t186126 = true := by
  decide +kernel
def t186125 : CertTree := (.advance 4 6 t208901)
theorem t186125_ok : checkTreeNode 11 72 13 [1,5,3,0,2,11,7,10,12,4] [] [] t186125 = true := by
  dsimp only [t186125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208901_ok]
  decide +kernel
def t186124 : CertTree := (.conflictDup 2 5 6 8)
theorem t186124_ok : checkTreeNode 11 72 13 [1,5,3,12,2,11,7,10,0,4] [] [] t186124 = true := by
  decide +kernel
def t186123 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t186123_ok : checkTreeNode 11 72 13 [1,5,3,0,2,11,7,10,0,4] [12] [] t186123 = true := by
  decide +kernel
def t186122 : CertTree := (.branch false t208898 [(3,t208899),(7,t208900)])
theorem t186122_ok : checkTreeNode 11 72 13 [1,5,3,0,2,10,7,0,11,4] [] [] t186122 = true := by
  dsimp only [t186122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208898_ok,t208899_ok,t208900_ok]
  decide +kernel
def t186121 : CertTree := (.branch false t208895 [(3,t208896),(8,t208897)])
theorem t186121_ok : checkTreeNode 11 72 13 [1,5,3,0,2,10,7,11,0,4] [] [] t186121 = true := by
  dsimp only [t186121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208895_ok,t208896_ok,t208897_ok]
  decide +kernel
def t154770 : CertTree := (.advance 8 10 t186160)
theorem t154770_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,5,11,8,4] [] [] t154770 = true := by
  dsimp only [t154770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186160_ok]
  decide +kernel
def t154769 : CertTree := (.advance 8 10 t186159)
theorem t154769_ok : checkTreeNode 11 72 12 [1,6,3,0,2,11,5,0,8,4] [] [] t154769 = true := by
  dsimp only [t154769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186159_ok]
  decide +kernel
def t154768 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143988)] [])
theorem t154768_ok : checkTreeNode 11 72 12 [1,6,3,11,2,0,5,0,8,4] [] [] t154768 = true := by
  decide +kernel
def t154767 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t154767_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,5,0,8,4] [11] [] t154767 = true := by
  decide +kernel
def t154766 : CertTree := (.branch false t186156 [(3,t186157),(5,t186158)])
theorem t154766_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,5,8,11,4] [] [] t154766 = true := by
  dsimp only [t154766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186156_ok,t186157_ok,t186158_ok]
  decide +kernel
def t154765 : CertTree := (.conflictDup 4 6 6 8)
theorem t154765_ok : checkTreeNode 11 72 12 [1,6,3,0,2,11,5,8,0,4] [] [] t154765 = true := by
  decide +kernel
def t154764 : CertTree := (.conflictDup 3 5 6 8)
theorem t154764_ok : checkTreeNode 11 72 12 [1,6,3,11,2,0,5,8,0,4] [] [] t154764 = true := by
  decide +kernel
def t154763 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t154763_ok : checkTreeNode 11 72 12 [1,6,3,0,2,0,5,8,0,4] [11] [] t154763 = true := by
  decide +kernel
def t154762 : CertTree := (.advance 0 3 t186155)
theorem t154762_ok : checkTreeNode 11 72 12 [1,8,3,0,2,5,0,0,6,4] [] [] t154762 = true := by
  dsimp only [t154762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186155_ok]
  decide +kernel
def t154761 : CertTree := (.advance 0 3 t186154)
theorem t154761_ok : checkTreeNode 11 72 12 [1,8,3,0,2,5,0,6,10,4] [] [] t154761 = true := by
  dsimp only [t154761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186154_ok]
  decide +kernel
def t154760 : CertTree := (.advance 0 3 t186153)
theorem t154760_ok : checkTreeNode 11 72 12 [1,8,3,0,2,5,10,6,0,4] [] [] t154760 = true := by
  dsimp only [t154760, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186153_ok]
  decide +kernel
def t154759 : CertTree := (.branch false t186149 [(3,t186150),(5,t186151),(7,t186152)])
theorem t154759_ok : checkTreeNode 11 72 12 [1,5,3,0,2,0,10,0,7,4] [] [] t154759 = true := by
  dsimp only [t154759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186149_ok,t186150_ok,t186151_ok,t186152_ok]
  decide +kernel
def t154758 : CertTree := (.branch false t186146 [(3,t186147),(5,t186148)])
theorem t154758_ok : checkTreeNode 11 72 12 [1,5,3,0,2,0,11,7,10,4] [] [] t154758 = true := by
  dsimp only [t154758, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186146_ok,t186147_ok,t186148_ok]
  decide +kernel
def t154757 : CertTree := (.branch false t186143 [(3,t186144),(6,t186145)])
theorem t154757_ok : checkTreeNode 11 72 12 [1,5,3,0,2,11,0,7,10,4] [] [] t154757 = true := by
  dsimp only [t154757, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186143_ok,t186144_ok,t186145_ok]
  decide +kernel
def t154756 : CertTree := (.conflictDup 2 4 8 10)
theorem t154756_ok : checkTreeNode 11 72 12 [1,5,3,11,2,0,0,7,10,4] [] [] t154756 = true := by
  decide +kernel
def t154755 : CertTree := (.dual 10001 [(667,p 0x1544831468a41852082902),(666,p 0x99e398a2c520c2904),(1334,p 0x79a318a)] [])
theorem t154755_ok : checkTreeNode 11 72 12 [1,5,3,0,2,0,0,7,10,4] [11] [] t154755 = true := by
  decide +kernel
def t154754 : CertTree := (.branch false t186140 [(3,t186141),(5,t186142)])
theorem t154754_ok : checkTreeNode 11 72 12 [1,5,3,0,2,0,10,7,11,4] [] [] t154754 = true := by
  dsimp only [t154754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186140_ok,t186141_ok,t186142_ok]
  decide +kernel
def t154753 : CertTree := (.branch false t186137 [(3,t186138),(8,t186139)])
theorem t154753_ok : checkTreeNode 11 72 12 [1,5,3,0,2,11,10,7,0,4] [] [] t154753 = true := by
  dsimp only [t154753, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186137_ok,t186138_ok,t186139_ok]
  decide +kernel
def t154752 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t154752_ok : checkTreeNode 11 72 12 [1,5,3,11,2,0,10,7,0,4] [] [] t154752 = true := by
  decide +kernel
def t154751 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t154751_ok : checkTreeNode 11 72 12 [1,5,3,0,2,0,10,7,0,4] [11] [] t154751 = true := by
  decide +kernel
def t154750 : CertTree := (.advance 4 6 t186136)
theorem t154750_ok : checkTreeNode 11 72 12 [1,5,3,0,2,10,0,7,11,4] [] [] t154750 = true := by
  dsimp only [t154750, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186136_ok]
  decide +kernel
def t154749 : CertTree := (.advance 4 6 t186135)
theorem t154749_ok : checkTreeNode 11 72 12 [1,5,3,0,2,10,11,7,0,4] [] [] t154749 = true := by
  dsimp only [t154749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186135_ok]
  decide +kernel
def t154748 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t154748_ok : checkTreeNode 11 72 12 [1,5,3,11,2,10,0,7,0,4] [] [] t154748 = true := by
  decide +kernel
def t154747 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t154747_ok : checkTreeNode 11 72 12 [1,5,3,0,2,10,0,7,0,4] [11] [] t154747 = true := by
  decide +kernel
def t154746 : CertTree := (.branch false t186132 [(3,t186133),(5,t186134)])
theorem t154746_ok : checkTreeNode 11 72 12 [1,5,3,0,2,0,7,11,10,4] [] [] t154746 = true := by
  dsimp only [t154746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186132_ok,t186133_ok,t186134_ok]
  decide +kernel
def t154745 : CertTree := (.branch false t186129 [(3,t186130),(7,t186131)])
theorem t154745_ok : checkTreeNode 11 72 12 [1,5,3,0,2,11,7,0,10,4] [] [] t154745 = true := by
  dsimp only [t154745, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186129_ok,t186130_ok,t186131_ok]
  decide +kernel
def t154744 : CertTree := (.conflictDup 2 4 8 10)
theorem t154744_ok : checkTreeNode 11 72 12 [1,5,3,11,2,0,7,0,10,4] [] [] t154744 = true := by
  decide +kernel
def t154743 : CertTree := (.dual 10000 [(833,p 0x2a520e44831478a41852082902),(834,p 0x2a420e3c73142908)] [])
theorem t154743_ok : checkTreeNode 11 72 12 [1,5,3,0,2,0,7,0,10,4] [11] [] t154743 = true := by
  decide +kernel
def t154742 : CertTree := (.branch false t186126 [(3,t186127),(5,t186128)])
theorem t154742_ok : checkTreeNode 11 72 12 [1,5,3,0,2,0,7,10,11,4] [] [] t154742 = true := by
  dsimp only [t154742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186126_ok,t186127_ok,t186128_ok]
  decide +kernel
def t154741 : CertTree := (.branch false t186123 [(3,t186124),(8,t186125)])
theorem t154741_ok : checkTreeNode 11 72 12 [1,5,3,0,2,11,7,10,0,4] [] [] t154741 = true := by
  dsimp only [t154741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186123_ok,t186124_ok,t186125_ok]
  decide +kernel
def t154740 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t154740_ok : checkTreeNode 11 72 12 [1,5,3,11,2,0,7,10,0,4] [] [] t154740 = true := by
  decide +kernel
def t154739 : CertTree := (.dual 10 [(1,p 0x54a4a0524e44831468c41852082902),(2,p 0x94a4318c)] [])
theorem t154739_ok : checkTreeNode 11 72 12 [1,5,3,0,2,0,7,10,0,4] [11] [] t154739 = true := by
  decide +kernel
def t154738 : CertTree := (.advance 4 6 t186122)
theorem t154738_ok : checkTreeNode 11 72 12 [1,5,3,0,2,10,7,0,11,4] [] [] t154738 = true := by
  dsimp only [t154738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186122_ok]
  decide +kernel
def t154737 : CertTree := (.advance 4 6 t186121)
theorem t154737_ok : checkTreeNode 11 72 12 [1,5,3,0,2,10,7,11,0,4] [] [] t154737 = true := by
  dsimp only [t154737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186121_ok]
  decide +kernel
def t154736 : CertTree := (.conflictDup 1 4 4 7)
theorem t154736_ok : checkTreeNode 11 72 12 [1,5,3,11,2,10,7,0,0,4] [] [] t154736 = true := by
  decide +kernel
def t154735 : CertTree := (.dual 10000 [(3333,p 0xaa2420e24420c2104),(3334,p 0x264210)] [])
theorem t154735_ok : checkTreeNode 11 72 12 [1,5,3,0,2,10,7,0,0,4] [11] [] t154735 = true := by
  decide +kernel
def t117151 : CertTree := (.branch false t154767 [(3,t154768),(5,t154769),(7,t154770)])
theorem t117151_ok : checkTreeNode 11 72 11 [1,6,3,0,2,0,5,0,8,4] [] [] t117151 = true := by
  dsimp only [t117151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154767_ok,t154768_ok,t154769_ok,t154770_ok]
  decide +kernel
def t117150 : CertTree := (.branch false t154763 [(3,t154764),(5,t154765),(8,t154766)])
theorem t117150_ok : checkTreeNode 11 72 11 [1,6,3,0,2,0,5,8,0,4] [] [] t117150 = true := by
  dsimp only [t117150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154763_ok,t154764_ok,t154765_ok,t154766_ok]
  decide +kernel
def t117149 : CertTree := (.advance 1 3 t154762)
theorem t117149_ok : checkTreeNode 11 72 11 [1,8,3,0,2,5,0,0,6,4] [] [] t117149 = true := by
  dsimp only [t117149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154762_ok]
  decide +kernel
def t117148 : CertTree := (.advance 1 3 t154761)
theorem t117148_ok : checkTreeNode 11 72 11 [1,8,3,0,2,5,0,6,10,4] [] [] t117148 = true := by
  dsimp only [t117148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154761_ok]
  decide +kernel
def t117147 : CertTree := (.advance 1 3 t154760)
theorem t117147_ok : checkTreeNode 11 72 11 [1,8,3,0,2,5,10,6,0,4] [] [] t117147 = true := by
  dsimp only [t117147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154760_ok]
  decide +kernel
def t117146 : CertTree := (.conflictDup 0 3 3 5)
theorem t117146_ok : checkTreeNode 11 72 11 [1,8,3,10,2,5,0,6,0,4] [] [] t117146 = true := by
  decide +kernel
def t117145 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t117145_ok : checkTreeNode 11 72 11 [1,8,3,0,2,5,0,6,0,4] [10] [] t117145 = true := by
  decide +kernel
def t117144 : CertTree := (.dual 10000 [(3333,p 0x3cd18c5162106),(3334,p 0x1e318c),(3333,p 0x39ce)] [])
theorem t117144_ok : checkTreeNode 11 72 11 [1,5,3,0,2,0,0,10,7,4] [] [] t117144 = true := by
  decide +kernel
def t117143 : CertTree := (.advance 8 10 t154759)
theorem t117143_ok : checkTreeNode 11 72 11 [1,5,3,0,2,0,10,0,7,4] [] [] t117143 = true := by
  dsimp only [t117143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154759_ok]
  decide +kernel
def t117142 : CertTree := (.dual 4 [(1,p 0x131ce7162906),(2,p 0x2239ce),(1,p 0x39ce)] [])
theorem t117142_ok : checkTreeNode 11 72 11 [1,5,3,0,2,10,0,0,7,4] [] [] t117142 = true := by
  decide +kernel
def t117141 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t117141_ok : checkTreeNode 11 72 11 [1,5,3,10,2,0,0,0,7,4] [] [] t117141 = true := by
  decide +kernel
def t117140 : CertTree := (.dual 2 [(1,p 0x44739c2908),(1,p 0x2239ce)] [])
theorem t117140_ok : checkTreeNode 11 72 11 [1,5,3,0,2,0,0,0,7,4] [10] [] t117140 = true := by
  decide +kernel
def t117139 : CertTree := (.branch false t154755 [(3,t154756),(5,t154757),(6,t154758)])
theorem t117139_ok : checkTreeNode 11 72 11 [1,5,3,0,2,0,0,7,10,4] [] [] t117139 = true := by
  dsimp only [t117139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154755_ok,t154756_ok,t154757_ok,t154758_ok]
  decide +kernel
def t117138 : CertTree := (.branch false t154751 [(3,t154752),(5,t154753),(8,t154754)])
theorem t117138_ok : checkTreeNode 11 72 11 [1,5,3,0,2,0,10,7,0,4] [] [] t117138 = true := by
  dsimp only [t117138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154751_ok,t154752_ok,t154753_ok,t154754_ok]
  decide +kernel
def t117137 : CertTree := (.branch false t154747 [(3,t154748),(6,t154749),(8,t154750)])
theorem t117137_ok : checkTreeNode 11 72 11 [1,5,3,0,2,10,0,7,0,4] [] [] t117137 = true := by
  dsimp only [t117137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154747_ok,t154748_ok,t154749_ok,t154750_ok]
  decide +kernel
def t117136 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t117136_ok : checkTreeNode 11 72 11 [1,5,3,10,2,0,0,7,0,4] [] [] t117136 = true := by
  decide +kernel
def t117135 : CertTree := (.dual 30 [(1,p 0xa94941554831478c41852082902),(2,p 0xa94941544731468a41842082102),(2,p 0xa94940f3c63142908),(1,p 0x52523c63182108)] [])
theorem t117135_ok : checkTreeNode 11 72 11 [1,5,3,0,2,0,0,7,0,4] [10] [] t117135 = true := by
  decide +kernel
def t117134 : CertTree := (.branch false t154743 [(3,t154744),(5,t154745),(7,t154746)])
theorem t117134_ok : checkTreeNode 11 72 11 [1,5,3,0,2,0,7,0,10,4] [] [] t117134 = true := by
  dsimp only [t117134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154743_ok,t154744_ok,t154745_ok,t154746_ok]
  decide +kernel
def t117133 : CertTree := (.branch false t154739 [(3,t154740),(5,t154741),(8,t154742)])
theorem t117133_ok : checkTreeNode 11 72 11 [1,5,3,0,2,0,7,10,0,4] [] [] t117133 = true := by
  dsimp only [t117133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154739_ok,t154740_ok,t154741_ok,t154742_ok]
  decide +kernel
def t117132 : CertTree := (.branch false t154735 [(3,t154736),(7,t154737),(8,t154738)])
theorem t117132_ok : checkTreeNode 11 72 11 [1,5,3,0,2,10,7,0,0,4] [] [] t117132 = true := by
  dsimp only [t117132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t154735_ok,t154736_ok,t154737_ok,t154738_ok]
  decide +kernel
def t117131 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t117131_ok : checkTreeNode 11 72 11 [1,5,3,10,2,0,7,0,0,4] [] [] t117131 = true := by
  decide +kernel
def t117130 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t117130_ok : checkTreeNode 11 72 11 [1,5,3,0,2,0,7,0,0,4] [10] [] t117130 = true := by
  decide +kernel
def t78641 : CertTree := (.advance 0 3 t117151)
theorem t78641_ok : checkTreeNode 11 72 10 [1,6,3,0,2,0,5,0,8,4] [] [] t78641 = true := by
  dsimp only [t78641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117151_ok]
  decide +kernel
def t78640 : CertTree := (.advance 0 3 t117150)
theorem t78640_ok : checkTreeNode 11 72 10 [1,6,3,0,2,0,5,8,0,4] [] [] t78640 = true := by
  dsimp only [t78640, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117150_ok]
  decide +kernel
def t78639 : CertTree := (.conflictDup 5 7 7 9)
theorem t78639_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,9,8,6,4] [] [] t78639 = true := by
  decide +kernel
def t78638 : CertTree := (.conflictDup 2 5 7 9)
theorem t78638_ok : checkTreeNode 11 72 10 [1,0,3,9,2,5,0,8,6,4] [] [] t78638 = true := by
  decide +kernel
def t78637 : CertTree := (.conflictDup 0 2 8 10)
theorem t78637_ok : checkTreeNode 11 72 10 [1,9,3,0,2,5,0,8,6,4] [] [] t78637 = true := by
  decide +kernel
def t78636 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78636_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,0,8,6,4] [9] [] t78636 = true := by
  decide +kernel
def t78635 : CertTree := (.conflictDup 4 7 7 9)
theorem t78635_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,8,9,6,4] [] [] t78635 = true := by
  decide +kernel
def t78634 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t78634_ok : checkTreeNode 11 72 10 [1,0,3,9,2,5,8,0,6,4] [] [] t78634 = true := by
  decide +kernel
def t78633 : CertTree := (.conflictDup 0 2 8 10)
theorem t78633_ok : checkTreeNode 11 72 10 [1,9,3,0,2,5,8,0,6,4] [] [] t78633 = true := by
  decide +kernel
def t78632 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t78632_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,8,0,6,4] [9] [] t78632 = true := by
  decide +kernel
def t78631 : CertTree := (.advance 8 10 t117149)
theorem t78631_ok : checkTreeNode 11 72 10 [1,8,3,0,2,5,0,0,6,4] [] [] t78631 = true := by
  dsimp only [t78631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117149_ok]
  decide +kernel
def t78630 : CertTree := (.conflictDup 5 7 7 9)
theorem t78630_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,9,6,8,4] [] [] t78630 = true := by
  decide +kernel
def t78629 : CertTree := (.conflictDup 2 4 8 10)
theorem t78629_ok : checkTreeNode 11 72 10 [1,0,3,9,2,5,0,6,8,4] [] [] t78629 = true := by
  decide +kernel
def t78628 : CertTree := (.conflictDup 1 3 8 10)
theorem t78628_ok : checkTreeNode 11 72 10 [1,9,3,0,2,5,0,6,8,4] [] [] t78628 = true := by
  decide +kernel
def t78627 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t78627_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,0,6,8,4] [9] [] t78627 = true := by
  decide +kernel
def t78626 : CertTree := (.branch false t117145 [(3,t117146),(6,t117147),(8,t117148)])
theorem t78626_ok : checkTreeNode 11 72 10 [1,8,3,0,2,5,0,6,0,4] [] [] t78626 = true := by
  dsimp only [t78626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117145_ok,t117146_ok,t117147_ok,t117148_ok]
  decide +kernel
def t78625 : CertTree := (.dual 4 [(1,p 0xb14830e1882)] [])
theorem t78625_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,6,9,8,4] [] [] t78625 = true := by
  decide +kernel
def t78624 : CertTree := (.conflictDup 2 4 8 10)
theorem t78624_ok : checkTreeNode 11 72 10 [1,0,3,9,2,5,6,0,8,4] [] [] t78624 = true := by
  decide +kernel
def t78623 : CertTree := (.conflictDup 1 3 8 10)
theorem t78623_ok : checkTreeNode 11 72 10 [1,9,3,0,2,5,6,0,8,4] [] [] t78623 = true := by
  decide +kernel
def t78622 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t78622_ok : checkTreeNode 11 72 10 [1,0,3,0,2,5,6,0,8,4] [9] [] t78622 = true := by
  decide +kernel
def t78621 : CertTree := (.branch false t117140 [(3,t117141),(5,t117142),(6,t117143),(7,t117144)])
theorem t78621_ok : checkTreeNode 11 72 10 [1,5,3,0,2,0,0,0,7,4] [] [] t78621 = true := by
  dsimp only [t78621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117140_ok,t117141_ok,t117142_ok,t117143_ok,t117144_ok]
  decide +kernel
def t78620 : CertTree := (.branch false t117135 [(3,t117136),(5,t117137),(6,t117138),(8,t117139)])
theorem t78620_ok : checkTreeNode 11 72 10 [1,5,3,0,2,0,0,7,0,4] [] [] t78620 = true := by
  dsimp only [t78620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117135_ok,t117136_ok,t117137_ok,t117138_ok,t117139_ok]
  decide +kernel
def t78619 : CertTree := (.branch false t117130 [(3,t117131),(5,t117132),(7,t117133),(8,t117134)])
theorem t78619_ok : checkTreeNode 11 72 10 [1,5,3,0,2,0,7,0,0,4] [] [] t78619 = true := by
  dsimp only [t78619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117130_ok,t117131_ok,t117132_ok,t117133_ok,t117134_ok]
  decide +kernel
def t45225 : CertTree := (.conflictDup 4 7 7 9)
theorem t45225_ok : checkTreeNode 11 72 9 [1,0,3,0,2,7,5,8,6,4] [] [] t45225 = true := by
  decide +kernel
def t45224 : CertTree := (.conflictDup 3 5 8 10)
theorem t45224_ok : checkTreeNode 11 72 9 [1,0,3,8,2,7,5,0,6,4] [] [] t45224 = true := by
  decide +kernel
def t45223 : CertTree := (.conflictDup 0 3 5 7)
theorem t45223_ok : checkTreeNode 11 72 9 [1,8,3,0,2,7,5,0,6,4] [] [] t45223 = true := by
  decide +kernel
def t45222 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f1883162882),(2,p 0x15290710830d1483122082),(2,p 0x521014840e1882),(1,p 0x10840a1082)] [])
theorem t45222_ok : checkTreeNode 11 72 9 [1,0,3,0,2,7,5,0,6,4] [8] [] t45222 = true := by
  decide +kernel
def t45221 : CertTree := (.advance 1 3 t78641)
theorem t45221_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,5,0,8,4] [] [] t45221 = true := by
  dsimp only [t45221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78641_ok]
  decide +kernel
def t45220 : CertTree := (.advance 1 3 t78640)
theorem t45220_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,5,8,0,4] [] [] t45220 = true := by
  dsimp only [t45220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78640_ok]
  decide +kernel
def t45219 : CertTree := (.conflictDup 0 3 4 6)
theorem t45219_ok : checkTreeNode 11 72 9 [1,6,3,0,2,8,5,0,0,4] [] [] t45219 = true := by
  decide +kernel
def t45218 : CertTree := (.conflictDup 0 3 3 5)
theorem t45218_ok : checkTreeNode 11 72 9 [1,6,3,8,2,0,5,0,0,4] [] [] t45218 = true := by
  decide +kernel
def t45217 : CertTree := (.dual 30 [(1,p 0xaaa520e54831478c41852082902),(2,p 0xaaa520e44731468a41842082102),(2,p 0x2a52103c63142908),(1,p 0x1494863182108)] [])
theorem t45217_ok : checkTreeNode 11 72 9 [1,6,3,0,2,0,5,0,0,4] [8] [] t45217 = true := by
  decide +kernel
def t45216 : CertTree := (.branch false t78636 [(1,t78637),(3,t78638),(6,t78639)])
theorem t45216_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,8,6,4] [] [] t45216 = true := by
  dsimp only [t45216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78636_ok,t78637_ok,t78638_ok,t78639_ok]
  decide +kernel
def t45215 : CertTree := (.branch false t78632 [(1,t78633),(3,t78634),(7,t78635)])
theorem t45215_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,8,0,6,4] [] [] t45215 = true := by
  dsimp only [t45215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78632_ok,t78633_ok,t78634_ok,t78635_ok]
  decide +kernel
def t45214 : CertTree := (.conflictDup 3 5 8 10)
theorem t45214_ok : checkTreeNode 11 72 9 [1,0,3,8,2,5,0,0,6,4] [] [] t45214 = true := by
  decide +kernel
def t45213 : CertTree := (.advance 0 2 t78631)
theorem t45213_ok : checkTreeNode 11 72 9 [1,8,3,0,2,5,0,0,6,4] [] [] t45213 = true := by
  dsimp only [t45213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78631_ok]
  decide +kernel
def t45212 : CertTree := (.dual 30 [(1,p 0x55528e610728f1883162882),(2,p 0x55520e60e728d1483122082),(2,p 0xa9e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t45212_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,0,6,4] [8] [] t45212 = true := by
  decide +kernel
def t45211 : CertTree := (.branch false t78627 [(1,t78628),(3,t78629),(6,t78630)])
theorem t45211_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,6,8,4] [] [] t45211 = true := by
  dsimp only [t45211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78627_ok,t78628_ok,t78629_ok,t78630_ok]
  decide +kernel
def t45210 : CertTree := (.dual 4 [(1,p 0xa94940b14830e1882)] [])
theorem t45210_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,8,6,0,4] [] [] t45210 = true := by
  decide +kernel
def t45209 : CertTree := (.dual 30 [(1,p 0x2a525054a39841ca1ce4162882),(2,p 0x1529282a41cc1ce5122082),(2,p 0xa94940f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t45209_ok : checkTreeNode 11 72 9 [1,0,3,8,2,5,0,6,0,4] [] [] t45209 = true := by
  decide +kernel
def t45208 : CertTree := (.advance 0 2 t78626)
theorem t45208_ok : checkTreeNode 11 72 9 [1,8,3,0,2,5,0,6,0,4] [] [] t45208 = true := by
  dsimp only [t45208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78626_ok]
  decide +kernel
def t45207 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t45207_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,0,6,0,4] [8] [] t45207 = true := by
  decide +kernel
def t45206 : CertTree := (.branch false t78622 [(1,t78623),(3,t78624),(7,t78625)])
theorem t45206_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,6,0,8,4] [] [] t45206 = true := by
  dsimp only [t45206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78622_ok,t78623_ok,t78624_ok,t78625_ok]
  decide +kernel
def t45205 : CertTree := (.dual 40 [(2,p 0x54a4a0524e29261492911c831a3082),(5,p 0x2a525014840e1882)] [])
theorem t45205_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,6,8,0,4] [] [] t45205 = true := by
  decide +kernel
def t45204 : CertTree := (.conflictDup 2 4 5 7)
theorem t45204_ok : checkTreeNode 11 72 9 [1,0,3,8,2,5,6,0,0,4] [] [] t45204 = true := by
  decide +kernel
def t45203 : CertTree := (.conflictDup 1 3 5 7)
theorem t45203_ok : checkTreeNode 11 72 9 [1,8,3,0,2,5,6,0,0,4] [] [] t45203 = true := by
  decide +kernel
def t45202 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t45202_ok : checkTreeNode 11 72 9 [1,0,3,0,2,5,6,0,0,4] [8] [] t45202 = true := by
  decide +kernel
def t45201 : CertTree := (.advance 0 3 t78621)
theorem t45201_ok : checkTreeNode 11 72 9 [1,5,3,0,2,0,0,0,7,4] [] [] t45201 = true := by
  dsimp only [t45201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78621_ok]
  decide +kernel
def t45200 : CertTree := (.advance 0 3 t78620)
theorem t45200_ok : checkTreeNode 11 72 9 [1,5,3,0,2,0,0,7,0,4] [] [] t45200 = true := by
  dsimp only [t45200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78620_ok]
  decide +kernel
def t45199 : CertTree := (.advance 0 3 t78619)
theorem t45199_ok : checkTreeNode 11 72 9 [1,5,3,0,2,0,7,0,0,4] [] [] t45199 = true := by
  dsimp only [t45199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78619_ok]
  decide +kernel
def t22257 : CertTree := (.dual 4 [(1,p 0x78e628b14830e1882)] [])
theorem t22257_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,5,7,6,4] [] [] t22257 = true := by
  decide +kernel
def t22256 : CertTree := (.branch false t45222 [(1,t45223),(3,t45224),(7,t45225)])
theorem t22256_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,5,0,6,4] [] [] t22256 = true := by
  dsimp only [t22256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45222_ok,t45223_ok,t45224_ok,t45225_ok]
  decide +kernel
def t22255 : CertTree := (.conflictDup 2 4 8 10)
theorem t22255_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,5,0,6,4] [] [] t22255 = true := by
  decide +kernel
def t22254 : CertTree := (.conflictDup 1 3 8 10)
theorem t22254_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,5,0,6,4] [] [] t22254 = true := by
  decide +kernel
def t22253 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f1883162882),(2,p 0x54a41c88e628d1483122082),(2,p 0x29081e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t22253_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,5,0,6,4] [7] [] t22253 = true := by
  decide +kernel
def t22252 : CertTree := (.conflictDup 6 8 8 10)
theorem t22252_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,5,6,7,4] [] [] t22252 = true := by
  decide +kernel
def t22251 : CertTree := (.dual 9997 [(172,p 0x54a4a0524e292614929120831a3082),(1035,p 0x15292812938b14830e1882),(1034,p 0xa92940b10830e1882)] [])
theorem t22251_ok : checkTreeNode 11 72 8 [1,0,3,0,2,7,5,6,0,4] [] [] t22251 = true := by
  decide +kernel
def t22250 : CertTree := (.dual 8 [(1,p 0x54a4a0524e447314398818c3162882)] [])
theorem t22250_ok : checkTreeNode 11 72 8 [1,0,3,7,2,0,5,6,0,4] [] [] t22250 = true := by
  decide +kernel
def t22249 : CertTree := (.conflictDup 0 3 6 8)
theorem t22249_ok : checkTreeNode 11 72 8 [1,7,3,0,2,0,5,6,0,4] [] [] t22249 = true := by
  decide +kernel
def t22248 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t22248_ok : checkTreeNode 11 72 8 [1,0,3,0,2,0,5,6,0,4] [7] [] t22248 = true := by
  decide +kernel
def t22247 : CertTree := (.conflictDup 5 7 8 10)
theorem t22247_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,5,0,7,4] [] [] t22247 = true := by
  decide +kernel
def t22246 : CertTree := (.dual 10004 [(455,p 0x2a5250292714930f1c83122082),(909,p 0x15292812938b14830e1882),(909,p 0x14948910830e1882)] [])
theorem t22246_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,5,7,0,4] [] [] t22246 = true := by
  decide +kernel
def t22245 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t22245_ok : checkTreeNode 11 72 8 [1,0,3,7,2,6,5,0,0,4] [] [] t22245 = true := by
  decide +kernel
def t22244 : CertTree := (.conflictDup 0 3 5 7)
theorem t22244_ok : checkTreeNode 11 72 8 [1,7,3,0,2,6,5,0,0,4] [] [] t22244 = true := by
  decide +kernel
def t22243 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t22243_ok : checkTreeNode 11 72 8 [1,0,3,0,2,6,5,0,0,4] [7] [] t22243 = true := by
  decide +kernel
def t22242 : CertTree := (.branch false t45217 [(3,t45218),(5,t45219),(7,t45220),(8,t45221)])
theorem t22242_ok : checkTreeNode 11 72 8 [1,6,3,0,2,0,5,0,0,4] [] [] t22242 = true := by
  dsimp only [t22242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45217_ok,t45218_ok,t45219_ok,t45220_ok,t45221_ok]
  decide +kernel
def t22241 : CertTree := (.branch false t45212 [(1,t45213),(3,t45214),(6,t45215),(7,t45216)])
theorem t22241_ok : checkTreeNode 11 72 8 [1,0,3,0,2,5,0,0,6,4] [] [] t22241 = true := by
  dsimp only [t22241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45212_ok,t45213_ok,t45214_ok,t45215_ok,t45216_ok]
  decide +kernel
def t22240 : CertTree := (.branch false t45207 [(1,t45208),(3,t45209),(6,t45210),(8,t45211)])
theorem t22240_ok : checkTreeNode 11 72 8 [1,0,3,0,2,5,0,6,0,4] [] [] t22240 = true := by
  dsimp only [t22240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45207_ok,t45208_ok,t45209_ok,t45210_ok,t45211_ok]
  decide +kernel
def t22239 : CertTree := (.branch false t45202 [(1,t45203),(3,t45204),(7,t45205),(8,t45206)])
theorem t22239_ok : checkTreeNode 11 72 8 [1,0,3,0,2,5,6,0,0,4] [] [] t22239 = true := by
  dsimp only [t22239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45202_ok,t45203_ok,t45204_ok,t45205_ok,t45206_ok]
  decide +kernel
def t22238 : CertTree := (.advance 1 3 t45201)
theorem t22238_ok : checkTreeNode 11 72 8 [1,5,3,0,2,0,0,0,7,4] [] [] t22238 = true := by
  dsimp only [t22238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45201_ok]
  decide +kernel
def t22237 : CertTree := (.advance 1 3 t45200)
theorem t22237_ok : checkTreeNode 11 72 8 [1,5,3,0,2,0,0,7,0,4] [] [] t22237 = true := by
  dsimp only [t22237, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45200_ok]
  decide +kernel
def t22236 : CertTree := (.advance 1 3 t45199)
theorem t22236_ok : checkTreeNode 11 72 8 [1,5,3,0,2,0,7,0,0,4] [] [] t22236 = true := by
  dsimp only [t22236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t45199_ok]
  decide +kernel
def t22235 : CertTree := (.conflictDup 0 3 4 6)
theorem t22235_ok : checkTreeNode 11 72 8 [1,5,3,0,2,7,0,0,0,4] [] [] t22235 = true := by
  decide +kernel
def t22234 : CertTree := (.conflictDup 0 3 3 5)
theorem t22234_ok : checkTreeNode 11 72 8 [1,5,3,7,2,0,0,0,0,4] [] [] t22234 = true := by
  decide +kernel
def t22233 : CertTree := (.dual 30 [(1,p 0x1555554831478c41852082902),(2,p 0x1555544731468a41842082102),(2,p 0x1554f3c63142908),(1,p 0x52523c63182108)] [])
theorem t22233_ok : checkTreeNode 11 72 8 [1,5,3,0,2,0,0,0,0,4] [7] [] t22233 = true := by
  decide +kernel
def t8469 : CertTree := (.branch false t22253 [(1,t22254),(3,t22255),(5,t22256),(7,t22257)])
theorem t8469_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,5,0,6,4] [] [] t8469 = true := by
  dsimp only [t8469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22253_ok,t22254_ok,t22255_ok,t22256_ok,t22257_ok]
  decide +kernel
def t8468 : CertTree := (.branch false t22248 [(1,t22249),(3,t22250),(5,t22251),(8,t22252)])
theorem t8468_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,5,6,0,4] [] [] t8468 = true := by
  dsimp only [t8468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22248_ok,t22249_ok,t22250_ok,t22251_ok,t22252_ok]
  decide +kernel
def t8467 : CertTree := (.branch false t22243 [(1,t22244),(3,t22245),(7,t22246),(8,t22247)])
theorem t8467_ok : checkTreeNode 11 72 7 [1,0,3,0,2,6,5,0,0,4] [] [] t8467 = true := by
  dsimp only [t8467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22243_ok,t22244_ok,t22245_ok,t22246_ok,t22247_ok]
  decide +kernel
def t8466 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210),(1,p 0x4a52)] [])
theorem t8466_ok : checkTreeNode 11 72 7 [1,0,3,6,2,0,5,0,0,4] [] [] t8466 = true := by
  decide +kernel
def t8465 : CertTree := (.advance 0 2 t22242)
theorem t8465_ok : checkTreeNode 11 72 7 [1,6,3,0,2,0,5,0,0,4] [] [] t8465 = true := by
  dsimp only [t8465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22242_ok]
  decide +kernel
def t8464 : CertTree := (.dual 30 [(1,p 0x1554a41ca90628f1883162882),(2,p 0x1554a41c88e628d1483122082),(2,p 0x1529081e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t8464_ok : checkTreeNode 11 72 7 [1,0,3,0,2,0,5,0,0,4] [6] [] t8464 = true := by
  decide +kernel
def t8463 : CertTree := (.advance 4 6 t22241)
theorem t8463_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,0,0,6,4] [] [] t8463 = true := by
  dsimp only [t8463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22241_ok]
  decide +kernel
def t8462 : CertTree := (.advance 4 6 t22240)
theorem t8462_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,0,6,0,4] [] [] t8462 = true := by
  dsimp only [t8462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22240_ok]
  decide +kernel
def t8461 : CertTree := (.advance 4 6 t22239)
theorem t8461_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,6,0,0,4] [] [] t8461 = true := by
  dsimp only [t8461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22239_ok]
  decide +kernel
def t8460 : CertTree := (.dual 30 [(1,p 0x55554a39841ca1ce4162882),(2,p 0x2aaaa41cc1ce5122082),(2,p 0x1554f1ce60e1882),(1,p 0x52521ce70a1082)] [])
theorem t8460_ok : checkTreeNode 11 72 7 [1,0,3,6,2,5,0,0,0,4] [] [] t8460 = true := by
  decide +kernel
def t8459 : CertTree := (.conflictDup 0 2 4 6)
theorem t8459_ok : checkTreeNode 11 72 7 [1,6,3,0,2,5,0,0,0,4] [] [] t8459 = true := by
  decide +kernel
def t8458 : CertTree := (.dual 30 [(1,p 0x1555528e610728f1883162882),(2,p 0x1555520e60e728d1483122082),(2,p 0x2aa9e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t8458_ok : checkTreeNode 11 72 7 [1,0,3,0,2,5,0,0,0,4] [6] [] t8458 = true := by
  decide +kernel
def t8457 : CertTree := (.branch false t22233 [(3,t22234),(5,t22235),(6,t22236),(7,t22237),(8,t22238)])
theorem t8457_ok : checkTreeNode 11 72 7 [1,5,3,0,2,0,0,0,0,4] [] [] t8457 = true := by
  dsimp only [t8457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t22233_ok,t22234_ok,t22235_ok,t22236_ok,t22237_ok,t22238_ok]
  decide +kernel
def t2509 : CertTree := (.branch false t8464 [(1,t8465),(3,t8466),(5,t8467),(7,t8468),(8,t8469)])
theorem t2509_ok : checkTreeNode 11 72 6 [1,0,3,0,2,0,5,0,0,4] [] [] t2509 = true := by
  dsimp only [t2509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8464_ok,t8465_ok,t8466_ok,t8467_ok,t8468_ok,t8469_ok]
  decide +kernel
def t2508 : CertTree := (.branch false t8458 [(1,t8459),(3,t8460),(6,t8461),(7,t8462),(8,t8463)])
theorem t2508_ok : checkTreeNode 11 72 6 [1,0,3,0,2,5,0,0,0,4] [] [] t2508 = true := by
  dsimp only [t2508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8458_ok,t8459_ok,t8460_ok,t8461_ok,t8462_ok,t8463_ok]
  decide +kernel
def t2507 : CertTree := (.dual 10001 [(114,p 0x155554c831439881cc3162882),(1136,p 0x155553c7314398818c3162882),(795,p 0x2a99e318c)] [])
theorem t2507_ok : checkTreeNode 11 72 6 [1,0,3,5,2,0,0,0,0,4] [] [] t2507 = true := by
  decide +kernel
def t2506 : CertTree := (.advance 0 2 t8457)
theorem t2506_ok : checkTreeNode 11 72 6 [1,5,3,0,2,0,0,0,0,4] [] [] t2506 = true := by
  dsimp only [t2506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t8457_ok]
  decide +kernel
end Pure11L72
