import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210185 : CertTree := (.conflictDup 4 7 8 10)
theorem t210185_ok : checkTreeNode 12 85 16 [4,3,10,0,1,11,9,5,15,6,2] [] [] t210185 = true := by
  decide +kernel
def t210184 : CertTree := (.conflictDup 2 4 5 8)
theorem t210184_ok : checkTreeNode 12 85 16 [4,3,10,15,1,11,9,5,0,6,2] [] [] t210184 = true := by
  decide +kernel
def t210183 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210183_ok : checkTreeNode 12 85 16 [4,3,10,0,1,11,9,5,0,6,2] [15] [] t210183 = true := by
  decide +kernel
def t210182 : CertTree := (.conflictDup 1 4 7 11)
theorem t210182_ok : checkTreeNode 12 85 16 [4,3,9,15,1,10,13,5,14,6,2] [] [] t210182 = true := by
  decide +kernel
def t210181 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t210181_ok : checkTreeNode 12 85 16 [4,3,9,0,1,10,13,5,14,6,2] [15] [] t210181 = true := by
  decide +kernel
def t208023 : CertTree := (.branch false t210183 [(3,t210184),(8,t210185)])
theorem t208023_ok : checkTreeNode 12 85 15 [4,3,10,0,1,11,9,5,0,6,2] [] [] t208023 = true := by
  dsimp only [t208023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210183_ok,t210184_ok,t210185_ok]
  decide +kernel
def t208022 : CertTree := (.conflictDup 6 8 8 10)
theorem t208022_ok : checkTreeNode 12 85 15 [4,3,9,0,1,10,14,5,13,6,2] [] [] t208022 = true := by
  decide +kernel
def t208021 : CertTree := (.conflictDup 1 4 7 11)
theorem t208021_ok : checkTreeNode 12 85 15 [4,3,9,14,1,10,0,5,13,6,2] [] [] t208021 = true := by
  decide +kernel
def t208020 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t208020_ok : checkTreeNode 12 85 15 [4,3,9,0,1,10,0,5,13,6,2] [14] [] t208020 = true := by
  decide +kernel
def t208019 : CertTree := (.branch false t210181 [(3,t210182)])
theorem t208019_ok : checkTreeNode 12 85 15 [4,3,9,0,1,10,13,5,14,6,2] [] [] t208019 = true := by
  dsimp only [t208019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210181_ok,t210182_ok]
  decide +kernel
def t208018 : CertTree := (.conflictDup 2 4 5 7)
theorem t208018_ok : checkTreeNode 12 85 15 [4,3,9,14,1,10,13,5,0,6,2] [] [] t208018 = true := by
  decide +kernel
def t208017 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t208017_ok : checkTreeNode 12 85 15 [4,3,9,0,1,10,13,5,0,6,2] [14] [] t208017 = true := by
  decide +kernel
def t208016 : CertTree := (.conflictDup 5 7 8 10)
theorem t208016_ok : checkTreeNode 12 85 15 [4,3,6,0,1,14,5,12,11,8,2] [] [] t208016 = true := by
  decide +kernel
def t208015 : CertTree := (.conflictDup 2 5 8 11)
theorem t208015_ok : checkTreeNode 12 85 15 [4,3,6,14,1,0,5,12,11,8,2] [] [] t208015 = true := by
  decide +kernel
def t208014 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208014_ok : checkTreeNode 12 85 15 [4,3,6,0,1,0,5,12,11,8,2] [14] [] t208014 = true := by
  decide +kernel
def t208013 : CertTree := (.conflictDup 4 7 8 10)
theorem t208013_ok : checkTreeNode 12 85 15 [4,3,6,0,1,14,5,11,12,8,2] [] [] t208013 = true := by
  decide +kernel
def t208012 : CertTree := (.conflictDup 2 4 8 10)
theorem t208012_ok : checkTreeNode 12 85 15 [4,3,6,14,1,0,5,11,12,8,2] [] [] t208012 = true := by
  decide +kernel
def t208011 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t208011_ok : checkTreeNode 12 85 15 [4,3,6,0,1,0,5,11,12,8,2] [14] [] t208011 = true := by
  decide +kernel
def t201390 : CertTree := (.advance 6 8 t208023)
theorem t201390_ok : checkTreeNode 12 85 14 [4,3,10,0,1,11,9,5,0,6,2] [] [] t201390 = true := by
  dsimp only [t201390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208023_ok]
  decide +kernel
def t201389 : CertTree := (.conflictDup 4 7 8 11)
theorem t201389_ok : checkTreeNode 12 85 14 [4,3,12,0,1,9,11,5,13,6,2] [] [] t201389 = true := by
  decide +kernel
def t201388 : CertTree := (.conflictDup 2 4 5 8)
theorem t201388_ok : checkTreeNode 12 85 14 [4,3,12,13,1,9,11,5,0,6,2] [] [] t201388 = true := by
  decide +kernel
def t201387 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201387_ok : checkTreeNode 12 85 14 [4,3,12,0,1,9,11,5,0,6,2] [13] [] t201387 = true := by
  decide +kernel
def t201386 : CertTree := (.conflictDup 5 7 8 11)
theorem t201386_ok : checkTreeNode 12 85 14 [4,3,11,0,1,9,12,5,13,6,2] [] [] t201386 = true := by
  decide +kernel
def t201385 : CertTree := (.conflictDup 1 4 4 8)
theorem t201385_ok : checkTreeNode 12 85 14 [4,3,11,13,1,9,12,5,0,6,2] [] [] t201385 = true := by
  decide +kernel
def t201384 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t201384_ok : checkTreeNode 12 85 14 [4,3,11,0,1,9,12,5,0,6,2] [13] [] t201384 = true := by
  decide +kernel
def t201383 : CertTree := (.branch false t208020 [(3,t208021),(6,t208022)])
theorem t201383_ok : checkTreeNode 12 85 14 [4,3,9,0,1,10,0,5,13,6,2] [] [] t201383 = true := by
  dsimp only [t201383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208020_ok,t208021_ok,t208022_ok]
  decide +kernel
def t201382 : CertTree := (.branch false t208017 [(3,t208018),(8,t208019)])
theorem t201382_ok : checkTreeNode 12 85 14 [4,3,9,0,1,10,13,5,0,6,2] [] [] t201382 = true := by
  dsimp only [t201382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208017_ok,t208018_ok,t208019_ok]
  decide +kernel
def t201381 : CertTree := (.dual 8 [(1,p 0x2e5a504c939841ca)] [])
theorem t201381_ok : checkTreeNode 12 85 14 [4,3,9,13,1,10,0,5,0,6,2] [] [] t201381 = true := by
  decide +kernel
def t201380 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t201380_ok : checkTreeNode 12 85 14 [4,3,9,0,1,10,0,5,0,6,2] [13] [] t201380 = true := by
  decide +kernel
def t201379 : CertTree := (.branch false t208014 [(3,t208015),(5,t208016)])
theorem t201379_ok : checkTreeNode 12 85 14 [4,3,6,0,1,0,5,12,11,8,2] [] [] t201379 = true := by
  dsimp only [t201379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208014_ok,t208015_ok,t208016_ok]
  decide +kernel
def t201378 : CertTree := (.branch false t208011 [(3,t208012),(5,t208013)])
theorem t201378_ok : checkTreeNode 12 85 14 [4,3,6,0,1,0,5,11,12,8,2] [] [] t201378 = true := by
  dsimp only [t201378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208011_ok,t208012_ok,t208013_ok]
  decide +kernel
def t186055 : CertTree := (.conflictDup 4 7 8 11)
theorem t186055_ok : checkTreeNode 12 85 13 [4,3,0,0,1,10,9,5,12,6,2] [] [] t186055 = true := by
  decide +kernel
def t186054 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t186054_ok : checkTreeNode 12 85 13 [4,3,0,12,1,10,9,5,0,6,2] [] [] t186054 = true := by
  decide +kernel
def t186053 : CertTree := (.conflictDup 0 3 5 7)
theorem t186053_ok : checkTreeNode 12 85 13 [4,3,12,0,1,10,9,5,0,6,2] [] [] t186053 = true := by
  decide +kernel
def t186052 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t186052_ok : checkTreeNode 12 85 13 [4,3,0,0,1,10,9,5,0,6,2] [12] [] t186052 = true := by
  decide +kernel
def t186051 : CertTree := (.advance 1 3 t201390)
theorem t186051_ok : checkTreeNode 12 85 13 [4,3,10,0,1,11,9,5,0,6,2] [] [] t186051 = true := by
  dsimp only [t186051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201390_ok]
  decide +kernel
def t186050 : CertTree := (.conflictDup 6 8 8 10)
theorem t186050_ok : checkTreeNode 12 85 13 [4,3,0,0,1,9,12,5,11,6,2] [] [] t186050 = true := by
  decide +kernel
def t186049 : CertTree := (.conflictDup 3 6 7 10)
theorem t186049_ok : checkTreeNode 12 85 13 [4,3,0,12,1,9,0,5,11,6,2] [] [] t186049 = true := by
  decide +kernel
def t186048 : CertTree := (.conflictDup 0 3 8 11)
theorem t186048_ok : checkTreeNode 12 85 13 [4,3,12,0,1,9,0,5,11,6,2] [] [] t186048 = true := by
  decide +kernel
def t186047 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t186047_ok : checkTreeNode 12 85 13 [4,3,0,0,1,9,0,5,11,6,2] [12] [] t186047 = true := by
  decide +kernel
def t186046 : CertTree := (.conflictDup 5 7 8 11)
theorem t186046_ok : checkTreeNode 12 85 13 [4,3,0,0,1,9,11,5,12,6,2] [] [] t186046 = true := by
  decide +kernel
def t186045 : CertTree := (.dual 11 [(1,p 0x172d281693894984a4a34618828c2)] [])
theorem t186045_ok : checkTreeNode 12 85 13 [4,3,0,12,1,9,11,5,0,6,2] [] [] t186045 = true := by
  decide +kernel
def t186044 : CertTree := (.branch false t201387 [(3,t201388),(8,t201389)])
theorem t186044_ok : checkTreeNode 12 85 13 [4,3,12,0,1,9,11,5,0,6,2] [] [] t186044 = true := by
  dsimp only [t186044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201387_ok,t201388_ok,t201389_ok]
  decide +kernel
def t186043 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t186043_ok : checkTreeNode 12 85 13 [4,3,0,0,1,9,11,5,0,6,2] [12] [] t186043 = true := by
  decide +kernel
def t186042 : CertTree := (.conflictDup 0 3 8 10)
theorem t186042_ok : checkTreeNode 12 85 13 [4,3,11,0,1,9,0,5,12,6,2] [] [] t186042 = true := by
  decide +kernel
def t186041 : CertTree := (.branch false t201384 [(3,t201385),(8,t201386)])
theorem t186041_ok : checkTreeNode 12 85 13 [4,3,11,0,1,9,12,5,0,6,2] [] [] t186041 = true := by
  dsimp only [t186041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201384_ok,t201385_ok,t201386_ok]
  decide +kernel
def t186040 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8),(1,p 0x4a52)] [])
theorem t186040_ok : checkTreeNode 12 85 13 [4,3,11,12,1,9,0,5,0,6,2] [] [] t186040 = true := by
  decide +kernel
def t186039 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t186039_ok : checkTreeNode 12 85 13 [4,3,11,0,1,9,0,5,0,6,2] [12] [] t186039 = true := by
  decide +kernel
def t186038 : CertTree := (.branch false t201380 [(3,t201381),(6,t201382),(8,t201383)])
theorem t186038_ok : checkTreeNode 12 85 13 [4,3,9,0,1,10,0,5,0,6,2] [] [] t186038 = true := by
  dsimp only [t186038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201380_ok,t201381_ok,t201382_ok,t201383_ok]
  decide +kernel
def t186037 : CertTree := (.conflictDup 6 8 8 11)
theorem t186037_ok : checkTreeNode 12 85 13 [4,3,0,10,1,0,5,12,9,6,2] [] [] t186037 = true := by
  decide +kernel
def t186036 : CertTree := (.conflictDup 5 7 8 11)
theorem t186036_ok : checkTreeNode 12 85 13 [4,3,0,10,1,12,5,0,9,6,2] [] [] t186036 = true := by
  decide +kernel
def t186035 : CertTree := (.conflictDup 1 3 8 10)
theorem t186035_ok : checkTreeNode 12 85 13 [4,3,12,10,1,0,5,0,9,6,2] [] [] t186035 = true := by
  decide +kernel
def t186034 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t186034_ok : checkTreeNode 12 85 13 [4,3,0,10,1,0,5,0,9,6,2] [12] [] t186034 = true := by
  decide +kernel
def t186033 : CertTree := (.advance 0 3 t201379)
theorem t186033_ok : checkTreeNode 12 85 13 [4,3,6,0,1,0,5,12,11,8,2] [] [] t186033 = true := by
  dsimp only [t186033, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201379_ok]
  decide +kernel
def t186032 : CertTree := (.conflictDup 0 3 4 6)
theorem t186032_ok : checkTreeNode 12 85 13 [4,3,6,0,1,12,5,0,11,8,2] [] [] t186032 = true := by
  decide +kernel
def t186031 : CertTree := (.conflictDup 1 4 8 11)
theorem t186031_ok : checkTreeNode 12 85 13 [4,3,6,12,1,0,5,0,11,8,2] [] [] t186031 = true := by
  decide +kernel
def t186030 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t186030_ok : checkTreeNode 12 85 13 [4,3,6,0,1,0,5,0,11,8,2] [12] [] t186030 = true := by
  decide +kernel
def t186029 : CertTree := (.advance 0 3 t201378)
theorem t186029_ok : checkTreeNode 12 85 13 [4,3,6,0,1,0,5,11,12,8,2] [] [] t186029 = true := by
  dsimp only [t186029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201378_ok]
  decide +kernel
def t186028 : CertTree := (.conflictDup 0 3 4 6)
theorem t186028_ok : checkTreeNode 12 85 13 [4,3,6,0,1,12,5,11,0,8,2] [] [] t186028 = true := by
  decide +kernel
def t186027 : CertTree := (.conflictDup 0 3 3 5)
theorem t186027_ok : checkTreeNode 12 85 13 [4,3,6,12,1,0,5,11,0,8,2] [] [] t186027 = true := by
  decide +kernel
def t186026 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t186026_ok : checkTreeNode 12 85 13 [4,3,6,0,1,0,5,11,0,8,2] [12] [] t186026 = true := by
  decide +kernel
def t157211 : CertTree := (.branch false t186052 [(2,t186053),(3,t186054),(8,t186055)])
theorem t157211_ok : checkTreeNode 12 85 12 [4,3,0,0,1,10,9,5,0,6,2] [] [] t157211 = true := by
  dsimp only [t157211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186052_ok,t186053_ok,t186054_ok,t186055_ok]
  decide +kernel
def t157210 : CertTree := (.conflictDup 0 3 8 10)
theorem t157210_ok : checkTreeNode 12 85 12 [4,3,10,0,1,0,9,5,11,6,2] [] [] t157210 = true := by
  decide +kernel
def t157209 : CertTree := (.advance 4 6 t186051)
theorem t157209_ok : checkTreeNode 12 85 12 [4,3,10,0,1,11,9,5,0,6,2] [] [] t157209 = true := by
  dsimp only [t157209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186051_ok]
  decide +kernel
def t157208 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t157208_ok : checkTreeNode 12 85 12 [4,3,10,11,1,0,9,5,0,6,2] [] [] t157208 = true := by
  decide +kernel
def t157207 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157207_ok : checkTreeNode 12 85 12 [4,3,10,0,1,0,9,5,0,6,2] [11] [] t157207 = true := by
  decide +kernel
def t157206 : CertTree := (.branch false t186047 [(2,t186048),(3,t186049),(6,t186050)])
theorem t157206_ok : checkTreeNode 12 85 12 [4,3,0,0,1,9,0,5,11,6,2] [] [] t157206 = true := by
  dsimp only [t157206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186047_ok,t186048_ok,t186049_ok,t186050_ok]
  decide +kernel
def t157205 : CertTree := (.branch false t186043 [(2,t186044),(3,t186045),(8,t186046)])
theorem t157205_ok : checkTreeNode 12 85 12 [4,3,0,0,1,9,11,5,0,6,2] [] [] t157205 = true := by
  dsimp only [t157205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186043_ok,t186044_ok,t186045_ok,t186046_ok]
  decide +kernel
def t157204 : CertTree := (.dual 9997 [(588,p 0x5cb4a0b92730939441c834618830c2),(294,p 0x5cb4a0990730839439c834518828c2),(1471,p 0x4a52)] [])
theorem t157204_ok : checkTreeNode 12 85 12 [4,3,0,11,1,9,0,5,0,6,2] [] [] t157204 = true := by
  decide +kernel
def t157203 : CertTree := (.branch false t186039 [(3,t186040),(6,t186041),(8,t186042)])
theorem t157203_ok : checkTreeNode 12 85 12 [4,3,11,0,1,9,0,5,0,6,2] [] [] t157203 = true := by
  dsimp only [t157203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186039_ok,t186040_ok,t186041_ok,t186042_ok]
  decide +kernel
def t157202 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t157202_ok : checkTreeNode 12 85 12 [4,3,0,0,1,9,0,5,0,6,2] [11] [] t157202 = true := by
  decide +kernel
def t157201 : CertTree := (.conflictDup 0 3 7 9)
theorem t157201_ok : checkTreeNode 12 85 12 [4,3,9,0,1,0,10,5,11,6,2] [] [] t157201 = true := by
  decide +kernel
def t157200 : CertTree := (.conflictDup 1 3 4 6)
theorem t157200_ok : checkTreeNode 12 85 12 [4,3,9,0,1,11,10,5,0,6,2] [] [] t157200 = true := by
  decide +kernel
def t157199 : CertTree := (.conflictDup 1 3 3 5)
theorem t157199_ok : checkTreeNode 12 85 12 [4,3,9,11,1,0,10,5,0,6,2] [] [] t157199 = true := by
  decide +kernel
def t157198 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157198_ok : checkTreeNode 12 85 12 [4,3,9,0,1,0,10,5,0,6,2] [11] [] t157198 = true := by
  decide +kernel
def t157197 : CertTree := (.advance 1 3 t186038)
theorem t157197_ok : checkTreeNode 12 85 12 [4,3,9,0,1,10,0,5,0,6,2] [] [] t157197 = true := by
  dsimp only [t157197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186038_ok]
  decide +kernel
def t157196 : CertTree := (.branch false t186034 [(2,t186035),(5,t186036),(7,t186037)])
theorem t157196_ok : checkTreeNode 12 85 12 [4,3,0,10,1,0,5,0,9,6,2] [] [] t157196 = true := by
  dsimp only [t157196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186034_ok,t186035_ok,t186036_ok,t186037_ok]
  decide +kernel
def t157195 : CertTree := (.conflictDup 0 3 8 10)
theorem t157195_ok : checkTreeNode 12 85 12 [4,3,10,0,1,0,5,9,11,6,2] [] [] t157195 = true := by
  decide +kernel
def t157194 : CertTree := (.conflictDup 0 3 4 7)
theorem t157194_ok : checkTreeNode 12 85 12 [4,3,10,0,1,11,5,9,0,6,2] [] [] t157194 = true := by
  decide +kernel
def t157193 : CertTree := (.dual 20 [(1,p 0xb96940a49c89062873103186),(1,p 0x5cb4a04a4e4473143188),(1,p 0x2e52503c73143188)] [])
theorem t157193_ok : checkTreeNode 12 85 12 [4,3,10,11,1,0,5,9,0,6,2] [] [] t157193 = true := by
  decide +kernel
def t157192 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157192_ok : checkTreeNode 12 85 12 [4,3,10,0,1,0,5,9,0,6,2] [11] [] t157192 = true := by
  decide +kernel
def t157191 : CertTree := (.dual 11 [(1,p 0x44831468a41852082902),(1,p 0x3c73142908)] [])
theorem t157191_ok : checkTreeNode 12 85 12 [4,3,9,0,1,0,5,10,11,6,2] [] [] t157191 = true := by
  decide +kernel
def t157190 : CertTree := (.conflictDup 0 3 5 7)
theorem t157190_ok : checkTreeNode 12 85 12 [4,3,9,0,1,11,5,10,0,6,2] [] [] t157190 = true := by
  decide +kernel
def t157189 : CertTree := (.conflictDup 1 3 3 5)
theorem t157189_ok : checkTreeNode 12 85 12 [4,3,9,11,1,0,5,10,0,6,2] [] [] t157189 = true := by
  decide +kernel
def t157188 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t157188_ok : checkTreeNode 12 85 12 [4,3,9,0,1,0,5,10,0,6,2] [11] [] t157188 = true := by
  decide +kernel
def t157187 : CertTree := (.branch false t186030 [(3,t186031),(5,t186032),(7,t186033)])
theorem t157187_ok : checkTreeNode 12 85 12 [4,3,6,0,1,0,5,0,11,8,2] [] [] t157187 = true := by
  dsimp only [t157187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186030_ok,t186031_ok,t186032_ok,t186033_ok]
  decide +kernel
def t157186 : CertTree := (.branch false t186026 [(3,t186027),(5,t186028),(8,t186029)])
theorem t157186_ok : checkTreeNode 12 85 12 [4,3,6,0,1,0,5,11,0,8,2] [] [] t157186 = true := by
  dsimp only [t157186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t186026_ok,t186027_ok,t186028_ok,t186029_ok]
  decide +kernel
def t157185 : CertTree := (.dual 10000 [(1667,p 0xba2420e2c420c2104),(1666,p 0x1744841c2908)] [])
theorem t157185_ok : checkTreeNode 12 85 12 [4,3,6,0,1,11,5,0,0,8,2] [] [] t157185 = true := by
  decide +kernel
def t157184 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t157184_ok : checkTreeNode 12 85 12 [4,3,6,11,1,0,5,0,0,8,2] [] [] t157184 = true := by
  decide +kernel
def t157183 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t157183_ok : checkTreeNode 12 85 12 [4,3,6,0,1,0,5,0,0,8,2] [11] [] t157183 = true := by
  decide +kernel
def t117274 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t117274_ok : checkTreeNode 12 85 11 [4,3,0,0,1,0,9,5,10,6,2] [] [] t117274 = true := by
  decide +kernel
def t117273 : CertTree := (.advance 4 6 t157211)
theorem t117273_ok : checkTreeNode 12 85 11 [4,3,0,0,1,10,9,5,0,6,2] [] [] t117273 = true := by
  dsimp only [t117273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157211_ok]
  decide +kernel
def t117272 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t117272_ok : checkTreeNode 12 85 11 [4,3,0,10,1,0,9,5,0,6,2] [] [] t117272 = true := by
  decide +kernel
def t117271 : CertTree := (.branch false t157207 [(3,t157208),(5,t157209),(8,t157210)])
theorem t117271_ok : checkTreeNode 12 85 11 [4,3,10,0,1,0,9,5,0,6,2] [] [] t117271 = true := by
  dsimp only [t117271, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157207_ok,t157208_ok,t157209_ok,t157210_ok]
  decide +kernel
def t117270 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117270_ok : checkTreeNode 12 85 11 [4,3,0,0,1,0,9,5,0,6,2] [10] [] t117270 = true := by
  decide +kernel
def t117269 : CertTree := (.branch false t157202 [(2,t157203),(3,t157204),(6,t157205),(8,t157206)])
theorem t117269_ok : checkTreeNode 12 85 11 [4,3,0,0,1,9,0,5,0,6,2] [] [] t117269 = true := by
  dsimp only [t117269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157202_ok,t157203_ok,t157204_ok,t157205_ok,t157206_ok]
  decide +kernel
def t117268 : CertTree := (.conflictDup 0 3 8 10)
theorem t117268_ok : checkTreeNode 12 85 11 [4,3,9,0,1,0,0,5,10,6,2] [] [] t117268 = true := by
  decide +kernel
def t117267 : CertTree := (.branch false t157198 [(3,t157199),(5,t157200),(8,t157201)])
theorem t117267_ok : checkTreeNode 12 85 11 [4,3,9,0,1,0,10,5,0,6,2] [] [] t117267 = true := by
  dsimp only [t117267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157198_ok,t157199_ok,t157200_ok,t157201_ok]
  decide +kernel
def t117266 : CertTree := (.advance 4 6 t157197)
theorem t117266_ok : checkTreeNode 12 85 11 [4,3,9,0,1,10,0,5,0,6,2] [] [] t117266 = true := by
  dsimp only [t117266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157197_ok]
  decide +kernel
def t117265 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t117265_ok : checkTreeNode 12 85 11 [4,3,9,10,1,0,0,5,0,6,2] [] [] t117265 = true := by
  decide +kernel
def t117264 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t117264_ok : checkTreeNode 12 85 11 [4,3,9,0,1,0,0,5,0,6,2] [10] [] t117264 = true := by
  decide +kernel
def t117263 : CertTree := (.conflictDup 6 8 8 10)
theorem t117263_ok : checkTreeNode 12 85 11 [4,3,0,0,1,0,5,10,9,6,2] [] [] t117263 = true := by
  decide +kernel
def t117262 : CertTree := (.conflictDup 5 7 8 10)
theorem t117262_ok : checkTreeNode 12 85 11 [4,3,0,0,1,10,5,0,9,6,2] [] [] t117262 = true := by
  decide +kernel
def t117261 : CertTree := (.advance 3 5 t157196)
theorem t117261_ok : checkTreeNode 12 85 11 [4,3,0,10,1,0,5,0,9,6,2] [] [] t117261 = true := by
  dsimp only [t117261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157196_ok]
  decide +kernel
def t117260 : CertTree := (.conflictDup 0 3 8 11)
theorem t117260_ok : checkTreeNode 12 85 11 [4,3,10,0,1,0,5,0,9,6,2] [] [] t117260 = true := by
  decide +kernel
def t117259 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t117259_ok : checkTreeNode 12 85 11 [4,3,0,0,1,0,5,0,9,6,2] [10] [] t117259 = true := by
  decide +kernel
def t117258 : CertTree := (.dual 10001 [(392,p 0x992628f2c518828c2),(588,p 0x890628d2c518828c2),(393,p 0x88e628b1c318818c2)] [])
theorem t117258_ok : checkTreeNode 12 85 11 [4,3,0,0,1,0,5,9,10,6,2] [] [] t117258 = true := by
  decide +kernel
def t117257 : CertTree := (.dual 2 [(1,p 0xa4a458e18c4)] [])
theorem t117257_ok : checkTreeNode 12 85 11 [4,3,0,0,1,10,5,9,0,6,2] [] [] t117257 = true := by
  decide +kernel
def t117256 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2),(1,p 0x318c)] [])
theorem t117256_ok : checkTreeNode 12 85 11 [4,3,0,10,1,0,5,9,0,6,2] [] [] t117256 = true := by
  decide +kernel
def t117255 : CertTree := (.branch false t157192 [(3,t157193),(5,t157194),(8,t157195)])
theorem t117255_ok : checkTreeNode 12 85 11 [4,3,10,0,1,0,5,9,0,6,2] [] [] t117255 = true := by
  dsimp only [t117255, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157192_ok,t157193_ok,t157194_ok,t157195_ok]
  decide +kernel
def t117254 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t117254_ok : checkTreeNode 12 85 11 [4,3,0,0,1,0,5,9,0,6,2] [10] [] t117254 = true := by
  decide +kernel
def t117253 : CertTree := (.conflictDup 0 3 8 10)
theorem t117253_ok : checkTreeNode 12 85 11 [4,3,9,0,1,0,5,0,10,6,2] [] [] t117253 = true := by
  decide +kernel
def t117252 : CertTree := (.branch false t157188 [(3,t157189),(5,t157190),(8,t157191)])
theorem t117252_ok : checkTreeNode 12 85 11 [4,3,9,0,1,0,5,10,0,6,2] [] [] t117252 = true := by
  dsimp only [t117252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157188_ok,t157189_ok,t157190_ok,t157191_ok]
  decide +kernel
def t117251 : CertTree := (.conflictDup 0 3 4 7)
theorem t117251_ok : checkTreeNode 12 85 11 [4,3,9,0,1,10,5,0,0,6,2] [] [] t117251 = true := by
  decide +kernel
def t117250 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t117250_ok : checkTreeNode 12 85 11 [4,3,9,10,1,0,5,0,0,6,2] [] [] t117250 = true := by
  decide +kernel
def t117249 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t117249_ok : checkTreeNode 12 85 11 [4,3,9,0,1,0,5,0,0,6,2] [10] [] t117249 = true := by
  decide +kernel
def t117248 : CertTree := (.branch false t157183 [(3,t157184),(5,t157185),(7,t157186),(8,t157187)])
theorem t117248_ok : checkTreeNode 12 85 11 [4,3,6,0,1,0,5,0,0,8,2] [] [] t117248 = true := by
  dsimp only [t117248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t157183_ok,t157184_ok,t157185_ok,t157186_ok,t157187_ok]
  decide +kernel
def t78325 : CertTree := (.conflictDup 6 8 8 11)
theorem t78325_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,6,9,5,8,2] [] [] t78325 = true := by
  decide +kernel
def t78324 : CertTree := (.conflictDup 4 6 9 11)
theorem t78324_ok : checkTreeNode 12 85 10 [4,3,0,0,1,9,6,0,5,8,2] [] [] t78324 = true := by
  decide +kernel
def t78323 : CertTree := (.conflictDup 3 5 9 11)
theorem t78323_ok : checkTreeNode 12 85 10 [4,3,0,9,1,0,6,0,5,8,2] [] [] t78323 = true := by
  decide +kernel
def t78322 : CertTree := (.dual 10000 [(476,p 0x2e4a0e3c731468a41852082902),(476,p 0x1725071e398a2c520c2904),(1429,p 0x26420e3c73142908)] [])
theorem t78322_ok : checkTreeNode 12 85 10 [4,3,9,0,1,0,6,0,5,8,2] [] [] t78322 = true := by
  decide +kernel
def t78321 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78321_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,6,0,5,8,2] [9] [] t78321 = true := by
  decide +kernel
def t78320 : CertTree := (.dual 4 [(1,p 0x2268c628b1c318818c2),(1,p 0x44d18c51618c6)] [])
theorem t78320_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,0,5,9,6,2] [] [] t78320 = true := by
  decide +kernel
def t78319 : CertTree := (.branch false t117270 [(2,t117271),(3,t117272),(5,t117273),(8,t117274)])
theorem t78319_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,9,5,0,6,2] [] [] t78319 = true := by
  dsimp only [t78319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117270_ok,t117271_ok,t117272_ok,t117273_ok,t117274_ok]
  decide +kernel
def t78318 : CertTree := (.advance 4 6 t117269)
theorem t78318_ok : checkTreeNode 12 85 10 [4,3,0,0,1,9,0,5,0,6,2] [] [] t78318 = true := by
  dsimp only [t78318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117269_ok]
  decide +kernel
def t78317 : CertTree := (.dual 10002 [(968,p 0xb969417448314398834518828c2),(322,p 0xa92940f34631418c6),(323,p 0x25291a318a)] [])
theorem t78317_ok : checkTreeNode 12 85 10 [4,3,0,9,1,0,0,5,0,6,2] [] [] t78317 = true := by
  decide +kernel
def t78316 : CertTree := (.branch false t117264 [(3,t117265),(5,t117266),(6,t117267),(8,t117268)])
theorem t78316_ok : checkTreeNode 12 85 10 [4,3,9,0,1,0,0,5,0,6,2] [] [] t78316 = true := by
  dsimp only [t78316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117264_ok,t117265_ok,t117266_ok,t117267_ok,t117268_ok]
  decide +kernel
def t78315 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t78315_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,0,5,0,6,2] [9] [] t78315 = true := by
  decide +kernel
def t78314 : CertTree := (.branch false t117259 [(2,t117260),(3,t117261),(5,t117262),(7,t117263)])
theorem t78314_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,5,0,9,6,2] [] [] t78314 = true := by
  dsimp only [t78314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117259_ok,t117260_ok,t117261_ok,t117262_ok,t117263_ok]
  decide +kernel
def t78313 : CertTree := (.branch false t117254 [(2,t117255),(3,t117256),(5,t117257),(8,t117258)])
theorem t78313_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,5,9,0,6,2] [] [] t78313 = true := by
  dsimp only [t78313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117254_ok,t117255_ok,t117256_ok,t117257_ok,t117258_ok]
  decide +kernel
def t78312 : CertTree := (.dual 9994 [(169,p 0xbae5a0e2d061682913c718830c2),(170,p 0xbae5a0e29061482913c718830c2),(169,p 0xbae5a0e29061482913c618830c2),(1017,p 0x2e890838b1c318818c2)] [])
theorem t78312_ok : checkTreeNode 12 85 10 [4,3,0,0,1,9,5,0,0,6,2] [] [] t78312 = true := by
  decide +kernel
def t78311 : CertTree := (.dual 10000 [(556,p 0xbae5a0e44831439882c518828c2),(555,p 0xbae4a0e44831439882c518828c2),(556,p 0x25291a318a),(555,p 0x4a52)] [])
theorem t78311_ok : checkTreeNode 12 85 10 [4,3,0,9,1,0,5,0,0,6,2] [] [] t78311 = true := by
  decide +kernel
def t78310 : CertTree := (.branch false t117249 [(3,t117250),(5,t117251),(7,t117252),(8,t117253)])
theorem t78310_ok : checkTreeNode 12 85 10 [4,3,9,0,1,0,5,0,0,6,2] [] [] t78310 = true := by
  dsimp only [t78310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117249_ok,t117250_ok,t117251_ok,t117252_ok,t117253_ok]
  decide +kernel
def t78309 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78309_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,5,0,0,6,2] [9] [] t78309 = true := by
  decide +kernel
def t78308 : CertTree := (.conflictDup 6 8 8 10)
theorem t78308_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,5,9,6,8,2] [] [] t78308 = true := by
  decide +kernel
def t78307 : CertTree := (.conflictDup 4 6 9 11)
theorem t78307_ok : checkTreeNode 12 85 10 [4,3,0,0,1,9,5,0,6,8,2] [] [] t78307 = true := by
  decide +kernel
def t78306 : CertTree := (.conflictDup 3 5 9 11)
theorem t78306_ok : checkTreeNode 12 85 10 [4,3,0,9,1,0,5,0,6,8,2] [] [] t78306 = true := by
  decide +kernel
def t78305 : CertTree := (.conflictDup 0 3 8 11)
theorem t78305_ok : checkTreeNode 12 85 10 [4,3,9,0,1,0,5,0,6,8,2] [] [] t78305 = true := by
  decide +kernel
def t78304 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t78304_ok : checkTreeNode 12 85 10 [4,3,0,0,1,0,5,0,6,8,2] [9] [] t78304 = true := by
  decide +kernel
def t78303 : CertTree := (.advance 9 11 t117248)
theorem t78303_ok : checkTreeNode 12 85 10 [4,3,6,0,1,0,5,0,0,8,2] [] [] t78303 = true := by
  dsimp only [t78303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t117248_ok]
  decide +kernel
def t42556 : CertTree := (.branch false t78321 [(2,t78322),(3,t78323),(5,t78324),(7,t78325)])
theorem t42556_ok : checkTreeNode 12 85 9 [4,3,0,0,1,0,6,0,5,8,2] [] [] t42556 = true := by
  dsimp only [t42556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78321_ok,t78322_ok,t78323_ok,t78324_ok,t78325_ok]
  decide +kernel
def t42555 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42555_ok : checkTreeNode 12 85 9 [4,3,0,0,1,0,6,8,5,0,2] [] [] t42555 = true := by
  decide +kernel
def t42554 : CertTree := (.dual 10006 [(455,p 0x172d492e5a0e2d061282913c718830c2),(909,p 0x5cb524990838b1c318818c2),(454,p 0xb96a48842058e18c4)] [])
theorem t42554_ok : checkTreeNode 12 85 9 [4,3,0,0,1,8,6,0,5,0,2] [] [] t42554 = true := by
  decide +kernel
def t42553 : CertTree := (.dual 20 [(1,p 0x172d492e5a0e4c9314398834618828c2),(1,p 0x172d492e4a0e44831439882c518828c2),(6,p 0x5294)] [])
theorem t42553_ok : checkTreeNode 12 85 9 [4,3,0,8,1,0,6,0,5,0,2] [] [] t42553 = true := by
  decide +kernel
def t42552 : CertTree := (.dual 20 [(1,p 0x172d492e5a0e44831478a41852082902),(1,p 0xb96a49325071e398a2c520c2904),(2,p 0x172d4926420e3c73142908)] [])
theorem t42552_ok : checkTreeNode 12 85 9 [4,3,8,0,1,0,6,0,5,0,2] [] [] t42552 = true := by
  decide +kernel
def t42551 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42551_ok : checkTreeNode 12 85 9 [4,3,0,0,1,0,6,0,5,0,2] [8] [] t42551 = true := by
  decide +kernel
def t42550 : CertTree := (.branch false t78315 [(2,t78316),(3,t78317),(5,t78318),(6,t78319),(8,t78320)])
theorem t42550_ok : checkTreeNode 12 85 9 [4,3,0,0,1,0,0,5,0,6,2] [] [] t42550 = true := by
  dsimp only [t42550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78315_ok,t78316_ok,t78317_ok,t78318_ok,t78319_ok,t78320_ok]
  decide +kernel
def t42549 : CertTree := (.branch false t78309 [(2,t78310),(3,t78311),(5,t78312),(7,t78313),(8,t78314)])
theorem t42549_ok : checkTreeNode 12 85 9 [4,3,0,0,1,0,5,0,0,6,2] [] [] t42549 = true := by
  dsimp only [t42549, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78309_ok,t78310_ok,t78311_ok,t78312_ok,t78313_ok,t78314_ok]
  decide +kernel
def t42548 : CertTree := (.branch false t78304 [(2,t78305),(3,t78306),(5,t78307),(7,t78308)])
theorem t42548_ok : checkTreeNode 12 85 9 [4,3,0,0,1,0,5,0,6,8,2] [] [] t42548 = true := by
  dsimp only [t42548, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78304_ok,t78305_ok,t78306_ok,t78307_ok,t78308_ok]
  decide +kernel
def t42547 : CertTree := (.dual 10002 [(93,p 0x172d4916a40b51c992628f34518828c2),(561,p 0x172d4916a40b51c990628f34518828c2),(94,p 0x172d4916a40b51c990628f2c518828c2),(327,p 0x5cb52478e628b1c318818c2),(514,p 0x5cb52468c628b1c318818c2),(93,p 0xb96a48d18c51618c6),(94,p 0x2e5292)] [])
theorem t42547_ok : checkTreeNode 12 85 9 [4,3,0,0,1,0,5,8,6,0,2] [] [] t42547 = true := by
  decide +kernel
def t42546 : CertTree := (.dual 10001 [(488,p 0x172d492e520e250612828f34618830c2),(975,p 0x5cb524990838d1c318818c2),(244,p 0x172d4912840d1c318818c2),(488,p 0x16a50842018c6),(732,p 0xa5284210)] [])
theorem t42546_ok : checkTreeNode 12 85 9 [4,3,0,0,1,8,5,0,6,0,2] [] [] t42546 = true := by
  decide +kernel
def t42545 : CertTree := (.dual 20 [(1,p 0x172d492e5a0e4c9314398834618828c2),(1,p 0x172d492e4a0e44831439882c518828c2),(6,p 0x5294)] [])
theorem t42545_ok : checkTreeNode 12 85 9 [4,3,0,8,1,0,5,0,6,0,2] [] [] t42545 = true := by
  decide +kernel
def t42544 : CertTree := (.dual 20 [(1,p 0x172d492e5a0e44831478a41852082902),(1,p 0xb96a49325071e398a2c520c2904),(2,p 0x172d4926420e3c73142908)] [])
theorem t42544_ok : checkTreeNode 12 85 9 [4,3,8,0,1,0,5,0,6,0,2] [] [] t42544 = true := by
  decide +kernel
def t42543 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c990628f34518828c2),(1,p 0x2e5a925c941c88e628d2c418820c2),(2,p 0x2e5a925c841c88e628d24418820c2),(3,p 0x2e5a9244841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t42543_ok : checkTreeNode 12 85 9 [4,3,0,0,1,0,5,0,6,0,2] [8] [] t42543 = true := by
  decide +kernel
def t42542 : CertTree := (.advance 1 3 t78303)
theorem t42542_ok : checkTreeNode 12 85 9 [4,3,6,0,1,0,5,0,0,8,2] [] [] t42542 = true := by
  dsimp only [t42542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t78303_ok]
  decide +kernel
def t42541 : CertTree := (.dual 11 [(1,p 0x172d492e4a0e44831468a41852082902),(1,p 0x172d4926420e3c73142908),(1,p 0x5294)] [])
theorem t42541_ok : checkTreeNode 12 85 9 [4,3,6,0,1,0,5,0,8,0,2] [] [] t42541 = true := by
  decide +kernel
def t42540 : CertTree := (.conflictDup 0 3 6 8)
theorem t42540_ok : checkTreeNode 12 85 9 [4,3,6,0,1,0,5,8,0,0,2] [] [] t42540 = true := by
  decide +kernel
def t42539 : CertTree := (.conflictDup 0 3 5 7)
theorem t42539_ok : checkTreeNode 12 85 9 [4,3,6,0,1,8,5,0,0,0,2] [] [] t42539 = true := by
  decide +kernel
def t42538 : CertTree := (.conflictDup 1 3 3 5)
theorem t42538_ok : checkTreeNode 12 85 9 [4,3,6,8,1,0,5,0,0,0,2] [] [] t42538 = true := by
  decide +kernel
def t42537 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e4c831478c41852082902),(1,p 0x2ebae4a0e44731468a41842082102),(2,p 0x2ebae420e44731468841842082102),(3,p 0x2eba2420e3c63142908),(1,p 0x2d4a1084063182108)] [])
theorem t42537_ok : checkTreeNode 12 85 9 [4,3,6,0,1,0,5,0,0,0,2] [8] [] t42537 = true := by
  decide +kernel
def t21324 : CertTree := (.branch false t42551 [(2,t42552),(3,t42553),(5,t42554),(7,t42555),(9,t42556)])
theorem t21324_ok : checkTreeNode 12 85 8 [4,3,0,0,1,0,6,0,5,0,2] [] [] t21324 = true := by
  dsimp only [t21324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42551_ok,t42552_ok,t42553_ok,t42554_ok,t42555_ok,t42556_ok]
  decide +kernel
def t21323 : CertTree := (.advance 9 11 t42550)
theorem t21323_ok : checkTreeNode 12 85 8 [4,3,0,0,1,0,0,5,0,6,2] [] [] t21323 = true := by
  dsimp only [t21323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42550_ok]
  decide +kernel
def t21322 : CertTree := (.advance 9 11 t42549)
theorem t21322_ok : checkTreeNode 12 85 8 [4,3,0,0,1,0,5,0,0,6,2] [] [] t21322 = true := by
  dsimp only [t21322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42549_ok]
  decide +kernel
def t21321 : CertTree := (.branch false t42543 [(2,t42544),(3,t42545),(5,t42546),(7,t42547),(9,t42548)])
theorem t21321_ok : checkTreeNode 12 85 8 [4,3,0,0,1,0,5,0,6,0,2] [] [] t21321 = true := by
  dsimp only [t21321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42543_ok,t42544_ok,t42545_ok,t42546_ok,t42547_ok,t42548_ok]
  decide +kernel
def t21320 : CertTree := (.branch false t42537 [(3,t42538),(5,t42539),(7,t42540),(8,t42541),(9,t42542)])
theorem t21320_ok : checkTreeNode 12 85 8 [4,3,6,0,1,0,5,0,0,0,2] [] [] t21320 = true := by
  dsimp only [t21320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42537_ok,t42538_ok,t42539_ok,t42540_ok,t42541_ok,t42542_ok]
  decide +kernel
def t10205 : CertTree := (.dual 4 [(1,p 0x99e68c628b1c318818c2),(1,p 0x133cd18c51618c6),(2,p 0x39ce)] [])
theorem t10205_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,0,0,5,6,2] [] [] t10205 = true := by
  decide +kernel
def t10204 : CertTree := (.dual 10003 [(732,p 0x2e5a922d482e992628f34518828c2),(244,p 0x2e5a9229482268c628b1c318818c2),(487,p 0x172d491e68c628b1c318818c2),(244,p 0xb96a48f34631458e18c4)] [])
theorem t10204_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,0,6,5,0,2] [] [] t10204 = true := by
  decide +kernel
def t10203 : CertTree := (.advance 0 2 t21324)
theorem t10203_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,6,0,5,0,2] [] [] t10203 = true := by
  dsimp only [t10203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21324_ok]
  decide +kernel
def t10202 : CertTree := (.conflictDup 0 2 4 6)
theorem t10202_ok : checkTreeNode 12 85 7 [4,3,0,0,1,6,0,0,5,0,2] [] [] t10202 = true := by
  decide +kernel
def t10201 : CertTree := (.conflictDup 0 2 3 5)
theorem t10201_ok : checkTreeNode 12 85 7 [4,3,0,6,1,0,0,0,5,0,2] [] [] t10201 = true := by
  decide +kernel
def t10200 : CertTree := (.dual 10000 [(698,p 0x2e5a925d344831468a41852082902),(232,p 0x172d492a99e398a2c520c2904),(930,p 0x2e5a924d13c73142908),(233,p 0x2e5a924cf3463142908)] [])
theorem t10200_ok : checkTreeNode 12 85 7 [4,3,6,0,1,0,0,0,5,0,2] [] [] t10200 = true := by
  decide +kernel
def t10199 : CertTree := (.dual 48 [(2,p 0x5cb524bae990628f34518828c2),(1,p 0x5cb524ba688e628d2c418820c2),(2,p 0x5cb524ba288e628d24418820c2),(3,p 0x5cb5248a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t10199_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,0,0,5,0,2] [6] [] t10199 = true := by
  decide +kernel
def t10198 : CertTree := (.advance 0 2 t21323)
theorem t10198_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,0,5,0,6,2] [] [] t10198 = true := by
  dsimp only [t10198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21323_ok]
  decide +kernel
def t10197 : CertTree := (.dual 10003 [(732,p 0x2e5a922d482e992628f34518828c2),(244,p 0x2e5a9229482268c628b1c318818c2),(487,p 0x172d491e68c628b1c318818c2),(244,p 0xb96a48f34631458e18c4)] [])
theorem t10197_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,0,5,6,0,2] [] [] t10197 = true := by
  decide +kernel
def t10196 : CertTree := (.dual 10002 [(76,p 0x2eb96940b49cb96629144718838c2),(303,p 0x2eb96940b49c992628f34518828c2),(227,p 0x2eb96940b49c992628f2c518828c2),(303,p 0x2eb96940b49c990628f2c518828c2),(985,p 0xb52818c6)] [])
theorem t10196_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,6,5,0,0,2] [] [] t10196 = true := by
  decide +kernel
def t10195 : CertTree := (.conflictDup 0 2 4 6)
theorem t10195_ok : checkTreeNode 12 85 7 [4,3,0,0,1,6,0,5,0,0,2] [] [] t10195 = true := by
  decide +kernel
def t10194 : CertTree := (.conflictDup 0 2 3 5)
theorem t10194_ok : checkTreeNode 12 85 7 [4,3,0,6,1,0,0,5,0,0,2] [] [] t10194 = true := by
  decide +kernel
def t10193 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t10193_ok : checkTreeNode 12 85 7 [4,3,6,0,1,0,0,5,0,0,2] [] [] t10193 = true := by
  decide +kernel
def t10192 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t10192_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,0,5,0,0,2] [6] [] t10192 = true := by
  decide +kernel
def t10191 : CertTree := (.advance 0 2 t21322)
theorem t10191_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,5,0,0,6,2] [] [] t10191 = true := by
  dsimp only [t10191, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21322_ok]
  decide +kernel
def t10190 : CertTree := (.advance 0 2 t21321)
theorem t10190_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,5,0,6,0,2] [] [] t10190 = true := by
  dsimp only [t10190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21321_ok]
  decide +kernel
def t10189 : CertTree := (.dual 10002 [(76,p 0x2eb96940b49cb96629144718838c2),(303,p 0x2eb96940b49c992628f34518828c2),(227,p 0x2eb96940b49c992628f2c518828c2),(303,p 0x2eb96940b49c990628f2c518828c2),(985,p 0xb52818c6)] [])
theorem t10189_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,5,6,0,0,2] [] [] t10189 = true := by
  decide +kernel
def t10188 : CertTree := (.conflictDup 0 2 4 6)
theorem t10188_ok : checkTreeNode 12 85 7 [4,3,0,0,1,6,5,0,0,0,2] [] [] t10188 = true := by
  decide +kernel
def t10187 : CertTree := (.conflictDup 0 2 3 5)
theorem t10187_ok : checkTreeNode 12 85 7 [4,3,0,6,1,0,5,0,0,0,2] [] [] t10187 = true := by
  decide +kernel
def t10186 : CertTree := (.advance 0 2 t21320)
theorem t10186_ok : checkTreeNode 12 85 7 [4,3,6,0,1,0,5,0,0,0,2] [] [] t10186 = true := by
  dsimp only [t10186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21320_ok]
  decide +kernel
def t10185 : CertTree := (.dual 48 [(2,p 0x5d75cb41c990628f34518828c2),(1,p 0x5d75c941c88e628d2c418820c2),(2,p 0x5d75c841c88e628d24418820c2),(3,p 0x5d744841c78c628b1c318818c2),(1,p 0x2d4a1084063182108)] [])
theorem t10185_ok : checkTreeNode 12 85 7 [4,3,0,0,1,0,5,0,0,0,2] [6] [] t10185 = true := by
  decide +kernel
def t4110 : CertTree := (.conflictDup 0 2 9 11)
theorem t4110_ok : checkTreeNode 12 85 6 [4,3,0,0,1,0,0,0,0,5,2] [] [] t4110 = true := by
  decide +kernel
def t4109 : CertTree := (.branch false t10199 [(2,t10200),(3,t10201),(5,t10202),(6,t10203),(7,t10204),(9,t10205)])
theorem t4109_ok : checkTreeNode 12 85 6 [4,3,0,0,1,0,0,0,5,0,2] [] [] t4109 = true := by
  dsimp only [t4109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10199_ok,t10200_ok,t10201_ok,t10202_ok,t10203_ok,t10204_ok,t10205_ok]
  decide +kernel
def t4108 : CertTree := (.branch false t10192 [(2,t10193),(3,t10194),(5,t10195),(6,t10196),(8,t10197),(9,t10198)])
theorem t4108_ok : checkTreeNode 12 85 6 [4,3,0,0,1,0,0,5,0,0,2] [] [] t4108 = true := by
  dsimp only [t4108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10192_ok,t10193_ok,t10194_ok,t10195_ok,t10196_ok,t10197_ok,t10198_ok]
  decide +kernel
def t4107 : CertTree := (.branch false t10185 [(2,t10186),(3,t10187),(5,t10188),(7,t10189),(8,t10190),(9,t10191)])
theorem t4107_ok : checkTreeNode 12 85 6 [4,3,0,0,1,0,5,0,0,0,2] [] [] t4107 = true := by
  dsimp only [t4107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t10185_ok,t10186_ok,t10187_ok,t10188_ok,t10189_ok,t10190_ok,t10191_ok]
  decide +kernel
def t4106 : CertTree := (.dual 9998 [(294,p 0x5d75d728e61472913c618830c2),(294,p 0x5d75d524e612728f34618830c2),(294,p 0x5d74d11ce60e728d1c318818c2),(294,p 0x5d74cf1ce60e728d1c318818c2),(883,p 0x174c842018c6),(882,p 0x5294)] [])
theorem t4106_ok : checkTreeNode 12 85 6 [4,3,0,0,1,5,0,0,0,0,2] [] [] t4106 = true := by
  decide +kernel
def t4105 : CertTree := (.dual 10003 [(526,p 0x5d75d5448314398834518828c2),(527,p 0x5d75d344731439882c518828c2),(1579,p 0xba689e318c),(526,p 0x4a52)] [])
theorem t4105_ok : checkTreeNode 12 85 6 [4,3,0,5,1,0,0,0,0,0,2] [] [] t4105 = true := by
  decide +kernel
def t4104 : CertTree := (.dual 10001 [(909,p 0x5d75d344831468a41852082902),(455,p 0x175d344f1cc5162906),(909,p 0x2e9a279a318a),(454,p 0x2e9a239ce),(455,p 0x94a439ce)] [])
theorem t4104_ok : checkTreeNode 12 85 6 [4,3,5,0,1,0,0,0,0,0,2] [] [] t4104 = true := by
  decide +kernel
def t4103 : CertTree := (.dual 48 [(2,p 0xbaebae990628f34518828c2),(1,p 0xbaeba688e628d2c418820c2),(2,p 0xbaeba288e628d24418820c2),(3,p 0xbae8a278c628b1c318818c2),(1,p 0x16a5113c63182108)] [])
theorem t4103_ok : checkTreeNode 12 85 6 [4,3,0,0,1,0,0,0,0,0,2] [5] [] t4103 = true := by
  decide +kernel
def t1392 : CertTree := (.dual 10004 [(455,p 0xb96a4975d324c51e68a310b),(454,p 0xb96a4974cf1cc51a58a3107),(455,p 0xb96a49344f1cc5163863107),(454,p 0xb96a4913cd18c5163863105)] [])
theorem t1392_ok : checkTreeNode 12 85 5 [0,3,0,0,1,0,0,0,4,0,2] [] [] t1392 = true := by
  decide +kernel
def t1391 : CertTree := (.dual 10003 [(1429,p 0xbae5a504d120c51a58a3107),(1428,p 0x14a503)] [])
theorem t1391_ok : checkTreeNode 12 85 5 [0,3,0,0,1,0,0,4,0,0,2] [] [] t1391 = true := by
  decide +kernel
def t1390 : CertTree := (.dual 10000 [(833,p 0xbaeb96839120c51e58a310b),(834,p 0xbae890838f1cc5163863107)] [])
theorem t1390_ok : checkTreeNode 12 85 5 [0,3,0,0,1,0,4,0,0,0,2] [] [] t1390 = true := by
  decide +kernel
def t1389 : CertTree := (.dual 10003 [(179,p 0xbaebae49cc24e51e68c310d),(357,p 0xbaebaa49cc24e51e68c310d),(893,p 0xbae9a239cc1ce51a3863107),(178,p 0x5d74cf1ce6163863107),(179,p 0x174c84203863105),(714,p 0x2d4a108405)] [])
theorem t1389_ok : checkTreeNode 12 85 5 [0,3,0,0,1,4,0,0,0,0,2] [] [] t1389 = true := by
  decide +kernel
def t1388 : CertTree := (.dual 9999 [(217,p 0xbaebae990628831068c310d),(218,p 0xbaebae990628731068a310b),(579,p 0xbaebaa78e628731058a310b),(145,p 0x175d33cd18c50c6205),(145,p 0x175d13cd18c50c6205),(508,p 0x2d4a2278c6305),(145,p 0xb52878c6305)] [])
theorem t1388_ok : checkTreeNode 12 85 5 [0,3,0,4,1,0,0,0,0,0,2] [] [] t1388 = true := by
  decide +kernel
def t1387 : CertTree := (.dual 10000 [(833,p 0xbaeba6890628d18830a410b),(834,p 0x175d344f1cc50a4207),(833,p 0xba688e7387)] [])
theorem t1387_ok : checkTreeNode 12 85 5 [0,3,4,0,1,0,0,0,0,0,2] [] [] t1387 = true := by
  decide +kernel
def t1386 : CertTree := (.branch false t4103 [(2,t4104),(3,t4105),(5,t4106),(6,t4107),(7,t4108),(8,t4109),(9,t4110)])
theorem t1386_ok : checkTreeNode 12 85 5 [4,3,0,0,1,0,0,0,0,0,2] [] [] t1386 = true := by
  dsimp only [t1386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4103_ok,t4104_ok,t4105_ok,t4106_ok,t4107_ok,t4108_ok,t4109_ok,t4110_ok]
  decide +kernel
end Pure12L85
