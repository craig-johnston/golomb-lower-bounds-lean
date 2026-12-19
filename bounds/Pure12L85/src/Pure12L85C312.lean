import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211174 : CertTree := (.conflictDup 3 6 7 11)
theorem t211174_ok : checkTreeNode 12 85 19 [1,10,4,18,6,3,13,8,12,5,2] [] [] t211174 = true := by
  decide +kernel
def t211173 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211173_ok : checkTreeNode 12 85 19 [1,10,4,0,6,3,13,8,12,5,2] [18] [] t211173 = true := by
  decide +kernel
def t211035 : CertTree := (.branch false t211173 [(3,t211174)])
theorem t211035_ok : checkTreeNode 12 85 18 [1,10,4,0,6,3,13,8,12,5,2] [] [] t211035 = true := by
  dsimp only [t211035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211173_ok,t211174_ok]
  decide +kernel
def t210607 : CertTree := (.conflictDup 4 7 8 11)
theorem t210607_ok : checkTreeNode 12 85 17 [1,9,4,0,8,3,12,6,16,5,2] [] [] t210607 = true := by
  decide +kernel
def t210606 : CertTree := (.conflictDup 1 4 4 8)
theorem t210606_ok : checkTreeNode 12 85 17 [1,9,4,16,8,3,12,6,0,5,2] [] [] t210606 = true := by
  decide +kernel
def t210605 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210605_ok : checkTreeNode 12 85 17 [1,9,4,0,8,3,12,6,0,5,2] [16] [] t210605 = true := by
  decide +kernel
def t210604 : CertTree := (.advance 8 10 t211035)
theorem t210604_ok : checkTreeNode 12 85 17 [1,10,4,0,6,3,13,8,12,5,2] [] [] t210604 = true := by
  dsimp only [t210604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211035_ok]
  decide +kernel
def t209413 : CertTree := (.conflictDup 5 7 7 9)
theorem t209413_ok : checkTreeNode 12 85 16 [1,9,4,0,8,3,15,6,12,5,2] [] [] t209413 = true := by
  decide +kernel
def t209412 : CertTree := (.conflictDup 2 4 8 11)
theorem t209412_ok : checkTreeNode 12 85 16 [1,9,4,15,8,3,0,6,12,5,2] [] [] t209412 = true := by
  decide +kernel
def t209411 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t209411_ok : checkTreeNode 12 85 16 [1,9,4,0,8,3,0,6,12,5,2] [15] [] t209411 = true := by
  decide +kernel
def t209410 : CertTree := (.branch false t210605 [(3,t210606),(8,t210607)])
theorem t209410_ok : checkTreeNode 12 85 16 [1,9,4,0,8,3,12,6,0,5,2] [] [] t209410 = true := by
  dsimp only [t209410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210605_ok,t210606_ok,t210607_ok]
  decide +kernel
def t209409 : CertTree := (.advance 5 7 t210604)
theorem t209409_ok : checkTreeNode 12 85 16 [1,10,4,0,6,3,13,8,12,5,2] [] [] t209409 = true := by
  dsimp only [t209409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210604_ok]
  decide +kernel
def t205481 : CertTree := (.branch false t209411 [(3,t209412),(6,t209413)])
theorem t205481_ok : checkTreeNode 12 85 15 [1,9,4,0,8,3,0,6,12,5,2] [] [] t205481 = true := by
  dsimp only [t205481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209411_ok,t209412_ok,t209413_ok]
  decide +kernel
def t205480 : CertTree := (.advance 5 7 t209410)
theorem t205480_ok : checkTreeNode 12 85 15 [1,9,4,0,8,3,12,6,0,5,2] [] [] t205480 = true := by
  dsimp only [t205480, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209410_ok]
  decide +kernel
def t205479 : CertTree := (.conflictDup 5 8 8 11)
theorem t205479_ok : checkTreeNode 12 85 15 [1,11,4,0,6,3,10,8,14,5,2] [] [] t205479 = true := by
  decide +kernel
def t205478 : CertTree := (.conflictDup 2 4 6 8)
theorem t205478_ok : checkTreeNode 12 85 15 [1,11,4,14,6,3,10,8,0,5,2] [] [] t205478 = true := by
  decide +kernel
def t205477 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t205477_ok : checkTreeNode 12 85 15 [1,11,4,0,6,3,10,8,0,5,2] [14] [] t205477 = true := by
  decide +kernel
def t205476 : CertTree := (.advance 0 3 t209409)
theorem t205476_ok : checkTreeNode 12 85 15 [1,10,4,0,6,3,13,8,12,5,2] [] [] t205476 = true := by
  dsimp only [t205476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209409_ok]
  decide +kernel
def t195138 : CertTree := (.advance 0 3 t205481)
theorem t195138_ok : checkTreeNode 12 85 14 [1,9,4,0,8,3,0,6,12,5,2] [] [] t195138 = true := by
  dsimp only [t195138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205481_ok]
  decide +kernel
def t195137 : CertTree := (.advance 0 3 t205480)
theorem t195137_ok : checkTreeNode 12 85 14 [1,9,4,0,8,3,12,6,0,5,2] [] [] t195137 = true := by
  dsimp only [t195137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205480_ok]
  decide +kernel
def t195136 : CertTree := (.branch false t205477 [(3,t205478),(8,t205479)])
theorem t195136_ok : checkTreeNode 12 85 14 [1,11,4,0,6,3,10,8,0,5,2] [] [] t195136 = true := by
  dsimp only [t195136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205477_ok,t205478_ok,t205479_ok]
  decide +kernel
def t195135 : CertTree := (.advance 1 3 t205476)
theorem t195135_ok : checkTreeNode 12 85 14 [1,10,4,0,6,3,13,8,12,5,2] [] [] t195135 = true := by
  dsimp only [t195135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205476_ok]
  decide +kernel
def t195134 : CertTree := (.conflictDup 3 5 8 11)
theorem t195134_ok : checkTreeNode 12 85 14 [1,10,4,13,6,3,0,8,12,5,2] [] [] t195134 = true := by
  decide +kernel
def t195133 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t195133_ok : checkTreeNode 12 85 14 [1,10,4,0,6,3,0,8,12,5,2] [13] [] t195133 = true := by
  decide +kernel
def t174028 : CertTree := (.advance 1 3 t195138)
theorem t174028_ok : checkTreeNode 12 85 13 [1,9,4,0,8,3,0,6,12,5,2] [] [] t174028 = true := by
  dsimp only [t174028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195138_ok]
  decide +kernel
def t174027 : CertTree := (.advance 1 3 t195137)
theorem t174027_ok : checkTreeNode 12 85 13 [1,9,4,0,8,3,12,6,0,5,2] [] [] t174027 = true := by
  dsimp only [t174027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195137_ok]
  decide +kernel
def t174026 : CertTree := (.dual 10003 [(455,p 0x2e5a5054839841ca),(909,p 0x2e5a504c839841ca)] [])
theorem t174026_ok : checkTreeNode 12 85 13 [1,9,4,12,8,3,0,6,0,5,2] [] [] t174026 = true := by
  decide +kernel
def t174025 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174025_ok : checkTreeNode 12 85 13 [1,9,4,0,8,3,0,6,0,5,2] [12] [] t174025 = true := by
  decide +kernel
def t174024 : CertTree := (.advance 5 7 t195136)
theorem t174024_ok : checkTreeNode 12 85 13 [1,11,4,0,6,3,10,8,0,5,2] [] [] t174024 = true := by
  dsimp only [t174024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195136_ok]
  decide +kernel
def t174023 : CertTree := (.branch false t195133 [(3,t195134),(6,t195135)])
theorem t174023_ok : checkTreeNode 12 85 13 [1,10,4,0,6,3,0,8,12,5,2] [] [] t174023 = true := by
  dsimp only [t174023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195133_ok,t195134_ok,t195135_ok]
  decide +kernel
def t174022 : CertTree := (.conflictDup 0 3 5 7)
theorem t174022_ok : checkTreeNode 12 85 13 [1,10,4,0,6,3,12,8,0,5,2] [] [] t174022 = true := by
  decide +kernel
def t174021 : CertTree := (.dual 9 [(1,p 0x5cb4a0992730839439c8)] [])
theorem t174021_ok : checkTreeNode 12 85 13 [1,10,4,12,6,3,0,8,0,5,2] [] [] t174021 = true := by
  decide +kernel
def t174020 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t174020_ok : checkTreeNode 12 85 13 [1,10,4,0,6,3,0,8,0,5,2] [12] [] t174020 = true := by
  decide +kernel
def t174019 : CertTree := (.conflictDup 4 7 8 10)
theorem t174019_ok : checkTreeNode 12 85 13 [1,0,4,0,6,3,8,10,12,5,2] [] [] t174019 = true := by
  decide +kernel
def t174018 : CertTree := (.conflictDup 3 5 6 8)
theorem t174018_ok : checkTreeNode 12 85 13 [1,0,4,12,6,3,8,10,0,5,2] [] [] t174018 = true := by
  decide +kernel
def t174017 : CertTree := (.conflictDup 0 3 4 7)
theorem t174017_ok : checkTreeNode 12 85 13 [1,12,4,0,6,3,8,10,0,5,2] [] [] t174017 = true := by
  decide +kernel
def t174016 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t174016_ok : checkTreeNode 12 85 13 [1,0,4,0,6,3,8,10,0,5,2] [12] [] t174016 = true := by
  decide +kernel
def t174015 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t174015_ok : checkTreeNode 12 85 13 [1,0,4,6,0,3,8,12,9,5,2] [] [] t174015 = true := by
  decide +kernel
def t174014 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t174014_ok : checkTreeNode 12 85 13 [1,0,4,6,12,3,8,0,9,5,2] [] [] t174014 = true := by
  decide +kernel
def t174013 : CertTree := (.conflictDup 1 3 8 11)
theorem t174013_ok : checkTreeNode 12 85 13 [1,12,4,6,0,3,8,0,9,5,2] [] [] t174013 = true := by
  decide +kernel
def t174012 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t174012_ok : checkTreeNode 12 85 13 [1,0,4,6,0,3,8,0,9,5,2] [12] [] t174012 = true := by
  decide +kernel
def t174011 : CertTree := (.conflictDup 6 8 8 10)
theorem t174011_ok : checkTreeNode 12 85 13 [1,0,4,6,0,3,8,9,12,5,2] [] [] t174011 = true := by
  decide +kernel
def t174010 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t174010_ok : checkTreeNode 12 85 13 [1,0,4,6,12,3,8,9,0,5,2] [] [] t174010 = true := by
  decide +kernel
def t174009 : CertTree := (.conflictDup 0 3 6 8)
theorem t174009_ok : checkTreeNode 12 85 13 [1,12,4,6,0,3,8,9,0,5,2] [] [] t174009 = true := by
  decide +kernel
def t174008 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t174008_ok : checkTreeNode 12 85 13 [1,0,4,6,0,3,8,9,0,5,2] [12] [] t174008 = true := by
  decide +kernel
def t140009 : CertTree := (.branch false t174025 [(3,t174026),(6,t174027),(8,t174028)])
theorem t140009_ok : checkTreeNode 12 85 12 [1,9,4,0,8,3,0,6,0,5,2] [] [] t140009 = true := by
  dsimp only [t140009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174025_ok,t174026_ok,t174027_ok,t174028_ok]
  decide +kernel
def t140008 : CertTree := (.conflictDup 0 4 7 10)
theorem t140008_ok : checkTreeNode 12 85 12 [1,9,4,8,0,3,0,6,11,5,2] [] [] t140008 = true := by
  decide +kernel
def t140007 : CertTree := (.conflictDup 0 3 5 7)
theorem t140007_ok : checkTreeNode 12 85 12 [1,9,4,8,0,3,11,6,0,5,2] [] [] t140007 = true := by
  decide +kernel
def t140006 : CertTree := (.conflictDup 0 3 4 6)
theorem t140006_ok : checkTreeNode 12 85 12 [1,9,4,8,11,3,0,6,0,5,2] [] [] t140006 = true := by
  decide +kernel
def t140005 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140005_ok : checkTreeNode 12 85 12 [1,9,4,8,0,3,0,6,0,5,2] [11] [] t140005 = true := by
  decide +kernel
def t140004 : CertTree := (.conflictDup 1 4 7 10)
theorem t140004_ok : checkTreeNode 12 85 12 [1,8,4,10,0,3,0,6,11,5,2] [] [] t140004 = true := by
  decide +kernel
def t140003 : CertTree := (.conflictDup 2 4 5 7)
theorem t140003_ok : checkTreeNode 12 85 12 [1,8,4,10,0,3,11,6,0,5,2] [] [] t140003 = true := by
  decide +kernel
def t140002 : CertTree := (.conflictDup 2 4 4 6)
theorem t140002_ok : checkTreeNode 12 85 12 [1,8,4,10,11,3,0,6,0,5,2] [] [] t140002 = true := by
  decide +kernel
def t140001 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t140001_ok : checkTreeNode 12 85 12 [1,8,4,10,0,3,0,6,0,5,2] [11] [] t140001 = true := by
  decide +kernel
def t140000 : CertTree := (.dual 48 [(2,p 0x22394818a3162882),(1,p 0x1e314814a3122082),(2,p 0xf18a4122082),(3,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t140000_ok : checkTreeNode 12 85 12 [1,0,4,10,0,3,6,11,8,5,2] [] [] t140000 = true := by
  decide +kernel
def t139999 : CertTree := (.conflictDup 2 4 4 6)
theorem t139999_ok : checkTreeNode 12 85 12 [1,0,4,10,11,3,6,0,8,5,2] [] [] t139999 = true := by
  decide +kernel
def t139998 : CertTree := (.conflictDup 1 3 8 11)
theorem t139998_ok : checkTreeNode 12 85 12 [1,11,4,10,0,3,6,0,8,5,2] [] [] t139998 = true := by
  decide +kernel
def t139997 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t139997_ok : checkTreeNode 12 85 12 [1,0,4,10,0,3,6,0,8,5,2] [11] [] t139997 = true := by
  decide +kernel
def t139996 : CertTree := (.conflictDup 6 8 8 11)
theorem t139996_ok : checkTreeNode 12 85 12 [1,0,4,8,0,3,6,11,10,5,2] [] [] t139996 = true := by
  decide +kernel
def t139995 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t139995_ok : checkTreeNode 12 85 12 [1,0,4,8,11,3,6,0,10,5,2] [] [] t139995 = true := by
  decide +kernel
def t139994 : CertTree := (.conflictDup 1 3 8 10)
theorem t139994_ok : checkTreeNode 12 85 12 [1,11,4,8,0,3,6,0,10,5,2] [] [] t139994 = true := by
  decide +kernel
def t139993 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t139993_ok : checkTreeNode 12 85 12 [1,0,4,8,0,3,6,0,10,5,2] [11] [] t139993 = true := by
  decide +kernel
def t139992 : CertTree := (.conflictDup 6 8 8 10)
theorem t139992_ok : checkTreeNode 12 85 12 [1,0,4,8,0,3,6,10,11,5,2] [] [] t139992 = true := by
  decide +kernel
def t139991 : CertTree := (.conflictDup 3 5 5 8)
theorem t139991_ok : checkTreeNode 12 85 12 [1,0,4,8,11,3,6,10,0,5,2] [] [] t139991 = true := by
  decide +kernel
def t139990 : CertTree := (.conflictDup 0 3 6 8)
theorem t139990_ok : checkTreeNode 12 85 12 [1,11,4,8,0,3,6,10,0,5,2] [] [] t139990 = true := by
  decide +kernel
def t139989 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t139989_ok : checkTreeNode 12 85 12 [1,0,4,8,0,3,6,10,0,5,2] [11] [] t139989 = true := by
  decide +kernel
def t139988 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t139988_ok : checkTreeNode 12 85 12 [1,0,4,0,6,3,11,10,8,5,2] [] [] t139988 = true := by
  decide +kernel
def t139987 : CertTree := (.conflictDup 2 4 8 11)
theorem t139987_ok : checkTreeNode 12 85 12 [1,0,4,11,6,3,0,10,8,5,2] [] [] t139987 = true := by
  decide +kernel
def t139986 : CertTree := (.conflictDup 1 3 8 11)
theorem t139986_ok : checkTreeNode 12 85 12 [1,11,4,0,6,3,0,10,8,5,2] [] [] t139986 = true := by
  decide +kernel
def t139985 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t139985_ok : checkTreeNode 12 85 12 [1,0,4,0,6,3,0,10,8,5,2] [11] [] t139985 = true := by
  decide +kernel
def t139984 : CertTree := (.dual 16 [(3,p 0xd14830e1882),(1,p 0x10840e1882)] [])
theorem t139984_ok : checkTreeNode 12 85 12 [1,0,4,0,6,3,11,8,10,5,2] [] [] t139984 = true := by
  decide +kernel
def t139983 : CertTree := (.conflictDup 3 5 8 11)
theorem t139983_ok : checkTreeNode 12 85 12 [1,0,4,11,6,3,0,8,10,5,2] [] [] t139983 = true := by
  decide +kernel
def t139982 : CertTree := (.conflictDup 1 3 8 10)
theorem t139982_ok : checkTreeNode 12 85 12 [1,11,4,0,6,3,0,8,10,5,2] [] [] t139982 = true := by
  decide +kernel
def t139981 : CertTree := (.dual 48 [(2,p 0x1724e610728f1883162882),(1,p 0x1320e60e728d1483122082),(2,p 0x1120e60e728d1083122082),(3,p 0x2239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t139981_ok : checkTreeNode 12 85 12 [1,0,4,0,6,3,0,8,10,5,2] [11] [] t139981 = true := by
  decide +kernel
def t139980 : CertTree := (.conflictDup 6 8 8 11)
theorem t139980_ok : checkTreeNode 12 85 12 [1,0,4,0,6,3,10,8,11,5,2] [] [] t139980 = true := by
  decide +kernel
def t139979 : CertTree := (.conflictDup 2 5 5 8)
theorem t139979_ok : checkTreeNode 12 85 12 [1,0,4,11,6,3,10,8,0,5,2] [] [] t139979 = true := by
  decide +kernel
def t139978 : CertTree := (.advance 0 2 t174024)
theorem t139978_ok : checkTreeNode 12 85 12 [1,11,4,0,6,3,10,8,0,5,2] [] [] t139978 = true := by
  dsimp only [t139978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174024_ok]
  decide +kernel
def t139977 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t139977_ok : checkTreeNode 12 85 12 [1,0,4,0,6,3,10,8,0,5,2] [11] [] t139977 = true := by
  decide +kernel
def t139976 : CertTree := (.branch false t174020 [(3,t174021),(6,t174022),(8,t174023)])
theorem t139976_ok : checkTreeNode 12 85 12 [1,10,4,0,6,3,0,8,0,5,2] [] [] t139976 = true := by
  dsimp only [t139976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174020_ok,t174021_ok,t174022_ok,t174023_ok]
  decide +kernel
def t139975 : CertTree := (.branch false t174016 [(1,t174017),(3,t174018),(8,t174019)])
theorem t139975_ok : checkTreeNode 12 85 12 [1,0,4,0,6,3,8,10,0,5,2] [] [] t139975 = true := by
  dsimp only [t139975, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174016_ok,t174017_ok,t174018_ok,t174019_ok]
  decide +kernel
def t139974 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t139974_ok : checkTreeNode 12 85 12 [1,0,4,6,0,3,9,11,8,5,2] [] [] t139974 = true := by
  decide +kernel
def t139973 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c2105162882),(1,p 0x2e4a0e2106122082),(2,p 0x2e420e2106122082),(3,p 0x1121070e1882),(1,p 0x21080a1082)] [])
theorem t139973_ok : checkTreeNode 12 85 12 [1,0,4,6,11,3,9,0,8,5,2] [] [] t139973 = true := by
  decide +kernel
def t139972 : CertTree := (.conflictDup 1 3 8 11)
theorem t139972_ok : checkTreeNode 12 85 12 [1,11,4,6,0,3,9,0,8,5,2] [] [] t139972 = true := by
  decide +kernel
def t139971 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394818a3162882),(1,p 0x2e4a0e21061e314814a3122082),(2,p 0x17210710830f18a4122082),(3,p 0x890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t139971_ok : checkTreeNode 12 85 12 [1,0,4,6,0,3,9,0,8,5,2] [11] [] t139971 = true := by
  decide +kernel
def t139970 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(1,p 0xa1082)] [])
theorem t139970_ok : checkTreeNode 12 85 12 [1,0,4,6,0,3,9,8,11,5,2] [] [] t139970 = true := by
  decide +kernel
def t139969 : CertTree := (.conflictDup 3 5 6 8)
theorem t139969_ok : checkTreeNode 12 85 12 [1,0,4,6,11,3,9,8,0,5,2] [] [] t139969 = true := by
  decide +kernel
def t139968 : CertTree := (.conflictDup 0 2 5 7)
theorem t139968_ok : checkTreeNode 12 85 12 [1,11,4,6,0,3,9,8,0,5,2] [] [] t139968 = true := by
  decide +kernel
def t139967 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t139967_ok : checkTreeNode 12 85 12 [1,0,4,6,0,3,9,8,0,5,2] [11] [] t139967 = true := by
  decide +kernel
def t139966 : CertTree := (.branch false t174012 [(1,t174013),(4,t174014),(7,t174015)])
theorem t139966_ok : checkTreeNode 12 85 12 [1,0,4,6,0,3,8,0,9,5,2] [] [] t139966 = true := by
  dsimp only [t139966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174012_ok,t174013_ok,t174014_ok,t174015_ok]
  decide +kernel
def t139965 : CertTree := (.branch false t174008 [(1,t174009),(4,t174010),(8,t174011)])
theorem t139965_ok : checkTreeNode 12 85 12 [1,0,4,6,0,3,8,9,0,5,2] [] [] t139965 = true := by
  dsimp only [t139965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t174008_ok,t174009_ok,t174010_ok,t174011_ok]
  decide +kernel
def t101169 : CertTree := (.conflictDup 5 8 8 11)
theorem t101169_ok : checkTreeNode 12 85 11 [1,0,4,0,9,3,8,6,10,5,2] [] [] t101169 = true := by
  decide +kernel
def t101168 : CertTree := (.conflictDup 2 4 6 8)
theorem t101168_ok : checkTreeNode 12 85 11 [1,0,4,10,9,3,8,6,0,5,2] [] [] t101168 = true := by
  decide +kernel
def t101167 : CertTree := (.conflictDup 1 3 6 8)
theorem t101167_ok : checkTreeNode 12 85 11 [1,10,4,0,9,3,8,6,0,5,2] [] [] t101167 = true := by
  decide +kernel
def t101166 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t101166_ok : checkTreeNode 12 85 11 [1,0,4,0,9,3,8,6,0,5,2] [10] [] t101166 = true := by
  decide +kernel
def t101165 : CertTree := (.conflictDup 5 8 8 11)
theorem t101165_ok : checkTreeNode 12 85 11 [1,0,4,9,0,3,8,6,10,5,2] [] [] t101165 = true := by
  decide +kernel
def t101164 : CertTree := (.conflictDup 2 4 4 6)
theorem t101164_ok : checkTreeNode 12 85 11 [1,0,4,9,10,3,8,6,0,5,2] [] [] t101164 = true := by
  decide +kernel
def t101163 : CertTree := (.conflictDup 1 3 6 8)
theorem t101163_ok : checkTreeNode 12 85 11 [1,10,4,9,0,3,8,6,0,5,2] [] [] t101163 = true := by
  decide +kernel
def t101162 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394818a3162882),(1,p 0x2e5a5025271e314814a3122082),(2,p 0xb96940f18a4122082),(3,p 0x16948d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t101162_ok : checkTreeNode 12 85 11 [1,0,4,9,0,3,8,6,0,5,2] [10] [] t101162 = true := by
  decide +kernel
def t101161 : CertTree := (.conflictDup 6 8 8 10)
theorem t101161_ok : checkTreeNode 12 85 11 [1,0,4,0,8,3,9,6,10,5,2] [] [] t101161 = true := by
  decide +kernel
def t101160 : CertTree := (.conflictDup 3 5 5 8)
theorem t101160_ok : checkTreeNode 12 85 11 [1,0,4,10,8,3,9,6,0,5,2] [] [] t101160 = true := by
  decide +kernel
def t101159 : CertTree := (.conflictDup 0 3 6 8)
theorem t101159_ok : checkTreeNode 12 85 11 [1,10,4,0,8,3,9,6,0,5,2] [] [] t101159 = true := by
  decide +kernel
def t101158 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t101158_ok : checkTreeNode 12 85 11 [1,0,4,0,8,3,9,6,0,5,2] [10] [] t101158 = true := by
  decide +kernel
def t101157 : CertTree := (.advance 4 6 t140009)
theorem t101157_ok : checkTreeNode 12 85 11 [1,9,4,0,8,3,0,6,0,5,2] [] [] t101157 = true := by
  dsimp only [t101157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140009_ok]
  decide +kernel
def t101156 : CertTree := (.branch false t140005 [(4,t140006),(6,t140007),(8,t140008)])
theorem t101156_ok : checkTreeNode 12 85 11 [1,9,4,8,0,3,0,6,0,5,2] [] [] t101156 = true := by
  dsimp only [t101156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140005_ok,t140006_ok,t140007_ok,t140008_ok]
  decide +kernel
def t101155 : CertTree := (.dual 10002 [(1429,p 0x1120e61a58841842082102),(714,p 0x111ce61a2108),(2143,p 0x1ce71a2108)] [])
theorem t101155_ok : checkTreeNode 12 85 11 [1,8,4,0,0,3,0,6,10,5,2] [] [] t101155 = true := by
  decide +kernel
def t101154 : CertTree := (.conflictDup 0 3 5 7)
theorem t101154_ok : checkTreeNode 12 85 11 [1,8,4,0,0,3,10,6,0,5,2] [] [] t101154 = true := by
  decide +kernel
def t101153 : CertTree := (.conflictDup 0 3 4 6)
theorem t101153_ok : checkTreeNode 12 85 11 [1,8,4,0,10,3,0,6,0,5,2] [] [] t101153 = true := by
  decide +kernel
def t101152 : CertTree := (.branch false t140001 [(4,t140002),(6,t140003),(8,t140004)])
theorem t101152_ok : checkTreeNode 12 85 11 [1,8,4,10,0,3,0,6,0,5,2] [] [] t101152 = true := by
  dsimp only [t101152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t140001_ok,t140002_ok,t140003_ok,t140004_ok]
  decide +kernel
def t101151 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t101151_ok : checkTreeNode 12 85 11 [1,8,4,0,0,3,0,6,0,5,2] [10] [] t101151 = true := by
  decide +kernel
def t101150 : CertTree := (.dual 48 [(2,p 0x44f1883162882),(1,p 0x3cd1483122082),(2,p 0x3cd1083122082),(3,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t101150_ok : checkTreeNode 12 85 11 [1,0,4,0,0,3,6,10,8,5,2] [] [] t101150 = true := by
  decide +kernel
def t101149 : CertTree := (.conflictDup 4 6 8 10)
theorem t101149_ok : checkTreeNode 12 85 11 [1,0,4,0,10,3,6,0,8,5,2] [] [] t101149 = true := by
  decide +kernel
def t101148 : CertTree := (.branch false t139997 [(1,t139998),(4,t139999),(7,t140000)])
theorem t101148_ok : checkTreeNode 12 85 11 [1,0,4,10,0,3,6,0,8,5,2] [] [] t101148 = true := by
  dsimp only [t101148, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139997_ok,t139998_ok,t139999_ok,t140000_ok]
  decide +kernel
def t101147 : CertTree := (.conflictDup 0 3 8 11)
theorem t101147_ok : checkTreeNode 12 85 11 [1,10,4,0,0,3,6,0,8,5,2] [] [] t101147 = true := by
  decide +kernel
def t101146 : CertTree := (.dual 48 [(2,p 0x5cb41c4a0c44f1883162882),(1,p 0x5c941c420c3cd1483122082),(2,p 0x5c841c420c3cd1083122082),(3,p 0x890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t101146_ok : checkTreeNode 12 85 11 [1,0,4,0,0,3,6,0,8,5,2] [10] [] t101146 = true := by
  decide +kernel
def t101145 : CertTree := (.conflictDup 5 8 8 11)
theorem t101145_ok : checkTreeNode 12 85 11 [1,0,4,0,0,3,6,8,10,5,2] [] [] t101145 = true := by
  decide +kernel
def t101144 : CertTree := (.dual 10003 [(357,p 0x5cb4a05a4e2d2614929120831a3082),(179,p 0x5cb4a05a4e2d2612928f1883122082),(1339,p 0x14948910830e1882)] [])
theorem t101144_ok : checkTreeNode 12 85 11 [1,0,4,0,10,3,6,8,0,5,2] [] [] t101144 = true := by
  decide +kernel
def t101143 : CertTree := (.conflictDup 2 4 6 8)
theorem t101143_ok : checkTreeNode 12 85 11 [1,0,4,10,0,3,6,8,0,5,2] [] [] t101143 = true := by
  decide +kernel
def t101142 : CertTree := (.conflictDup 1 3 6 8)
theorem t101142_ok : checkTreeNode 12 85 11 [1,10,4,0,0,3,6,8,0,5,2] [] [] t101142 = true := by
  decide +kernel
def t101141 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t101141_ok : checkTreeNode 12 85 11 [1,0,4,0,0,3,6,8,0,5,2] [10] [] t101141 = true := by
  decide +kernel
def t101140 : CertTree := (.conflictDup 4 7 8 11)
theorem t101140_ok : checkTreeNode 12 85 11 [1,0,4,0,8,3,6,0,10,5,2] [] [] t101140 = true := by
  decide +kernel
def t101139 : CertTree := (.dual 10006 [(417,p 0x5cb4a05a4e2d2616929120831e3882),(1250,p 0x16948910830e1882)] [])
theorem t101139_ok : checkTreeNode 12 85 11 [1,0,4,0,8,3,6,10,0,5,2] [] [] t101139 = true := by
  decide +kernel
def t101138 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t101138_ok : checkTreeNode 12 85 11 [1,0,4,10,8,3,6,0,0,5,2] [] [] t101138 = true := by
  decide +kernel
def t101137 : CertTree := (.conflictDup 0 2 4 6)
theorem t101137_ok : checkTreeNode 12 85 11 [1,10,4,0,8,3,6,0,0,5,2] [] [] t101137 = true := by
  decide +kernel
def t101136 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t101136_ok : checkTreeNode 12 85 11 [1,0,4,0,8,3,6,0,0,5,2] [10] [] t101136 = true := by
  decide +kernel
def t101135 : CertTree := (.branch false t139993 [(1,t139994),(4,t139995),(7,t139996)])
theorem t101135_ok : checkTreeNode 12 85 11 [1,0,4,8,0,3,6,0,10,5,2] [] [] t101135 = true := by
  dsimp only [t101135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139993_ok,t139994_ok,t139995_ok,t139996_ok]
  decide +kernel
def t101134 : CertTree := (.branch false t139989 [(1,t139990),(4,t139991),(8,t139992)])
theorem t101134_ok : checkTreeNode 12 85 11 [1,0,4,8,0,3,6,10,0,5,2] [] [] t101134 = true := by
  dsimp only [t101134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139989_ok,t139990_ok,t139991_ok,t139992_ok]
  decide +kernel
def t101133 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t101133_ok : checkTreeNode 12 85 11 [1,0,4,8,10,3,6,0,0,5,2] [] [] t101133 = true := by
  decide +kernel
def t101132 : CertTree := (.dual 1 [(1,p 0x4c8420294a)] [])
theorem t101132_ok : checkTreeNode 12 85 11 [1,10,4,8,0,3,6,0,0,5,2] [] [] t101132 = true := by
  decide +kernel
def t101131 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t101131_ok : checkTreeNode 12 85 11 [1,0,4,8,0,3,6,0,0,5,2] [10] [] t101131 = true := by
  decide +kernel
def t101130 : CertTree := (.branch false t139985 [(1,t139986),(3,t139987),(6,t139988)])
theorem t101130_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,0,10,8,5,2] [] [] t101130 = true := by
  dsimp only [t101130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139985_ok,t139986_ok,t139987_ok,t139988_ok]
  decide +kernel
def t101129 : CertTree := (.conflictDup 5 7 8 10)
theorem t101129_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,10,0,8,5,2] [] [] t101129 = true := by
  decide +kernel
def t101128 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(1666,p 0x44f1ce60a1082)] [])
theorem t101128_ok : checkTreeNode 12 85 11 [1,0,4,10,6,3,0,0,8,5,2] [] [] t101128 = true := by
  decide +kernel
def t101127 : CertTree := (.conflictDup 0 3 8 11)
theorem t101127_ok : checkTreeNode 12 85 11 [1,10,4,0,6,3,0,0,8,5,2] [] [] t101127 = true := by
  decide +kernel
def t101126 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t101126_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,0,0,8,5,2] [10] [] t101126 = true := by
  decide +kernel
def t101125 : CertTree := (.branch false t139981 [(1,t139982),(3,t139983),(6,t139984)])
theorem t101125_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,0,8,10,5,2] [] [] t101125 = true := by
  dsimp only [t101125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139981_ok,t139982_ok,t139983_ok,t139984_ok]
  decide +kernel
def t101124 : CertTree := (.branch false t139977 [(1,t139978),(3,t139979),(8,t139980)])
theorem t101124_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,10,8,0,5,2] [] [] t101124 = true := by
  dsimp only [t101124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139977_ok,t139978_ok,t139979_ok,t139980_ok]
  decide +kernel
def t101123 : CertTree := (.dual 10002 [(556,p 0x2e5a5044839841ca1ce4162882),(555,p 0x172d282241cc20e5122082),(556,p 0x172d282241cc1ce50e1882)] [])
theorem t101123_ok : checkTreeNode 12 85 11 [1,0,4,10,6,3,0,8,0,5,2] [] [] t101123 = true := by
  decide +kernel
def t101122 : CertTree := (.advance 0 2 t139976)
theorem t101122_ok : checkTreeNode 12 85 11 [1,10,4,0,6,3,0,8,0,5,2] [] [] t101122 = true := by
  dsimp only [t101122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139976_ok]
  decide +kernel
def t101121 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t101121_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,0,8,0,5,2] [10] [] t101121 = true := by
  decide +kernel
def t101120 : CertTree := (.conflictDup 4 7 8 11)
theorem t101120_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,8,0,10,5,2] [] [] t101120 = true := by
  decide +kernel
def t101119 : CertTree := (.advance 5 7 t139975)
theorem t101119_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,8,10,0,5,2] [] [] t101119 = true := by
  dsimp only [t101119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139975_ok]
  decide +kernel
def t101118 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t101118_ok : checkTreeNode 12 85 11 [1,0,4,10,6,3,8,0,0,5,2] [] [] t101118 = true := by
  decide +kernel
def t101117 : CertTree := (.conflictDup 0 2 5 7)
theorem t101117_ok : checkTreeNode 12 85 11 [1,10,4,0,6,3,8,0,0,5,2] [] [] t101117 = true := by
  decide +kernel
def t101116 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t101116_ok : checkTreeNode 12 85 11 [1,0,4,0,6,3,8,0,0,5,2] [10] [] t101116 = true := by
  decide +kernel
def t101115 : CertTree := (.branch false t139971 [(1,t139972),(4,t139973),(7,t139974)])
theorem t101115_ok : checkTreeNode 12 85 11 [1,0,4,6,0,3,9,0,8,5,2] [] [] t101115 = true := by
  dsimp only [t101115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139971_ok,t139972_ok,t139973_ok,t139974_ok]
  decide +kernel
def t101114 : CertTree := (.branch false t139967 [(1,t139968),(4,t139969),(8,t139970)])
theorem t101114_ok : checkTreeNode 12 85 11 [1,0,4,6,0,3,9,8,0,5,2] [] [] t101114 = true := by
  dsimp only [t101114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139967_ok,t139968_ok,t139969_ok,t139970_ok]
  decide +kernel
def t101113 : CertTree := (.advance 5 7 t139966)
theorem t101113_ok : checkTreeNode 12 85 11 [1,0,4,6,0,3,8,0,9,5,2] [] [] t101113 = true := by
  dsimp only [t101113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139966_ok]
  decide +kernel
def t101112 : CertTree := (.advance 5 7 t139965)
theorem t101112_ok : checkTreeNode 12 85 11 [1,0,4,6,0,3,8,9,0,5,2] [] [] t101112 = true := by
  dsimp only [t101112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t139965_ok]
  decide +kernel
def t63201 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63201_ok : checkTreeNode 12 85 10 [1,0,4,8,0,3,0,9,6,5,2] [] [] t63201 = true := by
  decide +kernel
def t63200 : CertTree := (.conflictDup 2 4 5 7)
theorem t63200_ok : checkTreeNode 12 85 10 [1,0,4,8,0,3,9,0,6,5,2] [] [] t63200 = true := by
  decide +kernel
def t63199 : CertTree := (.conflictDup 2 4 4 6)
theorem t63199_ok : checkTreeNode 12 85 10 [1,0,4,8,9,3,0,0,6,5,2] [] [] t63199 = true := by
  decide +kernel
def t63198 : CertTree := (.conflictDup 1 3 8 11)
theorem t63198_ok : checkTreeNode 12 85 10 [1,9,4,8,0,3,0,0,6,5,2] [] [] t63198 = true := by
  decide +kernel
def t63197 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t63197_ok : checkTreeNode 12 85 10 [1,0,4,8,0,3,0,0,6,5,2] [9] [] t63197 = true := by
  decide +kernel
def t63196 : CertTree := (.conflictDup 6 8 8 10)
theorem t63196_ok : checkTreeNode 12 85 10 [1,0,4,0,0,3,8,6,9,5,2] [] [] t63196 = true := by
  decide +kernel
def t63195 : CertTree := (.branch false t101166 [(1,t101167),(3,t101168),(8,t101169)])
theorem t63195_ok : checkTreeNode 12 85 10 [1,0,4,0,9,3,8,6,0,5,2] [] [] t63195 = true := by
  dsimp only [t63195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101166_ok,t101167_ok,t101168_ok,t101169_ok]
  decide +kernel
def t63194 : CertTree := (.branch false t101162 [(1,t101163),(4,t101164),(8,t101165)])
theorem t63194_ok : checkTreeNode 12 85 10 [1,0,4,9,0,3,8,6,0,5,2] [] [] t63194 = true := by
  dsimp only [t63194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101162_ok,t101163_ok,t101164_ok,t101165_ok]
  decide +kernel
def t63193 : CertTree := (.conflictDup 0 3 6 8)
theorem t63193_ok : checkTreeNode 12 85 10 [1,9,4,0,0,3,8,6,0,5,2] [] [] t63193 = true := by
  decide +kernel
def t63192 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f1883162882),(1,p 0x5cb4a04a4e3cd1483122082),(2,p 0x2e5a503cd1083122082),(3,p 0x16948d14840e1882),(1,p 0xb10840a1082)] [])
theorem t63192_ok : checkTreeNode 12 85 10 [1,0,4,0,0,3,8,6,0,5,2] [9] [] t63192 = true := by
  decide +kernel
def t63191 : CertTree := (.dual 8 [(1,p 0x1120e60e728d14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t63191_ok : checkTreeNode 12 85 10 [1,0,4,0,8,3,0,6,9,5,2] [] [] t63191 = true := by
  decide +kernel
def t63190 : CertTree := (.branch false t101158 [(1,t101159),(3,t101160),(8,t101161)])
theorem t63190_ok : checkTreeNode 12 85 10 [1,0,4,0,8,3,9,6,0,5,2] [] [] t63190 = true := by
  dsimp only [t63190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101158_ok,t101159_ok,t101160_ok,t101161_ok]
  decide +kernel
def t63189 : CertTree := (.dual 6 [(1,p 0x172d282241cc20e5122082)] [])
theorem t63189_ok : checkTreeNode 12 85 10 [1,0,4,9,8,3,0,6,0,5,2] [] [] t63189 = true := by
  decide +kernel
def t63188 : CertTree := (.advance 0 2 t101157)
theorem t63188_ok : checkTreeNode 12 85 10 [1,9,4,0,8,3,0,6,0,5,2] [] [] t63188 = true := by
  dsimp only [t63188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101157_ok]
  decide +kernel
def t63187 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t63187_ok : checkTreeNode 12 85 10 [1,0,4,0,8,3,0,6,0,5,2] [9] [] t63187 = true := by
  decide +kernel
def t63186 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63186_ok : checkTreeNode 12 85 10 [1,0,4,8,0,3,0,6,9,5,2] [] [] t63186 = true := by
  decide +kernel
def t63185 : CertTree := (.conflictDup 2 4 5 7)
theorem t63185_ok : checkTreeNode 12 85 10 [1,0,4,8,0,3,9,6,0,5,2] [] [] t63185 = true := by
  decide +kernel
def t63184 : CertTree := (.conflictDup 2 4 4 6)
theorem t63184_ok : checkTreeNode 12 85 10 [1,0,4,8,9,3,0,6,0,5,2] [] [] t63184 = true := by
  decide +kernel
def t63183 : CertTree := (.advance 0 2 t101156)
theorem t63183_ok : checkTreeNode 12 85 10 [1,9,4,8,0,3,0,6,0,5,2] [] [] t63183 = true := by
  dsimp only [t63183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101156_ok]
  decide +kernel
def t63182 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63182_ok : checkTreeNode 12 85 10 [1,0,4,8,0,3,0,6,0,5,2] [9] [] t63182 = true := by
  decide +kernel
def t63181 : CertTree := (.branch false t101151 [(3,t101152),(4,t101153),(6,t101154),(8,t101155)])
theorem t63181_ok : checkTreeNode 12 85 10 [1,8,4,0,0,3,0,6,0,5,2] [] [] t63181 = true := by
  dsimp only [t63181, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101151_ok,t101152_ok,t101153_ok,t101154_ok,t101155_ok]
  decide +kernel
def t63180 : CertTree := (.branch false t101146 [(1,t101147),(3,t101148),(4,t101149),(7,t101150)])
theorem t63180_ok : checkTreeNode 12 85 10 [1,0,4,0,0,3,6,0,8,5,2] [] [] t63180 = true := by
  dsimp only [t63180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101146_ok,t101147_ok,t101148_ok,t101149_ok,t101150_ok]
  decide +kernel
def t63179 : CertTree := (.branch false t101141 [(1,t101142),(3,t101143),(4,t101144),(8,t101145)])
theorem t63179_ok : checkTreeNode 12 85 10 [1,0,4,0,0,3,6,8,0,5,2] [] [] t63179 = true := by
  dsimp only [t63179, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101141_ok,t101142_ok,t101143_ok,t101144_ok,t101145_ok]
  decide +kernel
def t63178 : CertTree := (.branch false t101136 [(1,t101137),(3,t101138),(7,t101139),(8,t101140)])
theorem t63178_ok : checkTreeNode 12 85 10 [1,0,4,0,8,3,6,0,0,5,2] [] [] t63178 = true := by
  dsimp only [t63178, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101136_ok,t101137_ok,t101138_ok,t101139_ok,t101140_ok]
  decide +kernel
def t63177 : CertTree := (.branch false t101131 [(1,t101132),(4,t101133),(7,t101134),(8,t101135)])
theorem t63177_ok : checkTreeNode 12 85 10 [1,0,4,8,0,3,6,0,0,5,2] [] [] t63177 = true := by
  dsimp only [t63177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101131_ok,t101132_ok,t101133_ok,t101134_ok,t101135_ok]
  decide +kernel
def t63176 : CertTree := (.branch false t101126 [(1,t101127),(3,t101128),(6,t101129),(7,t101130)])
theorem t63176_ok : checkTreeNode 12 85 10 [1,0,4,0,6,3,0,0,8,5,2] [] [] t63176 = true := by
  dsimp only [t63176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101126_ok,t101127_ok,t101128_ok,t101129_ok,t101130_ok]
  decide +kernel
def t63175 : CertTree := (.branch false t101121 [(1,t101122),(3,t101123),(6,t101124),(8,t101125)])
theorem t63175_ok : checkTreeNode 12 85 10 [1,0,4,0,6,3,0,8,0,5,2] [] [] t63175 = true := by
  dsimp only [t63175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101121_ok,t101122_ok,t101123_ok,t101124_ok,t101125_ok]
  decide +kernel
def t63174 : CertTree := (.branch false t101116 [(1,t101117),(3,t101118),(7,t101119),(8,t101120)])
theorem t63174_ok : checkTreeNode 12 85 10 [1,0,4,0,6,3,8,0,0,5,2] [] [] t63174 = true := by
  dsimp only [t63174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101116_ok,t101117_ok,t101118_ok,t101119_ok,t101120_ok]
  decide +kernel
def t63173 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63173_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,0,9,8,5,2] [] [] t63173 = true := by
  decide +kernel
def t63172 : CertTree := (.advance 2 4 t101115)
theorem t63172_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,9,0,8,5,2] [] [] t63172 = true := by
  dsimp only [t63172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101115_ok]
  decide +kernel
def t63171 : CertTree := (.conflictDup 3 5 8 11)
theorem t63171_ok : checkTreeNode 12 85 10 [1,0,4,6,9,3,0,0,8,5,2] [] [] t63171 = true := by
  decide +kernel
def t63170 : CertTree := (.conflictDup 1 3 8 10)
theorem t63170_ok : checkTreeNode 12 85 10 [1,9,4,6,0,3,0,0,8,5,2] [] [] t63170 = true := by
  decide +kernel
def t63169 : CertTree := (.dual 48 [(2,p 0x5d724e622394818a3162882),(1,p 0x5d320e61e314814a3122082),(2,p 0x2e890730f18a4122082),(3,p 0x2288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t63169_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,0,0,8,5,2] [9] [] t63169 = true := by
  decide +kernel
def t63168 : CertTree := (.dual 6 [(1,p 0x1320e61e314814a3122082)] [])
theorem t63168_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,0,8,9,5,2] [] [] t63168 = true := by
  decide +kernel
def t63167 : CertTree := (.advance 2 4 t101114)
theorem t63167_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,9,8,0,5,2] [] [] t63167 = true := by
  dsimp only [t63167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101114_ok]
  decide +kernel
def t63166 : CertTree := (.dual 48 [(2,p 0x2e5a505c939841ca1ce4162882),(1,p 0x172d282641cc1ce5122082),(2,p 0x172d282241cc1ce5122082),(3,p 0x1694911ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t63166_ok : checkTreeNode 12 85 10 [1,0,4,6,9,3,0,8,0,5,2] [] [] t63166 = true := by
  decide +kernel
def t63165 : CertTree := (.conflictDup 0 2 2 4)
theorem t63165_ok : checkTreeNode 12 85 10 [1,9,4,6,0,3,0,8,0,5,2] [] [] t63165 = true := by
  decide +kernel
def t63164 : CertTree := (.dual 48 [(2,p 0xb96941724e622394818a3162882),(1,p 0xb96941320e61e314814a3122082),(2,p 0x5cb4a0890730f18a4122082),(3,p 0xb4a488e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t63164_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,0,8,0,5,2] [9] [] t63164 = true := by
  decide +kernel
def t63163 : CertTree := (.advance 2 4 t101113)
theorem t63163_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,8,0,9,5,2] [] [] t63163 = true := by
  dsimp only [t63163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101113_ok]
  decide +kernel
def t63162 : CertTree := (.advance 2 4 t101112)
theorem t63162_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,8,9,0,5,2] [] [] t63162 = true := by
  dsimp only [t63162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t101112_ok]
  decide +kernel
def t63161 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c2105162882),(1,p 0xbae4a0e2106122082),(2,p 0xbae420e2106122082),(3,p 0x5d121070e1882),(1,p 0x21080a1082)] [])
theorem t63161_ok : checkTreeNode 12 85 10 [1,0,4,6,9,3,8,0,0,5,2] [] [] t63161 = true := by
  decide +kernel
def t63160 : CertTree := (.conflictDup 0 2 2 4)
theorem t63160_ok : checkTreeNode 12 85 10 [1,9,4,6,0,3,8,0,0,5,2] [] [] t63160 = true := by
  decide +kernel
def t63159 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394818a3162882),(1,p 0xbae4a0e21061e314814a3122082),(2,p 0x5d7210710830f18a4122082),(3,p 0x2e890838d14a40e1882),(1,p 0x421014a50a1082)] [])
theorem t63159_ok : checkTreeNode 12 85 10 [1,0,4,6,0,3,8,0,0,5,2] [9] [] t63159 = true := by
  decide +kernel
def t33736 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t33736_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,0,8,6,5,2] [] [] t33736 = true := by
  decide +kernel
def t33735 : CertTree := (.conflictDup 5 7 8 10)
theorem t33735_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,8,0,6,5,2] [] [] t33735 = true := by
  decide +kernel
def t33734 : CertTree := (.conflictDup 4 6 8 10)
theorem t33734_ok : checkTreeNode 12 85 9 [1,0,4,0,8,3,0,0,6,5,2] [] [] t33734 = true := by
  decide +kernel
def t33733 : CertTree := (.branch false t63197 [(1,t63198),(4,t63199),(6,t63200),(7,t63201)])
theorem t33733_ok : checkTreeNode 12 85 9 [1,0,4,8,0,3,0,0,6,5,2] [] [] t33733 = true := by
  dsimp only [t33733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63197_ok,t63198_ok,t63199_ok,t63200_ok,t63201_ok]
  decide +kernel
def t33732 : CertTree := (.conflictDup 0 3 8 11)
theorem t33732_ok : checkTreeNode 12 85 9 [1,8,4,0,0,3,0,0,6,5,2] [] [] t33732 = true := by
  decide +kernel
def t33731 : CertTree := (.dual 48 [(2,p 0xbae49cc44f1883162882),(1,p 0xba641cc3cd1483122082),(2,p 0xba241cc3cd1083122082),(3,p 0x2288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t33731_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,0,0,6,5,2] [8] [] t33731 = true := by
  decide +kernel
def t33730 : CertTree := (.dual 10000 [(143,p 0x2e59cc44d1883122082),(571,p 0x2a41cc3cd1883122082),(1429,p 0x2239cc34b10830e1882)] [])
theorem t33730_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,0,6,8,5,2] [] [] t33730 = true := by
  decide +kernel
def t33729 : CertTree := (.branch false t63192 [(1,t63193),(3,t63194),(4,t63195),(8,t63196)])
theorem t33729_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,8,6,0,5,2] [] [] t33729 = true := by
  dsimp only [t33729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63192_ok,t63193_ok,t63194_ok,t63195_ok,t63196_ok]
  decide +kernel
def t33728 : CertTree := (.branch false t63187 [(1,t63188),(3,t63189),(6,t63190),(8,t63191)])
theorem t33728_ok : checkTreeNode 12 85 9 [1,0,4,0,8,3,0,6,0,5,2] [] [] t33728 = true := by
  dsimp only [t33728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63187_ok,t63188_ok,t63189_ok,t63190_ok,t63191_ok]
  decide +kernel
def t33727 : CertTree := (.branch false t63182 [(1,t63183),(4,t63184),(6,t63185),(8,t63186)])
theorem t33727_ok : checkTreeNode 12 85 9 [1,0,4,8,0,3,0,6,0,5,2] [] [] t33727 = true := by
  dsimp only [t33727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63182_ok,t63183_ok,t63184_ok,t63185_ok,t63186_ok]
  decide +kernel
def t33726 : CertTree := (.advance 0 2 t63181)
theorem t33726_ok : checkTreeNode 12 85 9 [1,8,4,0,0,3,0,6,0,5,2] [] [] t33726 = true := by
  dsimp only [t33726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63181_ok]
  decide +kernel
def t33725 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f1883162882),(1,p 0x172d282641cc3cd1483122082),(2,p 0x172d282241cc3cd1083122082),(3,p 0xb4a488e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t33725_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,0,6,0,5,2] [8] [] t33725 = true := by
  decide +kernel
def t33724 : CertTree := (.advance 5 7 t63180)
theorem t33724_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,6,0,8,5,2] [] [] t33724 = true := by
  dsimp only [t33724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63180_ok]
  decide +kernel
def t33723 : CertTree := (.advance 5 7 t63179)
theorem t33723_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,6,8,0,5,2] [] [] t33723 = true := by
  dsimp only [t33723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63179_ok]
  decide +kernel
def t33722 : CertTree := (.advance 5 7 t63178)
theorem t33722_ok : checkTreeNode 12 85 9 [1,0,4,0,8,3,6,0,0,5,2] [] [] t33722 = true := by
  dsimp only [t33722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63178_ok]
  decide +kernel
def t33721 : CertTree := (.advance 5 7 t63177)
theorem t33721_ok : checkTreeNode 12 85 9 [1,0,4,8,0,3,6,0,0,5,2] [] [] t33721 = true := by
  dsimp only [t33721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63177_ok]
  decide +kernel
def t33720 : CertTree := (.conflictDup 0 2 5 7)
theorem t33720_ok : checkTreeNode 12 85 9 [1,8,4,0,0,3,6,0,0,5,2] [] [] t33720 = true := by
  decide +kernel
def t33719 : CertTree := (.dual 48 [(2,p 0x175cb41c4a0c44f1883162882),(1,p 0x175c941c420c3cd1483122082),(2,p 0x175c841c420c3cd1083122082),(3,p 0x2e890838d14840e1882),(1,p 0x10840b10840a1082)] [])
theorem t33719_ok : checkTreeNode 12 85 9 [1,0,4,0,0,3,6,0,0,5,2] [8] [] t33719 = true := by
  decide +kernel
def t33718 : CertTree := (.advance 4 6 t63176)
theorem t33718_ok : checkTreeNode 12 85 9 [1,0,4,0,6,3,0,0,8,5,2] [] [] t33718 = true := by
  dsimp only [t33718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63176_ok]
  decide +kernel
def t33717 : CertTree := (.advance 4 6 t63175)
theorem t33717_ok : checkTreeNode 12 85 9 [1,0,4,0,6,3,0,8,0,5,2] [] [] t33717 = true := by
  dsimp only [t33717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63175_ok]
  decide +kernel
def t33716 : CertTree := (.advance 4 6 t63174)
theorem t33716_ok : checkTreeNode 12 85 9 [1,0,4,0,6,3,8,0,0,5,2] [] [] t33716 = true := by
  dsimp only [t33716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63174_ok]
  decide +kernel
def t33715 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t33715_ok : checkTreeNode 12 85 9 [1,0,4,8,6,3,0,0,0,5,2] [] [] t33715 = true := by
  decide +kernel
def t33714 : CertTree := (.conflictDup 0 2 4 6)
theorem t33714_ok : checkTreeNode 12 85 9 [1,8,4,0,6,3,0,0,0,5,2] [] [] t33714 = true := by
  decide +kernel
def t33713 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t33713_ok : checkTreeNode 12 85 9 [1,0,4,0,6,3,0,0,0,5,2] [8] [] t33713 = true := by
  decide +kernel
def t33712 : CertTree := (.branch false t63169 [(1,t63170),(4,t63171),(6,t63172),(7,t63173)])
theorem t33712_ok : checkTreeNode 12 85 9 [1,0,4,6,0,3,0,0,8,5,2] [] [] t33712 = true := by
  dsimp only [t33712, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63169_ok,t63170_ok,t63171_ok,t63172_ok,t63173_ok]
  decide +kernel
def t33711 : CertTree := (.branch false t63164 [(1,t63165),(4,t63166),(6,t63167),(8,t63168)])
theorem t33711_ok : checkTreeNode 12 85 9 [1,0,4,6,0,3,0,8,0,5,2] [] [] t33711 = true := by
  dsimp only [t33711, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63164_ok,t63165_ok,t63166_ok,t63167_ok,t63168_ok]
  decide +kernel
def t33710 : CertTree := (.branch false t63159 [(1,t63160),(4,t63161),(7,t63162),(8,t63163)])
theorem t33710_ok : checkTreeNode 12 85 9 [1,0,4,6,0,3,8,0,0,5,2] [] [] t33710 = true := by
  dsimp only [t33710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t63159_ok,t63160_ok,t63161_ok,t63162_ok,t63163_ok]
  decide +kernel
def t33709 : CertTree := (.dual 48 [(2,p 0x5d75c939841ca1ce4162882),(1,p 0x2eba641cc1ce5122082),(2,p 0x2eba241cc1ce5122082),(3,p 0x174511ce60e1882),(1,p 0x111ce70a1082)] [])
theorem t33709_ok : checkTreeNode 12 85 9 [1,0,4,6,8,3,0,0,0,5,2] [] [] t33709 = true := by
  decide +kernel
def t33708 : CertTree := (.dual 3 [(1,p 0x174511ce61a2948)] [])
theorem t33708_ok : checkTreeNode 12 85 9 [1,8,4,6,0,3,0,0,0,5,2] [] [] t33708 = true := by
  decide +kernel
def t33707 : CertTree := (.dual 48 [(2,p 0x175d724e622394818a3162882),(1,p 0x175d320e61e314814a3122082),(2,p 0xbae890730f18a4122082),(3,p 0xba288e730d14a40e1882),(1,p 0x2239ce14a50a1082)] [])
theorem t33707_ok : checkTreeNode 12 85 9 [1,0,4,6,0,3,0,0,0,5,2] [8] [] t33707 = true := by
  decide +kernel
def t16971 : CertTree := (.branch false t33731 [(1,t33732),(3,t33733),(4,t33734),(6,t33735),(7,t33736)])
theorem t16971_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,0,6,5,2] [] [] t16971 = true := by
  dsimp only [t16971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33731_ok,t33732_ok,t33733_ok,t33734_ok,t33735_ok,t33736_ok]
  decide +kernel
def t16970 : CertTree := (.branch false t33725 [(1,t33726),(3,t33727),(4,t33728),(6,t33729),(8,t33730)])
theorem t16970_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,0,6,0,5,2] [] [] t16970 = true := by
  dsimp only [t16970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33725_ok,t33726_ok,t33727_ok,t33728_ok,t33729_ok,t33730_ok]
  decide +kernel
def t16969 : CertTree := (.branch false t33719 [(1,t33720),(3,t33721),(4,t33722),(7,t33723),(8,t33724)])
theorem t16969_ok : checkTreeNode 12 85 8 [1,0,4,0,0,3,6,0,0,5,2] [] [] t16969 = true := by
  dsimp only [t16969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33719_ok,t33720_ok,t33721_ok,t33722_ok,t33723_ok,t33724_ok]
  decide +kernel
def t16968 : CertTree := (.branch false t33713 [(1,t33714),(3,t33715),(6,t33716),(7,t33717),(8,t33718)])
theorem t16968_ok : checkTreeNode 12 85 8 [1,0,4,0,6,3,0,0,0,5,2] [] [] t16968 = true := by
  dsimp only [t16968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33713_ok,t33714_ok,t33715_ok,t33716_ok,t33717_ok,t33718_ok]
  decide +kernel
def t16967 : CertTree := (.branch false t33707 [(1,t33708),(4,t33709),(6,t33710),(7,t33711),(8,t33712)])
theorem t16967_ok : checkTreeNode 12 85 8 [1,0,4,6,0,3,0,0,0,5,2] [] [] t16967 = true := by
  dsimp only [t16967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t33707_ok,t33708_ok,t33709_ok,t33710_ok,t33711_ok,t33712_ok]
  decide +kernel
def t7869 : CertTree := (.advance 9 11 t16971)
theorem t7869_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,0,6,5,2] [] [] t7869 = true := by
  dsimp only [t7869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16971_ok]
  decide +kernel
def t7868 : CertTree := (.advance 9 11 t16970)
theorem t7868_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,6,0,5,2] [] [] t7868 = true := by
  dsimp only [t7868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16970_ok]
  decide +kernel
def t7867 : CertTree := (.advance 9 11 t16969)
theorem t7867_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,6,0,0,5,2] [] [] t7867 = true := by
  dsimp only [t7867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16969_ok]
  decide +kernel
def t7866 : CertTree := (.advance 9 11 t16968)
theorem t7866_ok : checkTreeNode 12 85 7 [1,0,4,0,6,3,0,0,0,5,2] [] [] t7866 = true := by
  dsimp only [t7866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16968_ok]
  decide +kernel
def t7865 : CertTree := (.advance 9 11 t16967)
theorem t7865_ok : checkTreeNode 12 85 7 [1,0,4,6,0,3,0,0,0,5,2] [] [] t7865 = true := by
  dsimp only [t7865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t16967_ok]
  decide +kernel
def t7864 : CertTree := (.conflictDup 0 2 9 11)
theorem t7864_ok : checkTreeNode 12 85 7 [1,6,4,0,0,3,0,0,0,5,2] [] [] t7864 = true := by
  decide +kernel
def t7863 : CertTree := (.dual 48 [(2,p 0x2ebae49cc44f1883162882),(1,p 0x2eba641cc3cd1483122082),(2,p 0x2eba241cc3cd1083122082),(3,p 0xba288e730d14840e1882),(1,p 0x88e738b10840a1082)] [])
theorem t7863_ok : checkTreeNode 12 85 7 [1,0,4,0,0,3,0,0,0,5,2] [6] [] t7863 = true := by
  decide +kernel
def t3019 : CertTree := (.dual 48 [(2,p 0xbaebae49cc4472906962882),(1,p 0xbaeba641cc3c62905922082),(2,p 0xbaeba241cc3c62904922082),(3,p 0xbae8a239cc34529038e1882),(1,p 0x2d4a2239ce14a50a1082)] [])
theorem t3019_ok : checkTreeNode 12 85 6 [1,0,0,4,0,3,0,0,0,0,2] [5] [] t3019 = true := by
  decide +kernel
def t3018 : CertTree := (.branch false t7863 [(1,t7864),(3,t7865),(4,t7866),(6,t7867),(7,t7868),(8,t7869)])
theorem t3018_ok : checkTreeNode 12 85 6 [1,0,4,0,0,3,0,0,0,5,2] [] [] t3018 = true := by
  dsimp only [t3018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7863_ok,t7864_ok,t7865_ok,t7866_ok,t7867_ok,t7868_ok,t7869_ok]
  decide +kernel
end Pure12L85
