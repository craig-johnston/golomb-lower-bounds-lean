import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t209788 : CertTree := (.conflictDup 0 4 7 11)
theorem t209788_ok : checkTreeNode 12 85 16 [1,7,4,15,6,14,10,9,13,3,2] [] [] t209788 = true := by
  decide +kernel
def t209787 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t209787_ok : checkTreeNode 12 85 16 [1,7,4,0,6,14,10,9,13,3,2] [15] [] t209787 = true := by
  decide +kernel
def t206422 : CertTree := (.conflictDup 5 7 7 9)
theorem t206422_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,11,7,14,3,2] [] [] t206422 = true := by
  decide +kernel
def t206421 : CertTree := (.conflictDup 2 4 6 8)
theorem t206421_ok : checkTreeNode 12 85 15 [1,8,4,14,6,10,11,7,0,3,2] [] [] t206421 = true := by
  decide +kernel
def t206420 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206420_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,11,7,0,3,2] [14] [] t206420 = true := by
  decide +kernel
def t206419 : CertTree := (.conflictDup 5 7 8 10)
theorem t206419_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,7,11,14,3,2] [] [] t206419 = true := by
  decide +kernel
def t206418 : CertTree := (.conflictDup 2 4 6 8)
theorem t206418_ok : checkTreeNode 12 85 15 [1,8,4,14,6,10,7,11,0,3,2] [] [] t206418 = true := by
  decide +kernel
def t206417 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206417_ok : checkTreeNode 12 85 15 [1,8,4,0,6,10,7,11,0,3,2] [14] [] t206417 = true := by
  decide +kernel
def t206416 : CertTree := (.branch false t209787 [(3,t209788)])
theorem t206416_ok : checkTreeNode 12 85 15 [1,7,4,0,6,14,10,9,13,3,2] [] [] t206416 = true := by
  dsimp only [t206416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209787_ok,t209788_ok]
  decide +kernel
def t206415 : CertTree := (.conflictDup 2 4 8 11)
theorem t206415_ok : checkTreeNode 12 85 15 [1,7,4,14,6,0,10,9,13,3,2] [] [] t206415 = true := by
  decide +kernel
def t206414 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206414_ok : checkTreeNode 12 85 15 [1,7,4,0,6,0,10,9,13,3,2] [14] [] t206414 = true := by
  decide +kernel
def t206413 : CertTree := (.conflictDup 5 7 7 9)
theorem t206413_ok : checkTreeNode 12 85 15 [1,7,4,0,6,10,13,9,14,3,2] [] [] t206413 = true := by
  decide +kernel
def t206412 : CertTree := (.conflictDup 0 5 5 8)
theorem t206412_ok : checkTreeNode 12 85 15 [1,7,4,14,6,10,13,9,0,3,2] [] [] t206412 = true := by
  decide +kernel
def t206411 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206411_ok : checkTreeNode 12 85 15 [1,7,4,0,6,10,13,9,0,3,2] [14] [] t206411 = true := by
  decide +kernel
def t206410 : CertTree := (.conflictDup 3 5 8 11)
theorem t206410_ok : checkTreeNode 12 85 15 [1,7,4,13,6,10,0,9,14,3,2] [] [] t206410 = true := by
  decide +kernel
def t206409 : CertTree := (.conflictDup 2 5 6 8)
theorem t206409_ok : checkTreeNode 12 85 15 [1,7,4,13,6,10,14,9,0,3,2] [] [] t206409 = true := by
  decide +kernel
def t206408 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t206408_ok : checkTreeNode 12 85 15 [1,7,4,13,6,10,0,9,0,3,2] [14] [] t206408 = true := by
  decide +kernel
def t206407 : CertTree := (.conflictDup 5 7 7 9)
theorem t206407_ok : checkTreeNode 12 85 15 [1,7,4,0,6,14,9,10,13,3,2] [] [] t206407 = true := by
  decide +kernel
def t206406 : CertTree := (.conflictDup 2 4 8 11)
theorem t206406_ok : checkTreeNode 12 85 15 [1,7,4,14,6,0,9,10,13,3,2] [] [] t206406 = true := by
  decide +kernel
def t206405 : CertTree := (.dual 48 [(2,p 0x4c831478c41852082902),(1,p 0x44731468a41842082102),(2,p 0x44731468841842082102),(3,p 0x3c63142908),(1,p 0x63182108)] [])
theorem t206405_ok : checkTreeNode 12 85 15 [1,7,4,0,6,0,9,10,13,3,2] [14] [] t206405 = true := by
  decide +kernel
def t206404 : CertTree := (.conflictDup 5 7 8 11)
theorem t206404_ok : checkTreeNode 12 85 15 [1,7,4,0,6,10,9,13,14,3,2] [] [] t206404 = true := by
  decide +kernel
def t206403 : CertTree := (.conflictDup 0 5 5 8)
theorem t206403_ok : checkTreeNode 12 85 15 [1,7,4,14,6,10,9,13,0,3,2] [] [] t206403 = true := by
  decide +kernel
def t206402 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t206402_ok : checkTreeNode 12 85 15 [1,7,4,0,6,10,9,13,0,3,2] [14] [] t206402 = true := by
  decide +kernel
def t196986 : CertTree := (.branch false t206420 [(3,t206421),(8,t206422)])
theorem t196986_ok : checkTreeNode 12 85 14 [1,8,4,0,6,10,11,7,0,3,2] [] [] t196986 = true := by
  dsimp only [t196986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206420_ok,t206421_ok,t206422_ok]
  decide +kernel
def t196985 : CertTree := (.branch false t206417 [(3,t206418),(8,t206419)])
theorem t196985_ok : checkTreeNode 12 85 14 [1,8,4,0,6,10,7,11,0,3,2] [] [] t196985 = true := by
  dsimp only [t196985, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206417_ok,t206418_ok,t206419_ok]
  decide +kernel
def t196984 : CertTree := (.branch false t206414 [(3,t206415),(5,t206416)])
theorem t196984_ok : checkTreeNode 12 85 14 [1,7,4,0,6,0,10,9,13,3,2] [] [] t196984 = true := by
  dsimp only [t196984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206414_ok,t206415_ok,t206416_ok]
  decide +kernel
def t196983 : CertTree := (.conflictDup 4 6 6 8)
theorem t196983_ok : checkTreeNode 12 85 14 [1,7,4,0,6,13,10,9,0,3,2] [] [] t196983 = true := by
  decide +kernel
def t196982 : CertTree := (.conflictDup 3 5 6 8)
theorem t196982_ok : checkTreeNode 12 85 14 [1,7,4,13,6,0,10,9,0,3,2] [] [] t196982 = true := by
  decide +kernel
def t196981 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t196981_ok : checkTreeNode 12 85 14 [1,7,4,0,6,0,10,9,0,3,2] [13] [] t196981 = true := by
  decide +kernel
def t196980 : CertTree := (.conflictDup 4 6 8 10)
theorem t196980_ok : checkTreeNode 12 85 14 [1,7,4,0,6,10,0,9,13,3,2] [] [] t196980 = true := by
  decide +kernel
def t196979 : CertTree := (.branch false t206411 [(3,t206412),(8,t206413)])
theorem t196979_ok : checkTreeNode 12 85 14 [1,7,4,0,6,10,13,9,0,3,2] [] [] t196979 = true := by
  dsimp only [t196979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206411_ok,t206412_ok,t206413_ok]
  decide +kernel
def t196978 : CertTree := (.branch false t206408 [(6,t206409),(8,t206410)])
theorem t196978_ok : checkTreeNode 12 85 14 [1,7,4,13,6,10,0,9,0,3,2] [] [] t196978 = true := by
  dsimp only [t196978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206408_ok,t206409_ok,t206410_ok]
  decide +kernel
def t196977 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t196977_ok : checkTreeNode 12 85 14 [1,7,4,0,6,10,0,9,0,3,2] [13] [] t196977 = true := by
  decide +kernel
def t196976 : CertTree := (.branch false t206405 [(3,t206406),(5,t206407)])
theorem t196976_ok : checkTreeNode 12 85 14 [1,7,4,0,6,0,9,10,13,3,2] [] [] t196976 = true := by
  dsimp only [t196976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206405_ok,t206406_ok,t206407_ok]
  decide +kernel
def t196975 : CertTree := (.conflictDup 4 6 6 8)
theorem t196975_ok : checkTreeNode 12 85 14 [1,7,4,0,6,13,9,10,0,3,2] [] [] t196975 = true := by
  decide +kernel
def t196974 : CertTree := (.conflictDup 3 5 6 8)
theorem t196974_ok : checkTreeNode 12 85 14 [1,7,4,13,6,0,9,10,0,3,2] [] [] t196974 = true := by
  decide +kernel
def t196973 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t196973_ok : checkTreeNode 12 85 14 [1,7,4,0,6,0,9,10,0,3,2] [13] [] t196973 = true := by
  decide +kernel
def t196972 : CertTree := (.conflictDup 4 6 8 10)
theorem t196972_ok : checkTreeNode 12 85 14 [1,7,4,0,6,10,9,0,13,3,2] [] [] t196972 = true := by
  decide +kernel
def t196971 : CertTree := (.branch false t206402 [(3,t206403),(8,t206404)])
theorem t196971_ok : checkTreeNode 12 85 14 [1,7,4,0,6,10,9,13,0,3,2] [] [] t196971 = true := by
  dsimp only [t196971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t206402_ok,t206403_ok,t206404_ok]
  decide +kernel
def t196970 : CertTree := (.conflictDup 3 5 5 7)
theorem t196970_ok : checkTreeNode 12 85 14 [1,7,4,13,6,10,9,0,0,3,2] [] [] t196970 = true := by
  decide +kernel
def t196969 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t196969_ok : checkTreeNode 12 85 14 [1,7,4,0,6,10,9,0,0,3,2] [13] [] t196969 = true := by
  decide +kernel
def t177031 : CertTree := (.conflictDup 4 6 8 11)
theorem t177031_ok : checkTreeNode 12 85 13 [1,9,4,0,6,11,8,7,12,3,2] [] [] t177031 = true := by
  decide +kernel
def t177030 : CertTree := (.conflictDup 0 4 5 8)
theorem t177030_ok : checkTreeNode 12 85 13 [1,9,4,12,6,11,8,7,0,3,2] [] [] t177030 = true := by
  decide +kernel
def t177029 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177029_ok : checkTreeNode 12 85 13 [1,9,4,0,6,11,8,7,0,3,2] [12] [] t177029 = true := by
  decide +kernel
def t177028 : CertTree := (.advance 0 3 t196986)
theorem t177028_ok : checkTreeNode 12 85 13 [1,8,4,0,6,10,11,7,0,3,2] [] [] t177028 = true := by
  dsimp only [t177028, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196986_ok]
  decide +kernel
def t177027 : CertTree := (.conflictDup 4 6 8 11)
theorem t177027_ok : checkTreeNode 12 85 13 [1,9,4,0,6,11,7,8,12,3,2] [] [] t177027 = true := by
  decide +kernel
def t177026 : CertTree := (.conflictDup 0 4 5 8)
theorem t177026_ok : checkTreeNode 12 85 13 [1,9,4,12,6,11,7,8,0,3,2] [] [] t177026 = true := by
  decide +kernel
def t177025 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177025_ok : checkTreeNode 12 85 13 [1,9,4,0,6,11,7,8,0,3,2] [12] [] t177025 = true := by
  decide +kernel
def t177024 : CertTree := (.advance 0 3 t196985)
theorem t177024_ok : checkTreeNode 12 85 13 [1,8,4,0,6,10,7,11,0,3,2] [] [] t177024 = true := by
  dsimp only [t177024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196985_ok]
  decide +kernel
def t177023 : CertTree := (.conflictDup 6 8 8 11)
theorem t177023_ok : checkTreeNode 12 85 13 [1,10,4,0,6,7,9,8,12,3,2] [] [] t177023 = true := by
  decide +kernel
def t177022 : CertTree := (.conflictDup 2 4 5 7)
theorem t177022_ok : checkTreeNode 12 85 13 [1,10,4,12,6,7,9,8,0,3,2] [] [] t177022 = true := by
  decide +kernel
def t177021 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t177021_ok : checkTreeNode 12 85 13 [1,10,4,0,6,7,9,8,0,3,2] [12] [] t177021 = true := by
  decide +kernel
def t177020 : CertTree := (.branch false t196981 [(3,t196982),(5,t196983),(8,t196984)])
theorem t177020_ok : checkTreeNode 12 85 13 [1,7,4,0,6,0,10,9,0,3,2] [] [] t177020 = true := by
  dsimp only [t177020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196981_ok,t196982_ok,t196983_ok,t196984_ok]
  decide +kernel
def t177019 : CertTree := (.branch false t196977 [(3,t196978),(6,t196979),(8,t196980)])
theorem t177019_ok : checkTreeNode 12 85 13 [1,7,4,0,6,10,0,9,0,3,2] [] [] t177019 = true := by
  dsimp only [t177019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196977_ok,t196978_ok,t196979_ok,t196980_ok]
  decide +kernel
def t177018 : CertTree := (.branch false t196973 [(3,t196974),(5,t196975),(8,t196976)])
theorem t177018_ok : checkTreeNode 12 85 13 [1,7,4,0,6,0,9,10,0,3,2] [] [] t177018 = true := by
  dsimp only [t177018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196973_ok,t196974_ok,t196975_ok,t196976_ok]
  decide +kernel
def t177017 : CertTree := (.branch false t196969 [(3,t196970),(7,t196971),(8,t196972)])
theorem t177017_ok : checkTreeNode 12 85 13 [1,7,4,0,6,10,9,0,0,3,2] [] [] t177017 = true := by
  dsimp only [t177017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196969_ok,t196970_ok,t196971_ok,t196972_ok]
  decide +kernel
def t143928 : CertTree := (.conflictDup 4 7 7 11)
theorem t143928_ok : checkTreeNode 12 85 12 [1,0,4,0,6,9,8,11,7,3,2] [] [] t143928 = true := by
  decide +kernel
def t143927 : CertTree := (.conflictDup 3 5 5 7)
theorem t143927_ok : checkTreeNode 12 85 12 [1,0,4,11,6,9,8,0,7,3,2] [] [] t143927 = true := by
  decide +kernel
def t143926 : CertTree := (.conflictDup 0 2 8 11)
theorem t143926_ok : checkTreeNode 12 85 12 [1,11,4,0,6,9,8,0,7,3,2] [] [] t143926 = true := by
  decide +kernel
def t143925 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t143925_ok : checkTreeNode 12 85 12 [1,0,4,0,6,9,8,0,7,3,2] [11] [] t143925 = true := by
  decide +kernel
def t143924 : CertTree := (.conflictDup 2 5 6 8)
theorem t143924_ok : checkTreeNode 12 85 12 [1,0,4,9,6,0,8,11,7,3,2] [] [] t143924 = true := by
  decide +kernel
def t143923 : CertTree := (.conflictDup 2 5 5 7)
theorem t143923_ok : checkTreeNode 12 85 12 [1,0,4,9,6,11,8,0,7,3,2] [] [] t143923 = true := by
  decide +kernel
def t143922 : CertTree := (.conflictDup 0 2 8 11)
theorem t143922_ok : checkTreeNode 12 85 12 [1,11,4,9,6,0,8,0,7,3,2] [] [] t143922 = true := by
  decide +kernel
def t143921 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398818c3162882),(1,p 0x17250722398a18c4122082),(2,p 0x17210722398a18c4122082),(3,p 0x890838f18c50e1882),(1,p 0x421018c60a1082)] [])
theorem t143921_ok : checkTreeNode 12 85 12 [1,0,4,9,6,0,8,0,7,3,2] [11] [] t143921 = true := by
  decide +kernel
def t143920 : CertTree := (.conflictDup 4 7 7 11)
theorem t143920_ok : checkTreeNode 12 85 12 [1,0,4,0,6,8,9,11,7,3,2] [] [] t143920 = true := by
  decide +kernel
def t143919 : CertTree := (.conflictDup 3 5 5 7)
theorem t143919_ok : checkTreeNode 12 85 12 [1,0,4,11,6,8,9,0,7,3,2] [] [] t143919 = true := by
  decide +kernel
def t143918 : CertTree := (.conflictDup 0 2 8 11)
theorem t143918_ok : checkTreeNode 12 85 12 [1,11,4,0,6,8,9,0,7,3,2] [] [] t143918 = true := by
  decide +kernel
def t143917 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t143917_ok : checkTreeNode 12 85 12 [1,0,4,0,6,8,9,0,7,3,2] [11] [] t143917 = true := by
  decide +kernel
def t143916 : CertTree := (.conflictDup 0 3 8 10)
theorem t143916_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,8,7,11,3,2] [] [] t143916 = true := by
  decide +kernel
def t143915 : CertTree := (.branch false t177029 [(3,t177030),(8,t177031)])
theorem t143915_ok : checkTreeNode 12 85 12 [1,9,4,0,6,11,8,7,0,3,2] [] [] t143915 = true := by
  dsimp only [t143915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177029_ok,t177030_ok,t177031_ok]
  decide +kernel
def t143914 : CertTree := (.conflictDup 2 4 6 8)
theorem t143914_ok : checkTreeNode 12 85 12 [1,9,4,11,6,0,8,7,0,3,2] [] [] t143914 = true := by
  decide +kernel
def t143913 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t143913_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,8,7,0,3,2] [11] [] t143913 = true := by
  decide +kernel
def t143912 : CertTree := (.dual 10001 [(1667,p 0xf1cc5162906),(3333,p 0x63182108)] [])
theorem t143912_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,10,7,11,3,2] [] [] t143912 = true := by
  decide +kernel
def t143911 : CertTree := (.conflictDup 4 6 6 8)
theorem t143911_ok : checkTreeNode 12 85 12 [1,8,4,0,6,11,10,7,0,3,2] [] [] t143911 = true := by
  decide +kernel
def t143910 : CertTree := (.conflictDup 3 5 6 8)
theorem t143910_ok : checkTreeNode 12 85 12 [1,8,4,11,6,0,10,7,0,3,2] [] [] t143910 = true := by
  decide +kernel
def t143909 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t143909_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,10,7,0,3,2] [11] [] t143909 = true := by
  decide +kernel
def t143908 : CertTree := (.conflictDup 4 6 8 11)
theorem t143908_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,0,7,11,3,2] [] [] t143908 = true := by
  decide +kernel
def t143907 : CertTree := (.advance 1 3 t177028)
theorem t143907_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,11,7,0,3,2] [] [] t143907 = true := by
  dsimp only [t143907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177028_ok]
  decide +kernel
def t143906 : CertTree := (.dual 10002 [(833,p 0x5cb4a0890730839439c8),(834,p 0x2e5a5044839839ca)] [])
theorem t143906_ok : checkTreeNode 12 85 12 [1,8,4,11,6,10,0,7,0,3,2] [] [] t143906 = true := by
  decide +kernel
def t143905 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t143905_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,0,7,0,3,2] [11] [] t143905 = true := by
  decide +kernel
def t143904 : CertTree := (.conflictDup 0 3 8 10)
theorem t143904_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,7,8,11,3,2] [] [] t143904 = true := by
  decide +kernel
def t143903 : CertTree := (.branch false t177025 [(3,t177026),(8,t177027)])
theorem t143903_ok : checkTreeNode 12 85 12 [1,9,4,0,6,11,7,8,0,3,2] [] [] t143903 = true := by
  dsimp only [t143903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177025_ok,t177026_ok,t177027_ok]
  decide +kernel
def t143902 : CertTree := (.conflictDup 2 4 6 8)
theorem t143902_ok : checkTreeNode 12 85 12 [1,9,4,11,6,0,7,8,0,3,2] [] [] t143902 = true := by
  decide +kernel
def t143901 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t143901_ok : checkTreeNode 12 85 12 [1,9,4,0,6,0,7,8,0,3,2] [11] [] t143901 = true := by
  decide +kernel
def t143900 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t143900_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,7,10,11,3,2] [] [] t143900 = true := by
  decide +kernel
def t143899 : CertTree := (.conflictDup 4 6 6 8)
theorem t143899_ok : checkTreeNode 12 85 12 [1,8,4,0,6,11,7,10,0,3,2] [] [] t143899 = true := by
  decide +kernel
def t143898 : CertTree := (.conflictDup 3 5 6 8)
theorem t143898_ok : checkTreeNode 12 85 12 [1,8,4,11,6,0,7,10,0,3,2] [] [] t143898 = true := by
  decide +kernel
def t143897 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t143897_ok : checkTreeNode 12 85 12 [1,8,4,0,6,0,7,10,0,3,2] [11] [] t143897 = true := by
  decide +kernel
def t143896 : CertTree := (.conflictDup 4 6 8 11)
theorem t143896_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,7,0,11,3,2] [] [] t143896 = true := by
  decide +kernel
def t143895 : CertTree := (.advance 1 3 t177024)
theorem t143895_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,7,11,0,3,2] [] [] t143895 = true := by
  dsimp only [t143895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177024_ok]
  decide +kernel
def t143894 : CertTree := (.conflictDup 3 5 5 7)
theorem t143894_ok : checkTreeNode 12 85 12 [1,8,4,11,6,10,7,0,0,3,2] [] [] t143894 = true := by
  decide +kernel
def t143893 : CertTree := (.dual 48 [(2,p 0x5d72d0712830841478c41852082902),(1,p 0x2eb92838841868a41842082102),(2,p 0x2eb90838841868841842082102),(3,p 0x1744841c2908),(1,p 0x84202108)] [])
theorem t143893_ok : checkTreeNode 12 85 12 [1,8,4,0,6,10,7,0,0,3,2] [11] [] t143893 = true := by
  decide +kernel
def t143892 : CertTree := (.branch false t177021 [(3,t177022),(8,t177023)])
theorem t143892_ok : checkTreeNode 12 85 12 [1,10,4,0,6,7,9,8,0,3,2] [] [] t143892 = true := by
  dsimp only [t143892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177021_ok,t177022_ok,t177023_ok]
  decide +kernel
def t143891 : CertTree := (.advance 0 3 t177020)
theorem t143891_ok : checkTreeNode 12 85 12 [1,7,4,0,6,0,10,9,0,3,2] [] [] t143891 = true := by
  dsimp only [t143891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177020_ok]
  decide +kernel
def t143890 : CertTree := (.advance 0 3 t177019)
theorem t143890_ok : checkTreeNode 12 85 12 [1,7,4,0,6,10,0,9,0,3,2] [] [] t143890 = true := by
  dsimp only [t143890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177019_ok]
  decide +kernel
def t143889 : CertTree := (.advance 0 3 t177018)
theorem t143889_ok : checkTreeNode 12 85 12 [1,7,4,0,6,0,9,10,0,3,2] [] [] t143889 = true := by
  dsimp only [t143889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177018_ok]
  decide +kernel
def t143888 : CertTree := (.advance 0 3 t177017)
theorem t143888_ok : checkTreeNode 12 85 12 [1,7,4,0,6,10,9,0,0,3,2] [] [] t143888 = true := by
  dsimp only [t143888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t177017_ok]
  decide +kernel
def t104912 : CertTree := (.branch false t143925 [(1,t143926),(3,t143927),(7,t143928)])
theorem t104912_ok : checkTreeNode 12 85 11 [1,0,4,0,6,9,8,0,7,3,2] [] [] t104912 = true := by
  dsimp only [t104912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143925_ok,t143926_ok,t143927_ok,t143928_ok]
  decide +kernel
def t104911 : CertTree := (.branch false t143921 [(1,t143922),(5,t143923),(7,t143924)])
theorem t104911_ok : checkTreeNode 12 85 11 [1,0,4,9,6,0,8,0,7,3,2] [] [] t104911 = true := by
  dsimp only [t104911, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143921_ok,t143922_ok,t143923_ok,t143924_ok]
  decide +kernel
def t104910 : CertTree := (.branch false t143917 [(1,t143918),(3,t143919),(7,t143920)])
theorem t104910_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,9,0,7,3,2] [] [] t104910 = true := by
  dsimp only [t104910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143917_ok,t143918_ok,t143919_ok,t143920_ok]
  decide +kernel
def t104909 : CertTree := (.branch false t143913 [(3,t143914),(5,t143915),(8,t143916)])
theorem t104909_ok : checkTreeNode 12 85 11 [1,9,4,0,6,0,8,7,0,3,2] [] [] t104909 = true := by
  dsimp only [t104909, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143913_ok,t143914_ok,t143915_ok,t143916_ok]
  decide +kernel
def t104908 : CertTree := (.conflictDup 5 7 7 9)
theorem t104908_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,9,7,10,3,2] [] [] t104908 = true := by
  decide +kernel
def t104907 : CertTree := (.conflictDup 3 5 6 8)
theorem t104907_ok : checkTreeNode 12 85 11 [1,0,4,10,6,8,9,7,0,3,2] [] [] t104907 = true := by
  decide +kernel
def t104906 : CertTree := (.conflictDup 1 3 4 6)
theorem t104906_ok : checkTreeNode 12 85 11 [1,10,4,0,6,8,9,7,0,3,2] [] [] t104906 = true := by
  decide +kernel
def t104905 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104905_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,9,7,0,3,2] [10] [] t104905 = true := by
  decide +kernel
def t104904 : CertTree := (.conflictDup 0 3 8 10)
theorem t104904_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,0,7,10,3,2] [] [] t104904 = true := by
  decide +kernel
def t104903 : CertTree := (.branch false t143909 [(3,t143910),(5,t143911),(8,t143912)])
theorem t104903_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,10,7,0,3,2] [] [] t104903 = true := by
  dsimp only [t104903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143909_ok,t143910_ok,t143911_ok,t143912_ok]
  decide +kernel
def t104902 : CertTree := (.branch false t143905 [(3,t143906),(6,t143907),(8,t143908)])
theorem t104902_ok : checkTreeNode 12 85 11 [1,8,4,0,6,10,0,7,0,3,2] [] [] t104902 = true := by
  dsimp only [t104902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143905_ok,t143906_ok,t143907_ok,t143908_ok]
  decide +kernel
def t104901 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t104901_ok : checkTreeNode 12 85 11 [1,8,4,10,6,0,0,7,0,3,2] [] [] t104901 = true := by
  decide +kernel
def t104900 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t104900_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,0,7,0,3,2] [10] [] t104900 = true := by
  decide +kernel
def t104899 : CertTree := (.dual 10000 [(357,p 0x111c83162882),(1786,p 0xb10830e1882)] [])
theorem t104899_ok : checkTreeNode 12 85 11 [1,0,4,0,6,9,7,10,8,3,2] [] [] t104899 = true := by
  decide +kernel
def t104898 : CertTree := (.conflictDup 3 5 5 7)
theorem t104898_ok : checkTreeNode 12 85 11 [1,0,4,10,6,9,7,0,8,3,2] [] [] t104898 = true := by
  decide +kernel
def t104897 : CertTree := (.conflictDup 0 2 8 10)
theorem t104897_ok : checkTreeNode 12 85 11 [1,10,4,0,6,9,7,0,8,3,2] [] [] t104897 = true := by
  decide +kernel
def t104896 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t104896_ok : checkTreeNode 12 85 11 [1,0,4,0,6,9,7,0,8,3,2] [10] [] t104896 = true := by
  decide +kernel
def t104895 : CertTree := (.branch false t143901 [(3,t143902),(5,t143903),(8,t143904)])
theorem t104895_ok : checkTreeNode 12 85 11 [1,9,4,0,6,0,7,8,0,3,2] [] [] t104895 = true := by
  dsimp only [t104895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143901_ok,t143902_ok,t143903_ok,t143904_ok]
  decide +kernel
def t104894 : CertTree := (.conflictDup 5 7 8 11)
theorem t104894_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,7,9,10,3,2] [] [] t104894 = true := by
  decide +kernel
def t104893 : CertTree := (.conflictDup 3 5 6 8)
theorem t104893_ok : checkTreeNode 12 85 11 [1,0,4,10,6,8,7,9,0,3,2] [] [] t104893 = true := by
  decide +kernel
def t104892 : CertTree := (.conflictDup 0 3 5 7)
theorem t104892_ok : checkTreeNode 12 85 11 [1,10,4,0,6,8,7,9,0,3,2] [] [] t104892 = true := by
  decide +kernel
def t104891 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104891_ok : checkTreeNode 12 85 11 [1,0,4,0,6,8,7,9,0,3,2] [10] [] t104891 = true := by
  decide +kernel
def t104890 : CertTree := (.conflictDup 0 3 8 10)
theorem t104890_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,7,0,10,3,2] [] [] t104890 = true := by
  decide +kernel
def t104889 : CertTree := (.branch false t143897 [(3,t143898),(5,t143899),(8,t143900)])
theorem t104889_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,7,10,0,3,2] [] [] t104889 = true := by
  dsimp only [t104889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143897_ok,t143898_ok,t143899_ok,t143900_ok]
  decide +kernel
def t104888 : CertTree := (.branch false t143893 [(3,t143894),(7,t143895),(8,t143896)])
theorem t104888_ok : checkTreeNode 12 85 11 [1,8,4,0,6,10,7,0,0,3,2] [] [] t104888 = true := by
  dsimp only [t104888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143893_ok,t143894_ok,t143895_ok,t143896_ok]
  decide +kernel
def t104887 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t104887_ok : checkTreeNode 12 85 11 [1,8,4,10,6,0,7,0,0,3,2] [] [] t104887 = true := by
  decide +kernel
def t104886 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t104886_ok : checkTreeNode 12 85 11 [1,8,4,0,6,0,7,0,0,3,2] [10] [] t104886 = true := by
  decide +kernel
def t104885 : CertTree := (.conflictDup 4 6 8 10)
theorem t104885_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,9,8,10,3,2] [] [] t104885 = true := by
  decide +kernel
def t104884 : CertTree := (.conflictDup 3 5 5 7)
theorem t104884_ok : checkTreeNode 12 85 11 [1,0,4,10,6,7,9,8,0,3,2] [] [] t104884 = true := by
  decide +kernel
def t104883 : CertTree := (.advance 0 2 t143892)
theorem t104883_ok : checkTreeNode 12 85 11 [1,10,4,0,6,7,9,8,0,3,2] [] [] t104883 = true := by
  dsimp only [t104883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143892_ok]
  decide +kernel
def t104882 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104882_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,9,8,0,3,2] [10] [] t104882 = true := by
  decide +kernel
def t104881 : CertTree := (.dual 10000 [(357,p 0x111c83162882),(1786,p 0xb10830e1882)] [])
theorem t104881_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,8,10,9,3,2] [] [] t104881 = true := by
  decide +kernel
def t104880 : CertTree := (.conflictDup 2 4 8 11)
theorem t104880_ok : checkTreeNode 12 85 11 [1,0,4,10,6,7,8,0,9,3,2] [] [] t104880 = true := by
  decide +kernel
def t104879 : CertTree := (.conflictDup 1 3 8 11)
theorem t104879_ok : checkTreeNode 12 85 11 [1,10,4,0,6,7,8,0,9,3,2] [] [] t104879 = true := by
  decide +kernel
def t104878 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f1883162882),(1,p 0x17250710830d1483122082),(2,p 0x17210710830d1083122082),(3,p 0x22420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t104878_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,8,0,9,3,2] [10] [] t104878 = true := by
  decide +kernel
def t104877 : CertTree := (.conflictDup 5 7 8 11)
theorem t104877_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,8,9,10,3,2] [] [] t104877 = true := by
  decide +kernel
def t104876 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e2526162882),(1,p 0x2e5a502527122082),(2,p 0x172d28122082),(3,p 0x2d290e1882),(1,p 0xa1082)] [])
theorem t104876_ok : checkTreeNode 12 85 11 [1,0,4,10,6,7,8,9,0,3,2] [] [] t104876 = true := by
  decide +kernel
def t104875 : CertTree := (.conflictDup 0 3 5 7)
theorem t104875_ok : checkTreeNode 12 85 11 [1,10,4,0,6,7,8,9,0,3,2] [] [] t104875 = true := by
  decide +kernel
def t104874 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t104874_ok : checkTreeNode 12 85 11 [1,0,4,0,6,7,8,9,0,3,2] [10] [] t104874 = true := by
  decide +kernel
def t104873 : CertTree := (.dual 2 [(1,p 0xf3463142908),(1,p 0x39ce)] [])
theorem t104873_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,0,9,10,3,2] [] [] t104873 = true := by
  decide +kernel
def t104872 : CertTree := (.advance 1 3 t143891)
theorem t104872_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,10,9,0,3,2] [] [] t104872 = true := by
  dsimp only [t104872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143891_ok]
  decide +kernel
def t104871 : CertTree := (.advance 1 3 t143890)
theorem t104871_ok : checkTreeNode 12 85 11 [1,7,4,0,6,10,0,9,0,3,2] [] [] t104871 = true := by
  dsimp only [t104871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143890_ok]
  decide +kernel
def t104870 : CertTree := (.dual 10000 [(64,p 0x172d282688e62863103186),(1019,p 0xb9694134473143188),(63,p 0xb9294134473143188),(128,p 0x5c94a08a2398a),(382,p 0xb4a489e318a),(446,p 0x94a479a318a),(382,p 0x1e318c)] [])
theorem t104870_ok : checkTreeNode 12 85 11 [1,7,4,10,6,0,0,9,0,3,2] [] [] t104870 = true := by
  decide +kernel
def t104869 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t104869_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,0,9,0,3,2] [10] [] t104869 = true := by
  decide +kernel
def t104868 : CertTree := (.dual 2 [(1,p 0x42103463142908),(1,p 0x4210)] [])
theorem t104868_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,9,0,10,3,2] [] [] t104868 = true := by
  decide +kernel
def t104867 : CertTree := (.advance 1 3 t143889)
theorem t104867_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,9,10,0,3,2] [] [] t104867 = true := by
  dsimp only [t104867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143889_ok]
  decide +kernel
def t104866 : CertTree := (.advance 1 3 t143888)
theorem t104866_ok : checkTreeNode 12 85 11 [1,7,4,0,6,10,9,0,0,3,2] [] [] t104866 = true := by
  dsimp only [t104866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t143888_ok]
  decide +kernel
def t104865 : CertTree := (.dual 10000 [(3333,p 0x5d121071e318a),(3334,p 0x4210)] [])
theorem t104865_ok : checkTreeNode 12 85 11 [1,7,4,10,6,0,9,0,0,3,2] [] [] t104865 = true := by
  decide +kernel
def t104864 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t104864_ok : checkTreeNode 12 85 11 [1,7,4,0,6,0,9,0,0,3,2] [10] [] t104864 = true := by
  decide +kernel
def t67130 : CertTree := (.dual 16 [(2,p 0x88e628d1483122082),(1,p 0x1e318a14840e1882)] [])
theorem t67130_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,8,9,7,3,2] [] [] t67130 = true := by
  decide +kernel
def t67129 : CertTree := (.advance 8 10 t104912)
theorem t67129_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,8,0,7,3,2] [] [] t67129 = true := by
  dsimp only [t67129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104912_ok]
  decide +kernel
def t67128 : CertTree := (.advance 8 10 t104911)
theorem t67128_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,8,0,7,3,2] [] [] t67128 = true := by
  dsimp only [t67128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104911_ok]
  decide +kernel
def t67127 : CertTree := (.conflictDup 0 2 8 10)
theorem t67127_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,8,0,7,3,2] [] [] t67127 = true := by
  decide +kernel
def t67126 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t67126_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,8,0,7,3,2] [9] [] t67126 = true := by
  decide +kernel
def t67125 : CertTree := (.dual 16 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728b14830e1882),(1,p 0x88e730b14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t67125_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,9,7,3,2] [] [] t67125 = true := by
  decide +kernel
def t67124 : CertTree := (.advance 8 10 t104910)
theorem t67124_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,9,0,7,3,2] [] [] t67124 = true := by
  dsimp only [t67124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104910_ok]
  decide +kernel
def t67123 : CertTree := (.dual 10001 [(1667,p 0xba239cc1ce50e1882),(833,p 0x99e39cc1ce50e1882),(833,p 0x39ce)] [])
theorem t67123_ok : checkTreeNode 12 85 10 [1,0,4,9,6,8,0,0,7,3,2] [] [] t67123 = true := by
  decide +kernel
def t67122 : CertTree := (.conflictDup 0 2 8 10)
theorem t67122_ok : checkTreeNode 12 85 10 [1,9,4,0,6,8,0,0,7,3,2] [] [] t67122 = true := by
  decide +kernel
def t67121 : CertTree := (.dual 48 [(2,p 0x5d724e610728f1883162882),(1,p 0x5d320e60e728d1483122082),(2,p 0x5d120e60e728d1083122082),(3,p 0x8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t67121_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,0,7,3,2] [9] [] t67121 = true := by
  decide +kernel
def t67120 : CertTree := (.dual 16 [(2,p 0x88e628d1483122082),(1,p 0x1e318a14840e1882)] [])
theorem t67120_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,8,7,9,3,2] [] [] t67120 = true := by
  decide +kernel
def t67119 : CertTree := (.conflictDup 4 6 6 8)
theorem t67119_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,8,7,0,3,2] [] [] t67119 = true := by
  decide +kernel
def t67118 : CertTree := (.conflictDup 3 5 6 8)
theorem t67118_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,8,7,0,3,2] [] [] t67118 = true := by
  decide +kernel
def t67117 : CertTree := (.advance 0 2 t104909)
theorem t67117_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,8,7,0,3,2] [] [] t67117 = true := by
  dsimp only [t67117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104909_ok]
  decide +kernel
def t67116 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67116_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,8,7,0,3,2] [9] [] t67116 = true := by
  decide +kernel
def t67115 : CertTree := (.conflictDup 4 6 8 11)
theorem t67115_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,7,9,3,2] [] [] t67115 = true := by
  decide +kernel
def t67114 : CertTree := (.branch false t104905 [(1,t104906),(3,t104907),(8,t104908)])
theorem t67114_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,9,7,0,3,2] [] [] t67114 = true := by
  dsimp only [t67114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104905_ok,t104906_ok,t104907_ok,t104908_ok]
  decide +kernel
def t67113 : CertTree := (.dual 10002 [(714,p 0x2e5a5054839841ca1ce4162882),(715,p 0x172d282241cc1ce5122082)] [])
theorem t67113_ok : checkTreeNode 12 85 10 [1,0,4,9,6,8,0,7,0,3,2] [] [] t67113 = true := by
  decide +kernel
def t67112 : CertTree := (.conflictDup 0 3 4 6)
theorem t67112_ok : checkTreeNode 12 85 10 [1,9,4,0,6,8,0,7,0,3,2] [] [] t67112 = true := by
  decide +kernel
def t67111 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67111_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,0,7,0,3,2] [9] [] t67111 = true := by
  decide +kernel
def t67110 : CertTree := (.branch false t104900 [(3,t104901),(5,t104902),(6,t104903),(8,t104904)])
theorem t67110_ok : checkTreeNode 12 85 10 [1,8,4,0,6,0,0,7,0,3,2] [] [] t67110 = true := by
  dsimp only [t67110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104900_ok,t104901_ok,t104902_ok,t104903_ok,t104904_ok]
  decide +kernel
def t67109 : CertTree := (.dual 16 [(2,p 0x88e628d1483122082),(1,p 0x1e318a14840e1882)] [])
theorem t67109_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,7,9,8,3,2] [] [] t67109 = true := by
  decide +kernel
def t67108 : CertTree := (.branch false t104896 [(1,t104897),(3,t104898),(7,t104899)])
theorem t67108_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,7,0,8,3,2] [] [] t67108 = true := by
  dsimp only [t67108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104896_ok,t104897_ok,t104898_ok,t104899_ok]
  decide +kernel
def t67107 : CertTree := (.conflictDup 2 4 8 11)
theorem t67107_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,7,0,8,3,2] [] [] t67107 = true := by
  decide +kernel
def t67106 : CertTree := (.conflictDup 1 3 8 11)
theorem t67106_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,7,0,8,3,2] [] [] t67106 = true := by
  decide +kernel
def t67105 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t67105_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,7,0,8,3,2] [9] [] t67105 = true := by
  decide +kernel
def t67104 : CertTree := (.dual 16 [(2,p 0x88e628d1483122082),(1,p 0x1e318a14840e1882)] [])
theorem t67104_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,7,8,9,3,2] [] [] t67104 = true := by
  decide +kernel
def t67103 : CertTree := (.conflictDup 4 6 6 8)
theorem t67103_ok : checkTreeNode 12 85 10 [1,0,4,0,6,9,7,8,0,3,2] [] [] t67103 = true := by
  decide +kernel
def t67102 : CertTree := (.conflictDup 3 5 6 8)
theorem t67102_ok : checkTreeNode 12 85 10 [1,0,4,9,6,0,7,8,0,3,2] [] [] t67102 = true := by
  decide +kernel
def t67101 : CertTree := (.advance 0 2 t104895)
theorem t67101_ok : checkTreeNode 12 85 10 [1,9,4,0,6,0,7,8,0,3,2] [] [] t67101 = true := by
  dsimp only [t67101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104895_ok]
  decide +kernel
def t67100 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t67100_ok : checkTreeNode 12 85 10 [1,0,4,0,6,0,7,8,0,3,2] [9] [] t67100 = true := by
  decide +kernel
def t67099 : CertTree := (.conflictDup 4 6 8 11)
theorem t67099_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,7,0,9,3,2] [] [] t67099 = true := by
  decide +kernel
def t67098 : CertTree := (.branch false t104891 [(1,t104892),(3,t104893),(8,t104894)])
theorem t67098_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,7,9,0,3,2] [] [] t67098 = true := by
  dsimp only [t67098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104891_ok,t104892_ok,t104893_ok,t104894_ok]
  decide +kernel
def t67097 : CertTree := (.conflictDup 3 5 5 7)
theorem t67097_ok : checkTreeNode 12 85 10 [1,0,4,9,6,8,7,0,0,3,2] [] [] t67097 = true := by
  decide +kernel
def t67096 : CertTree := (.conflictDup 0 3 4 6)
theorem t67096_ok : checkTreeNode 12 85 10 [1,9,4,0,6,8,7,0,0,3,2] [] [] t67096 = true := by
  decide +kernel
def t67095 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67095_ok : checkTreeNode 12 85 10 [1,0,4,0,6,8,7,0,0,3,2] [9] [] t67095 = true := by
  decide +kernel
def t67094 : CertTree := (.branch false t104886 [(3,t104887),(5,t104888),(7,t104889),(8,t104890)])
theorem t67094_ok : checkTreeNode 12 85 10 [1,8,4,0,6,0,7,0,0,3,2] [] [] t67094 = true := by
  dsimp only [t67094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104886_ok,t104887_ok,t104888_ok,t104889_ok,t104890_ok]
  decide +kernel
def t67093 : CertTree := (.dual 16 [(1,p 0x1320e60e728d14830e1882),(1,p 0x111ce60e728b14830e1882),(1,p 0x88e730b14830e1882),(1,p 0x88e730b10830e1882)] [])
theorem t67093_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,0,8,9,3,2] [] [] t67093 = true := by
  decide +kernel
def t67092 : CertTree := (.branch false t104882 [(1,t104883),(3,t104884),(8,t104885)])
theorem t67092_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,9,8,0,3,2] [] [] t67092 = true := by
  dsimp only [t67092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104882_ok,t104883_ok,t104884_ok,t104885_ok]
  decide +kernel
def t67091 : CertTree := (.conflictDup 2 4 4 6)
theorem t67091_ok : checkTreeNode 12 85 10 [1,0,4,9,6,7,0,8,0,3,2] [] [] t67091 = true := by
  decide +kernel
def t67090 : CertTree := (.conflictDup 1 3 4 6)
theorem t67090_ok : checkTreeNode 12 85 10 [1,9,4,0,6,7,0,8,0,3,2] [] [] t67090 = true := by
  decide +kernel
def t67089 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f1883162882),(1,p 0xb96941320e60e728d1483122082),(2,p 0xb96941120e60e728d1083122082),(3,p 0x2d292239cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t67089_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,0,8,0,3,2] [9] [] t67089 = true := by
  decide +kernel
def t67088 : CertTree := (.branch false t104878 [(1,t104879),(3,t104880),(7,t104881)])
theorem t67088_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,8,0,9,3,2] [] [] t67088 = true := by
  dsimp only [t67088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104878_ok,t104879_ok,t104880_ok,t104881_ok]
  decide +kernel
def t67087 : CertTree := (.branch false t104874 [(1,t104875),(3,t104876),(8,t104877)])
theorem t67087_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,8,9,0,3,2] [] [] t67087 = true := by
  dsimp only [t67087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104874_ok,t104875_ok,t104876_ok,t104877_ok]
  decide +kernel
def t67086 : CertTree := (.conflictDup 3 5 5 7)
theorem t67086_ok : checkTreeNode 12 85 10 [1,0,4,9,6,7,8,0,0,3,2] [] [] t67086 = true := by
  decide +kernel
def t67085 : CertTree := (.conflictDup 1 3 4 6)
theorem t67085_ok : checkTreeNode 12 85 10 [1,9,4,0,6,7,8,0,0,3,2] [] [] t67085 = true := by
  decide +kernel
def t67084 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f1883162882),(1,p 0x5d7250710830d1483122082),(2,p 0x5d7210710830d1083122082),(3,p 0xba2420e14840e1882),(1,p 0x421010840a1082)] [])
theorem t67084_ok : checkTreeNode 12 85 10 [1,0,4,0,6,7,8,0,0,3,2] [9] [] t67084 = true := by
  decide +kernel
def t67083 : CertTree := (.conflictDup 0 3 8 10)
theorem t67083_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,0,0,9,3,2] [] [] t67083 = true := by
  decide +kernel
def t67082 : CertTree := (.branch false t104869 [(3,t104870),(5,t104871),(6,t104872),(8,t104873)])
theorem t67082_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,0,9,0,3,2] [] [] t67082 = true := by
  dsimp only [t67082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104869_ok,t104870_ok,t104871_ok,t104872_ok,t104873_ok]
  decide +kernel
def t67081 : CertTree := (.branch false t104864 [(3,t104865),(5,t104866),(7,t104867),(8,t104868)])
theorem t67081_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,9,0,0,3,2] [] [] t67081 = true := by
  dsimp only [t67081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t104864_ok,t104865_ok,t104866_ok,t104867_ok,t104868_ok]
  decide +kernel
def t67080 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t67080_ok : checkTreeNode 12 85 10 [1,7,4,0,6,9,0,0,0,3,2] [] [] t67080 = true := by
  decide +kernel
def t67079 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t67079_ok : checkTreeNode 12 85 10 [1,7,4,9,6,0,0,0,0,3,2] [] [] t67079 = true := by
  decide +kernel
def t67078 : CertTree := (.dual 48 [(2,p 0x175d74c831478c41852082902),(1,p 0x175d344731468a41842082102),(2,p 0x175d144731468841842082102),(3,p 0x174513c63142908),(1,p 0x113c63182108)] [])
theorem t67078_ok : checkTreeNode 12 85 10 [1,7,4,0,6,0,0,0,0,3,2] [9] [] t67078 = true := by
  decide +kernel
def t36139 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36139_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,8,7,3,2] [] [] t36139 = true := by
  decide +kernel
def t36138 : CertTree := (.branch false t67126 [(1,t67127),(3,t67128),(5,t67129),(7,t67130)])
theorem t36138_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,8,0,7,3,2] [] [] t36138 = true := by
  dsimp only [t36138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67126_ok,t67127_ok,t67128_ok,t67129_ok,t67130_ok]
  decide +kernel
def t36137 : CertTree := (.branch false t67121 [(1,t67122),(3,t67123),(6,t67124),(7,t67125)])
theorem t36137_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,0,0,7,3,2] [] [] t36137 = true := by
  dsimp only [t36137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67121_ok,t67122_ok,t67123_ok,t67124_ok,t67125_ok]
  decide +kernel
def t36136 : CertTree := (.conflictDup 2 4 8 11)
theorem t36136_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,0,0,7,3,2] [] [] t36136 = true := by
  decide +kernel
def t36135 : CertTree := (.conflictDup 1 3 8 11)
theorem t36135_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,0,0,7,3,2] [] [] t36135 = true := by
  decide +kernel
def t36134 : CertTree := (.dual 48 [(2,p 0xbae990628f1883162882),(1,p 0xba688e628d1483122082),(2,p 0xba288e628d1083122082),(3,p 0x2289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t36134_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,0,7,3,2] [8] [] t36134 = true := by
  decide +kernel
def t36133 : CertTree := (.dual 10000 [(909,p 0x2678e628d14830e1882),(909,p 0x2278e628b14830e1882),(227,p 0x2278c628b14830e1882),(228,p 0x89e318a14840e1882),(227,p 0x89a318a14840e1882)] [])
theorem t36133_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,7,8,3,2] [] [] t36133 = true := by
  decide +kernel
def t36132 : CertTree := (.branch false t67116 [(1,t67117),(3,t67118),(5,t67119),(8,t67120)])
theorem t36132_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,8,7,0,3,2] [] [] t36132 = true := by
  dsimp only [t36132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67116_ok,t67117_ok,t67118_ok,t67119_ok,t67120_ok]
  decide +kernel
def t36131 : CertTree := (.branch false t67111 [(1,t67112),(3,t67113),(6,t67114),(8,t67115)])
theorem t36131_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,0,7,0,3,2] [] [] t36131 = true := by
  dsimp only [t36131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67111_ok,t67112_ok,t67113_ok,t67114_ok,t67115_ok]
  decide +kernel
def t36130 : CertTree := (.dual 16 [(1,p 0xb969417448314318818c3162882),(1,p 0xb969413448314318818c3162882)] [])
theorem t36130_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,0,7,0,3,2] [] [] t36130 = true := by
  decide +kernel
def t36129 : CertTree := (.advance 0 2 t67110)
theorem t36129_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,0,7,0,3,2] [] [] t36129 = true := by
  dsimp only [t36129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67110_ok]
  decide +kernel
def t36128 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t36128_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,0,7,0,3,2] [8] [] t36128 = true := by
  decide +kernel
def t36127 : CertTree := (.branch false t67105 [(1,t67106),(3,t67107),(5,t67108),(7,t67109)])
theorem t36127_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,7,0,8,3,2] [] [] t36127 = true := by
  dsimp only [t36127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67105_ok,t67106_ok,t67107_ok,t67108_ok,t67109_ok]
  decide +kernel
def t36126 : CertTree := (.branch false t67100 [(1,t67101),(3,t67102),(5,t67103),(8,t67104)])
theorem t36126_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,7,8,0,3,2] [] [] t36126 = true := by
  dsimp only [t36126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67100_ok,t67101_ok,t67102_ok,t67103_ok,t67104_ok]
  decide +kernel
def t36125 : CertTree := (.branch false t67095 [(1,t67096),(3,t67097),(7,t67098),(8,t67099)])
theorem t36125_ok : checkTreeNode 12 85 9 [1,0,4,0,6,8,7,0,0,3,2] [] [] t36125 = true := by
  dsimp only [t36125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67095_ok,t67096_ok,t67097_ok,t67098_ok,t67099_ok]
  decide +kernel
def t36124 : CertTree := (.dual 8 [(1,p 0xbae520e447314398818c3162882)] [])
theorem t36124_ok : checkTreeNode 12 85 9 [1,0,4,8,6,0,7,0,0,3,2] [] [] t36124 = true := by
  decide +kernel
def t36123 : CertTree := (.advance 0 2 t67094)
theorem t36123_ok : checkTreeNode 12 85 9 [1,8,4,0,6,0,7,0,0,3,2] [] [] t36123 = true := by
  dsimp only [t36123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67094_ok]
  decide +kernel
def t36122 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t36122_ok : checkTreeNode 12 85 9 [1,0,4,0,6,0,7,0,0,3,2] [8] [] t36122 = true := by
  decide +kernel
def t36121 : CertTree := (.conflictDup 4 6 8 11)
theorem t36121_ok : checkTreeNode 12 85 9 [1,0,4,0,6,7,0,0,8,3,2] [] [] t36121 = true := by
  decide +kernel
def t36120 : CertTree := (.branch false t67089 [(1,t67090),(3,t67091),(6,t67092),(8,t67093)])
theorem t36120_ok : checkTreeNode 12 85 9 [1,0,4,0,6,7,0,8,0,3,2] [] [] t36120 = true := by
  dsimp only [t36120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67089_ok,t67090_ok,t67091_ok,t67092_ok,t67093_ok]
  decide +kernel
def t36119 : CertTree := (.branch false t67084 [(1,t67085),(3,t67086),(7,t67087),(8,t67088)])
theorem t36119_ok : checkTreeNode 12 85 9 [1,0,4,0,6,7,8,0,0,3,2] [] [] t36119 = true := by
  dsimp only [t36119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67084_ok,t67085_ok,t67086_ok,t67087_ok,t67088_ok]
  decide +kernel
def t36118 : CertTree := (.dual 6 [(1,p 0x2eba241cc1ce5122082)] [])
theorem t36118_ok : checkTreeNode 12 85 9 [1,0,4,8,6,7,0,0,0,3,2] [] [] t36118 = true := by
  decide +kernel
def t36117 : CertTree := (.conflictDup 0 3 4 6)
theorem t36117_ok : checkTreeNode 12 85 9 [1,8,4,0,6,7,0,0,0,3,2] [] [] t36117 = true := by
  decide +kernel
def t36116 : CertTree := (.dual 48 [(2,p 0x175d724e610728f1883162882),(1,p 0x175d320e60e728d1483122082),(2,p 0x175d120e60e728d1083122082),(3,p 0x2e8a239cc14840e1882),(1,p 0x2239ce10840a1082)] [])
theorem t36116_ok : checkTreeNode 12 85 9 [1,0,4,0,6,7,0,0,0,3,2] [8] [] t36116 = true := by
  decide +kernel
def t36115 : CertTree := (.branch false t67078 [(3,t67079),(5,t67080),(6,t67081),(7,t67082),(8,t67083)])
theorem t36115_ok : checkTreeNode 12 85 9 [1,7,4,0,6,0,0,0,0,3,2] [] [] t36115 = true := by
  dsimp only [t36115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t67078_ok,t67079_ok,t67080_ok,t67081_ok,t67082_ok,t67083_ok]
  decide +kernel
def t18379 : CertTree := (.branch false t36134 [(1,t36135),(3,t36136),(5,t36137),(6,t36138),(7,t36139)])
theorem t18379_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,0,7,3,2] [] [] t18379 = true := by
  dsimp only [t18379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36134_ok,t36135_ok,t36136_ok,t36137_ok,t36138_ok,t36139_ok]
  decide +kernel
def t18378 : CertTree := (.branch false t36128 [(1,t36129),(3,t36130),(5,t36131),(6,t36132),(8,t36133)])
theorem t18378_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,7,0,3,2] [] [] t18378 = true := by
  dsimp only [t18378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36128_ok,t36129_ok,t36130_ok,t36131_ok,t36132_ok,t36133_ok]
  decide +kernel
def t18377 : CertTree := (.branch false t36122 [(1,t36123),(3,t36124),(5,t36125),(7,t36126),(8,t36127)])
theorem t18377_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,7,0,0,3,2] [] [] t18377 = true := by
  dsimp only [t18377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36122_ok,t36123_ok,t36124_ok,t36125_ok,t36126_ok,t36127_ok]
  decide +kernel
def t18376 : CertTree := (.branch false t36116 [(1,t36117),(3,t36118),(6,t36119),(7,t36120),(8,t36121)])
theorem t18376_ok : checkTreeNode 12 85 8 [1,0,4,0,6,7,0,0,0,3,2] [] [] t18376 = true := by
  dsimp only [t18376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36116_ok,t36117_ok,t36118_ok,t36119_ok,t36120_ok,t36121_ok]
  decide +kernel
def t18375 : CertTree := (.dual 10001 [(156,p 0x175d744831439881cc3162882),(313,p 0x175d744731439881cc3162882),(312,p 0x175d5447314398818c3162882),(157,p 0x175d5447314318818c3162882),(156,p 0x175d3447314318818c3162882),(156,p 0x175d13c7314318818c3162882)] [])
theorem t18375_ok : checkTreeNode 12 85 8 [1,0,4,7,6,0,0,0,0,3,2] [] [] t18375 = true := by
  decide +kernel
def t18374 : CertTree := (.advance 0 2 t36115)
theorem t18374_ok : checkTreeNode 12 85 8 [1,7,4,0,6,0,0,0,0,3,2] [] [] t18374 = true := by
  dsimp only [t18374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36115_ok]
  decide +kernel
def t18373 : CertTree := (.dual 48 [(2,p 0x2ebae990628f1883162882),(1,p 0x2eba688e628d1483122082),(2,p 0x2eba288e628d1083122082),(3,p 0xba289e318a14840e1882),(1,p 0x89e318c10840a1082)] [])
theorem t18373_ok : checkTreeNode 12 85 8 [1,0,4,0,6,0,0,0,0,3,2] [7] [] t18373 = true := by
  decide +kernel
def t8607 : CertTree := (.branch false t18373 [(1,t18374),(3,t18375),(5,t18376),(6,t18377),(7,t18378),(8,t18379)])
theorem t8607_ok : checkTreeNode 12 85 7 [1,0,4,0,6,0,0,0,0,3,2] [] [] t8607 = true := by
  dsimp only [t8607, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t18373_ok,t18374_ok,t18375_ok,t18376_ok,t18377_ok,t18378_ok,t18379_ok]
  decide +kernel
end Pure12L85
