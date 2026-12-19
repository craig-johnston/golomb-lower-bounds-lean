import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t223960 : CertTree := (.conflictDup 1 3 7 10)
theorem t223960_ok : checkTreeNode 11 72 15 [2,1,14,8,12,11,7,6,4,5] [] [] t223960 = true := by
  decide +kernel
def t223959 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t223959_ok : checkTreeNode 11 72 15 [2,1,0,8,12,11,7,6,4,5] [14] [] t223959 = true := by
  decide +kernel
def t215535 : CertTree := (.branch false t223959 [(2,t223960)])
theorem t215535_ok : checkTreeNode 11 72 14 [2,1,0,8,12,11,7,6,4,5] [] [] t215535 = true := by
  dsimp only [t215535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223959_ok,t223960_ok]
  decide +kernel
def t215534 : CertTree := (.conflictDup 2 4 6 9)
theorem t215534_ok : checkTreeNode 11 72 14 [2,1,13,8,12,7,11,6,4,5] [] [] t215534 = true := by
  decide +kernel
def t215533 : CertTree := (.dual 4 [(1,p 0x24318818c2)] [])
theorem t215533_ok : checkTreeNode 11 72 14 [2,1,0,8,12,7,11,6,4,5] [13] [] t215533 = true := by
  decide +kernel
def t198428 : CertTree := (.conflictDup 1 3 8 10)
theorem t198428_ok : checkTreeNode 11 72 13 [2,1,12,5,6,8,10,7,9,4] [] [] t198428 = true := by
  decide +kernel
def t198427 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t198427_ok : checkTreeNode 11 72 13 [2,1,0,5,6,8,10,7,9,4] [12] [] t198427 = true := by
  decide +kernel
def t198426 : CertTree := (.conflictDup 2 5 7 10)
theorem t198426_ok : checkTreeNode 11 72 13 [2,1,12,5,6,7,8,9,10,4] [] [] t198426 = true := by
  decide +kernel
def t198425 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t198425_ok : checkTreeNode 11 72 13 [2,1,0,5,6,7,8,9,10,4] [12] [] t198425 = true := by
  decide +kernel
def t198424 : CertTree := (.advance 6 8 t215535)
theorem t198424_ok : checkTreeNode 11 72 13 [2,1,0,8,12,11,7,6,4,5] [] [] t198424 = true := by
  dsimp only [t198424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215535_ok]
  decide +kernel
def t198423 : CertTree := (.conflictDup 0 3 7 10)
theorem t198423_ok : checkTreeNode 11 72 13 [2,1,12,8,0,11,7,6,4,5] [] [] t198423 = true := by
  decide +kernel
def t198422 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198422_ok : checkTreeNode 11 72 13 [2,1,0,8,0,11,7,6,4,5] [12] [] t198422 = true := by
  decide +kernel
def t198421 : CertTree := (.conflictDup 3 5 5 7)
theorem t198421_ok : checkTreeNode 11 72 13 [2,1,0,8,11,12,7,6,4,5] [] [] t198421 = true := by
  decide +kernel
def t198420 : CertTree := (.conflictDup 0 3 7 10)
theorem t198420_ok : checkTreeNode 11 72 13 [2,1,12,8,11,0,7,6,4,5] [] [] t198420 = true := by
  decide +kernel
def t198419 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t198419_ok : checkTreeNode 11 72 13 [2,1,0,8,11,0,7,6,4,5] [12] [] t198419 = true := by
  decide +kernel
def t198418 : CertTree := (.branch false t215533 [(2,t215534)])
theorem t198418_ok : checkTreeNode 11 72 13 [2,1,0,8,12,7,11,6,4,5] [] [] t198418 = true := by
  dsimp only [t198418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215533_ok,t215534_ok]
  decide +kernel
def t198417 : CertTree := (.conflictDup 0 3 7 10)
theorem t198417_ok : checkTreeNode 11 72 13 [2,1,12,8,0,7,11,6,4,5] [] [] t198417 = true := by
  decide +kernel
def t198416 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198416_ok : checkTreeNode 11 72 13 [2,1,0,8,0,7,11,6,4,5] [12] [] t198416 = true := by
  decide +kernel
def t198415 : CertTree := (.conflictDup 4 6 6 8)
theorem t198415_ok : checkTreeNode 11 72 13 [2,1,0,8,11,7,12,6,4,5] [] [] t198415 = true := by
  decide +kernel
def t198414 : CertTree := (.conflictDup 0 3 7 10)
theorem t198414_ok : checkTreeNode 11 72 13 [2,1,12,8,11,7,0,6,4,5] [] [] t198414 = true := by
  decide +kernel
def t198413 : CertTree := (.dual 9 [(1,p 0x4c939839ca24418820c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t198413_ok : checkTreeNode 11 72 13 [2,1,0,8,11,7,0,6,4,5] [12] [] t198413 = true := by
  decide +kernel
def t198412 : CertTree := (.conflictDup 4 6 6 10)
theorem t198412_ok : checkTreeNode 11 72 13 [2,1,0,7,12,11,8,6,4,5] [] [] t198412 = true := by
  decide +kernel
def t198411 : CertTree := (.conflictDup 0 3 7 10)
theorem t198411_ok : checkTreeNode 11 72 13 [2,1,12,7,0,11,8,6,4,5] [] [] t198411 = true := by
  decide +kernel
def t198410 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198410_ok : checkTreeNode 11 72 13 [2,1,0,7,0,11,8,6,4,5] [12] [] t198410 = true := by
  decide +kernel
def t198409 : CertTree := (.conflictDup 3 5 5 7)
theorem t198409_ok : checkTreeNode 11 72 13 [2,1,0,7,12,8,11,6,4,5] [] [] t198409 = true := by
  decide +kernel
def t198408 : CertTree := (.conflictDup 0 3 7 10)
theorem t198408_ok : checkTreeNode 11 72 13 [2,1,12,7,0,8,11,6,4,5] [] [] t198408 = true := by
  decide +kernel
def t198407 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t198407_ok : checkTreeNode 11 72 13 [2,1,0,7,0,8,11,6,4,5] [12] [] t198407 = true := by
  decide +kernel
def t198406 : CertTree := (.conflictDup 3 5 6 8)
theorem t198406_ok : checkTreeNode 11 72 13 [2,1,0,7,11,8,12,6,4,5] [] [] t198406 = true := by
  decide +kernel
def t198405 : CertTree := (.conflictDup 0 3 7 10)
theorem t198405_ok : checkTreeNode 11 72 13 [2,1,12,7,11,8,0,6,4,5] [] [] t198405 = true := by
  decide +kernel
def t198404 : CertTree := (.dual 10000 [(455,p 0x2a49cc24418820c2),(227,p 0x2641cc24418820c2),(454,p 0x2641cc24418818c2),(1591,p 0x20e70e18c4),(228,p 0x1ce70e18c4)] [])
theorem t198404_ok : checkTreeNode 11 72 13 [2,1,0,7,11,8,0,6,4,5] [12] [] t198404 = true := by
  decide +kernel
def t170861 : CertTree := (.branch false t198427 [(2,t198428)])
theorem t170861_ok : checkTreeNode 11 72 12 [2,1,0,5,6,8,10,7,9,4] [] [] t170861 = true := by
  dsimp only [t170861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198427_ok,t198428_ok]
  decide +kernel
def t170860 : CertTree := (.branch false t198425 [(2,t198426)])
theorem t170860_ok : checkTreeNode 11 72 12 [2,1,0,5,6,7,8,9,10,4] [] [] t170860 = true := by
  dsimp only [t170860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198425_ok,t198426_ok]
  decide +kernel
def t170859 : CertTree := (.branch false t198422 [(2,t198423),(4,t198424)])
theorem t170859_ok : checkTreeNode 11 72 12 [2,1,0,8,0,11,7,6,4,5] [] [] t170859 = true := by
  dsimp only [t170859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198422_ok,t198423_ok,t198424_ok]
  decide +kernel
def t170858 : CertTree := (.branch false t198419 [(2,t198420),(5,t198421)])
theorem t170858_ok : checkTreeNode 11 72 12 [2,1,0,8,11,0,7,6,4,5] [] [] t170858 = true := by
  dsimp only [t170858, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198419_ok,t198420_ok,t198421_ok]
  decide +kernel
def t170857 : CertTree := (.conflictDup 0 4 6 10)
theorem t170857_ok : checkTreeNode 11 72 12 [2,1,11,8,0,0,7,6,4,5] [] [] t170857 = true := by
  decide +kernel
def t170856 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t170856_ok : checkTreeNode 11 72 12 [2,1,0,8,0,0,7,6,4,5] [11] [] t170856 = true := by
  decide +kernel
def t170855 : CertTree := (.branch false t198416 [(2,t198417),(4,t198418)])
theorem t170855_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,11,6,4,5] [] [] t170855 = true := by
  dsimp only [t170855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198416_ok,t198417_ok,t198418_ok]
  decide +kernel
def t170854 : CertTree := (.branch false t198413 [(2,t198414),(6,t198415)])
theorem t170854_ok : checkTreeNode 11 72 12 [2,1,0,8,11,7,0,6,4,5] [] [] t170854 = true := by
  dsimp only [t170854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198413_ok,t198414_ok,t198415_ok]
  decide +kernel
def t170853 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t170853_ok : checkTreeNode 11 72 12 [2,1,11,8,0,7,0,6,4,5] [] [] t170853 = true := by
  decide +kernel
def t170852 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t170852_ok : checkTreeNode 11 72 12 [2,1,0,8,0,7,0,6,4,5] [11] [] t170852 = true := by
  decide +kernel
def t170851 : CertTree := (.conflictDup 4 6 6 9)
theorem t170851_ok : checkTreeNode 11 72 12 [2,1,0,0,7,11,8,6,4,5] [] [] t170851 = true := by
  decide +kernel
def t170850 : CertTree := (.conflictDup 3 5 6 9)
theorem t170850_ok : checkTreeNode 11 72 12 [2,1,0,11,7,0,8,6,4,5] [] [] t170850 = true := by
  decide +kernel
def t170849 : CertTree := (.conflictDup 0 3 6 8)
theorem t170849_ok : checkTreeNode 11 72 12 [2,1,11,0,7,0,8,6,4,5] [] [] t170849 = true := by
  decide +kernel
def t170848 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t170848_ok : checkTreeNode 11 72 12 [2,1,0,0,7,0,8,6,4,5] [11] [] t170848 = true := by
  decide +kernel
def t170847 : CertTree := (.branch false t198410 [(2,t198411),(4,t198412)])
theorem t170847_ok : checkTreeNode 11 72 12 [2,1,0,7,0,11,8,6,4,5] [] [] t170847 = true := by
  dsimp only [t170847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198410_ok,t198411_ok,t198412_ok]
  decide +kernel
def t170846 : CertTree := (.conflictDup 3 5 6 9)
theorem t170846_ok : checkTreeNode 11 72 12 [2,1,0,7,11,0,8,6,4,5] [] [] t170846 = true := by
  decide +kernel
def t170845 : CertTree := (.conflictDup 2 4 6 9)
theorem t170845_ok : checkTreeNode 11 72 12 [2,1,11,7,0,0,8,6,4,5] [] [] t170845 = true := by
  decide +kernel
def t170844 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t170844_ok : checkTreeNode 11 72 12 [2,1,0,7,0,0,8,6,4,5] [11] [] t170844 = true := by
  decide +kernel
def t170843 : CertTree := (.branch false t198407 [(2,t198408),(4,t198409)])
theorem t170843_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,11,6,4,5] [] [] t170843 = true := by
  dsimp only [t170843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198407_ok,t198408_ok,t198409_ok]
  decide +kernel
def t170842 : CertTree := (.branch false t198404 [(2,t198405),(6,t198406)])
theorem t170842_ok : checkTreeNode 11 72 12 [2,1,0,7,11,8,0,6,4,5] [] [] t170842 = true := by
  dsimp only [t170842, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198404_ok,t198405_ok,t198406_ok]
  decide +kernel
def t170841 : CertTree := (.dual 1 [(1,p 0x739c294a)] [])
theorem t170841_ok : checkTreeNode 11 72 12 [2,1,11,7,0,8,0,6,4,5] [] [] t170841 = true := by
  decide +kernel
def t170840 : CertTree := (.dual 10000 [(455,p 0x1524e61a314824418820c2),(227,p 0x1320e61a314824418820c2),(454,p 0x1320e61a314824418818c2),(1591,p 0x10738d14a40e18c4),(228,p 0x39ce18a50e18c4),(227,p 0x294a)] [])
theorem t170840_ok : checkTreeNode 11 72 12 [2,1,0,7,0,8,0,6,4,5] [11] [] t170840 = true := by
  decide +kernel
def t134956 : CertTree := (.conflictDup 4 6 7 9)
theorem t134956_ok : checkTreeNode 11 72 11 [2,1,0,5,10,6,8,9,7,4] [] [] t134956 = true := by
  decide +kernel
def t134955 : CertTree := (.conflictDup 1 3 8 10)
theorem t134955_ok : checkTreeNode 11 72 11 [2,1,10,5,0,6,8,9,7,4] [] [] t134955 = true := by
  decide +kernel
def t134954 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t134954_ok : checkTreeNode 11 72 11 [2,1,0,5,0,6,8,9,7,4] [10] [] t134954 = true := by
  decide +kernel
def t134953 : CertTree := (.conflictDup 5 7 7 9)
theorem t134953_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,10,9,7,4] [] [] t134953 = true := by
  decide +kernel
def t134952 : CertTree := (.conflictDup 1 3 8 10)
theorem t134952_ok : checkTreeNode 11 72 11 [2,1,10,5,8,6,0,9,7,4] [] [] t134952 = true := by
  decide +kernel
def t134951 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t134951_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,0,9,7,4] [10] [] t134951 = true := by
  decide +kernel
def t134950 : CertTree := (.conflictDup 3 6 6 8)
theorem t134950_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,9,10,7,4] [] [] t134950 = true := by
  decide +kernel
def t134949 : CertTree := (.conflictDup 1 3 8 10)
theorem t134949_ok : checkTreeNode 11 72 11 [2,1,10,5,8,6,9,0,7,4] [] [] t134949 = true := by
  decide +kernel
def t134948 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t134948_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,9,0,7,4] [10] [] t134948 = true := by
  decide +kernel
def t134947 : CertTree := (.conflictDup 4 6 7 9)
theorem t134947_ok : checkTreeNode 11 72 11 [2,1,0,5,10,6,8,7,9,4] [] [] t134947 = true := by
  decide +kernel
def t134946 : CertTree := (.conflictDup 0 3 8 10)
theorem t134946_ok : checkTreeNode 11 72 11 [2,1,10,5,0,6,8,7,9,4] [] [] t134946 = true := by
  decide +kernel
def t134945 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134945_ok : checkTreeNode 11 72 11 [2,1,0,5,0,6,8,7,9,4] [10] [] t134945 = true := by
  decide +kernel
def t134944 : CertTree := (.conflictDup 4 6 8 10)
theorem t134944_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,9,7,10,4] [] [] t134944 = true := by
  decide +kernel
def t134943 : CertTree := (.conflictDup 1 4 6 8)
theorem t134943_ok : checkTreeNode 11 72 11 [2,1,10,5,8,6,9,7,0,4] [] [] t134943 = true := by
  decide +kernel
def t134942 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134942_ok : checkTreeNode 11 72 11 [2,1,0,5,8,6,9,7,0,4] [10] [] t134942 = true := by
  decide +kernel
def t134941 : CertTree := (.conflictDup 3 6 7 10)
theorem t134941_ok : checkTreeNode 11 72 11 [2,1,0,5,10,6,7,9,8,4] [] [] t134941 = true := by
  decide +kernel
def t134940 : CertTree := (.conflictDup 1 4 6 8)
theorem t134940_ok : checkTreeNode 11 72 11 [2,1,10,5,0,6,7,9,8,4] [] [] t134940 = true := by
  decide +kernel
def t134939 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t134939_ok : checkTreeNode 11 72 11 [2,1,0,5,0,6,7,9,8,4] [10] [] t134939 = true := by
  decide +kernel
def t134938 : CertTree := (.conflictDup 4 7 7 10)
theorem t134938_ok : checkTreeNode 11 72 11 [2,1,0,5,9,6,7,10,8,4] [] [] t134938 = true := by
  decide +kernel
def t134937 : CertTree := (.conflictDup 0 3 5 7)
theorem t134937_ok : checkTreeNode 11 72 11 [2,1,10,5,9,6,7,0,8,4] [] [] t134937 = true := by
  decide +kernel
def t134936 : CertTree := (.dual 10004 [(385,p 0x15290714830941442083c718830c2),(769,p 0x54941c4a0c24418820c2)] [])
theorem t134936_ok : checkTreeNode 11 72 11 [2,1,0,5,9,6,7,0,8,4] [10] [] t134936 = true := by
  decide +kernel
def t134935 : CertTree := (.conflictDup 4 7 7 10)
theorem t134935_ok : checkTreeNode 11 72 11 [2,1,0,5,7,6,9,8,10,4] [] [] t134935 = true := by
  decide +kernel
def t134934 : CertTree := (.conflictDup 1 5 5 8)
theorem t134934_ok : checkTreeNode 11 72 11 [2,1,10,5,7,6,9,8,0,4] [] [] t134934 = true := by
  decide +kernel
def t134933 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134933_ok : checkTreeNode 11 72 11 [2,1,0,5,7,6,9,8,0,4] [10] [] t134933 = true := by
  decide +kernel
def t134932 : CertTree := (.conflictDup 5 7 8 10)
theorem t134932_ok : checkTreeNode 11 72 11 [2,1,0,5,7,6,8,9,10,4] [] [] t134932 = true := by
  decide +kernel
def t134931 : CertTree := (.conflictDup 1 5 5 8)
theorem t134931_ok : checkTreeNode 11 72 11 [2,1,10,5,7,6,8,9,0,4] [] [] t134931 = true := by
  decide +kernel
def t134930 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134930_ok : checkTreeNode 11 72 11 [2,1,0,5,7,6,8,9,0,4] [10] [] t134930 = true := by
  decide +kernel
def t134929 : CertTree := (.conflictDup 5 7 7 10)
theorem t134929_ok : checkTreeNode 11 72 11 [2,1,0,5,6,10,9,7,8,4] [] [] t134929 = true := by
  decide +kernel
def t134928 : CertTree := (.conflictDup 2 4 7 9)
theorem t134928_ok : checkTreeNode 11 72 11 [2,1,10,5,6,0,9,7,8,4] [] [] t134928 = true := by
  decide +kernel
def t134927 : CertTree := (.dual 10 [(1,p 0x44731431882c518828c2),(1,p 0x34631418c6),(2,p 0x318c)] [])
theorem t134927_ok : checkTreeNode 11 72 11 [2,1,0,5,6,0,9,7,8,4] [10] [] t134927 = true := by
  decide +kernel
def t134926 : CertTree := (.conflictDup 4 6 7 9)
theorem t134926_ok : checkTreeNode 11 72 11 [2,1,0,5,6,10,8,7,9,4] [] [] t134926 = true := by
  decide +kernel
def t134925 : CertTree := (.conflictDup 0 3 8 10)
theorem t134925_ok : checkTreeNode 11 72 11 [2,1,10,5,6,0,8,7,9,4] [] [] t134925 = true := by
  decide +kernel
def t134924 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134924_ok : checkTreeNode 11 72 11 [2,1,0,5,6,0,8,7,9,4] [10] [] t134924 = true := by
  decide +kernel
def t134923 : CertTree := (.advance 3 5 t170861)
theorem t134923_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,10,7,9,4] [] [] t134923 = true := by
  dsimp only [t134923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170861_ok]
  decide +kernel
def t134922 : CertTree := (.conflictDup 0 3 8 10)
theorem t134922_ok : checkTreeNode 11 72 11 [2,1,10,5,6,8,0,7,9,4] [] [] t134922 = true := by
  decide +kernel
def t134921 : CertTree := (.dual 10 [(1,p 0x54839839ca2c518828c2),(1,p 0x739c18c6),(2,p 0x39ce)] [])
theorem t134921_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,0,7,9,4] [10] [] t134921 = true := by
  decide +kernel
def t134920 : CertTree := (.conflictDup 4 6 8 10)
theorem t134920_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,9,7,10,4] [] [] t134920 = true := by
  decide +kernel
def t134919 : CertTree := (.conflictDup 1 4 6 8)
theorem t134919_ok : checkTreeNode 11 72 11 [2,1,10,5,6,8,9,7,0,4] [] [] t134919 = true := by
  decide +kernel
def t134918 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134918_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,9,7,0,4] [10] [] t134918 = true := by
  decide +kernel
def t134917 : CertTree := (.conflictDup 3 6 7 10)
theorem t134917_ok : checkTreeNode 11 72 11 [2,1,0,5,6,10,7,9,8,4] [] [] t134917 = true := by
  decide +kernel
def t134916 : CertTree := (.conflictDup 2 5 7 10)
theorem t134916_ok : checkTreeNode 11 72 11 [2,1,10,5,6,0,7,9,8,4] [] [] t134916 = true := by
  decide +kernel
def t134915 : CertTree := (.dual 10 [(1,p 0x44731431882c518828c2),(1,p 0x34631418c6),(2,p 0x318c)] [])
theorem t134915_ok : checkTreeNode 11 72 11 [2,1,0,5,6,0,7,9,8,4] [10] [] t134915 = true := by
  decide +kernel
def t134914 : CertTree := (.conflictDup 4 7 7 10)
theorem t134914_ok : checkTreeNode 11 72 11 [2,1,0,5,6,9,7,10,8,4] [] [] t134914 = true := by
  decide +kernel
def t134913 : CertTree := (.conflictDup 1 4 5 7)
theorem t134913_ok : checkTreeNode 11 72 11 [2,1,10,5,6,9,7,0,8,4] [] [] t134913 = true := by
  decide +kernel
def t134912 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t134912_ok : checkTreeNode 11 72 11 [2,1,0,5,6,9,7,0,8,4] [10] [] t134912 = true := by
  decide +kernel
def t134911 : CertTree := (.conflictDup 3 6 7 10)
theorem t134911_ok : checkTreeNode 11 72 11 [2,1,0,5,6,10,7,8,9,4] [] [] t134911 = true := by
  decide +kernel
def t134910 : CertTree := (.conflictDup 0 3 8 10)
theorem t134910_ok : checkTreeNode 11 72 11 [2,1,10,5,6,0,7,8,9,4] [] [] t134910 = true := by
  decide +kernel
def t134909 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t134909_ok : checkTreeNode 11 72 11 [2,1,0,5,6,0,7,8,9,4] [10] [] t134909 = true := by
  decide +kernel
def t134908 : CertTree := (.conflictDup 3 6 7 9)
theorem t134908_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,7,10,9,4] [] [] t134908 = true := by
  decide +kernel
def t134907 : CertTree := (.conflictDup 0 3 8 10)
theorem t134907_ok : checkTreeNode 11 72 11 [2,1,10,5,6,8,7,0,9,4] [] [] t134907 = true := by
  decide +kernel
def t134906 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t134906_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,7,0,9,4] [10] [] t134906 = true := by
  decide +kernel
def t134905 : CertTree := (.conflictDup 4 6 8 10)
theorem t134905_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,7,9,10,4] [] [] t134905 = true := by
  decide +kernel
def t134904 : CertTree := (.conflictDup 1 4 6 8)
theorem t134904_ok : checkTreeNode 11 72 11 [2,1,10,5,6,8,7,9,0,4] [] [] t134904 = true := by
  decide +kernel
def t134903 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134903_ok : checkTreeNode 11 72 11 [2,1,0,5,6,8,7,9,0,4] [10] [] t134903 = true := by
  decide +kernel
def t134902 : CertTree := (.conflictDup 5 7 7 9)
theorem t134902_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,10,9,8,4] [] [] t134902 = true := by
  decide +kernel
def t134901 : CertTree := (.conflictDup 2 5 7 10)
theorem t134901_ok : checkTreeNode 11 72 11 [2,1,10,5,6,7,0,9,8,4] [] [] t134901 = true := by
  decide +kernel
def t134900 : CertTree := (.dual 10 [(1,p 0x54839839ca2c518828c2),(1,p 0x739c18c6),(2,p 0x39ce)] [])
theorem t134900_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,0,9,8,4] [10] [] t134900 = true := by
  decide +kernel
def t134899 : CertTree := (.conflictDup 4 7 7 10)
theorem t134899_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,9,10,8,4] [] [] t134899 = true := by
  decide +kernel
def t134898 : CertTree := (.conflictDup 1 4 5 7)
theorem t134898_ok : checkTreeNode 11 72 11 [2,1,10,5,6,7,9,0,8,4] [] [] t134898 = true := by
  decide +kernel
def t134897 : CertTree := (.dual 10 [(1,p 0xa94838a418420a34518828c2)] [])
theorem t134897_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,9,0,8,4] [10] [] t134897 = true := by
  decide +kernel
def t134896 : CertTree := (.conflictDup 4 7 7 10)
theorem t134896_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,9,8,10,4] [] [] t134896 = true := by
  decide +kernel
def t134895 : CertTree := (.conflictDup 0 5 5 8)
theorem t134895_ok : checkTreeNode 11 72 11 [2,1,10,5,6,7,9,8,0,4] [] [] t134895 = true := by
  decide +kernel
def t134894 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134894_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,9,8,0,4] [10] [] t134894 = true := by
  decide +kernel
def t134893 : CertTree := (.advance 3 5 t170860)
theorem t134893_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,8,9,10,4] [] [] t134893 = true := by
  dsimp only [t134893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170860_ok]
  decide +kernel
def t134892 : CertTree := (.conflictDup 0 5 5 8)
theorem t134892_ok : checkTreeNode 11 72 11 [2,1,10,5,6,7,8,9,0,4] [] [] t134892 = true := by
  decide +kernel
def t134891 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t134891_ok : checkTreeNode 11 72 11 [2,1,0,5,6,7,8,9,0,4] [10] [] t134891 = true := by
  decide +kernel
def t134890 : CertTree := (.branch false t170856 [(2,t170857),(4,t170858),(5,t170859)])
theorem t134890_ok : checkTreeNode 11 72 11 [2,1,0,8,0,0,7,6,4,5] [] [] t134890 = true := by
  dsimp only [t134890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170856_ok,t170857_ok,t170858_ok,t170859_ok]
  decide +kernel
def t134889 : CertTree := (.branch false t170852 [(2,t170853),(4,t170854),(6,t170855)])
theorem t134889_ok : checkTreeNode 11 72 11 [2,1,0,8,0,7,0,6,4,5] [] [] t134889 = true := by
  dsimp only [t134889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170852_ok,t170853_ok,t170854_ok,t170855_ok]
  decide +kernel
def t134888 : CertTree := (.branch false t170848 [(2,t170849),(3,t170850),(5,t170851)])
theorem t134888_ok : checkTreeNode 11 72 11 [2,1,0,0,7,0,8,6,4,5] [] [] t134888 = true := by
  dsimp only [t134888, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170848_ok,t170849_ok,t170850_ok,t170851_ok]
  decide +kernel
def t134887 : CertTree := (.branch false t170844 [(2,t170845),(4,t170846),(5,t170847)])
theorem t134887_ok : checkTreeNode 11 72 11 [2,1,0,7,0,0,8,6,4,5] [] [] t134887 = true := by
  dsimp only [t134887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170844_ok,t170845_ok,t170846_ok,t170847_ok]
  decide +kernel
def t134886 : CertTree := (.branch false t170840 [(2,t170841),(4,t170842),(6,t170843)])
theorem t134886_ok : checkTreeNode 11 72 11 [2,1,0,7,0,8,0,6,4,5] [] [] t134886 = true := by
  dsimp only [t134886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170840_ok,t170841_ok,t170842_ok,t170843_ok]
  decide +kernel
def t95916 : CertTree := (.conflictDup 5 7 7 9)
theorem t95916_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,9,8,7,4] [] [] t95916 = true := by
  decide +kernel
def t95915 : CertTree := (.conflictDup 4 6 7 9)
theorem t95915_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,0,8,7,4] [] [] t95915 = true := by
  decide +kernel
def t95914 : CertTree := (.conflictDup 1 4 7 9)
theorem t95914_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,0,8,7,4] [] [] t95914 = true := by
  decide +kernel
def t95913 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t95913_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,0,8,7,4] [9] [] t95913 = true := by
  decide +kernel
def t95912 : CertTree := (.branch false t134954 [(2,t134955),(4,t134956)])
theorem t95912_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,8,9,7,4] [] [] t95912 = true := by
  dsimp only [t95912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134954_ok,t134955_ok,t134956_ok]
  decide +kernel
def t95911 : CertTree := (.conflictDup 3 5 5 7)
theorem t95911_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,8,0,7,4] [] [] t95911 = true := by
  decide +kernel
def t95910 : CertTree := (.conflictDup 2 4 5 7)
theorem t95910_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,8,0,7,4] [] [] t95910 = true := by
  decide +kernel
def t95909 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t95909_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,8,0,7,4] [9] [] t95909 = true := by
  decide +kernel
def t95908 : CertTree := (.branch false t134951 [(2,t134952),(6,t134953)])
theorem t95908_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,9,7,4] [] [] t95908 = true := by
  dsimp only [t95908, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134951_ok,t134952_ok,t134953_ok]
  decide +kernel
def t95907 : CertTree := (.branch false t134948 [(2,t134949),(7,t134950)])
theorem t95907_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,9,0,7,4] [] [] t95907 = true := by
  dsimp only [t95907, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134948_ok,t134949_ok,t134950_ok]
  decide +kernel
def t95906 : CertTree := (.conflictDup 2 4 4 6)
theorem t95906_ok : checkTreeNode 11 72 10 [2,1,9,5,8,6,0,0,7,4] [] [] t95906 = true := by
  decide +kernel
def t95905 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t95905_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,0,7,4] [9] [] t95905 = true := by
  decide +kernel
def t95904 : CertTree := (.conflictDup 5 7 7 9)
theorem t95904_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,9,7,8,4] [] [] t95904 = true := by
  decide +kernel
def t95903 : CertTree := (.conflictDup 4 6 7 9)
theorem t95903_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,0,7,8,4] [] [] t95903 = true := by
  decide +kernel
def t95902 : CertTree := (.conflictDup 0 3 8 10)
theorem t95902_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,0,7,8,4] [] [] t95902 = true := by
  decide +kernel
def t95901 : CertTree := (.dual 10002 [(1667,p 0x1520e61a314824418820c2),(3333,p 0x294a)] [])
theorem t95901_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,0,7,8,4] [9] [] t95901 = true := by
  decide +kernel
def t95900 : CertTree := (.branch false t134945 [(2,t134946),(4,t134947)])
theorem t95900_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,8,7,9,4] [] [] t95900 = true := by
  dsimp only [t95900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134945_ok,t134946_ok,t134947_ok]
  decide +kernel
def t95899 : CertTree := (.conflictDup 4 6 6 8)
theorem t95899_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,8,7,0,4] [] [] t95899 = true := by
  decide +kernel
def t95898 : CertTree := (.conflictDup 1 4 6 8)
theorem t95898_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,8,7,0,4] [] [] t95898 = true := by
  decide +kernel
def t95897 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95897_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,8,7,0,4] [9] [] t95897 = true := by
  decide +kernel
def t95896 : CertTree := (.conflictDup 3 5 8 10)
theorem t95896_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,7,9,4] [] [] t95896 = true := by
  decide +kernel
def t95895 : CertTree := (.branch false t134942 [(2,t134943),(8,t134944)])
theorem t95895_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,9,7,0,4] [] [] t95895 = true := by
  dsimp only [t95895, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134942_ok,t134943_ok,t134944_ok]
  decide +kernel
def t95894 : CertTree := (.conflictDup 2 4 4 6)
theorem t95894_ok : checkTreeNode 11 72 10 [2,1,9,5,8,6,0,7,0,4] [] [] t95894 = true := by
  decide +kernel
def t95893 : CertTree := (.dual 10 [(1,p 0x54a4a0a90730839439c834518828c2),(1,p 0xa4a439ce)] [])
theorem t95893_ok : checkTreeNode 11 72 10 [2,1,0,5,8,6,0,7,0,4] [9] [] t95893 = true := by
  decide +kernel
def t95892 : CertTree := (.branch false t134939 [(2,t134940),(4,t134941)])
theorem t95892_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,7,9,8,4] [] [] t95892 = true := by
  dsimp only [t95892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134939_ok,t134940_ok,t134941_ok]
  decide +kernel
def t95891 : CertTree := (.branch false t134936 [(2,t134937),(7,t134938)])
theorem t95891_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,7,0,8,4] [] [] t95891 = true := by
  dsimp only [t95891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134936_ok,t134937_ok,t134938_ok]
  decide +kernel
def t95890 : CertTree := (.conflictDup 0 3 8 10)
theorem t95890_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,7,0,8,4] [] [] t95890 = true := by
  decide +kernel
def t95889 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t95889_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,7,0,8,4] [9] [] t95889 = true := by
  decide +kernel
def t95888 : CertTree := (.conflictDup 5 7 8 10)
theorem t95888_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,7,8,9,4] [] [] t95888 = true := by
  decide +kernel
def t95887 : CertTree := (.conflictDup 4 6 6 8)
theorem t95887_ok : checkTreeNode 11 72 10 [2,1,0,5,9,6,7,8,0,4] [] [] t95887 = true := by
  decide +kernel
def t95886 : CertTree := (.conflictDup 1 4 6 8)
theorem t95886_ok : checkTreeNode 11 72 10 [2,1,9,5,0,6,7,8,0,4] [] [] t95886 = true := by
  decide +kernel
def t95885 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t95885_ok : checkTreeNode 11 72 10 [2,1,0,5,0,6,7,8,0,4] [9] [] t95885 = true := by
  decide +kernel
def t95884 : CertTree := (.conflictDup 4 6 8 10)
theorem t95884_ok : checkTreeNode 11 72 10 [2,1,0,5,7,6,0,8,9,4] [] [] t95884 = true := by
  decide +kernel
def t95883 : CertTree := (.branch false t134933 [(2,t134934),(8,t134935)])
theorem t95883_ok : checkTreeNode 11 72 10 [2,1,0,5,7,6,9,8,0,4] [] [] t95883 = true := by
  dsimp only [t95883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134933_ok,t134934_ok,t134935_ok]
  decide +kernel
def t95882 : CertTree := (.conflictDup 0 3 3 5)
theorem t95882_ok : checkTreeNode 11 72 10 [2,1,9,5,7,6,0,8,0,4] [] [] t95882 = true := by
  decide +kernel
def t95881 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95881_ok : checkTreeNode 11 72 10 [2,1,0,5,7,6,0,8,0,4] [9] [] t95881 = true := by
  decide +kernel
def t95880 : CertTree := (.conflictDup 4 6 8 10)
theorem t95880_ok : checkTreeNode 11 72 10 [2,1,0,5,7,6,8,0,9,4] [] [] t95880 = true := by
  decide +kernel
def t95879 : CertTree := (.branch false t134930 [(2,t134931),(8,t134932)])
theorem t95879_ok : checkTreeNode 11 72 10 [2,1,0,5,7,6,8,9,0,4] [] [] t95879 = true := by
  dsimp only [t95879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134930_ok,t134931_ok,t134932_ok]
  decide +kernel
def t95878 : CertTree := (.conflictDup 2 4 5 7)
theorem t95878_ok : checkTreeNode 11 72 10 [2,1,9,5,7,6,8,0,0,4] [] [] t95878 = true := by
  decide +kernel
def t95877 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t95877_ok : checkTreeNode 11 72 10 [2,1,0,5,7,6,8,0,0,4] [9] [] t95877 = true := by
  decide +kernel
def t95876 : CertTree := (.branch false t134927 [(2,t134928),(5,t134929)])
theorem t95876_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,9,7,8,4] [] [] t95876 = true := by
  dsimp only [t95876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134927_ok,t134928_ok,t134929_ok]
  decide +kernel
def t95875 : CertTree := (.conflictDup 4 6 7 9)
theorem t95875_ok : checkTreeNode 11 72 10 [2,1,0,5,6,9,0,7,8,4] [] [] t95875 = true := by
  decide +kernel
def t95874 : CertTree := (.conflictDup 0 3 8 10)
theorem t95874_ok : checkTreeNode 11 72 10 [2,1,9,5,6,0,0,7,8,4] [] [] t95874 = true := by
  decide +kernel
def t95873 : CertTree := (.dual 10 [(1,p 0x15448314398834518828c2),(1,p 0x1e318c)] [])
theorem t95873_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,0,7,8,4] [9] [] t95873 = true := by
  decide +kernel
def t95872 : CertTree := (.branch false t134924 [(2,t134925),(5,t134926)])
theorem t95872_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,8,7,9,4] [] [] t95872 = true := by
  dsimp only [t95872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134924_ok,t134925_ok,t134926_ok]
  decide +kernel
def t95871 : CertTree := (.conflictDup 4 6 6 8)
theorem t95871_ok : checkTreeNode 11 72 10 [2,1,0,5,6,9,8,7,0,4] [] [] t95871 = true := by
  decide +kernel
def t95870 : CertTree := (.conflictDup 1 4 6 8)
theorem t95870_ok : checkTreeNode 11 72 10 [2,1,9,5,6,0,8,7,0,4] [] [] t95870 = true := by
  decide +kernel
def t95869 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95869_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,8,7,0,4] [9] [] t95869 = true := by
  decide +kernel
def t95868 : CertTree := (.branch false t134921 [(2,t134922),(6,t134923)])
theorem t95868_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,0,7,9,4] [] [] t95868 = true := by
  dsimp only [t95868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134921_ok,t134922_ok,t134923_ok]
  decide +kernel
def t95867 : CertTree := (.branch false t134918 [(2,t134919),(8,t134920)])
theorem t95867_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,9,7,0,4] [] [] t95867 = true := by
  dsimp only [t95867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134918_ok,t134919_ok,t134920_ok]
  decide +kernel
def t95866 : CertTree := (.conflictDup 2 4 4 6)
theorem t95866_ok : checkTreeNode 11 72 10 [2,1,9,5,6,8,0,7,0,4] [] [] t95866 = true := by
  decide +kernel
def t95865 : CertTree := (.dual 5001 [(242,p 0x54a4a0a94730a39441c834618830c2),(484,p 0x1529282239cc24318818c2),(161,p 0xa94940739c18c6)] [])
theorem t95865_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,0,7,0,4] [9] [] t95865 = true := by
  decide +kernel
def t95864 : CertTree := (.branch false t134915 [(2,t134916),(5,t134917)])
theorem t95864_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,7,9,8,4] [] [] t95864 = true := by
  dsimp only [t95864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134915_ok,t134916_ok,t134917_ok]
  decide +kernel
def t95863 : CertTree := (.branch false t134912 [(2,t134913),(7,t134914)])
theorem t95863_ok : checkTreeNode 11 72 10 [2,1,0,5,6,9,7,0,8,4] [] [] t95863 = true := by
  dsimp only [t95863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134912_ok,t134913_ok,t134914_ok]
  decide +kernel
def t95862 : CertTree := (.conflictDup 0 3 8 10)
theorem t95862_ok : checkTreeNode 11 72 10 [2,1,9,5,6,0,7,0,8,4] [] [] t95862 = true := by
  decide +kernel
def t95861 : CertTree := (.dual 7 [(1,p 0x2a520e44731439882c418820c2)] [])
theorem t95861_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,7,0,8,4] [9] [] t95861 = true := by
  decide +kernel
def t95860 : CertTree := (.branch false t134909 [(2,t134910),(5,t134911)])
theorem t95860_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,7,8,9,4] [] [] t95860 = true := by
  dsimp only [t95860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134909_ok,t134910_ok,t134911_ok]
  decide +kernel
def t95859 : CertTree := (.conflictDup 4 6 6 8)
theorem t95859_ok : checkTreeNode 11 72 10 [2,1,0,5,6,9,7,8,0,4] [] [] t95859 = true := by
  decide +kernel
def t95858 : CertTree := (.conflictDup 1 4 6 8)
theorem t95858_ok : checkTreeNode 11 72 10 [2,1,9,5,6,0,7,8,0,4] [] [] t95858 = true := by
  decide +kernel
def t95857 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t95857_ok : checkTreeNode 11 72 10 [2,1,0,5,6,0,7,8,0,4] [9] [] t95857 = true := by
  decide +kernel
def t95856 : CertTree := (.branch false t134906 [(2,t134907),(7,t134908)])
theorem t95856_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,7,0,9,4] [] [] t95856 = true := by
  dsimp only [t95856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134906_ok,t134907_ok,t134908_ok]
  decide +kernel
def t95855 : CertTree := (.branch false t134903 [(2,t134904),(8,t134905)])
theorem t95855_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,7,9,0,4] [] [] t95855 = true := by
  dsimp only [t95855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134903_ok,t134904_ok,t134905_ok]
  decide +kernel
def t95854 : CertTree := (.conflictDup 1 4 5 7)
theorem t95854_ok : checkTreeNode 11 72 10 [2,1,9,5,6,8,7,0,0,4] [] [] t95854 = true := by
  decide +kernel
def t95853 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t95853_ok : checkTreeNode 11 72 10 [2,1,0,5,6,8,7,0,0,4] [9] [] t95853 = true := by
  decide +kernel
def t95852 : CertTree := (.branch false t134900 [(2,t134901),(6,t134902)])
theorem t95852_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,0,9,8,4] [] [] t95852 = true := by
  dsimp only [t95852, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134900_ok,t134901_ok,t134902_ok]
  decide +kernel
def t95851 : CertTree := (.branch false t134897 [(2,t134898),(7,t134899)])
theorem t95851_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,9,0,8,4] [] [] t95851 = true := by
  dsimp only [t95851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134897_ok,t134898_ok,t134899_ok]
  decide +kernel
def t95850 : CertTree := (.conflictDup 0 3 8 10)
theorem t95850_ok : checkTreeNode 11 72 10 [2,1,9,5,6,7,0,0,8,4] [] [] t95850 = true := by
  decide +kernel
def t95849 : CertTree := (.dual 1 [(1,p 0x44739c18c6)] [])
theorem t95849_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,0,0,8,4] [9] [] t95849 = true := by
  decide +kernel
def t95848 : CertTree := (.conflictDup 4 6 8 10)
theorem t95848_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,0,8,9,4] [] [] t95848 = true := by
  decide +kernel
def t95847 : CertTree := (.branch false t134894 [(2,t134895),(8,t134896)])
theorem t95847_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,9,8,0,4] [] [] t95847 = true := by
  dsimp only [t95847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134894_ok,t134895_ok,t134896_ok]
  decide +kernel
def t95846 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t95846_ok : checkTreeNode 11 72 10 [2,1,9,5,6,7,0,8,0,4] [] [] t95846 = true := by
  decide +kernel
def t95845 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t95845_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,0,8,0,4] [9] [] t95845 = true := by
  decide +kernel
def t95844 : CertTree := (.conflictDup 4 6 8 10)
theorem t95844_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,8,0,9,4] [] [] t95844 = true := by
  decide +kernel
def t95843 : CertTree := (.branch false t134891 [(2,t134892),(8,t134893)])
theorem t95843_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,8,9,0,4] [] [] t95843 = true := by
  dsimp only [t95843, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134891_ok,t134892_ok,t134893_ok]
  decide +kernel
def t95842 : CertTree := (.conflictDup 1 4 5 7)
theorem t95842_ok : checkTreeNode 11 72 10 [2,1,9,5,6,7,8,0,0,4] [] [] t95842 = true := by
  decide +kernel
def t95841 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t95841_ok : checkTreeNode 11 72 10 [2,1,0,5,6,7,8,0,0,4] [9] [] t95841 = true := by
  decide +kernel
def t95840 : CertTree := (.advance 7 9 t134890)
theorem t95840_ok : checkTreeNode 11 72 10 [2,1,0,8,0,0,7,6,4,5] [] [] t95840 = true := by
  dsimp only [t95840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134890_ok]
  decide +kernel
def t95839 : CertTree := (.advance 7 9 t134889)
theorem t95839_ok : checkTreeNode 11 72 10 [2,1,0,8,0,7,0,6,4,5] [] [] t95839 = true := by
  dsimp only [t95839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134889_ok]
  decide +kernel
def t95838 : CertTree := (.advance 7 9 t134888)
theorem t95838_ok : checkTreeNode 11 72 10 [2,1,0,0,7,0,8,6,4,5] [] [] t95838 = true := by
  dsimp only [t95838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134888_ok]
  decide +kernel
def t95837 : CertTree := (.advance 7 9 t134887)
theorem t95837_ok : checkTreeNode 11 72 10 [2,1,0,7,0,0,8,6,4,5] [] [] t95837 = true := by
  dsimp only [t95837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134887_ok]
  decide +kernel
def t95836 : CertTree := (.advance 7 9 t134886)
theorem t95836_ok : checkTreeNode 11 72 10 [2,1,0,7,0,8,0,6,4,5] [] [] t95836 = true := by
  dsimp only [t95836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134886_ok]
  decide +kernel
def t58621 : CertTree := (.branch false t95913 [(2,t95914),(4,t95915),(6,t95916)])
theorem t58621_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,8,7,4] [] [] t58621 = true := by
  dsimp only [t58621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95913_ok,t95914_ok,t95915_ok,t95916_ok]
  decide +kernel
def t58620 : CertTree := (.branch false t95909 [(2,t95910),(4,t95911),(7,t95912)])
theorem t58620_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,8,0,7,4] [] [] t58620 = true := by
  dsimp only [t58620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95909_ok,t95910_ok,t95911_ok,t95912_ok]
  decide +kernel
def t58619 : CertTree := (.branch false t95905 [(2,t95906),(6,t95907),(7,t95908)])
theorem t58619_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,0,0,7,4] [] [] t58619 = true := by
  dsimp only [t58619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95905_ok,t95906_ok,t95907_ok,t95908_ok]
  decide +kernel
def t58618 : CertTree := (.conflictDup 0 3 8 10)
theorem t58618_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,0,0,7,4] [] [] t58618 = true := by
  decide +kernel
def t58617 : CertTree := (.dual 10002 [(1667,p 0x5531ce61a314824418820c2),(1666,p 0x44739c294a),(1667,p 0x739c294a)] [])
theorem t58617_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,0,7,4] [8] [] t58617 = true := by
  decide +kernel
def t58616 : CertTree := (.branch false t95901 [(2,t95902),(4,t95903),(6,t95904)])
theorem t58616_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,7,8,4] [] [] t58616 = true := by
  dsimp only [t58616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95901_ok,t95902_ok,t95903_ok,t95904_ok]
  decide +kernel
def t58615 : CertTree := (.branch false t95897 [(2,t95898),(4,t95899),(8,t95900)])
theorem t58615_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,8,7,0,4] [] [] t58615 = true := by
  dsimp only [t58615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95897_ok,t95898_ok,t95899_ok,t95900_ok]
  decide +kernel
def t58614 : CertTree := (.branch false t95893 [(2,t95894),(6,t95895),(8,t95896)])
theorem t58614_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,0,7,0,4] [] [] t58614 = true := by
  dsimp only [t58614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95893_ok,t95894_ok,t95895_ok,t95896_ok]
  decide +kernel
def t58613 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t58613_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,0,7,0,4] [] [] t58613 = true := by
  decide +kernel
def t58612 : CertTree := (.dual 4 [(1,p 0xa94941120e61a314824318818c2)] [])
theorem t58612_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,0,7,0,4] [8] [] t58612 = true := by
  decide +kernel
def t58611 : CertTree := (.branch false t95889 [(2,t95890),(4,t95891),(7,t95892)])
theorem t58611_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,7,0,8,4] [] [] t58611 = true := by
  dsimp only [t58611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95889_ok,t95890_ok,t95891_ok,t95892_ok]
  decide +kernel
def t58610 : CertTree := (.branch false t95885 [(2,t95886),(4,t95887),(8,t95888)])
theorem t58610_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,7,8,0,4] [] [] t58610 = true := by
  dsimp only [t58610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95885_ok,t95886_ok,t95887_ok,t95888_ok]
  decide +kernel
def t58609 : CertTree := (.conflictDup 3 5 5 7)
theorem t58609_ok : checkTreeNode 11 72 9 [2,1,0,5,8,6,7,0,0,4] [] [] t58609 = true := by
  decide +kernel
def t58608 : CertTree := (.conflictDup 2 4 5 7)
theorem t58608_ok : checkTreeNode 11 72 9 [2,1,8,5,0,6,7,0,0,4] [] [] t58608 = true := by
  decide +kernel
def t58607 : CertTree := (.dual 6 [(1,p 0xaaa4a0e21061e394824418820c2)] [])
theorem t58607_ok : checkTreeNode 11 72 9 [2,1,0,5,0,6,7,0,0,4] [8] [] t58607 = true := by
  decide +kernel
def t58606 : CertTree := (.conflictDup 3 5 8 10)
theorem t58606_ok : checkTreeNode 11 72 9 [2,1,0,5,7,6,0,0,8,4] [] [] t58606 = true := by
  decide +kernel
def t58605 : CertTree := (.branch false t95881 [(2,t95882),(6,t95883),(8,t95884)])
theorem t58605_ok : checkTreeNode 11 72 9 [2,1,0,5,7,6,0,8,0,4] [] [] t58605 = true := by
  dsimp only [t58605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95881_ok,t95882_ok,t95883_ok,t95884_ok]
  decide +kernel
def t58604 : CertTree := (.branch false t95877 [(2,t95878),(7,t95879),(8,t95880)])
theorem t58604_ok : checkTreeNode 11 72 9 [2,1,0,5,7,6,8,0,0,4] [] [] t58604 = true := by
  dsimp only [t58604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95877_ok,t95878_ok,t95879_ok,t95880_ok]
  decide +kernel
def t58603 : CertTree := (.conflictDup 2 4 4 6)
theorem t58603_ok : checkTreeNode 11 72 9 [2,1,8,5,7,6,0,0,0,4] [] [] t58603 = true := by
  decide +kernel
def t58602 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t58602_ok : checkTreeNode 11 72 9 [2,1,0,5,7,6,0,0,0,4] [8] [] t58602 = true := by
  decide +kernel
def t58601 : CertTree := (.branch false t95873 [(2,t95874),(5,t95875),(6,t95876)])
theorem t58601_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,0,7,8,4] [] [] t58601 = true := by
  dsimp only [t58601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95873_ok,t95874_ok,t95875_ok,t95876_ok]
  decide +kernel
def t58600 : CertTree := (.branch false t95869 [(2,t95870),(5,t95871),(8,t95872)])
theorem t58600_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,8,7,0,4] [] [] t58600 = true := by
  dsimp only [t58600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95869_ok,t95870_ok,t95871_ok,t95872_ok]
  decide +kernel
def t58599 : CertTree := (.branch false t95865 [(2,t95866),(6,t95867),(8,t95868)])
theorem t58599_ok : checkTreeNode 11 72 9 [2,1,0,5,6,8,0,7,0,4] [] [] t58599 = true := by
  dsimp only [t58599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95865_ok,t95866_ok,t95867_ok,t95868_ok]
  decide +kernel
def t58598 : CertTree := (.conflictDup 0 3 3 5)
theorem t58598_ok : checkTreeNode 11 72 9 [2,1,8,5,6,0,0,7,0,4] [] [] t58598 = true := by
  decide +kernel
def t58597 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t58597_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,0,7,0,4] [8] [] t58597 = true := by
  decide +kernel
def t58596 : CertTree := (.branch false t95861 [(2,t95862),(5,t95863),(7,t95864)])
theorem t58596_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,7,0,8,4] [] [] t58596 = true := by
  dsimp only [t58596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95861_ok,t95862_ok,t95863_ok,t95864_ok]
  decide +kernel
def t58595 : CertTree := (.branch false t95857 [(2,t95858),(5,t95859),(8,t95860)])
theorem t58595_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,7,8,0,4] [] [] t58595 = true := by
  dsimp only [t58595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95857_ok,t95858_ok,t95859_ok,t95860_ok]
  decide +kernel
def t58594 : CertTree := (.branch false t95853 [(2,t95854),(7,t95855),(8,t95856)])
theorem t58594_ok : checkTreeNode 11 72 9 [2,1,0,5,6,8,7,0,0,4] [] [] t58594 = true := by
  dsimp only [t58594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95853_ok,t95854_ok,t95855_ok,t95856_ok]
  decide +kernel
def t58593 : CertTree := (.conflictDup 0 3 3 5)
theorem t58593_ok : checkTreeNode 11 72 9 [2,1,8,5,6,0,7,0,0,4] [] [] t58593 = true := by
  decide +kernel
def t58592 : CertTree := (.dual 9 [(1,p 0xaaa520e44831439882c518828c2),(1,p 0x548420318c)] [])
theorem t58592_ok : checkTreeNode 11 72 9 [2,1,0,5,6,0,7,0,0,4] [8] [] t58592 = true := by
  decide +kernel
def t58591 : CertTree := (.branch false t95849 [(2,t95850),(6,t95851),(7,t95852)])
theorem t58591_ok : checkTreeNode 11 72 9 [2,1,0,5,6,7,0,0,8,4] [] [] t58591 = true := by
  dsimp only [t58591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95849_ok,t95850_ok,t95851_ok,t95852_ok]
  decide +kernel
def t58590 : CertTree := (.branch false t95845 [(2,t95846),(6,t95847),(8,t95848)])
theorem t58590_ok : checkTreeNode 11 72 9 [2,1,0,5,6,7,0,8,0,4] [] [] t58590 = true := by
  dsimp only [t58590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95845_ok,t95846_ok,t95847_ok,t95848_ok]
  decide +kernel
def t58589 : CertTree := (.branch false t95841 [(2,t95842),(7,t95843),(8,t95844)])
theorem t58589_ok : checkTreeNode 11 72 9 [2,1,0,5,6,7,8,0,0,4] [] [] t58589 = true := by
  dsimp only [t58589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95841_ok,t95842_ok,t95843_ok,t95844_ok]
  decide +kernel
def t58588 : CertTree := (.conflictDup 2 4 4 6)
theorem t58588_ok : checkTreeNode 11 72 9 [2,1,8,5,6,7,0,0,0,4] [] [] t58588 = true := by
  decide +kernel
def t58587 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t58587_ok : checkTreeNode 11 72 9 [2,1,0,5,6,7,0,0,0,4] [8] [] t58587 = true := by
  decide +kernel
def t58586 : CertTree := (.conflictDup 5 7 7 10)
theorem t58586_ok : checkTreeNode 11 72 9 [2,1,0,0,0,8,7,6,4,5] [] [] t58586 = true := by
  decide +kernel
def t58585 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t58585_ok : checkTreeNode 11 72 9 [2,1,0,0,8,0,7,6,4,5] [] [] t58585 = true := by
  decide +kernel
def t58584 : CertTree := (.advance 8 10 t95840)
theorem t58584_ok : checkTreeNode 11 72 9 [2,1,0,8,0,0,7,6,4,5] [] [] t58584 = true := by
  dsimp only [t58584, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95840_ok]
  decide +kernel
def t58583 : CertTree := (.conflictDup 1 3 8 10)
theorem t58583_ok : checkTreeNode 11 72 9 [2,1,8,0,0,0,7,6,4,5] [] [] t58583 = true := by
  decide +kernel
def t58582 : CertTree := (.dual 30 [(1,p 0x1544f34518828c2),(2,p 0x113cd2c418820c2),(2,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t58582_ok : checkTreeNode 11 72 9 [2,1,0,0,0,0,7,6,4,5] [8] [] t58582 = true := by
  decide +kernel
def t58581 : CertTree := (.conflictDup 5 7 7 10)
theorem t58581_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,8,6,4,5] [] [] t58581 = true := by
  decide +kernel
def t58580 : CertTree := (.conflictDup 4 6 7 10)
theorem t58580_ok : checkTreeNode 11 72 9 [2,1,0,0,8,7,0,6,4,5] [] [] t58580 = true := by
  decide +kernel
def t58579 : CertTree := (.advance 8 10 t95839)
theorem t58579_ok : checkTreeNode 11 72 9 [2,1,0,8,0,7,0,6,4,5] [] [] t58579 = true := by
  dsimp only [t58579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95839_ok]
  decide +kernel
def t58578 : CertTree := (.conflictDup 1 3 8 10)
theorem t58578_ok : checkTreeNode 11 72 9 [2,1,8,0,0,7,0,6,4,5] [] [] t58578 = true := by
  decide +kernel
def t58577 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t58577_ok : checkTreeNode 11 72 9 [2,1,0,0,0,7,0,6,4,5] [8] [] t58577 = true := by
  decide +kernel
def t58576 : CertTree := (.advance 8 10 t95838)
theorem t58576_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,8,6,4,5] [] [] t58576 = true := by
  dsimp only [t58576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95838_ok]
  decide +kernel
def t58575 : CertTree := (.conflictDup 4 6 7 10)
theorem t58575_ok : checkTreeNode 11 72 9 [2,1,0,0,7,8,0,6,4,5] [] [] t58575 = true := by
  decide +kernel
def t58574 : CertTree := (.conflictDup 3 5 7 10)
theorem t58574_ok : checkTreeNode 11 72 9 [2,1,0,8,7,0,0,6,4,5] [] [] t58574 = true := by
  decide +kernel
def t58573 : CertTree := (.conflictDup 1 3 8 10)
theorem t58573_ok : checkTreeNode 11 72 9 [2,1,8,0,7,0,0,6,4,5] [] [] t58573 = true := by
  decide +kernel
def t58572 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t58572_ok : checkTreeNode 11 72 9 [2,1,0,0,7,0,0,6,4,5] [8] [] t58572 = true := by
  decide +kernel
def t58571 : CertTree := (.advance 8 10 t95837)
theorem t58571_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,8,6,4,5] [] [] t58571 = true := by
  dsimp only [t58571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95837_ok]
  decide +kernel
def t58570 : CertTree := (.advance 8 10 t95836)
theorem t58570_ok : checkTreeNode 11 72 9 [2,1,0,7,0,8,0,6,4,5] [] [] t58570 = true := by
  dsimp only [t58570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95836_ok]
  decide +kernel
def t58569 : CertTree := (.conflictDup 3 5 7 10)
theorem t58569_ok : checkTreeNode 11 72 9 [2,1,0,7,8,0,0,6,4,5] [] [] t58569 = true := by
  decide +kernel
def t58568 : CertTree := (.conflictDup 1 3 8 10)
theorem t58568_ok : checkTreeNode 11 72 9 [2,1,8,7,0,0,0,6,4,5] [] [] t58568 = true := by
  decide +kernel
def t58567 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t58567_ok : checkTreeNode 11 72 9 [2,1,0,7,0,0,0,6,4,5] [8] [] t58567 = true := by
  decide +kernel
def t29927 : CertTree := (.branch false t58617 [(2,t58618),(4,t58619),(6,t58620),(7,t58621)])
theorem t29927_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,0,0,7,4] [] [] t29927 = true := by
  dsimp only [t29927, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58617_ok,t58618_ok,t58619_ok,t58620_ok,t58621_ok]
  decide +kernel
def t29926 : CertTree := (.branch false t58612 [(2,t58613),(4,t58614),(6,t58615),(8,t58616)])
theorem t29926_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,0,7,0,4] [] [] t29926 = true := by
  dsimp only [t29926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58612_ok,t58613_ok,t58614_ok,t58615_ok,t58616_ok]
  decide +kernel
def t29925 : CertTree := (.branch false t58607 [(2,t58608),(4,t58609),(7,t58610),(8,t58611)])
theorem t29925_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,7,0,0,4] [] [] t29925 = true := by
  dsimp only [t29925, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58607_ok,t58608_ok,t58609_ok,t58610_ok,t58611_ok]
  decide +kernel
def t29924 : CertTree := (.branch false t58602 [(2,t58603),(6,t58604),(7,t58605),(8,t58606)])
theorem t29924_ok : checkTreeNode 11 72 8 [2,1,0,5,7,6,0,0,0,4] [] [] t29924 = true := by
  dsimp only [t29924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58602_ok,t58603_ok,t58604_ok,t58605_ok,t58606_ok]
  decide +kernel
def t29923 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t29923_ok : checkTreeNode 11 72 8 [2,1,7,5,0,6,0,0,0,4] [] [] t29923 = true := by
  decide +kernel
def t29922 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t29922_ok : checkTreeNode 11 72 8 [2,1,0,5,0,6,0,0,0,4] [7] [] t29922 = true := by
  decide +kernel
def t29921 : CertTree := (.conflictDup 3 5 8 10)
theorem t29921_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,0,0,7,4] [] [] t29921 = true := by
  decide +kernel
def t29920 : CertTree := (.branch false t58597 [(2,t58598),(5,t58599),(6,t58600),(8,t58601)])
theorem t29920_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,0,7,0,4] [] [] t29920 = true := by
  dsimp only [t29920, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58597_ok,t58598_ok,t58599_ok,t58600_ok,t58601_ok]
  decide +kernel
def t29919 : CertTree := (.branch false t58592 [(2,t58593),(5,t58594),(7,t58595),(8,t58596)])
theorem t29919_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,7,0,0,4] [] [] t29919 = true := by
  dsimp only [t29919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58592_ok,t58593_ok,t58594_ok,t58595_ok,t58596_ok]
  decide +kernel
def t29918 : CertTree := (.branch false t58587 [(2,t58588),(6,t58589),(7,t58590),(8,t58591)])
theorem t29918_ok : checkTreeNode 11 72 8 [2,1,0,5,6,7,0,0,0,4] [] [] t29918 = true := by
  dsimp only [t29918, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58587_ok,t58588_ok,t58589_ok,t58590_ok,t58591_ok]
  decide +kernel
def t29917 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t29917_ok : checkTreeNode 11 72 8 [2,1,7,5,6,0,0,0,0,4] [] [] t29917 = true := by
  decide +kernel
def t29916 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t29916_ok : checkTreeNode 11 72 8 [2,1,0,5,6,0,0,0,0,4] [7] [] t29916 = true := by
  decide +kernel
def t29915 : CertTree := (.branch false t58582 [(2,t58583),(3,t58584),(4,t58585),(5,t58586)])
theorem t29915_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,7,6,4,5] [] [] t29915 = true := by
  dsimp only [t29915, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58582_ok,t58583_ok,t58584_ok,t58585_ok,t58586_ok]
  decide +kernel
def t29914 : CertTree := (.branch false t58577 [(2,t58578),(3,t58579),(4,t58580),(6,t58581)])
theorem t29914_ok : checkTreeNode 11 72 8 [2,1,0,0,0,7,0,6,4,5] [] [] t29914 = true := by
  dsimp only [t29914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58577_ok,t58578_ok,t58579_ok,t58580_ok,t58581_ok]
  decide +kernel
def t29913 : CertTree := (.branch false t58572 [(2,t58573),(3,t58574),(5,t58575),(6,t58576)])
theorem t29913_ok : checkTreeNode 11 72 8 [2,1,0,0,7,0,0,6,4,5] [] [] t29913 = true := by
  dsimp only [t29913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58572_ok,t58573_ok,t58574_ok,t58575_ok,t58576_ok]
  decide +kernel
def t29912 : CertTree := (.branch false t58567 [(2,t58568),(4,t58569),(5,t58570),(6,t58571)])
theorem t29912_ok : checkTreeNode 11 72 8 [2,1,0,7,0,0,0,6,4,5] [] [] t29912 = true := by
  dsimp only [t29912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58567_ok,t58568_ok,t58569_ok,t58570_ok,t58571_ok]
  decide +kernel
def t29911 : CertTree := (.conflictDup 0 3 7 9)
theorem t29911_ok : checkTreeNode 11 72 8 [2,1,7,0,0,0,0,6,4,5] [] [] t29911 = true := by
  decide +kernel
def t29910 : CertTree := (.dual 30 [(1,p 0x55544f34518828c2),(2,p 0x5513cd2c418820c2),(2,p 0x3cf34b1c318818c2),(1,p 0x1e6962108)] [])
theorem t29910_ok : checkTreeNode 11 72 8 [2,1,0,0,0,0,0,6,4,5] [7] [] t29910 = true := by
  decide +kernel
def t12343 : CertTree := (.branch false t29922 [(2,t29923),(4,t29924),(6,t29925),(7,t29926),(8,t29927)])
theorem t12343_ok : checkTreeNode 11 72 7 [2,1,0,5,0,6,0,0,0,4] [] [] t12343 = true := by
  dsimp only [t12343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29922_ok,t29923_ok,t29924_ok,t29925_ok,t29926_ok,t29927_ok]
  decide +kernel
def t12342 : CertTree := (.branch false t29916 [(2,t29917),(5,t29918),(6,t29919),(7,t29920),(8,t29921)])
theorem t12342_ok : checkTreeNode 11 72 7 [2,1,0,5,6,0,0,0,0,4] [] [] t12342 = true := by
  dsimp only [t12342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29916_ok,t29917_ok,t29918_ok,t29919_ok,t29920_ok,t29921_ok]
  decide +kernel
def t12341 : CertTree := (.dual 10002 [(1429,p 0x5554d13c62902946),(1428,p 0xaa279a294a)] [])
theorem t12341_ok : checkTreeNode 11 72 7 [2,1,6,5,0,0,0,0,0,4] [] [] t12341 = true := by
  decide +kernel
def t12340 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t12340_ok : checkTreeNode 11 72 7 [2,1,0,5,0,0,0,0,0,4] [6] [] t12340 = true := by
  decide +kernel
def t12339 : CertTree := (.branch false t29910 [(2,t29911),(3,t29912),(4,t29913),(5,t29914),(6,t29915)])
theorem t12339_ok : checkTreeNode 11 72 7 [2,1,0,0,0,0,0,6,4,5] [] [] t12339 = true := by
  dsimp only [t12339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29910_ok,t29911_ok,t29912_ok,t29913_ok,t29914_ok,t29915_ok]
  decide +kernel
end Pure11L72
