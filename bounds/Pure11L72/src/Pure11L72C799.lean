import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t215408 : CertTree := (.conflictDup 0 5 6 10)
theorem t215408_ok : checkTreeNode 11 72 14 [2,1,7,11,12,4,13,6,9,5] [] [] t215408 = true := by
  decide +kernel
def t215407 : CertTree := (.dual 30 [(1,p 0xa94730839439c8),(2,p 0x54839839ca),(2,p 0x1e39cc),(1,p 0x39ce)] [])
theorem t215407_ok : checkTreeNode 11 72 14 [2,1,7,11,12,4,0,6,9,5] [13] [] t215407 = true := by
  decide +kernel
def t215406 : CertTree := (.conflictDup 1 3 8 10)
theorem t215406_ok : checkTreeNode 11 72 14 [2,1,13,8,7,4,6,12,9,5] [] [] t215406 = true := by
  decide +kernel
def t215405 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t215405_ok : checkTreeNode 11 72 14 [2,1,0,8,7,4,6,12,9,5] [13] [] t215405 = true := by
  decide +kernel
def t198028 : CertTree := (.conflictDup 2 4 6 8)
theorem t198028_ok : checkTreeNode 11 72 13 [2,1,7,11,0,4,12,6,9,5] [] [] t198028 = true := by
  decide +kernel
def t198027 : CertTree := (.branch false t215407 [(6,t215408)])
theorem t198027_ok : checkTreeNode 11 72 13 [2,1,7,11,12,4,0,6,9,5] [] [] t198027 = true := by
  dsimp only [t198027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215407_ok,t215408_ok]
  decide +kernel
def t198026 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t198026_ok : checkTreeNode 11 72 13 [2,1,7,11,0,4,0,6,9,5] [12] [] t198026 = true := by
  decide +kernel
def t198025 : CertTree := (.conflictDup 5 7 8 10)
theorem t198025_ok : checkTreeNode 11 72 13 [2,1,7,0,9,4,12,6,11,5] [] [] t198025 = true := by
  decide +kernel
def t198024 : CertTree := (.conflictDup 0 4 7 10)
theorem t198024_ok : checkTreeNode 11 72 13 [2,1,7,12,9,4,0,6,11,5] [] [] t198024 = true := by
  decide +kernel
def t198023 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t198023_ok : checkTreeNode 11 72 13 [2,1,7,0,9,4,0,6,11,5] [12] [] t198023 = true := by
  decide +kernel
def t198022 : CertTree := (.conflictDup 6 8 8 10)
theorem t198022_ok : checkTreeNode 11 72 13 [2,1,7,0,9,4,11,6,12,5] [] [] t198022 = true := by
  decide +kernel
def t198021 : CertTree := (.conflictDup 3 5 5 8)
theorem t198021_ok : checkTreeNode 11 72 13 [2,1,7,12,9,4,11,6,0,5] [] [] t198021 = true := by
  decide +kernel
def t198020 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t198020_ok : checkTreeNode 11 72 13 [2,1,7,0,9,4,11,6,0,5] [12] [] t198020 = true := by
  decide +kernel
def t198019 : CertTree := (.conflictDup 2 4 7 9)
theorem t198019_ok : checkTreeNode 11 72 13 [2,1,7,11,9,4,0,6,12,5] [] [] t198019 = true := by
  decide +kernel
def t198018 : CertTree := (.conflictDup 2 4 6 8)
theorem t198018_ok : checkTreeNode 11 72 13 [2,1,7,11,9,4,12,6,0,5] [] [] t198018 = true := by
  decide +kernel
def t198017 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t198017_ok : checkTreeNode 11 72 13 [2,1,7,11,9,4,0,6,0,5] [12] [] t198017 = true := by
  decide +kernel
def t198016 : CertTree := (.conflictDup 3 6 7 9)
theorem t198016_ok : checkTreeNode 11 72 13 [2,1,0,9,7,4,6,12,8,5] [] [] t198016 = true := by
  decide +kernel
def t198015 : CertTree := (.conflictDup 1 3 8 10)
theorem t198015_ok : checkTreeNode 11 72 13 [2,1,12,9,7,4,6,0,8,5] [] [] t198015 = true := by
  decide +kernel
def t198014 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198014_ok : checkTreeNode 11 72 13 [2,1,0,9,7,4,6,0,8,5] [12] [] t198014 = true := by
  decide +kernel
def t198013 : CertTree := (.conflictDup 4 7 8 10)
theorem t198013_ok : checkTreeNode 11 72 13 [2,1,0,9,7,4,6,8,12,5] [] [] t198013 = true := by
  decide +kernel
def t198012 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t198012_ok : checkTreeNode 11 72 13 [2,1,12,9,7,4,6,8,0,5] [] [] t198012 = true := by
  decide +kernel
def t198011 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t198011_ok : checkTreeNode 11 72 13 [2,1,0,9,7,4,6,8,0,5] [12] [] t198011 = true := by
  decide +kernel
def t198010 : CertTree := (.branch false t215405 [(2,t215406)])
theorem t198010_ok : checkTreeNode 11 72 13 [2,1,0,8,7,4,6,12,9,5] [] [] t198010 = true := by
  dsimp only [t198010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215405_ok,t215406_ok]
  decide +kernel
def t198009 : CertTree := (.conflictDup 0 3 3 5)
theorem t198009_ok : checkTreeNode 11 72 13 [2,1,12,8,7,4,6,0,9,5] [] [] t198009 = true := by
  decide +kernel
def t198008 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198008_ok : checkTreeNode 11 72 13 [2,1,0,8,7,4,6,0,9,5] [12] [] t198008 = true := by
  decide +kernel
def t198007 : CertTree := (.conflictDup 3 6 6 8)
theorem t198007_ok : checkTreeNode 11 72 13 [2,1,0,9,6,4,7,12,8,5] [] [] t198007 = true := by
  decide +kernel
def t198006 : CertTree := (.conflictDup 1 3 8 10)
theorem t198006_ok : checkTreeNode 11 72 13 [2,1,12,9,6,4,7,0,8,5] [] [] t198006 = true := by
  decide +kernel
def t198005 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t198005_ok : checkTreeNode 11 72 13 [2,1,0,9,6,4,7,0,8,5] [12] [] t198005 = true := by
  decide +kernel
def t198004 : CertTree := (.conflictDup 4 7 8 10)
theorem t198004_ok : checkTreeNode 11 72 13 [2,1,0,8,6,4,7,9,12,5] [] [] t198004 = true := by
  decide +kernel
def t198003 : CertTree := (.conflictDup 2 4 5 8)
theorem t198003_ok : checkTreeNode 11 72 13 [2,1,12,8,6,4,7,9,0,5] [] [] t198003 = true := by
  decide +kernel
def t198002 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t198002_ok : checkTreeNode 11 72 13 [2,1,0,8,6,4,7,9,0,5] [12] [] t198002 = true := by
  decide +kernel
def t170142 : CertTree := (.conflictDup 5 7 7 9)
theorem t170142_ok : checkTreeNode 11 72 12 [2,1,7,0,0,4,11,6,9,5] [] [] t170142 = true := by
  decide +kernel
def t170141 : CertTree := (.conflictDup 4 6 7 9)
theorem t170141_ok : checkTreeNode 11 72 12 [2,1,7,0,11,4,0,6,9,5] [] [] t170141 = true := by
  decide +kernel
def t170140 : CertTree := (.branch false t198026 [(4,t198027),(6,t198028)])
theorem t170140_ok : checkTreeNode 11 72 12 [2,1,7,11,0,4,0,6,9,5] [] [] t170140 = true := by
  dsimp only [t170140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198026_ok,t198027_ok,t198028_ok]
  decide +kernel
def t170139 : CertTree := (.dual 30 [(1,p 0x1528e62278c41852082902),(2,p 0x1520e61e68a41842082102),(2,p 0xf1ce61a2908),(1,p 0x1ce7162108)] [])
theorem t170139_ok : checkTreeNode 11 72 12 [2,1,7,0,0,4,0,6,9,5] [11] [] t170139 = true := by
  decide +kernel
def t170138 : CertTree := (.dual 10001 [(1667,p 0x1a48841842082102),(3333,p 0x1a2108)] [])
theorem t170138_ok : checkTreeNode 11 72 12 [2,1,7,0,0,4,9,6,11,5] [] [] t170138 = true := by
  decide +kernel
def t170137 : CertTree := (.conflictDup 4 6 6 8)
theorem t170137_ok : checkTreeNode 11 72 12 [2,1,7,0,11,4,9,6,0,5] [] [] t170137 = true := by
  decide +kernel
def t170136 : CertTree := (.conflictDup 1 4 5 8)
theorem t170136_ok : checkTreeNode 11 72 12 [2,1,7,11,0,4,9,6,0,5] [] [] t170136 = true := by
  decide +kernel
def t170135 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t170135_ok : checkTreeNode 11 72 12 [2,1,7,0,0,4,9,6,0,5] [11] [] t170135 = true := by
  decide +kernel
def t170134 : CertTree := (.branch false t198023 [(3,t198024),(6,t198025)])
theorem t170134_ok : checkTreeNode 11 72 12 [2,1,7,0,9,4,0,6,11,5] [] [] t170134 = true := by
  dsimp only [t170134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198023_ok,t198024_ok,t198025_ok]
  decide +kernel
def t170133 : CertTree := (.branch false t198020 [(3,t198021),(8,t198022)])
theorem t170133_ok : checkTreeNode 11 72 12 [2,1,7,0,9,4,11,6,0,5] [] [] t170133 = true := by
  dsimp only [t170133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198020_ok,t198021_ok,t198022_ok]
  decide +kernel
def t170132 : CertTree := (.branch false t198017 [(6,t198018),(8,t198019)])
theorem t170132_ok : checkTreeNode 11 72 12 [2,1,7,11,9,4,0,6,0,5] [] [] t170132 = true := by
  dsimp only [t170132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198017_ok,t198018_ok,t198019_ok]
  decide +kernel
def t170131 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t170131_ok : checkTreeNode 11 72 12 [2,1,7,0,9,4,0,6,0,5] [11] [] t170131 = true := by
  decide +kernel
def t170130 : CertTree := (.conflictDup 3 5 7 10)
theorem t170130_ok : checkTreeNode 11 72 12 [2,1,0,11,9,4,6,8,7,5] [] [] t170130 = true := by
  decide +kernel
def t170129 : CertTree := (.conflictDup 1 3 8 10)
theorem t170129_ok : checkTreeNode 11 72 12 [2,1,11,0,9,4,6,8,7,5] [] [] t170129 = true := by
  decide +kernel
def t170128 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170128_ok : checkTreeNode 11 72 12 [2,1,0,0,9,4,6,8,7,5] [11] [] t170128 = true := by
  decide +kernel
def t170127 : CertTree := (.conflictDup 3 5 7 10)
theorem t170127_ok : checkTreeNode 11 72 12 [2,1,0,9,11,4,6,8,7,5] [] [] t170127 = true := by
  decide +kernel
def t170126 : CertTree := (.conflictDup 1 3 8 10)
theorem t170126_ok : checkTreeNode 11 72 12 [2,1,11,9,0,4,6,8,7,5] [] [] t170126 = true := by
  decide +kernel
def t170125 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170125_ok : checkTreeNode 11 72 12 [2,1,0,9,0,4,6,8,7,5] [11] [] t170125 = true := by
  decide +kernel
def t170124 : CertTree := (.conflictDup 4 7 7 10)
theorem t170124_ok : checkTreeNode 11 72 12 [2,1,0,8,11,4,6,9,7,5] [] [] t170124 = true := by
  decide +kernel
def t170123 : CertTree := (.conflictDup 1 3 8 10)
theorem t170123_ok : checkTreeNode 11 72 12 [2,1,11,8,0,4,6,9,7,5] [] [] t170123 = true := by
  decide +kernel
def t170122 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170122_ok : checkTreeNode 11 72 12 [2,1,0,8,0,4,6,9,7,5] [11] [] t170122 = true := by
  decide +kernel
def t170121 : CertTree := (.conflictDup 3 5 6 8)
theorem t170121_ok : checkTreeNode 11 72 12 [2,1,0,8,9,4,6,11,7,5] [] [] t170121 = true := by
  decide +kernel
def t170120 : CertTree := (.conflictDup 1 3 8 10)
theorem t170120_ok : checkTreeNode 11 72 12 [2,1,11,8,9,4,6,0,7,5] [] [] t170120 = true := by
  decide +kernel
def t170119 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170119_ok : checkTreeNode 11 72 12 [2,1,0,8,9,4,6,0,7,5] [11] [] t170119 = true := by
  decide +kernel
def t170118 : CertTree := (.conflictDup 4 7 7 10)
theorem t170118_ok : checkTreeNode 11 72 12 [2,1,0,8,11,4,6,7,9,5] [] [] t170118 = true := by
  decide +kernel
def t170117 : CertTree := (.conflictDup 0 3 8 10)
theorem t170117_ok : checkTreeNode 11 72 12 [2,1,11,8,0,4,6,7,9,5] [] [] t170117 = true := by
  decide +kernel
def t170116 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170116_ok : checkTreeNode 11 72 12 [2,1,0,8,0,4,6,7,9,5] [11] [] t170116 = true := by
  decide +kernel
def t170115 : CertTree := (.branch false t198014 [(2,t198015),(7,t198016)])
theorem t170115_ok : checkTreeNode 11 72 12 [2,1,0,9,7,4,6,0,8,5] [] [] t170115 = true := by
  dsimp only [t170115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198014_ok,t198015_ok,t198016_ok]
  decide +kernel
def t170114 : CertTree := (.branch false t198011 [(2,t198012),(8,t198013)])
theorem t170114_ok : checkTreeNode 11 72 12 [2,1,0,9,7,4,6,8,0,5] [] [] t170114 = true := by
  dsimp only [t170114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198011_ok,t198012_ok,t198013_ok]
  decide +kernel
def t170113 : CertTree := (.branch false t198008 [(2,t198009),(7,t198010)])
theorem t170113_ok : checkTreeNode 11 72 12 [2,1,0,8,7,4,6,0,9,5] [] [] t170113 = true := by
  dsimp only [t170113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198008_ok,t198009_ok,t198010_ok]
  decide +kernel
def t170112 : CertTree := (.conflictDup 3 6 7 10)
theorem t170112_ok : checkTreeNode 11 72 12 [2,1,0,7,11,4,6,9,8,5] [] [] t170112 = true := by
  decide +kernel
def t170111 : CertTree := (.conflictDup 1 4 5 8)
theorem t170111_ok : checkTreeNode 11 72 12 [2,1,11,7,0,4,6,9,8,5] [] [] t170111 = true := by
  decide +kernel
def t170110 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t170110_ok : checkTreeNode 11 72 12 [2,1,0,7,0,4,6,9,8,5] [11] [] t170110 = true := by
  decide +kernel
def t170109 : CertTree := (.conflictDup 3 5 8 10)
theorem t170109_ok : checkTreeNode 11 72 12 [2,1,0,7,9,4,6,8,11,5] [] [] t170109 = true := by
  decide +kernel
def t170108 : CertTree := (.conflictDup 0 3 6 8)
theorem t170108_ok : checkTreeNode 11 72 12 [2,1,11,7,9,4,6,8,0,5] [] [] t170108 = true := by
  decide +kernel
def t170107 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170107_ok : checkTreeNode 11 72 12 [2,1,0,7,9,4,6,8,0,5] [11] [] t170107 = true := by
  decide +kernel
def t170106 : CertTree := (.conflictDup 3 7 7 10)
theorem t170106_ok : checkTreeNode 11 72 12 [2,1,0,7,8,4,6,11,9,5] [] [] t170106 = true := by
  decide +kernel
def t170105 : CertTree := (.conflictDup 0 3 8 10)
theorem t170105_ok : checkTreeNode 11 72 12 [2,1,11,7,8,4,6,0,9,5] [] [] t170105 = true := by
  decide +kernel
def t170104 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170104_ok : checkTreeNode 11 72 12 [2,1,0,7,8,4,6,0,9,5] [11] [] t170104 = true := by
  decide +kernel
def t170103 : CertTree := (.conflictDup 3 5 6 8)
theorem t170103_ok : checkTreeNode 11 72 12 [2,1,0,11,6,4,9,8,7,5] [] [] t170103 = true := by
  decide +kernel
def t170102 : CertTree := (.conflictDup 1 3 8 10)
theorem t170102_ok : checkTreeNode 11 72 12 [2,1,11,0,6,4,9,8,7,5] [] [] t170102 = true := by
  decide +kernel
def t170101 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170101_ok : checkTreeNode 11 72 12 [2,1,0,0,6,4,9,8,7,5] [11] [] t170101 = true := by
  decide +kernel
def t170100 : CertTree := (.conflictDup 4 7 7 10)
theorem t170100_ok : checkTreeNode 11 72 12 [2,1,0,8,6,4,11,9,7,5] [] [] t170100 = true := by
  decide +kernel
def t170099 : CertTree := (.conflictDup 1 3 8 10)
theorem t170099_ok : checkTreeNode 11 72 12 [2,1,11,8,6,4,0,9,7,5] [] [] t170099 = true := by
  decide +kernel
def t170098 : CertTree := (.dual 4 [(1,p 0x1e39cc1c318818c2),(1,p 0x3c739818c6)] [])
theorem t170098_ok : checkTreeNode 11 72 12 [2,1,0,8,6,4,0,9,7,5] [11] [] t170098 = true := by
  decide +kernel
def t170097 : CertTree := (.conflictDup 3 6 7 9)
theorem t170097_ok : checkTreeNode 11 72 12 [2,1,0,8,6,4,9,11,7,5] [] [] t170097 = true := by
  decide +kernel
def t170096 : CertTree := (.conflictDup 1 3 8 10)
theorem t170096_ok : checkTreeNode 11 72 12 [2,1,11,8,6,4,9,0,7,5] [] [] t170096 = true := by
  decide +kernel
def t170095 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170095_ok : checkTreeNode 11 72 12 [2,1,0,8,6,4,9,0,7,5] [11] [] t170095 = true := by
  decide +kernel
def t170094 : CertTree := (.conflictDup 3 6 7 10)
theorem t170094_ok : checkTreeNode 11 72 12 [2,1,0,11,6,4,8,7,9,5] [] [] t170094 = true := by
  decide +kernel
def t170093 : CertTree := (.conflictDup 0 3 8 10)
theorem t170093_ok : checkTreeNode 11 72 12 [2,1,11,0,6,4,8,7,9,5] [] [] t170093 = true := by
  decide +kernel
def t170092 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t170092_ok : checkTreeNode 11 72 12 [2,1,0,0,6,4,8,7,9,5] [11] [] t170092 = true := by
  decide +kernel
def t170091 : CertTree := (.conflictDup 6 8 8 10)
theorem t170091_ok : checkTreeNode 11 72 12 [2,1,0,8,6,4,9,7,11,5] [] [] t170091 = true := by
  decide +kernel
def t170090 : CertTree := (.conflictDup 1 4 5 8)
theorem t170090_ok : checkTreeNode 11 72 12 [2,1,11,8,6,4,9,7,0,5] [] [] t170090 = true := by
  decide +kernel
def t170089 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t170089_ok : checkTreeNode 11 72 12 [2,1,0,8,6,4,9,7,0,5] [11] [] t170089 = true := by
  decide +kernel
def t170088 : CertTree := (.branch false t198005 [(2,t198006),(7,t198007)])
theorem t170088_ok : checkTreeNode 11 72 12 [2,1,0,9,6,4,7,0,8,5] [] [] t170088 = true := by
  dsimp only [t170088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198005_ok,t198006_ok,t198007_ok]
  decide +kernel
def t170087 : CertTree := (.branch false t198002 [(2,t198003),(8,t198004)])
theorem t170087_ok : checkTreeNode 11 72 12 [2,1,0,8,6,4,7,9,0,5] [] [] t170087 = true := by
  dsimp only [t170087, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198002_ok,t198003_ok,t198004_ok]
  decide +kernel
def t170086 : CertTree := (.conflictDup 3 7 7 10)
theorem t170086_ok : checkTreeNode 11 72 12 [2,1,0,7,6,4,8,11,9,5] [] [] t170086 = true := by
  decide +kernel
def t170085 : CertTree := (.conflictDup 0 3 8 10)
theorem t170085_ok : checkTreeNode 11 72 12 [2,1,11,7,6,4,8,0,9,5] [] [] t170085 = true := by
  decide +kernel
def t170084 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t170084_ok : checkTreeNode 11 72 12 [2,1,0,7,6,4,8,0,9,5] [11] [] t170084 = true := by
  decide +kernel
def t133749 : CertTree := (.conflictDup 4 6 8 10)
theorem t133749_ok : checkTreeNode 11 72 11 [2,1,0,8,10,4,7,6,9,5] [] [] t133749 = true := by
  decide +kernel
def t133748 : CertTree := (.conflictDup 0 3 6 8)
theorem t133748_ok : checkTreeNode 11 72 11 [2,1,10,8,0,4,7,6,9,5] [] [] t133748 = true := by
  decide +kernel
def t133747 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t133747_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,7,6,9,5] [10] [] t133747 = true := by
  decide +kernel
def t133746 : CertTree := (.conflictDup 5 7 7 9)
theorem t133746_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,10,6,8,5] [] [] t133746 = true := by
  decide +kernel
def t133745 : CertTree := (.conflictDup 0 3 8 10)
theorem t133745_ok : checkTreeNode 11 72 11 [2,1,10,9,7,4,0,6,8,5] [] [] t133745 = true := by
  decide +kernel
def t133744 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t133744_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,0,6,8,5] [10] [] t133744 = true := by
  decide +kernel
def t133743 : CertTree := (.conflictDup 3 5 7 9)
theorem t133743_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,8,6,10,5] [] [] t133743 = true := by
  decide +kernel
def t133742 : CertTree := (.conflictDup 2 4 4 7)
theorem t133742_ok : checkTreeNode 11 72 11 [2,1,10,9,7,4,8,6,0,5] [] [] t133742 = true := by
  decide +kernel
def t133741 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133741_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,8,6,0,5] [10] [] t133741 = true := by
  decide +kernel
def t133740 : CertTree := (.conflictDup 4 7 7 10)
theorem t133740_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,8,6,10,5] [] [] t133740 = true := by
  decide +kernel
def t133739 : CertTree := (.conflictDup 1 4 5 8)
theorem t133739_ok : checkTreeNode 11 72 11 [2,1,10,7,9,4,8,6,0,5] [] [] t133739 = true := by
  decide +kernel
def t133738 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t133738_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,8,6,0,5] [10] [] t133738 = true := by
  decide +kernel
def t133737 : CertTree := (.branch false t170139 [(3,t170140),(4,t170141),(6,t170142)])
theorem t133737_ok : checkTreeNode 11 72 11 [2,1,7,0,0,4,0,6,9,5] [] [] t133737 = true := by
  dsimp only [t133737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170139_ok,t170140_ok,t170141_ok,t170142_ok]
  decide +kernel
def t133736 : CertTree := (.branch false t170135 [(3,t170136),(4,t170137),(8,t170138)])
theorem t133736_ok : checkTreeNode 11 72 11 [2,1,7,0,0,4,9,6,0,5] [] [] t133736 = true := by
  dsimp only [t133736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170135_ok,t170136_ok,t170137_ok,t170138_ok]
  decide +kernel
def t133735 : CertTree := (.branch false t170131 [(3,t170132),(6,t170133),(8,t170134)])
theorem t133735_ok : checkTreeNode 11 72 11 [2,1,7,0,9,4,0,6,0,5] [] [] t133735 = true := by
  dsimp only [t133735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170131_ok,t170132_ok,t170133_ok,t170134_ok]
  decide +kernel
def t133734 : CertTree := (.branch false t170128 [(2,t170129),(3,t170130)])
theorem t133734_ok : checkTreeNode 11 72 11 [2,1,0,0,9,4,6,8,7,5] [] [] t133734 = true := by
  dsimp only [t133734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170128_ok,t170129_ok,t170130_ok]
  decide +kernel
def t133733 : CertTree := (.branch false t170125 [(2,t170126),(4,t170127)])
theorem t133733_ok : checkTreeNode 11 72 11 [2,1,0,9,0,4,6,8,7,5] [] [] t133733 = true := by
  dsimp only [t133733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170125_ok,t170126_ok,t170127_ok]
  decide +kernel
def t133732 : CertTree := (.branch false t170122 [(2,t170123),(4,t170124)])
theorem t133732_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,6,9,7,5] [] [] t133732 = true := by
  dsimp only [t133732, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170122_ok,t170123_ok,t170124_ok]
  decide +kernel
def t133731 : CertTree := (.branch false t170119 [(2,t170120),(7,t170121)])
theorem t133731_ok : checkTreeNode 11 72 11 [2,1,0,8,9,4,6,0,7,5] [] [] t133731 = true := by
  dsimp only [t133731, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170119_ok,t170120_ok,t170121_ok]
  decide +kernel
def t133730 : CertTree := (.branch false t170116 [(2,t170117),(4,t170118)])
theorem t133730_ok : checkTreeNode 11 72 11 [2,1,0,8,0,4,6,7,9,5] [] [] t133730 = true := by
  dsimp only [t133730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170116_ok,t170117_ok,t170118_ok]
  decide +kernel
def t133729 : CertTree := (.advance 4 6 t170115)
theorem t133729_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,6,0,8,5] [] [] t133729 = true := by
  dsimp only [t133729, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170115_ok]
  decide +kernel
def t133728 : CertTree := (.advance 4 6 t170114)
theorem t133728_ok : checkTreeNode 11 72 11 [2,1,0,9,7,4,6,8,0,5] [] [] t133728 = true := by
  dsimp only [t133728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170114_ok]
  decide +kernel
def t133727 : CertTree := (.advance 4 6 t170113)
theorem t133727_ok : checkTreeNode 11 72 11 [2,1,0,8,7,4,6,0,9,5] [] [] t133727 = true := by
  dsimp only [t133727, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170113_ok]
  decide +kernel
def t133726 : CertTree := (.branch false t170110 [(2,t170111),(4,t170112)])
theorem t133726_ok : checkTreeNode 11 72 11 [2,1,0,7,0,4,6,9,8,5] [] [] t133726 = true := by
  dsimp only [t133726, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170110_ok,t170111_ok,t170112_ok]
  decide +kernel
def t133725 : CertTree := (.branch false t170107 [(2,t170108),(8,t170109)])
theorem t133725_ok : checkTreeNode 11 72 11 [2,1,0,7,9,4,6,8,0,5] [] [] t133725 = true := by
  dsimp only [t133725, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170107_ok,t170108_ok,t170109_ok]
  decide +kernel
def t133724 : CertTree := (.branch false t170104 [(2,t170105),(7,t170106)])
theorem t133724_ok : checkTreeNode 11 72 11 [2,1,0,7,8,4,6,0,9,5] [] [] t133724 = true := by
  dsimp only [t133724, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170104_ok,t170105_ok,t170106_ok]
  decide +kernel
def t133723 : CertTree := (.branch false t170101 [(2,t170102),(3,t170103)])
theorem t133723_ok : checkTreeNode 11 72 11 [2,1,0,0,6,4,9,8,7,5] [] [] t133723 = true := by
  dsimp only [t133723, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170101_ok,t170102_ok,t170103_ok]
  decide +kernel
def t133722 : CertTree := (.branch false t170098 [(2,t170099),(6,t170100)])
theorem t133722_ok : checkTreeNode 11 72 11 [2,1,0,8,6,4,0,9,7,5] [] [] t133722 = true := by
  dsimp only [t133722, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170098_ok,t170099_ok,t170100_ok]
  decide +kernel
def t133721 : CertTree := (.branch false t170095 [(2,t170096),(7,t170097)])
theorem t133721_ok : checkTreeNode 11 72 11 [2,1,0,8,6,4,9,0,7,5] [] [] t133721 = true := by
  dsimp only [t133721, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170095_ok,t170096_ok,t170097_ok]
  decide +kernel
def t133720 : CertTree := (.branch false t170092 [(2,t170093),(3,t170094)])
theorem t133720_ok : checkTreeNode 11 72 11 [2,1,0,0,6,4,8,7,9,5] [] [] t133720 = true := by
  dsimp only [t133720, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170092_ok,t170093_ok,t170094_ok]
  decide +kernel
def t133719 : CertTree := (.branch false t170089 [(2,t170090),(8,t170091)])
theorem t133719_ok : checkTreeNode 11 72 11 [2,1,0,8,6,4,9,7,0,5] [] [] t133719 = true := by
  dsimp only [t133719, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170089_ok,t170090_ok,t170091_ok]
  decide +kernel
def t133718 : CertTree := (.advance 5 7 t170088)
theorem t133718_ok : checkTreeNode 11 72 11 [2,1,0,9,6,4,7,0,8,5] [] [] t133718 = true := by
  dsimp only [t133718, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170088_ok]
  decide +kernel
def t133717 : CertTree := (.advance 5 7 t170087)
theorem t133717_ok : checkTreeNode 11 72 11 [2,1,0,8,6,4,7,9,0,5] [] [] t133717 = true := by
  dsimp only [t133717, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170087_ok]
  decide +kernel
def t133716 : CertTree := (.branch false t170084 [(2,t170085),(7,t170086)])
theorem t133716_ok : checkTreeNode 11 72 11 [2,1,0,7,6,4,8,0,9,5] [] [] t133716 = true := by
  dsimp only [t133716, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t170084_ok,t170085_ok,t170086_ok]
  decide +kernel
def t94367 : CertTree := (.conflictDup 5 7 7 9)
theorem t94367_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,9,6,7,5] [] [] t94367 = true := by
  decide +kernel
def t94366 : CertTree := (.conflictDup 4 6 7 9)
theorem t94366_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,0,6,7,5] [] [] t94366 = true := by
  decide +kernel
def t94365 : CertTree := (.conflictDup 0 3 8 10)
theorem t94365_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,0,6,7,5] [] [] t94365 = true := by
  decide +kernel
def t94364 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94364_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,0,6,7,5] [9] [] t94364 = true := by
  decide +kernel
def t94363 : CertTree := (.dual 3 [(1,p 0xd1c318818c2)] [])
theorem t94363_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,7,6,9,5] [] [] t94363 = true := by
  decide +kernel
def t94362 : CertTree := (.conflictDup 3 5 5 8)
theorem t94362_ok : checkTreeNode 11 72 10 [2,1,0,9,8,4,7,6,0,5] [] [] t94362 = true := by
  decide +kernel
def t94361 : CertTree := (.conflictDup 0 3 4 6)
theorem t94361_ok : checkTreeNode 11 72 10 [2,1,9,0,8,4,7,6,0,5] [] [] t94361 = true := by
  decide +kernel
def t94360 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94360_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,7,6,0,5] [9] [] t94360 = true := by
  decide +kernel
def t94359 : CertTree := (.branch false t133747 [(2,t133748),(4,t133749)])
theorem t94359_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,7,6,9,5] [] [] t94359 = true := by
  dsimp only [t94359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133747_ok,t133748_ok,t133749_ok]
  decide +kernel
def t94358 : CertTree := (.conflictDup 4 6 6 8)
theorem t94358_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,7,6,0,5] [] [] t94358 = true := by
  decide +kernel
def t94357 : CertTree := (.conflictDup 2 4 5 8)
theorem t94357_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,7,6,0,5] [] [] t94357 = true := by
  decide +kernel
def t94356 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94356_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,7,6,0,5] [9] [] t94356 = true := by
  decide +kernel
def t94355 : CertTree := (.conflictDup 5 7 8 10)
theorem t94355_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,9,6,8,5] [] [] t94355 = true := by
  decide +kernel
def t94354 : CertTree := (.branch false t133744 [(2,t133745),(6,t133746)])
theorem t94354_ok : checkTreeNode 11 72 10 [2,1,0,9,7,4,0,6,8,5] [] [] t94354 = true := by
  dsimp only [t94354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133744_ok,t133745_ok,t133746_ok]
  decide +kernel
def t94353 : CertTree := (.dual 1 [(1,p 0x739c2108)] [])
theorem t94353_ok : checkTreeNode 11 72 10 [2,1,9,0,7,4,0,6,8,5] [] [] t94353 = true := by
  decide +kernel
def t94352 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94352_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,0,6,8,5] [9] [] t94352 = true := by
  decide +kernel
def t94351 : CertTree := (.conflictDup 6 8 8 10)
theorem t94351_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,8,6,9,5] [] [] t94351 = true := by
  decide +kernel
def t94350 : CertTree := (.branch false t133741 [(2,t133742),(8,t133743)])
theorem t94350_ok : checkTreeNode 11 72 10 [2,1,0,9,7,4,8,6,0,5] [] [] t94350 = true := by
  dsimp only [t94350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133741_ok,t133742_ok,t133743_ok]
  decide +kernel
def t94349 : CertTree := (.conflictDup 0 3 5 7)
theorem t94349_ok : checkTreeNode 11 72 10 [2,1,9,0,7,4,8,6,0,5] [] [] t94349 = true := by
  decide +kernel
def t94348 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94348_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,8,6,0,5] [9] [] t94348 = true := by
  decide +kernel
def t94347 : CertTree := (.conflictDup 3 5 7 9)
theorem t94347_ok : checkTreeNode 11 72 10 [2,1,0,8,7,4,0,6,9,5] [] [] t94347 = true := by
  decide +kernel
def t94346 : CertTree := (.conflictDup 3 5 6 8)
theorem t94346_ok : checkTreeNode 11 72 10 [2,1,0,8,7,4,9,6,0,5] [] [] t94346 = true := by
  decide +kernel
def t94345 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t94345_ok : checkTreeNode 11 72 10 [2,1,9,8,7,4,0,6,0,5] [] [] t94345 = true := by
  decide +kernel
def t94344 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94344_ok : checkTreeNode 11 72 10 [2,1,0,8,7,4,0,6,0,5] [9] [] t94344 = true := by
  decide +kernel
def t94343 : CertTree := (.conflictDup 5 7 8 10)
theorem t94343_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,9,6,8,5] [] [] t94343 = true := by
  decide +kernel
def t94342 : CertTree := (.conflictDup 4 6 8 10)
theorem t94342_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,0,6,8,5] [] [] t94342 = true := by
  decide +kernel
def t94341 : CertTree := (.conflictDup 0 4 7 10)
theorem t94341_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,0,6,8,5] [] [] t94341 = true := by
  decide +kernel
def t94340 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t94340_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,0,6,8,5] [9] [] t94340 = true := by
  decide +kernel
def t94339 : CertTree := (.conflictDup 6 8 8 10)
theorem t94339_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,8,6,9,5] [] [] t94339 = true := by
  decide +kernel
def t94338 : CertTree := (.branch false t133738 [(2,t133739),(8,t133740)])
theorem t94338_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,8,6,0,5] [] [] t94338 = true := by
  dsimp only [t94338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133738_ok,t133739_ok,t133740_ok]
  decide +kernel
def t94337 : CertTree := (.conflictDup 0 3 5 7)
theorem t94337_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,8,6,0,5] [] [] t94337 = true := by
  decide +kernel
def t94336 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94336_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,8,6,0,5] [9] [] t94336 = true := by
  decide +kernel
def t94335 : CertTree := (.conflictDup 3 5 7 9)
theorem t94335_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,6,9,5] [] [] t94335 = true := by
  decide +kernel
def t94334 : CertTree := (.conflictDup 3 5 6 8)
theorem t94334_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,9,6,0,5] [] [] t94334 = true := by
  decide +kernel
def t94333 : CertTree := (.conflictDup 0 3 4 6)
theorem t94333_ok : checkTreeNode 11 72 10 [2,1,9,7,8,4,0,6,0,5] [] [] t94333 = true := by
  decide +kernel
def t94332 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94332_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,0,6,0,5] [9] [] t94332 = true := by
  decide +kernel
def t94331 : CertTree := (.advance 0 3 t133737)
theorem t94331_ok : checkTreeNode 11 72 10 [2,1,7,0,0,4,0,6,9,5] [] [] t94331 = true := by
  dsimp only [t94331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133737_ok]
  decide +kernel
def t94330 : CertTree := (.advance 0 3 t133736)
theorem t94330_ok : checkTreeNode 11 72 10 [2,1,7,0,0,4,9,6,0,5] [] [] t94330 = true := by
  dsimp only [t94330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133736_ok]
  decide +kernel
def t94329 : CertTree := (.advance 0 3 t133735)
theorem t94329_ok : checkTreeNode 11 72 10 [2,1,7,0,9,4,0,6,0,5] [] [] t94329 = true := by
  dsimp only [t94329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133735_ok]
  decide +kernel
def t94328 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t94328_ok : checkTreeNode 11 72 10 [2,1,7,9,0,4,0,6,0,5] [] [] t94328 = true := by
  decide +kernel
def t94327 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t94327_ok : checkTreeNode 11 72 10 [2,1,7,0,0,4,0,6,0,5] [9] [] t94327 = true := by
  decide +kernel
def t94326 : CertTree := (.advance 5 7 t133734)
theorem t94326_ok : checkTreeNode 11 72 10 [2,1,0,0,9,4,6,8,7,5] [] [] t94326 = true := by
  dsimp only [t94326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133734_ok]
  decide +kernel
def t94325 : CertTree := (.advance 5 7 t133733)
theorem t94325_ok : checkTreeNode 11 72 10 [2,1,0,9,0,4,6,8,7,5] [] [] t94325 = true := by
  dsimp only [t94325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133733_ok]
  decide +kernel
def t94324 : CertTree := (.conflictDup 0 3 8 10)
theorem t94324_ok : checkTreeNode 11 72 10 [2,1,9,0,0,4,6,8,7,5] [] [] t94324 = true := by
  decide +kernel
def t94323 : CertTree := (.dual 30 [(1,p 0x44f34518828c2),(2,p 0x3cd2c418820c2),(2,p 0x34b1c318818c2),(1,p 0x162108)] [])
theorem t94323_ok : checkTreeNode 11 72 10 [2,1,0,0,0,4,6,8,7,5] [9] [] t94323 = true := by
  decide +kernel
def t94322 : CertTree := (.advance 5 7 t133732)
theorem t94322_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,6,9,7,5] [] [] t94322 = true := by
  dsimp only [t94322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133732_ok]
  decide +kernel
def t94321 : CertTree := (.advance 5 7 t133731)
theorem t94321_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,6,0,7,5] [] [] t94321 = true := by
  dsimp only [t94321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133731_ok]
  decide +kernel
def t94320 : CertTree := (.conflictDup 0 3 8 10)
theorem t94320_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,6,0,7,5] [] [] t94320 = true := by
  decide +kernel
def t94319 : CertTree := (.dual 7 [(1,p 0x2a520e21061e39482c418820c2)] [])
theorem t94319_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,6,0,7,5] [9] [] t94319 = true := by
  decide +kernel
def t94318 : CertTree := (.dual 10000 [(667,p 0xd1c318818c2),(2666,p 0xb1c318818c2),(2667,p 0x2108)] [])
theorem t94318_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,6,7,9,5] [] [] t94318 = true := by
  decide +kernel
def t94317 : CertTree := (.conflictDup 3 5 5 8)
theorem t94317_ok : checkTreeNode 11 72 10 [2,1,0,9,8,4,6,7,0,5] [] [] t94317 = true := by
  decide +kernel
def t94316 : CertTree := (.conflictDup 1 3 5 7)
theorem t94316_ok : checkTreeNode 11 72 10 [2,1,9,0,8,4,6,7,0,5] [] [] t94316 = true := by
  decide +kernel
def t94315 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94315_ok : checkTreeNode 11 72 10 [2,1,0,0,8,4,6,7,0,5] [9] [] t94315 = true := by
  decide +kernel
def t94314 : CertTree := (.advance 5 7 t133730)
theorem t94314_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,6,7,9,5] [] [] t94314 = true := by
  dsimp only [t94314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133730_ok]
  decide +kernel
def t94313 : CertTree := (.conflictDup 4 6 6 8)
theorem t94313_ok : checkTreeNode 11 72 10 [2,1,0,8,9,4,6,7,0,5] [] [] t94313 = true := by
  decide +kernel
def t94312 : CertTree := (.conflictDup 2 4 5 8)
theorem t94312_ok : checkTreeNode 11 72 10 [2,1,9,8,0,4,6,7,0,5] [] [] t94312 = true := by
  decide +kernel
def t94311 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94311_ok : checkTreeNode 11 72 10 [2,1,0,8,0,4,6,7,0,5] [9] [] t94311 = true := by
  decide +kernel
def t94310 : CertTree := (.conflictDup 4 7 7 9)
theorem t94310_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,6,9,8,5] [] [] t94310 = true := by
  decide +kernel
def t94309 : CertTree := (.advance 5 7 t133729)
theorem t94309_ok : checkTreeNode 11 72 10 [2,1,0,9,7,4,6,0,8,5] [] [] t94309 = true := by
  dsimp only [t94309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133729_ok]
  decide +kernel
def t94308 : CertTree := (.conflictDup 1 3 5 7)
theorem t94308_ok : checkTreeNode 11 72 10 [2,1,9,0,7,4,6,0,8,5] [] [] t94308 = true := by
  decide +kernel
def t94307 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94307_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,6,0,8,5] [9] [] t94307 = true := by
  decide +kernel
def t94306 : CertTree := (.conflictDup 6 8 8 10)
theorem t94306_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,6,8,9,5] [] [] t94306 = true := by
  decide +kernel
def t94305 : CertTree := (.advance 5 7 t133728)
theorem t94305_ok : checkTreeNode 11 72 10 [2,1,0,9,7,4,6,8,0,5] [] [] t94305 = true := by
  dsimp only [t94305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133728_ok]
  decide +kernel
def t94304 : CertTree := (.conflictDup 1 3 5 7)
theorem t94304_ok : checkTreeNode 11 72 10 [2,1,9,0,7,4,6,8,0,5] [] [] t94304 = true := by
  decide +kernel
def t94303 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94303_ok : checkTreeNode 11 72 10 [2,1,0,0,7,4,6,8,0,5] [9] [] t94303 = true := by
  decide +kernel
def t94302 : CertTree := (.advance 5 7 t133727)
theorem t94302_ok : checkTreeNode 11 72 10 [2,1,0,8,7,4,6,0,9,5] [] [] t94302 = true := by
  dsimp only [t94302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133727_ok]
  decide +kernel
def t94301 : CertTree := (.conflictDup 3 5 6 8)
theorem t94301_ok : checkTreeNode 11 72 10 [2,1,0,8,7,4,6,9,0,5] [] [] t94301 = true := by
  decide +kernel
def t94300 : CertTree := (.conflictDup 1 3 5 7)
theorem t94300_ok : checkTreeNode 11 72 10 [2,1,9,8,7,4,6,0,0,5] [] [] t94300 = true := by
  decide +kernel
def t94299 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94299_ok : checkTreeNode 11 72 10 [2,1,0,8,7,4,6,0,0,5] [9] [] t94299 = true := by
  decide +kernel
def t94298 : CertTree := (.advance 5 7 t133726)
theorem t94298_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,6,9,8,5] [] [] t94298 = true := by
  dsimp only [t94298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133726_ok]
  decide +kernel
def t94297 : CertTree := (.conflictDup 4 6 8 10)
theorem t94297_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,6,0,8,5] [] [] t94297 = true := by
  decide +kernel
def t94296 : CertTree := (.conflictDup 1 3 5 7)
theorem t94296_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,6,0,8,5] [] [] t94296 = true := by
  decide +kernel
def t94295 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t94295_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,6,0,8,5] [9] [] t94295 = true := by
  decide +kernel
def t94294 : CertTree := (.conflictDup 6 8 8 10)
theorem t94294_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,6,8,9,5] [] [] t94294 = true := by
  decide +kernel
def t94293 : CertTree := (.advance 5 7 t133725)
theorem t94293_ok : checkTreeNode 11 72 10 [2,1,0,7,9,4,6,8,0,5] [] [] t94293 = true := by
  dsimp only [t94293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133725_ok]
  decide +kernel
def t94292 : CertTree := (.conflictDup 1 3 5 7)
theorem t94292_ok : checkTreeNode 11 72 10 [2,1,9,7,0,4,6,8,0,5] [] [] t94292 = true := by
  decide +kernel
def t94291 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t94291_ok : checkTreeNode 11 72 10 [2,1,0,7,0,4,6,8,0,5] [9] [] t94291 = true := by
  decide +kernel
def t94290 : CertTree := (.advance 5 7 t133724)
theorem t94290_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,6,0,9,5] [] [] t94290 = true := by
  dsimp only [t94290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133724_ok]
  decide +kernel
def t94289 : CertTree := (.conflictDup 3 5 6 8)
theorem t94289_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,6,9,0,5] [] [] t94289 = true := by
  decide +kernel
def t94288 : CertTree := (.conflictDup 1 3 5 7)
theorem t94288_ok : checkTreeNode 11 72 10 [2,1,9,7,8,4,6,0,0,5] [] [] t94288 = true := by
  decide +kernel
def t94287 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94287_ok : checkTreeNode 11 72 10 [2,1,0,7,8,4,6,0,0,5] [9] [] t94287 = true := by
  decide +kernel
def t94286 : CertTree := (.advance 4 6 t133723)
theorem t94286_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,9,8,7,5] [] [] t94286 = true := by
  dsimp only [t94286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133723_ok]
  decide +kernel
def t94285 : CertTree := (.conflictDup 3 5 7 9)
theorem t94285_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,0,8,7,5] [] [] t94285 = true := by
  decide +kernel
def t94284 : CertTree := (.conflictDup 0 3 8 10)
theorem t94284_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,0,8,7,5] [] [] t94284 = true := by
  decide +kernel
def t94283 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94283_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,0,8,7,5] [9] [] t94283 = true := by
  decide +kernel
def t94282 : CertTree := (.advance 4 6 t133722)
theorem t94282_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,9,7,5] [] [] t94282 = true := by
  dsimp only [t94282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133722_ok]
  decide +kernel
def t94281 : CertTree := (.advance 4 6 t133721)
theorem t94281_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,9,0,7,5] [] [] t94281 = true := by
  dsimp only [t94281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133721_ok]
  decide +kernel
def t94280 : CertTree := (.conflictDup 0 3 8 10)
theorem t94280_ok : checkTreeNode 11 72 10 [2,1,9,8,6,4,0,0,7,5] [] [] t94280 = true := by
  decide +kernel
def t94279 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t94279_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,0,7,5] [9] [] t94279 = true := by
  decide +kernel
def t94278 : CertTree := (.conflictDup 5 7 8 10)
theorem t94278_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,9,7,8,5] [] [] t94278 = true := by
  decide +kernel
def t94277 : CertTree := (.conflictDup 3 5 7 9)
theorem t94277_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,0,7,8,5] [] [] t94277 = true := by
  decide +kernel
def t94276 : CertTree := (.conflictDup 1 3 4 6)
theorem t94276_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,0,7,8,5] [] [] t94276 = true := by
  decide +kernel
def t94275 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t94275_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,0,7,8,5] [9] [] t94275 = true := by
  decide +kernel
def t94274 : CertTree := (.advance 4 6 t133720)
theorem t94274_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,8,7,9,5] [] [] t94274 = true := by
  dsimp only [t94274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133720_ok]
  decide +kernel
def t94273 : CertTree := (.conflictDup 3 5 6 8)
theorem t94273_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,8,7,0,5] [] [] t94273 = true := by
  decide +kernel
def t94272 : CertTree := (.conflictDup 0 3 5 7)
theorem t94272_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,8,7,0,5] [] [] t94272 = true := by
  decide +kernel
def t94271 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94271_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,8,7,0,5] [9] [] t94271 = true := by
  decide +kernel
def t94270 : CertTree := (.conflictDup 3 5 8 10)
theorem t94270_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,7,9,5] [] [] t94270 = true := by
  decide +kernel
def t94269 : CertTree := (.advance 4 6 t133719)
theorem t94269_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,9,7,0,5] [] [] t94269 = true := by
  dsimp only [t94269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133719_ok]
  decide +kernel
def t94268 : CertTree := (.conflictDup 1 3 4 6)
theorem t94268_ok : checkTreeNode 11 72 10 [2,1,9,8,6,4,0,7,0,5] [] [] t94268 = true := by
  decide +kernel
def t94267 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94267_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,0,7,0,5] [9] [] t94267 = true := by
  decide +kernel
def t94266 : CertTree := (.conflictDup 4 7 7 9)
theorem t94266_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,7,9,8,5] [] [] t94266 = true := by
  decide +kernel
def t94265 : CertTree := (.advance 4 6 t133718)
theorem t94265_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,7,0,8,5] [] [] t94265 = true := by
  dsimp only [t94265, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133718_ok]
  decide +kernel
def t94264 : CertTree := (.conflictDup 1 3 4 6)
theorem t94264_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,7,0,8,5] [] [] t94264 = true := by
  decide +kernel
def t94263 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t94263_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,7,0,8,5] [9] [] t94263 = true := by
  decide +kernel
def t94262 : CertTree := (.conflictDup 4 7 7 9)
theorem t94262_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,7,8,9,5] [] [] t94262 = true := by
  decide +kernel
def t94261 : CertTree := (.conflictDup 3 5 6 8)
theorem t94261_ok : checkTreeNode 11 72 10 [2,1,0,9,6,4,7,8,0,5] [] [] t94261 = true := by
  decide +kernel
def t94260 : CertTree := (.conflictDup 1 3 4 6)
theorem t94260_ok : checkTreeNode 11 72 10 [2,1,9,0,6,4,7,8,0,5] [] [] t94260 = true := by
  decide +kernel
def t94259 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t94259_ok : checkTreeNode 11 72 10 [2,1,0,0,6,4,7,8,0,5] [9] [] t94259 = true := by
  decide +kernel
def t94258 : CertTree := (.conflictDup 3 5 8 10)
theorem t94258_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,7,0,9,5] [] [] t94258 = true := by
  decide +kernel
def t94257 : CertTree := (.advance 4 6 t133717)
theorem t94257_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,7,9,0,5] [] [] t94257 = true := by
  dsimp only [t94257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133717_ok]
  decide +kernel
def t94256 : CertTree := (.conflictDup 2 4 4 7)
theorem t94256_ok : checkTreeNode 11 72 10 [2,1,9,8,6,4,7,0,0,5] [] [] t94256 = true := by
  decide +kernel
def t94255 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94255_ok : checkTreeNode 11 72 10 [2,1,0,8,6,4,7,0,0,5] [9] [] t94255 = true := by
  decide +kernel
def t94254 : CertTree := (.conflictDup 3 6 7 9)
theorem t94254_ok : checkTreeNode 11 72 10 [2,1,0,7,6,4,0,8,9,5] [] [] t94254 = true := by
  decide +kernel
def t94253 : CertTree := (.conflictDup 3 6 6 8)
theorem t94253_ok : checkTreeNode 11 72 10 [2,1,0,7,6,4,9,8,0,5] [] [] t94253 = true := by
  decide +kernel
def t94252 : CertTree := (.conflictDup 1 3 4 6)
theorem t94252_ok : checkTreeNode 11 72 10 [2,1,9,7,6,4,0,8,0,5] [] [] t94252 = true := by
  decide +kernel
def t94251 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t94251_ok : checkTreeNode 11 72 10 [2,1,0,7,6,4,0,8,0,5] [9] [] t94251 = true := by
  decide +kernel
def t94250 : CertTree := (.advance 4 6 t133716)
theorem t94250_ok : checkTreeNode 11 72 10 [2,1,0,7,6,4,8,0,9,5] [] [] t94250 = true := by
  dsimp only [t94250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133716_ok]
  decide +kernel
def t94249 : CertTree := (.conflictDup 3 6 6 8)
theorem t94249_ok : checkTreeNode 11 72 10 [2,1,0,7,6,4,8,9,0,5] [] [] t94249 = true := by
  decide +kernel
def t94248 : CertTree := (.conflictDup 0 3 5 7)
theorem t94248_ok : checkTreeNode 11 72 10 [2,1,9,7,6,4,8,0,0,5] [] [] t94248 = true := by
  decide +kernel
def t94247 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t94247_ok : checkTreeNode 11 72 10 [2,1,0,7,6,4,8,0,0,5] [9] [] t94247 = true := by
  decide +kernel
def t57351 : CertTree := (.conflictDup 5 7 8 10)
theorem t57351_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,8,6,7,5] [] [] t57351 = true := by
  decide +kernel
def t57350 : CertTree := (.conflictDup 4 6 8 10)
theorem t57350_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,0,6,7,5] [] [] t57350 = true := by
  decide +kernel
def t57349 : CertTree := (.branch false t94364 [(2,t94365),(4,t94366),(6,t94367)])
theorem t57349_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,0,6,7,5] [] [] t57349 = true := by
  dsimp only [t57349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94364_ok,t94365_ok,t94366_ok,t94367_ok]
  decide +kernel
def t57348 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t57348_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,0,6,7,5] [] [] t57348 = true := by
  decide +kernel
def t57347 : CertTree := (.dual 30 [(1,p 0x2a51cc44f34518828c2),(2,p 0x2a41cc3cd2c418820c2),(2,p 0x1e39cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t57347_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,0,6,7,5] [8] [] t57347 = true := by
  decide +kernel
def t57346 : CertTree := (.conflictDup 6 8 8 10)
theorem t57346_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,7,6,8,5] [] [] t57346 = true := by
  decide +kernel
def t57345 : CertTree := (.branch false t94360 [(2,t94361),(3,t94362),(8,t94363)])
theorem t57345_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,7,6,0,5] [] [] t57345 = true := by
  dsimp only [t57345, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94360_ok,t94361_ok,t94362_ok,t94363_ok]
  decide +kernel
def t57344 : CertTree := (.branch false t94356 [(2,t94357),(4,t94358),(8,t94359)])
theorem t57344_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,7,6,0,5] [] [] t57344 = true := by
  dsimp only [t57344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94356_ok,t94357_ok,t94358_ok,t94359_ok]
  decide +kernel
def t57343 : CertTree := (.conflictDup 0 3 5 7)
theorem t57343_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,7,6,0,5] [] [] t57343 = true := by
  decide +kernel
def t57342 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57342_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,7,6,0,5] [8] [] t57342 = true := by
  decide +kernel
def t57341 : CertTree := (.branch false t94352 [(2,t94353),(3,t94354),(6,t94355)])
theorem t57341_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,0,6,8,5] [] [] t57341 = true := by
  dsimp only [t57341, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94352_ok,t94353_ok,t94354_ok,t94355_ok]
  decide +kernel
def t57340 : CertTree := (.branch false t94348 [(2,t94349),(3,t94350),(8,t94351)])
theorem t57340_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,8,6,0,5] [] [] t57340 = true := by
  dsimp only [t57340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94348_ok,t94349_ok,t94350_ok,t94351_ok]
  decide +kernel
def t57339 : CertTree := (.branch false t94344 [(2,t94345),(6,t94346),(8,t94347)])
theorem t57339_ok : checkTreeNode 11 72 9 [2,1,0,8,7,4,0,6,0,5] [] [] t57339 = true := by
  dsimp only [t57339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94344_ok,t94345_ok,t94346_ok,t94347_ok]
  decide +kernel
def t57338 : CertTree := (.conflictDup 0 3 4 6)
theorem t57338_ok : checkTreeNode 11 72 9 [2,1,8,0,7,4,0,6,0,5] [] [] t57338 = true := by
  decide +kernel
def t57337 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57337_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,0,6,0,5] [8] [] t57337 = true := by
  decide +kernel
def t57336 : CertTree := (.branch false t94340 [(2,t94341),(4,t94342),(6,t94343)])
theorem t57336_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,6,8,5] [] [] t57336 = true := by
  dsimp only [t57336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94340_ok,t94341_ok,t94342_ok,t94343_ok]
  decide +kernel
def t57335 : CertTree := (.branch false t94336 [(2,t94337),(4,t94338),(8,t94339)])
theorem t57335_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,8,6,0,5] [] [] t57335 = true := by
  dsimp only [t57335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94336_ok,t94337_ok,t94338_ok,t94339_ok]
  decide +kernel
def t57334 : CertTree := (.branch false t94332 [(2,t94333),(6,t94334),(8,t94335)])
theorem t57334_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,0,6,0,5] [] [] t57334 = true := by
  dsimp only [t57334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94332_ok,t94333_ok,t94334_ok,t94335_ok]
  decide +kernel
def t57333 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t57333_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,0,6,0,5] [] [] t57333 = true := by
  decide +kernel
def t57332 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t57332_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,0,6,0,5] [8] [] t57332 = true := by
  decide +kernel
def t57331 : CertTree := (.branch false t94327 [(3,t94328),(4,t94329),(6,t94330),(8,t94331)])
theorem t57331_ok : checkTreeNode 11 72 9 [2,1,7,0,0,4,0,6,0,5] [] [] t57331 = true := by
  dsimp only [t57331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94327_ok,t94328_ok,t94329_ok,t94330_ok,t94331_ok]
  decide +kernel
def t57330 : CertTree := (.branch false t94323 [(2,t94324),(3,t94325),(4,t94326)])
theorem t57330_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,6,8,7,5] [] [] t57330 = true := by
  dsimp only [t57330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94323_ok,t94324_ok,t94325_ok,t94326_ok]
  decide +kernel
def t57329 : CertTree := (.conflictDup 4 6 8 10)
theorem t57329_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,6,0,7,5] [] [] t57329 = true := by
  decide +kernel
def t57328 : CertTree := (.branch false t94319 [(2,t94320),(4,t94321),(7,t94322)])
theorem t57328_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,6,0,7,5] [] [] t57328 = true := by
  dsimp only [t57328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94319_ok,t94320_ok,t94321_ok,t94322_ok]
  decide +kernel
def t57327 : CertTree := (.dual 10000 [(10000,p 0x2108162108)] [])
theorem t57327_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,6,0,7,5] [] [] t57327 = true := by
  decide +kernel
def t57326 : CertTree := (.dual 30 [(1,p 0x54a41c520c44f34518828c2),(2,p 0x54a41c420c3cd2c418820c2),(2,p 0x521034b1c318818c2),(1,p 0x162108)] [])
theorem t57326_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,6,0,7,5] [8] [] t57326 = true := by
  decide +kernel
def t57325 : CertTree := (.conflictDup 6 8 8 10)
theorem t57325_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,6,7,8,5] [] [] t57325 = true := by
  decide +kernel
def t57324 : CertTree := (.branch false t94315 [(2,t94316),(3,t94317),(8,t94318)])
theorem t57324_ok : checkTreeNode 11 72 9 [2,1,0,0,8,4,6,7,0,5] [] [] t57324 = true := by
  dsimp only [t57324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94315_ok,t94316_ok,t94317_ok,t94318_ok]
  decide +kernel
def t57323 : CertTree := (.branch false t94311 [(2,t94312),(4,t94313),(8,t94314)])
theorem t57323_ok : checkTreeNode 11 72 9 [2,1,0,8,0,4,6,7,0,5] [] [] t57323 = true := by
  dsimp only [t57323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94311_ok,t94312_ok,t94313_ok,t94314_ok]
  decide +kernel
def t57322 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t57322_ok : checkTreeNode 11 72 9 [2,1,8,0,0,4,6,7,0,5] [] [] t57322 = true := by
  decide +kernel
def t57321 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t57321_ok : checkTreeNode 11 72 9 [2,1,0,0,0,4,6,7,0,5] [8] [] t57321 = true := by
  decide +kernel
def t57320 : CertTree := (.branch false t94307 [(2,t94308),(3,t94309),(7,t94310)])
theorem t57320_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,6,0,8,5] [] [] t57320 = true := by
  dsimp only [t57320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94307_ok,t94308_ok,t94309_ok,t94310_ok]
  decide +kernel
def t57319 : CertTree := (.branch false t94303 [(2,t94304),(3,t94305),(8,t94306)])
theorem t57319_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,6,8,0,5] [] [] t57319 = true := by
  dsimp only [t57319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94303_ok,t94304_ok,t94305_ok,t94306_ok]
  decide +kernel
def t57318 : CertTree := (.branch false t94299 [(2,t94300),(7,t94301),(8,t94302)])
theorem t57318_ok : checkTreeNode 11 72 9 [2,1,0,8,7,4,6,0,0,5] [] [] t57318 = true := by
  dsimp only [t57318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94299_ok,t94300_ok,t94301_ok,t94302_ok]
  decide +kernel
def t57317 : CertTree := (.conflictDup 0 3 4 6)
theorem t57317_ok : checkTreeNode 11 72 9 [2,1,8,0,7,4,6,0,0,5] [] [] t57317 = true := by
  decide +kernel
def t57316 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57316_ok : checkTreeNode 11 72 9 [2,1,0,0,7,4,6,0,0,5] [8] [] t57316 = true := by
  decide +kernel
def t57315 : CertTree := (.branch false t94295 [(2,t94296),(4,t94297),(7,t94298)])
theorem t57315_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,6,0,8,5] [] [] t57315 = true := by
  dsimp only [t57315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94295_ok,t94296_ok,t94297_ok,t94298_ok]
  decide +kernel
def t57314 : CertTree := (.branch false t94291 [(2,t94292),(4,t94293),(8,t94294)])
theorem t57314_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,6,8,0,5] [] [] t57314 = true := by
  dsimp only [t57314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94291_ok,t94292_ok,t94293_ok,t94294_ok]
  decide +kernel
def t57313 : CertTree := (.branch false t94287 [(2,t94288),(7,t94289),(8,t94290)])
theorem t57313_ok : checkTreeNode 11 72 9 [2,1,0,7,8,4,6,0,0,5] [] [] t57313 = true := by
  dsimp only [t57313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94287_ok,t94288_ok,t94289_ok,t94290_ok]
  decide +kernel
def t57312 : CertTree := (.dual 4 [(1,p 0x55121071a2948),(1,p 0x1544841c294a)] [])
theorem t57312_ok : checkTreeNode 11 72 9 [2,1,8,7,0,4,6,0,0,5] [] [] t57312 = true := by
  decide +kernel
def t57311 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t57311_ok : checkTreeNode 11 72 9 [2,1,0,7,0,4,6,0,0,5] [8] [] t57311 = true := by
  decide +kernel
def t57310 : CertTree := (.branch false t94283 [(2,t94284),(3,t94285),(6,t94286)])
theorem t57310_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,8,7,5] [] [] t57310 = true := by
  dsimp only [t57310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94283_ok,t94284_ok,t94285_ok,t94286_ok]
  decide +kernel
def t57309 : CertTree := (.conflictDup 5 7 8 10)
theorem t57309_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,8,0,7,5] [] [] t57309 = true := by
  decide +kernel
def t57308 : CertTree := (.branch false t94279 [(2,t94280),(6,t94281),(7,t94282)])
theorem t57308_ok : checkTreeNode 11 72 9 [2,1,0,8,6,4,0,0,7,5] [] [] t57308 = true := by
  dsimp only [t57308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94279_ok,t94280_ok,t94281_ok,t94282_ok]
  decide +kernel
def t57307 : CertTree := (.dual 2 [(1,p 0x4c739c2108),(1,p 0x739c2108)] [])
theorem t57307_ok : checkTreeNode 11 72 9 [2,1,8,0,6,4,0,0,7,5] [] [] t57307 = true := by
  decide +kernel
def t57306 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t57306_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,0,7,5] [8] [] t57306 = true := by
  decide +kernel
def t57305 : CertTree := (.branch false t94275 [(2,t94276),(3,t94277),(6,t94278)])
theorem t57305_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,7,8,5] [] [] t57305 = true := by
  dsimp only [t57305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94275_ok,t94276_ok,t94277_ok,t94278_ok]
  decide +kernel
def t57304 : CertTree := (.branch false t94271 [(2,t94272),(3,t94273),(8,t94274)])
theorem t57304_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,8,7,0,5] [] [] t57304 = true := by
  dsimp only [t57304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94271_ok,t94272_ok,t94273_ok,t94274_ok]
  decide +kernel
def t57303 : CertTree := (.branch false t94267 [(2,t94268),(6,t94269),(8,t94270)])
theorem t57303_ok : checkTreeNode 11 72 9 [2,1,0,8,6,4,0,7,0,5] [] [] t57303 = true := by
  dsimp only [t57303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94267_ok,t94268_ok,t94269_ok,t94270_ok]
  decide +kernel
def t57302 : CertTree := (.dual 1 [(1,p 0x12948739c2108)] [])
theorem t57302_ok : checkTreeNode 11 72 9 [2,1,8,0,6,4,0,7,0,5] [] [] t57302 = true := by
  decide +kernel
def t57301 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f34518828c2),(2,p 0xa94941520e60e728d2c418820c2),(2,p 0x54a4a078e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t57301_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,0,7,0,5] [8] [] t57301 = true := by
  decide +kernel
def t57300 : CertTree := (.branch false t94263 [(2,t94264),(3,t94265),(7,t94266)])
theorem t57300_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,7,0,8,5] [] [] t57300 = true := by
  dsimp only [t57300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94263_ok,t94264_ok,t94265_ok,t94266_ok]
  decide +kernel
def t57299 : CertTree := (.branch false t94259 [(2,t94260),(3,t94261),(8,t94262)])
theorem t57299_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,7,8,0,5] [] [] t57299 = true := by
  dsimp only [t57299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94259_ok,t94260_ok,t94261_ok,t94262_ok]
  decide +kernel
def t57298 : CertTree := (.branch false t94255 [(2,t94256),(7,t94257),(8,t94258)])
theorem t57298_ok : checkTreeNode 11 72 9 [2,1,0,8,6,4,7,0,0,5] [] [] t57298 = true := by
  dsimp only [t57298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94255_ok,t94256_ok,t94257_ok,t94258_ok]
  decide +kernel
def t57297 : CertTree := (.conflictDup 0 3 5 7)
theorem t57297_ok : checkTreeNode 11 72 9 [2,1,8,0,6,4,7,0,0,5] [] [] t57297 = true := by
  decide +kernel
def t57296 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f34518828c2),(2,p 0x555290710830d2c418820c2),(2,p 0xa94840b1c318818c2),(1,p 0xa4a42108)] [])
theorem t57296_ok : checkTreeNode 11 72 9 [2,1,0,0,6,4,7,0,0,5] [8] [] t57296 = true := by
  decide +kernel
def t57295 : CertTree := (.conflictDup 3 5 8 10)
theorem t57295_ok : checkTreeNode 11 72 9 [2,1,0,7,6,4,0,0,8,5] [] [] t57295 = true := by
  decide +kernel
def t57294 : CertTree := (.branch false t94251 [(2,t94252),(6,t94253),(8,t94254)])
theorem t57294_ok : checkTreeNode 11 72 9 [2,1,0,7,6,4,0,8,0,5] [] [] t57294 = true := by
  dsimp only [t57294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94251_ok,t94252_ok,t94253_ok,t94254_ok]
  decide +kernel
def t57293 : CertTree := (.branch false t94247 [(2,t94248),(7,t94249),(8,t94250)])
theorem t57293_ok : checkTreeNode 11 72 9 [2,1,0,7,6,4,8,0,0,5] [] [] t57293 = true := by
  dsimp only [t57293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t94247_ok,t94248_ok,t94249_ok,t94250_ok]
  decide +kernel
def t57292 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t57292_ok : checkTreeNode 11 72 9 [2,1,8,7,6,4,0,0,0,5] [] [] t57292 = true := by
  decide +kernel
def t57291 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t57291_ok : checkTreeNode 11 72 9 [2,1,0,7,6,4,0,0,0,5] [8] [] t57291 = true := by
  decide +kernel
def t29429 : CertTree := (.branch false t57347 [(2,t57348),(3,t57349),(4,t57350),(6,t57351)])
theorem t29429_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,6,7,5] [] [] t29429 = true := by
  dsimp only [t29429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57347_ok,t57348_ok,t57349_ok,t57350_ok,t57351_ok]
  decide +kernel
def t29428 : CertTree := (.branch false t57342 [(2,t57343),(3,t57344),(4,t57345),(8,t57346)])
theorem t29428_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,7,6,0,5] [] [] t29428 = true := by
  dsimp only [t29428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57342_ok,t57343_ok,t57344_ok,t57345_ok,t57346_ok]
  decide +kernel
def t29427 : CertTree := (.branch false t57337 [(2,t57338),(3,t57339),(6,t57340),(8,t57341)])
theorem t29427_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,0,6,0,5] [] [] t29427 = true := by
  dsimp only [t29427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57337_ok,t57338_ok,t57339_ok,t57340_ok,t57341_ok]
  decide +kernel
def t29426 : CertTree := (.branch false t57332 [(2,t57333),(4,t57334),(6,t57335),(8,t57336)])
theorem t29426_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,0,6,0,5] [] [] t29426 = true := by
  dsimp only [t29426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57332_ok,t57333_ok,t57334_ok,t57335_ok,t57336_ok]
  decide +kernel
def t29425 : CertTree := (.advance 1 3 t57331)
theorem t29425_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,0,6,0,5] [] [] t29425 = true := by
  dsimp only [t29425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57331_ok]
  decide +kernel
def t29424 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t29424_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,0,6,0,5] [7] [] t29424 = true := by
  decide +kernel
def t29423 : CertTree := (.branch false t57326 [(2,t57327),(3,t57328),(4,t57329),(7,t57330)])
theorem t29423_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,6,0,7,5] [] [] t29423 = true := by
  dsimp only [t29423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57326_ok,t57327_ok,t57328_ok,t57329_ok,t57330_ok]
  decide +kernel
def t29422 : CertTree := (.branch false t57321 [(2,t57322),(3,t57323),(4,t57324),(8,t57325)])
theorem t29422_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,6,7,0,5] [] [] t29422 = true := by
  dsimp only [t29422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57321_ok,t57322_ok,t57323_ok,t57324_ok,t57325_ok]
  decide +kernel
def t29421 : CertTree := (.branch false t57316 [(2,t57317),(3,t57318),(7,t57319),(8,t57320)])
theorem t29421_ok : checkTreeNode 11 72 8 [2,1,0,0,7,4,6,0,0,5] [] [] t29421 = true := by
  dsimp only [t29421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57316_ok,t57317_ok,t57318_ok,t57319_ok,t57320_ok]
  decide +kernel
def t29420 : CertTree := (.branch false t57311 [(2,t57312),(4,t57313),(7,t57314),(8,t57315)])
theorem t29420_ok : checkTreeNode 11 72 8 [2,1,0,7,0,4,6,0,0,5] [] [] t29420 = true := by
  dsimp only [t29420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57311_ok,t57312_ok,t57313_ok,t57314_ok,t57315_ok]
  decide +kernel
def t29419 : CertTree := (.conflictDup 0 3 5 7)
theorem t29419_ok : checkTreeNode 11 72 8 [2,1,7,0,0,4,6,0,0,5] [] [] t29419 = true := by
  decide +kernel
def t29418 : CertTree := (.dual 30 [(1,p 0x1554a41c520c44f34518828c2),(2,p 0x1554a41c420c3cd2c418820c2),(2,p 0x2a521034b1c318818c2),(1,p 0x2929162108)] [])
theorem t29418_ok : checkTreeNode 11 72 8 [2,1,0,0,0,4,6,0,0,5] [7] [] t29418 = true := by
  decide +kernel
def t29417 : CertTree := (.branch false t57306 [(2,t57307),(3,t57308),(6,t57309),(7,t57310)])
theorem t29417_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,0,0,7,5] [] [] t29417 = true := by
  dsimp only [t29417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57306_ok,t57307_ok,t57308_ok,t57309_ok,t57310_ok]
  decide +kernel
def t29416 : CertTree := (.branch false t57301 [(2,t57302),(3,t57303),(6,t57304),(8,t57305)])
theorem t29416_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,0,7,0,5] [] [] t29416 = true := by
  dsimp only [t29416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57301_ok,t57302_ok,t57303_ok,t57304_ok,t57305_ok]
  decide +kernel
def t29415 : CertTree := (.branch false t57296 [(2,t57297),(3,t57298),(7,t57299),(8,t57300)])
theorem t29415_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,7,0,0,5] [] [] t29415 = true := by
  dsimp only [t29415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57296_ok,t57297_ok,t57298_ok,t57299_ok,t57300_ok]
  decide +kernel
def t29414 : CertTree := (.branch false t57291 [(2,t57292),(6,t57293),(7,t57294),(8,t57295)])
theorem t29414_ok : checkTreeNode 11 72 8 [2,1,0,7,6,4,0,0,0,5] [] [] t29414 = true := by
  dsimp only [t29414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t57291_ok,t57292_ok,t57293_ok,t57294_ok,t57295_ok]
  decide +kernel
def t29413 : CertTree := (.conflictDup 0 3 4 6)
theorem t29413_ok : checkTreeNode 11 72 8 [2,1,7,0,6,4,0,0,0,5] [] [] t29413 = true := by
  decide +kernel
def t29412 : CertTree := (.dual 30 [(1,p 0x1555528e610728f34518828c2),(2,p 0x1555520e60e728d2c418820c2),(2,p 0xaaa78e730b1c318818c2),(1,p 0x14948739c2108)] [])
theorem t29412_ok : checkTreeNode 11 72 8 [2,1,0,0,6,4,0,0,0,5] [7] [] t29412 = true := by
  decide +kernel
def t12212 : CertTree := (.branch false t29424 [(2,t29425),(3,t29426),(4,t29427),(6,t29428),(8,t29429)])
theorem t12212_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,0,6,0,5] [] [] t12212 = true := by
  dsimp only [t12212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29424_ok,t29425_ok,t29426_ok,t29427_ok,t29428_ok,t29429_ok]
  decide +kernel
def t12211 : CertTree := (.branch false t29418 [(2,t29419),(3,t29420),(4,t29421),(7,t29422),(8,t29423)])
theorem t12211_ok : checkTreeNode 11 72 7 [2,1,0,0,0,4,6,0,0,5] [] [] t12211 = true := by
  dsimp only [t12211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29418_ok,t29419_ok,t29420_ok,t29421_ok,t29422_ok,t29423_ok]
  decide +kernel
def t12210 : CertTree := (.branch false t29412 [(2,t29413),(3,t29414),(6,t29415),(7,t29416),(8,t29417)])
theorem t12210_ok : checkTreeNode 11 72 7 [2,1,0,0,6,4,0,0,0,5] [] [] t12210 = true := by
  dsimp only [t12210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29412_ok,t29413_ok,t29414_ok,t29415_ok,t29416_ok,t29417_ok]
  decide +kernel
end Pure11L72
