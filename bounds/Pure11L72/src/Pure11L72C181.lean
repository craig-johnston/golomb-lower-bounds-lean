import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t224028 : CertTree := (.conflictDup 3 7 7 10)
theorem t224028_ok : checkTreeNode 11 72 15 [6,1,0,2,10,3,8,14,5,4] [] [] t224028 = true := by
  decide +kernel
def t224027 : CertTree := (.conflictDup 0 3 4 7)
theorem t224027_ok : checkTreeNode 11 72 15 [6,1,14,2,10,3,8,0,5,4] [] [] t224027 = true := by
  decide +kernel
def t224026 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t224026_ok : checkTreeNode 11 72 15 [6,1,0,2,10,3,8,0,5,4] [14] [] t224026 = true := by
  decide +kernel
def t215688 : CertTree := (.branch false t224026 [(2,t224027),(7,t224028)])
theorem t215688_ok : checkTreeNode 11 72 14 [6,1,0,2,10,3,8,0,5,4] [] [] t215688 = true := by
  dsimp only [t215688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224026_ok,t224027_ok,t224028_ok]
  decide +kernel
def t198889 : CertTree := (.advance 4 6 t215688)
theorem t198889_ok : checkTreeNode 11 72 13 [6,1,0,2,10,3,8,0,5,4] [] [] t198889 = true := by
  dsimp only [t198889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t215688_ok]
  decide +kernel
def t171435 : CertTree := (.advance 3 5 t198889)
theorem t171435_ok : checkTreeNode 11 72 12 [6,1,0,2,10,3,8,0,5,4] [] [] t171435 = true := by
  dsimp only [t171435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t198889_ok]
  decide +kernel
def t135977 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t135977_ok : checkTreeNode 11 72 11 [7,1,0,2,0,3,10,6,5,4] [] [] t135977 = true := by
  decide +kernel
def t135976 : CertTree := (.conflictDup 3 6 7 10)
theorem t135976_ok : checkTreeNode 11 72 11 [7,1,0,2,10,3,0,6,5,4] [] [] t135976 = true := by
  decide +kernel
def t135975 : CertTree := (.conflictDup 1 3 7 9)
theorem t135975_ok : checkTreeNode 11 72 11 [7,1,10,2,0,3,0,6,5,4] [] [] t135975 = true := by
  decide +kernel
def t135974 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135974_ok : checkTreeNode 11 72 11 [7,1,0,2,0,3,0,6,5,4] [10] [] t135974 = true := by
  decide +kernel
def t135973 : CertTree := (.conflictDup 5 7 7 9)
theorem t135973_ok : checkTreeNode 11 72 11 [6,1,0,2,0,3,10,8,5,4] [] [] t135973 = true := by
  decide +kernel
def t135972 : CertTree := (.conflictDup 4 6 7 9)
theorem t135972_ok : checkTreeNode 11 72 11 [6,1,0,2,10,3,0,8,5,4] [] [] t135972 = true := by
  decide +kernel
def t135971 : CertTree := (.conflictDup 0 3 7 10)
theorem t135971_ok : checkTreeNode 11 72 11 [6,1,10,2,0,3,0,8,5,4] [] [] t135971 = true := by
  decide +kernel
def t135970 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t135970_ok : checkTreeNode 11 72 11 [6,1,0,2,0,3,0,8,5,4] [10] [] t135970 = true := by
  decide +kernel
def t135969 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t135969_ok : checkTreeNode 11 72 11 [6,1,0,2,0,3,8,10,5,4] [] [] t135969 = true := by
  decide +kernel
def t135968 : CertTree := (.advance 5 7 t171435)
theorem t135968_ok : checkTreeNode 11 72 11 [6,1,0,2,10,3,8,0,5,4] [] [] t135968 = true := by
  dsimp only [t135968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t171435_ok]
  decide +kernel
def t135967 : CertTree := (.conflictDup 1 3 5 7)
theorem t135967_ok : checkTreeNode 11 72 11 [6,1,10,2,0,3,8,0,5,4] [] [] t135967 = true := by
  decide +kernel
def t135966 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t135966_ok : checkTreeNode 11 72 11 [6,1,0,2,0,3,8,0,5,4] [10] [] t135966 = true := by
  decide +kernel
def t135965 : CertTree := (.conflictDup 3 6 7 9)
theorem t135965_ok : checkTreeNode 11 72 11 [5,1,0,2,10,3,9,8,7,4] [] [] t135965 = true := by
  decide +kernel
def t135964 : CertTree := (.conflictDup 1 3 8 10)
theorem t135964_ok : checkTreeNode 11 72 11 [5,1,10,2,0,3,9,8,7,4] [] [] t135964 = true := by
  decide +kernel
def t135963 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t135963_ok : checkTreeNode 11 72 11 [5,1,0,2,0,3,9,8,7,4] [10] [] t135963 = true := by
  decide +kernel
def t97133 : CertTree := (.branch false t135974 [(2,t135975),(4,t135976),(6,t135977)])
theorem t97133_ok : checkTreeNode 11 72 10 [7,1,0,2,0,3,0,6,5,4] [] [] t97133 = true := by
  dsimp only [t97133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135974_ok,t135975_ok,t135976_ok,t135977_ok]
  decide +kernel
def t97132 : CertTree := (.branch false t135970 [(2,t135971),(4,t135972),(6,t135973)])
theorem t97132_ok : checkTreeNode 11 72 10 [6,1,0,2,0,3,0,8,5,4] [] [] t97132 = true := by
  dsimp only [t97132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135970_ok,t135971_ok,t135972_ok,t135973_ok]
  decide +kernel
def t97131 : CertTree := (.branch false t135966 [(2,t135967),(4,t135968),(7,t135969)])
theorem t97131_ok : checkTreeNode 11 72 10 [6,1,0,2,0,3,8,0,5,4] [] [] t97131 = true := by
  dsimp only [t97131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135966_ok,t135967_ok,t135968_ok,t135969_ok]
  decide +kernel
def t97130 : CertTree := (.dual 13 [(1,p 0x2239482c418820c2),(1,p 0x1e314824418820c2)] [])
theorem t97130_ok : checkTreeNode 11 72 10 [7,1,0,2,0,3,9,5,6,4] [] [] t97130 = true := by
  decide +kernel
def t97129 : CertTree := (.conflictDup 3 5 7 9)
theorem t97129_ok : checkTreeNode 11 72 10 [7,1,0,2,9,3,0,5,6,4] [] [] t97129 = true := by
  decide +kernel
def t97128 : CertTree := (.conflictDup 1 3 8 10)
theorem t97128_ok : checkTreeNode 11 72 10 [7,1,9,2,0,3,0,5,6,4] [] [] t97128 = true := by
  decide +kernel
def t97127 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97127_ok : checkTreeNode 11 72 10 [7,1,0,2,0,3,0,5,6,4] [9] [] t97127 = true := by
  decide +kernel
def t97126 : CertTree := (.conflictDup 5 7 8 10)
theorem t97126_ok : checkTreeNode 11 72 10 [6,1,0,2,0,3,9,5,8,4] [] [] t97126 = true := by
  decide +kernel
def t97125 : CertTree := (.conflictDup 4 6 8 10)
theorem t97125_ok : checkTreeNode 11 72 10 [6,1,0,2,9,3,0,5,8,4] [] [] t97125 = true := by
  decide +kernel
def t97124 : CertTree := (.conflictDup 1 4 8 10)
theorem t97124_ok : checkTreeNode 11 72 10 [6,1,9,2,0,3,0,5,8,4] [] [] t97124 = true := by
  decide +kernel
def t97123 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97123_ok : checkTreeNode 11 72 10 [6,1,0,2,0,3,0,5,8,4] [9] [] t97123 = true := by
  decide +kernel
def t97122 : CertTree := (.branch false t135963 [(2,t135964),(4,t135965)])
theorem t97122_ok : checkTreeNode 11 72 10 [5,1,0,2,0,3,9,8,7,4] [] [] t97122 = true := by
  dsimp only [t97122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t135963_ok,t135964_ok,t135965_ok]
  decide +kernel
def t97121 : CertTree := (.conflictDup 3 5 8 10)
theorem t97121_ok : checkTreeNode 11 72 10 [5,1,0,2,9,3,0,8,7,4] [] [] t97121 = true := by
  decide +kernel
def t97120 : CertTree := (.conflictDup 2 4 8 10)
theorem t97120_ok : checkTreeNode 11 72 10 [5,1,9,2,0,3,0,8,7,4] [] [] t97120 = true := by
  decide +kernel
def t97119 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97119_ok : checkTreeNode 11 72 10 [5,1,0,2,0,3,0,8,7,4] [9] [] t97119 = true := by
  decide +kernel
def t97118 : CertTree := (.conflictDup 5 7 8 10)
theorem t97118_ok : checkTreeNode 11 72 10 [5,1,0,2,0,3,9,7,8,4] [] [] t97118 = true := by
  decide +kernel
def t97117 : CertTree := (.conflictDup 4 6 8 10)
theorem t97117_ok : checkTreeNode 11 72 10 [5,1,0,2,9,3,0,7,8,4] [] [] t97117 = true := by
  decide +kernel
def t97116 : CertTree := (.conflictDup 1 4 8 10)
theorem t97116_ok : checkTreeNode 11 72 10 [5,1,9,2,0,3,0,7,8,4] [] [] t97116 = true := by
  decide +kernel
def t97115 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t97115_ok : checkTreeNode 11 72 10 [5,1,0,2,0,3,0,7,8,4] [9] [] t97115 = true := by
  decide +kernel
def t97114 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t97114_ok : checkTreeNode 11 72 10 [5,1,0,2,0,3,7,9,8,4] [] [] t97114 = true := by
  decide +kernel
def t97113 : CertTree := (.conflictDup 4 6 8 10)
theorem t97113_ok : checkTreeNode 11 72 10 [5,1,0,2,9,3,7,0,8,4] [] [] t97113 = true := by
  decide +kernel
def t97112 : CertTree := (.conflictDup 1 4 8 10)
theorem t97112_ok : checkTreeNode 11 72 10 [5,1,9,2,0,3,7,0,8,4] [] [] t97112 = true := by
  decide +kernel
def t97111 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t97111_ok : checkTreeNode 11 72 10 [5,1,0,2,0,3,7,0,8,4] [9] [] t97111 = true := by
  decide +kernel
def t59428 : CertTree := (.advance 8 10 t97133)
theorem t59428_ok : checkTreeNode 11 72 9 [7,1,0,2,0,3,0,6,5,4] [] [] t59428 = true := by
  dsimp only [t59428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97133_ok]
  decide +kernel
def t59427 : CertTree := (.advance 8 10 t97132)
theorem t59427_ok : checkTreeNode 11 72 9 [6,1,0,2,0,3,0,8,5,4] [] [] t59427 = true := by
  dsimp only [t59427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97132_ok]
  decide +kernel
def t59426 : CertTree := (.advance 8 10 t97131)
theorem t59426_ok : checkTreeNode 11 72 9 [6,1,0,2,0,3,8,0,5,4] [] [] t59426 = true := by
  dsimp only [t59426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97131_ok]
  decide +kernel
def t59425 : CertTree := (.dual 16 [(1,p 0x2aa94730839441c834618830c2),(1,p 0x54f1ce61220c4),(2,p 0x2239ce)] [])
theorem t59425_ok : checkTreeNode 11 72 9 [6,1,0,2,8,3,0,0,5,4] [] [] t59425 = true := by
  decide +kernel
def t59424 : CertTree := (.conflictDup 1 3 8 10)
theorem t59424_ok : checkTreeNode 11 72 9 [6,1,8,2,0,3,0,0,5,4] [] [] t59424 = true := by
  decide +kernel
def t59423 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59423_ok : checkTreeNode 11 72 9 [6,1,0,2,0,3,0,0,5,4] [8] [] t59423 = true := by
  decide +kernel
def t59422 : CertTree := (.branch false t97127 [(2,t97128),(4,t97129),(6,t97130)])
theorem t59422_ok : checkTreeNode 11 72 9 [7,1,0,2,0,3,0,5,6,4] [] [] t59422 = true := by
  dsimp only [t59422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97127_ok,t97128_ok,t97129_ok,t97130_ok]
  decide +kernel
def t59421 : CertTree := (.branch false t97123 [(2,t97124),(4,t97125),(6,t97126)])
theorem t59421_ok : checkTreeNode 11 72 9 [6,1,0,2,0,3,0,5,8,4] [] [] t59421 = true := by
  dsimp only [t59421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97123_ok,t97124_ok,t97125_ok,t97126_ok]
  decide +kernel
def t59420 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t59420_ok : checkTreeNode 11 72 9 [6,1,0,2,0,3,8,5,0,4] [] [] t59420 = true := by
  decide +kernel
def t59419 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59419_ok : checkTreeNode 11 72 9 [6,1,0,2,8,3,0,5,0,4] [] [] t59419 = true := by
  decide +kernel
def t59418 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t59418_ok : checkTreeNode 11 72 9 [6,1,8,2,0,3,0,5,0,4] [] [] t59418 = true := by
  decide +kernel
def t59417 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59417_ok : checkTreeNode 11 72 9 [6,1,0,2,0,3,0,5,0,4] [8] [] t59417 = true := by
  decide +kernel
def t59416 : CertTree := (.branch false t97119 [(2,t97120),(4,t97121),(6,t97122)])
theorem t59416_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,0,8,7,4] [] [] t59416 = true := by
  dsimp only [t59416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97119_ok,t97120_ok,t97121_ok,t97122_ok]
  decide +kernel
def t59415 : CertTree := (.conflictDup 5 7 8 10)
theorem t59415_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,8,0,7,4] [] [] t59415 = true := by
  decide +kernel
def t59414 : CertTree := (.conflictDup 4 6 8 10)
theorem t59414_ok : checkTreeNode 11 72 9 [5,1,0,2,8,3,0,0,7,4] [] [] t59414 = true := by
  decide +kernel
def t59413 : CertTree := (.conflictDup 1 4 8 10)
theorem t59413_ok : checkTreeNode 11 72 9 [5,1,8,2,0,3,0,0,7,4] [] [] t59413 = true := by
  decide +kernel
def t59412 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t59412_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,0,0,7,4] [8] [] t59412 = true := by
  decide +kernel
def t59411 : CertTree := (.branch false t97115 [(2,t97116),(4,t97117),(6,t97118)])
theorem t59411_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,0,7,8,4] [] [] t59411 = true := by
  dsimp only [t59411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97115_ok,t97116_ok,t97117_ok,t97118_ok]
  decide +kernel
def t59410 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t59410_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,8,7,0,4] [] [] t59410 = true := by
  decide +kernel
def t59409 : CertTree := (.dual 10000 [(667,p 0x54a4a0a94730939441c834618830c2),(166,p 0x54a4a0990730839439c834618830c2),(3167,p 0x4a52)] [])
theorem t59409_ok : checkTreeNode 11 72 9 [5,1,0,2,8,3,0,7,0,4] [] [] t59409 = true := by
  decide +kernel
def t59408 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t59408_ok : checkTreeNode 11 72 9 [5,1,8,2,0,3,0,7,0,4] [] [] t59408 = true := by
  decide +kernel
def t59407 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t59407_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,0,7,0,4] [8] [] t59407 = true := by
  decide +kernel
def t59406 : CertTree := (.branch false t97111 [(2,t97112),(4,t97113),(7,t97114)])
theorem t59406_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,7,0,8,4] [] [] t59406 = true := by
  dsimp only [t59406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t97111_ok,t97112_ok,t97113_ok,t97114_ok]
  decide +kernel
def t59405 : CertTree := (.dual 10001 [(213,p 0x54a4a0524e292622414834618828c2),(1064,p 0x54a4a0524e25261e394824418820c2),(212,p 0x1529281a314824418820c2)] [])
theorem t59405_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,7,8,0,4] [] [] t59405 = true := by
  decide +kernel
def t59404 : CertTree := (.conflictDup 3 5 5 7)
theorem t59404_ok : checkTreeNode 11 72 9 [5,1,0,2,8,3,7,0,0,4] [] [] t59404 = true := by
  decide +kernel
def t59403 : CertTree := (.conflictDup 2 4 5 7)
theorem t59403_ok : checkTreeNode 11 72 9 [5,1,8,2,0,3,7,0,0,4] [] [] t59403 = true := by
  decide +kernel
def t59402 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t59402_ok : checkTreeNode 11 72 9 [5,1,0,2,0,3,7,0,0,4] [8] [] t59402 = true := by
  decide +kernel
def t30245 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t30245_ok : checkTreeNode 11 72 8 [0,1,0,2,0,3,7,6,5,4] [] [] t30245 = true := by
  decide +kernel
def t30244 : CertTree := (.conflictDup 3 5 8 10)
theorem t30244_ok : checkTreeNode 11 72 8 [0,1,0,2,7,3,0,6,5,4] [] [] t30244 = true := by
  decide +kernel
def t30243 : CertTree := (.conflictDup 2 4 8 10)
theorem t30243_ok : checkTreeNode 11 72 8 [0,1,7,2,0,3,0,6,5,4] [] [] t30243 = true := by
  decide +kernel
def t30242 : CertTree := (.advance 0 2 t59428)
theorem t30242_ok : checkTreeNode 11 72 8 [7,1,0,2,0,3,0,6,5,4] [] [] t30242 = true := by
  dsimp only [t30242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59428_ok]
  decide +kernel
def t30241 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30241_ok : checkTreeNode 11 72 8 [0,1,0,2,0,3,0,6,5,4] [7] [] t30241 = true := by
  decide +kernel
def t30240 : CertTree := (.branch false t59423 [(2,t59424),(4,t59425),(6,t59426),(7,t59427)])
theorem t30240_ok : checkTreeNode 11 72 8 [6,1,0,2,0,3,0,0,5,4] [] [] t30240 = true := by
  dsimp only [t30240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59423_ok,t59424_ok,t59425_ok,t59426_ok,t59427_ok]
  decide +kernel
def t30239 : CertTree := (.conflictDup 5 7 8 10)
theorem t30239_ok : checkTreeNode 11 72 8 [0,1,0,2,0,3,7,5,6,4] [] [] t30239 = true := by
  decide +kernel
def t30238 : CertTree := (.conflictDup 4 6 8 10)
theorem t30238_ok : checkTreeNode 11 72 8 [0,1,0,2,7,3,0,5,6,4] [] [] t30238 = true := by
  decide +kernel
def t30237 : CertTree := (.conflictDup 1 4 8 10)
theorem t30237_ok : checkTreeNode 11 72 8 [0,1,7,2,0,3,0,5,6,4] [] [] t30237 = true := by
  decide +kernel
def t30236 : CertTree := (.advance 0 2 t59422)
theorem t30236_ok : checkTreeNode 11 72 8 [7,1,0,2,0,3,0,5,6,4] [] [] t30236 = true := by
  dsimp only [t30236, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59422_ok]
  decide +kernel
def t30235 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30235_ok : checkTreeNode 11 72 8 [0,1,0,2,0,3,0,5,6,4] [7] [] t30235 = true := by
  decide +kernel
def t30234 : CertTree := (.branch false t59417 [(2,t59418),(4,t59419),(6,t59420),(8,t59421)])
theorem t30234_ok : checkTreeNode 11 72 8 [6,1,0,2,0,3,0,5,0,4] [] [] t30234 = true := by
  dsimp only [t30234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59417_ok,t59418_ok,t59419_ok,t59420_ok,t59421_ok]
  decide +kernel
def t30233 : CertTree := (.branch false t59412 [(2,t59413),(4,t59414),(6,t59415),(7,t59416)])
theorem t30233_ok : checkTreeNode 11 72 8 [5,1,0,2,0,3,0,0,7,4] [] [] t30233 = true := by
  dsimp only [t30233, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59412_ok,t59413_ok,t59414_ok,t59415_ok,t59416_ok]
  decide +kernel
def t30232 : CertTree := (.branch false t59407 [(2,t59408),(4,t59409),(6,t59410),(8,t59411)])
theorem t30232_ok : checkTreeNode 11 72 8 [5,1,0,2,0,3,0,7,0,4] [] [] t30232 = true := by
  dsimp only [t30232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59407_ok,t59408_ok,t59409_ok,t59410_ok,t59411_ok]
  decide +kernel
def t30231 : CertTree := (.branch false t59402 [(2,t59403),(4,t59404),(7,t59405),(8,t59406)])
theorem t30231_ok : checkTreeNode 11 72 8 [5,1,0,2,0,3,7,0,0,4] [] [] t30231 = true := by
  dsimp only [t30231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t59402_ok,t59403_ok,t59404_ok,t59405_ok,t59406_ok]
  decide +kernel
def t30230 : CertTree := (.dual 9998 [(833,p 0xaaaa92730839441c834618830c2),(834,p 0x9a239ce),(833,p 0x264210),(2500,p 0x4a52)] [])
theorem t30230_ok : checkTreeNode 11 72 8 [5,1,0,2,7,3,0,0,0,4] [] [] t30230 = true := by
  decide +kernel
def t30229 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t30229_ok : checkTreeNode 11 72 8 [5,1,7,2,0,3,0,0,0,4] [] [] t30229 = true := by
  decide +kernel
def t30228 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30228_ok : checkTreeNode 11 72 8 [5,1,0,2,0,3,0,0,0,4] [7] [] t30228 = true := by
  decide +kernel
def t12443 : CertTree := (.branch false t30241 [(0,t30242),(2,t30243),(4,t30244),(6,t30245)])
theorem t12443_ok : checkTreeNode 11 72 7 [0,1,0,2,0,3,0,6,5,4] [] [] t12443 = true := by
  dsimp only [t12443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30241_ok,t30242_ok,t30243_ok,t30244_ok,t30245_ok]
  decide +kernel
def t12442 : CertTree := (.conflictDup 5 7 8 10)
theorem t12442_ok : checkTreeNode 11 72 7 [0,1,0,2,0,3,6,0,5,4] [] [] t12442 = true := by
  decide +kernel
def t12441 : CertTree := (.conflictDup 4 6 8 10)
theorem t12441_ok : checkTreeNode 11 72 7 [0,1,0,2,6,3,0,0,5,4] [] [] t12441 = true := by
  decide +kernel
def t12440 : CertTree := (.conflictDup 1 4 8 10)
theorem t12440_ok : checkTreeNode 11 72 7 [0,1,6,2,0,3,0,0,5,4] [] [] t12440 = true := by
  decide +kernel
def t12439 : CertTree := (.advance 0 2 t30240)
theorem t12439_ok : checkTreeNode 11 72 7 [6,1,0,2,0,3,0,0,5,4] [] [] t12439 = true := by
  dsimp only [t12439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30240_ok]
  decide +kernel
def t12438 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12438_ok : checkTreeNode 11 72 7 [0,1,0,2,0,3,0,0,5,4] [6] [] t12438 = true := by
  decide +kernel
def t12437 : CertTree := (.branch false t30235 [(0,t30236),(2,t30237),(4,t30238),(6,t30239)])
theorem t12437_ok : checkTreeNode 11 72 7 [0,1,0,2,0,3,0,5,6,4] [] [] t12437 = true := by
  dsimp only [t12437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30235_ok,t30236_ok,t30237_ok,t30238_ok,t30239_ok]
  decide +kernel
def t12436 : CertTree := (.dual 9999 [(667,p 0xa94940a49c4a4c3c729058a3109),(666,p 0x54a4a0524e3c72905883109),(1334,p 0x129483),(3333,p 0x3)] [])
theorem t12436_ok : checkTreeNode 11 72 7 [0,1,0,2,0,3,6,5,0,4] [] [] t12436 = true := by
  decide +kernel
def t12435 : CertTree := (.dual 10002 [(370,p 0xa94941524e610728839068c310d),(618,p 0xa94941520e60e728739058a310b),(308,p 0x1525280e7385),(679,p 0x29290e7385),(62,p 0x149485),(1296,p 0x129485)] [])
theorem t12435_ok : checkTreeNode 11 72 7 [0,1,0,2,6,3,0,5,0,4] [] [] t12435 = true := by
  decide +kernel
def t12434 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12434_ok : checkTreeNode 11 72 7 [0,1,6,2,0,3,0,5,0,4] [] [] t12434 = true := by
  decide +kernel
def t12433 : CertTree := (.advance 0 2 t30234)
theorem t12433_ok : checkTreeNode 11 72 7 [6,1,0,2,0,3,0,5,0,4] [] [] t12433 = true := by
  dsimp only [t12433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30234_ok]
  decide +kernel
def t12432 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12432_ok : checkTreeNode 11 72 7 [0,1,0,2,0,3,0,5,0,4] [6] [] t12432 = true := by
  decide +kernel
def t12431 : CertTree := (.branch false t30228 [(2,t30229),(4,t30230),(6,t30231),(7,t30232),(8,t30233)])
theorem t12431_ok : checkTreeNode 11 72 7 [5,1,0,2,0,3,0,0,0,4] [] [] t12431 = true := by
  dsimp only [t12431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30228_ok,t30229_ok,t30230_ok,t30231_ok,t30232_ok,t30233_ok]
  decide +kernel
def t3880 : CertTree := (.branch false t12438 [(0,t12439),(2,t12440),(4,t12441),(6,t12442),(7,t12443)])
theorem t3880_ok : checkTreeNode 11 72 6 [0,1,0,2,0,3,0,0,5,4] [] [] t3880 = true := by
  dsimp only [t3880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12438_ok,t12439_ok,t12440_ok,t12441_ok,t12442_ok,t12443_ok]
  decide +kernel
def t3879 : CertTree := (.branch false t12432 [(0,t12433),(2,t12434),(4,t12435),(6,t12436),(8,t12437)])
theorem t3879_ok : checkTreeNode 11 72 6 [0,1,0,2,0,3,0,5,0,4] [] [] t3879 = true := by
  dsimp only [t3879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12432_ok,t12433_ok,t12434_ok,t12435_ok,t12436_ok,t12437_ok]
  decide +kernel
def t3878 : CertTree := (.dual 9999 [(833,p 0x1554a41c520c3c729068c3109),(278,p 0x1554a41c520c3c72904883109),(1111,p 0x129485)] [])
theorem t3878_ok : checkTreeNode 11 72 6 [0,1,0,2,0,3,5,0,0,4] [] [] t3878 = true := by
  decide +kernel
def t3877 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t3877_ok : checkTreeNode 11 72 6 [0,1,0,2,5,3,0,0,0,4] [] [] t3877 = true := by
  decide +kernel
def t3876 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t3876_ok : checkTreeNode 11 72 6 [0,1,5,2,0,3,0,0,0,4] [] [] t3876 = true := by
  decide +kernel
def t3875 : CertTree := (.advance 0 2 t12431)
theorem t3875_ok : checkTreeNode 11 72 6 [5,1,0,2,0,3,0,0,0,4] [] [] t3875 = true := by
  dsimp only [t3875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12431_ok]
  decide +kernel
def t3874 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t3874_ok : checkTreeNode 11 72 6 [0,1,0,2,0,3,0,0,0,4] [5] [] t3874 = true := by
  decide +kernel
def t881 : CertTree := (.dual 30 [(1,p 0xa94a49555544729068a310b),(2,p 0xa94a4955513c62905883109),(2,p 0xa94a4953cf3452903863107),(1,p 0x1529491e68a5285),(9,p 0x14a503)] [])
theorem t881_ok : checkTreeNode 11 72 5 [0,1,0,2,0,0,0,0,3,0] [4] [] t881 = true := by
  decide +kernel
def t864 : CertTree := (.branch false t3874 [(0,t3875),(2,t3876),(4,t3877),(6,t3878),(7,t3879),(8,t3880)])
theorem t864_ok : checkTreeNode 11 72 5 [0,1,0,2,0,3,0,0,0,4] [] [] t864 = true := by
  dsimp only [t864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3874_ok,t3875_ok,t3876_ok,t3877_ok,t3878_ok,t3879_ok,t3880_ok]
  decide +kernel
end Pure11L72
