import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228483 : CertTree := (.conflictDup 0 4 6 10)
theorem t228483_ok : checkTreeNode 11 72 17 [1,2,16,9,5,8,7,11,6,4] [12] [] t228483 = true := by
  decide +kernel
def t228482 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228482_ok : checkTreeNode 11 72 17 [1,2,0,9,5,8,7,11,6,4] [16,12] [] t228482 = true := by
  decide +kernel
def t225866 : CertTree := (.conflictDup 0 5 6 10)
theorem t225866_ok : checkTreeNode 11 72 16 [1,2,15,6,8,5,12,9,7,4] [10] [] t225866 = true := by
  decide +kernel
def t225865 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t225865_ok : checkTreeNode 11 72 16 [1,2,0,6,8,5,12,9,7,4] [15,10] [] t225865 = true := by
  decide +kernel
def t225864 : CertTree := (.branch false t228482 [(2,t228483)])
theorem t225864_ok : checkTreeNode 11 72 16 [1,2,0,9,5,8,7,11,6,4] [12] [] t225864 = true := by
  dsimp only [t225864, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228482_ok,t228483_ok]
  decide +kernel
def t220439 : CertTree := (.branch false t225865 [(2,t225866)])
theorem t220439_ok : checkTreeNode 11 72 15 [1,2,0,6,8,5,12,9,7,4] [10] [] t220439 = true := by
  dsimp only [t220439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225865_ok,t225866_ok]
  decide +kernel
def t220438 : CertTree := (.advance 5 7 t225864)
theorem t220438_ok : checkTreeNode 11 72 15 [1,2,0,9,5,8,7,11,6,4] [12] [] t220438 = true := by
  dsimp only [t220438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225864_ok]
  decide +kernel
def t220437 : CertTree := (.conflictDup 1 5 7 10)
theorem t220437_ok : checkTreeNode 11 72 15 [1,2,9,8,5,0,7,14,6,4] [] [] t220437 = true := by
  decide +kernel
def t220436 : CertTree := (.conflictDup 1 4 4 6)
theorem t220436_ok : checkTreeNode 11 72 15 [1,2,9,8,5,14,7,0,6,4] [] [] t220436 = true := by
  decide +kernel
def t220435 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t220435_ok : checkTreeNode 11 72 15 [1,2,9,8,5,0,7,0,6,4] [14] [] t220435 = true := by
  decide +kernel
def t220434 : CertTree := (.conflictDup 3 6 7 9)
theorem t220434_ok : checkTreeNode 11 72 15 [1,2,0,8,5,7,9,14,6,4] [11] [] t220434 = true := by
  decide +kernel
def t220433 : CertTree := (.conflictDup 1 3 5 7)
theorem t220433_ok : checkTreeNode 11 72 15 [1,2,14,8,5,7,9,0,6,4] [11] [] t220433 = true := by
  decide +kernel
def t220432 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t220432_ok : checkTreeNode 11 72 15 [1,2,0,8,5,7,9,0,6,4] [14,11] [] t220432 = true := by
  decide +kernel
def t220431 : CertTree := (.conflictDup 1 4 6 9)
theorem t220431_ok : checkTreeNode 11 72 15 [1,2,14,7,5,13,8,9,6,4] [11] [] t220431 = true := by
  decide +kernel
def t220430 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220430_ok : checkTreeNode 11 72 15 [1,2,0,7,5,13,8,9,6,4] [14,11] [] t220430 = true := by
  decide +kernel
def t207941 : CertTree := (.advance 3 5 t220439)
theorem t207941_ok : checkTreeNode 11 72 14 [1,2,0,6,8,5,12,9,7,4] [10] [] t207941 = true := by
  dsimp only [t207941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220439_ok]
  decide +kernel
def t207940 : CertTree := (.conflictDup 6 8 8 10)
theorem t207940_ok : checkTreeNode 11 72 14 [1,2,6,12,11,5,10,7,13,4] [] [] t207940 = true := by
  decide +kernel
def t207939 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c),(2,p 0x54a4a0524e),(2,p 0x2a5250),(1,p 0x5252)] [])
theorem t207939_ok : checkTreeNode 11 72 14 [1,2,6,12,11,5,10,7,0,4] [13] [] t207939 = true := by
  decide +kernel
def t207938 : CertTree := (.conflictDup 4 6 7 10)
theorem t207938_ok : checkTreeNode 11 72 14 [1,2,9,0,5,13,7,8,6,4] [] [] t207938 = true := by
  decide +kernel
def t207937 : CertTree := (.conflictDup 3 5 7 10)
theorem t207937_ok : checkTreeNode 11 72 14 [1,2,9,13,5,0,7,8,6,4] [] [] t207937 = true := by
  decide +kernel
def t207936 : CertTree := (.dual 2 [(2,p 0x318c)] [])
theorem t207936_ok : checkTreeNode 11 72 14 [1,2,9,0,5,0,7,8,6,4] [13] [] t207936 = true := by
  decide +kernel
def t207935 : CertTree := (.advance 3 5 t220438)
theorem t207935_ok : checkTreeNode 11 72 14 [1,2,0,9,5,8,7,11,6,4] [12] [] t207935 = true := by
  dsimp only [t207935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220438_ok]
  decide +kernel
def t207934 : CertTree := (.branch false t220435 [(5,t220436),(7,t220437)])
theorem t207934_ok : checkTreeNode 11 72 14 [1,2,9,8,5,0,7,0,6,4] [] [] t207934 = true := by
  dsimp only [t207934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220435_ok,t220436_ok,t220437_ok]
  decide +kernel
def t207933 : CertTree := (.conflictDup 3 6 6 8)
theorem t207933_ok : checkTreeNode 11 72 14 [1,2,0,9,5,7,8,13,6,4] [11] [] t207933 = true := by
  decide +kernel
def t207932 : CertTree := (.conflictDup 1 3 5 7)
theorem t207932_ok : checkTreeNode 11 72 14 [1,2,13,9,5,7,8,0,6,4] [11] [] t207932 = true := by
  decide +kernel
def t207931 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207931_ok : checkTreeNode 11 72 14 [1,2,0,9,5,7,8,0,6,4] [13,11] [] t207931 = true := by
  decide +kernel
def t207930 : CertTree := (.branch false t220432 [(2,t220433),(7,t220434)])
theorem t207930_ok : checkTreeNode 11 72 14 [1,2,0,8,5,7,9,0,6,4] [11] [] t207930 = true := by
  dsimp only [t207930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220432_ok,t220433_ok,t220434_ok]
  decide +kernel
def t207929 : CertTree := (.conflictDup 4 6 7 10)
theorem t207929_ok : checkTreeNode 11 72 14 [1,2,0,7,5,13,9,8,6,4] [11] [] t207929 = true := by
  decide +kernel
def t207928 : CertTree := (.conflictDup 1 5 6 10)
theorem t207928_ok : checkTreeNode 11 72 14 [1,2,13,7,5,0,9,8,6,4] [11] [] t207928 = true := by
  decide +kernel
def t207927 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207927_ok : checkTreeNode 11 72 14 [1,2,0,7,5,0,9,8,6,4] [13,11] [] t207927 = true := by
  decide +kernel
def t207926 : CertTree := (.branch false t220430 [(2,t220431)])
theorem t207926_ok : checkTreeNode 11 72 14 [1,2,0,7,5,13,8,9,6,4] [11] [] t207926 = true := by
  dsimp only [t207926, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220430_ok,t220431_ok]
  decide +kernel
def t207925 : CertTree := (.conflictDup 1 3 7 9)
theorem t207925_ok : checkTreeNode 11 72 14 [1,2,13,7,5,0,8,9,6,4] [11] [] t207925 = true := by
  decide +kernel
def t207924 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t207924_ok : checkTreeNode 11 72 14 [1,2,0,7,5,0,8,9,6,4] [13,11] [] t207924 = true := by
  decide +kernel
def t207923 : CertTree := (.conflictDup 3 6 6 8)
theorem t207923_ok : checkTreeNode 11 72 14 [1,2,0,7,5,9,8,13,6,4] [11] [] t207923 = true := by
  decide +kernel
def t207922 : CertTree := (.conflictDup 1 4 4 7)
theorem t207922_ok : checkTreeNode 11 72 14 [1,2,13,7,5,9,8,0,6,4] [11] [] t207922 = true := by
  decide +kernel
def t207921 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t207921_ok : checkTreeNode 11 72 14 [1,2,0,7,5,9,8,0,6,4] [13,11] [] t207921 = true := by
  decide +kernel
def t184156 : CertTree := (.conflictDup 0 4 7 10)
theorem t184156_ok : checkTreeNode 11 72 13 [1,2,12,6,9,5,8,10,7,4] [] [] t184156 = true := by
  decide +kernel
def t184155 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t184155_ok : checkTreeNode 11 72 13 [1,2,0,6,9,5,8,10,7,4] [12] [] t184155 = true := by
  decide +kernel
def t184154 : CertTree := (.advance 4 6 t207941)
theorem t184154_ok : checkTreeNode 11 72 13 [1,2,0,6,8,5,12,9,7,4] [10] [] t184154 = true := by
  dsimp only [t184154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207941_ok]
  decide +kernel
def t184153 : CertTree := (.conflictDup 1 4 7 10)
theorem t184153_ok : checkTreeNode 11 72 13 [1,2,12,6,8,5,0,9,7,4] [10] [] t184153 = true := by
  decide +kernel
def t184152 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t184152_ok : checkTreeNode 11 72 13 [1,2,0,6,8,5,0,9,7,4] [12,10] [] t184152 = true := by
  decide +kernel
def t184151 : CertTree := (.conflictDup 4 6 7 9)
theorem t184151_ok : checkTreeNode 11 72 13 [1,2,6,0,12,5,11,7,10,4] [] [] t184151 = true := by
  decide +kernel
def t184150 : CertTree := (.conflictDup 0 4 7 10)
theorem t184150_ok : checkTreeNode 11 72 13 [1,2,6,12,0,5,11,7,10,4] [] [] t184150 = true := by
  decide +kernel
def t184149 : CertTree := (.dual 1 [] [])
theorem t184149_ok : checkTreeNode 11 72 13 [1,2,6,0,0,5,11,7,10,4] [12] [] t184149 = true := by
  decide +kernel
def t184148 : CertTree := (.conflictDup 5 7 7 9)
theorem t184148_ok : checkTreeNode 11 72 13 [1,2,6,0,11,5,12,7,10,4] [] [] t184148 = true := by
  decide +kernel
def t184147 : CertTree := (.conflictDup 0 4 7 10)
theorem t184147_ok : checkTreeNode 11 72 13 [1,2,6,12,11,5,0,7,10,4] [] [] t184147 = true := by
  decide +kernel
def t184146 : CertTree := (.dual 1 [(1,p 0x39ce)] [])
theorem t184146_ok : checkTreeNode 11 72 13 [1,2,6,0,11,5,0,7,10,4] [12] [] t184146 = true := by
  decide +kernel
def t184145 : CertTree := (.conflictDup 4 6 8 10)
theorem t184145_ok : checkTreeNode 11 72 13 [1,2,6,0,11,5,10,7,12,4] [] [] t184145 = true := by
  decide +kernel
def t184144 : CertTree := (.branch false t207939 [(8,t207940)])
theorem t184144_ok : checkTreeNode 11 72 13 [1,2,6,12,11,5,10,7,0,4] [] [] t184144 = true := by
  dsimp only [t184144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207939_ok,t207940_ok]
  decide +kernel
def t184143 : CertTree := (.dual 1 [] [])
theorem t184143_ok : checkTreeNode 11 72 13 [1,2,6,0,11,5,10,7,0,4] [12] [] t184143 = true := by
  decide +kernel
def t184142 : CertTree := (.conflictDup 5 7 8 10)
theorem t184142_ok : checkTreeNode 11 72 13 [1,2,6,0,10,5,11,7,12,4] [] [] t184142 = true := by
  decide +kernel
def t184141 : CertTree := (.conflictDup 2 4 6 8)
theorem t184141_ok : checkTreeNode 11 72 13 [1,2,6,12,10,5,11,7,0,4] [] [] t184141 = true := by
  decide +kernel
def t184140 : CertTree := (.dual 1 [] [])
theorem t184140_ok : checkTreeNode 11 72 13 [1,2,6,0,10,5,11,7,0,4] [12] [] t184140 = true := by
  decide +kernel
def t184139 : CertTree := (.conflictDup 1 4 7 9)
theorem t184139_ok : checkTreeNode 11 72 13 [1,2,6,11,10,5,0,7,12,4] [] [] t184139 = true := by
  decide +kernel
def t184138 : CertTree := (.conflictDup 1 4 6 8)
theorem t184138_ok : checkTreeNode 11 72 13 [1,2,6,11,10,5,12,7,0,4] [] [] t184138 = true := by
  decide +kernel
def t184137 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t184137_ok : checkTreeNode 11 72 13 [1,2,6,11,10,5,0,7,0,4] [12] [] t184137 = true := by
  decide +kernel
def t184136 : CertTree := (.branch false t207936 [(3,t207937),(5,t207938)])
theorem t184136_ok : checkTreeNode 11 72 13 [1,2,9,0,5,0,7,8,6,4] [] [] t184136 = true := by
  dsimp only [t184136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207936_ok,t207937_ok,t207938_ok]
  decide +kernel
def t184135 : CertTree := (.conflictDup 2 4 7 10)
theorem t184135_ok : checkTreeNode 11 72 13 [1,2,12,9,5,8,7,11,6,4] [] [] t184135 = true := by
  decide +kernel
def t184134 : CertTree := (.advance 4 6 t207935)
theorem t184134_ok : checkTreeNode 11 72 13 [1,2,0,9,5,8,7,11,6,4] [12] [] t184134 = true := by
  dsimp only [t184134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207935_ok]
  decide +kernel
def t184133 : CertTree := (.conflictDup 3 6 7 10)
theorem t184133_ok : checkTreeNode 11 72 13 [1,2,0,9,5,8,7,12,6,4] [11] [] t184133 = true := by
  decide +kernel
def t184132 : CertTree := (.conflictDup 0 3 5 7)
theorem t184132_ok : checkTreeNode 11 72 13 [1,2,12,9,5,8,7,0,6,4] [11] [] t184132 = true := by
  decide +kernel
def t184131 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184131_ok : checkTreeNode 11 72 13 [1,2,0,9,5,8,7,0,6,4] [12,11] [] t184131 = true := by
  decide +kernel
def t184130 : CertTree := (.conflictDup 5 7 7 10)
theorem t184130_ok : checkTreeNode 11 72 13 [1,2,0,8,5,12,7,9,6,4] [11] [] t184130 = true := by
  decide +kernel
def t184129 : CertTree := (.conflictDup 0 3 7 9)
theorem t184129_ok : checkTreeNode 11 72 13 [1,2,12,8,5,0,7,9,6,4] [11] [] t184129 = true := by
  decide +kernel
def t184128 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t184128_ok : checkTreeNode 11 72 13 [1,2,0,8,5,0,7,9,6,4] [12,11] [] t184128 = true := by
  decide +kernel
def t184127 : CertTree := (.conflictDup 3 6 7 10)
theorem t184127_ok : checkTreeNode 11 72 13 [1,2,0,8,5,9,7,12,6,4] [11] [] t184127 = true := by
  decide +kernel
def t184126 : CertTree := (.conflictDup 1 3 4 6)
theorem t184126_ok : checkTreeNode 11 72 13 [1,2,12,8,5,9,7,0,6,4] [11] [] t184126 = true := by
  decide +kernel
def t184125 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t184125_ok : checkTreeNode 11 72 13 [1,2,0,8,5,9,7,0,6,4] [12,11] [] t184125 = true := by
  decide +kernel
def t184124 : CertTree := (.advance 3 5 t207934)
theorem t184124_ok : checkTreeNode 11 72 13 [1,2,9,8,5,0,7,0,6,4] [] [] t184124 = true := by
  dsimp only [t184124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207934_ok]
  decide +kernel
def t184123 : CertTree := (.branch false t207931 [(2,t207932),(7,t207933)])
theorem t184123_ok : checkTreeNode 11 72 13 [1,2,0,9,5,7,8,0,6,4] [11] [] t184123 = true := by
  dsimp only [t184123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207931_ok,t207932_ok,t207933_ok]
  decide +kernel
def t184122 : CertTree := (.advance 3 5 t207930)
theorem t184122_ok : checkTreeNode 11 72 13 [1,2,0,8,5,7,9,0,6,4] [11] [] t184122 = true := by
  dsimp only [t184122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207930_ok]
  decide +kernel
def t184121 : CertTree := (.branch false t207927 [(2,t207928),(5,t207929)])
theorem t184121_ok : checkTreeNode 11 72 13 [1,2,0,7,5,0,9,8,6,4] [11] [] t184121 = true := by
  dsimp only [t184121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207927_ok,t207928_ok,t207929_ok]
  decide +kernel
def t184120 : CertTree := (.branch false t207924 [(2,t207925),(5,t207926)])
theorem t184120_ok : checkTreeNode 11 72 13 [1,2,0,7,5,0,8,9,6,4] [11] [] t184120 = true := by
  dsimp only [t184120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207924_ok,t207925_ok,t207926_ok]
  decide +kernel
def t184119 : CertTree := (.branch false t207921 [(2,t207922),(7,t207923)])
theorem t184119_ok : checkTreeNode 11 72 13 [1,2,0,7,5,9,8,0,6,4] [11] [] t184119 = true := by
  dsimp only [t184119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207921_ok,t207922_ok,t207923_ok]
  decide +kernel
def t152069 : CertTree := (.branch false t184155 [(2,t184156)])
theorem t152069_ok : checkTreeNode 11 72 12 [1,2,0,6,9,5,8,10,7,4] [] [] t152069 = true := by
  dsimp only [t152069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184155_ok,t184156_ok]
  decide +kernel
def t152068 : CertTree := (.branch false t184152 [(2,t184153),(6,t184154)])
theorem t152068_ok : checkTreeNode 11 72 12 [1,2,0,6,8,5,0,9,7,4] [10] [] t152068 = true := by
  dsimp only [t152068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184152_ok,t184153_ok,t184154_ok]
  decide +kernel
def t152067 : CertTree := (.branch false t184149 [(3,t184150),(4,t184151)])
theorem t152067_ok : checkTreeNode 11 72 12 [1,2,6,0,0,5,11,7,10,4] [] [] t152067 = true := by
  dsimp only [t152067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184149_ok,t184150_ok,t184151_ok]
  decide +kernel
def t152066 : CertTree := (.branch false t184146 [(3,t184147),(6,t184148)])
theorem t152066_ok : checkTreeNode 11 72 12 [1,2,6,0,11,5,0,7,10,4] [] [] t152066 = true := by
  dsimp only [t152066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184146_ok,t184147_ok,t184148_ok]
  decide +kernel
def t152065 : CertTree := (.conflictDup 2 4 7 9)
theorem t152065_ok : checkTreeNode 11 72 12 [1,2,6,11,0,5,0,7,10,4] [] [] t152065 = true := by
  decide +kernel
def t152064 : CertTree := (.dual 3 [(1,p 0x88e730d24420c2104)] [])
theorem t152064_ok : checkTreeNode 11 72 12 [1,2,6,0,0,5,0,7,10,4] [11] [] t152064 = true := by
  decide +kernel
def t152063 : CertTree := (.conflictDup 5 7 8 10)
theorem t152063_ok : checkTreeNode 11 72 12 [1,2,6,0,0,5,10,7,11,4] [] [] t152063 = true := by
  decide +kernel
def t152062 : CertTree := (.branch false t184143 [(3,t184144),(8,t184145)])
theorem t152062_ok : checkTreeNode 11 72 12 [1,2,6,0,11,5,10,7,0,4] [] [] t152062 = true := by
  dsimp only [t152062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184143_ok,t184144_ok,t184145_ok]
  decide +kernel
def t152061 : CertTree := (.conflictDup 2 4 6 8)
theorem t152061_ok : checkTreeNode 11 72 12 [1,2,6,11,0,5,10,7,0,4] [] [] t152061 = true := by
  decide +kernel
def t152060 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t152060_ok : checkTreeNode 11 72 12 [1,2,6,0,0,5,10,7,0,4] [11] [] t152060 = true := by
  decide +kernel
def t152059 : CertTree := (.conflictDup 4 6 8 10)
theorem t152059_ok : checkTreeNode 11 72 12 [1,2,6,0,10,5,0,7,11,4] [] [] t152059 = true := by
  decide +kernel
def t152058 : CertTree := (.branch false t184140 [(3,t184141),(8,t184142)])
theorem t152058_ok : checkTreeNode 11 72 12 [1,2,6,0,10,5,11,7,0,4] [] [] t152058 = true := by
  dsimp only [t152058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184140_ok,t184141_ok,t184142_ok]
  decide +kernel
def t152057 : CertTree := (.branch false t184137 [(6,t184138),(8,t184139)])
theorem t152057_ok : checkTreeNode 11 72 12 [1,2,6,11,10,5,0,7,0,4] [] [] t152057 = true := by
  dsimp only [t152057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184137_ok,t184138_ok,t184139_ok]
  decide +kernel
def t152056 : CertTree := (.dual 10 [(1,p 0x54a4a0990730839468c41852082902),(3,p 0x94a439ce)] [])
theorem t152056_ok : checkTreeNode 11 72 12 [1,2,6,0,10,5,0,7,0,4] [11] [] t152056 = true := by
  decide +kernel
def t152055 : CertTree := (.conflictDup 1 4 7 9)
theorem t152055_ok : checkTreeNode 11 72 12 [1,2,6,10,0,5,0,7,11,4] [] [] t152055 = true := by
  decide +kernel
def t152054 : CertTree := (.conflictDup 1 4 6 8)
theorem t152054_ok : checkTreeNode 11 72 12 [1,2,6,10,0,5,11,7,0,4] [] [] t152054 = true := by
  decide +kernel
def t152053 : CertTree := (.conflictDup 2 4 4 6)
theorem t152053_ok : checkTreeNode 11 72 12 [1,2,6,10,11,5,0,7,0,4] [] [] t152053 = true := by
  decide +kernel
def t152052 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t152052_ok : checkTreeNode 11 72 12 [1,2,6,10,0,5,0,7,0,4] [11] [] t152052 = true := by
  decide +kernel
def t152051 : CertTree := (.conflictDup 3 6 6 10)
theorem t152051_ok : checkTreeNode 11 72 12 [1,2,0,9,5,11,8,7,6,4] [] [] t152051 = true := by
  decide +kernel
def t152050 : CertTree := (.conflictDup 1 3 7 9)
theorem t152050_ok : checkTreeNode 11 72 12 [1,2,11,9,5,0,8,7,6,4] [] [] t152050 = true := by
  decide +kernel
def t152049 : CertTree := (.dual 3 [(1,p 0x1e318a1c318818c2)] [])
theorem t152049_ok : checkTreeNode 11 72 12 [1,2,0,9,5,0,8,7,6,4] [11] [] t152049 = true := by
  decide +kernel
def t152048 : CertTree := (.advance 0 3 t184136)
theorem t152048_ok : checkTreeNode 11 72 12 [1,2,9,0,5,0,7,8,6,4] [] [] t152048 = true := by
  dsimp only [t152048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184136_ok]
  decide +kernel
def t152047 : CertTree := (.branch false t184134 [(2,t184135)])
theorem t152047_ok : checkTreeNode 11 72 12 [1,2,0,9,5,8,7,11,6,4] [] [] t152047 = true := by
  dsimp only [t152047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184134_ok,t184135_ok]
  decide +kernel
def t152046 : CertTree := (.conflictDup 2 4 4 7)
theorem t152046_ok : checkTreeNode 11 72 12 [1,2,11,9,5,8,7,0,6,4] [] [] t152046 = true := by
  decide +kernel
def t152045 : CertTree := (.branch false t184131 [(2,t184132),(7,t184133)])
theorem t152045_ok : checkTreeNode 11 72 12 [1,2,0,9,5,8,7,0,6,4] [11] [] t152045 = true := by
  dsimp only [t152045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184131_ok,t184132_ok,t184133_ok]
  decide +kernel
def t152044 : CertTree := (.conflictDup 4 6 6 8)
theorem t152044_ok : checkTreeNode 11 72 12 [1,2,0,8,5,11,7,9,6,4] [] [] t152044 = true := by
  decide +kernel
def t152043 : CertTree := (.conflictDup 2 4 7 10)
theorem t152043_ok : checkTreeNode 11 72 12 [1,2,11,8,5,0,7,9,6,4] [] [] t152043 = true := by
  decide +kernel
def t152042 : CertTree := (.branch false t184128 [(2,t184129),(5,t184130)])
theorem t152042_ok : checkTreeNode 11 72 12 [1,2,0,8,5,0,7,9,6,4] [11] [] t152042 = true := by
  dsimp only [t152042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184128_ok,t184129_ok,t184130_ok]
  decide +kernel
def t152041 : CertTree := (.conflictDup 4 7 7 10)
theorem t152041_ok : checkTreeNode 11 72 12 [1,2,0,8,5,9,7,11,6,4] [] [] t152041 = true := by
  decide +kernel
def t152040 : CertTree := (.conflictDup 1 4 4 7)
theorem t152040_ok : checkTreeNode 11 72 12 [1,2,11,8,5,9,7,0,6,4] [] [] t152040 = true := by
  decide +kernel
def t152039 : CertTree := (.branch false t184125 [(2,t184126),(7,t184127)])
theorem t152039_ok : checkTreeNode 11 72 12 [1,2,0,8,5,9,7,0,6,4] [11] [] t152039 = true := by
  dsimp only [t152039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184125_ok,t184126_ok,t184127_ok]
  decide +kernel
def t152038 : CertTree := (.advance 0 3 t184124)
theorem t152038_ok : checkTreeNode 11 72 12 [1,2,9,8,5,0,7,0,6,4] [] [] t152038 = true := by
  dsimp only [t152038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184124_ok]
  decide +kernel
def t152037 : CertTree := (.conflictDup 3 6 6 9)
theorem t152037_ok : checkTreeNode 11 72 12 [1,2,0,11,5,7,9,8,6,4] [] [] t152037 = true := by
  decide +kernel
def t152036 : CertTree := (.conflictDup 0 3 7 9)
theorem t152036_ok : checkTreeNode 11 72 12 [1,2,11,0,5,7,9,8,6,4] [] [] t152036 = true := by
  decide +kernel
def t152035 : CertTree := (.dual 3 [(1,p 0xb1c318818c2)] [])
theorem t152035_ok : checkTreeNode 11 72 12 [1,2,0,0,5,7,9,8,6,4] [11] [] t152035 = true := by
  decide +kernel
def t152034 : CertTree := (.conflictDup 3 6 7 10)
theorem t152034_ok : checkTreeNode 11 72 12 [1,2,0,9,5,7,8,11,6,4] [] [] t152034 = true := by
  decide +kernel
def t152033 : CertTree := (.conflictDup 2 4 4 7)
theorem t152033_ok : checkTreeNode 11 72 12 [1,2,11,9,5,7,8,0,6,4] [] [] t152033 = true := by
  decide +kernel
def t152032 : CertTree := (.advance 4 6 t184123)
theorem t152032_ok : checkTreeNode 11 72 12 [1,2,0,9,5,7,8,0,6,4] [11] [] t152032 = true := by
  dsimp only [t152032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184123_ok]
  decide +kernel
def t152031 : CertTree := (.conflictDup 3 6 6 8)
theorem t152031_ok : checkTreeNode 11 72 12 [1,2,0,8,5,7,11,9,6,4] [] [] t152031 = true := by
  decide +kernel
def t152030 : CertTree := (.conflictDup 2 4 7 10)
theorem t152030_ok : checkTreeNode 11 72 12 [1,2,11,8,5,7,0,9,6,4] [] [] t152030 = true := by
  decide +kernel
def t152029 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t152029_ok : checkTreeNode 11 72 12 [1,2,0,8,5,7,0,9,6,4] [11] [] t152029 = true := by
  decide +kernel
def t152028 : CertTree := (.conflictDup 4 7 7 10)
theorem t152028_ok : checkTreeNode 11 72 12 [1,2,0,8,5,7,9,11,6,4] [] [] t152028 = true := by
  decide +kernel
def t152027 : CertTree := (.conflictDup 1 4 4 7)
theorem t152027_ok : checkTreeNode 11 72 12 [1,2,11,8,5,7,9,0,6,4] [] [] t152027 = true := by
  decide +kernel
def t152026 : CertTree := (.advance 4 6 t184122)
theorem t152026_ok : checkTreeNode 11 72 12 [1,2,0,8,5,7,9,0,6,4] [11] [] t152026 = true := by
  dsimp only [t152026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184122_ok]
  decide +kernel
def t152025 : CertTree := (.conflictDup 3 6 6 9)
theorem t152025_ok : checkTreeNode 11 72 12 [1,2,0,7,5,11,9,8,6,4] [] [] t152025 = true := by
  decide +kernel
def t152024 : CertTree := (.conflictDup 2 4 7 10)
theorem t152024_ok : checkTreeNode 11 72 12 [1,2,11,7,5,0,9,8,6,4] [] [] t152024 = true := by
  decide +kernel
def t152023 : CertTree := (.advance 3 5 t184121)
theorem t152023_ok : checkTreeNode 11 72 12 [1,2,0,7,5,0,9,8,6,4] [11] [] t152023 = true := by
  dsimp only [t152023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184121_ok]
  decide +kernel
def t152022 : CertTree := (.conflictDup 5 7 7 10)
theorem t152022_ok : checkTreeNode 11 72 12 [1,2,0,7,5,11,8,9,6,4] [] [] t152022 = true := by
  decide +kernel
def t152021 : CertTree := (.conflictDup 2 5 6 9)
theorem t152021_ok : checkTreeNode 11 72 12 [1,2,11,7,5,0,8,9,6,4] [] [] t152021 = true := by
  decide +kernel
def t152020 : CertTree := (.advance 3 5 t184120)
theorem t152020_ok : checkTreeNode 11 72 12 [1,2,0,7,5,0,8,9,6,4] [11] [] t152020 = true := by
  dsimp only [t152020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184120_ok]
  decide +kernel
def t152019 : CertTree := (.conflictDup 3 6 7 10)
theorem t152019_ok : checkTreeNode 11 72 12 [1,2,0,7,5,9,8,11,6,4] [] [] t152019 = true := by
  decide +kernel
def t152018 : CertTree := (.conflictDup 0 3 4 6)
theorem t152018_ok : checkTreeNode 11 72 12 [1,2,11,7,5,9,8,0,6,4] [] [] t152018 = true := by
  decide +kernel
def t152017 : CertTree := (.advance 3 5 t184119)
theorem t152017_ok : checkTreeNode 11 72 12 [1,2,0,7,5,9,8,0,6,4] [11] [] t152017 = true := by
  dsimp only [t152017, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184119_ok]
  decide +kernel
def t152016 : CertTree := (.conflictDup 5 7 7 10)
theorem t152016_ok : checkTreeNode 11 72 12 [1,2,0,7,5,8,11,9,6,4] [] [] t152016 = true := by
  decide +kernel
def t152015 : CertTree := (.conflictDup 1 3 4 6)
theorem t152015_ok : checkTreeNode 11 72 12 [1,2,11,7,5,8,0,9,6,4] [] [] t152015 = true := by
  decide +kernel
def t152014 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t152014_ok : checkTreeNode 11 72 12 [1,2,0,7,5,8,0,9,6,4] [11] [] t152014 = true := by
  decide +kernel
def t152013 : CertTree := (.conflictDup 5 7 7 9)
theorem t152013_ok : checkTreeNode 11 72 12 [1,2,0,7,5,8,9,11,6,4] [] [] t152013 = true := by
  decide +kernel
def t152012 : CertTree := (.conflictDup 1 3 4 6)
theorem t152012_ok : checkTreeNode 11 72 12 [1,2,11,7,5,8,9,0,6,4] [] [] t152012 = true := by
  decide +kernel
def t152011 : CertTree := (.dual 9 [(1,p 0x54a41c420c2c518828c2),(2,p 0x4210)] [])
theorem t152011_ok : checkTreeNode 11 72 12 [1,2,0,7,5,8,9,0,6,4] [11] [] t152011 = true := by
  decide +kernel
def t113908 : CertTree := (.conflictDup 4 6 7 9)
theorem t113908_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,9,8,7,4] [] [] t113908 = true := by
  decide +kernel
def t113907 : CertTree := (.conflictDup 0 4 7 10)
theorem t113907_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,9,8,7,4] [] [] t113907 = true := by
  decide +kernel
def t113906 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t113906_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,9,8,7,4] [10] [] t113906 = true := by
  decide +kernel
def t113905 : CertTree := (.conflictDup 3 5 7 9)
theorem t113905_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,8,9,7,4] [] [] t113905 = true := by
  decide +kernel
def t113904 : CertTree := (.conflictDup 2 4 7 9)
theorem t113904_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,8,9,7,4] [] [] t113904 = true := by
  decide +kernel
def t113903 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t113903_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,8,9,7,4] [10] [] t113903 = true := by
  decide +kernel
def t113902 : CertTree := (.advance 8 10 t152069)
theorem t113902_ok : checkTreeNode 11 72 11 [1,2,0,6,9,5,8,10,7,4] [] [] t113902 = true := by
  dsimp only [t113902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152069_ok]
  decide +kernel
def t113901 : CertTree := (.conflictDup 0 3 5 7)
theorem t113901_ok : checkTreeNode 11 72 11 [1,2,10,6,9,5,8,0,7,4] [] [] t113901 = true := by
  decide +kernel
def t113900 : CertTree := (.dual 6 [(1,p 0x54941c420c24418820c2)] [])
theorem t113900_ok : checkTreeNode 11 72 11 [1,2,0,6,9,5,8,0,7,4] [10] [] t113900 = true := by
  decide +kernel
def t113899 : CertTree := (.conflictDup 3 6 6 8)
theorem t113899_ok : checkTreeNode 11 72 11 [1,2,0,6,8,5,10,9,7,4] [] [] t113899 = true := by
  decide +kernel
def t113898 : CertTree := (.conflictDup 2 4 7 9)
theorem t113898_ok : checkTreeNode 11 72 11 [1,2,10,6,8,5,0,9,7,4] [] [] t113898 = true := by
  decide +kernel
def t113897 : CertTree := (.advance 8 10 t152068)
theorem t113897_ok : checkTreeNode 11 72 11 [1,2,0,6,8,5,0,9,7,4] [10] [] t113897 = true := by
  dsimp only [t113897, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152068_ok]
  decide +kernel
def t113896 : CertTree := (.conflictDup 4 6 7 9)
theorem t113896_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,9,7,8,4] [] [] t113896 = true := by
  decide +kernel
def t113895 : CertTree := (.conflictDup 1 3 8 10)
theorem t113895_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,9,7,8,4] [] [] t113895 = true := by
  decide +kernel
def t113894 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t113894_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,9,7,8,4] [10] [] t113894 = true := by
  decide +kernel
def t113893 : CertTree := (.conflictDup 3 6 7 10)
theorem t113893_ok : checkTreeNode 11 72 11 [1,2,0,6,10,5,7,8,9,4] [] [] t113893 = true := by
  decide +kernel
def t113892 : CertTree := (.conflictDup 0 3 8 10)
theorem t113892_ok : checkTreeNode 11 72 11 [1,2,10,6,0,5,7,8,9,4] [] [] t113892 = true := by
  decide +kernel
def t113891 : CertTree := (.dual 6 [(1,p 0x1e314824418820c2)] [])
theorem t113891_ok : checkTreeNode 11 72 11 [1,2,0,6,0,5,7,8,9,4] [10] [] t113891 = true := by
  decide +kernel
def t113890 : CertTree := (.conflictDup 3 5 8 10)
theorem t113890_ok : checkTreeNode 11 72 11 [1,2,0,6,8,5,7,9,10,4] [] [] t113890 = true := by
  decide +kernel
def t113889 : CertTree := (.conflictDup 2 4 6 8)
theorem t113889_ok : checkTreeNode 11 72 11 [1,2,10,6,8,5,7,9,0,4] [] [] t113889 = true := by
  decide +kernel
def t113888 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113888_ok : checkTreeNode 11 72 11 [1,2,0,6,8,5,7,9,0,4] [10] [] t113888 = true := by
  decide +kernel
def t113887 : CertTree := (.conflictDup 5 7 8 10)
theorem t113887_ok : checkTreeNode 11 72 11 [1,2,0,6,7,5,9,8,10,4] [] [] t113887 = true := by
  decide +kernel
def t113886 : CertTree := (.conflictDup 1 3 4 6)
theorem t113886_ok : checkTreeNode 11 72 11 [1,2,10,6,7,5,9,8,0,4] [] [] t113886 = true := by
  decide +kernel
def t113885 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t113885_ok : checkTreeNode 11 72 11 [1,2,0,6,7,5,9,8,0,4] [10] [] t113885 = true := by
  decide +kernel
def t113884 : CertTree := (.branch false t152064 [(3,t152065),(4,t152066),(6,t152067)])
theorem t113884_ok : checkTreeNode 11 72 11 [1,2,6,0,0,5,0,7,10,4] [] [] t113884 = true := by
  dsimp only [t113884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152064_ok,t152065_ok,t152066_ok,t152067_ok]
  decide +kernel
def t113883 : CertTree := (.branch false t152060 [(3,t152061),(4,t152062),(8,t152063)])
theorem t113883_ok : checkTreeNode 11 72 11 [1,2,6,0,0,5,10,7,0,4] [] [] t113883 = true := by
  dsimp only [t113883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152060_ok,t152061_ok,t152062_ok,t152063_ok]
  decide +kernel
def t113882 : CertTree := (.branch false t152056 [(3,t152057),(6,t152058),(8,t152059)])
theorem t113882_ok : checkTreeNode 11 72 11 [1,2,6,0,10,5,0,7,0,4] [] [] t113882 = true := by
  dsimp only [t113882, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152056_ok,t152057_ok,t152058_ok,t152059_ok]
  decide +kernel
def t113881 : CertTree := (.branch false t152052 [(4,t152053),(6,t152054),(8,t152055)])
theorem t113881_ok : checkTreeNode 11 72 11 [1,2,6,10,0,5,0,7,0,4] [] [] t113881 = true := by
  dsimp only [t113881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152052_ok,t152053_ok,t152054_ok,t152055_ok]
  decide +kernel
def t113880 : CertTree := (.dual 16 [(1,p 0xa94941324e61e68c41862082102),(1,p 0x54a4a0890730f24420c2104),(1,p 0x54a4a078e730d24420c2104),(1,p 0x52523c7398314a)] [])
theorem t113880_ok : checkTreeNode 11 72 11 [1,2,6,0,0,5,0,7,0,4] [10] [] t113880 = true := by
  decide +kernel
def t113879 : CertTree := (.branch false t152049 [(2,t152050),(5,t152051)])
theorem t113879_ok : checkTreeNode 11 72 11 [1,2,0,9,5,0,8,7,6,4] [] [] t113879 = true := by
  dsimp only [t113879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152049_ok,t152050_ok,t152051_ok]
  decide +kernel
def t113878 : CertTree := (.advance 1 3 t152048)
theorem t113878_ok : checkTreeNode 11 72 11 [1,2,9,0,5,0,7,8,6,4] [] [] t113878 = true := by
  dsimp only [t113878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152048_ok]
  decide +kernel
def t113877 : CertTree := (.branch false t152045 [(2,t152046),(7,t152047)])
theorem t113877_ok : checkTreeNode 11 72 11 [1,2,0,9,5,8,7,0,6,4] [] [] t113877 = true := by
  dsimp only [t113877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152045_ok,t152046_ok,t152047_ok]
  decide +kernel
def t113876 : CertTree := (.branch false t152042 [(2,t152043),(5,t152044)])
theorem t113876_ok : checkTreeNode 11 72 11 [1,2,0,8,5,0,7,9,6,4] [] [] t113876 = true := by
  dsimp only [t113876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152042_ok,t152043_ok,t152044_ok]
  decide +kernel
def t113875 : CertTree := (.branch false t152039 [(2,t152040),(7,t152041)])
theorem t113875_ok : checkTreeNode 11 72 11 [1,2,0,8,5,9,7,0,6,4] [] [] t113875 = true := by
  dsimp only [t113875, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152039_ok,t152040_ok,t152041_ok]
  decide +kernel
def t113874 : CertTree := (.advance 1 3 t152038)
theorem t113874_ok : checkTreeNode 11 72 11 [1,2,9,8,5,0,7,0,6,4] [] [] t113874 = true := by
  dsimp only [t113874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152038_ok]
  decide +kernel
def t113873 : CertTree := (.branch false t152035 [(2,t152036),(3,t152037)])
theorem t113873_ok : checkTreeNode 11 72 11 [1,2,0,0,5,7,9,8,6,4] [] [] t113873 = true := by
  dsimp only [t113873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152035_ok,t152036_ok,t152037_ok]
  decide +kernel
def t113872 : CertTree := (.branch false t152032 [(2,t152033),(7,t152034)])
theorem t113872_ok : checkTreeNode 11 72 11 [1,2,0,9,5,7,8,0,6,4] [] [] t113872 = true := by
  dsimp only [t113872, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152032_ok,t152033_ok,t152034_ok]
  decide +kernel
def t113871 : CertTree := (.branch false t152029 [(2,t152030),(6,t152031)])
theorem t113871_ok : checkTreeNode 11 72 11 [1,2,0,8,5,7,0,9,6,4] [] [] t113871 = true := by
  dsimp only [t113871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152029_ok,t152030_ok,t152031_ok]
  decide +kernel
def t113870 : CertTree := (.branch false t152026 [(2,t152027),(7,t152028)])
theorem t113870_ok : checkTreeNode 11 72 11 [1,2,0,8,5,7,9,0,6,4] [] [] t113870 = true := by
  dsimp only [t113870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152026_ok,t152027_ok,t152028_ok]
  decide +kernel
def t113869 : CertTree := (.branch false t152023 [(2,t152024),(5,t152025)])
theorem t113869_ok : checkTreeNode 11 72 11 [1,2,0,7,5,0,9,8,6,4] [] [] t113869 = true := by
  dsimp only [t113869, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152023_ok,t152024_ok,t152025_ok]
  decide +kernel
def t113868 : CertTree := (.branch false t152020 [(2,t152021),(5,t152022)])
theorem t113868_ok : checkTreeNode 11 72 11 [1,2,0,7,5,0,8,9,6,4] [] [] t113868 = true := by
  dsimp only [t113868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152020_ok,t152021_ok,t152022_ok]
  decide +kernel
def t113867 : CertTree := (.branch false t152017 [(2,t152018),(7,t152019)])
theorem t113867_ok : checkTreeNode 11 72 11 [1,2,0,7,5,9,8,0,6,4] [] [] t113867 = true := by
  dsimp only [t113867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152017_ok,t152018_ok,t152019_ok]
  decide +kernel
def t113866 : CertTree := (.branch false t152014 [(2,t152015),(6,t152016)])
theorem t113866_ok : checkTreeNode 11 72 11 [1,2,0,7,5,8,0,9,6,4] [] [] t113866 = true := by
  dsimp only [t113866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152014_ok,t152015_ok,t152016_ok]
  decide +kernel
def t113865 : CertTree := (.branch false t152011 [(2,t152012),(7,t152013)])
theorem t113865_ok : checkTreeNode 11 72 11 [1,2,0,7,5,8,9,0,6,4] [] [] t113865 = true := by
  dsimp only [t113865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t152011_ok,t152012_ok,t152013_ok]
  decide +kernel
def t75007 : CertTree := (.branch false t113906 [(2,t113907),(4,t113908)])
theorem t75007_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,9,8,7,4] [] [] t75007 = true := by
  dsimp only [t75007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113906_ok,t113907_ok,t113908_ok]
  decide +kernel
def t75006 : CertTree := (.conflictDup 3 5 7 9)
theorem t75006_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,0,8,7,4] [] [] t75006 = true := by
  decide +kernel
def t75005 : CertTree := (.conflictDup 1 3 8 10)
theorem t75005_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,0,8,7,4] [] [] t75005 = true := by
  decide +kernel
def t75004 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t75004_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,0,8,7,4] [9] [] t75004 = true := by
  decide +kernel
def t75003 : CertTree := (.branch false t113903 [(2,t113904),(4,t113905)])
theorem t75003_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,8,9,7,4] [] [] t75003 = true := by
  dsimp only [t75003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113903_ok,t113904_ok,t113905_ok]
  decide +kernel
def t75002 : CertTree := (.branch false t113900 [(2,t113901),(7,t113902)])
theorem t75002_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,8,0,7,4] [] [] t75002 = true := by
  dsimp only [t75002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113900_ok,t113901_ok,t113902_ok]
  decide +kernel
def t75001 : CertTree := (.conflictDup 1 3 8 10)
theorem t75001_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,8,0,7,4] [] [] t75001 = true := by
  decide +kernel
def t75000 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t75000_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,8,0,7,4] [9] [] t75000 = true := by
  decide +kernel
def t74999 : CertTree := (.branch false t113897 [(2,t113898),(6,t113899)])
theorem t74999_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,9,7,4] [] [] t74999 = true := by
  dsimp only [t74999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113897_ok,t113898_ok,t113899_ok]
  decide +kernel
def t74998 : CertTree := (.conflictDup 3 5 5 7)
theorem t74998_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,9,0,7,4] [] [] t74998 = true := by
  decide +kernel
def t74997 : CertTree := (.conflictDup 1 3 8 10)
theorem t74997_ok : checkTreeNode 11 72 10 [1,2,9,6,8,5,0,0,7,4] [] [] t74997 = true := by
  decide +kernel
def t74996 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t74996_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,0,7,4] [9] [] t74996 = true := by
  decide +kernel
def t74995 : CertTree := (.branch false t113894 [(2,t113895),(4,t113896)])
theorem t74995_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,9,7,8,4] [] [] t74995 = true := by
  dsimp only [t74995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113894_ok,t113895_ok,t113896_ok]
  decide +kernel
def t74994 : CertTree := (.conflictDup 3 5 7 9)
theorem t74994_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,0,7,8,4] [] [] t74994 = true := by
  decide +kernel
def t74993 : CertTree := (.conflictDup 0 3 8 10)
theorem t74993_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,0,7,8,4] [] [] t74993 = true := by
  decide +kernel
def t74992 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t74992_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,0,7,8,4] [9] [] t74992 = true := by
  decide +kernel
def t74991 : CertTree := (.conflictDup 5 7 8 10)
theorem t74991_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,8,7,9,4] [] [] t74991 = true := by
  decide +kernel
def t74990 : CertTree := (.conflictDup 3 5 6 8)
theorem t74990_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,8,7,0,4] [] [] t74990 = true := by
  decide +kernel
def t74989 : CertTree := (.conflictDup 2 4 6 8)
theorem t74989_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,8,7,0,4] [] [] t74989 = true := by
  decide +kernel
def t74988 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t74988_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,8,7,0,4] [9] [] t74988 = true := by
  decide +kernel
def t74987 : CertTree := (.conflictDup 4 6 8 10)
theorem t74987_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,7,9,4] [] [] t74987 = true := by
  decide +kernel
def t74986 : CertTree := (.conflictDup 3 5 5 7)
theorem t74986_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,9,7,0,4] [] [] t74986 = true := by
  decide +kernel
def t74985 : CertTree := (.dual 8 [(2,p 0x1529282241cc)] [])
theorem t74985_ok : checkTreeNode 11 72 10 [1,2,9,6,8,5,0,7,0,4] [] [] t74985 = true := by
  decide +kernel
def t74984 : CertTree := (.dual 11 [(1,p 0x54a4a0a92730839441c834618828c2),(4,p 0x4a52)] [])
theorem t74984_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,0,7,0,4] [9] [] t74984 = true := by
  decide +kernel
def t74983 : CertTree := (.branch false t113891 [(2,t113892),(4,t113893)])
theorem t74983_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,7,8,9,4] [] [] t74983 = true := by
  dsimp only [t74983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113891_ok,t113892_ok,t113893_ok]
  decide +kernel
def t74982 : CertTree := (.conflictDup 3 5 6 8)
theorem t74982_ok : checkTreeNode 11 72 10 [1,2,0,6,9,5,7,8,0,4] [] [] t74982 = true := by
  decide +kernel
def t74981 : CertTree := (.conflictDup 2 4 6 8)
theorem t74981_ok : checkTreeNode 11 72 10 [1,2,9,6,0,5,7,8,0,4] [] [] t74981 = true := by
  decide +kernel
def t74980 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t74980_ok : checkTreeNode 11 72 10 [1,2,0,6,0,5,7,8,0,4] [9] [] t74980 = true := by
  decide +kernel
def t74979 : CertTree := (.conflictDup 4 6 8 10)
theorem t74979_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,7,0,9,4] [] [] t74979 = true := by
  decide +kernel
def t74978 : CertTree := (.branch false t113888 [(2,t113889),(8,t113890)])
theorem t74978_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,7,9,0,4] [] [] t74978 = true := by
  dsimp only [t74978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113888_ok,t113889_ok,t113890_ok]
  decide +kernel
def t74977 : CertTree := (.conflictDup 0 3 5 7)
theorem t74977_ok : checkTreeNode 11 72 10 [1,2,9,6,8,5,7,0,0,4] [] [] t74977 = true := by
  decide +kernel
def t74976 : CertTree := (.dual 10004 [(667,p 0x5552907108308414420834618830c2),(2000,p 0x54842018c6),(2000,p 0x264210)] [])
theorem t74976_ok : checkTreeNode 11 72 10 [1,2,0,6,8,5,7,0,0,4] [9] [] t74976 = true := by
  decide +kernel
def t74975 : CertTree := (.conflictDup 3 5 8 10)
theorem t74975_ok : checkTreeNode 11 72 10 [1,2,0,6,7,5,0,8,9,4] [] [] t74975 = true := by
  decide +kernel
def t74974 : CertTree := (.branch false t113885 [(2,t113886),(8,t113887)])
theorem t74974_ok : checkTreeNode 11 72 10 [1,2,0,6,7,5,9,8,0,4] [] [] t74974 = true := by
  dsimp only [t74974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113885_ok,t113886_ok,t113887_ok]
  decide +kernel
def t74973 : CertTree := (.conflictDup 0 3 4 6)
theorem t74973_ok : checkTreeNode 11 72 10 [1,2,9,6,7,5,0,8,0,4] [] [] t74973 = true := by
  decide +kernel
def t74972 : CertTree := (.dual 11 [(1,p 0x54a4a0a90730839441c834618828c2),(1,p 0xa4a439ce),(3,p 0x4a52)] [])
theorem t74972_ok : checkTreeNode 11 72 10 [1,2,0,6,7,5,0,8,0,4] [9] [] t74972 = true := by
  decide +kernel
def t74971 : CertTree := (.branch false t113880 [(3,t113881),(4,t113882),(6,t113883),(8,t113884)])
theorem t74971_ok : checkTreeNode 11 72 10 [1,2,6,0,0,5,0,7,0,4] [] [] t74971 = true := by
  dsimp only [t74971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113880_ok,t113881_ok,t113882_ok,t113883_ok,t113884_ok]
  decide +kernel
def t74970 : CertTree := (.conflictDup 5 7 7 10)
theorem t74970_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,8,7,6,4] [] [] t74970 = true := by
  decide +kernel
def t74969 : CertTree := (.advance 8 10 t113879)
theorem t74969_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,8,7,6,4] [] [] t74969 = true := by
  dsimp only [t74969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113879_ok]
  decide +kernel
def t74968 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t74968_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,8,7,6,4] [] [] t74968 = true := by
  decide +kernel
def t74967 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(1667,p 0x2908)] [])
theorem t74967_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,8,7,6,4] [9] [] t74967 = true := by
  decide +kernel
def t74966 : CertTree := (.conflictDup 4 6 7 9)
theorem t74966_ok : checkTreeNode 11 72 10 [1,2,0,0,5,9,7,8,6,4] [] [] t74966 = true := by
  decide +kernel
def t74965 : CertTree := (.conflictDup 3 5 7 9)
theorem t74965_ok : checkTreeNode 11 72 10 [1,2,0,9,5,0,7,8,6,4] [] [] t74965 = true := by
  decide +kernel
def t74964 : CertTree := (.advance 8 10 t113878)
theorem t74964_ok : checkTreeNode 11 72 10 [1,2,9,0,5,0,7,8,6,4] [] [] t74964 = true := by
  dsimp only [t74964, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113878_ok]
  decide +kernel
def t74963 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(1667,p 0x2908)] [])
theorem t74963_ok : checkTreeNode 11 72 10 [1,2,0,0,5,0,7,8,6,4] [9] [] t74963 = true := by
  decide +kernel
def t74962 : CertTree := (.conflictDup 5 7 7 9)
theorem t74962_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,7,9,6,4] [] [] t74962 = true := by
  decide +kernel
def t74961 : CertTree := (.advance 8 10 t113877)
theorem t74961_ok : checkTreeNode 11 72 10 [1,2,0,9,5,8,7,0,6,4] [] [] t74961 = true := by
  dsimp only [t74961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113877_ok]
  decide +kernel
def t74960 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t74960_ok : checkTreeNode 11 72 10 [1,2,9,0,5,8,7,0,6,4] [] [] t74960 = true := by
  decide +kernel
def t74959 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t74959_ok : checkTreeNode 11 72 10 [1,2,0,0,5,8,7,0,6,4] [9] [] t74959 = true := by
  decide +kernel
def t74958 : CertTree := (.advance 8 10 t113876)
theorem t74958_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,7,9,6,4] [] [] t74958 = true := by
  dsimp only [t74958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113876_ok]
  decide +kernel
def t74957 : CertTree := (.advance 8 10 t113875)
theorem t74957_ok : checkTreeNode 11 72 10 [1,2,0,8,5,9,7,0,6,4] [] [] t74957 = true := by
  dsimp only [t74957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113875_ok]
  decide +kernel
def t74956 : CertTree := (.advance 8 10 t113874)
theorem t74956_ok : checkTreeNode 11 72 10 [1,2,9,8,5,0,7,0,6,4] [] [] t74956 = true := by
  dsimp only [t74956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113874_ok]
  decide +kernel
def t74955 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t74955_ok : checkTreeNode 11 72 10 [1,2,0,8,5,0,7,0,6,4] [9] [] t74955 = true := by
  decide +kernel
def t74954 : CertTree := (.advance 8 10 t113873)
theorem t74954_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,9,8,6,4] [] [] t74954 = true := by
  dsimp only [t74954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113873_ok]
  decide +kernel
def t74953 : CertTree := (.conflictDup 3 5 7 9)
theorem t74953_ok : checkTreeNode 11 72 10 [1,2,0,9,5,7,0,8,6,4] [] [] t74953 = true := by
  decide +kernel
def t74952 : CertTree := (.conflictDup 0 3 4 6)
theorem t74952_ok : checkTreeNode 11 72 10 [1,2,9,0,5,7,0,8,6,4] [] [] t74952 = true := by
  decide +kernel
def t74951 : CertTree := (.dual 10000 [(3333,p 0x78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t74951_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,0,8,6,4] [9] [] t74951 = true := by
  decide +kernel
def t74950 : CertTree := (.conflictDup 5 7 7 9)
theorem t74950_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,8,9,6,4] [] [] t74950 = true := by
  decide +kernel
def t74949 : CertTree := (.advance 8 10 t113872)
theorem t74949_ok : checkTreeNode 11 72 10 [1,2,0,9,5,7,8,0,6,4] [] [] t74949 = true := by
  dsimp only [t74949, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113872_ok]
  decide +kernel
def t74948 : CertTree := (.conflictDup 0 3 4 6)
theorem t74948_ok : checkTreeNode 11 72 10 [1,2,9,0,5,7,8,0,6,4] [] [] t74948 = true := by
  decide +kernel
def t74947 : CertTree := (.dual 4 [(1,p 0x990838b1c318818c2),(1,p 0x21081618c6)] [])
theorem t74947_ok : checkTreeNode 11 72 10 [1,2,0,0,5,7,8,0,6,4] [9] [] t74947 = true := by
  decide +kernel
def t74946 : CertTree := (.advance 8 10 t113871)
theorem t74946_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,9,6,4] [] [] t74946 = true := by
  dsimp only [t74946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113871_ok]
  decide +kernel
def t74945 : CertTree := (.advance 8 10 t113870)
theorem t74945_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,9,0,6,4] [] [] t74945 = true := by
  dsimp only [t74945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113870_ok]
  decide +kernel
def t74944 : CertTree := (.conflictDup 0 3 4 6)
theorem t74944_ok : checkTreeNode 11 72 10 [1,2,9,8,5,7,0,0,6,4] [] [] t74944 = true := by
  decide +kernel
def t74943 : CertTree := (.dual 10000 [(3333,p 0x99e39cc1c318818c2),(3334,p 0x2239ce)] [])
theorem t74943_ok : checkTreeNode 11 72 10 [1,2,0,8,5,7,0,0,6,4] [9] [] t74943 = true := by
  decide +kernel
def t74942 : CertTree := (.advance 8 10 t113869)
theorem t74942_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,9,8,6,4] [] [] t74942 = true := by
  dsimp only [t74942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113869_ok]
  decide +kernel
def t74941 : CertTree := (.conflictDup 4 6 7 9)
theorem t74941_ok : checkTreeNode 11 72 10 [1,2,0,7,5,9,0,8,6,4] [] [] t74941 = true := by
  decide +kernel
def t74940 : CertTree := (.conflictDup 1 4 7 10)
theorem t74940_ok : checkTreeNode 11 72 10 [1,2,9,7,5,0,0,8,6,4] [] [] t74940 = true := by
  decide +kernel
def t74939 : CertTree := (.dual 16 [(1,p 0x1544731431882c518828c2),(1,p 0x113c631431882c418820c2),(6,p 0x1e318c)] [])
theorem t74939_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,0,8,6,4] [9] [] t74939 = true := by
  decide +kernel
def t74938 : CertTree := (.advance 8 10 t113868)
theorem t74938_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,8,9,6,4] [] [] t74938 = true := by
  dsimp only [t74938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113868_ok]
  decide +kernel
def t74937 : CertTree := (.advance 8 10 t113867)
theorem t74937_ok : checkTreeNode 11 72 10 [1,2,0,7,5,9,8,0,6,4] [] [] t74937 = true := by
  dsimp only [t74937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113867_ok]
  decide +kernel
def t74936 : CertTree := (.conflictDup 0 3 3 5)
theorem t74936_ok : checkTreeNode 11 72 10 [1,2,9,7,5,0,8,0,6,4] [] [] t74936 = true := by
  decide +kernel
def t74935 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t74935_ok : checkTreeNode 11 72 10 [1,2,0,7,5,0,8,0,6,4] [9] [] t74935 = true := by
  decide +kernel
def t74934 : CertTree := (.advance 8 10 t113866)
theorem t74934_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,9,6,4] [] [] t74934 = true := by
  dsimp only [t74934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113866_ok]
  decide +kernel
def t74933 : CertTree := (.advance 8 10 t113865)
theorem t74933_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,9,0,6,4] [] [] t74933 = true := by
  dsimp only [t74933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113865_ok]
  decide +kernel
def t74932 : CertTree := (.conflictDup 0 3 3 5)
theorem t74932_ok : checkTreeNode 11 72 10 [1,2,9,7,5,8,0,0,6,4] [] [] t74932 = true := by
  decide +kernel
def t74931 : CertTree := (.dual 9998 [(769,p 0x2a990730739439c82c418820c2),(769,p 0xaa239cc24418820c2),(2308,p 0x2239ce)] [])
theorem t74931_ok : checkTreeNode 11 72 10 [1,2,0,7,5,8,0,0,6,4] [9] [] t74931 = true := by
  decide +kernel
def t42221 : CertTree := (.branch false t75004 [(2,t75005),(4,t75006),(6,t75007)])
theorem t42221_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,8,7,4] [] [] t42221 = true := by
  dsimp only [t42221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75004_ok,t75005_ok,t75006_ok,t75007_ok]
  decide +kernel
def t42220 : CertTree := (.branch false t75000 [(2,t75001),(4,t75002),(7,t75003)])
theorem t42220_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,8,0,7,4] [] [] t42220 = true := by
  dsimp only [t42220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t75000_ok,t75001_ok,t75002_ok,t75003_ok]
  decide +kernel
def t42219 : CertTree := (.branch false t74996 [(2,t74997),(6,t74998),(7,t74999)])
theorem t42219_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,0,0,7,4] [] [] t42219 = true := by
  dsimp only [t42219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74996_ok,t74997_ok,t74998_ok,t74999_ok]
  decide +kernel
def t42218 : CertTree := (.conflictDup 0 3 8 10)
theorem t42218_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,0,0,7,4] [] [] t42218 = true := by
  decide +kernel
def t42217 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t42217_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,0,7,4] [8] [] t42217 = true := by
  decide +kernel
def t42216 : CertTree := (.branch false t74992 [(2,t74993),(4,t74994),(6,t74995)])
theorem t42216_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,7,8,4] [] [] t42216 = true := by
  dsimp only [t42216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74992_ok,t74993_ok,t74994_ok,t74995_ok]
  decide +kernel
def t42215 : CertTree := (.branch false t74988 [(2,t74989),(4,t74990),(8,t74991)])
theorem t42215_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,8,7,0,4] [] [] t42215 = true := by
  dsimp only [t42215, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74988_ok,t74989_ok,t74990_ok,t74991_ok]
  decide +kernel
def t42214 : CertTree := (.branch false t74984 [(2,t74985),(6,t74986),(8,t74987)])
theorem t42214_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,0,7,0,4] [] [] t42214 = true := by
  dsimp only [t42214, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74984_ok,t74985_ok,t74986_ok,t74987_ok]
  decide +kernel
def t42213 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t42213_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,0,7,0,4] [] [] t42213 = true := by
  decide +kernel
def t42212 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t42212_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,0,7,0,4] [8] [] t42212 = true := by
  decide +kernel
def t42211 : CertTree := (.conflictDup 5 7 8 10)
theorem t42211_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,7,0,8,4] [] [] t42211 = true := by
  decide +kernel
def t42210 : CertTree := (.branch false t74980 [(2,t74981),(4,t74982),(8,t74983)])
theorem t42210_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,7,8,0,4] [] [] t42210 = true := by
  dsimp only [t42210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74980_ok,t74981_ok,t74982_ok,t74983_ok]
  decide +kernel
def t42209 : CertTree := (.branch false t74976 [(2,t74977),(7,t74978),(8,t74979)])
theorem t42209_ok : checkTreeNode 11 72 9 [1,2,0,6,8,5,7,0,0,4] [] [] t42209 = true := by
  dsimp only [t42209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74976_ok,t74977_ok,t74978_ok,t74979_ok]
  decide +kernel
def t42208 : CertTree := (.dual 2 [(1,p 0x1544841c314a)] [])
theorem t42208_ok : checkTreeNode 11 72 9 [1,2,8,6,0,5,7,0,0,4] [] [] t42208 = true := by
  decide +kernel
def t42207 : CertTree := (.dual 9999 [(667,p 0xaaa520e25061e39482c518820c2),(666,p 0xaaa520e21061e39482c418820c2),(1334,p 0x4a52)] [])
theorem t42207_ok : checkTreeNode 11 72 9 [1,2,0,6,0,5,7,0,0,4] [8] [] t42207 = true := by
  decide +kernel
def t42206 : CertTree := (.conflictDup 4 6 8 10)
theorem t42206_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,0,0,8,4] [] [] t42206 = true := by
  decide +kernel
def t42205 : CertTree := (.branch false t74972 [(2,t74973),(6,t74974),(8,t74975)])
theorem t42205_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,0,8,0,4] [] [] t42205 = true := by
  dsimp only [t42205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74972_ok,t74973_ok,t74974_ok,t74975_ok]
  decide +kernel
def t42204 : CertTree := (.conflictDup 3 5 5 7)
theorem t42204_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,8,0,0,4] [] [] t42204 = true := by
  decide +kernel
def t42203 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c8),(2,p 0x55554839839ca),(2,p 0x2aa9e39cc),(1,p 0xa4a439ce)] [])
theorem t42203_ok : checkTreeNode 11 72 9 [1,2,8,6,7,5,0,0,0,4] [] [] t42203 = true := by
  decide +kernel
def t42202 : CertTree := (.dual 10002 [(370,p 0xaaaa92730839441c834618830c2),(618,p 0xaaaa90730739439c82c518828c2),(308,p 0xaa639ce),(679,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t42202_ok : checkTreeNode 11 72 9 [1,2,0,6,7,5,0,0,0,4] [8] [] t42202 = true := by
  decide +kernel
def t42201 : CertTree := (.advance 0 3 t74971)
theorem t42201_ok : checkTreeNode 11 72 9 [1,2,6,0,0,5,0,7,0,4] [] [] t42201 = true := by
  dsimp only [t42201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74971_ok]
  decide +kernel
def t42200 : CertTree := (.branch false t74967 [(2,t74968),(3,t74969),(5,t74970)])
theorem t42200_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,8,7,6,4] [] [] t42200 = true := by
  dsimp only [t42200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74967_ok,t74968_ok,t74969_ok,t74970_ok]
  decide +kernel
def t42199 : CertTree := (.conflictDup 4 6 7 9)
theorem t42199_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,0,7,6,4] [] [] t42199 = true := by
  decide +kernel
def t42198 : CertTree := (.conflictDup 3 5 7 9)
theorem t42198_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,0,7,6,4] [] [] t42198 = true := by
  decide +kernel
def t42197 : CertTree := (.conflictDup 1 3 8 10)
theorem t42197_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,0,7,6,4] [] [] t42197 = true := by
  decide +kernel
def t42196 : CertTree := (.dual 4 [(1,p 0x1334631458e18c4),(1,p 0xf34631458e18c4)] [])
theorem t42196_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,0,7,6,4] [8] [] t42196 = true := by
  decide +kernel
def t42195 : CertTree := (.branch false t74963 [(2,t74964),(3,t74965),(5,t74966)])
theorem t42195_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,8,6,4] [] [] t42195 = true := by
  dsimp only [t42195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74963_ok,t74964_ok,t74965_ok,t74966_ok]
  decide +kernel
def t42194 : CertTree := (.branch false t74959 [(2,t74960),(3,t74961),(7,t74962)])
theorem t42194_ok : checkTreeNode 11 72 9 [1,2,0,0,5,8,7,0,6,4] [] [] t42194 = true := by
  dsimp only [t42194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74959_ok,t74960_ok,t74961_ok,t74962_ok]
  decide +kernel
def t42193 : CertTree := (.branch false t74955 [(2,t74956),(5,t74957),(7,t74958)])
theorem t42193_ok : checkTreeNode 11 72 9 [1,2,0,8,5,0,7,0,6,4] [] [] t42193 = true := by
  dsimp only [t42193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74955_ok,t74956_ok,t74957_ok,t74958_ok]
  decide +kernel
def t42192 : CertTree := (.conflictDup 1 3 8 10)
theorem t42192_ok : checkTreeNode 11 72 9 [1,2,8,0,5,0,7,0,6,4] [] [] t42192 = true := by
  decide +kernel
def t42191 : CertTree := (.dual 10003 [(556,p 0x54a41c88e628f2c518828c2),(1666,p 0x4c841c78c628b1c318818c2),(1111,p 0x1084063182108)] [])
theorem t42191_ok : checkTreeNode 11 72 9 [1,2,0,0,5,0,7,0,6,4] [8] [] t42191 = true := by
  decide +kernel
def t42190 : CertTree := (.branch false t74951 [(2,t74952),(3,t74953),(6,t74954)])
theorem t42190_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,8,6,4] [] [] t42190 = true := by
  dsimp only [t42190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74951_ok,t74952_ok,t74953_ok,t74954_ok]
  decide +kernel
def t42189 : CertTree := (.branch false t74947 [(2,t74948),(3,t74949),(7,t74950)])
theorem t42189_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,8,0,6,4] [] [] t42189 = true := by
  dsimp only [t42189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74947_ok,t74948_ok,t74949_ok,t74950_ok]
  decide +kernel
def t42188 : CertTree := (.branch false t74943 [(2,t74944),(6,t74945),(7,t74946)])
theorem t42188_ok : checkTreeNode 11 72 9 [1,2,0,8,5,7,0,0,6,4] [] [] t42188 = true := by
  dsimp only [t42188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74943_ok,t74944_ok,t74945_ok,t74946_ok]
  decide +kernel
def t42187 : CertTree := (.conflictDup 1 3 8 10)
theorem t42187_ok : checkTreeNode 11 72 9 [1,2,8,0,5,7,0,0,6,4] [] [] t42187 = true := by
  decide +kernel
def t42186 : CertTree := (.dual 10000 [(3333,p 0x2a78e730b1c318818c2),(3334,p 0x739c2108)] [])
theorem t42186_ok : checkTreeNode 11 72 9 [1,2,0,0,5,7,0,0,6,4] [8] [] t42186 = true := by
  decide +kernel
def t42185 : CertTree := (.branch false t74939 [(2,t74940),(5,t74941),(6,t74942)])
theorem t42185_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,8,6,4] [] [] t42185 = true := by
  dsimp only [t42185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74939_ok,t74940_ok,t74941_ok,t74942_ok]
  decide +kernel
def t42184 : CertTree := (.branch false t74935 [(2,t74936),(5,t74937),(7,t74938)])
theorem t42184_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,8,0,6,4] [] [] t42184 = true := by
  dsimp only [t42184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74935_ok,t74936_ok,t74937_ok,t74938_ok]
  decide +kernel
def t42183 : CertTree := (.branch false t74931 [(2,t74932),(6,t74933),(7,t74934)])
theorem t42183_ok : checkTreeNode 11 72 9 [1,2,0,7,5,8,0,0,6,4] [] [] t42183 = true := by
  dsimp only [t42183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74931_ok,t74932_ok,t74933_ok,t74934_ok]
  decide +kernel
def t42182 : CertTree := (.conflictDup 1 3 8 10)
theorem t42182_ok : checkTreeNode 11 72 9 [1,2,8,7,5,0,0,0,6,4] [] [] t42182 = true := by
  decide +kernel
def t42181 : CertTree := (.dual 10001 [(667,p 0x55544731439882c518828c2),(666,p 0x5513c6314318824418820c2),(2667,p 0x89e318c)] [])
theorem t42181_ok : checkTreeNode 11 72 9 [1,2,0,7,5,0,0,0,6,4] [8] [] t42181 = true := by
  decide +kernel
def t20123 : CertTree := (.branch false t42217 [(2,t42218),(4,t42219),(6,t42220),(7,t42221)])
theorem t20123_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,0,0,7,4] [] [] t20123 = true := by
  dsimp only [t20123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42217_ok,t42218_ok,t42219_ok,t42220_ok,t42221_ok]
  decide +kernel
def t20122 : CertTree := (.branch false t42212 [(2,t42213),(4,t42214),(6,t42215),(8,t42216)])
theorem t20122_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,0,7,0,4] [] [] t20122 = true := by
  dsimp only [t20122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42212_ok,t42213_ok,t42214_ok,t42215_ok,t42216_ok]
  decide +kernel
def t20121 : CertTree := (.branch false t42207 [(2,t42208),(4,t42209),(7,t42210),(8,t42211)])
theorem t20121_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,7,0,0,4] [] [] t20121 = true := by
  dsimp only [t20121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42207_ok,t42208_ok,t42209_ok,t42210_ok,t42211_ok]
  decide +kernel
def t20120 : CertTree := (.branch false t42202 [(2,t42203),(6,t42204),(7,t42205),(8,t42206)])
theorem t20120_ok : checkTreeNode 11 72 8 [1,2,0,6,7,5,0,0,0,4] [] [] t20120 = true := by
  dsimp only [t20120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42202_ok,t42203_ok,t42204_ok,t42205_ok,t42206_ok]
  decide +kernel
def t20119 : CertTree := (.dual 10001 [(1667,p 0x155511ce61a2948),(1666,p 0x1544f1ce61a2948),(1667,p 0x2239ce)] [])
theorem t20119_ok : checkTreeNode 11 72 8 [1,2,7,6,0,5,0,0,0,4] [] [] t20119 = true := by
  decide +kernel
def t20118 : CertTree := (.dual 10000 [(526,p 0x1555528e622394834518828c2),(527,p 0x1555520e61e31482c418820c2),(175,p 0x155511ce61a314824418820c2),(351,p 0x4c8420294a)] [])
theorem t20118_ok : checkTreeNode 11 72 8 [1,2,0,6,0,5,0,0,0,4] [7] [] t20118 = true := by
  decide +kernel
def t20117 : CertTree := (.dual 1 [(1,p 0x111ce7162108)] [])
theorem t20117_ok : checkTreeNode 11 72 8 [1,2,6,0,0,5,0,0,7,4] [] [] t20117 = true := by
  decide +kernel
def t20116 : CertTree := (.advance 1 3 t42201)
theorem t20116_ok : checkTreeNode 11 72 8 [1,2,6,0,0,5,0,7,0,4] [] [] t20116 = true := by
  dsimp only [t20116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42201_ok]
  decide +kernel
def t20115 : CertTree := (.dual 1 [(1,p 0x132108162108)] [])
theorem t20115_ok : checkTreeNode 11 72 8 [1,2,6,0,0,5,7,0,0,4] [] [] t20115 = true := by
  decide +kernel
def t20114 : CertTree := (.dual 1 [(1,p 0x1344739c2108)] [])
theorem t20114_ok : checkTreeNode 11 72 8 [1,2,6,0,7,5,0,0,0,4] [] [] t20114 = true := by
  decide +kernel
def t20113 : CertTree := (.dual 8 [(1,p 0x2aaa239cc3452902946),(1,p 0x551447398314a),(2,p 0x1344739c294a)] [])
theorem t20113_ok : checkTreeNode 11 72 8 [1,2,6,7,0,5,0,0,0,4] [] [] t20113 = true := by
  decide +kernel
def t20112 : CertTree := (.dual 30 [(1,p 0x1555528e62278c41852082902),(2,p 0x1555520e61e68a41842082102),(2,p 0x1554f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t20112_ok : checkTreeNode 11 72 8 [1,2,6,0,0,5,0,0,0,4] [7] [] t20112 = true := by
  decide +kernel
def t20111 : CertTree := (.branch false t42196 [(2,t42197),(3,t42198),(5,t42199),(6,t42200)])
theorem t20111_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,7,6,4] [] [] t20111 = true := by
  dsimp only [t20111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42196_ok,t42197_ok,t42198_ok,t42199_ok,t42200_ok]
  decide +kernel
def t20110 : CertTree := (.branch false t42191 [(2,t42192),(3,t42193),(5,t42194),(7,t42195)])
theorem t20110_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,7,0,6,4] [] [] t20110 = true := by
  dsimp only [t20110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42191_ok,t42192_ok,t42193_ok,t42194_ok,t42195_ok]
  decide +kernel
def t20109 : CertTree := (.branch false t42186 [(2,t42187),(3,t42188),(6,t42189),(7,t42190)])
theorem t20109_ok : checkTreeNode 11 72 8 [1,2,0,0,5,7,0,0,6,4] [] [] t20109 = true := by
  dsimp only [t20109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42186_ok,t42187_ok,t42188_ok,t42189_ok,t42190_ok]
  decide +kernel
def t20108 : CertTree := (.branch false t42181 [(2,t42182),(5,t42183),(6,t42184),(7,t42185)])
theorem t20108_ok : checkTreeNode 11 72 8 [1,2,0,7,5,0,0,0,6,4] [] [] t20108 = true := by
  dsimp only [t20108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42181_ok,t42182_ok,t42183_ok,t42184_ok,t42185_ok]
  decide +kernel
def t20107 : CertTree := (.conflictDup 0 3 8 10)
theorem t20107_ok : checkTreeNode 11 72 8 [1,2,7,0,5,0,0,0,6,4] [] [] t20107 = true := by
  decide +kernel
def t20106 : CertTree := (.dual 10000 [(3333,p 0x99e68c628b1c318818c2),(3334,p 0x113c63182108)] [])
theorem t20106_ok : checkTreeNode 11 72 8 [1,2,0,0,5,0,0,0,6,4] [7] [] t20106 = true := by
  decide +kernel
def t7187 : CertTree := (.branch false t20118 [(2,t20119),(4,t20120),(6,t20121),(7,t20122),(8,t20123)])
theorem t7187_ok : checkTreeNode 11 72 7 [1,2,0,6,0,5,0,0,0,4] [] [] t7187 = true := by
  dsimp only [t7187, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20118_ok,t20119_ok,t20120_ok,t20121_ok,t20122_ok,t20123_ok]
  decide +kernel
def t7186 : CertTree := (.branch false t20112 [(3,t20113),(4,t20114),(6,t20115),(7,t20116),(8,t20117)])
theorem t7186_ok : checkTreeNode 11 72 7 [1,2,6,0,0,5,0,0,0,4] [] [] t7186 = true := by
  dsimp only [t7186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20112_ok,t20113_ok,t20114_ok,t20115_ok,t20116_ok,t20117_ok]
  decide +kernel
def t7185 : CertTree := (.dual 9 [(1,p 0x2aaa641cc3cd24418820c2),(1,p 0x2a9a239cc34b1c318818c2),(1,p 0x2529162108)] [])
theorem t7185_ok : checkTreeNode 11 72 7 [1,2,0,0,0,5,0,0,0,4] [6] [] t7185 = true := by
  decide +kernel
def t7184 : CertTree := (.branch false t20106 [(2,t20107),(3,t20108),(5,t20109),(6,t20110),(7,t20111)])
theorem t7184_ok : checkTreeNode 11 72 7 [1,2,0,0,5,0,0,0,6,4] [] [] t7184 = true := by
  dsimp only [t7184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t20106_ok,t20107_ok,t20108_ok,t20109_ok,t20110_ok,t20111_ok]
  decide +kernel
end Pure11L72
