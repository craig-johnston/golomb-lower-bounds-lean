import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t185000 : CertTree := (.conflictDup 2 5 7 10)
theorem t185000_ok : checkTreeNode 11 72 13 [1,3,12,2,8,11,5,9,6,7] [] [] t185000 = true := by
  decide +kernel
def t184999 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t184999_ok : checkTreeNode 11 72 13 [1,3,0,2,8,11,5,9,6,7] [12] [] t184999 = true := by
  decide +kernel
def t153067 : CertTree := (.conflictDup 5 7 7 9)
theorem t153067_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,5,9,7,6] [] [] t153067 = true := by
  decide +kernel
def t153066 : CertTree := (.conflictDup 2 4 8 10)
theorem t153066_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,5,9,7,6] [] [] t153066 = true := by
  decide +kernel
def t153065 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153065_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,5,9,7,6] [11] [] t153065 = true := by
  decide +kernel
def t153064 : CertTree := (.conflictDup 3 7 7 10)
theorem t153064_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,5,11,7,6] [] [] t153064 = true := by
  decide +kernel
def t153063 : CertTree := (.conflictDup 2 4 8 10)
theorem t153063_ok : checkTreeNode 11 72 12 [1,3,11,2,8,9,5,0,7,6] [] [] t153063 = true := by
  decide +kernel
def t153062 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153062_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,5,0,7,6] [11] [] t153062 = true := by
  decide +kernel
def t153061 : CertTree := (.conflictDup 5 7 7 9)
theorem t153061_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,5,7,9,6] [] [] t153061 = true := by
  decide +kernel
def t153060 : CertTree := (.conflictDup 0 3 8 10)
theorem t153060_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,5,7,9,6] [] [] t153060 = true := by
  decide +kernel
def t153059 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153059_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,5,7,9,6] [11] [] t153059 = true := by
  decide +kernel
def t153058 : CertTree := (.conflictDup 4 6 7 9)
theorem t153058_ok : checkTreeNode 11 72 12 [1,3,0,2,7,11,5,10,8,6] [] [] t153058 = true := by
  decide +kernel
def t153057 : CertTree := (.conflictDup 1 3 8 10)
theorem t153057_ok : checkTreeNode 11 72 12 [1,3,11,2,7,0,5,10,8,6] [] [] t153057 = true := by
  decide +kernel
def t153056 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153056_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,5,10,8,6] [11] [] t153056 = true := by
  decide +kernel
def t153055 : CertTree := (.conflictDup 3 6 7 9)
theorem t153055_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,5,11,8,6] [] [] t153055 = true := by
  decide +kernel
def t153054 : CertTree := (.conflictDup 1 3 8 10)
theorem t153054_ok : checkTreeNode 11 72 12 [1,3,11,2,7,10,5,0,8,6] [] [] t153054 = true := by
  decide +kernel
def t153053 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153053_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,5,0,8,6] [11] [] t153053 = true := by
  decide +kernel
def t153052 : CertTree := (.conflictDup 5 7 8 10)
theorem t153052_ok : checkTreeNode 11 72 12 [1,3,0,2,7,11,5,8,10,6] [] [] t153052 = true := by
  decide +kernel
def t153051 : CertTree := (.conflictDup 1 4 8 10)
theorem t153051_ok : checkTreeNode 11 72 12 [1,3,11,2,7,0,5,8,10,6] [] [] t153051 = true := by
  decide +kernel
def t153050 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153050_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,5,8,10,6] [11] [] t153050 = true := by
  decide +kernel
def t153049 : CertTree := (.branch false t184999 [(2,t185000)])
theorem t153049_ok : checkTreeNode 11 72 12 [1,3,0,2,8,11,5,9,6,7] [] [] t153049 = true := by
  dsimp only [t153049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t184999_ok,t185000_ok]
  decide +kernel
def t153048 : CertTree := (.conflictDup 2 4 8 10)
theorem t153048_ok : checkTreeNode 11 72 12 [1,3,11,2,8,0,5,9,6,7] [] [] t153048 = true := by
  decide +kernel
def t153047 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t153047_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,5,9,6,7] [11] [] t153047 = true := by
  decide +kernel
def t153046 : CertTree := (.conflictDup 3 7 7 10)
theorem t153046_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,5,11,6,7] [] [] t153046 = true := by
  decide +kernel
def t153045 : CertTree := (.conflictDup 2 4 8 10)
theorem t153045_ok : checkTreeNode 11 72 12 [1,3,11,2,8,9,5,0,6,7] [] [] t153045 = true := by
  decide +kernel
def t153044 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153044_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,5,0,6,7] [11] [] t153044 = true := by
  decide +kernel
def t115063 : CertTree := (.branch false t153065 [(2,t153066),(5,t153067)])
theorem t115063_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,5,9,7,6] [] [] t115063 = true := by
  dsimp only [t115063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153065_ok,t153066_ok,t153067_ok]
  decide +kernel
def t115062 : CertTree := (.branch false t153062 [(2,t153063),(7,t153064)])
theorem t115062_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,5,0,7,6] [] [] t115062 = true := by
  dsimp only [t115062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153062_ok,t153063_ok,t153064_ok]
  decide +kernel
def t115061 : CertTree := (.conflictDup 3 6 7 10)
theorem t115061_ok : checkTreeNode 11 72 11 [1,3,0,2,9,10,5,7,8,6] [] [] t115061 = true := by
  decide +kernel
def t115060 : CertTree := (.conflictDup 0 3 8 10)
theorem t115060_ok : checkTreeNode 11 72 11 [1,3,10,2,9,0,5,7,8,6] [] [] t115060 = true := by
  decide +kernel
def t115059 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t115059_ok : checkTreeNode 11 72 11 [1,3,0,2,9,0,5,7,8,6] [10] [] t115059 = true := by
  decide +kernel
def t115058 : CertTree := (.conflictDup 3 5 6 8)
theorem t115058_ok : checkTreeNode 11 72 11 [1,3,0,2,10,8,5,7,9,6] [] [] t115058 = true := by
  decide +kernel
def t115057 : CertTree := (.conflictDup 1 4 8 10)
theorem t115057_ok : checkTreeNode 11 72 11 [1,3,10,2,0,8,5,7,9,6] [] [] t115057 = true := by
  decide +kernel
def t115056 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115056_ok : checkTreeNode 11 72 11 [1,3,0,2,0,8,5,7,9,6] [10] [] t115056 = true := by
  decide +kernel
def t115055 : CertTree := (.branch false t153059 [(2,t153060),(5,t153061)])
theorem t115055_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,5,7,9,6] [] [] t115055 = true := by
  dsimp only [t115055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153059_ok,t153060_ok,t153061_ok]
  decide +kernel
def t115054 : CertTree := (.conflictDup 3 6 7 9)
theorem t115054_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,5,10,8,6] [] [] t115054 = true := by
  decide +kernel
def t115053 : CertTree := (.conflictDup 0 3 8 10)
theorem t115053_ok : checkTreeNode 11 72 11 [1,3,10,2,9,7,5,0,8,6] [] [] t115053 = true := by
  decide +kernel
def t115052 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t115052_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,5,0,8,6] [10] [] t115052 = true := by
  decide +kernel
def t115051 : CertTree := (.conflictDup 4 6 7 9)
theorem t115051_ok : checkTreeNode 11 72 11 [1,3,0,2,10,7,5,8,9,6] [] [] t115051 = true := by
  decide +kernel
def t115050 : CertTree := (.conflictDup 1 4 8 10)
theorem t115050_ok : checkTreeNode 11 72 11 [1,3,10,2,0,7,5,8,9,6] [] [] t115050 = true := by
  decide +kernel
def t115049 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115049_ok : checkTreeNode 11 72 11 [1,3,0,2,0,7,5,8,9,6] [10] [] t115049 = true := by
  decide +kernel
def t115048 : CertTree := (.branch false t153056 [(2,t153057),(5,t153058)])
theorem t115048_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,5,10,8,6] [] [] t115048 = true := by
  dsimp only [t115048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153056_ok,t153057_ok,t153058_ok]
  decide +kernel
def t115047 : CertTree := (.branch false t153053 [(2,t153054),(7,t153055)])
theorem t115047_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,5,0,8,6] [] [] t115047 = true := by
  dsimp only [t115047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153053_ok,t153054_ok,t153055_ok]
  decide +kernel
def t115046 : CertTree := (.conflictDup 0 3 8 10)
theorem t115046_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,5,0,8,6] [] [] t115046 = true := by
  decide +kernel
def t115045 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115045_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,5,0,8,6] [10] [] t115045 = true := by
  decide +kernel
def t115044 : CertTree := (.branch false t153050 [(2,t153051),(5,t153052)])
theorem t115044_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,5,8,10,6] [] [] t115044 = true := by
  dsimp only [t115044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153050_ok,t153051_ok,t153052_ok]
  decide +kernel
def t115043 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(4,p 0x4a52)] [])
theorem t115043_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,5,8,0,6] [] [] t115043 = true := by
  decide +kernel
def t115042 : CertTree := (.conflictDup 1 3 6 8)
theorem t115042_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,5,8,0,6] [] [] t115042 = true := by
  decide +kernel
def t115041 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t115041_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,5,8,0,6] [10] [] t115041 = true := by
  decide +kernel
def t115040 : CertTree := (.branch false t153047 [(2,t153048),(5,t153049)])
theorem t115040_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,5,9,6,7] [] [] t115040 = true := by
  dsimp only [t115040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153047_ok,t153048_ok,t153049_ok]
  decide +kernel
def t115039 : CertTree := (.branch false t153044 [(2,t153045),(7,t153046)])
theorem t115039_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,5,0,6,7] [] [] t115039 = true := by
  dsimp only [t115039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153044_ok,t153045_ok,t153046_ok]
  decide +kernel
def t115038 : CertTree := (.conflictDup 3 6 7 10)
theorem t115038_ok : checkTreeNode 11 72 11 [1,3,0,2,9,10,5,7,6,8] [] [] t115038 = true := by
  decide +kernel
def t115037 : CertTree := (.conflictDup 0 3 8 10)
theorem t115037_ok : checkTreeNode 11 72 11 [1,3,10,2,9,0,5,7,6,8] [] [] t115037 = true := by
  decide +kernel
def t115036 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t115036_ok : checkTreeNode 11 72 11 [1,3,0,2,9,0,5,7,6,8] [10] [] t115036 = true := by
  decide +kernel
def t115035 : CertTree := (.conflictDup 4 6 7 9)
theorem t115035_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,5,10,6,8] [] [] t115035 = true := by
  decide +kernel
def t115034 : CertTree := (.conflictDup 0 3 8 10)
theorem t115034_ok : checkTreeNode 11 72 11 [1,3,10,2,9,7,5,0,6,8] [] [] t115034 = true := by
  decide +kernel
def t115033 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t115033_ok : checkTreeNode 11 72 11 [1,3,0,2,9,7,5,0,6,8] [10] [] t115033 = true := by
  decide +kernel
def t115032 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t115032_ok : checkTreeNode 11 72 11 [1,3,0,2,10,6,5,9,8,7] [] [] t115032 = true := by
  decide +kernel
def t115031 : CertTree := (.conflictDup 1 4 8 10)
theorem t115031_ok : checkTreeNode 11 72 11 [1,3,10,2,0,6,5,9,8,7] [] [] t115031 = true := by
  decide +kernel
def t115030 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115030_ok : checkTreeNode 11 72 11 [1,3,0,2,0,6,5,9,8,7] [10] [] t115030 = true := by
  decide +kernel
def t76445 : CertTree := (.advance 3 5 t115063)
theorem t76445_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,5,9,7,6] [] [] t76445 = true := by
  dsimp only [t76445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115063_ok]
  decide +kernel
def t76444 : CertTree := (.advance 3 5 t115062)
theorem t76444_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,5,0,7,6] [] [] t76444 = true := by
  dsimp only [t76444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115062_ok]
  decide +kernel
def t76443 : CertTree := (.conflictDup 0 3 8 10)
theorem t76443_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,5,0,7,6] [] [] t76443 = true := by
  decide +kernel
def t76442 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t76442_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,5,0,7,6] [9] [] t76442 = true := by
  decide +kernel
def t76441 : CertTree := (.conflictDup 5 7 8 10)
theorem t76441_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,5,7,8,6] [] [] t76441 = true := by
  decide +kernel
def t76440 : CertTree := (.branch false t115059 [(2,t115060),(5,t115061)])
theorem t76440_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,5,7,8,6] [] [] t76440 = true := by
  dsimp only [t76440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115059_ok,t115060_ok,t115061_ok]
  decide +kernel
def t76439 : CertTree := (.conflictDup 1 4 8 10)
theorem t76439_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,5,7,8,6] [] [] t76439 = true := by
  decide +kernel
def t76438 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76438_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,5,7,8,6] [9] [] t76438 = true := by
  decide +kernel
def t76437 : CertTree := (.branch false t115056 [(2,t115057),(4,t115058)])
theorem t76437_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,5,7,9,6] [] [] t76437 = true := by
  dsimp only [t76437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115056_ok,t115057_ok,t115058_ok]
  decide +kernel
def t76436 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t76436_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,5,7,0,6] [] [] t76436 = true := by
  decide +kernel
def t76435 : CertTree := (.conflictDup 1 3 6 8)
theorem t76435_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,5,7,0,6] [] [] t76435 = true := by
  decide +kernel
def t76434 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76434_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,5,7,0,6] [9] [] t76434 = true := by
  decide +kernel
def t76433 : CertTree := (.advance 3 5 t115055)
theorem t76433_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,5,7,9,6] [] [] t76433 = true := by
  dsimp only [t76433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115055_ok]
  decide +kernel
def t76432 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t76432_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,5,7,0,6] [] [] t76432 = true := by
  decide +kernel
def t76431 : CertTree := (.conflictDup 1 3 6 8)
theorem t76431_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,5,7,0,6] [] [] t76431 = true := by
  decide +kernel
def t76430 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t76430_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,5,7,0,6] [9] [] t76430 = true := by
  decide +kernel
def t76429 : CertTree := (.conflictDup 6 8 8 10)
theorem t76429_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,5,9,8,6] [] [] t76429 = true := by
  decide +kernel
def t76428 : CertTree := (.branch false t115052 [(2,t115053),(7,t115054)])
theorem t76428_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,5,0,8,6] [] [] t76428 = true := by
  dsimp only [t76428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115052_ok,t115053_ok,t115054_ok]
  decide +kernel
def t76427 : CertTree := (.conflictDup 1 4 8 10)
theorem t76427_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,5,0,8,6] [] [] t76427 = true := by
  decide +kernel
def t76426 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76426_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,5,0,8,6] [9] [] t76426 = true := by
  decide +kernel
def t76425 : CertTree := (.branch false t115049 [(2,t115050),(4,t115051)])
theorem t76425_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,5,8,9,6] [] [] t76425 = true := by
  dsimp only [t76425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115049_ok,t115050_ok,t115051_ok]
  decide +kernel
def t76424 : CertTree := (.dual 9 [(1,p 0xa94940a49c4a4c2c518828c2)] [])
theorem t76424_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,5,8,0,6] [] [] t76424 = true := by
  decide +kernel
def t76423 : CertTree := (.conflictDup 0 3 6 8)
theorem t76423_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,5,8,0,6] [] [] t76423 = true := by
  decide +kernel
def t76422 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76422_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,5,8,0,6] [9] [] t76422 = true := by
  decide +kernel
def t76421 : CertTree := (.conflictDup 4 6 8 10)
theorem t76421_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,5,0,9,6] [] [] t76421 = true := by
  decide +kernel
def t76420 : CertTree := (.dual 9997 [(833,p 0x15292814938a4984a4a34618830c2),(2500,p 0x4a52)] [])
theorem t76420_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,5,9,0,6] [] [] t76420 = true := by
  decide +kernel
def t76419 : CertTree := (.conflictDup 1 3 5 7)
theorem t76419_ok : checkTreeNode 11 72 10 [1,3,9,2,8,7,5,0,0,6] [] [] t76419 = true := by
  decide +kernel
def t76418 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t76418_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,5,0,0,6] [9] [] t76418 = true := by
  decide +kernel
def t76417 : CertTree := (.branch false t115045 [(2,t115046),(5,t115047),(7,t115048)])
theorem t76417_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,5,0,8,6] [] [] t76417 = true := by
  dsimp only [t76417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115045_ok,t115046_ok,t115047_ok,t115048_ok]
  decide +kernel
def t76416 : CertTree := (.branch false t115041 [(2,t115042),(5,t115043),(8,t115044)])
theorem t76416_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,5,8,0,6] [] [] t76416 = true := by
  dsimp only [t76416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115041_ok,t115042_ok,t115043_ok,t115044_ok]
  decide +kernel
def t76415 : CertTree := (.advance 3 5 t115040)
theorem t76415_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,5,9,6,7] [] [] t76415 = true := by
  dsimp only [t76415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115040_ok]
  decide +kernel
def t76414 : CertTree := (.advance 3 5 t115039)
theorem t76414_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,5,0,6,7] [] [] t76414 = true := by
  dsimp only [t76414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115039_ok]
  decide +kernel
def t76413 : CertTree := (.conflictDup 0 3 8 10)
theorem t76413_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,5,0,6,7] [] [] t76413 = true := by
  decide +kernel
def t76412 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t76412_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,5,0,6,7] [9] [] t76412 = true := by
  decide +kernel
def t76411 : CertTree := (.conflictDup 5 7 8 10)
theorem t76411_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,5,7,6,8] [] [] t76411 = true := by
  decide +kernel
def t76410 : CertTree := (.branch false t115036 [(2,t115037),(5,t115038)])
theorem t76410_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,5,7,6,8] [] [] t76410 = true := by
  dsimp only [t76410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115036_ok,t115037_ok,t115038_ok]
  decide +kernel
def t76409 : CertTree := (.conflictDup 1 4 8 10)
theorem t76409_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,5,7,6,8] [] [] t76409 = true := by
  decide +kernel
def t76408 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76408_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,5,7,6,8] [9] [] t76408 = true := by
  decide +kernel
def t76407 : CertTree := (.conflictDup 6 8 8 10)
theorem t76407_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,5,9,6,8] [] [] t76407 = true := by
  decide +kernel
def t76406 : CertTree := (.branch false t115033 [(2,t115034),(7,t115035)])
theorem t76406_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,5,0,6,8] [] [] t76406 = true := by
  dsimp only [t76406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115033_ok,t115034_ok,t115035_ok]
  decide +kernel
def t76405 : CertTree := (.conflictDup 1 4 8 10)
theorem t76405_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,5,0,6,8] [] [] t76405 = true := by
  decide +kernel
def t76404 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76404_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,5,0,6,8] [9] [] t76404 = true := by
  decide +kernel
def t76403 : CertTree := (.conflictDup 5 7 7 9)
theorem t76403_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,5,6,8,7] [] [] t76403 = true := by
  decide +kernel
def t76402 : CertTree := (.conflictDup 3 5 6 8)
theorem t76402_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,5,6,8,7] [] [] t76402 = true := by
  decide +kernel
def t76401 : CertTree := (.conflictDup 0 4 8 10)
theorem t76401_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,5,6,8,7] [] [] t76401 = true := by
  decide +kernel
def t76400 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76400_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,5,6,8,7] [9] [] t76400 = true := by
  decide +kernel
def t76399 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t76399_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,5,6,9,7] [] [] t76399 = true := by
  decide +kernel
def t76398 : CertTree := (.conflictDup 3 5 6 8)
theorem t76398_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,5,6,0,7] [] [] t76398 = true := by
  decide +kernel
def t76397 : CertTree := (.conflictDup 2 4 6 8)
theorem t76397_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,5,6,0,7] [] [] t76397 = true := by
  decide +kernel
def t76396 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76396_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,5,6,0,7] [9] [] t76396 = true := by
  decide +kernel
def t76395 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t76395_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,5,6,7,8] [] [] t76395 = true := by
  decide +kernel
def t76394 : CertTree := (.conflictDup 3 5 6 8)
theorem t76394_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,5,6,7,8] [] [] t76394 = true := by
  decide +kernel
def t76393 : CertTree := (.conflictDup 0 4 8 10)
theorem t76393_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,5,6,7,8] [] [] t76393 = true := by
  decide +kernel
def t76392 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76392_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,5,6,7,8] [9] [] t76392 = true := by
  decide +kernel
def t76391 : CertTree := (.branch false t115030 [(2,t115031),(4,t115032)])
theorem t76391_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,5,9,8,7] [] [] t76391 = true := by
  dsimp only [t76391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115030_ok,t115031_ok,t115032_ok]
  decide +kernel
def t76390 : CertTree := (.conflictDup 4 6 8 10)
theorem t76390_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,5,0,8,7] [] [] t76390 = true := by
  decide +kernel
def t76389 : CertTree := (.conflictDup 0 4 8 10)
theorem t76389_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,5,0,8,7] [] [] t76389 = true := by
  decide +kernel
def t76388 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76388_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,5,0,8,7] [9] [] t76388 = true := by
  decide +kernel
def t76387 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t76387_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,5,8,9,7] [] [] t76387 = true := by
  decide +kernel
def t76386 : CertTree := (.conflictDup 3 5 5 7)
theorem t76386_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,5,8,0,7] [] [] t76386 = true := by
  decide +kernel
def t76385 : CertTree := (.conflictDup 0 3 6 8)
theorem t76385_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,5,8,0,7] [] [] t76385 = true := by
  decide +kernel
def t76384 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t76384_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,5,8,0,7] [9] [] t76384 = true := by
  decide +kernel
def t76383 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t76383_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,5,9,7,8] [] [] t76383 = true := by
  decide +kernel
def t76382 : CertTree := (.conflictDup 4 6 8 10)
theorem t76382_ok : checkTreeNode 11 72 10 [1,3,0,2,9,6,5,0,7,8] [] [] t76382 = true := by
  decide +kernel
def t76381 : CertTree := (.conflictDup 0 4 8 10)
theorem t76381_ok : checkTreeNode 11 72 10 [1,3,9,2,0,6,5,0,7,8] [] [] t76381 = true := by
  decide +kernel
def t76380 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t76380_ok : checkTreeNode 11 72 10 [1,3,0,2,0,6,5,0,7,8] [9] [] t76380 = true := by
  decide +kernel
def t43464 : CertTree := (.conflictDup 6 8 8 10)
theorem t43464_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,8,7,6] [] [] t43464 = true := by
  decide +kernel
def t43463 : CertTree := (.conflictDup 5 7 8 10)
theorem t43463_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,5,0,7,6] [] [] t43463 = true := by
  decide +kernel
def t43462 : CertTree := (.branch false t76442 [(2,t76443),(5,t76444),(7,t76445)])
theorem t43462_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,5,0,7,6] [] [] t43462 = true := by
  dsimp only [t43462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76442_ok,t76443_ok,t76444_ok,t76445_ok]
  decide +kernel
def t43461 : CertTree := (.conflictDup 1 4 8 10)
theorem t43461_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,5,0,7,6] [] [] t43461 = true := by
  decide +kernel
def t43460 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43460_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,0,7,6] [8] [] t43460 = true := by
  decide +kernel
def t43459 : CertTree := (.branch false t76438 [(2,t76439),(4,t76440),(5,t76441)])
theorem t43459_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,7,8,6] [] [] t43459 = true := by
  dsimp only [t43459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76438_ok,t76439_ok,t76440_ok,t76441_ok]
  decide +kernel
def t43458 : CertTree := (.branch false t76434 [(2,t76435),(4,t76436),(8,t76437)])
theorem t43458_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,5,7,0,6] [] [] t43458 = true := by
  dsimp only [t43458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76434_ok,t76435_ok,t76436_ok,t76437_ok]
  decide +kernel
def t43457 : CertTree := (.branch false t76430 [(2,t76431),(5,t76432),(8,t76433)])
theorem t43457_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,5,7,0,6] [] [] t43457 = true := by
  dsimp only [t43457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76430_ok,t76431_ok,t76432_ok,t76433_ok]
  decide +kernel
def t43456 : CertTree := (.conflictDup 0 3 6 8)
theorem t43456_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,5,7,0,6] [] [] t43456 = true := by
  decide +kernel
def t43455 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t43455_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,7,0,6] [8] [] t43455 = true := by
  decide +kernel
def t43454 : CertTree := (.branch false t76426 [(2,t76427),(4,t76428),(7,t76429)])
theorem t43454_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,5,0,8,6] [] [] t43454 = true := by
  dsimp only [t43454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76426_ok,t76427_ok,t76428_ok,t76429_ok]
  decide +kernel
def t43453 : CertTree := (.branch false t76422 [(2,t76423),(4,t76424),(8,t76425)])
theorem t43453_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,5,8,0,6] [] [] t43453 = true := by
  dsimp only [t43453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76422_ok,t76423_ok,t76424_ok,t76425_ok]
  decide +kernel
def t43452 : CertTree := (.branch false t76418 [(2,t76419),(7,t76420),(8,t76421)])
theorem t43452_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,5,0,0,6] [] [] t43452 = true := by
  dsimp only [t43452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76418_ok,t76419_ok,t76420_ok,t76421_ok]
  decide +kernel
def t43451 : CertTree := (.conflictDup 0 3 5 7)
theorem t43451_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,5,0,0,6] [] [] t43451 = true := by
  decide +kernel
def t43450 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t43450_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,5,0,0,6] [8] [] t43450 = true := by
  decide +kernel
def t43449 : CertTree := (.advance 3 5 t76417)
theorem t43449_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,5,0,8,6] [] [] t43449 = true := by
  dsimp only [t43449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76417_ok]
  decide +kernel
def t43448 : CertTree := (.advance 3 5 t76416)
theorem t43448_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,5,8,0,6] [] [] t43448 = true := by
  dsimp only [t43448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76416_ok]
  decide +kernel
def t43447 : CertTree := (.dual 10 [(1,p 0x5552907128308414420834518828c2),(3,p 0x4a52)] [])
theorem t43447_ok : checkTreeNode 11 72 9 [1,3,0,2,7,8,5,0,0,6] [] [] t43447 = true := by
  decide +kernel
def t43446 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t43446_ok : checkTreeNode 11 72 9 [1,3,8,2,7,0,5,0,0,6] [] [] t43446 = true := by
  decide +kernel
def t43445 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t43445_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,5,0,0,6] [8] [] t43445 = true := by
  decide +kernel
def t43444 : CertTree := (.conflictDup 6 8 8 10)
theorem t43444_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,8,6,7] [] [] t43444 = true := by
  decide +kernel
def t43443 : CertTree := (.conflictDup 5 7 8 10)
theorem t43443_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,5,0,6,7] [] [] t43443 = true := by
  decide +kernel
def t43442 : CertTree := (.branch false t76412 [(2,t76413),(5,t76414),(7,t76415)])
theorem t43442_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,5,0,6,7] [] [] t43442 = true := by
  dsimp only [t43442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76412_ok,t76413_ok,t76414_ok,t76415_ok]
  decide +kernel
def t43441 : CertTree := (.conflictDup 1 4 8 10)
theorem t43441_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,5,0,6,7] [] [] t43441 = true := by
  decide +kernel
def t43440 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t43440_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,0,6,7] [8] [] t43440 = true := by
  decide +kernel
def t43439 : CertTree := (.branch false t76408 [(2,t76409),(4,t76410),(5,t76411)])
theorem t43439_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,7,6,8] [] [] t43439 = true := by
  dsimp only [t43439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76408_ok,t76409_ok,t76410_ok,t76411_ok]
  decide +kernel
def t43438 : CertTree := (.conflictDup 5 7 7 9)
theorem t43438_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,5,7,6,0] [] [] t43438 = true := by
  decide +kernel
def t43437 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t43437_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,5,7,6,0] [] [] t43437 = true := by
  decide +kernel
def t43436 : CertTree := (.conflictDup 1 4 7 9)
theorem t43436_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,5,7,6,0] [] [] t43436 = true := by
  decide +kernel
def t43435 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t43435_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,7,6,0] [8] [] t43435 = true := by
  decide +kernel
def t43434 : CertTree := (.branch false t76404 [(2,t76405),(4,t76406),(7,t76407)])
theorem t43434_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,5,0,6,8] [] [] t43434 = true := by
  dsimp only [t43434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76404_ok,t76405_ok,t76406_ok,t76407_ok]
  decide +kernel
def t43433 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43433_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,5,8,6,0] [] [] t43433 = true := by
  decide +kernel
def t43432 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t43432_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,5,0,6,0] [] [] t43432 = true := by
  decide +kernel
def t43431 : CertTree := (.conflictDup 0 3 5 7)
theorem t43431_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,5,0,6,0] [] [] t43431 = true := by
  decide +kernel
def t43430 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t43430_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,5,0,6,0] [8] [] t43430 = true := by
  decide +kernel
def t43429 : CertTree := (.branch false t76400 [(2,t76401),(4,t76402),(5,t76403)])
theorem t43429_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,6,8,7] [] [] t43429 = true := by
  dsimp only [t43429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76400_ok,t76401_ok,t76402_ok,t76403_ok]
  decide +kernel
def t43428 : CertTree := (.branch false t76396 [(2,t76397),(4,t76398),(8,t76399)])
theorem t43428_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,5,6,0,7] [] [] t43428 = true := by
  dsimp only [t43428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76396_ok,t76397_ok,t76398_ok,t76399_ok]
  decide +kernel
def t43427 : CertTree := (.dual 10000 [(741,p 0x54a4a0524e4c831441882c518828c2),(370,p 0x54a4a0524e44731439882c518828c2)] [])
theorem t43427_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,5,6,0,7] [] [] t43427 = true := by
  decide +kernel
def t43426 : CertTree := (.conflictDup 1 3 6 8)
theorem t43426_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,5,6,0,7] [] [] t43426 = true := by
  decide +kernel
def t43425 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t43425_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,6,0,7] [8] [] t43425 = true := by
  decide +kernel
def t43424 : CertTree := (.branch false t76392 [(2,t76393),(4,t76394),(5,t76395)])
theorem t43424_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,6,7,8] [] [] t43424 = true := by
  dsimp only [t43424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76392_ok,t76393_ok,t76394_ok,t76395_ok]
  decide +kernel
def t43423 : CertTree := (.conflictDup 5 7 7 9)
theorem t43423_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,5,6,7,0] [] [] t43423 = true := by
  decide +kernel
def t43422 : CertTree := (.dual 10000 [(1111,p 0xa94a48a520528e4c831439882c518828c2),(5556,p 0x5294)] [])
theorem t43422_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,5,6,7,0] [] [] t43422 = true := by
  decide +kernel
def t43421 : CertTree := (.conflictDup 1 4 7 9)
theorem t43421_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,5,6,7,0] [] [] t43421 = true := by
  decide +kernel
def t43420 : CertTree := (.dual 30 [(1,p 0x15294914a40a51caa2394834518828c2),(2,p 0x15294914a40a51c89e31482c418820c2),(2,p 0xa94a48a52079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t43420_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,5,6,7,0] [8] [] t43420 = true := by
  decide +kernel
def t43419 : CertTree := (.branch false t76388 [(2,t76389),(4,t76390),(7,t76391)])
theorem t43419_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,5,0,8,7] [] [] t43419 = true := by
  dsimp only [t43419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76388_ok,t76389_ok,t76390_ok,t76391_ok]
  decide +kernel
def t43418 : CertTree := (.branch false t76384 [(2,t76385),(4,t76386),(8,t76387)])
theorem t43418_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,5,8,0,7] [] [] t43418 = true := by
  dsimp only [t43418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76384_ok,t76385_ok,t76386_ok,t76387_ok]
  decide +kernel
def t43417 : CertTree := (.dual 10005 [(667,p 0x555290714830941442083c718838c2),(2000,p 0x264210),(2000,p 0x4a52)] [])
theorem t43417_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,5,0,0,7] [] [] t43417 = true := by
  decide +kernel
def t43416 : CertTree := (.conflictDup 1 3 5 7)
theorem t43416_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,5,0,0,7] [] [] t43416 = true := by
  decide +kernel
def t43415 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t43415_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,5,0,0,7] [8] [] t43415 = true := by
  decide +kernel
def t43414 : CertTree := (.branch false t76380 [(2,t76381),(4,t76382),(7,t76383)])
theorem t43414_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,5,0,7,8] [] [] t43414 = true := by
  dsimp only [t43414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76380_ok,t76381_ok,t76382_ok,t76383_ok]
  decide +kernel
def t43413 : CertTree := (.dual 6 [(1,p 0x54a524529029471e394824418820c2)] [])
theorem t43413_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,5,8,7,0] [] [] t43413 = true := by
  decide +kernel
def t43412 : CertTree := (.dual 9 [(1,p 0x54a524a948389418420a2c518828c2)] [])
theorem t43412_ok : checkTreeNode 11 72 9 [1,3,0,2,8,6,5,0,7,0] [] [] t43412 = true := by
  decide +kernel
def t43411 : CertTree := (.conflictDup 1 3 5 7)
theorem t43411_ok : checkTreeNode 11 72 9 [1,3,8,2,0,6,5,0,7,0] [] [] t43411 = true := by
  decide +kernel
def t43410 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t43410_ok : checkTreeNode 11 72 9 [1,3,0,2,0,6,5,0,7,0] [8] [] t43410 = true := by
  decide +kernel
def t21201 : CertTree := (.branch false t43460 [(2,t43461),(4,t43462),(5,t43463),(7,t43464)])
theorem t21201_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,5,0,7,6] [] [] t21201 = true := by
  dsimp only [t21201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43460_ok,t43461_ok,t43462_ok,t43463_ok,t43464_ok]
  decide +kernel
def t21200 : CertTree := (.branch false t43455 [(2,t43456),(4,t43457),(5,t43458),(8,t43459)])
theorem t21200_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,5,7,0,6] [] [] t21200 = true := by
  dsimp only [t21200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43455_ok,t43456_ok,t43457_ok,t43458_ok,t43459_ok]
  decide +kernel
def t21199 : CertTree := (.branch false t43450 [(2,t43451),(4,t43452),(7,t43453),(8,t43454)])
theorem t21199_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,5,0,0,6] [] [] t21199 = true := by
  dsimp only [t21199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43450_ok,t43451_ok,t43452_ok,t43453_ok,t43454_ok]
  decide +kernel
def t21198 : CertTree := (.branch false t43445 [(2,t43446),(5,t43447),(7,t43448),(8,t43449)])
theorem t21198_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,5,0,0,6] [] [] t21198 = true := by
  dsimp only [t21198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43445_ok,t43446_ok,t43447_ok,t43448_ok,t43449_ok]
  decide +kernel
def t21197 : CertTree := (.dual 10001 [(1429,p 0x154c841c79a2948),(1428,p 0x1544841c79a2948),(714,p 0x1544841c7962948),(715,p 0xaa2420e)] [])
theorem t21197_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,5,0,0,6] [] [] t21197 = true := by
  decide +kernel
def t21196 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t21196_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,5,0,0,6] [7] [] t21196 = true := by
  decide +kernel
def t21195 : CertTree := (.branch false t43440 [(2,t43441),(4,t43442),(5,t43443),(7,t43444)])
theorem t21195_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,5,0,6,7] [] [] t21195 = true := by
  dsimp only [t21195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43440_ok,t43441_ok,t43442_ok,t43443_ok,t43444_ok]
  decide +kernel
def t21194 : CertTree := (.branch false t43435 [(2,t43436),(4,t43437),(5,t43438),(9,t43439)])
theorem t21194_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,5,7,6,0] [] [] t21194 = true := by
  dsimp only [t21194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43435_ok,t43436_ok,t43437_ok,t43438_ok,t43439_ok]
  decide +kernel
def t21193 : CertTree := (.branch false t43430 [(2,t43431),(4,t43432),(7,t43433),(9,t43434)])
theorem t21193_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,5,0,6,0] [] [] t21193 = true := by
  dsimp only [t21193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43430_ok,t43431_ok,t43432_ok,t43433_ok,t43434_ok]
  decide +kernel
def t21192 : CertTree := (.dual 9 [(1,p 0x1529492a520e4c831439882c518828c2)] [])
theorem t21192_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,5,0,6,0] [] [] t21192 = true := by
  decide +kernel
def t21191 : CertTree := (.dual 10000 [(385,p 0x1529492a520e4cf1ca40e51852882942),(1153,p 0x54a524a9283913462902946),(385,p 0xa528318c),(4615,p 0x5294)] [])
theorem t21191_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,5,0,6,0] [] [] t21191 = true := by
  decide +kernel
def t21190 : CertTree := (.dual 30 [(1,p 0x2a529254a41caa2394834518828c2),(2,p 0x2a529254a41c89e31482c418820c2),(2,p 0xa94a48a42079a29481c318818c2),(1,p 0x1529491a294a),(9,p 0x5294)] [])
theorem t21190_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,5,0,6,0] [7] [] t21190 = true := by
  decide +kernel
def t21189 : CertTree := (.branch false t43425 [(2,t43426),(4,t43427),(5,t43428),(8,t43429)])
theorem t21189_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,5,6,0,7] [] [] t21189 = true := by
  dsimp only [t21189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43425_ok,t43426_ok,t43427_ok,t43428_ok,t43429_ok]
  decide +kernel
def t21188 : CertTree := (.branch false t43420 [(2,t43421),(4,t43422),(5,t43423),(9,t43424)])
theorem t21188_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,5,6,7,0] [] [] t21188 = true := by
  dsimp only [t21188, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43420_ok,t43421_ok,t43422_ok,t43423_ok,t43424_ok]
  decide +kernel
def t21187 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21187_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,5,6,0,0] [] [] t21187 = true := by
  decide +kernel
def t21186 : CertTree := (.dual 9 [(1,p 0x1554a4a0524e4c831439882c518828c2),(2,p 0x2a4a52)] [])
theorem t21186_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,5,6,0,0] [] [] t21186 = true := by
  decide +kernel
def t21185 : CertTree := (.conflictDup 0 3 6 8)
theorem t21185_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,5,6,0,0] [] [] t21185 = true := by
  decide +kernel
def t21184 : CertTree := (.dual 30 [(1,p 0x2aa94940a49caa2394834518828c2),(2,p 0x2aa94940a49c89e31482c418820c2),(2,p 0x1554a4a079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t21184_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,5,6,0,0] [7] [] t21184 = true := by
  decide +kernel
def t21183 : CertTree := (.branch false t43415 [(2,t43416),(4,t43417),(7,t43418),(8,t43419)])
theorem t21183_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,5,0,0,7] [] [] t21183 = true := by
  dsimp only [t21183, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43415_ok,t43416_ok,t43417_ok,t43418_ok,t43419_ok]
  decide +kernel
def t21182 : CertTree := (.branch false t43410 [(2,t43411),(4,t43412),(7,t43413),(9,t43414)])
theorem t21182_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,5,0,7,0] [] [] t21182 = true := by
  dsimp only [t21182, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43410_ok,t43411_ok,t43412_ok,t43413_ok,t43414_ok]
  decide +kernel
def t21181 : CertTree := (.dual 10002 [(833,p 0x1554a4a0524e252622394824418820c2),(834,p 0xaaa525025271e314824418820c2)] [])
theorem t21181_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,5,7,0,0] [] [] t21181 = true := by
  decide +kernel
def t21180 : CertTree := (.dual 10 [(1,p 0xaaaa94838a418420a34518828c2),(2,p 0x2a4a52)] [])
theorem t21180_ok : checkTreeNode 11 72 8 [1,3,0,2,7,6,5,0,0,0] [] [] t21180 = true := by
  decide +kernel
def t21179 : CertTree := (.conflictDup 0 3 5 7)
theorem t21179_ok : checkTreeNode 11 72 8 [1,3,7,2,0,6,5,0,0,0] [] [] t21179 = true := by
  decide +kernel
def t21178 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t21178_ok : checkTreeNode 11 72 8 [1,3,0,2,0,6,5,0,0,0] [7] [] t21178 = true := by
  decide +kernel
def t7856 : CertTree := (.branch false t21196 [(2,t21197),(4,t21198),(5,t21199),(7,t21200),(8,t21201)])
theorem t7856_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,5,0,0,6] [] [] t7856 = true := by
  dsimp only [t7856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21196_ok,t21197_ok,t21198_ok,t21199_ok,t21200_ok,t21201_ok]
  decide +kernel
def t7855 : CertTree := (.branch false t21190 [(2,t21191),(4,t21192),(5,t21193),(7,t21194),(9,t21195)])
theorem t7855_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,5,0,6,0] [] [] t7855 = true := by
  dsimp only [t7855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21190_ok,t21191_ok,t21192_ok,t21193_ok,t21194_ok,t21195_ok]
  decide +kernel
def t7854 : CertTree := (.branch false t21184 [(2,t21185),(4,t21186),(5,t21187),(8,t21188),(9,t21189)])
theorem t7854_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,5,6,0,0] [] [] t7854 = true := by
  dsimp only [t7854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21184_ok,t21185_ok,t21186_ok,t21187_ok,t21188_ok,t21189_ok]
  decide +kernel
def t7853 : CertTree := (.branch false t21178 [(2,t21179),(4,t21180),(7,t21181),(8,t21182),(9,t21183)])
theorem t7853_ok : checkTreeNode 11 72 7 [1,3,0,2,0,6,5,0,0,0] [] [] t7853 = true := by
  dsimp only [t7853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21178_ok,t21179_ok,t21180_ok,t21181_ok,t21182_ok,t21183_ok]
  decide +kernel
def t7852 : CertTree := (.dual 10000 [(741,p 0x2aaaa520e4c831441882c518828c2),(370,p 0x2aaaa520e44731439882c518828c2),(2593,p 0x2a4a52)] [])
theorem t7852_ok : checkTreeNode 11 72 7 [1,3,0,2,6,0,5,0,0,0] [] [] t7852 = true := by
  decide +kernel
def t7851 : CertTree := (.dual 30 [(1,p 0x2aaaa520e5511ca40c51852882942),(2,p 0xaaaa9483913c62902946),(2,p 0x1554a42079a2948),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t7851_ok : checkTreeNode 11 72 7 [1,3,6,2,0,0,5,0,0,0] [] [] t7851 = true := by
  decide +kernel
def t7850 : CertTree := (.dual 30 [(1,p 0x55554a41caa2394834518828c2),(2,p 0x55554a41c89e31482c418820c2),(2,p 0x1554a42079a29481c318818c2),(1,p 0x1529291a294a),(9,p 0x5294)] [])
theorem t7850_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,5,0,0,0] [6] [] t7850 = true := by
  decide +kernel
def t2260 : CertTree := (.branch false t7850 [(2,t7851),(4,t7852),(5,t7853),(7,t7854),(8,t7855),(9,t7856)])
theorem t2260_ok : checkTreeNode 11 72 6 [1,3,0,2,0,0,5,0,0,0] [] [] t2260 = true := by
  dsimp only [t2260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7850_ok,t7851_ok,t7852_ok,t7853_ok,t7854_ok,t7855_ok,t7856_ok]
  decide +kernel
end Pure11L72
