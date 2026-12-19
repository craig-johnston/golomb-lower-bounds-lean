import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228972 : CertTree := (.conflictDup 3 5 6 9)
theorem t228972_ok : checkTreeNode 11 72 17 [1,6,8,12,10,9,4,16,2,3] [11] [] t228972 = true := by
  decide +kernel
def t228971 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t228971_ok : checkTreeNode 11 72 17 [1,6,8,12,10,9,4,0,2,3] [16,11] [] t228971 = true := by
  decide +kernel
def t226730 : CertTree := (.branch false t228971 [(7,t228972)])
theorem t226730_ok : checkTreeNode 11 72 16 [1,6,8,12,10,9,4,0,2,3] [11] [] t226730 = true := by
  dsimp only [t226730, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228971_ok,t228972_ok]
  decide +kernel
def t222338 : CertTree := (.conflictDup 1 3 6 10)
theorem t222338_ok : checkTreeNode 11 72 15 [1,6,14,9,10,8,4,11,2,3] [] [] t222338 = true := by
  decide +kernel
def t222337 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222337_ok : checkTreeNode 11 72 15 [1,6,0,9,10,8,4,11,2,3] [14] [] t222337 = true := by
  decide +kernel
def t222336 : CertTree := (.conflictDup 0 3 7 9)
theorem t222336_ok : checkTreeNode 11 72 15 [1,6,9,11,10,8,4,14,2,3] [13] [] t222336 = true := by
  decide +kernel
def t222335 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t222335_ok : checkTreeNode 11 72 15 [1,6,9,11,10,8,4,0,2,3] [14,13] [] t222335 = true := by
  decide +kernel
def t222334 : CertTree := (.advance 0 3 t226730)
theorem t222334_ok : checkTreeNode 11 72 15 [1,6,8,12,10,9,4,0,2,3] [11] [] t222334 = true := by
  dsimp only [t222334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226730_ok]
  decide +kernel
def t222333 : CertTree := (.conflictDup 0 3 6 9)
theorem t222333_ok : checkTreeNode 11 72 15 [1,9,12,7,13,4,14,6,2,3] [] [] t222333 = true := by
  decide +kernel
def t222332 : CertTree := (.dual 1 [] [])
theorem t222332_ok : checkTreeNode 11 72 15 [1,9,12,7,13,4,0,6,2,3] [14] [] t222332 = true := by
  decide +kernel
def t212153 : CertTree := (.conflictDup 3 5 6 9)
theorem t212153_ok : checkTreeNode 11 72 14 [1,6,0,10,9,8,4,13,2,3] [11] [] t212153 = true := by
  decide +kernel
def t212152 : CertTree := (.conflictDup 1 3 3 5)
theorem t212152_ok : checkTreeNode 11 72 14 [1,6,13,10,9,8,4,0,2,3] [11] [] t212152 = true := by
  decide +kernel
def t212151 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212151_ok : checkTreeNode 11 72 14 [1,6,0,10,9,8,4,0,2,3] [13,11] [] t212151 = true := by
  decide +kernel
def t212150 : CertTree := (.branch false t222337 [(2,t222338)])
theorem t212150_ok : checkTreeNode 11 72 14 [1,6,0,9,10,8,4,11,2,3] [] [] t212150 = true := by
  dsimp only [t212150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222337_ok,t222338_ok]
  decide +kernel
def t212149 : CertTree := (.conflictDup 4 6 7 10)
theorem t212149_ok : checkTreeNode 11 72 14 [1,6,0,9,10,8,4,13,2,3] [11] [] t212149 = true := by
  decide +kernel
def t212148 : CertTree := (.conflictDup 2 4 4 7)
theorem t212148_ok : checkTreeNode 11 72 14 [1,6,13,9,10,8,4,0,2,3] [11] [] t212148 = true := by
  decide +kernel
def t212147 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t212147_ok : checkTreeNode 11 72 14 [1,6,0,9,10,8,4,0,2,3] [13,11] [] t212147 = true := by
  decide +kernel
def t212146 : CertTree := (.conflictDup 4 6 7 10)
theorem t212146_ok : checkTreeNode 11 72 14 [1,6,9,11,10,8,4,13,2,3] [] [] t212146 = true := by
  decide +kernel
def t212145 : CertTree := (.branch false t222335 [(7,t222336)])
theorem t212145_ok : checkTreeNode 11 72 14 [1,6,9,11,10,8,4,0,2,3] [13] [] t212145 = true := by
  dsimp only [t212145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222335_ok,t222336_ok]
  decide +kernel
def t212144 : CertTree := (.conflictDup 4 6 7 10)
theorem t212144_ok : checkTreeNode 11 72 14 [1,6,9,11,8,10,4,13,2,3] [12] [] t212144 = true := by
  decide +kernel
def t212143 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212143_ok : checkTreeNode 11 72 14 [1,6,9,11,8,10,4,0,2,3] [13,12] [] t212143 = true := by
  decide +kernel
def t212142 : CertTree := (.conflictDup 4 6 7 10)
theorem t212142_ok : checkTreeNode 11 72 14 [1,6,9,12,8,10,4,13,2,3] [11] [] t212142 = true := by
  decide +kernel
def t212141 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212141_ok : checkTreeNode 11 72 14 [1,6,9,12,8,10,4,0,2,3] [13,11] [] t212141 = true := by
  decide +kernel
def t212140 : CertTree := (.conflictDup 1 3 7 9)
theorem t212140_ok : checkTreeNode 11 72 14 [1,6,9,8,11,10,4,13,2,3] [12] [] t212140 = true := by
  decide +kernel
def t212139 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212139_ok : checkTreeNode 11 72 14 [1,6,9,8,11,10,4,0,2,3] [13,12] [] t212139 = true := by
  decide +kernel
def t212138 : CertTree := (.advance 1 3 t222334)
theorem t212138_ok : checkTreeNode 11 72 14 [1,6,8,12,10,9,4,0,2,3] [11] [] t212138 = true := by
  dsimp only [t212138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222334_ok]
  decide +kernel
def t212137 : CertTree := (.conflictDup 3 5 6 9)
theorem t212137_ok : checkTreeNode 11 72 14 [1,9,0,7,13,4,12,6,2,3] [] [] t212137 = true := by
  decide +kernel
def t212136 : CertTree := (.conflictDup 0 3 6 10)
theorem t212136_ok : checkTreeNode 11 72 14 [1,9,13,7,0,4,12,6,2,3] [] [] t212136 = true := by
  decide +kernel
def t212135 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t212135_ok : checkTreeNode 11 72 14 [1,9,0,7,0,4,12,6,2,3] [13] [] t212135 = true := by
  decide +kernel
def t212134 : CertTree := (.conflictDup 3 5 6 8)
theorem t212134_ok : checkTreeNode 11 72 14 [1,9,0,7,12,4,13,6,2,3] [] [] t212134 = true := by
  decide +kernel
def t212133 : CertTree := (.conflictDup 0 3 3 6)
theorem t212133_ok : checkTreeNode 11 72 14 [1,9,13,7,12,4,0,6,2,3] [] [] t212133 = true := by
  decide +kernel
def t212132 : CertTree := (.dual 5 [(1,p 0x2641cc24318818c2)] [])
theorem t212132_ok : checkTreeNode 11 72 14 [1,9,0,7,12,4,0,6,2,3] [13] [] t212132 = true := by
  decide +kernel
def t212131 : CertTree := (.conflictDup 1 3 6 9)
theorem t212131_ok : checkTreeNode 11 72 14 [1,9,12,7,0,4,13,6,2,3] [] [] t212131 = true := by
  decide +kernel
def t212130 : CertTree := (.branch false t222332 [(6,t222333)])
theorem t212130_ok : checkTreeNode 11 72 14 [1,9,12,7,13,4,0,6,2,3] [] [] t212130 = true := by
  dsimp only [t212130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222332_ok,t222333_ok]
  decide +kernel
def t212129 : CertTree := (.dual 1 [] [])
theorem t212129_ok : checkTreeNode 11 72 14 [1,9,12,7,0,4,0,6,2,3] [13] [] t212129 = true := by
  decide +kernel
def t212128 : CertTree := (.conflictDup 2 4 6 8)
theorem t212128_ok : checkTreeNode 11 72 14 [1,9,7,12,0,4,13,6,2,3] [] [] t212128 = true := by
  decide +kernel
def t212127 : CertTree := (.conflictDup 0 3 4 6)
theorem t212127_ok : checkTreeNode 11 72 14 [1,9,7,12,13,4,0,6,2,3] [] [] t212127 = true := by
  decide +kernel
def t212126 : CertTree := (.dual 1 [] [])
theorem t212126_ok : checkTreeNode 11 72 14 [1,9,7,12,0,4,0,6,2,3] [13] [] t212126 = true := by
  decide +kernel
def t191974 : CertTree := (.branch false t212151 [(2,t212152),(7,t212153)])
theorem t191974_ok : checkTreeNode 11 72 13 [1,6,0,10,9,8,4,0,2,3] [11] [] t191974 = true := by
  dsimp only [t191974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212151_ok,t212152_ok,t212153_ok]
  decide +kernel
def t191973 : CertTree := (.advance 7 9 t212150)
theorem t191973_ok : checkTreeNode 11 72 13 [1,6,0,9,10,8,4,11,2,3] [] [] t191973 = true := by
  dsimp only [t191973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212150_ok]
  decide +kernel
def t191972 : CertTree := (.branch false t212147 [(2,t212148),(7,t212149)])
theorem t191972_ok : checkTreeNode 11 72 13 [1,6,0,9,10,8,4,0,2,3] [11] [] t191972 = true := by
  dsimp only [t191972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212147_ok,t212148_ok,t212149_ok]
  decide +kernel
def t191971 : CertTree := (.branch false t212145 [(7,t212146)])
theorem t191971_ok : checkTreeNode 11 72 13 [1,6,9,11,10,8,4,0,2,3] [] [] t191971 = true := by
  dsimp only [t191971, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212145_ok,t212146_ok]
  decide +kernel
def t191970 : CertTree := (.conflictDup 4 6 7 10)
theorem t191970_ok : checkTreeNode 11 72 13 [1,6,0,10,8,9,4,12,2,3] [11] [] t191970 = true := by
  decide +kernel
def t191969 : CertTree := (.conflictDup 1 3 3 5)
theorem t191969_ok : checkTreeNode 11 72 13 [1,6,12,10,8,9,4,0,2,3] [11] [] t191969 = true := by
  decide +kernel
def t191968 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191968_ok : checkTreeNode 11 72 13 [1,6,0,10,8,9,4,0,2,3] [12,11] [] t191968 = true := by
  decide +kernel
def t191967 : CertTree := (.conflictDup 3 5 7 10)
theorem t191967_ok : checkTreeNode 11 72 13 [1,6,0,9,8,10,4,12,2,3] [11] [] t191967 = true := by
  decide +kernel
def t191966 : CertTree := (.conflictDup 1 3 4 6)
theorem t191966_ok : checkTreeNode 11 72 13 [1,6,12,9,8,10,4,0,2,3] [11] [] t191966 = true := by
  decide +kernel
def t191965 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191965_ok : checkTreeNode 11 72 13 [1,6,0,9,8,10,4,0,2,3] [12,11] [] t191965 = true := by
  decide +kernel
def t191964 : CertTree := (.conflictDup 3 5 7 10)
theorem t191964_ok : checkTreeNode 11 72 13 [1,6,0,9,8,11,4,12,2,3] [10] [] t191964 = true := by
  decide +kernel
def t191963 : CertTree := (.conflictDup 0 3 4 6)
theorem t191963_ok : checkTreeNode 11 72 13 [1,6,12,9,8,11,4,0,2,3] [10] [] t191963 = true := by
  decide +kernel
def t191962 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191962_ok : checkTreeNode 11 72 13 [1,6,0,9,8,11,4,0,2,3] [12,10] [] t191962 = true := by
  decide +kernel
def t191961 : CertTree := (.conflictDup 5 7 7 9)
theorem t191961_ok : checkTreeNode 11 72 13 [1,6,9,11,8,10,4,12,2,3] [] [] t191961 = true := by
  decide +kernel
def t191960 : CertTree := (.branch false t212143 [(7,t212144)])
theorem t191960_ok : checkTreeNode 11 72 13 [1,6,9,11,8,10,4,0,2,3] [12] [] t191960 = true := by
  dsimp only [t191960, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212143_ok,t212144_ok]
  decide +kernel
def t191959 : CertTree := (.conflictDup 5 7 7 9)
theorem t191959_ok : checkTreeNode 11 72 13 [1,6,9,0,8,10,4,12,2,3] [11] [] t191959 = true := by
  decide +kernel
def t191958 : CertTree := (.branch false t212141 [(7,t212142)])
theorem t191958_ok : checkTreeNode 11 72 13 [1,6,9,12,8,10,4,0,2,3] [11] [] t191958 = true := by
  dsimp only [t191958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212141_ok,t212142_ok]
  decide +kernel
def t191957 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t191957_ok : checkTreeNode 11 72 13 [1,6,9,0,8,10,4,0,2,3] [12,11] [] t191957 = true := by
  decide +kernel
def t191956 : CertTree := (.conflictDup 3 5 6 9)
theorem t191956_ok : checkTreeNode 11 72 13 [1,6,9,10,8,0,4,12,2,3] [11] [] t191956 = true := by
  decide +kernel
def t191955 : CertTree := (.conflictDup 0 3 5 7)
theorem t191955_ok : checkTreeNode 11 72 13 [1,6,9,10,8,12,4,0,2,3] [11] [] t191955 = true := by
  decide +kernel
def t191954 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t191954_ok : checkTreeNode 11 72 13 [1,6,9,10,8,0,4,0,2,3] [12,11] [] t191954 = true := by
  decide +kernel
def t191953 : CertTree := (.conflictDup 3 5 6 9)
theorem t191953_ok : checkTreeNode 11 72 13 [1,6,0,8,10,9,4,12,2,3] [11] [] t191953 = true := by
  decide +kernel
def t191952 : CertTree := (.conflictDup 0 3 4 6)
theorem t191952_ok : checkTreeNode 11 72 13 [1,6,12,8,10,9,4,0,2,3] [11] [] t191952 = true := by
  decide +kernel
def t191951 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191951_ok : checkTreeNode 11 72 13 [1,6,0,8,10,9,4,0,2,3] [12,11] [] t191951 = true := by
  decide +kernel
def t191950 : CertTree := (.conflictDup 0 3 7 10)
theorem t191950_ok : checkTreeNode 11 72 13 [1,6,10,8,0,9,4,12,2,3] [11] [] t191950 = true := by
  decide +kernel
def t191949 : CertTree := (.conflictDup 0 4 4 7)
theorem t191949_ok : checkTreeNode 11 72 13 [1,6,10,8,12,9,4,0,2,3] [11] [] t191949 = true := by
  decide +kernel
def t191948 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191948_ok : checkTreeNode 11 72 13 [1,6,10,8,0,9,4,0,2,3] [12,11] [] t191948 = true := by
  decide +kernel
def t191947 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t191947_ok : checkTreeNode 11 72 13 [1,6,0,8,11,9,4,12,2,3] [10] [] t191947 = true := by
  decide +kernel
def t191946 : CertTree := (.conflictDup 2 4 4 6)
theorem t191946_ok : checkTreeNode 11 72 13 [1,6,12,8,11,9,4,0,2,3] [10] [] t191946 = true := by
  decide +kernel
def t191945 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191945_ok : checkTreeNode 11 72 13 [1,6,0,8,11,9,4,0,2,3] [12,10] [] t191945 = true := by
  decide +kernel
def t191944 : CertTree := (.conflictDup 1 3 7 10)
theorem t191944_ok : checkTreeNode 11 72 13 [1,6,11,8,0,9,4,12,2,3] [10] [] t191944 = true := by
  decide +kernel
def t191943 : CertTree := (.conflictDup 1 4 4 7)
theorem t191943_ok : checkTreeNode 11 72 13 [1,6,11,8,12,9,4,0,2,3] [10] [] t191943 = true := by
  decide +kernel
def t191942 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t191942_ok : checkTreeNode 11 72 13 [1,6,11,8,0,9,4,0,2,3] [12,10] [] t191942 = true := by
  decide +kernel
def t191941 : CertTree := (.conflictDup 3 5 7 10)
theorem t191941_ok : checkTreeNode 11 72 13 [1,6,0,8,9,10,4,12,2,3] [11] [] t191941 = true := by
  decide +kernel
def t191940 : CertTree := (.conflictDup 0 3 4 6)
theorem t191940_ok : checkTreeNode 11 72 13 [1,6,12,8,9,10,4,0,2,3] [11] [] t191940 = true := by
  decide +kernel
def t191939 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191939_ok : checkTreeNode 11 72 13 [1,6,0,8,9,10,4,0,2,3] [12,11] [] t191939 = true := by
  decide +kernel
def t191938 : CertTree := (.conflictDup 3 5 7 10)
theorem t191938_ok : checkTreeNode 11 72 13 [1,6,0,8,9,11,4,12,2,3] [10] [] t191938 = true := by
  decide +kernel
def t191937 : CertTree := (.conflictDup 2 4 4 6)
theorem t191937_ok : checkTreeNode 11 72 13 [1,6,12,8,9,11,4,0,2,3] [10] [] t191937 = true := by
  decide +kernel
def t191936 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t191936_ok : checkTreeNode 11 72 13 [1,6,0,8,9,11,4,0,2,3] [12,10] [] t191936 = true := by
  decide +kernel
def t191935 : CertTree := (.conflictDup 2 4 7 10)
theorem t191935_ok : checkTreeNode 11 72 13 [1,6,9,8,11,10,4,12,2,3] [] [] t191935 = true := by
  decide +kernel
def t191934 : CertTree := (.branch false t212139 [(7,t212140)])
theorem t191934_ok : checkTreeNode 11 72 13 [1,6,9,8,11,10,4,0,2,3] [12] [] t191934 = true := by
  dsimp only [t191934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212139_ok,t212140_ok]
  decide +kernel
def t191933 : CertTree := (.conflictDup 1 3 7 9)
theorem t191933_ok : checkTreeNode 11 72 13 [1,6,8,0,10,9,4,12,2,3] [11] [] t191933 = true := by
  decide +kernel
def t191932 : CertTree := (.advance 5 7 t212138)
theorem t191932_ok : checkTreeNode 11 72 13 [1,6,8,12,10,9,4,0,2,3] [11] [] t191932 = true := by
  dsimp only [t191932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212138_ok]
  decide +kernel
def t191931 : CertTree := (.dual 30 [(1,p 0x15290714830841478c41852082902),(2,p 0xa94838841868a41842082102),(2,p 0xa4202908),(1,p 0x2108)] [])
theorem t191931_ok : checkTreeNode 11 72 13 [1,6,8,0,10,9,4,0,2,3] [12,11] [] t191931 = true := by
  decide +kernel
def t191930 : CertTree := (.conflictDup 3 6 6 9)
theorem t191930_ok : checkTreeNode 11 72 13 [1,0,10,7,9,4,12,6,2,3] [] [] t191930 = true := by
  decide +kernel
def t191929 : CertTree := (.conflictDup 0 2 4 6)
theorem t191929_ok : checkTreeNode 11 72 13 [1,12,10,7,9,4,0,6,2,3] [] [] t191929 = true := by
  decide +kernel
def t191928 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t191928_ok : checkTreeNode 11 72 13 [1,0,10,7,9,4,0,6,2,3] [12] [] t191928 = true := by
  decide +kernel
def t191927 : CertTree := (.conflictDup 2 4 5 7)
theorem t191927_ok : checkTreeNode 11 72 13 [1,0,9,7,10,4,12,6,2,3] [] [] t191927 = true := by
  decide +kernel
def t191926 : CertTree := (.conflictDup 1 3 3 6)
theorem t191926_ok : checkTreeNode 11 72 13 [1,12,9,7,10,4,0,6,2,3] [] [] t191926 = true := by
  decide +kernel
def t191925 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t191925_ok : checkTreeNode 11 72 13 [1,0,9,7,10,4,0,6,2,3] [12] [] t191925 = true := by
  decide +kernel
def t191924 : CertTree := (.branch false t212135 [(2,t212136),(4,t212137)])
theorem t191924_ok : checkTreeNode 11 72 13 [1,9,0,7,0,4,12,6,2,3] [] [] t191924 = true := by
  dsimp only [t191924, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212135_ok,t212136_ok,t212137_ok]
  decide +kernel
def t191923 : CertTree := (.branch false t212132 [(2,t212133),(6,t212134)])
theorem t191923_ok : checkTreeNode 11 72 13 [1,9,0,7,12,4,0,6,2,3] [] [] t191923 = true := by
  dsimp only [t191923, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212132_ok,t212133_ok,t212134_ok]
  decide +kernel
def t191922 : CertTree := (.branch false t212129 [(4,t212130),(6,t212131)])
theorem t191922_ok : checkTreeNode 11 72 13 [1,9,12,7,0,4,0,6,2,3] [] [] t191922 = true := by
  dsimp only [t191922, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212129_ok,t212130_ok,t212131_ok]
  decide +kernel
def t191921 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t191921_ok : checkTreeNode 11 72 13 [1,9,0,7,0,4,0,6,2,3] [12] [] t191921 = true := by
  decide +kernel
def t191920 : CertTree := (.conflictDup 3 6 6 10)
theorem t191920_ok : checkTreeNode 11 72 13 [1,0,7,10,9,4,12,6,2,3] [] [] t191920 = true := by
  decide +kernel
def t191919 : CertTree := (.conflictDup 0 2 4 6)
theorem t191919_ok : checkTreeNode 11 72 13 [1,12,7,10,9,4,0,6,2,3] [] [] t191919 = true := by
  decide +kernel
def t191918 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t191918_ok : checkTreeNode 11 72 13 [1,0,7,10,9,4,0,6,2,3] [12] [] t191918 = true := by
  decide +kernel
def t191917 : CertTree := (.conflictDup 3 6 6 10)
theorem t191917_ok : checkTreeNode 11 72 13 [1,0,7,9,10,4,12,6,2,3] [] [] t191917 = true := by
  decide +kernel
def t191916 : CertTree := (.conflictDup 1 3 3 5)
theorem t191916_ok : checkTreeNode 11 72 13 [1,12,7,9,10,4,0,6,2,3] [] [] t191916 = true := by
  decide +kernel
def t191915 : CertTree := (.dual 9998 [(833,p 0x2a51cc1ce5122082),(2500,p 0x1ce70a1082)] [])
theorem t191915_ok : checkTreeNode 11 72 13 [1,0,7,9,10,4,0,6,2,3] [12] [] t191915 = true := by
  decide +kernel
def t191914 : CertTree := (.conflictDup 1 3 5 7)
theorem t191914_ok : checkTreeNode 11 72 13 [1,9,7,0,0,4,12,6,2,3] [] [] t191914 = true := by
  decide +kernel
def t191913 : CertTree := (.conflictDup 1 3 4 6)
theorem t191913_ok : checkTreeNode 11 72 13 [1,9,7,0,12,4,0,6,2,3] [] [] t191913 = true := by
  decide +kernel
def t191912 : CertTree := (.branch false t212126 [(4,t212127),(6,t212128)])
theorem t191912_ok : checkTreeNode 11 72 13 [1,9,7,12,0,4,0,6,2,3] [] [] t191912 = true := by
  dsimp only [t191912, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212126_ok,t212127_ok,t212128_ok]
  decide +kernel
def t191911 : CertTree := (.dual 1 [(1,p 0x1ce7162108)] [])
theorem t191911_ok : checkTreeNode 11 72 13 [1,9,7,0,0,4,0,6,2,3] [12] [] t191911 = true := by
  decide +kernel
def t162620 : CertTree := (.conflictDup 4 6 6 9)
theorem t162620_ok : checkTreeNode 11 72 12 [1,6,0,10,9,8,4,11,2,3] [] [] t162620 = true := by
  decide +kernel
def t162619 : CertTree := (.conflictDup 2 4 4 7)
theorem t162619_ok : checkTreeNode 11 72 12 [1,6,11,10,9,8,4,0,2,3] [] [] t162619 = true := by
  decide +kernel
def t162618 : CertTree := (.advance 5 7 t191974)
theorem t162618_ok : checkTreeNode 11 72 12 [1,6,0,10,9,8,4,0,2,3] [11] [] t162618 = true := by
  dsimp only [t162618, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191974_ok]
  decide +kernel
def t162617 : CertTree := (.advance 5 7 t191973)
theorem t162617_ok : checkTreeNode 11 72 12 [1,6,0,9,10,8,4,11,2,3] [] [] t162617 = true := by
  dsimp only [t162617, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191973_ok]
  decide +kernel
def t162616 : CertTree := (.conflictDup 0 3 4 6)
theorem t162616_ok : checkTreeNode 11 72 12 [1,6,11,9,10,8,4,0,2,3] [] [] t162616 = true := by
  decide +kernel
def t162615 : CertTree := (.advance 5 7 t191972)
theorem t162615_ok : checkTreeNode 11 72 12 [1,6,0,9,10,8,4,0,2,3] [11] [] t162615 = true := by
  dsimp only [t162615, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191972_ok]
  decide +kernel
def t162614 : CertTree := (.conflictDup 1 3 7 10)
theorem t162614_ok : checkTreeNode 11 72 12 [1,6,10,9,0,8,4,11,2,3] [] [] t162614 = true := by
  decide +kernel
def t162613 : CertTree := (.conflictDup 2 4 4 6)
theorem t162613_ok : checkTreeNode 11 72 12 [1,6,10,9,11,8,4,0,2,3] [] [] t162613 = true := by
  decide +kernel
def t162612 : CertTree := (.dual 8 [(1,p 0x2a520e25061e2948),(4,p 0x294a)] [])
theorem t162612_ok : checkTreeNode 11 72 12 [1,6,10,9,0,8,4,0,2,3] [11] [] t162612 = true := by
  decide +kernel
def t162611 : CertTree := (.conflictDup 0 3 7 10)
theorem t162611_ok : checkTreeNode 11 72 12 [1,6,9,0,10,8,4,11,2,3] [] [] t162611 = true := by
  decide +kernel
def t162610 : CertTree := (.advance 5 7 t191971)
theorem t162610_ok : checkTreeNode 11 72 12 [1,6,9,11,10,8,4,0,2,3] [] [] t162610 = true := by
  dsimp only [t162610, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191971_ok]
  decide +kernel
def t162609 : CertTree := (.dual 10002 [(1667,p 0x152907162106),(5000,p 0x2108)] [])
theorem t162609_ok : checkTreeNode 11 72 12 [1,6,9,0,10,8,4,0,2,3] [11] [] t162609 = true := by
  decide +kernel
def t162608 : CertTree := (.conflictDup 0 3 7 10)
theorem t162608_ok : checkTreeNode 11 72 12 [1,6,9,10,0,8,4,11,2,3] [] [] t162608 = true := by
  decide +kernel
def t162607 : CertTree := (.conflictDup 2 4 4 6)
theorem t162607_ok : checkTreeNode 11 72 12 [1,6,9,10,11,8,4,0,2,3] [] [] t162607 = true := by
  decide +kernel
def t162606 : CertTree := (.dual 8 [(1,p 0x2a520e25061e2948),(4,p 0x294a)] [])
theorem t162606_ok : checkTreeNode 11 72 12 [1,6,9,10,0,8,4,0,2,3] [11] [] t162606 = true := by
  decide +kernel
def t162605 : CertTree := (.conflictDup 5 7 7 9)
theorem t162605_ok : checkTreeNode 11 72 12 [1,6,0,10,8,9,4,11,2,3] [] [] t162605 = true := by
  decide +kernel
def t162604 : CertTree := (.conflictDup 2 4 4 7)
theorem t162604_ok : checkTreeNode 11 72 12 [1,6,11,10,8,9,4,0,2,3] [] [] t162604 = true := by
  decide +kernel
def t162603 : CertTree := (.branch false t191968 [(2,t191969),(7,t191970)])
theorem t162603_ok : checkTreeNode 11 72 12 [1,6,0,10,8,9,4,0,2,3] [11] [] t162603 = true := by
  dsimp only [t162603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191968_ok,t191969_ok,t191970_ok]
  decide +kernel
def t162602 : CertTree := (.conflictDup 5 7 7 10)
theorem t162602_ok : checkTreeNode 11 72 12 [1,6,0,9,8,11,4,10,2,3] [] [] t162602 = true := by
  decide +kernel
def t162601 : CertTree := (.conflictDup 1 3 3 5)
theorem t162601_ok : checkTreeNode 11 72 12 [1,6,11,9,8,0,4,10,2,3] [] [] t162601 = true := by
  decide +kernel
def t162600 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t162600_ok : checkTreeNode 11 72 12 [1,6,0,9,8,0,4,10,2,3] [11] [] t162600 = true := by
  decide +kernel
def t162599 : CertTree := (.conflictDup 3 5 6 9)
theorem t162599_ok : checkTreeNode 11 72 12 [1,6,0,9,8,10,4,11,2,3] [] [] t162599 = true := by
  decide +kernel
def t162598 : CertTree := (.conflictDup 0 3 4 6)
theorem t162598_ok : checkTreeNode 11 72 12 [1,6,11,9,8,10,4,0,2,3] [] [] t162598 = true := by
  decide +kernel
def t162597 : CertTree := (.branch false t191965 [(2,t191966),(7,t191967)])
theorem t162597_ok : checkTreeNode 11 72 12 [1,6,0,9,8,10,4,0,2,3] [11] [] t162597 = true := by
  dsimp only [t162597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191965_ok,t191966_ok,t191967_ok]
  decide +kernel
def t162596 : CertTree := (.conflictDup 3 5 6 9)
theorem t162596_ok : checkTreeNode 11 72 12 [1,6,0,9,8,0,4,11,2,3] [10] [] t162596 = true := by
  decide +kernel
def t162595 : CertTree := (.branch false t191962 [(2,t191963),(7,t191964)])
theorem t162595_ok : checkTreeNode 11 72 12 [1,6,0,9,8,11,4,0,2,3] [10] [] t162595 = true := by
  dsimp only [t162595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191962_ok,t191963_ok,t191964_ok]
  decide +kernel
def t162594 : CertTree := (.conflictDup 1 3 3 5)
theorem t162594_ok : checkTreeNode 11 72 12 [1,6,11,9,8,0,4,0,2,3] [10] [] t162594 = true := by
  decide +kernel
def t162593 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162593_ok : checkTreeNode 11 72 12 [1,6,0,9,8,0,4,0,2,3] [11,10] [] t162593 = true := by
  decide +kernel
def t162592 : CertTree := (.conflictDup 0 3 7 10)
theorem t162592_ok : checkTreeNode 11 72 12 [1,6,9,0,8,10,4,11,2,3] [] [] t162592 = true := by
  decide +kernel
def t162591 : CertTree := (.branch false t191960 [(7,t191961)])
theorem t162591_ok : checkTreeNode 11 72 12 [1,6,9,11,8,10,4,0,2,3] [] [] t162591 = true := by
  dsimp only [t162591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191960_ok,t191961_ok]
  decide +kernel
def t162590 : CertTree := (.branch false t191957 [(3,t191958),(7,t191959)])
theorem t162590_ok : checkTreeNode 11 72 12 [1,6,9,0,8,10,4,0,2,3] [11] [] t162590 = true := by
  dsimp only [t162590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191957_ok,t191958_ok,t191959_ok]
  decide +kernel
def t162589 : CertTree := (.conflictDup 0 3 7 10)
theorem t162589_ok : checkTreeNode 11 72 12 [1,6,9,10,8,0,4,11,2,3] [] [] t162589 = true := by
  decide +kernel
def t162588 : CertTree := (.conflictDup 1 3 5 7)
theorem t162588_ok : checkTreeNode 11 72 12 [1,6,9,10,8,11,4,0,2,3] [] [] t162588 = true := by
  decide +kernel
def t162587 : CertTree := (.branch false t191954 [(5,t191955),(7,t191956)])
theorem t162587_ok : checkTreeNode 11 72 12 [1,6,9,10,8,0,4,0,2,3] [11] [] t162587 = true := by
  dsimp only [t162587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191954_ok,t191955_ok,t191956_ok]
  decide +kernel
def t162586 : CertTree := (.conflictDup 3 5 6 10)
theorem t162586_ok : checkTreeNode 11 72 12 [1,6,0,8,11,9,4,10,2,3] [] [] t162586 = true := by
  decide +kernel
def t162585 : CertTree := (.conflictDup 2 4 6 10)
theorem t162585_ok : checkTreeNode 11 72 12 [1,6,11,8,0,9,4,10,2,3] [] [] t162585 = true := by
  decide +kernel
def t162584 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t162584_ok : checkTreeNode 11 72 12 [1,6,0,8,0,9,4,10,2,3] [11] [] t162584 = true := by
  decide +kernel
def t162583 : CertTree := (.conflictDup 5 7 7 9)
theorem t162583_ok : checkTreeNode 11 72 12 [1,6,0,8,10,9,4,11,2,3] [] [] t162583 = true := by
  decide +kernel
def t162582 : CertTree := (.conflictDup 2 4 4 6)
theorem t162582_ok : checkTreeNode 11 72 12 [1,6,11,8,10,9,4,0,2,3] [] [] t162582 = true := by
  decide +kernel
def t162581 : CertTree := (.branch false t191951 [(2,t191952),(7,t191953)])
theorem t162581_ok : checkTreeNode 11 72 12 [1,6,0,8,10,9,4,0,2,3] [11] [] t162581 = true := by
  dsimp only [t162581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191951_ok,t191952_ok,t191953_ok]
  decide +kernel
def t162580 : CertTree := (.conflictDup 1 3 7 10)
theorem t162580_ok : checkTreeNode 11 72 12 [1,6,10,8,0,9,4,11,2,3] [] [] t162580 = true := by
  decide +kernel
def t162579 : CertTree := (.conflictDup 1 4 4 7)
theorem t162579_ok : checkTreeNode 11 72 12 [1,6,10,8,11,9,4,0,2,3] [] [] t162579 = true := by
  decide +kernel
def t162578 : CertTree := (.branch false t191948 [(4,t191949),(7,t191950)])
theorem t162578_ok : checkTreeNode 11 72 12 [1,6,10,8,0,9,4,0,2,3] [11] [] t162578 = true := by
  dsimp only [t162578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191948_ok,t191949_ok,t191950_ok]
  decide +kernel
def t162577 : CertTree := (.conflictDup 5 7 7 9)
theorem t162577_ok : checkTreeNode 11 72 12 [1,6,0,8,0,9,4,11,2,3] [10] [] t162577 = true := by
  decide +kernel
def t162576 : CertTree := (.branch false t191945 [(2,t191946),(7,t191947)])
theorem t162576_ok : checkTreeNode 11 72 12 [1,6,0,8,11,9,4,0,2,3] [10] [] t162576 = true := by
  dsimp only [t162576, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191945_ok,t191946_ok,t191947_ok]
  decide +kernel
def t162575 : CertTree := (.branch false t191942 [(4,t191943),(7,t191944)])
theorem t162575_ok : checkTreeNode 11 72 12 [1,6,11,8,0,9,4,0,2,3] [10] [] t162575 = true := by
  dsimp only [t162575, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191942_ok,t191943_ok,t191944_ok]
  decide +kernel
def t162574 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t162574_ok : checkTreeNode 11 72 12 [1,6,0,8,0,9,4,0,2,3] [11,10] [] t162574 = true := by
  decide +kernel
def t162573 : CertTree := (.conflictDup 5 7 7 10)
theorem t162573_ok : checkTreeNode 11 72 12 [1,6,0,8,9,11,4,10,2,3] [] [] t162573 = true := by
  decide +kernel
def t162572 : CertTree := (.conflictDup 2 4 6 10)
theorem t162572_ok : checkTreeNode 11 72 12 [1,6,11,8,9,0,4,10,2,3] [] [] t162572 = true := by
  decide +kernel
def t162571 : CertTree := (.dual 1 [(1,p 0x631818c6)] [])
theorem t162571_ok : checkTreeNode 11 72 12 [1,6,0,8,9,0,4,10,2,3] [11] [] t162571 = true := by
  decide +kernel
def t162570 : CertTree := (.conflictDup 3 5 6 9)
theorem t162570_ok : checkTreeNode 11 72 12 [1,6,0,8,9,10,4,11,2,3] [] [] t162570 = true := by
  decide +kernel
def t162569 : CertTree := (.conflictDup 2 4 4 6)
theorem t162569_ok : checkTreeNode 11 72 12 [1,6,11,8,9,10,4,0,2,3] [] [] t162569 = true := by
  decide +kernel
def t162568 : CertTree := (.branch false t191939 [(2,t191940),(7,t191941)])
theorem t162568_ok : checkTreeNode 11 72 12 [1,6,0,8,9,10,4,0,2,3] [11] [] t162568 = true := by
  dsimp only [t162568, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191939_ok,t191940_ok,t191941_ok]
  decide +kernel
def t162567 : CertTree := (.conflictDup 3 5 6 9)
theorem t162567_ok : checkTreeNode 11 72 12 [1,6,0,8,9,0,4,11,2,3] [10] [] t162567 = true := by
  decide +kernel
def t162566 : CertTree := (.branch false t191936 [(2,t191937),(7,t191938)])
theorem t162566_ok : checkTreeNode 11 72 12 [1,6,0,8,9,11,4,0,2,3] [10] [] t162566 = true := by
  dsimp only [t162566, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191936_ok,t191937_ok,t191938_ok]
  decide +kernel
def t162565 : CertTree := (.conflictDup 1 3 3 5)
theorem t162565_ok : checkTreeNode 11 72 12 [1,6,11,8,9,0,4,0,2,3] [10] [] t162565 = true := by
  decide +kernel
def t162564 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t162564_ok : checkTreeNode 11 72 12 [1,6,0,8,9,0,4,0,2,3] [11,10] [] t162564 = true := by
  decide +kernel
def t162563 : CertTree := (.conflictDup 0 3 7 10)
theorem t162563_ok : checkTreeNode 11 72 12 [1,6,9,8,0,10,4,11,2,3] [] [] t162563 = true := by
  decide +kernel
def t162562 : CertTree := (.branch false t191934 [(7,t191935)])
theorem t162562_ok : checkTreeNode 11 72 12 [1,6,9,8,11,10,4,0,2,3] [] [] t162562 = true := by
  dsimp only [t162562, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191934_ok,t191935_ok]
  decide +kernel
def t162561 : CertTree := (.dual 6 [(1,p 0x1529071e2948)] [])
theorem t162561_ok : checkTreeNode 11 72 12 [1,6,9,8,0,10,4,0,2,3] [11] [] t162561 = true := by
  decide +kernel
def t162560 : CertTree := (.conflictDup 0 3 7 10)
theorem t162560_ok : checkTreeNode 11 72 12 [1,6,9,8,10,0,4,11,2,3] [] [] t162560 = true := by
  decide +kernel
def t162559 : CertTree := (.conflictDup 1 3 5 7)
theorem t162559_ok : checkTreeNode 11 72 12 [1,6,9,8,10,11,4,0,2,3] [] [] t162559 = true := by
  decide +kernel
def t162558 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162558_ok : checkTreeNode 11 72 12 [1,6,9,8,10,0,4,0,2,3] [11] [] t162558 = true := by
  decide +kernel
def t162557 : CertTree := (.conflictDup 5 7 7 9)
theorem t162557_ok : checkTreeNode 11 72 12 [1,6,8,0,10,9,4,11,2,3] [] [] t162557 = true := by
  decide +kernel
def t162556 : CertTree := (.conflictDup 2 4 4 6)
theorem t162556_ok : checkTreeNode 11 72 12 [1,6,8,11,10,9,4,0,2,3] [] [] t162556 = true := by
  decide +kernel
def t162555 : CertTree := (.branch false t191931 [(3,t191932),(7,t191933)])
theorem t162555_ok : checkTreeNode 11 72 12 [1,6,8,0,10,9,4,0,2,3] [11] [] t162555 = true := by
  dsimp only [t162555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191931_ok,t191932_ok,t191933_ok]
  decide +kernel
def t162554 : CertTree := (.conflictDup 5 7 7 9)
theorem t162554_ok : checkTreeNode 11 72 12 [1,6,8,10,0,9,4,11,2,3] [] [] t162554 = true := by
  decide +kernel
def t162553 : CertTree := (.conflictDup 1 4 4 7)
theorem t162553_ok : checkTreeNode 11 72 12 [1,6,8,10,11,9,4,0,2,3] [] [] t162553 = true := by
  decide +kernel
def t162552 : CertTree := (.dual 6 [(1,p 0x1529071e2948)] [])
theorem t162552_ok : checkTreeNode 11 72 12 [1,6,8,10,0,9,4,0,2,3] [11] [] t162552 = true := by
  decide +kernel
def t162551 : CertTree := (.conflictDup 0 3 6 8)
theorem t162551_ok : checkTreeNode 11 72 12 [1,6,8,10,9,0,4,11,2,3] [] [] t162551 = true := by
  decide +kernel
def t162550 : CertTree := (.conflictDup 0 3 5 7)
theorem t162550_ok : checkTreeNode 11 72 12 [1,6,8,10,9,11,4,0,2,3] [] [] t162550 = true := by
  decide +kernel
def t162549 : CertTree := (.dual 6 [(1,p 0x1529071e398a)] [])
theorem t162549_ok : checkTreeNode 11 72 12 [1,6,8,10,9,0,4,0,2,3] [11] [] t162549 = true := by
  decide +kernel
def t162548 : CertTree := (.conflictDup 2 4 6 9)
theorem t162548_ok : checkTreeNode 11 72 12 [1,6,8,9,10,0,4,11,2,3] [] [] t162548 = true := by
  decide +kernel
def t162547 : CertTree := (.conflictDup 0 3 5 7)
theorem t162547_ok : checkTreeNode 11 72 12 [1,6,8,9,10,11,4,0,2,3] [] [] t162547 = true := by
  decide +kernel
def t162546 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t162546_ok : checkTreeNode 11 72 12 [1,6,8,9,10,0,4,0,2,3] [11] [] t162546 = true := by
  decide +kernel
def t162545 : CertTree := (.branch false t191928 [(1,t191929),(6,t191930)])
theorem t162545_ok : checkTreeNode 11 72 12 [1,0,10,7,9,4,0,6,2,3] [] [] t162545 = true := by
  dsimp only [t162545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191928_ok,t191929_ok,t191930_ok]
  decide +kernel
def t162544 : CertTree := (.branch false t191925 [(1,t191926),(6,t191927)])
theorem t162544_ok : checkTreeNode 11 72 12 [1,0,9,7,10,4,0,6,2,3] [] [] t162544 = true := by
  dsimp only [t162544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191925_ok,t191926_ok,t191927_ok]
  decide +kernel
def t162543 : CertTree := (.branch false t191921 [(2,t191922),(4,t191923),(6,t191924)])
theorem t162543_ok : checkTreeNode 11 72 12 [1,9,0,7,0,4,0,6,2,3] [] [] t162543 = true := by
  dsimp only [t162543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191921_ok,t191922_ok,t191923_ok,t191924_ok]
  decide +kernel
def t162542 : CertTree := (.branch false t191918 [(1,t191919),(6,t191920)])
theorem t162542_ok : checkTreeNode 11 72 12 [1,0,7,10,9,4,0,6,2,3] [] [] t162542 = true := by
  dsimp only [t162542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191918_ok,t191919_ok,t191920_ok]
  decide +kernel
def t162541 : CertTree := (.branch false t191915 [(1,t191916),(6,t191917)])
theorem t162541_ok : checkTreeNode 11 72 12 [1,0,7,9,10,4,0,6,2,3] [] [] t162541 = true := by
  dsimp only [t162541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191915_ok,t191916_ok,t191917_ok]
  decide +kernel
def t162540 : CertTree := (.branch false t191911 [(3,t191912),(4,t191913),(6,t191914)])
theorem t162540_ok : checkTreeNode 11 72 12 [1,9,7,0,0,4,0,6,2,3] [] [] t162540 = true := by
  dsimp only [t162540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t191911_ok,t191912_ok,t191913_ok,t191914_ok]
  decide +kernel
def t126172 : CertTree := (.conflictDup 5 7 7 9)
theorem t126172_ok : checkTreeNode 11 72 11 [1,6,0,0,9,8,4,10,2,3] [] [] t126172 = true := by
  decide +kernel
def t126171 : CertTree := (.branch false t162618 [(2,t162619),(7,t162620)])
theorem t126171_ok : checkTreeNode 11 72 11 [1,6,0,10,9,8,4,0,2,3] [] [] t126171 = true := by
  dsimp only [t126171, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162618_ok,t162619_ok,t162620_ok]
  decide +kernel
def t126170 : CertTree := (.conflictDup 0 3 4 6)
theorem t126170_ok : checkTreeNode 11 72 11 [1,6,10,0,9,8,4,0,2,3] [] [] t126170 = true := by
  decide +kernel
def t126169 : CertTree := (.dual 5 [(1,p 0xa92838b24318818c2),(1,p 0x1218c6)] [])
theorem t126169_ok : checkTreeNode 11 72 11 [1,6,0,0,9,8,4,0,2,3] [10] [] t126169 = true := by
  decide +kernel
def t126168 : CertTree := (.conflictDup 5 7 7 9)
theorem t126168_ok : checkTreeNode 11 72 11 [1,6,0,9,0,8,4,10,2,3] [] [] t126168 = true := by
  decide +kernel
def t126167 : CertTree := (.branch false t162615 [(2,t162616),(7,t162617)])
theorem t126167_ok : checkTreeNode 11 72 11 [1,6,0,9,10,8,4,0,2,3] [] [] t126167 = true := by
  dsimp only [t126167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162615_ok,t162616_ok,t162617_ok]
  decide +kernel
def t126166 : CertTree := (.branch false t162612 [(4,t162613),(7,t162614)])
theorem t126166_ok : checkTreeNode 11 72 11 [1,6,10,9,0,8,4,0,2,3] [] [] t126166 = true := by
  dsimp only [t126166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162612_ok,t162613_ok,t162614_ok]
  decide +kernel
def t126165 : CertTree := (.dual 8 [(1,p 0x2a520e25061e314824418820c2),(2,p 0x529418c6)] [])
theorem t126165_ok : checkTreeNode 11 72 11 [1,6,0,9,0,8,4,0,2,3] [10] [] t126165 = true := by
  decide +kernel
def t126164 : CertTree := (.conflictDup 1 3 7 10)
theorem t126164_ok : checkTreeNode 11 72 11 [1,6,9,0,0,8,4,10,2,3] [] [] t126164 = true := by
  decide +kernel
def t126163 : CertTree := (.branch false t162609 [(3,t162610),(7,t162611)])
theorem t126163_ok : checkTreeNode 11 72 11 [1,6,9,0,10,8,4,0,2,3] [] [] t126163 = true := by
  dsimp only [t126163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162609_ok,t162610_ok,t162611_ok]
  decide +kernel
def t126162 : CertTree := (.branch false t162606 [(4,t162607),(7,t162608)])
theorem t126162_ok : checkTreeNode 11 72 11 [1,6,9,10,0,8,4,0,2,3] [] [] t126162 = true := by
  dsimp only [t126162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162606_ok,t162607_ok,t162608_ok]
  decide +kernel
def t126161 : CertTree := (.dual 4 [(1,p 0x54841c6922106),(2,p 0x162108)] [])
theorem t126161_ok : checkTreeNode 11 72 11 [1,6,9,0,0,8,4,0,2,3] [10] [] t126161 = true := by
  decide +kernel
def t126160 : CertTree := (.conflictDup 5 7 7 10)
theorem t126160_ok : checkTreeNode 11 72 11 [1,6,0,0,8,10,4,9,2,3] [] [] t126160 = true := by
  decide +kernel
def t126159 : CertTree := (.conflictDup 3 5 6 10)
theorem t126159_ok : checkTreeNode 11 72 11 [1,6,0,10,8,0,4,9,2,3] [] [] t126159 = true := by
  decide +kernel
def t126158 : CertTree := (.dual 10000 [(3333,p 0x3463142908),(3334,p 0x63182108)] [])
theorem t126158_ok : checkTreeNode 11 72 11 [1,6,10,0,8,0,4,9,2,3] [] [] t126158 = true := by
  decide +kernel
def t126157 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t126157_ok : checkTreeNode 11 72 11 [1,6,0,0,8,0,4,9,2,3] [10] [] t126157 = true := by
  decide +kernel
def t126156 : CertTree := (.dual 2 [(2,p 0x1218c6)] [])
theorem t126156_ok : checkTreeNode 11 72 11 [1,6,0,0,8,9,4,10,2,3] [] [] t126156 = true := by
  decide +kernel
def t126155 : CertTree := (.branch false t162603 [(2,t162604),(7,t162605)])
theorem t126155_ok : checkTreeNode 11 72 11 [1,6,0,10,8,9,4,0,2,3] [] [] t126155 = true := by
  dsimp only [t126155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162603_ok,t162604_ok,t162605_ok]
  decide +kernel
def t126154 : CertTree := (.conflictDup 0 3 4 6)
theorem t126154_ok : checkTreeNode 11 72 11 [1,6,10,0,8,9,4,0,2,3] [] [] t126154 = true := by
  decide +kernel
def t126153 : CertTree := (.dual 10002 [(1667,p 0xa94838b24318818c2),(3333,p 0x1218c6),(1667,p 0x2108)] [])
theorem t126153_ok : checkTreeNode 11 72 11 [1,6,0,0,8,9,4,0,2,3] [10] [] t126153 = true := by
  decide +kernel
def t126152 : CertTree := (.branch false t162600 [(2,t162601),(5,t162602)])
theorem t126152_ok : checkTreeNode 11 72 11 [1,6,0,9,8,0,4,10,2,3] [] [] t126152 = true := by
  dsimp only [t126152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162600_ok,t162601_ok,t162602_ok]
  decide +kernel
def t126151 : CertTree := (.branch false t162597 [(2,t162598),(7,t162599)])
theorem t126151_ok : checkTreeNode 11 72 11 [1,6,0,9,8,10,4,0,2,3] [] [] t126151 = true := by
  dsimp only [t126151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162597_ok,t162598_ok,t162599_ok]
  decide +kernel
def t126150 : CertTree := (.conflictDup 0 3 3 5)
theorem t126150_ok : checkTreeNode 11 72 11 [1,6,10,9,8,0,4,0,2,3] [] [] t126150 = true := by
  decide +kernel
def t126149 : CertTree := (.branch false t162593 [(2,t162594),(5,t162595),(7,t162596)])
theorem t126149_ok : checkTreeNode 11 72 11 [1,6,0,9,8,0,4,0,2,3] [10] [] t126149 = true := by
  dsimp only [t126149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162593_ok,t162594_ok,t162595_ok,t162596_ok]
  decide +kernel
def t126148 : CertTree := (.conflictDup 1 3 7 10)
theorem t126148_ok : checkTreeNode 11 72 11 [1,6,9,0,8,0,4,10,2,3] [] [] t126148 = true := by
  decide +kernel
def t126147 : CertTree := (.branch false t162590 [(3,t162591),(7,t162592)])
theorem t126147_ok : checkTreeNode 11 72 11 [1,6,9,0,8,10,4,0,2,3] [] [] t126147 = true := by
  dsimp only [t126147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162590_ok,t162591_ok,t162592_ok]
  decide +kernel
def t126146 : CertTree := (.branch false t162587 [(5,t162588),(7,t162589)])
theorem t126146_ok : checkTreeNode 11 72 11 [1,6,9,10,8,0,4,0,2,3] [] [] t126146 = true := by
  dsimp only [t126146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162587_ok,t162588_ok,t162589_ok]
  decide +kernel
def t126145 : CertTree := (.dual 11 [(1,p 0x2a520e3c731458841842082102),(1,p 0xa92838f1cc5162106),(3,p 0x63182108)] [])
theorem t126145_ok : checkTreeNode 11 72 11 [1,6,9,0,8,0,4,0,2,3] [10] [] t126145 = true := by
  decide +kernel
def t126144 : CertTree := (.conflictDup 5 7 7 10)
theorem t126144_ok : checkTreeNode 11 72 11 [1,6,0,8,0,10,4,9,2,3] [] [] t126144 = true := by
  decide +kernel
def t126143 : CertTree := (.conflictDup 3 5 6 10)
theorem t126143_ok : checkTreeNode 11 72 11 [1,6,0,8,10,0,4,9,2,3] [] [] t126143 = true := by
  decide +kernel
def t126142 : CertTree := (.conflictDup 2 4 6 10)
theorem t126142_ok : checkTreeNode 11 72 11 [1,6,10,8,0,0,4,9,2,3] [] [] t126142 = true := by
  decide +kernel
def t126141 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t126141_ok : checkTreeNode 11 72 11 [1,6,0,8,0,0,4,9,2,3] [10] [] t126141 = true := by
  decide +kernel
def t126140 : CertTree := (.branch false t162584 [(2,t162585),(4,t162586)])
theorem t126140_ok : checkTreeNode 11 72 11 [1,6,0,8,0,9,4,10,2,3] [] [] t126140 = true := by
  dsimp only [t126140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162584_ok,t162585_ok,t162586_ok]
  decide +kernel
def t126139 : CertTree := (.branch false t162581 [(2,t162582),(7,t162583)])
theorem t126139_ok : checkTreeNode 11 72 11 [1,6,0,8,10,9,4,0,2,3] [] [] t126139 = true := by
  dsimp only [t126139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162581_ok,t162582_ok,t162583_ok]
  decide +kernel
def t126138 : CertTree := (.branch false t162578 [(4,t162579),(7,t162580)])
theorem t126138_ok : checkTreeNode 11 72 11 [1,6,10,8,0,9,4,0,2,3] [] [] t126138 = true := by
  dsimp only [t126138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162578_ok,t162579_ok,t162580_ok]
  decide +kernel
def t126137 : CertTree := (.branch false t162574 [(2,t162575),(4,t162576),(7,t162577)])
theorem t126137_ok : checkTreeNode 11 72 11 [1,6,0,8,0,9,4,0,2,3] [10] [] t126137 = true := by
  dsimp only [t126137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162574_ok,t162575_ok,t162576_ok,t162577_ok]
  decide +kernel
def t126136 : CertTree := (.branch false t162571 [(2,t162572),(5,t162573)])
theorem t126136_ok : checkTreeNode 11 72 11 [1,6,0,8,9,0,4,10,2,3] [] [] t126136 = true := by
  dsimp only [t126136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162571_ok,t162572_ok,t162573_ok]
  decide +kernel
def t126135 : CertTree := (.branch false t162568 [(2,t162569),(7,t162570)])
theorem t126135_ok : checkTreeNode 11 72 11 [1,6,0,8,9,10,4,0,2,3] [] [] t126135 = true := by
  dsimp only [t126135, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162568_ok,t162569_ok,t162570_ok]
  decide +kernel
def t126134 : CertTree := (.conflictDup 0 3 3 5)
theorem t126134_ok : checkTreeNode 11 72 11 [1,6,10,8,9,0,4,0,2,3] [] [] t126134 = true := by
  decide +kernel
def t126133 : CertTree := (.branch false t162564 [(2,t162565),(5,t162566),(7,t162567)])
theorem t126133_ok : checkTreeNode 11 72 11 [1,6,0,8,9,0,4,0,2,3] [10] [] t126133 = true := by
  dsimp only [t126133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162564_ok,t162565_ok,t162566_ok,t162567_ok]
  decide +kernel
def t126132 : CertTree := (.conflictDup 1 3 7 10)
theorem t126132_ok : checkTreeNode 11 72 11 [1,6,9,8,0,0,4,10,2,3] [] [] t126132 = true := by
  decide +kernel
def t126131 : CertTree := (.branch false t162561 [(4,t162562),(7,t162563)])
theorem t126131_ok : checkTreeNode 11 72 11 [1,6,9,8,0,10,4,0,2,3] [] [] t126131 = true := by
  dsimp only [t126131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162561_ok,t162562_ok,t162563_ok]
  decide +kernel
def t126130 : CertTree := (.branch false t162558 [(5,t162559),(7,t162560)])
theorem t126130_ok : checkTreeNode 11 72 11 [1,6,9,8,10,0,4,0,2,3] [] [] t126130 = true := by
  dsimp only [t126130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162558_ok,t162559_ok,t162560_ok]
  decide +kernel
def t126129 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t126129_ok : checkTreeNode 11 72 11 [1,6,9,8,0,0,4,0,2,3] [10] [] t126129 = true := by
  decide +kernel
def t126128 : CertTree := (.conflictDup 0 3 7 10)
theorem t126128_ok : checkTreeNode 11 72 11 [1,6,8,0,0,9,4,10,2,3] [] [] t126128 = true := by
  decide +kernel
def t126127 : CertTree := (.branch false t162555 [(3,t162556),(7,t162557)])
theorem t126127_ok : checkTreeNode 11 72 11 [1,6,8,0,10,9,4,0,2,3] [] [] t126127 = true := by
  dsimp only [t126127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162555_ok,t162556_ok,t162557_ok]
  decide +kernel
def t126126 : CertTree := (.branch false t162552 [(4,t162553),(7,t162554)])
theorem t126126_ok : checkTreeNode 11 72 11 [1,6,8,10,0,9,4,0,2,3] [] [] t126126 = true := by
  dsimp only [t126126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162552_ok,t162553_ok,t162554_ok]
  decide +kernel
def t126125 : CertTree := (.dual 2 [(1,p 0x2508162108),(1,p 0x162108)] [])
theorem t126125_ok : checkTreeNode 11 72 11 [1,6,8,0,0,9,4,0,2,3] [10] [] t126125 = true := by
  decide +kernel
def t126124 : CertTree := (.conflictDup 0 3 7 10)
theorem t126124_ok : checkTreeNode 11 72 11 [1,6,8,0,9,0,4,10,2,3] [] [] t126124 = true := by
  decide +kernel
def t126123 : CertTree := (.conflictDup 1 3 5 7)
theorem t126123_ok : checkTreeNode 11 72 11 [1,6,8,0,9,10,4,0,2,3] [] [] t126123 = true := by
  decide +kernel
def t126122 : CertTree := (.branch false t162549 [(5,t162550),(7,t162551)])
theorem t126122_ok : checkTreeNode 11 72 11 [1,6,8,10,9,0,4,0,2,3] [] [] t126122 = true := by
  dsimp only [t126122, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162549_ok,t162550_ok,t162551_ok]
  decide +kernel
def t126121 : CertTree := (.dual 6 [(1,p 0x2a520e3c731458a41842082102)] [])
theorem t126121_ok : checkTreeNode 11 72 11 [1,6,8,0,9,0,4,0,2,3] [10] [] t126121 = true := by
  decide +kernel
def t126120 : CertTree := (.conflictDup 0 3 7 10)
theorem t126120_ok : checkTreeNode 11 72 11 [1,6,8,9,0,0,4,10,2,3] [] [] t126120 = true := by
  decide +kernel
def t126119 : CertTree := (.conflictDup 1 3 5 7)
theorem t126119_ok : checkTreeNode 11 72 11 [1,6,8,9,0,10,4,0,2,3] [] [] t126119 = true := by
  decide +kernel
def t126118 : CertTree := (.branch false t162546 [(5,t162547),(7,t162548)])
theorem t126118_ok : checkTreeNode 11 72 11 [1,6,8,9,10,0,4,0,2,3] [] [] t126118 = true := by
  dsimp only [t126118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162546_ok,t162547_ok,t162548_ok]
  decide +kernel
def t126117 : CertTree := (.dual 10003 [(1429,p 0xa9483913c62902946),(1428,p 0x1a294a)] [])
theorem t126117_ok : checkTreeNode 11 72 11 [1,6,8,9,0,0,4,0,2,3] [10] [] t126117 = true := by
  decide +kernel
def t126116 : CertTree := (.conflictDup 3 5 6 8)
theorem t126116_ok : checkTreeNode 11 72 11 [1,0,0,7,9,4,10,6,2,3] [] [] t126116 = true := by
  decide +kernel
def t126115 : CertTree := (.advance 7 10 t162545)
theorem t126115_ok : checkTreeNode 11 72 11 [1,0,10,7,9,4,0,6,2,3] [] [] t126115 = true := by
  dsimp only [t126115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162545_ok]
  decide +kernel
def t126114 : CertTree := (.conflictDup 0 2 7 10)
theorem t126114_ok : checkTreeNode 11 72 11 [1,10,0,7,9,4,0,6,2,3] [] [] t126114 = true := by
  decide +kernel
def t126113 : CertTree := (.dual 8 [(1,p 0xa9073073945922082),(1,p 0x739c38a1082)] [])
theorem t126113_ok : checkTreeNode 11 72 11 [1,0,0,7,9,4,0,6,2,3] [10] [] t126113 = true := by
  decide +kernel
def t126112 : CertTree := (.conflictDup 2 4 6 8)
theorem t126112_ok : checkTreeNode 11 72 11 [1,0,9,7,0,4,10,6,2,3] [] [] t126112 = true := by
  decide +kernel
def t126111 : CertTree := (.advance 7 10 t162544)
theorem t126111_ok : checkTreeNode 11 72 11 [1,0,9,7,10,4,0,6,2,3] [] [] t126111 = true := by
  dsimp only [t126111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162544_ok]
  decide +kernel
def t126110 : CertTree := (.conflictDup 0 2 7 10)
theorem t126110_ok : checkTreeNode 11 72 11 [1,10,9,7,0,4,0,6,2,3] [] [] t126110 = true := by
  decide +kernel
def t126109 : CertTree := (.dual 10004 [(78,p 0x1528e626494818a31a2882),(310,p 0x1524e61e314814a3122082),(620,p 0x1524e61a314814a3122082),(310,p 0x1520e61a314814a3122082),(232,p 0xe738d18a40a1082),(698,p 0xb14a40a1082)] [])
theorem t126109_ok : checkTreeNode 11 72 11 [1,0,9,7,0,4,0,6,2,3] [10] [] t126109 = true := by
  decide +kernel
def t126108 : CertTree := (.advance 7 10 t162543)
theorem t126108_ok : checkTreeNode 11 72 11 [1,9,0,7,0,4,0,6,2,3] [] [] t126108 = true := by
  dsimp only [t126108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162543_ok]
  decide +kernel
def t126107 : CertTree := (.dual 10000 [(714,p 0xd1883122082),(476,p 0xd14830e1882),(953,p 0x910830e1882)] [])
theorem t126107_ok : checkTreeNode 11 72 11 [1,0,7,0,9,4,10,6,2,3] [] [] t126107 = true := by
  decide +kernel
def t126106 : CertTree := (.advance 7 10 t162542)
theorem t126106_ok : checkTreeNode 11 72 11 [1,0,7,10,9,4,0,6,2,3] [] [] t126106 = true := by
  dsimp only [t126106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162542_ok]
  decide +kernel
def t126105 : CertTree := (.conflictDup 0 2 7 10)
theorem t126105_ok : checkTreeNode 11 72 11 [1,10,7,0,9,4,0,6,2,3] [] [] t126105 = true := by
  decide +kernel
def t126104 : CertTree := (.dual 10000 [(714,p 0x1528e610728d1883122082),(476,p 0x78e730d14830e1882),(953,p 0x78e730910830e1882)] [])
theorem t126104_ok : checkTreeNode 11 72 11 [1,0,7,0,9,4,0,6,2,3] [10] [] t126104 = true := by
  decide +kernel
def t126103 : CertTree := (.conflictDup 2 4 6 8)
theorem t126103_ok : checkTreeNode 11 72 11 [1,0,7,9,0,4,10,6,2,3] [] [] t126103 = true := by
  decide +kernel
def t126102 : CertTree := (.advance 7 10 t162541)
theorem t126102_ok : checkTreeNode 11 72 11 [1,0,7,9,10,4,0,6,2,3] [] [] t126102 = true := by
  dsimp only [t126102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162541_ok]
  decide +kernel
def t126101 : CertTree := (.conflictDup 0 2 7 10)
theorem t126101_ok : checkTreeNode 11 72 11 [1,10,7,9,0,4,0,6,2,3] [] [] t126101 = true := by
  decide +kernel
def t126100 : CertTree := (.dual 8 [(1,p 0x1520e61e314814a3122082),(1,p 0x39ce18a50a1082)] [])
theorem t126100_ok : checkTreeNode 11 72 11 [1,0,7,9,0,4,0,6,2,3] [10] [] t126100 = true := by
  decide +kernel
def t126099 : CertTree := (.advance 7 10 t162540)
theorem t126099_ok : checkTreeNode 11 72 11 [1,9,7,0,0,4,0,6,2,3] [] [] t126099 = true := by
  dsimp only [t126099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t162540_ok]
  decide +kernel
def t87118 : CertTree := (.dual 10000 [(909,p 0x3cd24418820c2),(909,p 0x69218c6),(3637,p 0x59218c6)] [])
theorem t87118_ok : checkTreeNode 11 72 10 [1,6,0,0,0,8,4,9,2,3] [] [] t87118 = true := by
  decide +kernel
def t87117 : CertTree := (.branch false t126169 [(2,t126170),(3,t126171),(7,t126172)])
theorem t87117_ok : checkTreeNode 11 72 10 [1,6,0,0,9,8,4,0,2,3] [] [] t87117 = true := by
  dsimp only [t87117, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126169_ok,t126170_ok,t126171_ok,t126172_ok]
  decide +kernel
def t87116 : CertTree := (.branch false t126165 [(2,t126166),(4,t126167),(7,t126168)])
theorem t87116_ok : checkTreeNode 11 72 10 [1,6,0,9,0,8,4,0,2,3] [] [] t87116 = true := by
  dsimp only [t87116, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126165_ok,t126166_ok,t126167_ok,t126168_ok]
  decide +kernel
def t87115 : CertTree := (.branch false t126161 [(3,t126162),(4,t126163),(7,t126164)])
theorem t87115_ok : checkTreeNode 11 72 10 [1,6,9,0,0,8,4,0,2,3] [] [] t87115 = true := by
  dsimp only [t87115, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126161_ok,t126162_ok,t126163_ok,t126164_ok]
  decide +kernel
def t87114 : CertTree := (.dual 10000 [(909,p 0x54a41c520c3cd24418820c2),(909,p 0x942069218c6),(3637,p 0x59218c6)] [])
theorem t87114_ok : checkTreeNode 11 72 10 [1,6,0,0,0,8,4,0,2,3] [9] [] t87114 = true := by
  decide +kernel
def t87113 : CertTree := (.branch false t126157 [(2,t126158),(3,t126159),(5,t126160)])
theorem t87113_ok : checkTreeNode 11 72 10 [1,6,0,0,8,0,4,9,2,3] [] [] t87113 = true := by
  dsimp only [t87113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126157_ok,t126158_ok,t126159_ok,t126160_ok]
  decide +kernel
def t87112 : CertTree := (.branch false t126153 [(2,t126154),(3,t126155),(7,t126156)])
theorem t87112_ok : checkTreeNode 11 72 10 [1,6,0,0,8,9,4,0,2,3] [] [] t87112 = true := by
  dsimp only [t87112, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126153_ok,t126154_ok,t126155_ok,t126156_ok]
  decide +kernel
def t87111 : CertTree := (.branch false t126149 [(2,t126150),(5,t126151),(7,t126152)])
theorem t87111_ok : checkTreeNode 11 72 10 [1,6,0,9,8,0,4,0,2,3] [] [] t87111 = true := by
  dsimp only [t87111, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126149_ok,t126150_ok,t126151_ok,t126152_ok]
  decide +kernel
def t87110 : CertTree := (.branch false t126145 [(3,t126146),(5,t126147),(7,t126148)])
theorem t87110_ok : checkTreeNode 11 72 10 [1,6,9,0,8,0,4,0,2,3] [] [] t87110 = true := by
  dsimp only [t87110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126145_ok,t126146_ok,t126147_ok,t126148_ok]
  decide +kernel
def t87109 : CertTree := (.dual 10002 [(1667,p 0x54a41c78e628b24318818c2),(3333,p 0x18c61218c6)] [])
theorem t87109_ok : checkTreeNode 11 72 10 [1,6,0,0,8,0,4,0,2,3] [9] [] t87109 = true := by
  decide +kernel
def t87108 : CertTree := (.branch false t126141 [(2,t126142),(4,t126143),(5,t126144)])
theorem t87108_ok : checkTreeNode 11 72 10 [1,6,0,8,0,0,4,9,2,3] [] [] t87108 = true := by
  dsimp only [t87108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126141_ok,t126142_ok,t126143_ok,t126144_ok]
  decide +kernel
def t87107 : CertTree := (.branch false t126137 [(2,t126138),(4,t126139),(7,t126140)])
theorem t87107_ok : checkTreeNode 11 72 10 [1,6,0,8,0,9,4,0,2,3] [] [] t87107 = true := by
  dsimp only [t87107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126137_ok,t126138_ok,t126139_ok,t126140_ok]
  decide +kernel
def t87106 : CertTree := (.branch false t126133 [(2,t126134),(5,t126135),(7,t126136)])
theorem t87106_ok : checkTreeNode 11 72 10 [1,6,0,8,9,0,4,0,2,3] [] [] t87106 = true := by
  dsimp only [t87106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126133_ok,t126134_ok,t126135_ok,t126136_ok]
  decide +kernel
def t87105 : CertTree := (.branch false t126129 [(4,t126130),(5,t126131),(7,t126132)])
theorem t87105_ok : checkTreeNode 11 72 10 [1,6,9,8,0,0,4,0,2,3] [] [] t87105 = true := by
  dsimp only [t87105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126129_ok,t126130_ok,t126131_ok,t126132_ok]
  decide +kernel
def t87104 : CertTree := (.dual 10002 [(1667,p 0x54a41c79e294824418820c2),(3333,p 0x1a294a)] [])
theorem t87104_ok : checkTreeNode 11 72 10 [1,6,0,8,0,0,4,0,2,3] [9] [] t87104 = true := by
  decide +kernel
def t87103 : CertTree := (.conflictDup 1 3 7 10)
theorem t87103_ok : checkTreeNode 11 72 10 [1,6,8,0,0,0,4,9,2,3] [] [] t87103 = true := by
  decide +kernel
def t87102 : CertTree := (.branch false t126125 [(3,t126126),(4,t126127),(7,t126128)])
theorem t87102_ok : checkTreeNode 11 72 10 [1,6,8,0,0,9,4,0,2,3] [] [] t87102 = true := by
  dsimp only [t87102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126125_ok,t126126_ok,t126127_ok,t126128_ok]
  decide +kernel
def t87101 : CertTree := (.branch false t126121 [(3,t126122),(5,t126123),(7,t126124)])
theorem t87101_ok : checkTreeNode 11 72 10 [1,6,8,0,9,0,4,0,2,3] [] [] t87101 = true := by
  dsimp only [t87101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126121_ok,t126122_ok,t126123_ok,t126124_ok]
  decide +kernel
def t87100 : CertTree := (.branch false t126117 [(4,t126118),(5,t126119),(7,t126120)])
theorem t87100_ok : checkTreeNode 11 72 10 [1,6,8,9,0,0,4,0,2,3] [] [] t87100 = true := by
  dsimp only [t87100, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126117_ok,t126118_ok,t126119_ok,t126120_ok]
  decide +kernel
def t87099 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e58841842082102),(2857,p 0x6962108)] [])
theorem t87099_ok : checkTreeNode 11 72 10 [1,6,8,0,0,0,4,0,2,3] [9] [] t87099 = true := by
  decide +kernel
def t87098 : CertTree := (.dual 4 [(1,p 0x34629048e1882)] [])
theorem t87098_ok : checkTreeNode 11 72 10 [1,0,0,7,0,4,9,6,2,3] [] [] t87098 = true := by
  decide +kernel
def t87097 : CertTree := (.branch false t126113 [(1,t126114),(2,t126115),(6,t126116)])
theorem t87097_ok : checkTreeNode 11 72 10 [1,0,0,7,9,4,0,6,2,3] [] [] t87097 = true := by
  dsimp only [t87097, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126113_ok,t126114_ok,t126115_ok,t126116_ok]
  decide +kernel
def t87096 : CertTree := (.branch false t126109 [(1,t126110),(4,t126111),(6,t126112)])
theorem t87096_ok : checkTreeNode 11 72 10 [1,0,9,7,0,4,0,6,2,3] [] [] t87096 = true := by
  dsimp only [t87096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126109_ok,t126110_ok,t126111_ok,t126112_ok]
  decide +kernel
def t87095 : CertTree := (.advance 0 2 t126108)
theorem t87095_ok : checkTreeNode 11 72 10 [1,9,0,7,0,4,0,6,2,3] [] [] t87095 = true := by
  dsimp only [t87095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126108_ok]
  decide +kernel
def t87094 : CertTree := (.dual 8 [(1,p 0x2a41cc3c62905922082),(1,p 0xe738629438a1082)] [])
theorem t87094_ok : checkTreeNode 11 72 10 [1,0,0,7,0,4,0,6,2,3] [9] [] t87094 = true := by
  decide +kernel
def t87093 : CertTree := (.dual 10000 [(833,p 0x44d10830e1882),(1667,p 0x3c910830e1882)] [])
theorem t87093_ok : checkTreeNode 11 72 10 [1,0,7,0,0,4,9,6,2,3] [] [] t87093 = true := by
  decide +kernel
def t87092 : CertTree := (.branch false t126104 [(1,t126105),(3,t126106),(6,t126107)])
theorem t87092_ok : checkTreeNode 11 72 10 [1,0,7,0,9,4,0,6,2,3] [] [] t87092 = true := by
  dsimp only [t87092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126104_ok,t126105_ok,t126106_ok,t126107_ok]
  decide +kernel
def t87091 : CertTree := (.branch false t126100 [(1,t126101),(4,t126102),(6,t126103)])
theorem t87091_ok : checkTreeNode 11 72 10 [1,0,7,9,0,4,0,6,2,3] [] [] t87091 = true := by
  dsimp only [t87091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126100_ok,t126101_ok,t126102_ok,t126103_ok]
  decide +kernel
def t87090 : CertTree := (.advance 0 2 t126099)
theorem t87090_ok : checkTreeNode 11 72 10 [1,9,7,0,0,4,0,6,2,3] [] [] t87090 = true := by
  dsimp only [t87090, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t126099_ok]
  decide +kernel
def t87089 : CertTree := (.dual 8 [(1,p 0x2a41cc3cd1483122082),(1,p 0xe738d10840a1082)] [])
theorem t87089_ok : checkTreeNode 11 72 10 [1,0,7,0,0,4,0,6,2,3] [9] [] t87089 = true := by
  decide +kernel
def t52301 : CertTree := (.dual 3 [(1,p 0xf34b1c318818c2)] [])
theorem t52301_ok : checkTreeNode 11 72 9 [1,6,0,0,0,0,4,8,2,3] [] [] t52301 = true := by
  decide +kernel
def t52300 : CertTree := (.branch false t87114 [(2,t87115),(3,t87116),(4,t87117),(7,t87118)])
theorem t52300_ok : checkTreeNode 11 72 9 [1,6,0,0,0,8,4,0,2,3] [] [] t52300 = true := by
  dsimp only [t52300, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87114_ok,t87115_ok,t87116_ok,t87117_ok,t87118_ok]
  decide +kernel
def t52299 : CertTree := (.branch false t87109 [(2,t87110),(3,t87111),(5,t87112),(7,t87113)])
theorem t52299_ok : checkTreeNode 11 72 9 [1,6,0,0,8,0,4,0,2,3] [] [] t52299 = true := by
  dsimp only [t52299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87109_ok,t87110_ok,t87111_ok,t87112_ok,t87113_ok]
  decide +kernel
def t52298 : CertTree := (.branch false t87104 [(2,t87105),(4,t87106),(5,t87107),(7,t87108)])
theorem t52298_ok : checkTreeNode 11 72 9 [1,6,0,8,0,0,4,0,2,3] [] [] t52298 = true := by
  dsimp only [t52298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87104_ok,t87105_ok,t87106_ok,t87107_ok,t87108_ok]
  decide +kernel
def t52297 : CertTree := (.branch false t87099 [(3,t87100),(4,t87101),(5,t87102),(7,t87103)])
theorem t52297_ok : checkTreeNode 11 72 9 [1,6,8,0,0,0,4,0,2,3] [] [] t52297 = true := by
  dsimp only [t52297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87099_ok,t87100_ok,t87101_ok,t87102_ok,t87103_ok]
  decide +kernel
def t52296 : CertTree := (.dual 10002 [(1667,p 0xa94838f3cb24418818c2),(1666,p 0x1e59218c6)] [])
theorem t52296_ok : checkTreeNode 11 72 9 [1,6,0,0,0,0,4,0,2,3] [8] [] t52296 = true := by
  decide +kernel
def t52295 : CertTree := (.branch false t87094 [(1,t87095),(2,t87096),(4,t87097),(6,t87098)])
theorem t52295_ok : checkTreeNode 11 72 9 [1,0,0,7,0,4,0,6,2,3] [] [] t52295 = true := by
  dsimp only [t52295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87094_ok,t87095_ok,t87096_ok,t87097_ok,t87098_ok]
  decide +kernel
def t52294 : CertTree := (.branch false t87089 [(1,t87090),(3,t87091),(4,t87092),(6,t87093)])
theorem t52294_ok : checkTreeNode 11 72 9 [1,0,7,0,0,4,0,6,2,3] [] [] t52294 = true := by
  dsimp only [t52294, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t87089_ok,t87090_ok,t87091_ok,t87092_ok,t87093_ok]
  decide +kernel
def t26803 : CertTree := (.branch false t52296 [(2,t52297),(3,t52298),(4,t52299),(5,t52300),(7,t52301)])
theorem t26803_ok : checkTreeNode 11 72 8 [1,6,0,0,0,0,4,0,2,3] [] [] t26803 = true := by
  dsimp only [t26803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52296_ok,t52297_ok,t52298_ok,t52299_ok,t52300_ok,t52301_ok]
  decide +kernel
def t26802 : CertTree := (.conflictDup 5 7 7 10)
theorem t26802_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,7,6,2,3] [] [] t26802 = true := by
  decide +kernel
def t26801 : CertTree := (.conflictDup 4 6 7 10)
theorem t26801_ok : checkTreeNode 11 72 8 [1,0,0,0,7,4,0,6,2,3] [] [] t26801 = true := by
  decide +kernel
def t26800 : CertTree := (.advance 7 9 t52295)
theorem t26800_ok : checkTreeNode 11 72 8 [1,0,0,7,0,4,0,6,2,3] [] [] t26800 = true := by
  dsimp only [t26800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52295_ok]
  decide +kernel
def t26799 : CertTree := (.advance 7 9 t52294)
theorem t26799_ok : checkTreeNode 11 72 8 [1,0,7,0,0,4,0,6,2,3] [] [] t26799 = true := by
  dsimp only [t26799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52294_ok]
  decide +kernel
def t26798 : CertTree := (.conflictDup 0 2 7 9)
theorem t26798_ok : checkTreeNode 11 72 8 [1,7,0,0,0,4,0,6,2,3] [] [] t26798 = true := by
  decide +kernel
def t26797 : CertTree := (.dual 8 [(1,p 0x54839879a5922082),(1,p 0x739c69238a1082)] [])
theorem t26797_ok : checkTreeNode 11 72 8 [1,0,0,0,0,4,0,6,2,3] [7] [] t26797 = true := by
  decide +kernel
def t11044 : CertTree := (.advance 0 2 t26803)
theorem t11044_ok : checkTreeNode 11 72 7 [1,6,0,0,0,0,4,0,2,3] [] [] t11044 = true := by
  dsimp only [t11044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26803_ok]
  decide +kernel
def t11043 : CertTree := (.dual 10001 [(161,p 0x1529072a89e6962882),(968,p 0x1529072279a5922082),(323,p 0x1525071e79648e1882),(322,p 0x1e59238a1082),(161,p 0x34b10840a1082),(323,p 0xd14a50a1082)] [])
theorem t11043_ok : checkTreeNode 11 72 7 [1,0,0,0,0,0,4,0,2,3] [6] [] t11043 = true := by
  decide +kernel
def t11042 : CertTree := (.branch false t26797 [(1,t26798),(2,t26799),(3,t26800),(4,t26801),(6,t26802)])
theorem t11042_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,0,6,2,3] [] [] t11042 = true := by
  dsimp only [t11042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t26797_ok,t26798_ok,t26799_ok,t26800_ok,t26801_ok,t26802_ok]
  decide +kernel
end Pure11L72
