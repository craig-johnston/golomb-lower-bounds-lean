import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229118 : CertTree := (.conflictDup 2 4 6 8)
theorem t229118_ok : checkTreeNode 11 72 17 [1,4,16,3,11,9,12,7,6,2] [10] [] t229118 = true := by
  decide +kernel
def t229117 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229117_ok : checkTreeNode 11 72 17 [1,4,0,3,11,9,12,7,6,2] [16,10] [] t229117 = true := by
  decide +kernel
def t229116 : CertTree := (.conflictDup 0 4 6 9)
theorem t229116_ok : checkTreeNode 11 72 17 [1,4,16,3,9,10,11,7,6,2] [14] [] t229116 = true := by
  decide +kernel
def t229115 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t229115_ok : checkTreeNode 11 72 17 [1,4,0,3,9,10,11,7,6,2] [16,14] [] t229115 = true := by
  decide +kernel
def t226966 : CertTree := (.branch false t229117 [(2,t229118)])
theorem t226966_ok : checkTreeNode 11 72 16 [1,4,0,3,11,9,12,7,6,2] [10] [] t226966 = true := by
  dsimp only [t226966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229117_ok,t229118_ok]
  decide +kernel
def t226965 : CertTree := (.branch false t229115 [(2,t229116)])
theorem t226965_ok : checkTreeNode 11 72 16 [1,4,0,3,9,10,11,7,6,2] [14] [] t226965 = true := by
  dsimp only [t226965, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229115_ok,t229116_ok]
  decide +kernel
def t222937 : CertTree := (.conflictDup 3 5 7 10)
theorem t222937_ok : checkTreeNode 11 72 15 [1,4,6,14,3,13,12,8,7,2] [] [] t222937 = true := by
  decide +kernel
def t222936 : CertTree := (.dual 4 [(2,p 0x2908)] [])
theorem t222936_ok : checkTreeNode 11 72 15 [1,4,6,0,3,13,12,8,7,2] [14] [] t222936 = true := by
  decide +kernel
def t222828 : CertTree := (.advance 7 10 t226966)
theorem t222828_ok : checkTreeNode 11 72 15 [1,4,0,3,11,9,12,7,6,2] [10] [] t222828 = true := by
  dsimp only [t222828, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226966_ok]
  decide +kernel
def t222827 : CertTree := (.conflictDup 2 5 6 10)
theorem t222827_ok : checkTreeNode 11 72 15 [1,4,14,3,9,10,11,7,6,2] [] [] t222827 = true := by
  decide +kernel
def t222826 : CertTree := (.advance 7 10 t226965)
theorem t222826_ok : checkTreeNode 11 72 15 [1,4,0,3,9,10,11,7,6,2] [14] [] t222826 = true := by
  dsimp only [t222826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226965_ok]
  decide +kernel
def t222825 : CertTree := (.conflictDup 0 3 7 10)
theorem t222825_ok : checkTreeNode 11 72 15 [1,4,14,3,9,13,7,11,6,2] [10] [] t222825 = true := by
  decide +kernel
def t222824 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222824_ok : checkTreeNode 11 72 15 [1,4,0,3,9,13,7,11,6,2] [14,10] [] t222824 = true := by
  decide +kernel
def t222823 : CertTree := (.conflictDup 2 4 7 10)
theorem t222823_ok : checkTreeNode 11 72 15 [1,4,14,3,7,12,11,9,6,2] [13] [] t222823 = true := by
  decide +kernel
def t222822 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222822_ok : checkTreeNode 11 72 15 [1,4,0,3,7,12,11,9,6,2] [14,13] [] t222822 = true := by
  decide +kernel
def t213433 : CertTree := (.branch false t222936 [(3,t222937)])
theorem t213433_ok : checkTreeNode 11 72 14 [1,4,6,0,3,13,12,8,7,2] [] [] t213433 = true := by
  dsimp only [t213433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222936_ok,t222937_ok]
  decide +kernel
def t213432 : CertTree := (.conflictDup 0 5 6 9)
theorem t213432_ok : checkTreeNode 11 72 14 [1,4,6,13,3,0,12,8,7,2] [] [] t213432 = true := by
  decide +kernel
def t213431 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t213431_ok : checkTreeNode 11 72 14 [1,4,6,0,3,0,12,8,7,2] [13] [] t213431 = true := by
  decide +kernel
def t213430 : CertTree := (.conflictDup 5 7 7 10)
theorem t213430_ok : checkTreeNode 11 72 14 [1,4,6,0,3,13,8,12,7,2] [] [] t213430 = true := by
  decide +kernel
def t213429 : CertTree := (.conflictDup 2 4 7 9)
theorem t213429_ok : checkTreeNode 11 72 14 [1,4,6,13,3,0,8,12,7,2] [] [] t213429 = true := by
  decide +kernel
def t213428 : CertTree := (.dual 1 [(1,p 0x63182108)] [])
theorem t213428_ok : checkTreeNode 11 72 14 [1,4,6,0,3,0,8,12,7,2] [13] [] t213428 = true := by
  decide +kernel
def t213427 : CertTree := (.conflictDup 5 7 7 9)
theorem t213427_ok : checkTreeNode 11 72 14 [1,4,6,0,3,12,8,13,7,2] [] [] t213427 = true := by
  decide +kernel
def t213426 : CertTree := (.conflictDup 1 4 4 7)
theorem t213426_ok : checkTreeNode 11 72 14 [1,4,6,13,3,12,8,0,7,2] [] [] t213426 = true := by
  decide +kernel
def t213425 : CertTree := (.dual 1 [(1,p 0x84202108)] [])
theorem t213425_ok : checkTreeNode 11 72 14 [1,4,6,0,3,12,8,0,7,2] [13] [] t213425 = true := by
  decide +kernel
def t213424 : CertTree := (.conflictDup 1 4 7 10)
theorem t213424_ok : checkTreeNode 11 72 14 [1,4,6,12,3,0,8,13,7,2] [] [] t213424 = true := by
  decide +kernel
def t213423 : CertTree := (.conflictDup 2 5 5 7)
theorem t213423_ok : checkTreeNode 11 72 14 [1,4,6,12,3,13,8,0,7,2] [] [] t213423 = true := by
  decide +kernel
def t213422 : CertTree := (.dual 10002 [(1667,p 0x1529071e398a),(3333,p 0x318c)] [])
theorem t213422_ok : checkTreeNode 11 72 14 [1,4,6,12,3,0,8,0,7,2] [13] [] t213422 = true := by
  decide +kernel
def t213421 : CertTree := (.conflictDup 6 8 8 10)
theorem t213421_ok : checkTreeNode 11 72 14 [1,4,6,0,3,9,8,7,13,2] [] [] t213421 = true := by
  decide +kernel
def t213420 : CertTree := (.conflictDup 0 4 5 8)
theorem t213420_ok : checkTreeNode 11 72 14 [1,4,6,13,3,9,8,7,0,2] [] [] t213420 = true := by
  decide +kernel
def t213419 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t213419_ok : checkTreeNode 11 72 14 [1,4,6,0,3,9,8,7,0,2] [13] [] t213419 = true := by
  decide +kernel
def t213418 : CertTree := (.conflictDup 6 8 8 10)
theorem t213418_ok : checkTreeNode 11 72 14 [1,4,6,0,3,9,7,8,13,2] [] [] t213418 = true := by
  decide +kernel
def t213417 : CertTree := (.conflictDup 0 4 5 8)
theorem t213417_ok : checkTreeNode 11 72 14 [1,4,6,13,3,9,7,8,0,2] [] [] t213417 = true := by
  decide +kernel
def t213416 : CertTree := (.dual 9998 [(833,p 0xa94940a49c68a41852082902),(2500,p 0xa4a42108)] [])
theorem t213416_ok : checkTreeNode 11 72 14 [1,4,6,0,3,9,7,8,0,2] [13] [] t213416 = true := by
  decide +kernel
def t213159 : CertTree := (.advance 3 5 t222828)
theorem t213159_ok : checkTreeNode 11 72 14 [1,4,0,3,11,9,12,7,6,2] [10] [] t213159 = true := by
  dsimp only [t213159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222828_ok]
  decide +kernel
def t213158 : CertTree := (.branch false t222826 [(2,t222827)])
theorem t213158_ok : checkTreeNode 11 72 14 [1,4,0,3,9,10,11,7,6,2] [] [] t213158 = true := by
  dsimp only [t213158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222826_ok,t222827_ok]
  decide +kernel
def t213157 : CertTree := (.conflictDup 3 6 6 10)
theorem t213157_ok : checkTreeNode 11 72 14 [1,4,0,3,9,13,7,10,6,2] [11] [] t213157 = true := by
  decide +kernel
def t213156 : CertTree := (.conflictDup 0 3 7 10)
theorem t213156_ok : checkTreeNode 11 72 14 [1,4,13,3,9,0,7,10,6,2] [11] [] t213156 = true := by
  decide +kernel
def t213155 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213155_ok : checkTreeNode 11 72 14 [1,4,0,3,9,0,7,10,6,2] [13,11] [] t213155 = true := by
  decide +kernel
def t213154 : CertTree := (.conflictDup 4 6 7 9)
theorem t213154_ok : checkTreeNode 11 72 14 [1,4,0,3,9,10,7,13,6,2] [11] [] t213154 = true := by
  decide +kernel
def t213153 : CertTree := (.conflictDup 1 3 5 7)
theorem t213153_ok : checkTreeNode 11 72 14 [1,4,13,3,9,10,7,0,6,2] [11] [] t213153 = true := by
  decide +kernel
def t213152 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213152_ok : checkTreeNode 11 72 14 [1,4,0,3,9,10,7,0,6,2] [13,11] [] t213152 = true := by
  decide +kernel
def t213151 : CertTree := (.branch false t222824 [(2,t222825)])
theorem t213151_ok : checkTreeNode 11 72 14 [1,4,0,3,9,13,7,11,6,2] [10] [] t213151 = true := by
  dsimp only [t213151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222824_ok,t222825_ok]
  decide +kernel
def t213150 : CertTree := (.conflictDup 1 3 7 9)
theorem t213150_ok : checkTreeNode 11 72 14 [1,4,13,3,9,0,7,11,6,2] [10] [] t213150 = true := by
  decide +kernel
def t213149 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213149_ok : checkTreeNode 11 72 14 [1,4,0,3,9,0,7,11,6,2] [13,10] [] t213149 = true := by
  decide +kernel
def t213148 : CertTree := (.conflictDup 4 6 6 8)
theorem t213148_ok : checkTreeNode 11 72 14 [1,4,0,3,9,11,7,13,6,2] [10] [] t213148 = true := by
  decide +kernel
def t213147 : CertTree := (.conflictDup 0 3 5 7)
theorem t213147_ok : checkTreeNode 11 72 14 [1,4,13,3,9,11,7,0,6,2] [10] [] t213147 = true := by
  decide +kernel
def t213146 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213146_ok : checkTreeNode 11 72 14 [1,4,0,3,9,11,7,0,6,2] [13,10] [] t213146 = true := by
  decide +kernel
def t213145 : CertTree := (.conflictDup 1 4 7 10)
theorem t213145_ok : checkTreeNode 11 72 14 [1,4,13,3,11,10,7,12,6,2] [9] [] t213145 = true := by
  decide +kernel
def t213144 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t213144_ok : checkTreeNode 11 72 14 [1,4,0,3,11,10,7,12,6,2] [13,9] [] t213144 = true := by
  decide +kernel
def t213143 : CertTree := (.conflictDup 3 6 7 9)
theorem t213143_ok : checkTreeNode 11 72 14 [1,4,0,3,9,7,10,13,6,2] [11] [] t213143 = true := by
  decide +kernel
def t213142 : CertTree := (.conflictDup 1 3 5 7)
theorem t213142_ok : checkTreeNode 11 72 14 [1,4,13,3,9,7,10,0,6,2] [11] [] t213142 = true := by
  decide +kernel
def t213141 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213141_ok : checkTreeNode 11 72 14 [1,4,0,3,9,7,10,0,6,2] [13,11] [] t213141 = true := by
  decide +kernel
def t213140 : CertTree := (.conflictDup 3 6 7 9)
theorem t213140_ok : checkTreeNode 11 72 14 [1,4,0,3,9,7,11,13,6,2] [10] [] t213140 = true := by
  decide +kernel
def t213139 : CertTree := (.conflictDup 0 3 5 7)
theorem t213139_ok : checkTreeNode 11 72 14 [1,4,13,3,9,7,11,0,6,2] [10] [] t213139 = true := by
  decide +kernel
def t213138 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213138_ok : checkTreeNode 11 72 14 [1,4,0,3,9,7,11,0,6,2] [13,10] [] t213138 = true := by
  decide +kernel
def t213137 : CertTree := (.conflictDup 1 3 7 10)
theorem t213137_ok : checkTreeNode 11 72 14 [1,4,13,3,7,12,11,9,6,2] [] [] t213137 = true := by
  decide +kernel
def t213136 : CertTree := (.branch false t222822 [(2,t222823)])
theorem t213136_ok : checkTreeNode 11 72 14 [1,4,0,3,7,12,11,9,6,2] [13] [] t213136 = true := by
  dsimp only [t213136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222822_ok,t222823_ok]
  decide +kernel
def t213135 : CertTree := (.conflictDup 4 6 6 8)
theorem t213135_ok : checkTreeNode 11 72 14 [1,4,0,3,7,13,11,9,6,2] [12] [] t213135 = true := by
  decide +kernel
def t213134 : CertTree := (.conflictDup 1 3 7 10)
theorem t213134_ok : checkTreeNode 11 72 14 [1,4,13,3,7,0,11,9,6,2] [12] [] t213134 = true := by
  decide +kernel
def t213133 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213133_ok : checkTreeNode 11 72 14 [1,4,0,3,7,0,11,9,6,2] [13,12] [] t213133 = true := by
  decide +kernel
def t213132 : CertTree := (.conflictDup 4 6 6 8)
theorem t213132_ok : checkTreeNode 11 72 14 [1,4,0,3,7,13,9,11,6,2] [12] [] t213132 = true := by
  decide +kernel
def t213131 : CertTree := (.conflictDup 1 3 7 9)
theorem t213131_ok : checkTreeNode 11 72 14 [1,4,13,3,7,0,9,11,6,2] [12] [] t213131 = true := by
  decide +kernel
def t213130 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t213130_ok : checkTreeNode 11 72 14 [1,4,0,3,7,0,9,11,6,2] [13,12] [] t213130 = true := by
  decide +kernel
def t213129 : CertTree := (.conflictDup 3 6 7 10)
theorem t213129_ok : checkTreeNode 11 72 14 [1,4,0,3,7,11,9,13,6,2] [12] [] t213129 = true := by
  decide +kernel
def t213128 : CertTree := (.conflictDup 1 4 5 7)
theorem t213128_ok : checkTreeNode 11 72 14 [1,4,13,3,7,11,9,0,6,2] [12] [] t213128 = true := by
  decide +kernel
def t213127 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213127_ok : checkTreeNode 11 72 14 [1,4,0,3,7,11,9,0,6,2] [13,12] [] t213127 = true := by
  decide +kernel
def t213126 : CertTree := (.conflictDup 3 6 7 9)
theorem t213126_ok : checkTreeNode 11 72 14 [1,4,0,3,7,9,11,13,6,2] [12] [] t213126 = true := by
  decide +kernel
def t213125 : CertTree := (.conflictDup 1 4 5 7)
theorem t213125_ok : checkTreeNode 11 72 14 [1,4,13,3,7,9,11,0,6,2] [12] [] t213125 = true := by
  decide +kernel
def t213124 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t213124_ok : checkTreeNode 11 72 14 [1,4,0,3,7,9,11,0,6,2] [13,12] [] t213124 = true := by
  decide +kernel
def t194525 : CertTree := (.branch false t213431 [(3,t213432),(5,t213433)])
theorem t194525_ok : checkTreeNode 11 72 13 [1,4,6,0,3,0,12,8,7,2] [] [] t194525 = true := by
  dsimp only [t194525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213431_ok,t213432_ok,t213433_ok]
  decide +kernel
def t194524 : CertTree := (.conflictDup 4 6 7 9)
theorem t194524_ok : checkTreeNode 11 72 13 [1,4,6,0,3,12,0,8,7,2] [] [] t194524 = true := by
  decide +kernel
def t194523 : CertTree := (.conflictDup 3 5 7 9)
theorem t194523_ok : checkTreeNode 11 72 13 [1,4,6,12,3,0,0,8,7,2] [] [] t194523 = true := by
  decide +kernel
def t194522 : CertTree := (.dual 8 [(1,p 0x113c631458a41842082102),(1,p 0x44f18c5122106),(2,p 0x1e318c)] [])
theorem t194522_ok : checkTreeNode 11 72 13 [1,4,6,0,3,0,0,8,7,2] [12] [] t194522 = true := by
  decide +kernel
def t194521 : CertTree := (.branch false t213428 [(3,t213429),(5,t213430)])
theorem t194521_ok : checkTreeNode 11 72 13 [1,4,6,0,3,0,8,12,7,2] [] [] t194521 = true := by
  dsimp only [t194521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213428_ok,t213429_ok,t213430_ok]
  decide +kernel
def t194520 : CertTree := (.branch false t213425 [(3,t213426),(7,t213427)])
theorem t194520_ok : checkTreeNode 11 72 13 [1,4,6,0,3,12,8,0,7,2] [] [] t194520 = true := by
  dsimp only [t194520, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213425_ok,t213426_ok,t213427_ok]
  decide +kernel
def t194519 : CertTree := (.branch false t213422 [(5,t213423),(7,t213424)])
theorem t194519_ok : checkTreeNode 11 72 13 [1,4,6,12,3,0,8,0,7,2] [] [] t194519 = true := by
  dsimp only [t194519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213422_ok,t213423_ok,t213424_ok]
  decide +kernel
def t194518 : CertTree := (.dual 1 [(1,p 0x1084063182108)] [])
theorem t194518_ok : checkTreeNode 11 72 13 [1,4,6,0,3,0,8,0,7,2] [12] [] t194518 = true := by
  decide +kernel
def t194517 : CertTree := (.branch false t213419 [(3,t213420),(8,t213421)])
theorem t194517_ok : checkTreeNode 11 72 13 [1,4,6,0,3,9,8,7,0,2] [] [] t194517 = true := by
  dsimp only [t194517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213419_ok,t213420_ok,t213421_ok]
  decide +kernel
def t194516 : CertTree := (.branch false t213416 [(3,t213417),(8,t213418)])
theorem t194516_ok : checkTreeNode 11 72 13 [1,4,6,0,3,9,7,8,0,2] [] [] t194516 = true := by
  dsimp only [t194516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213416_ok,t213417_ok,t213418_ok]
  decide +kernel
def t194089 : CertTree := (.advance 7 9 t213159)
theorem t194089_ok : checkTreeNode 11 72 13 [1,4,0,3,11,9,12,7,6,2] [10] [] t194089 = true := by
  dsimp only [t194089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213159_ok]
  decide +kernel
def t194088 : CertTree := (.conflictDup 2 4 7 10)
theorem t194088_ok : checkTreeNode 11 72 13 [1,4,12,3,11,9,0,7,6,2] [10] [] t194088 = true := by
  decide +kernel
def t194087 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t194087_ok : checkTreeNode 11 72 13 [1,4,0,3,11,9,0,7,6,2] [12,10] [] t194087 = true := by
  decide +kernel
def t194086 : CertTree := (.advance 7 9 t213158)
theorem t194086_ok : checkTreeNode 11 72 13 [1,4,0,3,9,10,11,7,6,2] [] [] t194086 = true := by
  dsimp only [t194086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213158_ok]
  decide +kernel
def t194085 : CertTree := (.conflictDup 4 6 6 9)
theorem t194085_ok : checkTreeNode 11 72 13 [1,4,0,3,10,12,7,9,6,2] [11] [] t194085 = true := by
  decide +kernel
def t194084 : CertTree := (.conflictDup 0 3 7 10)
theorem t194084_ok : checkTreeNode 11 72 13 [1,4,12,3,10,0,7,9,6,2] [11] [] t194084 = true := by
  decide +kernel
def t194083 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194083_ok : checkTreeNode 11 72 13 [1,4,0,3,10,0,7,9,6,2] [12,11] [] t194083 = true := by
  decide +kernel
def t194082 : CertTree := (.conflictDup 4 6 6 8)
theorem t194082_ok : checkTreeNode 11 72 13 [1,4,0,3,10,9,7,12,6,2] [11] [] t194082 = true := by
  decide +kernel
def t194081 : CertTree := (.conflictDup 1 3 5 7)
theorem t194081_ok : checkTreeNode 11 72 13 [1,4,12,3,10,9,7,0,6,2] [11] [] t194081 = true := by
  decide +kernel
def t194080 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194080_ok : checkTreeNode 11 72 13 [1,4,0,3,10,9,7,0,6,2] [12,11] [] t194080 = true := by
  decide +kernel
def t194079 : CertTree := (.conflictDup 3 6 6 9)
theorem t194079_ok : checkTreeNode 11 72 13 [1,4,0,3,12,9,7,11,6,2] [10] [] t194079 = true := by
  decide +kernel
def t194078 : CertTree := (.conflictDup 1 4 7 10)
theorem t194078_ok : checkTreeNode 11 72 13 [1,4,12,3,0,9,7,11,6,2] [10] [] t194078 = true := by
  decide +kernel
def t194077 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194077_ok : checkTreeNode 11 72 13 [1,4,0,3,0,9,7,11,6,2] [12,10] [] t194077 = true := by
  decide +kernel
def t194076 : CertTree := (.conflictDup 4 6 7 10)
theorem t194076_ok : checkTreeNode 11 72 13 [1,4,0,3,11,9,7,12,6,2] [10] [] t194076 = true := by
  decide +kernel
def t194075 : CertTree := (.conflictDup 1 3 5 7)
theorem t194075_ok : checkTreeNode 11 72 13 [1,4,12,3,11,9,7,0,6,2] [10] [] t194075 = true := by
  decide +kernel
def t194074 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194074_ok : checkTreeNode 11 72 13 [1,4,0,3,11,9,7,0,6,2] [12,10] [] t194074 = true := by
  decide +kernel
def t194073 : CertTree := (.branch false t213155 [(2,t213156),(5,t213157)])
theorem t194073_ok : checkTreeNode 11 72 13 [1,4,0,3,9,0,7,10,6,2] [11] [] t194073 = true := by
  dsimp only [t194073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213155_ok,t213156_ok,t213157_ok]
  decide +kernel
def t194072 : CertTree := (.branch false t213152 [(2,t213153),(7,t213154)])
theorem t194072_ok : checkTreeNode 11 72 13 [1,4,0,3,9,10,7,0,6,2] [11] [] t194072 = true := by
  dsimp only [t194072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213152_ok,t213153_ok,t213154_ok]
  decide +kernel
def t194071 : CertTree := (.branch false t213149 [(2,t213150),(5,t213151)])
theorem t194071_ok : checkTreeNode 11 72 13 [1,4,0,3,9,0,7,11,6,2] [10] [] t194071 = true := by
  dsimp only [t194071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213149_ok,t213150_ok,t213151_ok]
  decide +kernel
def t194070 : CertTree := (.branch false t213146 [(2,t213147),(7,t213148)])
theorem t194070_ok : checkTreeNode 11 72 13 [1,4,0,3,9,11,7,0,6,2] [10] [] t194070 = true := by
  dsimp only [t194070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213146_ok,t213147_ok,t213148_ok]
  decide +kernel
def t194069 : CertTree := (.branch false t213144 [(2,t213145)])
theorem t194069_ok : checkTreeNode 11 72 13 [1,4,0,3,11,10,7,12,6,2] [9] [] t194069 = true := by
  dsimp only [t194069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213144_ok,t213145_ok]
  decide +kernel
def t194068 : CertTree := (.conflictDup 0 3 5 7)
theorem t194068_ok : checkTreeNode 11 72 13 [1,4,12,3,11,10,7,0,6,2] [9] [] t194068 = true := by
  decide +kernel
def t194067 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194067_ok : checkTreeNode 11 72 13 [1,4,0,3,11,10,7,0,6,2] [12,9] [] t194067 = true := by
  decide +kernel
def t194066 : CertTree := (.conflictDup 5 7 7 10)
theorem t194066_ok : checkTreeNode 11 72 13 [1,4,0,3,10,12,7,11,6,2] [9] [] t194066 = true := by
  decide +kernel
def t194065 : CertTree := (.conflictDup 1 4 7 10)
theorem t194065_ok : checkTreeNode 11 72 13 [1,4,12,3,10,0,7,11,6,2] [9] [] t194065 = true := by
  decide +kernel
def t194064 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t194064_ok : checkTreeNode 11 72 13 [1,4,0,3,10,0,7,11,6,2] [12,9] [] t194064 = true := by
  decide +kernel
def t194063 : CertTree := (.conflictDup 5 7 7 9)
theorem t194063_ok : checkTreeNode 11 72 13 [1,4,0,3,10,11,7,12,6,2] [9] [] t194063 = true := by
  decide +kernel
def t194062 : CertTree := (.dual 5 [(1,p 0x2a4a0e)] [])
theorem t194062_ok : checkTreeNode 11 72 13 [1,4,12,3,10,11,7,0,6,2] [9] [] t194062 = true := by
  decide +kernel
def t194061 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194061_ok : checkTreeNode 11 72 13 [1,4,0,3,10,11,7,0,6,2] [12,9] [] t194061 = true := by
  decide +kernel
def t194060 : CertTree := (.conflictDup 3 5 7 9)
theorem t194060_ok : checkTreeNode 11 72 13 [1,4,0,3,12,7,11,9,6,2] [10] [] t194060 = true := by
  decide +kernel
def t194059 : CertTree := (.conflictDup 0 3 7 10)
theorem t194059_ok : checkTreeNode 11 72 13 [1,4,12,3,0,7,11,9,6,2] [10] [] t194059 = true := by
  decide +kernel
def t194058 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194058_ok : checkTreeNode 11 72 13 [1,4,0,3,0,7,11,9,6,2] [12,10] [] t194058 = true := by
  decide +kernel
def t194057 : CertTree := (.conflictDup 3 6 6 8)
theorem t194057_ok : checkTreeNode 11 72 13 [1,4,0,3,11,7,12,9,6,2] [10] [] t194057 = true := by
  decide +kernel
def t194056 : CertTree := (.conflictDup 0 3 7 10)
theorem t194056_ok : checkTreeNode 11 72 13 [1,4,12,3,11,7,0,9,6,2] [10] [] t194056 = true := by
  decide +kernel
def t194055 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t194055_ok : checkTreeNode 11 72 13 [1,4,0,3,11,7,0,9,6,2] [12,10] [] t194055 = true := by
  decide +kernel
def t194054 : CertTree := (.conflictDup 3 6 7 10)
theorem t194054_ok : checkTreeNode 11 72 13 [1,4,0,3,10,7,9,12,6,2] [11] [] t194054 = true := by
  decide +kernel
def t194053 : CertTree := (.conflictDup 1 3 5 7)
theorem t194053_ok : checkTreeNode 11 72 13 [1,4,12,3,10,7,9,0,6,2] [11] [] t194053 = true := by
  decide +kernel
def t194052 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194052_ok : checkTreeNode 11 72 13 [1,4,0,3,10,7,9,0,6,2] [12,11] [] t194052 = true := by
  decide +kernel
def t194051 : CertTree := (.conflictDup 4 6 7 10)
theorem t194051_ok : checkTreeNode 11 72 13 [1,4,0,3,12,7,9,11,6,2] [10] [] t194051 = true := by
  decide +kernel
def t194050 : CertTree := (.conflictDup 1 4 7 10)
theorem t194050_ok : checkTreeNode 11 72 13 [1,4,12,3,0,7,9,11,6,2] [10] [] t194050 = true := by
  decide +kernel
def t194049 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t194049_ok : checkTreeNode 11 72 13 [1,4,0,3,0,7,9,11,6,2] [12,10] [] t194049 = true := by
  decide +kernel
def t194048 : CertTree := (.conflictDup 4 6 7 9)
theorem t194048_ok : checkTreeNode 11 72 13 [1,4,0,3,11,7,9,12,6,2] [10] [] t194048 = true := by
  decide +kernel
def t194047 : CertTree := (.conflictDup 1 3 5 7)
theorem t194047_ok : checkTreeNode 11 72 13 [1,4,12,3,11,7,9,0,6,2] [10] [] t194047 = true := by
  decide +kernel
def t194046 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194046_ok : checkTreeNode 11 72 13 [1,4,0,3,11,7,9,0,6,2] [12,10] [] t194046 = true := by
  decide +kernel
def t194045 : CertTree := (.branch false t213141 [(2,t213142),(7,t213143)])
theorem t194045_ok : checkTreeNode 11 72 13 [1,4,0,3,9,7,10,0,6,2] [11] [] t194045 = true := by
  dsimp only [t194045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213141_ok,t213142_ok,t213143_ok]
  decide +kernel
def t194044 : CertTree := (.branch false t213138 [(2,t213139),(7,t213140)])
theorem t194044_ok : checkTreeNode 11 72 13 [1,4,0,3,9,7,11,0,6,2] [10] [] t194044 = true := by
  dsimp only [t194044, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213138_ok,t213139_ok,t213140_ok]
  decide +kernel
def t194043 : CertTree := (.conflictDup 4 6 7 9)
theorem t194043_ok : checkTreeNode 11 72 13 [1,4,0,3,11,7,10,12,6,2] [9] [] t194043 = true := by
  decide +kernel
def t194042 : CertTree := (.conflictDup 0 3 5 7)
theorem t194042_ok : checkTreeNode 11 72 13 [1,4,12,3,11,7,10,0,6,2] [9] [] t194042 = true := by
  decide +kernel
def t194041 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t194041_ok : checkTreeNode 11 72 13 [1,4,0,3,11,7,10,0,6,2] [12,9] [] t194041 = true := by
  decide +kernel
def t194040 : CertTree := (.branch false t213136 [(2,t213137)])
theorem t194040_ok : checkTreeNode 11 72 13 [1,4,0,3,7,12,11,9,6,2] [] [] t194040 = true := by
  dsimp only [t194040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213136_ok,t213137_ok]
  decide +kernel
def t194039 : CertTree := (.conflictDup 0 3 7 10)
theorem t194039_ok : checkTreeNode 11 72 13 [1,4,12,3,7,0,11,9,6,2] [] [] t194039 = true := by
  decide +kernel
def t194038 : CertTree := (.branch false t213133 [(2,t213134),(5,t213135)])
theorem t194038_ok : checkTreeNode 11 72 13 [1,4,0,3,7,0,11,9,6,2] [12] [] t194038 = true := by
  dsimp only [t194038, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213133_ok,t213134_ok,t213135_ok]
  decide +kernel
def t194037 : CertTree := (.conflictDup 3 6 6 8)
theorem t194037_ok : checkTreeNode 11 72 13 [1,4,0,3,7,11,12,9,6,2] [] [] t194037 = true := by
  decide +kernel
def t194036 : CertTree := (.conflictDup 0 3 7 10)
theorem t194036_ok : checkTreeNode 11 72 13 [1,4,12,3,7,11,0,9,6,2] [] [] t194036 = true := by
  decide +kernel
def t194035 : CertTree := (.dual 7 [(1,p 0x2239cc2c418820c2)] [])
theorem t194035_ok : checkTreeNode 11 72 13 [1,4,0,3,7,11,0,9,6,2] [12] [] t194035 = true := by
  decide +kernel
def t194034 : CertTree := (.conflictDup 4 6 7 10)
theorem t194034_ok : checkTreeNode 11 72 13 [1,4,0,3,7,12,9,11,6,2] [] [] t194034 = true := by
  decide +kernel
def t194033 : CertTree := (.conflictDup 1 4 7 10)
theorem t194033_ok : checkTreeNode 11 72 13 [1,4,12,3,7,0,9,11,6,2] [] [] t194033 = true := by
  decide +kernel
def t194032 : CertTree := (.branch false t213130 [(2,t213131),(5,t213132)])
theorem t194032_ok : checkTreeNode 11 72 13 [1,4,0,3,7,0,9,11,6,2] [12] [] t194032 = true := by
  dsimp only [t194032, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213130_ok,t213131_ok,t213132_ok]
  decide +kernel
def t194031 : CertTree := (.conflictDup 5 7 7 10)
theorem t194031_ok : checkTreeNode 11 72 13 [1,4,0,3,7,11,9,12,6,2] [] [] t194031 = true := by
  decide +kernel
def t194030 : CertTree := (.conflictDup 0 4 5 7)
theorem t194030_ok : checkTreeNode 11 72 13 [1,4,12,3,7,11,9,0,6,2] [] [] t194030 = true := by
  decide +kernel
def t194029 : CertTree := (.branch false t213127 [(2,t213128),(7,t213129)])
theorem t194029_ok : checkTreeNode 11 72 13 [1,4,0,3,7,11,9,0,6,2] [12] [] t194029 = true := by
  dsimp only [t194029, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213127_ok,t213128_ok,t213129_ok]
  decide +kernel
def t194028 : CertTree := (.conflictDup 1 4 7 9)
theorem t194028_ok : checkTreeNode 11 72 13 [1,4,11,3,7,0,9,12,6,2] [] [] t194028 = true := by
  decide +kernel
def t194027 : CertTree := (.conflictDup 2 5 5 7)
theorem t194027_ok : checkTreeNode 11 72 13 [1,4,11,3,7,12,9,0,6,2] [] [] t194027 = true := by
  decide +kernel
def t194026 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t194026_ok : checkTreeNode 11 72 13 [1,4,11,3,7,0,9,0,6,2] [12] [] t194026 = true := by
  decide +kernel
def t194025 : CertTree := (.conflictDup 5 7 7 10)
theorem t194025_ok : checkTreeNode 11 72 13 [1,4,0,3,7,9,11,12,6,2] [] [] t194025 = true := by
  decide +kernel
def t194024 : CertTree := (.conflictDup 0 4 5 7)
theorem t194024_ok : checkTreeNode 11 72 13 [1,4,12,3,7,9,11,0,6,2] [] [] t194024 = true := by
  decide +kernel
def t194023 : CertTree := (.branch false t213124 [(2,t213125),(7,t213126)])
theorem t194023_ok : checkTreeNode 11 72 13 [1,4,0,3,7,9,11,0,6,2] [12] [] t194023 = true := by
  dsimp only [t194023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t213124_ok,t213125_ok,t213126_ok]
  decide +kernel
def t165706 : CertTree := (.branch false t194522 [(3,t194523),(5,t194524),(6,t194525)])
theorem t165706_ok : checkTreeNode 11 72 12 [1,4,6,0,3,0,0,8,7,2] [] [] t165706 = true := by
  dsimp only [t165706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194522_ok,t194523_ok,t194524_ok,t194525_ok]
  decide +kernel
def t165705 : CertTree := (.branch false t194518 [(3,t194519),(5,t194520),(7,t194521)])
theorem t165705_ok : checkTreeNode 11 72 12 [1,4,6,0,3,0,8,0,7,2] [] [] t165705 = true := by
  dsimp only [t165705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194518_ok,t194519_ok,t194520_ok,t194521_ok]
  decide +kernel
def t165704 : CertTree := (.advance 4 6 t194517)
theorem t165704_ok : checkTreeNode 11 72 12 [1,4,6,0,3,9,8,7,0,2] [] [] t165704 = true := by
  dsimp only [t165704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194517_ok]
  decide +kernel
def t165703 : CertTree := (.advance 4 6 t194516)
theorem t165703_ok : checkTreeNode 11 72 12 [1,4,6,0,3,9,7,8,0,2] [] [] t165703 = true := by
  dsimp only [t165703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194516_ok]
  decide +kernel
def t165152 : CertTree := (.conflictDup 3 6 6 10)
theorem t165152_ok : checkTreeNode 11 72 12 [1,4,0,3,11,10,9,7,6,2] [] [] t165152 = true := by
  decide +kernel
def t165151 : CertTree := (.conflictDup 1 3 7 10)
theorem t165151_ok : checkTreeNode 11 72 12 [1,4,11,3,0,10,9,7,6,2] [] [] t165151 = true := by
  decide +kernel
def t165150 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t165150_ok : checkTreeNode 11 72 12 [1,4,0,3,0,10,9,7,6,2] [11] [] t165150 = true := by
  decide +kernel
def t165149 : CertTree := (.conflictDup 3 6 6 9)
theorem t165149_ok : checkTreeNode 11 72 12 [1,4,0,3,11,9,10,7,6,2] [] [] t165149 = true := by
  decide +kernel
def t165148 : CertTree := (.conflictDup 1 3 7 10)
theorem t165148_ok : checkTreeNode 11 72 12 [1,4,11,3,0,9,10,7,6,2] [] [] t165148 = true := by
  decide +kernel
def t165147 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t165147_ok : checkTreeNode 11 72 12 [1,4,0,3,0,9,10,7,6,2] [11] [] t165147 = true := by
  decide +kernel
def t165146 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t165146_ok : checkTreeNode 11 72 12 [1,4,0,3,0,9,11,7,6,2] [10] [] t165146 = true := by
  decide +kernel
def t165145 : CertTree := (.branch false t194087 [(2,t194088),(6,t194089)])
theorem t165145_ok : checkTreeNode 11 72 12 [1,4,0,3,11,9,0,7,6,2] [10] [] t165145 = true := by
  dsimp only [t165145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194087_ok,t194088_ok,t194089_ok]
  decide +kernel
def t165144 : CertTree := (.conflictDup 1 3 7 10)
theorem t165144_ok : checkTreeNode 11 72 12 [1,4,11,3,0,9,0,7,6,2] [10] [] t165144 = true := by
  decide +kernel
def t165143 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165143_ok : checkTreeNode 11 72 12 [1,4,0,3,0,9,0,7,6,2] [11,10] [] t165143 = true := by
  decide +kernel
def t165142 : CertTree := (.conflictDup 3 6 6 9)
theorem t165142_ok : checkTreeNode 11 72 12 [1,4,0,3,9,11,10,7,6,2] [] [] t165142 = true := by
  decide +kernel
def t165141 : CertTree := (.conflictDup 1 3 7 10)
theorem t165141_ok : checkTreeNode 11 72 12 [1,4,11,3,9,0,10,7,6,2] [] [] t165141 = true := by
  decide +kernel
def t165140 : CertTree := (.dual 16 [(1,p 0x3c631431882c518828c2),(1,p 0x3c631431882c418820c2),(8,p 0x318c)] [])
theorem t165140_ok : checkTreeNode 11 72 12 [1,4,0,3,9,0,10,7,6,2] [11] [] t165140 = true := by
  decide +kernel
def t165139 : CertTree := (.advance 3 5 t194086)
theorem t165139_ok : checkTreeNode 11 72 12 [1,4,0,3,9,10,11,7,6,2] [] [] t165139 = true := by
  dsimp only [t165139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194086_ok]
  decide +kernel
def t165138 : CertTree := (.conflictDup 1 3 7 10)
theorem t165138_ok : checkTreeNode 11 72 12 [1,4,11,3,9,10,0,7,6,2] [] [] t165138 = true := by
  decide +kernel
def t165137 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t165137_ok : checkTreeNode 11 72 12 [1,4,0,3,9,10,0,7,6,2] [11] [] t165137 = true := by
  decide +kernel
def t165136 : CertTree := (.conflictDup 3 6 6 10)
theorem t165136_ok : checkTreeNode 11 72 12 [1,4,0,3,10,11,7,9,6,2] [] [] t165136 = true := by
  decide +kernel
def t165135 : CertTree := (.conflictDup 1 3 7 9)
theorem t165135_ok : checkTreeNode 11 72 12 [1,4,11,3,10,0,7,9,6,2] [] [] t165135 = true := by
  decide +kernel
def t165134 : CertTree := (.branch false t194083 [(2,t194084),(5,t194085)])
theorem t165134_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,7,9,6,2] [11] [] t165134 = true := by
  dsimp only [t165134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194083_ok,t194084_ok,t194085_ok]
  decide +kernel
def t165133 : CertTree := (.conflictDup 4 6 7 10)
theorem t165133_ok : checkTreeNode 11 72 12 [1,4,0,3,10,9,7,11,6,2] [] [] t165133 = true := by
  decide +kernel
def t165132 : CertTree := (.conflictDup 0 3 5 7)
theorem t165132_ok : checkTreeNode 11 72 12 [1,4,11,3,10,9,7,0,6,2] [] [] t165132 = true := by
  decide +kernel
def t165131 : CertTree := (.branch false t194080 [(2,t194081),(7,t194082)])
theorem t165131_ok : checkTreeNode 11 72 12 [1,4,0,3,10,9,7,0,6,2] [11] [] t165131 = true := by
  dsimp only [t165131, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194080_ok,t194081_ok,t194082_ok]
  decide +kernel
def t165130 : CertTree := (.conflictDup 1 4 7 9)
theorem t165130_ok : checkTreeNode 11 72 12 [1,4,10,3,0,9,7,11,6,2] [] [] t165130 = true := by
  decide +kernel
def t165129 : CertTree := (.conflictDup 1 3 3 5)
theorem t165129_ok : checkTreeNode 11 72 12 [1,4,10,3,11,9,7,0,6,2] [] [] t165129 = true := by
  decide +kernel
def t165128 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t165128_ok : checkTreeNode 11 72 12 [1,4,10,3,0,9,7,0,6,2] [11] [] t165128 = true := by
  decide +kernel
def t165127 : CertTree := (.branch false t194077 [(2,t194078),(4,t194079)])
theorem t165127_ok : checkTreeNode 11 72 12 [1,4,0,3,0,9,7,11,6,2] [10] [] t165127 = true := by
  dsimp only [t165127, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194077_ok,t194078_ok,t194079_ok]
  decide +kernel
def t165126 : CertTree := (.branch false t194074 [(2,t194075),(7,t194076)])
theorem t165126_ok : checkTreeNode 11 72 12 [1,4,0,3,11,9,7,0,6,2] [10] [] t165126 = true := by
  dsimp only [t165126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194074_ok,t194075_ok,t194076_ok]
  decide +kernel
def t165125 : CertTree := (.conflictDup 0 3 5 7)
theorem t165125_ok : checkTreeNode 11 72 12 [1,4,11,3,0,9,7,0,6,2] [10] [] t165125 = true := by
  decide +kernel
def t165124 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165124_ok : checkTreeNode 11 72 12 [1,4,0,3,0,9,7,0,6,2] [11,10] [] t165124 = true := by
  decide +kernel
def t165123 : CertTree := (.conflictDup 5 7 7 10)
theorem t165123_ok : checkTreeNode 11 72 12 [1,4,0,3,9,11,7,10,6,2] [] [] t165123 = true := by
  decide +kernel
def t165122 : CertTree := (.conflictDup 1 4 7 10)
theorem t165122_ok : checkTreeNode 11 72 12 [1,4,11,3,9,0,7,10,6,2] [] [] t165122 = true := by
  decide +kernel
def t165121 : CertTree := (.advance 3 5 t194073)
theorem t165121_ok : checkTreeNode 11 72 12 [1,4,0,3,9,0,7,10,6,2] [11] [] t165121 = true := by
  dsimp only [t165121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194073_ok]
  decide +kernel
def t165120 : CertTree := (.conflictDup 4 6 7 10)
theorem t165120_ok : checkTreeNode 11 72 12 [1,4,0,3,9,10,7,11,6,2] [] [] t165120 = true := by
  decide +kernel
def t165119 : CertTree := (.conflictDup 0 4 4 6)
theorem t165119_ok : checkTreeNode 11 72 12 [1,4,11,3,9,10,7,0,6,2] [] [] t165119 = true := by
  decide +kernel
def t165118 : CertTree := (.advance 3 5 t194072)
theorem t165118_ok : checkTreeNode 11 72 12 [1,4,0,3,9,10,7,0,6,2] [11] [] t165118 = true := by
  dsimp only [t165118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194072_ok]
  decide +kernel
def t165117 : CertTree := (.conflictDup 1 4 7 9)
theorem t165117_ok : checkTreeNode 11 72 12 [1,4,10,3,9,0,7,11,6,2] [] [] t165117 = true := by
  decide +kernel
def t165116 : CertTree := (.conflictDup 0 4 5 7)
theorem t165116_ok : checkTreeNode 11 72 12 [1,4,10,3,9,11,7,0,6,2] [] [] t165116 = true := by
  decide +kernel
def t165115 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t165115_ok : checkTreeNode 11 72 12 [1,4,10,3,9,0,7,0,6,2] [11] [] t165115 = true := by
  decide +kernel
def t165114 : CertTree := (.advance 3 5 t194071)
theorem t165114_ok : checkTreeNode 11 72 12 [1,4,0,3,9,0,7,11,6,2] [10] [] t165114 = true := by
  dsimp only [t165114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194071_ok]
  decide +kernel
def t165113 : CertTree := (.advance 3 5 t194070)
theorem t165113_ok : checkTreeNode 11 72 12 [1,4,0,3,9,11,7,0,6,2] [10] [] t165113 = true := by
  dsimp only [t165113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194070_ok]
  decide +kernel
def t165112 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t165112_ok : checkTreeNode 11 72 12 [1,4,11,3,9,0,7,0,6,2] [10] [] t165112 = true := by
  decide +kernel
def t165111 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t165111_ok : checkTreeNode 11 72 12 [1,4,0,3,9,0,7,0,6,2] [11,10] [] t165111 = true := by
  decide +kernel
def t165110 : CertTree := (.conflictDup 5 7 7 9)
theorem t165110_ok : checkTreeNode 11 72 12 [1,4,0,3,0,10,7,11,6,2] [9] [] t165110 = true := by
  decide +kernel
def t165109 : CertTree := (.branch false t194067 [(2,t194068),(7,t194069)])
theorem t165109_ok : checkTreeNode 11 72 12 [1,4,0,3,11,10,7,0,6,2] [9] [] t165109 = true := by
  dsimp only [t165109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194067_ok,t194068_ok,t194069_ok]
  decide +kernel
def t165108 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t165108_ok : checkTreeNode 11 72 12 [1,4,11,3,0,10,7,0,6,2] [9] [] t165108 = true := by
  decide +kernel
def t165107 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165107_ok : checkTreeNode 11 72 12 [1,4,0,3,0,10,7,0,6,2] [11,9] [] t165107 = true := by
  decide +kernel
def t165106 : CertTree := (.branch false t194064 [(2,t194065),(5,t194066)])
theorem t165106_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,7,11,6,2] [9] [] t165106 = true := by
  dsimp only [t165106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194064_ok,t194065_ok,t194066_ok]
  decide +kernel
def t165105 : CertTree := (.branch false t194061 [(2,t194062),(7,t194063)])
theorem t165105_ok : checkTreeNode 11 72 12 [1,4,0,3,10,11,7,0,6,2] [9] [] t165105 = true := by
  dsimp only [t165105, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194061_ok,t194062_ok,t194063_ok]
  decide +kernel
def t165104 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t165104_ok : checkTreeNode 11 72 12 [1,4,11,3,10,0,7,0,6,2] [9] [] t165104 = true := by
  decide +kernel
def t165103 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t165103_ok : checkTreeNode 11 72 12 [1,4,0,3,10,0,7,0,6,2] [11,9] [] t165103 = true := by
  decide +kernel
def t165102 : CertTree := (.branch false t194058 [(2,t194059),(4,t194060)])
theorem t165102_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,11,9,6,2] [10] [] t165102 = true := by
  dsimp only [t165102, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194058_ok,t194059_ok,t194060_ok]
  decide +kernel
def t165101 : CertTree := (.branch false t194055 [(2,t194056),(6,t194057)])
theorem t165101_ok : checkTreeNode 11 72 12 [1,4,0,3,11,7,0,9,6,2] [10] [] t165101 = true := by
  dsimp only [t165101, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194055_ok,t194056_ok,t194057_ok]
  decide +kernel
def t165100 : CertTree := (.conflictDup 1 3 7 9)
theorem t165100_ok : checkTreeNode 11 72 12 [1,4,11,3,0,7,0,9,6,2] [10] [] t165100 = true := by
  decide +kernel
def t165099 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t165099_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,0,9,6,2] [11,10] [] t165099 = true := by
  decide +kernel
def t165098 : CertTree := (.conflictDup 4 6 7 9)
theorem t165098_ok : checkTreeNode 11 72 12 [1,4,0,3,10,7,9,11,6,2] [] [] t165098 = true := by
  decide +kernel
def t165097 : CertTree := (.conflictDup 0 3 5 7)
theorem t165097_ok : checkTreeNode 11 72 12 [1,4,11,3,10,7,9,0,6,2] [] [] t165097 = true := by
  decide +kernel
def t165096 : CertTree := (.branch false t194052 [(2,t194053),(7,t194054)])
theorem t165096_ok : checkTreeNode 11 72 12 [1,4,0,3,10,7,9,0,6,2] [11] [] t165096 = true := by
  dsimp only [t165096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194052_ok,t194053_ok,t194054_ok]
  decide +kernel
def t165095 : CertTree := (.conflictDup 1 4 7 9)
theorem t165095_ok : checkTreeNode 11 72 12 [1,4,10,3,0,7,9,11,6,2] [] [] t165095 = true := by
  decide +kernel
def t165094 : CertTree := (.conflictDup 0 4 4 6)
theorem t165094_ok : checkTreeNode 11 72 12 [1,4,10,3,11,7,9,0,6,2] [] [] t165094 = true := by
  decide +kernel
def t165093 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t165093_ok : checkTreeNode 11 72 12 [1,4,10,3,0,7,9,0,6,2] [11] [] t165093 = true := by
  decide +kernel
def t165092 : CertTree := (.branch false t194049 [(2,t194050),(4,t194051)])
theorem t165092_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,9,11,6,2] [10] [] t165092 = true := by
  dsimp only [t165092, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194049_ok,t194050_ok,t194051_ok]
  decide +kernel
def t165091 : CertTree := (.branch false t194046 [(2,t194047),(7,t194048)])
theorem t165091_ok : checkTreeNode 11 72 12 [1,4,0,3,11,7,9,0,6,2] [10] [] t165091 = true := by
  dsimp only [t165091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194046_ok,t194047_ok,t194048_ok]
  decide +kernel
def t165090 : CertTree := (.conflictDup 0 3 5 7)
theorem t165090_ok : checkTreeNode 11 72 12 [1,4,11,3,0,7,9,0,6,2] [10] [] t165090 = true := by
  decide +kernel
def t165089 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165089_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,9,0,6,2] [11,10] [] t165089 = true := by
  decide +kernel
def t165088 : CertTree := (.conflictDup 3 6 7 10)
theorem t165088_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,10,11,6,2] [] [] t165088 = true := by
  decide +kernel
def t165087 : CertTree := (.conflictDup 0 3 4 6)
theorem t165087_ok : checkTreeNode 11 72 12 [1,4,11,3,9,7,10,0,6,2] [] [] t165087 = true := by
  decide +kernel
def t165086 : CertTree := (.advance 3 5 t194045)
theorem t165086_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,10,0,6,2] [11] [] t165086 = true := by
  dsimp only [t165086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194045_ok]
  decide +kernel
def t165085 : CertTree := (.conflictDup 3 6 7 10)
theorem t165085_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,0,11,6,2] [10] [] t165085 = true := by
  decide +kernel
def t165084 : CertTree := (.advance 3 5 t194044)
theorem t165084_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,11,0,6,2] [10] [] t165084 = true := by
  dsimp only [t165084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194044_ok]
  decide +kernel
def t165083 : CertTree := (.conflictDup 0 3 4 6)
theorem t165083_ok : checkTreeNode 11 72 12 [1,4,11,3,9,7,0,0,6,2] [10] [] t165083 = true := by
  decide +kernel
def t165082 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t165082_ok : checkTreeNode 11 72 12 [1,4,0,3,9,7,0,0,6,2] [11,10] [] t165082 = true := by
  decide +kernel
def t165081 : CertTree := (.conflictDup 5 7 7 9)
theorem t165081_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,10,11,6,2] [9] [] t165081 = true := by
  decide +kernel
def t165080 : CertTree := (.branch false t194041 [(2,t194042),(7,t194043)])
theorem t165080_ok : checkTreeNode 11 72 12 [1,4,0,3,11,7,10,0,6,2] [9] [] t165080 = true := by
  dsimp only [t165080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194041_ok,t194042_ok,t194043_ok]
  decide +kernel
def t165079 : CertTree := (.dual 4 [(1,p 0x1521071a2948)] [])
theorem t165079_ok : checkTreeNode 11 72 12 [1,4,11,3,0,7,10,0,6,2] [9] [] t165079 = true := by
  decide +kernel
def t165078 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t165078_ok : checkTreeNode 11 72 12 [1,4,0,3,0,7,10,0,6,2] [11,9] [] t165078 = true := by
  decide +kernel
def t165077 : CertTree := (.branch false t194038 [(2,t194039),(5,t194040)])
theorem t165077_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,11,9,6,2] [] [] t165077 = true := by
  dsimp only [t165077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194038_ok,t194039_ok,t194040_ok]
  decide +kernel
def t165076 : CertTree := (.branch false t194035 [(2,t194036),(6,t194037)])
theorem t165076_ok : checkTreeNode 11 72 12 [1,4,0,3,7,11,0,9,6,2] [] [] t165076 = true := by
  dsimp only [t165076, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194035_ok,t194036_ok,t194037_ok]
  decide +kernel
def t165075 : CertTree := (.conflictDup 1 3 7 9)
theorem t165075_ok : checkTreeNode 11 72 12 [1,4,11,3,7,0,0,9,6,2] [] [] t165075 = true := by
  decide +kernel
def t165074 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t165074_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,0,9,6,2] [11] [] t165074 = true := by
  decide +kernel
def t165073 : CertTree := (.branch false t194032 [(2,t194033),(5,t194034)])
theorem t165073_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,9,11,6,2] [] [] t165073 = true := by
  dsimp only [t165073, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194032_ok,t194033_ok,t194034_ok]
  decide +kernel
def t165072 : CertTree := (.branch false t194029 [(2,t194030),(7,t194031)])
theorem t165072_ok : checkTreeNode 11 72 12 [1,4,0,3,7,11,9,0,6,2] [] [] t165072 = true := by
  dsimp only [t165072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194029_ok,t194030_ok,t194031_ok]
  decide +kernel
def t165071 : CertTree := (.branch false t194026 [(5,t194027),(7,t194028)])
theorem t165071_ok : checkTreeNode 11 72 12 [1,4,11,3,7,0,9,0,6,2] [] [] t165071 = true := by
  dsimp only [t165071, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194026_ok,t194027_ok,t194028_ok]
  decide +kernel
def t165070 : CertTree := (.dual 9 [(1,p 0x2a520e3c731439882c518828c2)] [])
theorem t165070_ok : checkTreeNode 11 72 12 [1,4,0,3,7,0,9,0,6,2] [11] [] t165070 = true := by
  decide +kernel
def t165069 : CertTree := (.conflictDup 3 6 7 10)
theorem t165069_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,0,11,6,2] [] [] t165069 = true := by
  decide +kernel
def t165068 : CertTree := (.branch false t194023 [(2,t194024),(7,t194025)])
theorem t165068_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,11,0,6,2] [] [] t165068 = true := by
  dsimp only [t165068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t194023_ok,t194024_ok,t194025_ok]
  decide +kernel
def t165067 : CertTree := (.conflictDup 0 3 4 6)
theorem t165067_ok : checkTreeNode 11 72 12 [1,4,11,3,7,9,0,0,6,2] [] [] t165067 = true := by
  decide +kernel
def t165066 : CertTree := (.dual 10003 [(1429,p 0xaa239cc2c418820c2),(4285,p 0x2239ce)] [])
theorem t165066_ok : checkTreeNode 11 72 12 [1,4,0,3,7,9,0,0,6,2] [11] [] t165066 = true := by
  decide +kernel
def t129121 : CertTree := (.advance 0 3 t165706)
theorem t129121_ok : checkTreeNode 11 72 11 [1,4,6,0,3,0,0,8,7,2] [] [] t129121 = true := by
  dsimp only [t129121, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165706_ok]
  decide +kernel
def t129120 : CertTree := (.advance 0 3 t165705)
theorem t129120_ok : checkTreeNode 11 72 11 [1,4,6,0,3,0,8,0,7,2] [] [] t129120 = true := by
  dsimp only [t129120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165705_ok]
  decide +kernel
def t129119 : CertTree := (.advance 0 3 t165704)
theorem t129119_ok : checkTreeNode 11 72 11 [1,4,6,0,3,9,8,7,0,2] [] [] t129119 = true := by
  dsimp only [t129119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165704_ok]
  decide +kernel
def t129118 : CertTree := (.advance 0 3 t165703)
theorem t129118_ok : checkTreeNode 11 72 11 [1,4,6,0,3,9,7,8,0,2] [] [] t129118 = true := by
  dsimp only [t129118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165703_ok]
  decide +kernel
def t128563 : CertTree := (.branch false t165150 [(2,t165151),(4,t165152)])
theorem t128563_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,9,7,6,2] [] [] t128563 = true := by
  dsimp only [t128563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165150_ok,t165151_ok,t165152_ok]
  decide +kernel
def t128562 : CertTree := (.conflictDup 3 5 7 9)
theorem t128562_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,9,7,6,2] [] [] t128562 = true := by
  decide +kernel
def t128561 : CertTree := (.conflictDup 0 3 7 10)
theorem t128561_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,9,7,6,2] [] [] t128561 = true := by
  decide +kernel
def t128560 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t128560_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,9,7,6,2] [10] [] t128560 = true := by
  decide +kernel
def t128559 : CertTree := (.branch false t165147 [(2,t165148),(4,t165149)])
theorem t128559_ok : checkTreeNode 11 72 11 [1,4,0,3,0,9,10,7,6,2] [] [] t128559 = true := by
  dsimp only [t128559, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165147_ok,t165148_ok,t165149_ok]
  decide +kernel
def t128558 : CertTree := (.conflictDup 3 5 7 9)
theorem t128558_ok : checkTreeNode 11 72 11 [1,4,0,3,10,9,0,7,6,2] [] [] t128558 = true := by
  decide +kernel
def t128557 : CertTree := (.conflictDup 0 3 7 10)
theorem t128557_ok : checkTreeNode 11 72 11 [1,4,10,3,0,9,0,7,6,2] [] [] t128557 = true := by
  decide +kernel
def t128556 : CertTree := (.branch false t165143 [(2,t165144),(4,t165145),(6,t165146)])
theorem t128556_ok : checkTreeNode 11 72 11 [1,4,0,3,0,9,0,7,6,2] [10] [] t128556 = true := by
  dsimp only [t128556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165143_ok,t165144_ok,t165145_ok,t165146_ok]
  decide +kernel
def t128555 : CertTree := (.branch false t165140 [(2,t165141),(5,t165142)])
theorem t128555_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,10,7,6,2] [] [] t128555 = true := by
  dsimp only [t128555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165140_ok,t165141_ok,t165142_ok]
  decide +kernel
def t128554 : CertTree := (.branch false t165137 [(2,t165138),(6,t165139)])
theorem t128554_ok : checkTreeNode 11 72 11 [1,4,0,3,9,10,0,7,6,2] [] [] t128554 = true := by
  dsimp only [t128554, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165137_ok,t165138_ok,t165139_ok]
  decide +kernel
def t128553 : CertTree := (.conflictDup 0 3 7 10)
theorem t128553_ok : checkTreeNode 11 72 11 [1,4,10,3,9,0,0,7,6,2] [] [] t128553 = true := by
  decide +kernel
def t128552 : CertTree := (.dual 10002 [(1667,p 0x89e318a24418820c2),(5000,p 0x1e318c)] [])
theorem t128552_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,0,7,6,2] [10] [] t128552 = true := by
  decide +kernel
def t128551 : CertTree := (.conflictDup 5 7 7 10)
theorem t128551_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,7,9,6,2] [] [] t128551 = true := by
  decide +kernel
def t128550 : CertTree := (.branch false t165134 [(2,t165135),(5,t165136)])
theorem t128550_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,7,9,6,2] [] [] t128550 = true := by
  dsimp only [t128550, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165134_ok,t165135_ok,t165136_ok]
  decide +kernel
def t128549 : CertTree := (.conflictDup 1 4 7 10)
theorem t128549_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,7,9,6,2] [] [] t128549 = true := by
  decide +kernel
def t128548 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t128548_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,7,9,6,2] [10] [] t128548 = true := by
  decide +kernel
def t128547 : CertTree := (.conflictDup 5 7 7 9)
theorem t128547_ok : checkTreeNode 11 72 11 [1,4,0,3,0,9,7,10,6,2] [] [] t128547 = true := by
  decide +kernel
def t128546 : CertTree := (.branch false t165131 [(2,t165132),(7,t165133)])
theorem t128546_ok : checkTreeNode 11 72 11 [1,4,0,3,10,9,7,0,6,2] [] [] t128546 = true := by
  dsimp only [t128546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165131_ok,t165132_ok,t165133_ok]
  decide +kernel
def t128545 : CertTree := (.branch false t165128 [(4,t165129),(7,t165130)])
theorem t128545_ok : checkTreeNode 11 72 11 [1,4,10,3,0,9,7,0,6,2] [] [] t128545 = true := by
  dsimp only [t128545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165128_ok,t165129_ok,t165130_ok]
  decide +kernel
def t128544 : CertTree := (.branch false t165124 [(2,t165125),(4,t165126),(7,t165127)])
theorem t128544_ok : checkTreeNode 11 72 11 [1,4,0,3,0,9,7,0,6,2] [10] [] t128544 = true := by
  dsimp only [t128544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165124_ok,t165125_ok,t165126_ok,t165127_ok]
  decide +kernel
def t128543 : CertTree := (.branch false t165121 [(2,t165122),(5,t165123)])
theorem t128543_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,7,10,6,2] [] [] t128543 = true := by
  dsimp only [t128543, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165121_ok,t165122_ok,t165123_ok]
  decide +kernel
def t128542 : CertTree := (.branch false t165118 [(2,t165119),(7,t165120)])
theorem t128542_ok : checkTreeNode 11 72 11 [1,4,0,3,9,10,7,0,6,2] [] [] t128542 = true := by
  dsimp only [t128542, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165118_ok,t165119_ok,t165120_ok]
  decide +kernel
def t128541 : CertTree := (.branch false t165115 [(5,t165116),(7,t165117)])
theorem t128541_ok : checkTreeNode 11 72 11 [1,4,10,3,9,0,7,0,6,2] [] [] t128541 = true := by
  dsimp only [t128541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165115_ok,t165116_ok,t165117_ok]
  decide +kernel
def t128540 : CertTree := (.branch false t165111 [(2,t165112),(5,t165113),(7,t165114)])
theorem t128540_ok : checkTreeNode 11 72 11 [1,4,0,3,9,0,7,0,6,2] [10] [] t128540 = true := by
  dsimp only [t128540, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165111_ok,t165112_ok,t165113_ok,t165114_ok]
  decide +kernel
def t128539 : CertTree := (.conflictDup 1 4 7 9)
theorem t128539_ok : checkTreeNode 11 72 11 [1,4,9,3,0,0,7,10,6,2] [] [] t128539 = true := by
  decide +kernel
def t128538 : CertTree := (.conflictDup 0 4 5 7)
theorem t128538_ok : checkTreeNode 11 72 11 [1,4,9,3,0,10,7,0,6,2] [] [] t128538 = true := by
  decide +kernel
def t128537 : CertTree := (.conflictDup 1 3 3 5)
theorem t128537_ok : checkTreeNode 11 72 11 [1,4,9,3,10,0,7,0,6,2] [] [] t128537 = true := by
  decide +kernel
def t128536 : CertTree := (.dual 30 [(1,p 0x2a520e5511ca40c51852882942),(2,p 0xa9483913c62902946),(2,p 0xa42079a2948),(1,p 0x1a294a)] [])
theorem t128536_ok : checkTreeNode 11 72 11 [1,4,9,3,0,0,7,0,6,2] [10] [] t128536 = true := by
  decide +kernel
def t128535 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t128535_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,7,10,6,2] [9] [] t128535 = true := by
  decide +kernel
def t128534 : CertTree := (.branch false t165107 [(2,t165108),(4,t165109),(7,t165110)])
theorem t128534_ok : checkTreeNode 11 72 11 [1,4,0,3,0,10,7,0,6,2] [9] [] t128534 = true := by
  dsimp only [t128534, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165107_ok,t165108_ok,t165109_ok,t165110_ok]
  decide +kernel
def t128533 : CertTree := (.branch false t165103 [(2,t165104),(5,t165105),(7,t165106)])
theorem t128533_ok : checkTreeNode 11 72 11 [1,4,0,3,10,0,7,0,6,2] [9] [] t128533 = true := by
  dsimp only [t128533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165103_ok,t165104_ok,t165105_ok,t165106_ok]
  decide +kernel
def t128532 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t128532_ok : checkTreeNode 11 72 11 [1,4,10,3,0,0,7,0,6,2] [9] [] t128532 = true := by
  decide +kernel
def t128531 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t128531_ok : checkTreeNode 11 72 11 [1,4,0,3,0,0,7,0,6,2] [10,9] [] t128531 = true := by
  decide +kernel
def t128530 : CertTree := (.conflictDup 5 7 7 10)
theorem t128530_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,10,9,6,2] [] [] t128530 = true := by
  decide +kernel
def t128529 : CertTree := (.conflictDup 4 6 7 10)
theorem t128529_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,0,9,6,2] [] [] t128529 = true := by
  decide +kernel
def t128528 : CertTree := (.conflictDup 1 4 7 10)
theorem t128528_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,0,9,6,2] [] [] t128528 = true := by
  decide +kernel
def t128527 : CertTree := (.branch false t165099 [(2,t165100),(4,t165101),(6,t165102)])
theorem t128527_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,0,9,6,2] [10] [] t128527 = true := by
  dsimp only [t128527, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165099_ok,t165100_ok,t165101_ok,t165102_ok]
  decide +kernel
def t128526 : CertTree := (.conflictDup 5 7 7 9)
theorem t128526_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,9,10,6,2] [] [] t128526 = true := by
  decide +kernel
def t128525 : CertTree := (.branch false t165096 [(2,t165097),(7,t165098)])
theorem t128525_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,9,0,6,2] [] [] t128525 = true := by
  dsimp only [t128525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165096_ok,t165097_ok,t165098_ok]
  decide +kernel
def t128524 : CertTree := (.branch false t165093 [(4,t165094),(7,t165095)])
theorem t128524_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,9,0,6,2] [] [] t128524 = true := by
  dsimp only [t128524, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165093_ok,t165094_ok,t165095_ok]
  decide +kernel
def t128523 : CertTree := (.branch false t165089 [(2,t165090),(4,t165091),(7,t165092)])
theorem t128523_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,9,0,6,2] [10] [] t128523 = true := by
  dsimp only [t128523, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165089_ok,t165090_ok,t165091_ok,t165092_ok]
  decide +kernel
def t128522 : CertTree := (.conflictDup 4 6 7 9)
theorem t128522_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,0,10,6,2] [] [] t128522 = true := by
  decide +kernel
def t128521 : CertTree := (.branch false t165086 [(2,t165087),(7,t165088)])
theorem t128521_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,10,0,6,2] [] [] t128521 = true := by
  dsimp only [t128521, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165086_ok,t165087_ok,t165088_ok]
  decide +kernel
def t128520 : CertTree := (.dual 2 [(2,p 0x2239ce)] [])
theorem t128520_ok : checkTreeNode 11 72 11 [1,4,10,3,9,7,0,0,6,2] [] [] t128520 = true := by
  decide +kernel
def t128519 : CertTree := (.branch false t165082 [(2,t165083),(6,t165084),(7,t165085)])
theorem t128519_ok : checkTreeNode 11 72 11 [1,4,0,3,9,7,0,0,6,2] [10] [] t128519 = true := by
  dsimp only [t128519, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165082_ok,t165083_ok,t165084_ok,t165085_ok]
  decide +kernel
def t128518 : CertTree := (.conflictDup 1 4 7 9)
theorem t128518_ok : checkTreeNode 11 72 11 [1,4,9,3,0,7,0,10,6,2] [] [] t128518 = true := by
  decide +kernel
def t128517 : CertTree := (.conflictDup 0 4 5 7)
theorem t128517_ok : checkTreeNode 11 72 11 [1,4,9,3,0,7,10,0,6,2] [] [] t128517 = true := by
  decide +kernel
def t128516 : CertTree := (.conflictDup 0 4 4 6)
theorem t128516_ok : checkTreeNode 11 72 11 [1,4,9,3,10,7,0,0,6,2] [] [] t128516 = true := by
  decide +kernel
def t128515 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t128515_ok : checkTreeNode 11 72 11 [1,4,9,3,0,7,0,0,6,2] [10] [] t128515 = true := by
  decide +kernel
def t128514 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t128514_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,0,10,6,2] [9] [] t128514 = true := by
  decide +kernel
def t128513 : CertTree := (.branch false t165078 [(2,t165079),(4,t165080),(7,t165081)])
theorem t128513_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,10,0,6,2] [9] [] t128513 = true := by
  dsimp only [t128513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165078_ok,t165079_ok,t165080_ok,t165081_ok]
  decide +kernel
def t128512 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t128512_ok : checkTreeNode 11 72 11 [1,4,0,3,10,7,0,0,6,2] [9] [] t128512 = true := by
  decide +kernel
def t128511 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t128511_ok : checkTreeNode 11 72 11 [1,4,10,3,0,7,0,0,6,2] [9] [] t128511 = true := by
  decide +kernel
def t128510 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t128510_ok : checkTreeNode 11 72 11 [1,4,0,3,0,7,0,0,6,2] [10,9] [] t128510 = true := by
  decide +kernel
def t128509 : CertTree := (.branch false t165074 [(2,t165075),(5,t165076),(6,t165077)])
theorem t128509_ok : checkTreeNode 11 72 11 [1,4,0,3,7,0,0,9,6,2] [] [] t128509 = true := by
  dsimp only [t128509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165074_ok,t165075_ok,t165076_ok,t165077_ok]
  decide +kernel
def t128508 : CertTree := (.branch false t165070 [(2,t165071),(5,t165072),(7,t165073)])
theorem t128508_ok : checkTreeNode 11 72 11 [1,4,0,3,7,0,9,0,6,2] [] [] t128508 = true := by
  dsimp only [t128508, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165070_ok,t165071_ok,t165072_ok,t165073_ok]
  decide +kernel
def t128507 : CertTree := (.branch false t165066 [(2,t165067),(6,t165068),(7,t165069)])
theorem t128507_ok : checkTreeNode 11 72 11 [1,4,0,3,7,9,0,0,6,2] [] [] t128507 = true := by
  dsimp only [t128507, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165066_ok,t165067_ok,t165068_ok,t165069_ok]
  decide +kernel
def t89581 : CertTree := (.advance 1 3 t129121)
theorem t89581_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,0,8,7,2] [] [] t89581 = true := by
  dsimp only [t89581, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129121_ok]
  decide +kernel
def t89580 : CertTree := (.advance 1 3 t129120)
theorem t89580_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,8,0,7,2] [] [] t89580 = true := by
  dsimp only [t89580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129120_ok]
  decide +kernel
def t89579 : CertTree := (.conflictDup 0 3 8 10)
theorem t89579_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,8,7,9,2] [] [] t89579 = true := by
  decide +kernel
def t89578 : CertTree := (.advance 1 3 t129119)
theorem t89578_ok : checkTreeNode 11 72 10 [1,4,6,0,3,9,8,7,0,2] [] [] t89578 = true := by
  dsimp only [t89578, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129119_ok]
  decide +kernel
def t89577 : CertTree := (.conflictDup 2 4 6 8)
theorem t89577_ok : checkTreeNode 11 72 10 [1,4,6,9,3,0,8,7,0,2] [] [] t89577 = true := by
  decide +kernel
def t89576 : CertTree := (.dual 10001 [(667,p 0x54a4a0524e44831468a41852082902),(666,p 0x2a525025271e398a2c520c2904),(1334,p 0x29291a318a)] [])
theorem t89576_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,8,7,0,2] [9] [] t89576 = true := by
  decide +kernel
def t89575 : CertTree := (.conflictDup 0 3 8 10)
theorem t89575_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,7,8,9,2] [] [] t89575 = true := by
  decide +kernel
def t89574 : CertTree := (.advance 1 3 t129118)
theorem t89574_ok : checkTreeNode 11 72 10 [1,4,6,0,3,9,7,8,0,2] [] [] t89574 = true := by
  dsimp only [t89574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t129118_ok]
  decide +kernel
def t89573 : CertTree := (.conflictDup 2 4 6 8)
theorem t89573_ok : checkTreeNode 11 72 10 [1,4,6,9,3,0,7,8,0,2] [] [] t89573 = true := by
  decide +kernel
def t89572 : CertTree := (.dual 10001 [(667,p 0x54a4a0524e44831468a41852082902),(666,p 0x2a525025271e398a2c520c2904),(1334,p 0x29291a318a)] [])
theorem t89572_ok : checkTreeNode 11 72 10 [1,4,6,0,3,0,7,8,0,2] [9] [] t89572 = true := by
  decide +kernel
def t89069 : CertTree := (.branch false t128560 [(2,t128561),(4,t128562),(5,t128563)])
theorem t89069_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,9,7,6,2] [] [] t89069 = true := by
  dsimp only [t89069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128560_ok,t128561_ok,t128562_ok,t128563_ok]
  decide +kernel
def t89068 : CertTree := (.branch false t128556 [(2,t128557),(4,t128558),(6,t128559)])
theorem t89068_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,0,7,6,2] [] [] t89068 = true := by
  dsimp only [t89068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128556_ok,t128557_ok,t128558_ok,t128559_ok]
  decide +kernel
def t89067 : CertTree := (.branch false t128552 [(2,t128553),(5,t128554),(6,t128555)])
theorem t89067_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,0,7,6,2] [] [] t89067 = true := by
  dsimp only [t89067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128552_ok,t128553_ok,t128554_ok,t128555_ok]
  decide +kernel
def t89066 : CertTree := (.conflictDup 1 3 7 9)
theorem t89066_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,0,7,6,2] [] [] t89066 = true := by
  decide +kernel
def t89065 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t89065_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,0,7,6,2] [9] [] t89065 = true := by
  decide +kernel
def t89064 : CertTree := (.branch false t128548 [(2,t128549),(4,t128550),(5,t128551)])
theorem t89064_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,7,9,6,2] [] [] t89064 = true := by
  dsimp only [t89064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128548_ok,t128549_ok,t128550_ok,t128551_ok]
  decide +kernel
def t89063 : CertTree := (.branch false t128544 [(2,t128545),(4,t128546),(7,t128547)])
theorem t89063_ok : checkTreeNode 11 72 10 [1,4,0,3,0,9,7,0,6,2] [] [] t89063 = true := by
  dsimp only [t89063, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128544_ok,t128545_ok,t128546_ok,t128547_ok]
  decide +kernel
def t89062 : CertTree := (.branch false t128540 [(2,t128541),(5,t128542),(7,t128543)])
theorem t89062_ok : checkTreeNode 11 72 10 [1,4,0,3,9,0,7,0,6,2] [] [] t89062 = true := by
  dsimp only [t89062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128540_ok,t128541_ok,t128542_ok,t128543_ok]
  decide +kernel
def t89061 : CertTree := (.branch false t128536 [(4,t128537),(5,t128538),(7,t128539)])
theorem t89061_ok : checkTreeNode 11 72 10 [1,4,9,3,0,0,7,0,6,2] [] [] t89061 = true := by
  dsimp only [t89061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128536_ok,t128537_ok,t128538_ok,t128539_ok]
  decide +kernel
def t89060 : CertTree := (.branch false t128531 [(2,t128532),(4,t128533),(5,t128534),(7,t128535)])
theorem t89060_ok : checkTreeNode 11 72 10 [1,4,0,3,0,0,7,0,6,2] [9] [] t89060 = true := by
  dsimp only [t89060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128531_ok,t128532_ok,t128533_ok,t128534_ok,t128535_ok]
  decide +kernel
def t89059 : CertTree := (.branch false t128527 [(2,t128528),(4,t128529),(6,t128530)])
theorem t89059_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,9,6,2] [] [] t89059 = true := by
  dsimp only [t89059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128527_ok,t128528_ok,t128529_ok,t128530_ok]
  decide +kernel
def t89058 : CertTree := (.branch false t128523 [(2,t128524),(4,t128525),(7,t128526)])
theorem t89058_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,9,0,6,2] [] [] t89058 = true := by
  dsimp only [t89058, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128523_ok,t128524_ok,t128525_ok,t128526_ok]
  decide +kernel
def t89057 : CertTree := (.branch false t128519 [(2,t128520),(6,t128521),(7,t128522)])
theorem t89057_ok : checkTreeNode 11 72 10 [1,4,0,3,9,7,0,0,6,2] [] [] t89057 = true := by
  dsimp only [t89057, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128519_ok,t128520_ok,t128521_ok,t128522_ok]
  decide +kernel
def t89056 : CertTree := (.branch false t128515 [(4,t128516),(6,t128517),(7,t128518)])
theorem t89056_ok : checkTreeNode 11 72 10 [1,4,9,3,0,7,0,0,6,2] [] [] t89056 = true := by
  dsimp only [t89056, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128515_ok,t128516_ok,t128517_ok,t128518_ok]
  decide +kernel
def t89055 : CertTree := (.branch false t128510 [(2,t128511),(4,t128512),(6,t128513),(7,t128514)])
theorem t89055_ok : checkTreeNode 11 72 10 [1,4,0,3,0,7,0,0,6,2] [9] [] t89055 = true := by
  dsimp only [t89055, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128510_ok,t128511_ok,t128512_ok,t128513_ok,t128514_ok]
  decide +kernel
def t89054 : CertTree := (.advance 3 5 t128509)
theorem t89054_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,0,9,6,2] [] [] t89054 = true := by
  dsimp only [t89054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128509_ok]
  decide +kernel
def t89053 : CertTree := (.advance 3 5 t128508)
theorem t89053_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,9,0,6,2] [] [] t89053 = true := by
  dsimp only [t89053, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128508_ok]
  decide +kernel
def t89052 : CertTree := (.advance 3 5 t128507)
theorem t89052_ok : checkTreeNode 11 72 10 [1,4,0,3,7,9,0,0,6,2] [] [] t89052 = true := by
  dsimp only [t89052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128507_ok]
  decide +kernel
def t89051 : CertTree := (.dual 2 [(2,p 0x89e318c)] [])
theorem t89051_ok : checkTreeNode 11 72 10 [1,4,9,3,7,0,0,0,6,2] [] [] t89051 = true := by
  decide +kernel
def t89050 : CertTree := (.dual 1 [(1,p 0x113c631818c6)] [])
theorem t89050_ok : checkTreeNode 11 72 10 [1,4,0,3,7,0,0,0,6,2] [9] [] t89050 = true := by
  decide +kernel
def t53866 : CertTree := (.advance 8 10 t89581)
theorem t53866_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,0,8,7,2] [] [] t53866 = true := by
  dsimp only [t53866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89581_ok]
  decide +kernel
def t53865 : CertTree := (.advance 8 10 t89580)
theorem t53865_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,8,0,7,2] [] [] t53865 = true := by
  dsimp only [t53865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89580_ok]
  decide +kernel
def t53864 : CertTree := (.conflictDup 0 3 4 6)
theorem t53864_ok : checkTreeNode 11 72 9 [1,4,6,0,3,8,0,0,7,2] [] [] t53864 = true := by
  decide +kernel
def t53863 : CertTree := (.conflictDup 0 3 3 5)
theorem t53863_ok : checkTreeNode 11 72 9 [1,4,6,8,3,0,0,0,7,2] [] [] t53863 = true := by
  decide +kernel
def t53862 : CertTree := (.dual 5 [(1,p 0x54f3463142908),(1,p 0x4cf3463142908),(1,p 0x3c63182108)] [])
theorem t53862_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,0,0,7,2] [8] [] t53862 = true := by
  decide +kernel
def t53861 : CertTree := (.conflictDup 1 3 8 10)
theorem t53861_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,0,7,8,2] [] [] t53861 = true := by
  decide +kernel
def t53860 : CertTree := (.branch false t89576 [(3,t89577),(5,t89578),(8,t89579)])
theorem t53860_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,8,7,0,2] [] [] t53860 = true := by
  dsimp only [t53860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89576_ok,t89577_ok,t89578_ok,t89579_ok]
  decide +kernel
def t53859 : CertTree := (.conflictDup 0 3 4 6)
theorem t53859_ok : checkTreeNode 11 72 9 [1,4,6,0,3,8,0,7,0,2] [] [] t53859 = true := by
  decide +kernel
def t53858 : CertTree := (.conflictDup 0 3 3 5)
theorem t53858_ok : checkTreeNode 11 72 9 [1,4,6,8,3,0,0,7,0,2] [] [] t53858 = true := by
  decide +kernel
def t53857 : CertTree := (.dual 10001 [(667,p 0xa94941544831468a41852082902),(666,p 0x54a4a099e398a2c520c2904),(1334,p 0xa4a479a318a)] [])
theorem t53857_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,0,7,0,2] [8] [] t53857 = true := by
  decide +kernel
def t53856 : CertTree := (.conflictDup 1 3 8 10)
theorem t53856_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,7,0,8,2] [] [] t53856 = true := by
  decide +kernel
def t53855 : CertTree := (.branch false t89572 [(3,t89573),(5,t89574),(8,t89575)])
theorem t53855_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,7,8,0,2] [] [] t53855 = true := by
  dsimp only [t53855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89572_ok,t89573_ok,t89574_ok,t89575_ok]
  decide +kernel
def t53854 : CertTree := (.conflictDup 0 3 4 6)
theorem t53854_ok : checkTreeNode 11 72 9 [1,4,6,0,3,8,7,0,0,2] [] [] t53854 = true := by
  decide +kernel
def t53853 : CertTree := (.conflictDup 0 3 3 5)
theorem t53853_ok : checkTreeNode 11 72 9 [1,4,6,8,3,0,7,0,0,2] [] [] t53853 = true := by
  decide +kernel
def t53852 : CertTree := (.dual 10001 [(667,p 0xaaa520e44831468a41852082902),(666,p 0x55525071e398a2c520c2904),(1334,p 0x1521081a318a)] [])
theorem t53852_ok : checkTreeNode 11 72 9 [1,4,6,0,3,0,7,0,0,2] [8] [] t53852 = true := by
  decide +kernel
def t53513 : CertTree := (.branch false t89065 [(2,t89066),(4,t89067),(5,t89068),(6,t89069)])
theorem t53513_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,0,7,6,2] [] [] t53513 = true := by
  dsimp only [t53513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89065_ok,t89066_ok,t89067_ok,t89068_ok,t89069_ok]
  decide +kernel
def t53512 : CertTree := (.branch false t89060 [(2,t89061),(4,t89062),(5,t89063),(7,t89064)])
theorem t53512_ok : checkTreeNode 11 72 9 [1,4,0,3,0,0,7,0,6,2] [] [] t53512 = true := by
  dsimp only [t53512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89060_ok,t89061_ok,t89062_ok,t89063_ok,t89064_ok]
  decide +kernel
def t53511 : CertTree := (.branch false t89055 [(2,t89056),(4,t89057),(6,t89058),(7,t89059)])
theorem t53511_ok : checkTreeNode 11 72 9 [1,4,0,3,0,7,0,0,6,2] [] [] t53511 = true := by
  dsimp only [t53511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89055_ok,t89056_ok,t89057_ok,t89058_ok,t89059_ok]
  decide +kernel
def t53510 : CertTree := (.branch false t89050 [(2,t89051),(5,t89052),(6,t89053),(7,t89054)])
theorem t53510_ok : checkTreeNode 11 72 9 [1,4,0,3,7,0,0,0,6,2] [] [] t53510 = true := by
  dsimp only [t53510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t89050_ok,t89051_ok,t89052_ok,t89053_ok,t89054_ok]
  decide +kernel
def t27667 : CertTree := (.branch false t53862 [(3,t53863),(5,t53864),(6,t53865),(7,t53866)])
theorem t27667_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,0,0,7,2] [] [] t27667 = true := by
  dsimp only [t27667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53862_ok,t53863_ok,t53864_ok,t53865_ok,t53866_ok]
  decide +kernel
def t27666 : CertTree := (.branch false t53857 [(3,t53858),(5,t53859),(6,t53860),(8,t53861)])
theorem t27666_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,0,7,0,2] [] [] t27666 = true := by
  dsimp only [t27666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53857_ok,t53858_ok,t53859_ok,t53860_ok,t53861_ok]
  decide +kernel
def t27665 : CertTree := (.branch false t53852 [(3,t53853),(5,t53854),(7,t53855),(8,t53856)])
theorem t27665_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,7,0,0,2] [] [] t27665 = true := by
  dsimp only [t27665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53852_ok,t53853_ok,t53854_ok,t53855_ok,t53856_ok]
  decide +kernel
def t27664 : CertTree := (.conflictDup 1 3 4 6)
theorem t27664_ok : checkTreeNode 11 72 8 [1,4,6,0,3,7,0,0,0,2] [] [] t27664 = true := by
  decide +kernel
def t27663 : CertTree := (.conflictDup 1 3 3 5)
theorem t27663_ok : checkTreeNode 11 72 8 [1,4,6,7,3,0,0,0,0,2] [] [] t27663 = true := by
  decide +kernel
def t27662 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t27662_ok : checkTreeNode 11 72 8 [1,4,6,0,3,0,0,0,0,2] [7] [] t27662 = true := by
  decide +kernel
def t27661 : CertTree := (.dual 10001 [(1667,p 0xaa278c628b1c318818c2),(833,p 0x89e68c628b1c318818c2),(833,p 0x113cd18c51618c6),(1667,p 0x44f18c61618c6)] [])
theorem t27661_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,0,7,2] [6] [] t27661 = true := by
  decide +kernel
def t27660 : CertTree := (.dual 16 [(1,p 0x1529282a890628f2c518828c2),(1,p 0x1529282278e628b1c318818c2),(1,p 0x1529282268c628b1c318818c2),(1,p 0x52523cd18c51618c6)] [])
theorem t27660_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,7,0,2] [6] [] t27660 = true := by
  decide +kernel
def t27659 : CertTree := (.dual 10000 [(833,p 0x1554a41c890628f2c518828c2),(834,p 0x1554841c78e628b1c318818c2)] [])
theorem t27659_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,7,0,0,2] [6] [] t27659 = true := by
  decide +kernel
def t27658 : CertTree := (.dual 4 [(1,p 0x155511ce60e728d24318818c2)] [])
theorem t27658_ok : checkTreeNode 11 72 8 [1,4,0,0,3,7,0,0,0,2] [6] [] t27658 = true := by
  decide +kernel
def t27657 : CertTree := (.dual 10 [(1,p 0x1555544731439882c518828c2),(1,p 0x1544f34631418c6),(1,p 0x2a89e318c)] [])
theorem t27657_ok : checkTreeNode 11 72 8 [1,4,0,7,3,0,0,0,0,2] [6] [] t27657 = true := by
  decide +kernel
def t27656 : CertTree := (.dual 10001 [(667,p 0x1555544831468a41852082902),(666,p 0xaaa99e398a2c520c2904),(1334,p 0xaa279a318a)] [])
theorem t27656_ok : checkTreeNode 11 72 8 [1,4,7,0,3,0,0,0,0,2] [6] [] t27656 = true := by
  decide +kernel
def t27655 : CertTree := (.dual 30 [(1,p 0x2aaaaa90628f34518828c2),(2,p 0x2aaaa88e628d2c418820c2),(2,p 0x2aa9e78c628b1c318818c2),(1,p 0x52523c63182108)] [])
theorem t27655_ok : checkTreeNode 11 72 8 [1,4,0,0,3,0,0,0,0,2] [7,6] [] t27655 = true := by
  decide +kernel
def t27430 : CertTree := (.advance 8 10 t53513)
theorem t27430_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,7,6,2] [] [] t27430 = true := by
  dsimp only [t27430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53513_ok]
  decide +kernel
def t27429 : CertTree := (.advance 8 10 t53512)
theorem t27429_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,7,0,6,2] [] [] t27429 = true := by
  dsimp only [t27429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53512_ok]
  decide +kernel
def t27428 : CertTree := (.advance 8 10 t53511)
theorem t27428_ok : checkTreeNode 11 72 8 [1,4,0,3,0,7,0,0,6,2] [] [] t27428 = true := by
  dsimp only [t27428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53511_ok]
  decide +kernel
def t27427 : CertTree := (.advance 8 10 t53510)
theorem t27427_ok : checkTreeNode 11 72 8 [1,4,0,3,7,0,0,0,6,2] [] [] t27427 = true := by
  dsimp only [t27427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t53510_ok]
  decide +kernel
def t27426 : CertTree := (.dual 1 [(1,p 0x2279a294a)] [])
theorem t27426_ok : checkTreeNode 11 72 8 [1,4,7,3,0,0,0,0,6,2] [] [] t27426 = true := by
  decide +kernel
def t27425 : CertTree := (.dual 10002 [(1667,p 0xaa279a314824418820c2),(3333,p 0x2279a294a)] [])
theorem t27425_ok : checkTreeNode 11 72 8 [1,4,0,3,0,0,0,0,6,2] [7] [] t27425 = true := by
  decide +kernel
def t11423 : CertTree := (.branch false t27662 [(3,t27663),(5,t27664),(6,t27665),(7,t27666),(8,t27667)])
theorem t11423_ok : checkTreeNode 11 72 7 [1,4,6,0,3,0,0,0,0,2] [] [] t11423 = true := by
  dsimp only [t11423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27662_ok,t27663_ok,t27664_ok,t27665_ok,t27666_ok,t27667_ok]
  decide +kernel
def t11422 : CertTree := (.branch false t27655 [(2,t27656),(3,t27657),(5,t27658),(6,t27659),(7,t27660),(8,t27661)])
theorem t11422_ok : checkTreeNode 11 72 7 [1,4,0,0,3,0,0,0,0,2] [6] [] t11422 = true := by
  dsimp only [t11422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27655_ok,t27656_ok,t27657_ok,t27658_ok,t27659_ok,t27660_ok,t27661_ok]
  decide +kernel
def t11274 : CertTree := (.branch false t27425 [(2,t27426),(4,t27427),(5,t27428),(6,t27429),(7,t27430)])
theorem t11274_ok : checkTreeNode 11 72 7 [1,4,0,3,0,0,0,0,6,2] [] [] t11274 = true := by
  dsimp only [t11274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27425_ok,t27426_ok,t27427_ok,t27428_ok,t27429_ok,t27430_ok]
  decide +kernel
end Pure11L72
