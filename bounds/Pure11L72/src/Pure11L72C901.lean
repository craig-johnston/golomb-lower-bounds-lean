import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t218620 : CertTree := (.conflictDup 0 6 6 10)
theorem t218620_ok : checkTreeNode 11 72 14 [3,2,13,1,8,6,12,10,7,4] [] [] t218620 = true := by
  decide +kernel
def t218619 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218619_ok : checkTreeNode 11 72 14 [3,2,0,1,8,6,12,10,7,4] [13] [] t218619 = true := by
  decide +kernel
def t218618 : CertTree := (.conflictDup 0 4 7 9)
theorem t218618_ok : checkTreeNode 11 72 14 [3,2,13,1,8,6,10,12,7,4] [] [] t218618 = true := by
  decide +kernel
def t218617 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218617_ok : checkTreeNode 11 72 14 [3,2,0,1,8,6,10,12,7,4] [13] [] t218617 = true := by
  decide +kernel
def t218616 : CertTree := (.conflictDup 1 5 7 10)
theorem t218616_ok : checkTreeNode 11 72 14 [3,2,13,1,6,9,11,10,8,4] [] [] t218616 = true := by
  decide +kernel
def t218615 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t218615_ok : checkTreeNode 11 72 14 [3,2,0,1,6,9,11,10,8,4] [13] [] t218615 = true := by
  decide +kernel
def t204561 : CertTree := (.conflictDup 4 7 7 10)
theorem t204561_ok : checkTreeNode 11 72 13 [3,2,0,1,9,6,8,12,7,4] [] [] t204561 = true := by
  decide +kernel
def t204560 : CertTree := (.conflictDup 1 3 5 7)
theorem t204560_ok : checkTreeNode 11 72 13 [3,2,12,1,9,6,8,0,7,4] [] [] t204560 = true := by
  decide +kernel
def t204559 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204559_ok : checkTreeNode 11 72 13 [3,2,0,1,9,6,8,0,7,4] [12] [] t204559 = true := by
  decide +kernel
def t204558 : CertTree := (.branch false t218619 [(2,t218620)])
theorem t204558_ok : checkTreeNode 11 72 13 [3,2,0,1,8,6,12,10,7,4] [] [] t204558 = true := by
  dsimp only [t204558, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218619_ok,t218620_ok]
  decide +kernel
def t204557 : CertTree := (.conflictDup 2 5 7 10)
theorem t204557_ok : checkTreeNode 11 72 13 [3,2,12,1,8,6,0,10,7,4] [] [] t204557 = true := by
  decide +kernel
def t204556 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t204556_ok : checkTreeNode 11 72 13 [3,2,0,1,8,6,0,10,7,4] [12] [] t204556 = true := by
  decide +kernel
def t204555 : CertTree := (.branch false t218617 [(2,t218618)])
theorem t204555_ok : checkTreeNode 11 72 13 [3,2,0,1,8,6,10,12,7,4] [] [] t204555 = true := by
  dsimp only [t204555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218617_ok,t218618_ok]
  decide +kernel
def t204554 : CertTree := (.conflictDup 1 3 4 6)
theorem t204554_ok : checkTreeNode 11 72 13 [3,2,12,1,8,6,10,0,7,4] [] [] t204554 = true := by
  decide +kernel
def t204553 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204553_ok : checkTreeNode 11 72 13 [3,2,0,1,8,6,10,0,7,4] [12] [] t204553 = true := by
  decide +kernel
def t204552 : CertTree := (.branch false t218615 [(2,t218616)])
theorem t204552_ok : checkTreeNode 11 72 13 [3,2,0,1,6,9,11,10,8,4] [] [] t204552 = true := by
  dsimp only [t204552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218615_ok,t218616_ok]
  decide +kernel
def t204551 : CertTree := (.conflictDup 1 3 8 10)
theorem t204551_ok : checkTreeNode 11 72 13 [3,2,12,1,6,9,11,8,10,4] [] [] t204551 = true := by
  decide +kernel
def t204550 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t204550_ok : checkTreeNode 11 72 13 [3,2,0,1,6,9,11,8,10,4] [12] [] t204550 = true := by
  decide +kernel
def t204346 : CertTree := (.conflictDup 4 6 7 10)
theorem t204346_ok : checkTreeNode 11 72 13 [2,8,0,1,4,12,11,7,6,3] [] [] t204346 = true := by
  decide +kernel
def t204345 : CertTree := (.conflictDup 2 4 7 9)
theorem t204345_ok : checkTreeNode 11 72 13 [2,8,12,1,4,0,11,7,6,3] [] [] t204345 = true := by
  decide +kernel
def t204344 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204344_ok : checkTreeNode 11 72 13 [2,8,0,1,4,0,11,7,6,3] [12] [] t204344 = true := by
  decide +kernel
def t204343 : CertTree := (.conflictDup 3 6 7 9)
theorem t204343_ok : checkTreeNode 11 72 13 [2,8,0,1,4,12,7,11,6,3] [] [] t204343 = true := by
  decide +kernel
def t204342 : CertTree := (.conflictDup 1 3 7 10)
theorem t204342_ok : checkTreeNode 11 72 13 [2,8,12,1,4,0,7,11,6,3] [] [] t204342 = true := by
  decide +kernel
def t204341 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204341_ok : checkTreeNode 11 72 13 [2,8,0,1,4,0,7,11,6,3] [12] [] t204341 = true := by
  decide +kernel
def t204340 : CertTree := (.conflictDup 5 7 7 9)
theorem t204340_ok : checkTreeNode 11 72 13 [2,8,0,1,4,11,7,12,6,3] [] [] t204340 = true := by
  decide +kernel
def t204339 : CertTree := (.conflictDup 0 3 4 7)
theorem t204339_ok : checkTreeNode 11 72 13 [2,8,12,1,4,11,7,0,6,3] [] [] t204339 = true := by
  decide +kernel
def t204338 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204338_ok : checkTreeNode 11 72 13 [2,8,0,1,4,11,7,0,6,3] [12] [] t204338 = true := by
  decide +kernel
def t179204 : CertTree := (.branch false t204559 [(2,t204560),(7,t204561)])
theorem t179204_ok : checkTreeNode 11 72 12 [3,2,0,1,9,6,8,0,7,4] [] [] t179204 = true := by
  dsimp only [t179204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204559_ok,t204560_ok,t204561_ok]
  decide +kernel
def t179203 : CertTree := (.branch false t204556 [(2,t204557),(6,t204558)])
theorem t179203_ok : checkTreeNode 11 72 12 [3,2,0,1,8,6,0,10,7,4] [] [] t179203 = true := by
  dsimp only [t179203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204556_ok,t204557_ok,t204558_ok]
  decide +kernel
def t179202 : CertTree := (.branch false t204553 [(2,t204554),(7,t204555)])
theorem t179202_ok : checkTreeNode 11 72 12 [3,2,0,1,8,6,10,0,7,4] [] [] t179202 = true := by
  dsimp only [t179202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204553_ok,t204554_ok,t204555_ok]
  decide +kernel
def t179201 : CertTree := (.conflictDup 3 6 8 10)
theorem t179201_ok : checkTreeNode 11 72 12 [3,2,0,1,8,6,10,7,11,4] [] [] t179201 = true := by
  decide +kernel
def t179200 : CertTree := (.conflictDup 0 4 6 8)
theorem t179200_ok : checkTreeNode 11 72 12 [3,2,11,1,8,6,10,7,0,4] [] [] t179200 = true := by
  decide +kernel
def t179199 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179199_ok : checkTreeNode 11 72 12 [3,2,0,1,8,6,10,7,0,4] [11] [] t179199 = true := by
  decide +kernel
def t179198 : CertTree := (.conflictDup 3 7 7 10)
theorem t179198_ok : checkTreeNode 11 72 12 [3,2,0,1,9,6,7,11,8,4] [] [] t179198 = true := by
  decide +kernel
def t179197 : CertTree := (.conflictDup 2 4 8 10)
theorem t179197_ok : checkTreeNode 11 72 12 [3,2,11,1,9,6,7,0,8,4] [] [] t179197 = true := by
  decide +kernel
def t179196 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179196_ok : checkTreeNode 11 72 12 [3,2,0,1,9,6,7,0,8,4] [11] [] t179196 = true := by
  decide +kernel
def t179195 : CertTree := (.conflictDup 5 7 7 10)
theorem t179195_ok : checkTreeNode 11 72 12 [3,2,0,1,6,11,10,9,8,4] [] [] t179195 = true := by
  decide +kernel
def t179194 : CertTree := (.conflictDup 2 4 8 10)
theorem t179194_ok : checkTreeNode 11 72 12 [3,2,11,1,6,0,10,9,8,4] [] [] t179194 = true := by
  decide +kernel
def t179193 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179193_ok : checkTreeNode 11 72 12 [3,2,0,1,6,0,10,9,8,4] [11] [] t179193 = true := by
  decide +kernel
def t179192 : CertTree := (.conflictDup 3 6 7 9)
theorem t179192_ok : checkTreeNode 11 72 12 [3,2,0,1,6,11,9,10,8,4] [] [] t179192 = true := by
  decide +kernel
def t179191 : CertTree := (.conflictDup 2 4 8 10)
theorem t179191_ok : checkTreeNode 11 72 12 [3,2,11,1,6,0,9,10,8,4] [] [] t179191 = true := by
  decide +kernel
def t179190 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179190_ok : checkTreeNode 11 72 12 [3,2,0,1,6,0,9,10,8,4] [11] [] t179190 = true := by
  decide +kernel
def t179189 : CertTree := (.conflictDup 5 7 7 9)
theorem t179189_ok : checkTreeNode 11 72 12 [3,2,0,1,6,10,9,11,8,4] [] [] t179189 = true := by
  decide +kernel
def t179188 : CertTree := (.conflictDup 2 4 8 10)
theorem t179188_ok : checkTreeNode 11 72 12 [3,2,11,1,6,10,9,0,8,4] [] [] t179188 = true := by
  decide +kernel
def t179187 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179187_ok : checkTreeNode 11 72 12 [3,2,0,1,6,10,9,0,8,4] [11] [] t179187 = true := by
  decide +kernel
def t179186 : CertTree := (.advance 8 10 t204552)
theorem t179186_ok : checkTreeNode 11 72 12 [3,2,0,1,6,9,11,10,8,4] [] [] t179186 = true := by
  dsimp only [t179186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204552_ok]
  decide +kernel
def t179185 : CertTree := (.conflictDup 2 4 8 10)
theorem t179185_ok : checkTreeNode 11 72 12 [3,2,11,1,6,9,0,10,8,4] [] [] t179185 = true := by
  decide +kernel
def t179184 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179184_ok : checkTreeNode 11 72 12 [3,2,0,1,6,9,0,10,8,4] [11] [] t179184 = true := by
  decide +kernel
def t179183 : CertTree := (.conflictDup 5 7 7 9)
theorem t179183_ok : checkTreeNode 11 72 12 [3,2,0,1,6,9,10,11,8,4] [] [] t179183 = true := by
  decide +kernel
def t179182 : CertTree := (.conflictDup 2 4 8 10)
theorem t179182_ok : checkTreeNode 11 72 12 [3,2,11,1,6,9,10,0,8,4] [] [] t179182 = true := by
  decide +kernel
def t179181 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179181_ok : checkTreeNode 11 72 12 [3,2,0,1,6,9,10,0,8,4] [11] [] t179181 = true := by
  decide +kernel
def t179180 : CertTree := (.conflictDup 5 7 7 10)
theorem t179180_ok : checkTreeNode 11 72 12 [3,2,0,1,6,11,10,8,9,4] [] [] t179180 = true := by
  decide +kernel
def t179179 : CertTree := (.conflictDup 1 3 8 10)
theorem t179179_ok : checkTreeNode 11 72 12 [3,2,11,1,6,0,10,8,9,4] [] [] t179179 = true := by
  decide +kernel
def t179178 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179178_ok : checkTreeNode 11 72 12 [3,2,0,1,6,0,10,8,9,4] [11] [] t179178 = true := by
  decide +kernel
def t179177 : CertTree := (.conflictDup 3 6 7 9)
theorem t179177_ok : checkTreeNode 11 72 12 [3,2,0,1,6,11,9,8,10,4] [] [] t179177 = true := by
  decide +kernel
def t179176 : CertTree := (.conflictDup 1 4 8 10)
theorem t179176_ok : checkTreeNode 11 72 12 [3,2,11,1,6,0,9,8,10,4] [] [] t179176 = true := by
  decide +kernel
def t179175 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179175_ok : checkTreeNode 11 72 12 [3,2,0,1,6,0,9,8,10,4] [11] [] t179175 = true := by
  decide +kernel
def t179174 : CertTree := (.branch false t204550 [(2,t204551)])
theorem t179174_ok : checkTreeNode 11 72 12 [3,2,0,1,6,9,11,8,10,4] [] [] t179174 = true := by
  dsimp only [t179174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204550_ok,t204551_ok]
  decide +kernel
def t179173 : CertTree := (.conflictDup 1 4 8 10)
theorem t179173_ok : checkTreeNode 11 72 12 [3,2,11,1,6,9,0,8,10,4] [] [] t179173 = true := by
  decide +kernel
def t179172 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179172_ok : checkTreeNode 11 72 12 [3,2,0,1,6,9,0,8,10,4] [11] [] t179172 = true := by
  decide +kernel
def t179171 : CertTree := (.conflictDup 5 7 7 9)
theorem t179171_ok : checkTreeNode 11 72 12 [3,2,0,1,6,11,8,10,9,4] [] [] t179171 = true := by
  decide +kernel
def t179170 : CertTree := (.conflictDup 1 3 8 10)
theorem t179170_ok : checkTreeNode 11 72 12 [3,2,11,1,6,0,8,10,9,4] [] [] t179170 = true := by
  decide +kernel
def t179169 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179169_ok : checkTreeNode 11 72 12 [3,2,0,1,6,0,8,10,9,4] [11] [] t179169 = true := by
  decide +kernel
def t179168 : CertTree := (.conflictDup 4 7 7 10)
theorem t179168_ok : checkTreeNode 11 72 12 [3,2,0,1,6,10,8,11,9,4] [] [] t179168 = true := by
  decide +kernel
def t179167 : CertTree := (.conflictDup 1 3 8 10)
theorem t179167_ok : checkTreeNode 11 72 12 [3,2,11,1,6,10,8,0,9,4] [] [] t179167 = true := by
  decide +kernel
def t179166 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179166_ok : checkTreeNode 11 72 12 [3,2,0,1,6,10,8,0,9,4] [11] [] t179166 = true := by
  decide +kernel
def t179165 : CertTree := (.conflictDup 5 7 7 9)
theorem t179165_ok : checkTreeNode 11 72 12 [3,2,0,1,6,11,8,9,10,4] [] [] t179165 = true := by
  decide +kernel
def t179164 : CertTree := (.conflictDup 1 4 8 10)
theorem t179164_ok : checkTreeNode 11 72 12 [3,2,11,1,6,0,8,9,10,4] [] [] t179164 = true := by
  decide +kernel
def t179163 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179163_ok : checkTreeNode 11 72 12 [3,2,0,1,6,0,8,9,10,4] [11] [] t179163 = true := by
  decide +kernel
def t179162 : CertTree := (.conflictDup 5 7 7 9)
theorem t179162_ok : checkTreeNode 11 72 12 [3,2,0,1,6,8,11,10,9,4] [] [] t179162 = true := by
  decide +kernel
def t179161 : CertTree := (.conflictDup 1 3 8 10)
theorem t179161_ok : checkTreeNode 11 72 12 [3,2,11,1,6,8,0,10,9,4] [] [] t179161 = true := by
  decide +kernel
def t179160 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179160_ok : checkTreeNode 11 72 12 [3,2,0,1,6,8,0,10,9,4] [11] [] t179160 = true := by
  decide +kernel
def t179159 : CertTree := (.conflictDup 4 7 7 10)
theorem t179159_ok : checkTreeNode 11 72 12 [3,2,0,1,6,8,10,11,9,4] [] [] t179159 = true := by
  decide +kernel
def t179158 : CertTree := (.conflictDup 1 3 8 10)
theorem t179158_ok : checkTreeNode 11 72 12 [3,2,11,1,6,8,10,0,9,4] [] [] t179158 = true := by
  decide +kernel
def t179157 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179157_ok : checkTreeNode 11 72 12 [3,2,0,1,6,8,10,0,9,4] [11] [] t179157 = true := by
  decide +kernel
def t178881 : CertTree := (.conflictDup 3 6 7 10)
theorem t178881_ok : checkTreeNode 11 72 12 [2,10,0,1,4,11,8,7,6,3] [] [] t178881 = true := by
  decide +kernel
def t178880 : CertTree := (.conflictDup 2 5 7 10)
theorem t178880_ok : checkTreeNode 11 72 12 [2,10,11,1,4,0,8,7,6,3] [] [] t178880 = true := by
  decide +kernel
def t178879 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178879_ok : checkTreeNode 11 72 12 [2,10,0,1,4,0,8,7,6,3] [11] [] t178879 = true := by
  decide +kernel
def t178878 : CertTree := (.branch false t204344 [(2,t204345),(5,t204346)])
theorem t178878_ok : checkTreeNode 11 72 12 [2,8,0,1,4,0,11,7,6,3] [] [] t178878 = true := by
  dsimp only [t178878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204344_ok,t204345_ok,t204346_ok]
  decide +kernel
def t178877 : CertTree := (.conflictDup 3 6 7 10)
theorem t178877_ok : checkTreeNode 11 72 12 [2,8,0,1,4,11,0,7,6,3] [] [] t178877 = true := by
  decide +kernel
def t178876 : CertTree := (.conflictDup 2 5 7 10)
theorem t178876_ok : checkTreeNode 11 72 12 [2,8,11,1,4,0,0,7,6,3] [] [] t178876 = true := by
  decide +kernel
def t178875 : CertTree := (.dual 16 [(1,p 0x153c631431882c518828c2),(1,p 0x113c631431882c418820c2),(8,p 0x1e318c)] [])
theorem t178875_ok : checkTreeNode 11 72 12 [2,8,0,1,4,0,0,7,6,3] [11] [] t178875 = true := by
  decide +kernel
def t178874 : CertTree := (.conflictDup 4 6 6 8)
theorem t178874_ok : checkTreeNode 11 72 12 [2,10,0,1,4,11,7,8,6,3] [] [] t178874 = true := by
  decide +kernel
def t178873 : CertTree := (.conflictDup 0 4 6 10)
theorem t178873_ok : checkTreeNode 11 72 12 [2,10,11,1,4,0,7,8,6,3] [] [] t178873 = true := by
  decide +kernel
def t178872 : CertTree := (.dual 8 [(1,p 0x44831439882c518820c2)] [])
theorem t178872_ok : checkTreeNode 11 72 12 [2,10,0,1,4,0,7,8,6,3] [11] [] t178872 = true := by
  decide +kernel
def t178871 : CertTree := (.branch false t204341 [(2,t204342),(5,t204343)])
theorem t178871_ok : checkTreeNode 11 72 12 [2,8,0,1,4,0,7,11,6,3] [] [] t178871 = true := by
  dsimp only [t178871, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204341_ok,t204342_ok,t204343_ok]
  decide +kernel
def t178870 : CertTree := (.branch false t204338 [(2,t204339),(7,t204340)])
theorem t178870_ok : checkTreeNode 11 72 12 [2,8,0,1,4,11,7,0,6,3] [] [] t178870 = true := by
  dsimp only [t178870, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204338_ok,t204339_ok,t204340_ok]
  decide +kernel
def t178869 : CertTree := (.dual 7 [(1,p 0x2a520e4473143988)] [])
theorem t178869_ok : checkTreeNode 11 72 12 [2,8,11,1,4,0,7,0,6,3] [] [] t178869 = true := by
  decide +kernel
def t178868 : CertTree := (.dual 10003 [(1429,p 0x2a520e3c731439882c418820c2),(1428,p 0x8420318c)] [])
theorem t178868_ok : checkTreeNode 11 72 12 [2,8,0,1,4,0,7,0,6,3] [11] [] t178868 = true := by
  decide +kernel
def t145398 : CertTree := (.conflictDup 3 5 8 10)
theorem t145398_ok : checkTreeNode 11 72 11 [3,2,0,1,10,6,8,9,7,4] [] [] t145398 = true := by
  decide +kernel
def t145397 : CertTree := (.conflictDup 2 4 8 10)
theorem t145397_ok : checkTreeNode 11 72 11 [3,2,10,1,0,6,8,9,7,4] [] [] t145397 = true := by
  decide +kernel
def t145396 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145396_ok : checkTreeNode 11 72 11 [3,2,0,1,0,6,8,9,7,4] [10] [] t145396 = true := by
  decide +kernel
def t145395 : CertTree := (.advance 8 10 t179204)
theorem t145395_ok : checkTreeNode 11 72 11 [3,2,0,1,9,6,8,0,7,4] [] [] t145395 = true := by
  dsimp only [t145395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179204_ok]
  decide +kernel
def t145394 : CertTree := (.advance 8 10 t179203)
theorem t145394_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,0,10,7,4] [] [] t145394 = true := by
  dsimp only [t145394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179203_ok]
  decide +kernel
def t145393 : CertTree := (.advance 8 10 t179202)
theorem t145393_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,10,0,7,4] [] [] t145393 = true := by
  dsimp only [t145393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179202_ok]
  decide +kernel
def t145392 : CertTree := (.conflictDup 2 4 8 10)
theorem t145392_ok : checkTreeNode 11 72 11 [3,2,10,1,8,6,0,0,7,4] [] [] t145392 = true := by
  decide +kernel
def t145391 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t145391_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,0,0,7,4] [10] [] t145391 = true := by
  decide +kernel
def t145390 : CertTree := (.conflictDup 4 6 7 9)
theorem t145390_ok : checkTreeNode 11 72 11 [3,2,0,1,10,6,8,7,9,4] [] [] t145390 = true := by
  decide +kernel
def t145389 : CertTree := (.conflictDup 1 4 8 10)
theorem t145389_ok : checkTreeNode 11 72 11 [3,2,10,1,0,6,8,7,9,4] [] [] t145389 = true := by
  decide +kernel
def t145388 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145388_ok : checkTreeNode 11 72 11 [3,2,0,1,0,6,8,7,9,4] [10] [] t145388 = true := by
  decide +kernel
def t145387 : CertTree := (.conflictDup 4 6 8 10)
theorem t145387_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,0,7,10,4] [] [] t145387 = true := by
  decide +kernel
def t145386 : CertTree := (.branch false t179199 [(2,t179200),(8,t179201)])
theorem t145386_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,10,7,0,4] [] [] t145386 = true := by
  dsimp only [t145386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179199_ok,t179200_ok,t179201_ok]
  decide +kernel
def t145385 : CertTree := (.conflictDup 0 3 3 6)
theorem t145385_ok : checkTreeNode 11 72 11 [3,2,10,1,8,6,0,7,0,4] [] [] t145385 = true := by
  decide +kernel
def t145384 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145384_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,0,7,0,4] [10] [] t145384 = true := by
  decide +kernel
def t145383 : CertTree := (.conflictDup 3 6 7 9)
theorem t145383_ok : checkTreeNode 11 72 11 [3,2,0,1,10,6,7,9,8,4] [] [] t145383 = true := by
  decide +kernel
def t145382 : CertTree := (.conflictDup 1 3 8 10)
theorem t145382_ok : checkTreeNode 11 72 11 [3,2,10,1,0,6,7,9,8,4] [] [] t145382 = true := by
  decide +kernel
def t145381 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145381_ok : checkTreeNode 11 72 11 [3,2,0,1,0,6,7,9,8,4] [10] [] t145381 = true := by
  decide +kernel
def t145380 : CertTree := (.branch false t179196 [(2,t179197),(7,t179198)])
theorem t145380_ok : checkTreeNode 11 72 11 [3,2,0,1,9,6,7,0,8,4] [] [] t145380 = true := by
  dsimp only [t145380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179196_ok,t179197_ok,t179198_ok]
  decide +kernel
def t145379 : CertTree := (.conflictDup 4 6 8 10)
theorem t145379_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,7,0,10,4] [] [] t145379 = true := by
  decide +kernel
def t145378 : CertTree := (.dual 11 [(1,p 0xa94940a49c4a4c34618828c2)] [])
theorem t145378_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,7,10,0,4] [] [] t145378 = true := by
  decide +kernel
def t145377 : CertTree := (.conflictDup 1 4 5 7)
theorem t145377_ok : checkTreeNode 11 72 11 [3,2,10,1,8,6,7,0,0,4] [] [] t145377 = true := by
  decide +kernel
def t145376 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t145376_ok : checkTreeNode 11 72 11 [3,2,0,1,8,6,7,0,0,4] [10] [] t145376 = true := by
  decide +kernel
def t145375 : CertTree := (.conflictDup 3 6 8 10)
theorem t145375_ok : checkTreeNode 11 72 11 [3,2,0,1,7,6,0,9,10,4] [] [] t145375 = true := by
  decide +kernel
def t145374 : CertTree := (.dual 10000 [(909,p 0x54a4a0524e34618828c2),(4546,p 0x4a52)] [])
theorem t145374_ok : checkTreeNode 11 72 11 [3,2,0,1,7,6,10,9,0,4] [] [] t145374 = true := by
  decide +kernel
def t145373 : CertTree := (.conflictDup 1 4 4 6)
theorem t145373_ok : checkTreeNode 11 72 11 [3,2,10,1,7,6,0,9,0,4] [] [] t145373 = true := by
  decide +kernel
def t145372 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145372_ok : checkTreeNode 11 72 11 [3,2,0,1,7,6,0,9,0,4] [10] [] t145372 = true := by
  decide +kernel
def t145371 : CertTree := (.branch false t179193 [(2,t179194),(5,t179195)])
theorem t145371_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,10,9,8,4] [] [] t145371 = true := by
  dsimp only [t145371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179193_ok,t179194_ok,t179195_ok]
  decide +kernel
def t145370 : CertTree := (.conflictDup 3 6 7 9)
theorem t145370_ok : checkTreeNode 11 72 11 [3,2,0,1,6,10,0,9,8,4] [] [] t145370 = true := by
  decide +kernel
def t145369 : CertTree := (.conflictDup 1 3 8 10)
theorem t145369_ok : checkTreeNode 11 72 11 [3,2,10,1,6,0,0,9,8,4] [] [] t145369 = true := by
  decide +kernel
def t145368 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t145368_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,0,9,8,4] [10] [] t145368 = true := by
  decide +kernel
def t145367 : CertTree := (.branch false t179190 [(2,t179191),(5,t179192)])
theorem t145367_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,9,10,8,4] [] [] t145367 = true := by
  dsimp only [t145367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179190_ok,t179191_ok,t179192_ok]
  decide +kernel
def t145366 : CertTree := (.branch false t179187 [(2,t179188),(7,t179189)])
theorem t145366_ok : checkTreeNode 11 72 11 [3,2,0,1,6,10,9,0,8,4] [] [] t145366 = true := by
  dsimp only [t145366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179187_ok,t179188_ok,t179189_ok]
  decide +kernel
def t145365 : CertTree := (.conflictDup 1 3 8 10)
theorem t145365_ok : checkTreeNode 11 72 11 [3,2,10,1,6,0,9,0,8,4] [] [] t145365 = true := by
  decide +kernel
def t145364 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145364_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,9,0,8,4] [10] [] t145364 = true := by
  decide +kernel
def t145363 : CertTree := (.branch false t179184 [(2,t179185),(6,t179186)])
theorem t145363_ok : checkTreeNode 11 72 11 [3,2,0,1,6,9,0,10,8,4] [] [] t145363 = true := by
  dsimp only [t145363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179184_ok,t179185_ok,t179186_ok]
  decide +kernel
def t145362 : CertTree := (.branch false t179181 [(2,t179182),(7,t179183)])
theorem t145362_ok : checkTreeNode 11 72 11 [3,2,0,1,6,9,10,0,8,4] [] [] t145362 = true := by
  dsimp only [t145362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179181_ok,t179182_ok,t179183_ok]
  decide +kernel
def t145361 : CertTree := (.conflictDup 1 3 8 10)
theorem t145361_ok : checkTreeNode 11 72 11 [3,2,10,1,6,9,0,0,8,4] [] [] t145361 = true := by
  decide +kernel
def t145360 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t145360_ok : checkTreeNode 11 72 11 [3,2,0,1,6,9,0,0,8,4] [10] [] t145360 = true := by
  decide +kernel
def t145359 : CertTree := (.branch false t179178 [(2,t179179),(5,t179180)])
theorem t145359_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,10,8,9,4] [] [] t145359 = true := by
  dsimp only [t145359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179178_ok,t179179_ok,t179180_ok]
  decide +kernel
def t145358 : CertTree := (.conflictDup 3 6 7 9)
theorem t145358_ok : checkTreeNode 11 72 11 [3,2,0,1,6,10,0,8,9,4] [] [] t145358 = true := by
  decide +kernel
def t145357 : CertTree := (.conflictDup 1 4 8 10)
theorem t145357_ok : checkTreeNode 11 72 11 [3,2,10,1,6,0,0,8,9,4] [] [] t145357 = true := by
  decide +kernel
def t145356 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t145356_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,0,8,9,4] [10] [] t145356 = true := by
  decide +kernel
def t145355 : CertTree := (.branch false t179175 [(2,t179176),(5,t179177)])
theorem t145355_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,9,8,10,4] [] [] t145355 = true := by
  dsimp only [t145355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179175_ok,t179176_ok,t179177_ok]
  decide +kernel
def t145354 : CertTree := (.conflictDup 3 6 6 8)
theorem t145354_ok : checkTreeNode 11 72 11 [3,2,0,1,6,10,9,8,0,4] [] [] t145354 = true := by
  decide +kernel
def t145353 : CertTree := (.conflictDup 2 5 6 8)
theorem t145353_ok : checkTreeNode 11 72 11 [3,2,10,1,6,0,9,8,0,4] [] [] t145353 = true := by
  decide +kernel
def t145352 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145352_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,9,8,0,4] [10] [] t145352 = true := by
  decide +kernel
def t145351 : CertTree := (.branch false t179172 [(2,t179173),(6,t179174)])
theorem t145351_ok : checkTreeNode 11 72 11 [3,2,0,1,6,9,0,8,10,4] [] [] t145351 = true := by
  dsimp only [t145351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179172_ok,t179173_ok,t179174_ok]
  decide +kernel
def t145350 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2)] [])
theorem t145350_ok : checkTreeNode 11 72 11 [3,2,0,1,6,9,10,8,0,4] [] [] t145350 = true := by
  decide +kernel
def t145349 : CertTree := (.conflictDup 0 3 4 6)
theorem t145349_ok : checkTreeNode 11 72 11 [3,2,10,1,6,9,0,8,0,4] [] [] t145349 = true := by
  decide +kernel
def t145348 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145348_ok : checkTreeNode 11 72 11 [3,2,0,1,6,9,0,8,0,4] [10] [] t145348 = true := by
  decide +kernel
def t145347 : CertTree := (.branch false t179169 [(2,t179170),(5,t179171)])
theorem t145347_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,8,10,9,4] [] [] t145347 = true := by
  dsimp only [t145347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179169_ok,t179170_ok,t179171_ok]
  decide +kernel
def t145346 : CertTree := (.branch false t179166 [(2,t179167),(7,t179168)])
theorem t145346_ok : checkTreeNode 11 72 11 [3,2,0,1,6,10,8,0,9,4] [] [] t145346 = true := by
  dsimp only [t145346, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179166_ok,t179167_ok,t179168_ok]
  decide +kernel
def t145345 : CertTree := (.conflictDup 1 4 8 10)
theorem t145345_ok : checkTreeNode 11 72 11 [3,2,10,1,6,0,8,0,9,4] [] [] t145345 = true := by
  decide +kernel
def t145344 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145344_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,8,0,9,4] [10] [] t145344 = true := by
  decide +kernel
def t145343 : CertTree := (.branch false t179163 [(2,t179164),(5,t179165)])
theorem t145343_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,8,9,10,4] [] [] t145343 = true := by
  dsimp only [t145343, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179163_ok,t179164_ok,t179165_ok]
  decide +kernel
def t145342 : CertTree := (.conflictDup 3 6 6 8)
theorem t145342_ok : checkTreeNode 11 72 11 [3,2,0,1,6,10,8,9,0,4] [] [] t145342 = true := by
  decide +kernel
def t145341 : CertTree := (.conflictDup 2 5 6 8)
theorem t145341_ok : checkTreeNode 11 72 11 [3,2,10,1,6,0,8,9,0,4] [] [] t145341 = true := by
  decide +kernel
def t145340 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145340_ok : checkTreeNode 11 72 11 [3,2,0,1,6,0,8,9,0,4] [10] [] t145340 = true := by
  decide +kernel
def t145339 : CertTree := (.branch false t179160 [(2,t179161),(6,t179162)])
theorem t145339_ok : checkTreeNode 11 72 11 [3,2,0,1,6,8,0,10,9,4] [] [] t145339 = true := by
  dsimp only [t145339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179160_ok,t179161_ok,t179162_ok]
  decide +kernel
def t145338 : CertTree := (.branch false t179157 [(2,t179158),(7,t179159)])
theorem t145338_ok : checkTreeNode 11 72 11 [3,2,0,1,6,8,10,0,9,4] [] [] t145338 = true := by
  dsimp only [t145338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179157_ok,t179158_ok,t179159_ok]
  decide +kernel
def t145337 : CertTree := (.conflictDup 1 4 8 10)
theorem t145337_ok : checkTreeNode 11 72 11 [3,2,10,1,6,8,0,0,9,4] [] [] t145337 = true := by
  decide +kernel
def t145336 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t145336_ok : checkTreeNode 11 72 11 [3,2,0,1,6,8,0,0,9,4] [10] [] t145336 = true := by
  decide +kernel
def t145335 : CertTree := (.conflictDup 4 6 8 10)
theorem t145335_ok : checkTreeNode 11 72 11 [3,2,0,1,6,8,0,9,10,4] [] [] t145335 = true := by
  decide +kernel
def t145334 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2)] [])
theorem t145334_ok : checkTreeNode 11 72 11 [3,2,0,1,6,8,10,9,0,4] [] [] t145334 = true := by
  decide +kernel
def t145333 : CertTree := (.conflictDup 0 3 3 6)
theorem t145333_ok : checkTreeNode 11 72 11 [3,2,10,1,6,8,0,9,0,4] [] [] t145333 = true := by
  decide +kernel
def t145332 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145332_ok : checkTreeNode 11 72 11 [3,2,0,1,6,8,0,9,0,4] [10] [] t145332 = true := by
  decide +kernel
def t145027 : CertTree := (.conflictDup 3 6 6 8)
theorem t145027_ok : checkTreeNode 11 72 11 [2,0,0,1,4,10,8,7,6,3] [] [] t145027 = true := by
  decide +kernel
def t145026 : CertTree := (.conflictDup 2 5 6 8)
theorem t145026_ok : checkTreeNode 11 72 11 [2,0,10,1,4,0,8,7,6,3] [] [] t145026 = true := by
  decide +kernel
def t145025 : CertTree := (.branch false t178879 [(2,t178880),(5,t178881)])
theorem t145025_ok : checkTreeNode 11 72 11 [2,10,0,1,4,0,8,7,6,3] [] [] t145025 = true := by
  dsimp only [t145025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178879_ok,t178880_ok,t178881_ok]
  decide +kernel
def t145024 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t145024_ok : checkTreeNode 11 72 11 [2,0,0,1,4,0,8,7,6,3] [10] [] t145024 = true := by
  decide +kernel
def t145023 : CertTree := (.branch false t178875 [(2,t178876),(5,t178877),(6,t178878)])
theorem t145023_ok : checkTreeNode 11 72 11 [2,8,0,1,4,0,0,7,6,3] [] [] t145023 = true := by
  dsimp only [t145023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178875_ok,t178876_ok,t178877_ok,t178878_ok]
  decide +kernel
def t145022 : CertTree := (.conflictDup 5 7 7 10)
theorem t145022_ok : checkTreeNode 11 72 11 [2,0,0,1,4,10,7,8,6,3] [] [] t145022 = true := by
  decide +kernel
def t145021 : CertTree := (.conflictDup 2 5 6 8)
theorem t145021_ok : checkTreeNode 11 72 11 [2,0,10,1,4,0,7,8,6,3] [] [] t145021 = true := by
  decide +kernel
def t145020 : CertTree := (.branch false t178872 [(2,t178873),(5,t178874)])
theorem t145020_ok : checkTreeNode 11 72 11 [2,10,0,1,4,0,7,8,6,3] [] [] t145020 = true := by
  dsimp only [t145020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178872_ok,t178873_ok,t178874_ok]
  decide +kernel
def t145019 : CertTree := (.dual 10001 [(333,p 0x89062863105922082),(1000,p 0x88e62863105922082),(334,p 0x44731438e1082)] [])
theorem t145019_ok : checkTreeNode 11 72 11 [2,0,0,1,4,0,7,8,6,3] [10] [] t145019 = true := by
  decide +kernel
def t145018 : CertTree := (.branch false t178868 [(2,t178869),(5,t178870),(7,t178871)])
theorem t145018_ok : checkTreeNode 11 72 11 [2,8,0,1,4,0,7,0,6,3] [] [] t145018 = true := by
  dsimp only [t145018, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t178868_ok,t178869_ok,t178870_ok,t178871_ok]
  decide +kernel
def t106171 : CertTree := (.conflictDup 5 7 7 9)
theorem t106171_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,9,8,7,4] [] [] t106171 = true := by
  decide +kernel
def t106170 : CertTree := (.conflictDup 4 6 7 9)
theorem t106170_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,0,8,7,4] [] [] t106170 = true := by
  decide +kernel
def t106169 : CertTree := (.conflictDup 1 3 8 10)
theorem t106169_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,0,8,7,4] [] [] t106169 = true := by
  decide +kernel
def t106168 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106168_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,0,8,7,4] [9] [] t106168 = true := by
  decide +kernel
def t106167 : CertTree := (.branch false t145396 [(2,t145397),(4,t145398)])
theorem t106167_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,8,9,7,4] [] [] t106167 = true := by
  dsimp only [t106167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145396_ok,t145397_ok,t145398_ok]
  decide +kernel
def t106166 : CertTree := (.advance 3 5 t145395)
theorem t106166_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,8,0,7,4] [] [] t106166 = true := by
  dsimp only [t106166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145395_ok]
  decide +kernel
def t106165 : CertTree := (.conflictDup 1 3 8 10)
theorem t106165_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,8,0,7,4] [] [] t106165 = true := by
  decide +kernel
def t106164 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106164_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,8,0,7,4] [9] [] t106164 = true := by
  decide +kernel
def t106163 : CertTree := (.branch false t145391 [(2,t145392),(6,t145393),(7,t145394)])
theorem t106163_ok : checkTreeNode 11 72 10 [3,2,0,1,8,6,0,0,7,4] [] [] t106163 = true := by
  dsimp only [t106163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145391_ok,t145392_ok,t145393_ok,t145394_ok]
  decide +kernel
def t106162 : CertTree := (.conflictDup 5 7 7 9)
theorem t106162_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,9,7,8,4] [] [] t106162 = true := by
  decide +kernel
def t106161 : CertTree := (.conflictDup 4 6 7 9)
theorem t106161_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,0,7,8,4] [] [] t106161 = true := by
  decide +kernel
def t106160 : CertTree := (.conflictDup 1 4 8 10)
theorem t106160_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,0,7,8,4] [] [] t106160 = true := by
  decide +kernel
def t106159 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106159_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,0,7,8,4] [9] [] t106159 = true := by
  decide +kernel
def t106158 : CertTree := (.branch false t145388 [(2,t145389),(4,t145390)])
theorem t106158_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,8,7,9,4] [] [] t106158 = true := by
  dsimp only [t106158, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145388_ok,t145389_ok,t145390_ok]
  decide +kernel
def t106157 : CertTree := (.conflictDup 4 6 6 8)
theorem t106157_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,8,7,0,4] [] [] t106157 = true := by
  decide +kernel
def t106156 : CertTree := (.conflictDup 0 4 6 8)
theorem t106156_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,8,7,0,4] [] [] t106156 = true := by
  decide +kernel
def t106155 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106155_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,8,7,0,4] [9] [] t106155 = true := by
  decide +kernel
def t106154 : CertTree := (.branch false t145384 [(2,t145385),(6,t145386),(8,t145387)])
theorem t106154_ok : checkTreeNode 11 72 10 [3,2,0,1,8,6,0,7,0,4] [] [] t106154 = true := by
  dsimp only [t106154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145384_ok,t145385_ok,t145386_ok,t145387_ok]
  decide +kernel
def t106153 : CertTree := (.branch false t145381 [(2,t145382),(4,t145383)])
theorem t106153_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,7,9,8,4] [] [] t106153 = true := by
  dsimp only [t106153, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145381_ok,t145382_ok,t145383_ok]
  decide +kernel
def t106152 : CertTree := (.advance 3 5 t145380)
theorem t106152_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,7,0,8,4] [] [] t106152 = true := by
  dsimp only [t106152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145380_ok]
  decide +kernel
def t106151 : CertTree := (.conflictDup 1 4 8 10)
theorem t106151_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,7,0,8,4] [] [] t106151 = true := by
  decide +kernel
def t106150 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106150_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,7,0,8,4] [9] [] t106150 = true := by
  decide +kernel
def t106149 : CertTree := (.conflictDup 5 7 8 10)
theorem t106149_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,7,8,9,4] [] [] t106149 = true := by
  decide +kernel
def t106148 : CertTree := (.conflictDup 4 6 6 8)
theorem t106148_ok : checkTreeNode 11 72 10 [3,2,0,1,9,6,7,8,0,4] [] [] t106148 = true := by
  decide +kernel
def t106147 : CertTree := (.conflictDup 0 4 6 8)
theorem t106147_ok : checkTreeNode 11 72 10 [3,2,9,1,0,6,7,8,0,4] [] [] t106147 = true := by
  decide +kernel
def t106146 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106146_ok : checkTreeNode 11 72 10 [3,2,0,1,0,6,7,8,0,4] [9] [] t106146 = true := by
  decide +kernel
def t106145 : CertTree := (.branch false t145376 [(2,t145377),(7,t145378),(8,t145379)])
theorem t106145_ok : checkTreeNode 11 72 10 [3,2,0,1,8,6,7,0,0,4] [] [] t106145 = true := by
  dsimp only [t106145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145376_ok,t145377_ok,t145378_ok,t145379_ok]
  decide +kernel
def t106144 : CertTree := (.conflictDup 4 6 8 10)
theorem t106144_ok : checkTreeNode 11 72 10 [3,2,0,1,7,6,0,0,9,4] [] [] t106144 = true := by
  decide +kernel
def t106143 : CertTree := (.branch false t145372 [(2,t145373),(6,t145374),(8,t145375)])
theorem t106143_ok : checkTreeNode 11 72 10 [3,2,0,1,7,6,0,9,0,4] [] [] t106143 = true := by
  dsimp only [t106143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145372_ok,t145373_ok,t145374_ok,t145375_ok]
  decide +kernel
def t106142 : CertTree := (.dual 9997 [(833,p 0x5552907128308414420834618830c2),(1667,p 0x264210)] [])
theorem t106142_ok : checkTreeNode 11 72 10 [3,2,0,1,7,6,9,0,0,4] [] [] t106142 = true := by
  decide +kernel
def t106141 : CertTree := (.conflictDup 0 3 3 6)
theorem t106141_ok : checkTreeNode 11 72 10 [3,2,9,1,7,6,0,0,0,4] [] [] t106141 = true := by
  decide +kernel
def t106140 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t106140_ok : checkTreeNode 11 72 10 [3,2,0,1,7,6,0,0,0,4] [9] [] t106140 = true := by
  decide +kernel
def t106139 : CertTree := (.branch false t145368 [(2,t145369),(5,t145370),(6,t145371)])
theorem t106139_ok : checkTreeNode 11 72 10 [3,2,0,1,6,0,0,9,8,4] [] [] t106139 = true := by
  dsimp only [t106139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145368_ok,t145369_ok,t145370_ok,t145371_ok]
  decide +kernel
def t106138 : CertTree := (.branch false t145364 [(2,t145365),(5,t145366),(7,t145367)])
theorem t106138_ok : checkTreeNode 11 72 10 [3,2,0,1,6,0,9,0,8,4] [] [] t106138 = true := by
  dsimp only [t106138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145364_ok,t145365_ok,t145366_ok,t145367_ok]
  decide +kernel
def t106137 : CertTree := (.branch false t145360 [(2,t145361),(6,t145362),(7,t145363)])
theorem t106137_ok : checkTreeNode 11 72 10 [3,2,0,1,6,9,0,0,8,4] [] [] t106137 = true := by
  dsimp only [t106137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145360_ok,t145361_ok,t145362_ok,t145363_ok]
  decide +kernel
def t106136 : CertTree := (.conflictDup 1 4 8 10)
theorem t106136_ok : checkTreeNode 11 72 10 [3,2,9,1,6,0,0,0,8,4] [] [] t106136 = true := by
  decide +kernel
def t106135 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t106135_ok : checkTreeNode 11 72 10 [3,2,0,1,6,0,0,0,8,4] [9] [] t106135 = true := by
  decide +kernel
def t106134 : CertTree := (.branch false t145356 [(2,t145357),(5,t145358),(6,t145359)])
theorem t106134_ok : checkTreeNode 11 72 10 [3,2,0,1,6,0,0,8,9,4] [] [] t106134 = true := by
  dsimp only [t106134, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145356_ok,t145357_ok,t145358_ok,t145359_ok]
  decide +kernel
def t106133 : CertTree := (.branch false t145352 [(2,t145353),(5,t145354),(8,t145355)])
theorem t106133_ok : checkTreeNode 11 72 10 [3,2,0,1,6,0,9,8,0,4] [] [] t106133 = true := by
  dsimp only [t106133, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145352_ok,t145353_ok,t145354_ok,t145355_ok]
  decide +kernel
def t106132 : CertTree := (.branch false t145348 [(2,t145349),(6,t145350),(8,t145351)])
theorem t106132_ok : checkTreeNode 11 72 10 [3,2,0,1,6,9,0,8,0,4] [] [] t106132 = true := by
  dsimp only [t106132, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145348_ok,t145349_ok,t145350_ok,t145351_ok]
  decide +kernel
def t106131 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t106131_ok : checkTreeNode 11 72 10 [3,2,9,1,6,0,0,8,0,4] [] [] t106131 = true := by
  decide +kernel
def t106130 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t106130_ok : checkTreeNode 11 72 10 [3,2,0,1,6,0,0,8,0,4] [9] [] t106130 = true := by
  decide +kernel
def t106129 : CertTree := (.branch false t145344 [(2,t145345),(5,t145346),(7,t145347)])
theorem t106129_ok : checkTreeNode 11 72 10 [3,2,0,1,6,0,8,0,9,4] [] [] t106129 = true := by
  dsimp only [t106129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145344_ok,t145345_ok,t145346_ok,t145347_ok]
  decide +kernel
def t106128 : CertTree := (.branch false t145340 [(2,t145341),(5,t145342),(8,t145343)])
theorem t106128_ok : checkTreeNode 11 72 10 [3,2,0,1,6,0,8,9,0,4] [] [] t106128 = true := by
  dsimp only [t106128, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145340_ok,t145341_ok,t145342_ok,t145343_ok]
  decide +kernel
def t106127 : CertTree := (.dual 11 [(1,p 0x5552907108308414420834618828c2),(2,p 0x264210)] [])
theorem t106127_ok : checkTreeNode 11 72 10 [3,2,0,1,6,9,8,0,0,4] [] [] t106127 = true := by
  decide +kernel
def t106126 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t106126_ok : checkTreeNode 11 72 10 [3,2,9,1,6,0,8,0,0,4] [] [] t106126 = true := by
  decide +kernel
def t106125 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t106125_ok : checkTreeNode 11 72 10 [3,2,0,1,6,0,8,0,0,4] [9] [] t106125 = true := by
  decide +kernel
def t106124 : CertTree := (.branch false t145336 [(2,t145337),(6,t145338),(7,t145339)])
theorem t106124_ok : checkTreeNode 11 72 10 [3,2,0,1,6,8,0,0,9,4] [] [] t106124 = true := by
  dsimp only [t106124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145336_ok,t145337_ok,t145338_ok,t145339_ok]
  decide +kernel
def t106123 : CertTree := (.branch false t145332 [(2,t145333),(6,t145334),(8,t145335)])
theorem t106123_ok : checkTreeNode 11 72 10 [3,2,0,1,6,8,0,9,0,4] [] [] t106123 = true := by
  dsimp only [t106123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145332_ok,t145333_ok,t145334_ok,t145335_ok]
  decide +kernel
def t106122 : CertTree := (.dual 11 [(1,p 0x5552907108308414420834618828c2),(2,p 0x264210)] [])
theorem t106122_ok : checkTreeNode 11 72 10 [3,2,0,1,6,8,9,0,0,4] [] [] t106122 = true := by
  decide +kernel
def t106121 : CertTree := (.conflictDup 0 3 4 6)
theorem t106121_ok : checkTreeNode 11 72 10 [3,2,9,1,6,8,0,0,0,4] [] [] t106121 = true := by
  decide +kernel
def t106120 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t106120_ok : checkTreeNode 11 72 10 [3,2,0,1,6,8,0,0,0,4] [9] [] t106120 = true := by
  decide +kernel
def t105771 : CertTree := (.branch false t145024 [(1,t145025),(2,t145026),(5,t145027)])
theorem t105771_ok : checkTreeNode 11 72 10 [2,0,0,1,4,0,8,7,6,3] [] [] t105771 = true := by
  dsimp only [t105771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145024_ok,t145025_ok,t145026_ok,t145027_ok]
  decide +kernel
def t105770 : CertTree := (.advance 0 2 t145023)
theorem t105770_ok : checkTreeNode 11 72 10 [2,8,0,1,4,0,0,7,6,3] [] [] t105770 = true := by
  dsimp only [t105770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145023_ok]
  decide +kernel
def t105769 : CertTree := (.branch false t145019 [(1,t145020),(2,t145021),(5,t145022)])
theorem t105769_ok : checkTreeNode 11 72 10 [2,0,0,1,4,0,7,8,6,3] [] [] t105769 = true := by
  dsimp only [t105769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145019_ok,t145020_ok,t145021_ok,t145022_ok]
  decide +kernel
def t105768 : CertTree := (.advance 0 2 t145018)
theorem t105768_ok : checkTreeNode 11 72 10 [2,8,0,1,4,0,7,0,6,3] [] [] t105768 = true := by
  dsimp only [t105768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145018_ok]
  decide +kernel
def t66952 : CertTree := (.branch false t106168 [(2,t106169),(4,t106170),(6,t106171)])
theorem t66952_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,8,7,4] [] [] t66952 = true := by
  dsimp only [t66952, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106168_ok,t106169_ok,t106170_ok,t106171_ok]
  decide +kernel
def t66951 : CertTree := (.branch false t106164 [(2,t106165),(4,t106166),(7,t106167)])
theorem t66951_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,8,0,7,4] [] [] t66951 = true := by
  dsimp only [t66951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106164_ok,t106165_ok,t106166_ok,t106167_ok]
  decide +kernel
def t66950 : CertTree := (.advance 3 5 t106163)
theorem t66950_ok : checkTreeNode 11 72 9 [3,2,0,1,8,6,0,0,7,4] [] [] t66950 = true := by
  dsimp only [t66950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106163_ok]
  decide +kernel
def t66949 : CertTree := (.conflictDup 1 4 8 10)
theorem t66949_ok : checkTreeNode 11 72 9 [3,2,8,1,0,6,0,0,7,4] [] [] t66949 = true := by
  decide +kernel
def t66948 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t66948_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,0,7,4] [8] [] t66948 = true := by
  decide +kernel
def t66947 : CertTree := (.branch false t106159 [(2,t106160),(4,t106161),(6,t106162)])
theorem t66947_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,7,8,4] [] [] t66947 = true := by
  dsimp only [t66947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106159_ok,t106160_ok,t106161_ok,t106162_ok]
  decide +kernel
def t66946 : CertTree := (.branch false t106155 [(2,t106156),(4,t106157),(8,t106158)])
theorem t66946_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,8,7,0,4] [] [] t66946 = true := by
  dsimp only [t66946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106155_ok,t106156_ok,t106157_ok,t106158_ok]
  decide +kernel
def t66945 : CertTree := (.advance 3 5 t106154)
theorem t66945_ok : checkTreeNode 11 72 9 [3,2,0,1,8,6,0,7,0,4] [] [] t66945 = true := by
  dsimp only [t66945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106154_ok]
  decide +kernel
def t66944 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66944_ok : checkTreeNode 11 72 9 [3,2,8,1,0,6,0,7,0,4] [] [] t66944 = true := by
  decide +kernel
def t66943 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66943_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,0,7,0,4] [8] [] t66943 = true := by
  decide +kernel
def t66942 : CertTree := (.branch false t106150 [(2,t106151),(4,t106152),(7,t106153)])
theorem t66942_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,7,0,8,4] [] [] t66942 = true := by
  dsimp only [t66942, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106150_ok,t106151_ok,t106152_ok,t106153_ok]
  decide +kernel
def t66941 : CertTree := (.branch false t106146 [(2,t106147),(4,t106148),(8,t106149)])
theorem t66941_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,7,8,0,4] [] [] t66941 = true := by
  dsimp only [t66941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106146_ok,t106147_ok,t106148_ok,t106149_ok]
  decide +kernel
def t66940 : CertTree := (.advance 3 5 t106145)
theorem t66940_ok : checkTreeNode 11 72 9 [3,2,0,1,8,6,7,0,0,4] [] [] t66940 = true := by
  dsimp only [t66940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106145_ok]
  decide +kernel
def t66939 : CertTree := (.conflictDup 0 3 5 7)
theorem t66939_ok : checkTreeNode 11 72 9 [3,2,8,1,0,6,7,0,0,4] [] [] t66939 = true := by
  decide +kernel
def t66938 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t66938_ok : checkTreeNode 11 72 9 [3,2,0,1,0,6,7,0,0,4] [8] [] t66938 = true := by
  decide +kernel
def t66937 : CertTree := (.branch false t106140 [(2,t106141),(6,t106142),(7,t106143),(8,t106144)])
theorem t66937_ok : checkTreeNode 11 72 9 [3,2,0,1,7,6,0,0,0,4] [] [] t66937 = true := by
  dsimp only [t66937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106140_ok,t106141_ok,t106142_ok,t106143_ok,t106144_ok]
  decide +kernel
def t66936 : CertTree := (.branch false t106135 [(2,t106136),(5,t106137),(6,t106138),(7,t106139)])
theorem t66936_ok : checkTreeNode 11 72 9 [3,2,0,1,6,0,0,0,8,4] [] [] t66936 = true := by
  dsimp only [t66936, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106135_ok,t106136_ok,t106137_ok,t106138_ok,t106139_ok]
  decide +kernel
def t66935 : CertTree := (.branch false t106130 [(2,t106131),(5,t106132),(6,t106133),(8,t106134)])
theorem t66935_ok : checkTreeNode 11 72 9 [3,2,0,1,6,0,0,8,0,4] [] [] t66935 = true := by
  dsimp only [t66935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106130_ok,t106131_ok,t106132_ok,t106133_ok,t106134_ok]
  decide +kernel
def t66934 : CertTree := (.branch false t106125 [(2,t106126),(5,t106127),(7,t106128),(8,t106129)])
theorem t66934_ok : checkTreeNode 11 72 9 [3,2,0,1,6,0,8,0,0,4] [] [] t66934 = true := by
  dsimp only [t66934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106125_ok,t106126_ok,t106127_ok,t106128_ok,t106129_ok]
  decide +kernel
def t66933 : CertTree := (.branch false t106120 [(2,t106121),(6,t106122),(7,t106123),(8,t106124)])
theorem t66933_ok : checkTreeNode 11 72 9 [3,2,0,1,6,8,0,0,0,4] [] [] t66933 = true := by
  dsimp only [t66933, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106120_ok,t106121_ok,t106122_ok,t106123_ok,t106124_ok]
  decide +kernel
def t66932 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t66932_ok : checkTreeNode 11 72 9 [3,2,8,1,6,0,0,0,0,4] [] [] t66932 = true := by
  decide +kernel
def t66931 : CertTree := (.dual 30 [(1,p 0x15555548314398834518828c2),(2,p 0x1555544731431882c418820c2),(2,p 0xaaa79e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t66931_ok : checkTreeNode 11 72 9 [3,2,0,1,6,0,0,0,0,4] [8] [] t66931 = true := by
  decide +kernel
def t66632 : CertTree := (.advance 8 10 t105771)
theorem t66632_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,8,7,6,3] [] [] t66632 = true := by
  dsimp only [t66632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105771_ok]
  decide +kernel
def t66631 : CertTree := (.conflictDup 3 6 7 9)
theorem t66631_ok : checkTreeNode 11 72 9 [2,0,0,1,4,8,0,7,6,3] [] [] t66631 = true := by
  decide +kernel
def t66630 : CertTree := (.conflictDup 2 4 8 10)
theorem t66630_ok : checkTreeNode 11 72 9 [2,0,8,1,4,0,0,7,6,3] [] [] t66630 = true := by
  decide +kernel
def t66629 : CertTree := (.advance 8 10 t105770)
theorem t66629_ok : checkTreeNode 11 72 9 [2,8,0,1,4,0,0,7,6,3] [] [] t66629 = true := by
  dsimp only [t66629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105770_ok]
  decide +kernel
def t66628 : CertTree := (.dual 10004 [(78,p 0x2aa92628931069a2882),(310,p 0x2a98e62863105922082),(620,p 0x2a98c62863105922082),(310,p 0x2a88c62863105922082),(232,p 0x1e68c628631048a1082),(698,p 0x18c60a1082)] [])
theorem t66628_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,0,7,6,3] [8] [] t66628 = true := by
  decide +kernel
def t66627 : CertTree := (.advance 8 10 t105769)
theorem t66627_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,7,8,6,3] [] [] t66627 = true := by
  dsimp only [t66627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105769_ok]
  decide +kernel
def t66626 : CertTree := (.dual 9998 [(769,p 0x2a520e290612828941079a3082),(2308,p 0x1084)] [])
theorem t66626_ok : checkTreeNode 11 72 9 [2,0,0,1,4,8,7,0,6,3] [] [] t66626 = true := by
  decide +kernel
def t66625 : CertTree := (.conflictDup 2 4 8 10)
theorem t66625_ok : checkTreeNode 11 72 9 [2,0,8,1,4,0,7,0,6,3] [] [] t66625 = true := by
  decide +kernel
def t66624 : CertTree := (.advance 8 10 t105768)
theorem t66624_ok : checkTreeNode 11 72 9 [2,8,0,1,4,0,7,0,6,3] [] [] t66624 = true := by
  dsimp only [t66624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t105768_ok]
  decide +kernel
def t66623 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t66623_ok : checkTreeNode 11 72 9 [2,0,0,1,4,0,7,0,6,3] [8] [] t66623 = true := by
  decide +kernel
def t66622 : CertTree := (.dual 10005 [(417,p 0x1528e614728a39079a3082),(2291,p 0x739c48a1082),(625,p 0x1ce70a1082)] [])
theorem t66622_ok : checkTreeNode 11 72 9 [2,0,0,1,4,7,0,8,6,3] [] [] t66622 = true := by
  decide +kernel
def t66621 : CertTree := (.dual 10005 [(667,p 0x2a520e290614828a41079e3882),(1000,p 0xa1082)] [])
theorem t66621_ok : checkTreeNode 11 72 9 [2,0,0,1,4,7,8,0,6,3] [] [] t66621 = true := by
  decide +kernel
def t66620 : CertTree := (.conflictDup 2 4 8 10)
theorem t66620_ok : checkTreeNode 11 72 9 [2,0,8,1,4,7,0,0,6,3] [] [] t66620 = true := by
  decide +kernel
def t66619 : CertTree := (.dual 2 [(1,p 0x4c739c20c6),(1,p 0x39ce)] [])
theorem t66619_ok : checkTreeNode 11 72 9 [2,8,0,1,4,7,0,0,6,3] [] [] t66619 = true := by
  decide +kernel
def t66618 : CertTree := (.dual 30 [(1,p 0x55528e61072873906962882),(2,p 0x2aa9073073945922082),(2,p 0x153c739838e1882),(1,p 0x1ce70a1082)] [])
theorem t66618_ok : checkTreeNode 11 72 9 [2,0,0,1,4,7,0,0,6,3] [8] [] t66618 = true := by
  decide +kernel
def t35506 : CertTree := (.branch false t66948 [(2,t66949),(4,t66950),(6,t66951),(7,t66952)])
theorem t35506_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,0,0,7,4] [] [] t35506 = true := by
  dsimp only [t35506, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66948_ok,t66949_ok,t66950_ok,t66951_ok,t66952_ok]
  decide +kernel
def t35505 : CertTree := (.branch false t66943 [(2,t66944),(4,t66945),(6,t66946),(8,t66947)])
theorem t35505_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,0,7,0,4] [] [] t35505 = true := by
  dsimp only [t35505, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66943_ok,t66944_ok,t66945_ok,t66946_ok,t66947_ok]
  decide +kernel
def t35504 : CertTree := (.branch false t66938 [(2,t66939),(4,t66940),(7,t66941),(8,t66942)])
theorem t35504_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,7,0,0,4] [] [] t35504 = true := by
  dsimp only [t35504, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66938_ok,t66939_ok,t66940_ok,t66941_ok,t66942_ok]
  decide +kernel
def t35503 : CertTree := (.advance 3 5 t66937)
theorem t35503_ok : checkTreeNode 11 72 8 [3,2,0,1,7,6,0,0,0,4] [] [] t35503 = true := by
  dsimp only [t35503, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66937_ok]
  decide +kernel
def t35502 : CertTree := (.dual 10001 [(1667,p 0x1555120e61a2948),(1666,p 0x1544f1ce61a2948)] [])
theorem t35502_ok : checkTreeNode 11 72 8 [3,2,7,1,0,6,0,0,0,4] [] [] t35502 = true := by
  decide +kernel
def t35501 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t35501_ok : checkTreeNode 11 72 8 [3,2,0,1,0,6,0,0,0,4] [7] [] t35501 = true := by
  decide +kernel
def t35500 : CertTree := (.branch false t66931 [(2,t66932),(5,t66933),(6,t66934),(7,t66935),(8,t66936)])
theorem t35500_ok : checkTreeNode 11 72 8 [3,2,0,1,6,0,0,0,0,4] [] [] t35500 = true := by
  dsimp only [t35500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66931_ok,t66932_ok,t66933_ok,t66934_ok,t66935_ok,t66936_ok]
  decide +kernel
def t35307 : CertTree := (.branch false t66628 [(1,t66629),(2,t66630),(5,t66631),(6,t66632)])
theorem t35307_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,0,7,6,3] [] [] t35307 = true := by
  dsimp only [t35307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66628_ok,t66629_ok,t66630_ok,t66631_ok,t66632_ok]
  decide +kernel
def t35306 : CertTree := (.branch false t66623 [(1,t66624),(2,t66625),(5,t66626),(7,t66627)])
theorem t35306_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,7,0,6,3] [] [] t35306 = true := by
  dsimp only [t35306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66623_ok,t66624_ok,t66625_ok,t66626_ok,t66627_ok]
  decide +kernel
def t35305 : CertTree := (.branch false t66618 [(1,t66619),(2,t66620),(6,t66621),(7,t66622)])
theorem t35305_ok : checkTreeNode 11 72 8 [2,0,0,1,4,7,0,0,6,3] [] [] t35305 = true := by
  dsimp only [t35305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66618_ok,t66619_ok,t66620_ok,t66621_ok,t66622_ok]
  decide +kernel
def t35304 : CertTree := (.dual 10002 [(313,p 0x555548314398818c3162882),(937,p 0x5553c7314398818c3162882)] [])
theorem t35304_ok : checkTreeNode 11 72 8 [2,0,7,1,4,0,0,0,6,3] [] [] t35304 = true := by
  decide +kernel
def t35303 : CertTree := (.conflictDup 0 2 8 10)
theorem t35303_ok : checkTreeNode 11 72 8 [2,7,0,1,4,0,0,0,6,3] [] [] t35303 = true := by
  decide +kernel
def t35302 : CertTree := (.dual 8 [(1,p 0xaaa88e62863105922082),(1,p 0x44f34631438a1082)] [])
theorem t35302_ok : checkTreeNode 11 72 8 [2,0,0,1,4,0,0,0,6,3] [7] [] t35302 = true := by
  decide +kernel
def t15979 : CertTree := (.branch false t35501 [(2,t35502),(4,t35503),(6,t35504),(7,t35505),(8,t35506)])
theorem t15979_ok : checkTreeNode 11 72 7 [3,2,0,1,0,6,0,0,0,4] [] [] t15979 = true := by
  dsimp only [t15979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35501_ok,t35502_ok,t35503_ok,t35504_ok,t35505_ok,t35506_ok]
  decide +kernel
def t15978 : CertTree := (.advance 3 5 t35500)
theorem t15978_ok : checkTreeNode 11 72 7 [3,2,0,1,6,0,0,0,0,4] [] [] t15978 = true := by
  dsimp only [t15978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35500_ok]
  decide +kernel
def t15977 : CertTree := (.dual 30 [(1,p 0x155555511ca40c51852882942),(2,p 0x5555513c62902946),(2,p 0x2aa9e79a2948),(1,p 0xa4a479a294a)] [])
theorem t15977_ok : checkTreeNode 11 72 7 [3,2,6,1,0,0,0,0,0,4] [] [] t15977 = true := by
  decide +kernel
def t15976 : CertTree := (.dual 30 [(1,p 0x2aaaaaa2394834518828c2),(2,p 0x2aaaa89e31482c418820c2),(2,p 0x2aa9e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t15976_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,0,0,0,4] [6] [] t15976 = true := by
  decide +kernel
def t15851 : CertTree := (.branch false t35302 [(1,t35303),(2,t35304),(5,t35305),(6,t35306),(7,t35307)])
theorem t15851_ok : checkTreeNode 11 72 7 [2,0,0,1,4,0,0,0,6,3] [] [] t15851 = true := by
  dsimp only [t15851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35302_ok,t35303_ok,t35304_ok,t35305_ok,t35306_ok,t35307_ok]
  decide +kernel
end Pure11L72
