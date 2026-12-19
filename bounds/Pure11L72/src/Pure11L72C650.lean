import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208299 : CertTree := (.conflictDup 0 4 7 10)
theorem t208299_ok : checkTreeNode 11 72 14 [1,6,13,2,3,11,9,10,8,4] [] [] t208299 = true := by
  decide +kernel
def t208298 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t208298_ok : checkTreeNode 11 72 14 [1,6,0,2,3,11,9,10,8,4] [13] [] t208298 = true := by
  decide +kernel
def t208289 : CertTree := (.conflictDup 2 5 7 10)
theorem t208289_ok : checkTreeNode 11 72 14 [1,3,13,2,8,7,9,12,6,5] [] [] t208289 = true := by
  decide +kernel
def t208288 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t208288_ok : checkTreeNode 11 72 14 [1,3,0,2,8,7,9,12,6,5] [13] [] t208288 = true := by
  decide +kernel
def t208287 : CertTree := (.conflictDup 1 3 7 9)
theorem t208287_ok : checkTreeNode 11 72 14 [1,3,13,2,7,8,12,10,6,5] [] [] t208287 = true := by
  decide +kernel
def t208286 : CertTree := (.dual 11 [(1,p 0x34618828c2)] [])
theorem t208286_ok : checkTreeNode 11 72 14 [1,3,0,2,7,8,12,10,6,5] [13] [] t208286 = true := by
  decide +kernel
def t185135 : CertTree := (.conflictDup 4 6 7 9)
theorem t185135_ok : checkTreeNode 11 72 13 [1,9,0,2,3,12,6,8,7,4] [] [] t185135 = true := by
  decide +kernel
def t185134 : CertTree := (.conflictDup 1 3 6 9)
theorem t185134_ok : checkTreeNode 11 72 13 [1,9,12,2,3,0,6,8,7,4] [] [] t185134 = true := by
  decide +kernel
def t185133 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185133_ok : checkTreeNode 11 72 13 [1,9,0,2,3,0,6,8,7,4] [12] [] t185133 = true := by
  decide +kernel
def t185132 : CertTree := (.conflictDup 4 7 7 10)
theorem t185132_ok : checkTreeNode 11 72 13 [1,8,0,2,3,12,6,10,7,4] [] [] t185132 = true := by
  decide +kernel
def t185131 : CertTree := (.conflictDup 0 3 7 10)
theorem t185131_ok : checkTreeNode 11 72 13 [1,8,12,2,3,0,6,10,7,4] [] [] t185131 = true := by
  decide +kernel
def t185130 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185130_ok : checkTreeNode 11 72 13 [1,8,0,2,3,0,6,10,7,4] [12] [] t185130 = true := by
  decide +kernel
def t185129 : CertTree := (.conflictDup 4 7 7 9)
theorem t185129_ok : checkTreeNode 11 72 13 [1,8,0,2,3,10,6,12,7,4] [] [] t185129 = true := by
  decide +kernel
def t185128 : CertTree := (.conflictDup 0 3 3 7)
theorem t185128_ok : checkTreeNode 11 72 13 [1,8,12,2,3,10,6,0,7,4] [] [] t185128 = true := by
  decide +kernel
def t185127 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t185127_ok : checkTreeNode 11 72 13 [1,8,0,2,3,10,6,0,7,4] [12] [] t185127 = true := by
  decide +kernel
def t185126 : CertTree := (.branch false t208298 [(2,t208299)])
theorem t185126_ok : checkTreeNode 11 72 13 [1,6,0,2,3,11,9,10,8,4] [] [] t185126 = true := by
  dsimp only [t185126, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208298_ok,t208299_ok]
  decide +kernel
def t185096 : CertTree := (.conflictDup 3 6 6 9)
theorem t185096_ok : checkTreeNode 11 72 13 [1,3,0,2,8,12,9,7,6,5] [] [] t185096 = true := by
  decide +kernel
def t185095 : CertTree := (.conflictDup 0 4 7 10)
theorem t185095_ok : checkTreeNode 11 72 13 [1,3,12,2,8,0,9,7,6,5] [] [] t185095 = true := by
  decide +kernel
def t185094 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185094_ok : checkTreeNode 11 72 13 [1,3,0,2,8,0,9,7,6,5] [12] [] t185094 = true := by
  decide +kernel
def t185093 : CertTree := (.conflictDup 3 6 6 8)
theorem t185093_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,12,7,6,5] [] [] t185093 = true := by
  decide +kernel
def t185092 : CertTree := (.conflictDup 0 4 7 10)
theorem t185092_ok : checkTreeNode 11 72 13 [1,3,12,2,8,9,0,7,6,5] [] [] t185092 = true := by
  decide +kernel
def t185091 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t185091_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,0,7,6,5] [12] [] t185091 = true := by
  decide +kernel
def t185090 : CertTree := (.conflictDup 4 6 7 10)
theorem t185090_ok : checkTreeNode 11 72 13 [1,3,0,2,8,12,7,9,6,5] [] [] t185090 = true := by
  decide +kernel
def t185089 : CertTree := (.conflictDup 1 3 7 9)
theorem t185089_ok : checkTreeNode 11 72 13 [1,3,12,2,8,0,7,9,6,5] [] [] t185089 = true := by
  decide +kernel
def t185088 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185088_ok : checkTreeNode 11 72 13 [1,3,0,2,8,0,7,9,6,5] [12] [] t185088 = true := by
  decide +kernel
def t185087 : CertTree := (.conflictDup 3 6 6 8)
theorem t185087_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,7,12,6,5] [] [] t185087 = true := by
  decide +kernel
def t185086 : CertTree := (.conflictDup 0 3 5 7)
theorem t185086_ok : checkTreeNode 11 72 13 [1,3,12,2,8,9,7,0,6,5] [] [] t185086 = true := by
  decide +kernel
def t185085 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185085_ok : checkTreeNode 11 72 13 [1,3,0,2,8,9,7,0,6,5] [12] [] t185085 = true := by
  decide +kernel
def t185084 : CertTree := (.branch false t208288 [(2,t208289)])
theorem t185084_ok : checkTreeNode 11 72 13 [1,3,0,2,8,7,9,12,6,5] [] [] t185084 = true := by
  dsimp only [t185084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208288_ok,t208289_ok]
  decide +kernel
def t185083 : CertTree := (.conflictDup 0 3 5 7)
theorem t185083_ok : checkTreeNode 11 72 13 [1,3,12,2,8,7,9,0,6,5] [] [] t185083 = true := by
  decide +kernel
def t185082 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185082_ok : checkTreeNode 11 72 13 [1,3,0,2,8,7,9,0,6,5] [12] [] t185082 = true := by
  decide +kernel
def t185081 : CertTree := (.conflictDup 4 6 7 10)
theorem t185081_ok : checkTreeNode 11 72 13 [1,3,0,2,7,12,10,8,6,5] [] [] t185081 = true := by
  decide +kernel
def t185080 : CertTree := (.conflictDup 2 4 7 9)
theorem t185080_ok : checkTreeNode 11 72 13 [1,3,12,2,7,0,10,8,6,5] [] [] t185080 = true := by
  decide +kernel
def t185079 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185079_ok : checkTreeNode 11 72 13 [1,3,0,2,7,0,10,8,6,5] [12] [] t185079 = true := by
  decide +kernel
def t185078 : CertTree := (.conflictDup 3 6 7 10)
theorem t185078_ok : checkTreeNode 11 72 13 [1,3,0,2,7,12,8,10,6,5] [] [] t185078 = true := by
  decide +kernel
def t185077 : CertTree := (.conflictDup 2 5 7 10)
theorem t185077_ok : checkTreeNode 11 72 13 [1,3,12,2,7,0,8,10,6,5] [] [] t185077 = true := by
  decide +kernel
def t185076 : CertTree := (.dual 10000 [(1111,p 0x44831439882c518828c2),(556,p 0x1a318a)] [])
theorem t185076_ok : checkTreeNode 11 72 13 [1,3,0,2,7,0,8,10,6,5] [12] [] t185076 = true := by
  decide +kernel
def t185075 : CertTree := (.conflictDup 5 7 7 9)
theorem t185075_ok : checkTreeNode 11 72 13 [1,3,0,2,7,10,8,12,6,5] [] [] t185075 = true := by
  decide +kernel
def t185074 : CertTree := (.conflictDup 0 4 5 7)
theorem t185074_ok : checkTreeNode 11 72 13 [1,3,12,2,7,10,8,0,6,5] [] [] t185074 = true := by
  decide +kernel
def t185073 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185073_ok : checkTreeNode 11 72 13 [1,3,0,2,7,10,8,0,6,5] [12] [] t185073 = true := by
  decide +kernel
def t185072 : CertTree := (.branch false t208286 [(2,t208287)])
theorem t185072_ok : checkTreeNode 11 72 13 [1,3,0,2,7,8,12,10,6,5] [] [] t185072 = true := by
  dsimp only [t185072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208286_ok,t208287_ok]
  decide +kernel
def t185071 : CertTree := (.conflictDup 2 5 7 10)
theorem t185071_ok : checkTreeNode 11 72 13 [1,3,12,2,7,8,0,10,6,5] [] [] t185071 = true := by
  decide +kernel
def t185070 : CertTree := (.dual 5 [(1,p 0x2239cc24418818c2),(2,p 0x39ce)] [])
theorem t185070_ok : checkTreeNode 11 72 13 [1,3,0,2,7,8,0,10,6,5] [12] [] t185070 = true := by
  decide +kernel
def t185069 : CertTree := (.conflictDup 5 7 7 9)
theorem t185069_ok : checkTreeNode 11 72 13 [1,3,0,2,7,8,10,12,6,5] [] [] t185069 = true := by
  decide +kernel
def t185068 : CertTree := (.conflictDup 0 4 5 7)
theorem t185068_ok : checkTreeNode 11 72 13 [1,3,12,2,7,8,10,0,6,5] [] [] t185068 = true := by
  decide +kernel
def t185067 : CertTree := (.dual 9999 [(1111,p 0xa948388418420a2c518828c2),(556,p 0x4210)] [])
theorem t185067_ok : checkTreeNode 11 72 13 [1,3,0,2,7,8,10,0,6,5] [12] [] t185067 = true := by
  decide +kernel
def t153305 : CertTree := (.branch false t185133 [(2,t185134),(5,t185135)])
theorem t153305_ok : checkTreeNode 11 72 12 [1,9,0,2,3,0,6,8,7,4] [] [] t153305 = true := by
  dsimp only [t153305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185133_ok,t185134_ok,t185135_ok]
  decide +kernel
def t153304 : CertTree := (.branch false t185130 [(2,t185131),(5,t185132)])
theorem t153304_ok : checkTreeNode 11 72 12 [1,8,0,2,3,0,6,10,7,4] [] [] t153304 = true := by
  dsimp only [t153304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185130_ok,t185131_ok,t185132_ok]
  decide +kernel
def t153303 : CertTree := (.branch false t185127 [(2,t185128),(7,t185129)])
theorem t153303_ok : checkTreeNode 11 72 12 [1,8,0,2,3,10,6,0,7,4] [] [] t153303 = true := by
  dsimp only [t153303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185127_ok,t185128_ok,t185129_ok]
  decide +kernel
def t153302 : CertTree := (.dual 10 [(1,p 0x34518828c2)] [])
theorem t153302_ok : checkTreeNode 11 72 12 [1,9,0,2,3,11,6,7,8,4] [] [] t153302 = true := by
  decide +kernel
def t153301 : CertTree := (.conflictDup 1 5 6 10)
theorem t153301_ok : checkTreeNode 11 72 12 [1,9,11,2,3,0,6,7,8,4] [] [] t153301 = true := by
  decide +kernel
def t153300 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153300_ok : checkTreeNode 11 72 12 [1,9,0,2,3,0,6,7,8,4] [11] [] t153300 = true := by
  decide +kernel
def t153299 : CertTree := (.conflictDup 3 6 6 8)
theorem t153299_ok : checkTreeNode 11 72 12 [1,7,0,2,3,11,6,10,9,4] [] [] t153299 = true := by
  decide +kernel
def t153298 : CertTree := (.conflictDup 2 4 8 10)
theorem t153298_ok : checkTreeNode 11 72 12 [1,7,11,2,3,0,6,10,9,4] [] [] t153298 = true := by
  decide +kernel
def t153297 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153297_ok : checkTreeNode 11 72 12 [1,7,0,2,3,0,6,10,9,4] [11] [] t153297 = true := by
  decide +kernel
def t153296 : CertTree := (.conflictDup 5 7 7 10)
theorem t153296_ok : checkTreeNode 11 72 12 [1,6,0,2,3,11,10,9,8,4] [] [] t153296 = true := by
  decide +kernel
def t153295 : CertTree := (.conflictDup 1 3 7 9)
theorem t153295_ok : checkTreeNode 11 72 12 [1,6,11,2,3,0,10,9,8,4] [] [] t153295 = true := by
  decide +kernel
def t153294 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153294_ok : checkTreeNode 11 72 12 [1,6,0,2,3,0,10,9,8,4] [11] [] t153294 = true := by
  decide +kernel
def t153293 : CertTree := (.conflictDup 5 7 7 10)
theorem t153293_ok : checkTreeNode 11 72 12 [1,6,0,2,3,10,11,9,8,4] [] [] t153293 = true := by
  decide +kernel
def t153292 : CertTree := (.conflictDup 1 3 7 9)
theorem t153292_ok : checkTreeNode 11 72 12 [1,6,11,2,3,10,0,9,8,4] [] [] t153292 = true := by
  decide +kernel
def t153291 : CertTree := (.dual 10002 [(1667,p 0x2239cc24418820c2),(5000,p 0x39ce)] [])
theorem t153291_ok : checkTreeNode 11 72 12 [1,6,0,2,3,10,0,9,8,4] [11] [] t153291 = true := by
  decide +kernel
def t153290 : CertTree := (.advance 8 10 t185126)
theorem t153290_ok : checkTreeNode 11 72 12 [1,6,0,2,3,11,9,10,8,4] [] [] t153290 = true := by
  dsimp only [t153290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185126_ok]
  decide +kernel
def t153289 : CertTree := (.conflictDup 1 5 7 10)
theorem t153289_ok : checkTreeNode 11 72 12 [1,6,11,2,3,0,9,10,8,4] [] [] t153289 = true := by
  decide +kernel
def t153288 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153288_ok : checkTreeNode 11 72 12 [1,6,0,2,3,0,9,10,8,4] [11] [] t153288 = true := by
  decide +kernel
def t153287 : CertTree := (.conflictDup 5 7 7 9)
theorem t153287_ok : checkTreeNode 11 72 12 [1,6,0,2,3,10,9,11,8,4] [] [] t153287 = true := by
  decide +kernel
def t153286 : CertTree := (.conflictDup 1 4 5 7)
theorem t153286_ok : checkTreeNode 11 72 12 [1,6,11,2,3,10,9,0,8,4] [] [] t153286 = true := by
  decide +kernel
def t153285 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t153285_ok : checkTreeNode 11 72 12 [1,6,0,2,3,10,9,0,8,4] [11] [] t153285 = true := by
  decide +kernel
def t153284 : CertTree := (.conflictDup 5 7 7 10)
theorem t153284_ok : checkTreeNode 11 72 12 [1,6,0,2,3,11,10,8,9,4] [] [] t153284 = true := by
  decide +kernel
def t153283 : CertTree := (.conflictDup 2 4 8 10)
theorem t153283_ok : checkTreeNode 11 72 12 [1,6,11,2,3,0,10,8,9,4] [] [] t153283 = true := by
  decide +kernel
def t153282 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153282_ok : checkTreeNode 11 72 12 [1,6,0,2,3,0,10,8,9,4] [11] [] t153282 = true := by
  decide +kernel
def t153281 : CertTree := (.conflictDup 4 6 8 10)
theorem t153281_ok : checkTreeNode 11 72 12 [1,6,0,2,3,11,9,8,10,4] [] [] t153281 = true := by
  decide +kernel
def t153280 : CertTree := (.conflictDup 1 5 7 10)
theorem t153280_ok : checkTreeNode 11 72 12 [1,6,11,2,3,0,9,8,10,4] [] [] t153280 = true := by
  decide +kernel
def t153279 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153279_ok : checkTreeNode 11 72 12 [1,6,0,2,3,0,9,8,10,4] [11] [] t153279 = true := by
  decide +kernel
def t153278 : CertTree := (.conflictDup 5 7 7 9)
theorem t153278_ok : checkTreeNode 11 72 12 [1,6,0,2,3,11,8,10,9,4] [] [] t153278 = true := by
  decide +kernel
def t153277 : CertTree := (.conflictDup 2 4 8 10)
theorem t153277_ok : checkTreeNode 11 72 12 [1,6,11,2,3,0,8,10,9,4] [] [] t153277 = true := by
  decide +kernel
def t153276 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153276_ok : checkTreeNode 11 72 12 [1,6,0,2,3,0,8,10,9,4] [11] [] t153276 = true := by
  decide +kernel
def t153275 : CertTree := (.conflictDup 4 6 8 10)
theorem t153275_ok : checkTreeNode 11 72 12 [1,6,0,2,3,11,8,9,10,4] [] [] t153275 = true := by
  decide +kernel
def t153274 : CertTree := (.conflictDup 0 5 7 10)
theorem t153274_ok : checkTreeNode 11 72 12 [1,6,11,2,3,0,8,9,10,4] [] [] t153274 = true := by
  decide +kernel
def t153273 : CertTree := (.dual 9 [(1,p 0x44731439882c518828c2),(2,p 0x318c)] [])
theorem t153273_ok : checkTreeNode 11 72 12 [1,6,0,2,3,0,8,9,10,4] [11] [] t153273 = true := by
  decide +kernel
def t153253 : CertTree := (.branch false t185094 [(2,t185095),(5,t185096)])
theorem t153253_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,9,7,6,5] [] [] t153253 = true := by
  dsimp only [t153253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185094_ok,t185095_ok,t185096_ok]
  decide +kernel
def t153252 : CertTree := (.branch false t185091 [(2,t185092),(6,t185093)])
theorem t153252_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,0,7,6,5] [] [] t153252 = true := by
  dsimp only [t153252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185091_ok,t185092_ok,t185093_ok]
  decide +kernel
def t153251 : CertTree := (.branch false t185088 [(2,t185089),(5,t185090)])
theorem t153251_ok : checkTreeNode 11 72 12 [1,3,0,2,8,0,7,9,6,5] [] [] t153251 = true := by
  dsimp only [t153251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185088_ok,t185089_ok,t185090_ok]
  decide +kernel
def t153250 : CertTree := (.branch false t185085 [(2,t185086),(7,t185087)])
theorem t153250_ok : checkTreeNode 11 72 12 [1,3,0,2,8,9,7,0,6,5] [] [] t153250 = true := by
  dsimp only [t153250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185085_ok,t185086_ok,t185087_ok]
  decide +kernel
def t153249 : CertTree := (.branch false t185082 [(2,t185083),(7,t185084)])
theorem t153249_ok : checkTreeNode 11 72 12 [1,3,0,2,8,7,9,0,6,5] [] [] t153249 = true := by
  dsimp only [t153249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185082_ok,t185083_ok,t185084_ok]
  decide +kernel
def t153248 : CertTree := (.branch false t185079 [(2,t185080),(5,t185081)])
theorem t153248_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,10,8,6,5] [] [] t153248 = true := by
  dsimp only [t153248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185079_ok,t185080_ok,t185081_ok]
  decide +kernel
def t153247 : CertTree := (.branch false t185076 [(2,t185077),(5,t185078)])
theorem t153247_ok : checkTreeNode 11 72 12 [1,3,0,2,7,0,8,10,6,5] [] [] t153247 = true := by
  dsimp only [t153247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185076_ok,t185077_ok,t185078_ok]
  decide +kernel
def t153246 : CertTree := (.branch false t185073 [(2,t185074),(7,t185075)])
theorem t153246_ok : checkTreeNode 11 72 12 [1,3,0,2,7,10,8,0,6,5] [] [] t153246 = true := by
  dsimp only [t153246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185073_ok,t185074_ok,t185075_ok]
  decide +kernel
def t153245 : CertTree := (.branch false t185070 [(2,t185071),(6,t185072)])
theorem t153245_ok : checkTreeNode 11 72 12 [1,3,0,2,7,8,0,10,6,5] [] [] t153245 = true := by
  dsimp only [t153245, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185070_ok,t185071_ok,t185072_ok]
  decide +kernel
def t153244 : CertTree := (.branch false t185067 [(2,t185068),(7,t185069)])
theorem t153244_ok : checkTreeNode 11 72 12 [1,3,0,2,7,8,10,0,6,5] [] [] t153244 = true := by
  dsimp only [t153244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185067_ok,t185068_ok,t185069_ok]
  decide +kernel
def t115437 : CertTree := (.advance 8 10 t153305)
theorem t115437_ok : checkTreeNode 11 72 11 [1,9,0,2,3,0,6,8,7,4] [] [] t115437 = true := by
  dsimp only [t115437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153305_ok]
  decide +kernel
def t115436 : CertTree := (.advance 8 10 t153304)
theorem t115436_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,6,10,7,4] [] [] t115436 = true := by
  dsimp only [t115436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153304_ok]
  decide +kernel
def t115435 : CertTree := (.advance 8 10 t153303)
theorem t115435_ok : checkTreeNode 11 72 11 [1,8,0,2,3,10,6,0,7,4] [] [] t115435 = true := by
  dsimp only [t115435, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153303_ok]
  decide +kernel
def t115434 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t115434_ok : checkTreeNode 11 72 11 [1,8,10,2,3,0,6,0,7,4] [] [] t115434 = true := by
  decide +kernel
def t115433 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115433_ok : checkTreeNode 11 72 11 [1,8,0,2,3,0,6,0,7,4] [10] [] t115433 = true := by
  decide +kernel
def t115432 : CertTree := (.branch false t153300 [(2,t153301),(5,t153302)])
theorem t115432_ok : checkTreeNode 11 72 11 [1,9,0,2,3,0,6,7,8,4] [] [] t115432 = true := by
  dsimp only [t115432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153300_ok,t153301_ok,t153302_ok]
  decide +kernel
def t115431 : CertTree := (.branch false t153297 [(2,t153298),(5,t153299)])
theorem t115431_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,6,10,9,4] [] [] t115431 = true := by
  dsimp only [t115431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153297_ok,t153298_ok,t153299_ok]
  decide +kernel
def t115430 : CertTree := (.conflictDup 4 6 8 10)
theorem t115430_ok : checkTreeNode 11 72 11 [1,7,0,2,3,10,6,0,9,4] [] [] t115430 = true := by
  decide +kernel
def t115429 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t115429_ok : checkTreeNode 11 72 11 [1,7,10,2,3,0,6,0,9,4] [] [] t115429 = true := by
  decide +kernel
def t115428 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115428_ok : checkTreeNode 11 72 11 [1,7,0,2,3,0,6,0,9,4] [10] [] t115428 = true := by
  decide +kernel
def t115427 : CertTree := (.branch false t153294 [(2,t153295),(5,t153296)])
theorem t115427_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,10,9,8,4] [] [] t115427 = true := by
  dsimp only [t115427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153294_ok,t153295_ok,t153296_ok]
  decide +kernel
def t115426 : CertTree := (.branch false t153291 [(2,t153292),(6,t153293)])
theorem t115426_ok : checkTreeNode 11 72 11 [1,6,0,2,3,10,0,9,8,4] [] [] t115426 = true := by
  dsimp only [t115426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153291_ok,t153292_ok,t153293_ok]
  decide +kernel
def t115425 : CertTree := (.conflictDup 2 4 8 10)
theorem t115425_ok : checkTreeNode 11 72 11 [1,6,10,2,3,0,0,9,8,4] [] [] t115425 = true := by
  decide +kernel
def t115424 : CertTree := (.dual 9 [(1,p 0x153c731431882c518818c2),(2,p 0xf34631418c6)] [])
theorem t115424_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,0,9,8,4] [10] [] t115424 = true := by
  decide +kernel
def t115423 : CertTree := (.branch false t153288 [(2,t153289),(5,t153290)])
theorem t115423_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,9,10,8,4] [] [] t115423 = true := by
  dsimp only [t115423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153288_ok,t153289_ok,t153290_ok]
  decide +kernel
def t115422 : CertTree := (.branch false t153285 [(2,t153286),(7,t153287)])
theorem t115422_ok : checkTreeNode 11 72 11 [1,6,0,2,3,10,9,0,8,4] [] [] t115422 = true := by
  dsimp only [t115422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153285_ok,t153286_ok,t153287_ok]
  decide +kernel
def t115421 : CertTree := (.conflictDup 2 4 8 10)
theorem t115421_ok : checkTreeNode 11 72 11 [1,6,10,2,3,0,9,0,8,4] [] [] t115421 = true := by
  decide +kernel
def t115420 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115420_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,9,0,8,4] [10] [] t115420 = true := by
  decide +kernel
def t115419 : CertTree := (.branch false t153282 [(2,t153283),(5,t153284)])
theorem t115419_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,10,8,9,4] [] [] t115419 = true := by
  dsimp only [t115419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153282_ok,t153283_ok,t153284_ok]
  decide +kernel
def t115418 : CertTree := (.conflictDup 4 6 8 10)
theorem t115418_ok : checkTreeNode 11 72 11 [1,6,0,2,3,10,0,8,9,4] [] [] t115418 = true := by
  decide +kernel
def t115417 : CertTree := (.conflictDup 1 5 7 10)
theorem t115417_ok : checkTreeNode 11 72 11 [1,6,10,2,3,0,0,8,9,4] [] [] t115417 = true := by
  decide +kernel
def t115416 : CertTree := (.dual 9998 [(833,p 0x153c731439882c518828c2),(2500,p 0xf34631418c6),(1667,p 0x39ce)] [])
theorem t115416_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,0,8,9,4] [10] [] t115416 = true := by
  decide +kernel
def t115415 : CertTree := (.branch false t153279 [(2,t153280),(5,t153281)])
theorem t115415_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,9,8,10,4] [] [] t115415 = true := by
  dsimp only [t115415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153279_ok,t153280_ok,t153281_ok]
  decide +kernel
def t115414 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(4,p 0x4a52)] [])
theorem t115414_ok : checkTreeNode 11 72 11 [1,6,0,2,3,10,9,8,0,4] [] [] t115414 = true := by
  decide +kernel
def t115413 : CertTree := (.conflictDup 0 3 6 8)
theorem t115413_ok : checkTreeNode 11 72 11 [1,6,10,2,3,0,9,8,0,4] [] [] t115413 = true := by
  decide +kernel
def t115412 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t115412_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,9,8,0,4] [10] [] t115412 = true := by
  decide +kernel
def t115411 : CertTree := (.conflictDup 3 6 8 10)
theorem t115411_ok : checkTreeNode 11 72 11 [1,6,0,2,3,9,0,8,10,4] [] [] t115411 = true := by
  decide +kernel
def t115410 : CertTree := (.dual 12 [(1,p 0xa94940a49c4a4c34618830c2)] [])
theorem t115410_ok : checkTreeNode 11 72 11 [1,6,0,2,3,9,10,8,0,4] [] [] t115410 = true := by
  decide +kernel
def t115409 : CertTree := (.conflictDup 2 4 4 6)
theorem t115409_ok : checkTreeNode 11 72 11 [1,6,10,2,3,9,0,8,0,4] [] [] t115409 = true := by
  decide +kernel
def t115408 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t115408_ok : checkTreeNode 11 72 11 [1,6,0,2,3,9,0,8,0,4] [10] [] t115408 = true := by
  decide +kernel
def t115407 : CertTree := (.branch false t153276 [(2,t153277),(5,t153278)])
theorem t115407_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,8,10,9,4] [] [] t115407 = true := by
  dsimp only [t115407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153276_ok,t153277_ok,t153278_ok]
  decide +kernel
def t115406 : CertTree := (.conflictDup 4 6 8 10)
theorem t115406_ok : checkTreeNode 11 72 11 [1,6,0,2,3,10,8,0,9,4] [] [] t115406 = true := by
  decide +kernel
def t115405 : CertTree := (.dual 6 [(1,p 0x54a41c78e62863103186)] [])
theorem t115405_ok : checkTreeNode 11 72 11 [1,6,10,2,3,0,8,0,9,4] [] [] t115405 = true := by
  decide +kernel
def t115404 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115404_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,8,0,9,4] [10] [] t115404 = true := by
  decide +kernel
def t115403 : CertTree := (.branch false t153273 [(2,t153274),(5,t153275)])
theorem t115403_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,8,9,10,4] [] [] t115403 = true := by
  dsimp only [t115403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153273_ok,t153274_ok,t153275_ok]
  decide +kernel
def t115402 : CertTree := (.dual 10 [(1,p 0x54a4a0524e34518828c2),(4,p 0x4a52)] [])
theorem t115402_ok : checkTreeNode 11 72 11 [1,6,0,2,3,10,8,9,0,4] [] [] t115402 = true := by
  decide +kernel
def t115401 : CertTree := (.conflictDup 0 3 6 8)
theorem t115401_ok : checkTreeNode 11 72 11 [1,6,10,2,3,0,8,9,0,4] [] [] t115401 = true := by
  decide +kernel
def t115400 : CertTree := (.dual 28 [(1,p 0x54a4a0524e4c9314418834518828c2),(2,p 0x54a4a0524e44831439882c518828c2)] [])
theorem t115400_ok : checkTreeNode 11 72 11 [1,6,0,2,3,0,8,9,0,4] [10] [] t115400 = true := by
  decide +kernel
def t115383 : CertTree := (.conflictDup 3 6 6 9)
theorem t115383_ok : checkTreeNode 11 72 11 [1,3,0,2,10,9,8,7,6,5] [] [] t115383 = true := by
  decide +kernel
def t115382 : CertTree := (.conflictDup 1 3 7 9)
theorem t115382_ok : checkTreeNode 11 72 11 [1,3,10,2,0,9,8,7,6,5] [] [] t115382 = true := by
  decide +kernel
def t115381 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115381_ok : checkTreeNode 11 72 11 [1,3,0,2,0,9,8,7,6,5] [10] [] t115381 = true := by
  decide +kernel
def t115380 : CertTree := (.conflictDup 4 6 7 10)
theorem t115380_ok : checkTreeNode 11 72 11 [1,3,0,2,10,8,9,7,6,5] [] [] t115380 = true := by
  decide +kernel
def t115379 : CertTree := (.conflictDup 1 3 7 9)
theorem t115379_ok : checkTreeNode 11 72 11 [1,3,10,2,0,8,9,7,6,5] [] [] t115379 = true := by
  decide +kernel
def t115378 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x294a)] [])
theorem t115378_ok : checkTreeNode 11 72 11 [1,3,0,2,0,8,9,7,6,5] [10] [] t115378 = true := by
  decide +kernel
def t115377 : CertTree := (.advance 8 10 t153253)
theorem t115377_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,9,7,6,5] [] [] t115377 = true := by
  dsimp only [t115377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153253_ok]
  decide +kernel
def t115376 : CertTree := (.advance 8 10 t153252)
theorem t115376_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,0,7,6,5] [] [] t115376 = true := by
  dsimp only [t115376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153252_ok]
  decide +kernel
def t115375 : CertTree := (.conflictDup 4 6 7 10)
theorem t115375_ok : checkTreeNode 11 72 11 [1,3,0,2,10,9,7,8,6,5] [] [] t115375 = true := by
  decide +kernel
def t115374 : CertTree := (.conflictDup 0 3 7 9)
theorem t115374_ok : checkTreeNode 11 72 11 [1,3,10,2,0,9,7,8,6,5] [] [] t115374 = true := by
  decide +kernel
def t115373 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t115373_ok : checkTreeNode 11 72 11 [1,3,0,2,0,9,7,8,6,5] [10] [] t115373 = true := by
  decide +kernel
def t115372 : CertTree := (.advance 8 10 t153251)
theorem t115372_ok : checkTreeNode 11 72 11 [1,3,0,2,8,0,7,9,6,5] [] [] t115372 = true := by
  dsimp only [t115372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153251_ok]
  decide +kernel
def t115371 : CertTree := (.advance 8 10 t153250)
theorem t115371_ok : checkTreeNode 11 72 11 [1,3,0,2,8,9,7,0,6,5] [] [] t115371 = true := by
  dsimp only [t115371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153250_ok]
  decide +kernel
def t115370 : CertTree := (.conflictDup 3 6 7 10)
theorem t115370_ok : checkTreeNode 11 72 11 [1,3,0,2,10,7,9,8,6,5] [] [] t115370 = true := by
  decide +kernel
def t115369 : CertTree := (.conflictDup 0 3 7 9)
theorem t115369_ok : checkTreeNode 11 72 11 [1,3,10,2,0,7,9,8,6,5] [] [] t115369 = true := by
  decide +kernel
def t115368 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(1666,p 0x294a)] [])
theorem t115368_ok : checkTreeNode 11 72 11 [1,3,0,2,0,7,9,8,6,5] [10] [] t115368 = true := by
  decide +kernel
def t115367 : CertTree := (.advance 8 10 t153249)
theorem t115367_ok : checkTreeNode 11 72 11 [1,3,0,2,8,7,9,0,6,5] [] [] t115367 = true := by
  dsimp only [t115367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153249_ok]
  decide +kernel
def t115366 : CertTree := (.advance 8 10 t153248)
theorem t115366_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,10,8,6,5] [] [] t115366 = true := by
  dsimp only [t115366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153248_ok]
  decide +kernel
def t115365 : CertTree := (.conflictDup 3 6 7 10)
theorem t115365_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,0,8,6,5] [] [] t115365 = true := by
  decide +kernel
def t115364 : CertTree := (.conflictDup 2 5 7 10)
theorem t115364_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,0,8,6,5] [] [] t115364 = true := by
  decide +kernel
def t115363 : CertTree := (.dual 9998 [(833,p 0x153c731439882c518828c2),(2500,p 0xf34631418c6),(1667,p 0x39ce)] [])
theorem t115363_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,0,8,6,5] [10] [] t115363 = true := by
  decide +kernel
def t115362 : CertTree := (.advance 8 10 t153247)
theorem t115362_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,8,10,6,5] [] [] t115362 = true := by
  dsimp only [t115362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153247_ok]
  decide +kernel
def t115361 : CertTree := (.advance 8 10 t153246)
theorem t115361_ok : checkTreeNode 11 72 11 [1,3,0,2,7,10,8,0,6,5] [] [] t115361 = true := by
  dsimp only [t115361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153246_ok]
  decide +kernel
def t115360 : CertTree := (.dual 10000 [(3333,p 0x4c841c398c),(3334,p 0x318c)] [])
theorem t115360_ok : checkTreeNode 11 72 11 [1,3,10,2,7,0,8,0,6,5] [] [] t115360 = true := by
  decide +kernel
def t115359 : CertTree := (.dual 7 [(1,p 0x2a520e44731431882c418820c2)] [])
theorem t115359_ok : checkTreeNode 11 72 11 [1,3,0,2,7,0,8,0,6,5] [10] [] t115359 = true := by
  decide +kernel
def t115358 : CertTree := (.advance 8 10 t153245)
theorem t115358_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,0,10,6,5] [] [] t115358 = true := by
  dsimp only [t115358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153245_ok]
  decide +kernel
def t115357 : CertTree := (.advance 8 10 t153244)
theorem t115357_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,10,0,6,5] [] [] t115357 = true := by
  dsimp only [t115357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153244_ok]
  decide +kernel
def t115356 : CertTree := (.conflictDup 1 4 4 6)
theorem t115356_ok : checkTreeNode 11 72 11 [1,3,10,2,7,8,0,0,6,5] [] [] t115356 = true := by
  decide +kernel
def t115355 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t115355_ok : checkTreeNode 11 72 11 [1,3,0,2,7,8,0,0,6,5] [10] [] t115355 = true := by
  decide +kernel
def t76870 : CertTree := (.conflictDup 5 7 7 9)
theorem t76870_ok : checkTreeNode 11 72 10 [1,0,0,2,3,9,6,8,7,4] [] [] t76870 = true := by
  decide +kernel
def t76869 : CertTree := (.conflictDup 2 4 8 10)
theorem t76869_ok : checkTreeNode 11 72 10 [1,0,9,2,3,0,6,8,7,4] [] [] t76869 = true := by
  decide +kernel
def t76868 : CertTree := (.advance 0 2 t115437)
theorem t76868_ok : checkTreeNode 11 72 10 [1,9,0,2,3,0,6,8,7,4] [] [] t76868 = true := by
  dsimp only [t76868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115437_ok]
  decide +kernel
def t76867 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t76867_ok : checkTreeNode 11 72 10 [1,0,0,2,3,0,6,8,7,4] [9] [] t76867 = true := by
  decide +kernel
def t76866 : CertTree := (.branch false t115433 [(2,t115434),(5,t115435),(7,t115436)])
theorem t76866_ok : checkTreeNode 11 72 10 [1,8,0,2,3,0,6,0,7,4] [] [] t76866 = true := by
  dsimp only [t76866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115433_ok,t115434_ok,t115435_ok,t115436_ok]
  decide +kernel
def t76865 : CertTree := (.conflictDup 4 6 8 10)
theorem t76865_ok : checkTreeNode 11 72 10 [1,0,0,2,3,9,6,7,8,4] [] [] t76865 = true := by
  decide +kernel
def t76864 : CertTree := (.dual 10000 [(833,p 0x448314398818c3162882),(417,p 0x1e398a1cc4162882)] [])
theorem t76864_ok : checkTreeNode 11 72 10 [1,0,9,2,3,0,6,7,8,4] [] [] t76864 = true := by
  decide +kernel
def t76863 : CertTree := (.advance 0 2 t115432)
theorem t76863_ok : checkTreeNode 11 72 10 [1,9,0,2,3,0,6,7,8,4] [] [] t76863 = true := by
  dsimp only [t76863, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115432_ok]
  decide +kernel
def t76862 : CertTree := (.dual 30 [(1,p 0xa9062873106962882),(2,p 0x88e62863105922082),(2,p 0x3c631438e1882),(1,p 0x18c60a1082)] [])
theorem t76862_ok : checkTreeNode 11 72 10 [1,0,0,2,3,0,6,7,8,4] [9] [] t76862 = true := by
  decide +kernel
def t76861 : CertTree := (.branch false t115428 [(2,t115429),(5,t115430),(7,t115431)])
theorem t76861_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,6,0,9,4] [] [] t76861 = true := by
  dsimp only [t76861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115428_ok,t115429_ok,t115430_ok,t115431_ok]
  decide +kernel
def t76860 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2)] [])
theorem t76860_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,6,9,0,4] [] [] t76860 = true := by
  decide +kernel
def t76859 : CertTree := (.dual 10 [(1,p 0x5552907108308414420834518828c2),(1,p 0x264210)] [])
theorem t76859_ok : checkTreeNode 11 72 10 [1,7,0,2,3,9,6,0,0,4] [] [] t76859 = true := by
  decide +kernel
def t76858 : CertTree := (.dual 10001 [(667,p 0xaaa520e4483143188),(666,p 0x55525071e398a),(1334,p 0x1521081a318a)] [])
theorem t76858_ok : checkTreeNode 11 72 10 [1,7,9,2,3,0,6,0,0,4] [] [] t76858 = true := by
  decide +kernel
def t76857 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t76857_ok : checkTreeNode 11 72 10 [1,7,0,2,3,0,6,0,0,4] [9] [] t76857 = true := by
  decide +kernel
def t76856 : CertTree := (.branch false t115424 [(2,t115425),(5,t115426),(6,t115427)])
theorem t76856_ok : checkTreeNode 11 72 10 [1,6,0,2,3,0,0,9,8,4] [] [] t76856 = true := by
  dsimp only [t76856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115424_ok,t115425_ok,t115426_ok,t115427_ok]
  decide +kernel
def t76855 : CertTree := (.branch false t115420 [(2,t115421),(5,t115422),(7,t115423)])
theorem t76855_ok : checkTreeNode 11 72 10 [1,6,0,2,3,0,9,0,8,4] [] [] t76855 = true := by
  dsimp only [t76855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115420_ok,t115421_ok,t115422_ok,t115423_ok]
  decide +kernel
def t76854 : CertTree := (.conflictDup 4 6 8 10)
theorem t76854_ok : checkTreeNode 11 72 10 [1,6,0,2,3,9,0,0,8,4] [] [] t76854 = true := by
  decide +kernel
def t76853 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t76853_ok : checkTreeNode 11 72 10 [1,6,9,2,3,0,0,0,8,4] [] [] t76853 = true := by
  decide +kernel
def t76852 : CertTree := (.dual 10002 [(370,p 0x5554c8314418834618830c2),(618,p 0x55544731439882c518828c2),(61,p 0x4cf3463143188),(247,p 0x99e318c),(432,p 0x89e318c),(247,p 0x2239ce),(679,p 0x4210)] [])
theorem t76852_ok : checkTreeNode 11 72 10 [1,6,0,2,3,0,0,0,8,4] [9] [] t76852 = true := by
  decide +kernel
def t76851 : CertTree := (.branch false t115416 [(2,t115417),(5,t115418),(6,t115419)])
theorem t76851_ok : checkTreeNode 11 72 10 [1,6,0,2,3,0,0,8,9,4] [] [] t76851 = true := by
  dsimp only [t76851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115416_ok,t115417_ok,t115418_ok,t115419_ok]
  decide +kernel
def t76850 : CertTree := (.branch false t115412 [(2,t115413),(5,t115414),(8,t115415)])
theorem t76850_ok : checkTreeNode 11 72 10 [1,6,0,2,3,0,9,8,0,4] [] [] t76850 = true := by
  dsimp only [t76850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115412_ok,t115413_ok,t115414_ok,t115415_ok]
  decide +kernel
def t76849 : CertTree := (.branch false t115408 [(2,t115409),(6,t115410),(8,t115411)])
theorem t76849_ok : checkTreeNode 11 72 10 [1,6,0,2,3,9,0,8,0,4] [] [] t76849 = true := by
  dsimp only [t76849, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115408_ok,t115409_ok,t115410_ok,t115411_ok]
  decide +kernel
def t76848 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t76848_ok : checkTreeNode 11 72 10 [1,6,9,2,3,0,0,8,0,4] [] [] t76848 = true := by
  decide +kernel
def t76847 : CertTree := (.dual 10002 [(370,p 0xa9494154c8314418834618830c2),(618,p 0xa94941544731439882c518828c2),(61,p 0xa92940f3463143188),(247,p 0x1525281e318c),(432,p 0x29291e318c),(247,p 0xa4a439ce),(62,p 0x5252),(1296,p 0x4a52)] [])
theorem t76847_ok : checkTreeNode 11 72 10 [1,6,0,2,3,0,0,8,0,4] [9] [] t76847 = true := by
  decide +kernel
def t76846 : CertTree := (.branch false t115404 [(2,t115405),(5,t115406),(7,t115407)])
theorem t76846_ok : checkTreeNode 11 72 10 [1,6,0,2,3,0,8,0,9,4] [] [] t76846 = true := by
  dsimp only [t76846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115404_ok,t115405_ok,t115406_ok,t115407_ok]
  decide +kernel
def t76845 : CertTree := (.branch false t115400 [(2,t115401),(5,t115402),(8,t115403)])
theorem t76845_ok : checkTreeNode 11 72 10 [1,6,0,2,3,0,8,9,0,4] [] [] t76845 = true := by
  dsimp only [t76845, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115400_ok,t115401_ok,t115402_ok,t115403_ok]
  decide +kernel
def t76844 : CertTree := (.dual 10 [(1,p 0x5552907108308414420834518828c2),(1,p 0x264210)] [])
theorem t76844_ok : checkTreeNode 11 72 10 [1,6,0,2,3,9,8,0,0,4] [] [] t76844 = true := by
  decide +kernel
def t76843 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t76843_ok : checkTreeNode 11 72 10 [1,6,9,2,3,0,8,0,0,4] [] [] t76843 = true := by
  decide +kernel
def t76842 : CertTree := (.dual 9999 [(667,p 0xaaa520e4c731439882c518820c2),(666,p 0xaaa520e44731439882c418820c2),(1334,p 0x4a52)] [])
theorem t76842_ok : checkTreeNode 11 72 10 [1,6,0,2,3,0,8,0,0,4] [9] [] t76842 = true := by
  decide +kernel
def t76800 : CertTree := (.branch false t115381 [(2,t115382),(4,t115383)])
theorem t76800_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,8,7,6,5] [] [] t76800 = true := by
  dsimp only [t76800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115381_ok,t115382_ok,t115383_ok]
  decide +kernel
def t76799 : CertTree := (.conflictDup 3 5 8 10)
theorem t76799_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,8,7,6,5] [] [] t76799 = true := by
  decide +kernel
def t76798 : CertTree := (.conflictDup 2 4 8 10)
theorem t76798_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,8,7,6,5] [] [] t76798 = true := by
  decide +kernel
def t76797 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76797_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,8,7,6,5] [9] [] t76797 = true := by
  decide +kernel
def t76796 : CertTree := (.branch false t115378 [(2,t115379),(4,t115380)])
theorem t76796_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,9,7,6,5] [] [] t76796 = true := by
  dsimp only [t76796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115378_ok,t115379_ok,t115380_ok]
  decide +kernel
def t76795 : CertTree := (.conflictDup 3 5 8 10)
theorem t76795_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,0,7,6,5] [] [] t76795 = true := by
  decide +kernel
def t76794 : CertTree := (.conflictDup 2 4 8 10)
theorem t76794_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,0,7,6,5] [] [] t76794 = true := by
  decide +kernel
def t76793 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t76793_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,0,7,6,5] [9] [] t76793 = true := by
  decide +kernel
def t76792 : CertTree := (.advance 3 5 t115377)
theorem t76792_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,9,7,6,5] [] [] t76792 = true := by
  dsimp only [t76792, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115377_ok]
  decide +kernel
def t76791 : CertTree := (.advance 3 5 t115376)
theorem t76791_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,0,7,6,5] [] [] t76791 = true := by
  dsimp only [t76791, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115376_ok]
  decide +kernel
def t76790 : CertTree := (.conflictDup 2 4 8 10)
theorem t76790_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,0,7,6,5] [] [] t76790 = true := by
  decide +kernel
def t76789 : CertTree := (.dual 16 [(1,p 0x1544731431882c518828c2),(1,p 0x113c631431882c418820c2),(6,p 0x1e318c)] [])
theorem t76789_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,0,7,6,5] [9] [] t76789 = true := by
  decide +kernel
def t76788 : CertTree := (.branch false t115373 [(2,t115374),(4,t115375)])
theorem t76788_ok : checkTreeNode 11 72 10 [1,3,0,2,0,9,7,8,6,5] [] [] t76788 = true := by
  dsimp only [t76788, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115373_ok,t115374_ok,t115375_ok]
  decide +kernel
def t76787 : CertTree := (.conflictDup 3 5 8 10)
theorem t76787_ok : checkTreeNode 11 72 10 [1,3,0,2,9,0,7,8,6,5] [] [] t76787 = true := by
  decide +kernel
def t76786 : CertTree := (.conflictDup 2 4 8 10)
theorem t76786_ok : checkTreeNode 11 72 10 [1,3,9,2,0,0,7,8,6,5] [] [] t76786 = true := by
  decide +kernel
def t76785 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t76785_ok : checkTreeNode 11 72 10 [1,3,0,2,0,0,7,8,6,5] [9] [] t76785 = true := by
  decide +kernel
def t76784 : CertTree := (.conflictDup 5 7 7 9)
theorem t76784_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,7,9,6,5] [] [] t76784 = true := by
  decide +kernel
def t76783 : CertTree := (.conflictDup 3 5 8 10)
theorem t76783_ok : checkTreeNode 11 72 10 [1,3,0,2,9,8,7,0,6,5] [] [] t76783 = true := by
  decide +kernel
def t76782 : CertTree := (.conflictDup 2 4 8 10)
theorem t76782_ok : checkTreeNode 11 72 10 [1,3,9,2,0,8,7,0,6,5] [] [] t76782 = true := by
  decide +kernel
def t76781 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t76781_ok : checkTreeNode 11 72 10 [1,3,0,2,0,8,7,0,6,5] [9] [] t76781 = true := by
  decide +kernel
def t76780 : CertTree := (.advance 3 5 t115372)
theorem t76780_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,7,9,6,5] [] [] t76780 = true := by
  dsimp only [t76780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115372_ok]
  decide +kernel
def t76779 : CertTree := (.advance 3 5 t115371)
theorem t76779_ok : checkTreeNode 11 72 10 [1,3,0,2,8,9,7,0,6,5] [] [] t76779 = true := by
  dsimp only [t76779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115371_ok]
  decide +kernel
def t76778 : CertTree := (.conflictDup 2 4 8 10)
theorem t76778_ok : checkTreeNode 11 72 10 [1,3,9,2,8,0,7,0,6,5] [] [] t76778 = true := by
  decide +kernel
def t76777 : CertTree := (.dual 9 [(1,p 0x2a520e44731439882c518828c2),(2,p 0x8420318c)] [])
theorem t76777_ok : checkTreeNode 11 72 10 [1,3,0,2,8,0,7,0,6,5] [9] [] t76777 = true := by
  decide +kernel
def t76776 : CertTree := (.branch false t115368 [(2,t115369),(4,t115370)])
theorem t76776_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,9,8,6,5] [] [] t76776 = true := by
  dsimp only [t76776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115368_ok,t115369_ok,t115370_ok]
  decide +kernel
def t76775 : CertTree := (.conflictDup 3 5 8 10)
theorem t76775_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,0,8,6,5] [] [] t76775 = true := by
  decide +kernel
def t76774 : CertTree := (.conflictDup 2 4 8 10)
theorem t76774_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,0,8,6,5] [] [] t76774 = true := by
  decide +kernel
def t76773 : CertTree := (.dual 6 [(1,p 0x1320e61e314824418820c2)] [])
theorem t76773_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,0,8,6,5] [9] [] t76773 = true := by
  decide +kernel
def t76772 : CertTree := (.conflictDup 5 7 7 9)
theorem t76772_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,8,9,6,5] [] [] t76772 = true := by
  decide +kernel
def t76771 : CertTree := (.conflictDup 3 5 8 10)
theorem t76771_ok : checkTreeNode 11 72 10 [1,3,0,2,9,7,8,0,6,5] [] [] t76771 = true := by
  decide +kernel
def t76770 : CertTree := (.conflictDup 2 4 8 10)
theorem t76770_ok : checkTreeNode 11 72 10 [1,3,9,2,0,7,8,0,6,5] [] [] t76770 = true := by
  decide +kernel
def t76769 : CertTree := (.dual 10002 [(1667,p 0x2a4a0e21061e314824418820c2),(1666,p 0x294a)] [])
theorem t76769_ok : checkTreeNode 11 72 10 [1,3,0,2,0,7,8,0,6,5] [9] [] t76769 = true := by
  decide +kernel
def t76768 : CertTree := (.conflictDup 4 6 7 9)
theorem t76768_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,9,6,5] [] [] t76768 = true := by
  decide +kernel
def t76767 : CertTree := (.advance 3 5 t115367)
theorem t76767_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,9,0,6,5] [] [] t76767 = true := by
  dsimp only [t76767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115367_ok]
  decide +kernel
def t76766 : CertTree := (.conflictDup 2 4 8 10)
theorem t76766_ok : checkTreeNode 11 72 10 [1,3,9,2,8,7,0,0,6,5] [] [] t76766 = true := by
  decide +kernel
def t76765 : CertTree := (.dual 10002 [(1667,p 0x1544739839ca24418820c2),(3333,p 0x2239ce)] [])
theorem t76765_ok : checkTreeNode 11 72 10 [1,3,0,2,8,7,0,0,6,5] [9] [] t76765 = true := by
  decide +kernel
def t76764 : CertTree := (.branch false t115363 [(2,t115364),(5,t115365),(6,t115366)])
theorem t76764_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,0,8,6,5] [] [] t76764 = true := by
  dsimp only [t76764, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115363_ok,t115364_ok,t115365_ok,t115366_ok]
  decide +kernel
def t76763 : CertTree := (.branch false t115359 [(2,t115360),(5,t115361),(7,t115362)])
theorem t76763_ok : checkTreeNode 11 72 10 [1,3,0,2,7,0,8,0,6,5] [] [] t76763 = true := by
  dsimp only [t76763, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115359_ok,t115360_ok,t115361_ok,t115362_ok]
  decide +kernel
def t76762 : CertTree := (.branch false t115355 [(2,t115356),(6,t115357),(7,t115358)])
theorem t76762_ok : checkTreeNode 11 72 10 [1,3,0,2,7,8,0,0,6,5] [] [] t76762 = true := by
  dsimp only [t76762, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t115355_ok,t115356_ok,t115357_ok,t115358_ok]
  decide +kernel
def t43759 : CertTree := (.branch false t76867 [(1,t76868),(2,t76869),(5,t76870)])
theorem t43759_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,6,8,7,4] [] [] t43759 = true := by
  dsimp only [t43759, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76867_ok,t76868_ok,t76869_ok,t76870_ok]
  decide +kernel
def t43758 : CertTree := (.conflictDup 4 6 8 10)
theorem t43758_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,6,0,7,4] [] [] t43758 = true := by
  decide +kernel
def t43757 : CertTree := (.dual 10001 [(417,p 0x2a520e4c731439881cc3162882),(833,p 0x2a520e447314318818c3162882)] [])
theorem t43757_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,6,0,7,4] [] [] t43757 = true := by
  decide +kernel
def t43756 : CertTree := (.advance 0 2 t76866)
theorem t43756_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,6,0,7,4] [] [] t43756 = true := by
  dsimp only [t43756, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76866_ok]
  decide +kernel
def t43755 : CertTree := (.dual 9999 [(667,p 0x54a41c98e62873105962082),(666,p 0x54a41c88e62873105922082),(1334,p 0x1084)] [])
theorem t43755_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,6,0,7,4] [8] [] t43755 = true := by
  decide +kernel
def t43754 : CertTree := (.branch false t76862 [(1,t76863),(2,t76864),(5,t76865)])
theorem t43754_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,6,7,8,4] [] [] t43754 = true := by
  dsimp only [t43754, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76862_ok,t76863_ok,t76864_ok,t76865_ok]
  decide +kernel
def t43753 : CertTree := (.conflictDup 3 6 6 8)
theorem t43753_ok : checkTreeNode 11 72 9 [1,0,0,2,3,8,6,7,0,4] [] [] t43753 = true := by
  decide +kernel
def t43752 : CertTree := (.conflictDup 2 5 6 8)
theorem t43752_ok : checkTreeNode 11 72 9 [1,0,8,2,3,0,6,7,0,4] [] [] t43752 = true := by
  decide +kernel
def t43751 : CertTree := (.dual 10 [(1,p 0x54a4a0524e448314418834518828c2),(4,p 0x4a52)] [])
theorem t43751_ok : checkTreeNode 11 72 9 [1,8,0,2,3,0,6,7,0,4] [] [] t43751 = true := by
  decide +kernel
def t43750 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t43750_ok : checkTreeNode 11 72 9 [1,0,0,2,3,0,6,7,0,4] [8] [] t43750 = true := by
  decide +kernel
def t43749 : CertTree := (.branch false t76857 [(2,t76858),(5,t76859),(7,t76860),(8,t76861)])
theorem t43749_ok : checkTreeNode 11 72 9 [1,7,0,2,3,0,6,0,0,4] [] [] t43749 = true := by
  dsimp only [t43749, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76857_ok,t76858_ok,t76859_ok,t76860_ok,t76861_ok]
  decide +kernel
def t43748 : CertTree := (.branch false t76852 [(2,t76853),(5,t76854),(6,t76855),(7,t76856)])
theorem t43748_ok : checkTreeNode 11 72 9 [1,6,0,2,3,0,0,0,8,4] [] [] t43748 = true := by
  dsimp only [t43748, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76852_ok,t76853_ok,t76854_ok,t76855_ok,t76856_ok]
  decide +kernel
def t43747 : CertTree := (.branch false t76847 [(2,t76848),(5,t76849),(6,t76850),(8,t76851)])
theorem t43747_ok : checkTreeNode 11 72 9 [1,6,0,2,3,0,0,8,0,4] [] [] t43747 = true := by
  dsimp only [t43747, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76847_ok,t76848_ok,t76849_ok,t76850_ok,t76851_ok]
  decide +kernel
def t43746 : CertTree := (.branch false t76842 [(2,t76843),(5,t76844),(7,t76845),(8,t76846)])
theorem t43746_ok : checkTreeNode 11 72 9 [1,6,0,2,3,0,8,0,0,4] [] [] t43746 = true := by
  dsimp only [t43746, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76842_ok,t76843_ok,t76844_ok,t76845_ok,t76846_ok]
  decide +kernel
def t43745 : CertTree := (.dual 9997 [(833,p 0xaaaa90730839441c834618830c2),(1667,p 0xaa239ce),(833,p 0x264210)] [])
theorem t43745_ok : checkTreeNode 11 72 9 [1,6,0,2,3,8,0,0,0,4] [] [] t43745 = true := by
  decide +kernel
def t43744 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873103186),(2,p 0x155554473143188),(2,p 0xaaa79e318a),(1,p 0x29291e318c)] [])
theorem t43744_ok : checkTreeNode 11 72 9 [1,6,8,2,3,0,0,0,0,4] [] [] t43744 = true := by
  decide +kernel
def t43743 : CertTree := (.dual 10002 [(370,p 0x155554c8314418834618830c2),(618,p 0x1555544731439882c518828c2),(61,p 0x154cf3463143188),(247,p 0x2a99e318c),(432,p 0x2a89e318c),(247,p 0xaa239ce),(62,p 0x2a4210),(617,p 0x264210),(679,p 0x4a52)] [])
theorem t43743_ok : checkTreeNode 11 72 9 [1,6,0,2,3,0,0,0,0,4] [8] [] t43743 = true := by
  decide +kernel
def t43691 : CertTree := (.branch false t76797 [(2,t76798),(4,t76799),(5,t76800)])
theorem t43691_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,8,7,6,5] [] [] t43691 = true := by
  dsimp only [t43691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76797_ok,t76798_ok,t76799_ok,t76800_ok]
  decide +kernel
def t43690 : CertTree := (.branch false t76793 [(2,t76794),(4,t76795),(6,t76796)])
theorem t43690_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,0,7,6,5] [] [] t43690 = true := by
  dsimp only [t43690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76793_ok,t76794_ok,t76795_ok,t76796_ok]
  decide +kernel
def t43689 : CertTree := (.branch false t76789 [(2,t76790),(5,t76791),(6,t76792)])
theorem t43689_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,0,7,6,5] [] [] t43689 = true := by
  dsimp only [t43689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76789_ok,t76790_ok,t76791_ok,t76792_ok]
  decide +kernel
def t43688 : CertTree := (.conflictDup 1 3 8 10)
theorem t43688_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,0,7,6,5] [] [] t43688 = true := by
  decide +kernel
def t43687 : CertTree := (.dual 7 [(1,p 0x2a89e31482c418820c2)] [])
theorem t43687_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,0,7,6,5] [8] [] t43687 = true := by
  decide +kernel
def t43686 : CertTree := (.branch false t76785 [(2,t76786),(4,t76787),(5,t76788)])
theorem t43686_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,8,6,5] [] [] t43686 = true := by
  dsimp only [t43686, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76785_ok,t76786_ok,t76787_ok,t76788_ok]
  decide +kernel
def t43685 : CertTree := (.branch false t76781 [(2,t76782),(4,t76783),(7,t76784)])
theorem t43685_ok : checkTreeNode 11 72 9 [1,3,0,2,0,8,7,0,6,5] [] [] t43685 = true := by
  dsimp only [t43685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76781_ok,t76782_ok,t76783_ok,t76784_ok]
  decide +kernel
def t43684 : CertTree := (.branch false t76777 [(2,t76778),(5,t76779),(7,t76780)])
theorem t43684_ok : checkTreeNode 11 72 9 [1,3,0,2,8,0,7,0,6,5] [] [] t43684 = true := by
  dsimp only [t43684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76777_ok,t76778_ok,t76779_ok,t76780_ok]
  decide +kernel
def t43683 : CertTree := (.conflictDup 1 3 8 10)
theorem t43683_ok : checkTreeNode 11 72 9 [1,3,8,2,0,0,7,0,6,5] [] [] t43683 = true := by
  decide +kernel
def t43682 : CertTree := (.dual 10003 [(1429,p 0x54a41c89e31482c418820c2),(1428,p 0x1a294a)] [])
theorem t43682_ok : checkTreeNode 11 72 9 [1,3,0,2,0,0,7,0,6,5] [8] [] t43682 = true := by
  decide +kernel
def t43681 : CertTree := (.branch false t76773 [(2,t76774),(4,t76775),(6,t76776)])
theorem t43681_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,8,6,5] [] [] t43681 = true := by
  dsimp only [t43681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76773_ok,t76774_ok,t76775_ok,t76776_ok]
  decide +kernel
def t43680 : CertTree := (.branch false t76769 [(2,t76770),(4,t76771),(7,t76772)])
theorem t43680_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,8,0,6,5] [] [] t43680 = true := by
  dsimp only [t43680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76769_ok,t76770_ok,t76771_ok,t76772_ok]
  decide +kernel
def t43679 : CertTree := (.branch false t76765 [(2,t76766),(6,t76767),(7,t76768)])
theorem t43679_ok : checkTreeNode 11 72 9 [1,3,0,2,8,7,0,0,6,5] [] [] t43679 = true := by
  dsimp only [t43679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76765_ok,t76766_ok,t76767_ok,t76768_ok]
  decide +kernel
def t43678 : CertTree := (.conflictDup 1 3 8 10)
theorem t43678_ok : checkTreeNode 11 72 9 [1,3,8,2,0,7,0,0,6,5] [] [] t43678 = true := by
  decide +kernel
def t43677 : CertTree := (.dual 10002 [(833,p 0x55320e61e314824418820c2),(834,p 0x5511ce61e314824418820c2),(1666,p 0x44739c294a)] [])
theorem t43677_ok : checkTreeNode 11 72 9 [1,3,0,2,0,7,0,0,6,5] [8] [] t43677 = true := by
  decide +kernel
def t43676 : CertTree := (.advance 3 5 t76764)
theorem t43676_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,8,6,5] [] [] t43676 = true := by
  dsimp only [t43676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76764_ok]
  decide +kernel
def t43675 : CertTree := (.advance 3 5 t76763)
theorem t43675_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,8,0,6,5] [] [] t43675 = true := by
  dsimp only [t43675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76763_ok]
  decide +kernel
def t43674 : CertTree := (.advance 3 5 t76762)
theorem t43674_ok : checkTreeNode 11 72 9 [1,3,0,2,7,8,0,0,6,5] [] [] t43674 = true := by
  dsimp only [t43674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t76762_ok]
  decide +kernel
def t43673 : CertTree := (.conflictDup 1 3 8 10)
theorem t43673_ok : checkTreeNode 11 72 9 [1,3,8,2,7,0,0,0,6,5] [] [] t43673 = true := by
  decide +kernel
def t43672 : CertTree := (.dual 10001 [(667,p 0x55544731439882c518828c2),(666,p 0x5513c6314318824418820c2),(2667,p 0x89e318c)] [])
theorem t43672_ok : checkTreeNode 11 72 9 [1,3,0,2,7,0,0,0,6,5] [8] [] t43672 = true := by
  decide +kernel
def t21334 : CertTree := (.branch false t43755 [(1,t43756),(2,t43757),(5,t43758),(7,t43759)])
theorem t21334_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,6,0,7,4] [] [] t21334 = true := by
  dsimp only [t21334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43755_ok,t43756_ok,t43757_ok,t43758_ok,t43759_ok]
  decide +kernel
def t21333 : CertTree := (.branch false t43750 [(1,t43751),(2,t43752),(5,t43753),(8,t43754)])
theorem t21333_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,6,7,0,4] [] [] t21333 = true := by
  dsimp only [t21333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43750_ok,t43751_ok,t43752_ok,t43753_ok,t43754_ok]
  decide +kernel
def t21332 : CertTree := (.dual 10005 [(667,p 0xaaa520e290614828a41079e3882),(1000,p 0x29290a1082)] [])
theorem t21332_ok : checkTreeNode 11 72 8 [1,0,0,2,3,7,6,0,0,4] [] [] t21332 = true := by
  decide +kernel
def t21331 : CertTree := (.dual 8 [(1,p 0xaaa520e447314398818c3162882),(1,p 0x264210)] [])
theorem t21331_ok : checkTreeNode 11 72 8 [1,0,7,2,3,0,6,0,0,4] [] [] t21331 = true := by
  decide +kernel
def t21330 : CertTree := (.advance 0 2 t43749)
theorem t21330_ok : checkTreeNode 11 72 8 [1,7,0,2,3,0,6,0,0,4] [] [] t21330 = true := by
  dsimp only [t21330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43749_ok]
  decide +kernel
def t21329 : CertTree := (.dual 8 [(1,p 0x1554a41c88e62863105922082),(1,p 0x2a421034631438a1082)] [])
theorem t21329_ok : checkTreeNode 11 72 8 [1,0,0,2,3,0,6,0,0,4] [7] [] t21329 = true := by
  decide +kernel
def t21328 : CertTree := (.branch false t43743 [(2,t43744),(5,t43745),(6,t43746),(7,t43747),(8,t43748)])
theorem t21328_ok : checkTreeNode 11 72 8 [1,6,0,2,3,0,0,0,0,4] [] [] t21328 = true := by
  dsimp only [t21328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43743_ok,t43744_ok,t43745_ok,t43746_ok,t43747_ok,t43748_ok]
  decide +kernel
def t21291 : CertTree := (.branch false t43687 [(2,t43688),(4,t43689),(5,t43690),(6,t43691)])
theorem t21291_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,7,6,5] [] [] t21291 = true := by
  dsimp only [t21291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43687_ok,t43688_ok,t43689_ok,t43690_ok,t43691_ok]
  decide +kernel
def t21290 : CertTree := (.branch false t43682 [(2,t43683),(4,t43684),(5,t43685),(7,t43686)])
theorem t21290_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,7,0,6,5] [] [] t21290 = true := by
  dsimp only [t21290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43682_ok,t43683_ok,t43684_ok,t43685_ok,t43686_ok]
  decide +kernel
def t21289 : CertTree := (.branch false t43677 [(2,t43678),(4,t43679),(6,t43680),(7,t43681)])
theorem t21289_ok : checkTreeNode 11 72 8 [1,3,0,2,0,7,0,0,6,5] [] [] t21289 = true := by
  dsimp only [t21289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43677_ok,t43678_ok,t43679_ok,t43680_ok,t43681_ok]
  decide +kernel
def t21288 : CertTree := (.branch false t43672 [(2,t43673),(5,t43674),(6,t43675),(7,t43676)])
theorem t21288_ok : checkTreeNode 11 72 8 [1,3,0,2,7,0,0,0,6,5] [] [] t21288 = true := by
  dsimp only [t21288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t43672_ok,t43673_ok,t43674_ok,t43675_ok,t43676_ok]
  decide +kernel
def t21287 : CertTree := (.conflictDup 0 3 8 10)
theorem t21287_ok : checkTreeNode 11 72 8 [1,3,7,2,0,0,0,0,6,5] [] [] t21287 = true := by
  decide +kernel
def t21286 : CertTree := (.dual 30 [(1,p 0xaaaaa2394834518828c2),(2,p 0xaaa89e31482c418820c2),(2,p 0xa9e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t21286_ok : checkTreeNode 11 72 8 [1,3,0,2,0,0,0,0,6,5] [7] [] t21286 = true := by
  decide +kernel
def t7903 : CertTree := (.branch false t21329 [(1,t21330),(2,t21331),(5,t21332),(7,t21333),(8,t21334)])
theorem t7903_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,6,0,0,4] [] [] t7903 = true := by
  dsimp only [t7903, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21329_ok,t21330_ok,t21331_ok,t21332_ok,t21333_ok,t21334_ok]
  decide +kernel
def t7902 : CertTree := (.dual 10001 [(171,p 0x1555528e614728a39079a3082),(641,p 0x1555524e610728839069a3082),(43,p 0x1554739c48a1082),(897,p 0x1521080a1082)] [])
theorem t7902_ok : checkTreeNode 11 72 7 [1,0,0,2,3,6,0,0,0,4] [] [] t7902 = true := by
  decide +kernel
def t7901 : CertTree := (.dual 10000 [(312,p 0x15555548314398818c3162882),(938,p 0x155553c7314398818c3162882),(1875,p 0x4a52)] [])
theorem t7901_ok : checkTreeNode 11 72 7 [1,0,6,2,3,0,0,0,0,4] [] [] t7901 = true := by
  decide +kernel
def t7900 : CertTree := (.advance 0 2 t21328)
theorem t7900_ok : checkTreeNode 11 72 7 [1,6,0,2,3,0,0,0,0,4] [] [] t7900 = true := by
  dsimp only [t7900, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21328_ok]
  decide +kernel
def t7899 : CertTree := (.dual 30 [(1,p 0x2aaaaa9062873106962882),(2,p 0x2aaaa88e62863105922082),(2,p 0x1554f3c631438e1882),(1,p 0x14948f18c60a1082)] [])
theorem t7899_ok : checkTreeNode 11 72 7 [1,0,0,2,3,0,0,0,0,4] [6] [] t7899 = true := by
  decide +kernel
def t7877 : CertTree := (.branch false t21286 [(2,t21287),(4,t21288),(5,t21289),(6,t21290),(7,t21291)])
theorem t7877_ok : checkTreeNode 11 72 7 [1,3,0,2,0,0,0,0,6,5] [] [] t7877 = true := by
  dsimp only [t7877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21286_ok,t21287_ok,t21288_ok,t21289_ok,t21290_ok,t21291_ok]
  decide +kernel
end Pure11L72
