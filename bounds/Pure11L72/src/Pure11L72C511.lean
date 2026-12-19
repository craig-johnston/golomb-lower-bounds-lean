import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229245 : CertTree := (.conflictDup 0 4 6 10)
theorem t229245_ok : checkTreeNode 11 72 17 [1,8,16,5,7,3,11,13,4,2] [] [] t229245 = true := by
  decide +kernel
def t229244 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t229244_ok : checkTreeNode 11 72 17 [1,8,0,5,7,3,11,13,4,2] [16] [] t229244 = true := by
  decide +kernel
def t227189 : CertTree := (.branch false t229244 [(2,t229245)])
theorem t227189_ok : checkTreeNode 11 72 16 [1,8,0,5,7,3,11,13,4,2] [] [] t227189 = true := by
  dsimp only [t227189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229244_ok,t229245_ok]
  decide +kernel
def t227188 : CertTree := (.conflictDup 0 3 7 10)
theorem t227188_ok : checkTreeNode 11 72 16 [1,7,13,5,11,3,9,15,4,2] [10] [] t227188 = true := by
  decide +kernel
def t227187 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227187_ok : checkTreeNode 11 72 16 [1,7,13,5,11,3,9,0,4,2] [15,10] [] t227187 = true := by
  decide +kernel
def t227186 : CertTree := (.conflictDup 0 3 7 9)
theorem t227186_ok : checkTreeNode 11 72 16 [1,7,11,5,9,3,10,15,4,2] [] [] t227186 = true := by
  decide +kernel
def t227185 : CertTree := (.dual 4 [(1,p 0x5210),(1,p 0x4210)] [])
theorem t227185_ok : checkTreeNode 11 72 16 [1,7,11,5,9,3,10,0,4,2] [15] [] t227185 = true := by
  decide +kernel
def t227184 : CertTree := (.conflictDup 0 3 7 10)
theorem t227184_ok : checkTreeNode 11 72 16 [1,8,12,5,11,3,10,15,4,2] [7] [] t227184 = true := by
  decide +kernel
def t227183 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t227183_ok : checkTreeNode 11 72 16 [1,8,12,5,11,3,10,0,4,2] [15,7] [] t227183 = true := by
  decide +kernel
def t223293 : CertTree := (.conflictDup 1 4 6 9)
theorem t223293_ok : checkTreeNode 11 72 15 [1,8,12,5,0,3,14,7,4,2] [10] [] t223293 = true := by
  decide +kernel
def t223292 : CertTree := (.conflictDup 2 4 4 6)
theorem t223292_ok : checkTreeNode 11 72 15 [1,8,12,5,14,3,0,7,4,2] [10] [] t223292 = true := by
  decide +kernel
def t223291 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t223291_ok : checkTreeNode 11 72 15 [1,8,12,5,0,3,0,7,4,2] [14,10] [] t223291 = true := by
  decide +kernel
def t223290 : CertTree := (.advance 3 6 t227189)
theorem t223290_ok : checkTreeNode 11 72 15 [1,8,0,5,7,3,11,13,4,2] [] [] t223290 = true := by
  dsimp only [t223290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227189_ok]
  decide +kernel
def t223289 : CertTree := (.conflictDup 0 4 6 8)
theorem t223289_ok : checkTreeNode 11 72 15 [1,9,7,5,0,3,8,14,4,2] [13] [] t223289 = true := by
  decide +kernel
def t223288 : CertTree := (.conflictDup 0 3 4 6)
theorem t223288_ok : checkTreeNode 11 72 15 [1,9,7,5,14,3,8,0,4,2] [13] [] t223288 = true := by
  decide +kernel
def t223287 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t223287_ok : checkTreeNode 11 72 15 [1,9,7,5,0,3,8,0,4,2] [14,13] [] t223287 = true := by
  decide +kernel
def t223286 : CertTree := (.conflictDup 3 6 7 9)
theorem t223286_ok : checkTreeNode 11 72 15 [1,7,0,5,10,3,9,14,4,2] [11] [] t223286 = true := by
  decide +kernel
def t223285 : CertTree := (.conflictDup 0 3 4 7)
theorem t223285_ok : checkTreeNode 11 72 15 [1,7,14,5,10,3,9,0,4,2] [11] [] t223285 = true := by
  decide +kernel
def t223284 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t223284_ok : checkTreeNode 11 72 15 [1,7,0,5,10,3,9,0,4,2] [14,11] [] t223284 = true := by
  decide +kernel
def t223283 : CertTree := (.branch false t227187 [(7,t227188)])
theorem t223283_ok : checkTreeNode 11 72 15 [1,7,13,5,11,3,9,0,4,2] [10] [] t223283 = true := by
  dsimp only [t223283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227187_ok,t227188_ok]
  decide +kernel
def t223282 : CertTree := (.branch false t227185 [(7,t227186)])
theorem t223282_ok : checkTreeNode 11 72 15 [1,7,11,5,9,3,10,0,4,2] [] [] t223282 = true := by
  dsimp only [t223282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227185_ok,t227186_ok]
  decide +kernel
def t223281 : CertTree := (.conflictDup 3 6 7 10)
theorem t223281_ok : checkTreeNode 11 72 15 [1,7,11,5,12,3,10,14,4,2] [9] [] t223281 = true := by
  decide +kernel
def t223280 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t223280_ok : checkTreeNode 11 72 15 [1,7,11,5,12,3,10,0,4,2] [14,9] [] t223280 = true := by
  decide +kernel
def t223279 : CertTree := (.branch false t227183 [(7,t227184)])
theorem t223279_ok : checkTreeNode 11 72 15 [1,8,12,5,11,3,10,0,4,2] [7] [] t223279 = true := by
  dsimp only [t223279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227183_ok,t227184_ok]
  decide +kernel
def t214098 : CertTree := (.branch false t223291 [(4,t223292),(6,t223293)])
theorem t214098_ok : checkTreeNode 11 72 14 [1,8,12,5,0,3,0,7,4,2] [10] [] t214098 = true := by
  dsimp only [t214098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223291_ok,t223292_ok,t223293_ok]
  decide +kernel
def t214097 : CertTree := (.conflictDup 3 6 7 10)
theorem t214097_ok : checkTreeNode 11 72 14 [1,8,0,5,11,3,7,13,4,2] [12] [] t214097 = true := by
  decide +kernel
def t214096 : CertTree := (.conflictDup 1 3 4 7)
theorem t214096_ok : checkTreeNode 11 72 14 [1,8,13,5,11,3,7,0,4,2] [12] [] t214096 = true := by
  decide +kernel
def t214095 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214095_ok : checkTreeNode 11 72 14 [1,8,0,5,11,3,7,0,4,2] [13,12] [] t214095 = true := by
  decide +kernel
def t214094 : CertTree := (.conflictDup 1 3 7 10)
theorem t214094_ok : checkTreeNode 11 72 14 [1,8,11,5,0,3,7,13,4,2] [12] [] t214094 = true := by
  decide +kernel
def t214093 : CertTree := (.conflictDup 2 4 4 6)
theorem t214093_ok : checkTreeNode 11 72 14 [1,8,11,5,13,3,7,0,4,2] [12] [] t214093 = true := by
  decide +kernel
def t214092 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214092_ok : checkTreeNode 11 72 14 [1,8,11,5,0,3,7,0,4,2] [13,12] [] t214092 = true := by
  decide +kernel
def t214091 : CertTree := (.conflictDup 2 5 6 8)
theorem t214091_ok : checkTreeNode 11 72 14 [1,0,9,5,7,3,8,13,4,2] [] [] t214091 = true := by
  decide +kernel
def t214090 : CertTree := (.conflictDup 0 3 3 7)
theorem t214090_ok : checkTreeNode 11 72 14 [1,13,9,5,7,3,8,0,4,2] [] [] t214090 = true := by
  decide +kernel
def t214089 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t214089_ok : checkTreeNode 11 72 14 [1,0,9,5,7,3,8,0,4,2] [13] [] t214089 = true := by
  decide +kernel
def t214088 : CertTree := (.advance 5 7 t223290)
theorem t214088_ok : checkTreeNode 11 72 14 [1,8,0,5,7,3,11,13,4,2] [] [] t214088 = true := by
  dsimp only [t214088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223290_ok]
  decide +kernel
def t214087 : CertTree := (.conflictDup 1 3 4 7)
theorem t214087_ok : checkTreeNode 11 72 14 [1,8,13,5,7,3,11,0,4,2] [] [] t214087 = true := by
  decide +kernel
def t214086 : CertTree := (.dual 2 [(1,p 0x942018c6)] [])
theorem t214086_ok : checkTreeNode 11 72 14 [1,8,0,5,7,3,11,0,4,2] [13] [] t214086 = true := by
  decide +kernel
def t214085 : CertTree := (.conflictDup 1 3 7 10)
theorem t214085_ok : checkTreeNode 11 72 14 [1,8,11,5,7,3,0,13,4,2] [] [] t214085 = true := by
  decide +kernel
def t214084 : CertTree := (.conflictDup 2 4 5 7)
theorem t214084_ok : checkTreeNode 11 72 14 [1,8,11,5,7,3,13,0,4,2] [] [] t214084 = true := by
  decide +kernel
def t214083 : CertTree := (.dual 4 [(1,p 0xa9e39cc),(1,p 0x89e39cc)] [])
theorem t214083_ok : checkTreeNode 11 72 14 [1,8,11,5,7,3,0,0,4,2] [13] [] t214083 = true := by
  decide +kernel
def t214082 : CertTree := (.conflictDup 0 3 7 9)
theorem t214082_ok : checkTreeNode 11 72 14 [1,9,7,5,0,3,8,13,4,2] [] [] t214082 = true := by
  decide +kernel
def t214081 : CertTree := (.conflictDup 1 3 4 6)
theorem t214081_ok : checkTreeNode 11 72 14 [1,9,7,5,13,3,8,0,4,2] [] [] t214081 = true := by
  decide +kernel
def t214080 : CertTree := (.branch false t223287 [(4,t223288),(7,t223289)])
theorem t214080_ok : checkTreeNode 11 72 14 [1,9,7,5,0,3,8,0,4,2] [13] [] t214080 = true := by
  dsimp only [t214080, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223287_ok,t223288_ok,t223289_ok]
  decide +kernel
def t214079 : CertTree := (.branch false t223284 [(2,t223285),(7,t223286)])
theorem t214079_ok : checkTreeNode 11 72 14 [1,7,0,5,10,3,9,0,4,2] [11] [] t214079 = true := by
  dsimp only [t214079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223284_ok,t223285_ok,t223286_ok]
  decide +kernel
def t214078 : CertTree := (.conflictDup 1 3 7 9)
theorem t214078_ok : checkTreeNode 11 72 14 [1,7,10,5,0,3,9,13,4,2] [11] [] t214078 = true := by
  decide +kernel
def t214077 : CertTree := (.conflictDup 0 3 3 5)
theorem t214077_ok : checkTreeNode 11 72 14 [1,7,10,5,13,3,9,0,4,2] [11] [] t214077 = true := by
  decide +kernel
def t214076 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214076_ok : checkTreeNode 11 72 14 [1,7,10,5,0,3,9,0,4,2] [13,11] [] t214076 = true := by
  decide +kernel
def t214075 : CertTree := (.conflictDup 3 6 7 10)
theorem t214075_ok : checkTreeNode 11 72 14 [1,7,0,5,11,3,9,13,4,2] [10] [] t214075 = true := by
  decide +kernel
def t214074 : CertTree := (.advance 4 6 t223283)
theorem t214074_ok : checkTreeNode 11 72 14 [1,7,13,5,11,3,9,0,4,2] [10] [] t214074 = true := by
  dsimp only [t214074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223283_ok]
  decide +kernel
def t214073 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t214073_ok : checkTreeNode 11 72 14 [1,7,0,5,11,3,9,0,4,2] [13,10] [] t214073 = true := by
  decide +kernel
def t214072 : CertTree := (.conflictDup 0 3 7 10)
theorem t214072_ok : checkTreeNode 11 72 14 [1,7,11,5,0,3,9,13,4,2] [10] [] t214072 = true := by
  decide +kernel
def t214071 : CertTree := (.conflictDup 2 4 4 6)
theorem t214071_ok : checkTreeNode 11 72 14 [1,7,11,5,13,3,9,0,4,2] [10] [] t214071 = true := by
  decide +kernel
def t214070 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t214070_ok : checkTreeNode 11 72 14 [1,7,11,5,0,3,9,0,4,2] [13,10] [] t214070 = true := by
  decide +kernel
def t214069 : CertTree := (.advance 3 5 t223282)
theorem t214069_ok : checkTreeNode 11 72 14 [1,7,11,5,9,3,10,0,4,2] [] [] t214069 = true := by
  dsimp only [t214069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223282_ok]
  decide +kernel
def t214068 : CertTree := (.branch false t223280 [(7,t223281)])
theorem t214068_ok : checkTreeNode 11 72 14 [1,7,11,5,12,3,10,0,4,2] [9] [] t214068 = true := by
  dsimp only [t214068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223280_ok,t223281_ok]
  decide +kernel
def t214067 : CertTree := (.advance 4 6 t223279)
theorem t214067_ok : checkTreeNode 11 72 14 [1,8,12,5,11,3,10,0,4,2] [7] [] t214067 = true := by
  dsimp only [t214067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223279_ok]
  decide +kernel
def t195646 : CertTree := (.conflictDup 1 4 6 9)
theorem t195646_ok : checkTreeNode 11 72 13 [1,8,10,5,0,3,12,7,4,2] [] [] t195646 = true := by
  decide +kernel
def t195645 : CertTree := (.conflictDup 2 4 4 6)
theorem t195645_ok : checkTreeNode 11 72 13 [1,8,10,5,12,3,0,7,4,2] [] [] t195645 = true := by
  decide +kernel
def t195644 : CertTree := (.dual 10001 [(1429,p 0x1320e61a3148),(1428,p 0xf1ce61a2948)] [])
theorem t195644_ok : checkTreeNode 11 72 13 [1,8,10,5,0,3,0,7,4,2] [12] [] t195644 = true := by
  decide +kernel
def t195643 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t195643_ok : checkTreeNode 11 72 13 [1,8,0,5,0,3,12,7,4,2] [10] [] t195643 = true := by
  decide +kernel
def t195642 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t195642_ok : checkTreeNode 11 72 13 [1,8,0,5,12,3,0,7,4,2] [10] [] t195642 = true := by
  decide +kernel
def t195641 : CertTree := (.advance 7 10 t214098)
theorem t195641_ok : checkTreeNode 11 72 13 [1,8,12,5,0,3,0,7,4,2] [10] [] t195641 = true := by
  dsimp only [t195641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214098_ok]
  decide +kernel
def t195640 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t195640_ok : checkTreeNode 11 72 13 [1,8,0,5,0,3,0,7,4,2] [12,10] [] t195640 = true := by
  decide +kernel
def t195639 : CertTree := (.conflictDup 4 7 7 10)
theorem t195639_ok : checkTreeNode 11 72 13 [1,0,9,5,8,3,7,12,4,2] [] [] t195639 = true := by
  decide +kernel
def t195638 : CertTree := (.conflictDup 0 2 3 5)
theorem t195638_ok : checkTreeNode 11 72 13 [1,12,9,5,8,3,7,0,4,2] [] [] t195638 = true := by
  decide +kernel
def t195637 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t195637_ok : checkTreeNode 11 72 13 [1,0,9,5,8,3,7,0,4,2] [12] [] t195637 = true := by
  decide +kernel
def t195636 : CertTree := (.conflictDup 3 5 7 10)
theorem t195636_ok : checkTreeNode 11 72 13 [1,8,0,5,12,3,7,11,4,2] [] [] t195636 = true := by
  decide +kernel
def t195635 : CertTree := (.conflictDup 2 4 7 10)
theorem t195635_ok : checkTreeNode 11 72 13 [1,8,12,5,0,3,7,11,4,2] [] [] t195635 = true := by
  decide +kernel
def t195634 : CertTree := (.dual 4 [(1,p 0x1a314824318818c2)] [])
theorem t195634_ok : checkTreeNode 11 72 13 [1,8,0,5,0,3,7,11,4,2] [12] [] t195634 = true := by
  decide +kernel
def t195633 : CertTree := (.conflictDup 3 5 7 9)
theorem t195633_ok : checkTreeNode 11 72 13 [1,8,0,5,11,3,7,12,4,2] [] [] t195633 = true := by
  decide +kernel
def t195632 : CertTree := (.conflictDup 0 3 4 7)
theorem t195632_ok : checkTreeNode 11 72 13 [1,8,12,5,11,3,7,0,4,2] [] [] t195632 = true := by
  decide +kernel
def t195631 : CertTree := (.branch false t214095 [(2,t214096),(7,t214097)])
theorem t195631_ok : checkTreeNode 11 72 13 [1,8,0,5,11,3,7,0,4,2] [12] [] t195631 = true := by
  dsimp only [t195631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214095_ok,t214096_ok,t214097_ok]
  decide +kernel
def t195630 : CertTree := (.conflictDup 2 4 7 9)
theorem t195630_ok : checkTreeNode 11 72 13 [1,8,11,5,0,3,7,12,4,2] [] [] t195630 = true := by
  decide +kernel
def t195629 : CertTree := (.conflictDup 0 3 3 6)
theorem t195629_ok : checkTreeNode 11 72 13 [1,8,11,5,12,3,7,0,4,2] [] [] t195629 = true := by
  decide +kernel
def t195628 : CertTree := (.branch false t214092 [(4,t214093),(7,t214094)])
theorem t195628_ok : checkTreeNode 11 72 13 [1,8,11,5,0,3,7,0,4,2] [12] [] t195628 = true := by
  dsimp only [t195628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214092_ok,t214093_ok,t214094_ok]
  decide +kernel
def t195627 : CertTree := (.branch false t214089 [(1,t214090),(7,t214091)])
theorem t195627_ok : checkTreeNode 11 72 13 [1,0,9,5,7,3,8,0,4,2] [] [] t195627 = true := by
  dsimp only [t195627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214089_ok,t214090_ok,t214091_ok]
  decide +kernel
def t195626 : CertTree := (.branch false t214086 [(2,t214087),(7,t214088)])
theorem t195626_ok : checkTreeNode 11 72 13 [1,8,0,5,7,3,11,0,4,2] [] [] t195626 = true := by
  dsimp only [t195626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214086_ok,t214087_ok,t214088_ok]
  decide +kernel
def t195625 : CertTree := (.branch false t214083 [(6,t214084),(7,t214085)])
theorem t195625_ok : checkTreeNode 11 72 13 [1,8,11,5,7,3,0,0,4,2] [] [] t195625 = true := by
  dsimp only [t195625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214083_ok,t214084_ok,t214085_ok]
  decide +kernel
def t195624 : CertTree := (.branch false t214080 [(4,t214081),(7,t214082)])
theorem t195624_ok : checkTreeNode 11 72 13 [1,9,7,5,0,3,8,0,4,2] [] [] t195624 = true := by
  dsimp only [t195624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214080_ok,t214081_ok,t214082_ok]
  decide +kernel
def t195623 : CertTree := (.advance 4 6 t214079)
theorem t195623_ok : checkTreeNode 11 72 13 [1,7,0,5,10,3,9,0,4,2] [11] [] t195623 = true := by
  dsimp only [t195623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214079_ok]
  decide +kernel
def t195622 : CertTree := (.branch false t214076 [(4,t214077),(7,t214078)])
theorem t195622_ok : checkTreeNode 11 72 13 [1,7,10,5,0,3,9,0,4,2] [11] [] t195622 = true := by
  dsimp only [t195622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214076_ok,t214077_ok,t214078_ok]
  decide +kernel
def t195621 : CertTree := (.branch false t214073 [(2,t214074),(7,t214075)])
theorem t195621_ok : checkTreeNode 11 72 13 [1,7,0,5,11,3,9,0,4,2] [10] [] t195621 = true := by
  dsimp only [t195621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214073_ok,t214074_ok,t214075_ok]
  decide +kernel
def t195620 : CertTree := (.branch false t214070 [(4,t214071),(7,t214072)])
theorem t195620_ok : checkTreeNode 11 72 13 [1,7,11,5,0,3,9,0,4,2] [10] [] t195620 = true := by
  dsimp only [t195620, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214070_ok,t214071_ok,t214072_ok]
  decide +kernel
def t195619 : CertTree := (.advance 5 7 t214069)
theorem t195619_ok : checkTreeNode 11 72 13 [1,7,11,5,9,3,10,0,4,2] [] [] t195619 = true := by
  dsimp only [t195619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214069_ok]
  decide +kernel
def t195618 : CertTree := (.conflictDup 1 3 7 9)
theorem t195618_ok : checkTreeNode 11 72 13 [1,7,9,5,0,3,10,12,4,2] [11] [] t195618 = true := by
  decide +kernel
def t195617 : CertTree := (.conflictDup 0 3 3 5)
theorem t195617_ok : checkTreeNode 11 72 13 [1,7,9,5,12,3,10,0,4,2] [11] [] t195617 = true := by
  decide +kernel
def t195616 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t195616_ok : checkTreeNode 11 72 13 [1,7,9,5,0,3,10,0,4,2] [12,11] [] t195616 = true := by
  decide +kernel
def t195615 : CertTree := (.conflictDup 3 5 7 9)
theorem t195615_ok : checkTreeNode 11 72 13 [1,7,0,5,11,3,10,12,4,2] [9] [] t195615 = true := by
  decide +kernel
def t195614 : CertTree := (.conflictDup 1 4 4 7)
theorem t195614_ok : checkTreeNode 11 72 13 [1,7,12,5,11,3,10,0,4,2] [9] [] t195614 = true := by
  decide +kernel
def t195613 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195613_ok : checkTreeNode 11 72 13 [1,7,0,5,11,3,10,0,4,2] [12,9] [] t195613 = true := by
  decide +kernel
def t195612 : CertTree := (.conflictDup 1 3 7 10)
theorem t195612_ok : checkTreeNode 11 72 13 [1,7,11,5,0,3,10,12,4,2] [9] [] t195612 = true := by
  decide +kernel
def t195611 : CertTree := (.advance 5 7 t214068)
theorem t195611_ok : checkTreeNode 11 72 13 [1,7,11,5,12,3,10,0,4,2] [9] [] t195611 = true := by
  dsimp only [t195611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214068_ok]
  decide +kernel
def t195610 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t195610_ok : checkTreeNode 11 72 13 [1,7,11,5,0,3,10,0,4,2] [12,9] [] t195610 = true := by
  decide +kernel
def t195609 : CertTree := (.conflictDup 3 6 7 10)
theorem t195609_ok : checkTreeNode 11 72 13 [1,7,0,5,10,3,11,12,4,2] [9] [] t195609 = true := by
  decide +kernel
def t195608 : CertTree := (.conflictDup 1 4 4 7)
theorem t195608_ok : checkTreeNode 11 72 13 [1,7,12,5,10,3,11,0,4,2] [9] [] t195608 = true := by
  decide +kernel
def t195607 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195607_ok : checkTreeNode 11 72 13 [1,7,0,5,10,3,11,0,4,2] [12,9] [] t195607 = true := by
  decide +kernel
def t195606 : CertTree := (.conflictDup 3 5 7 9)
theorem t195606_ok : checkTreeNode 11 72 13 [1,8,0,5,11,3,10,12,4,2] [7] [] t195606 = true := by
  decide +kernel
def t195605 : CertTree := (.advance 5 7 t214067)
theorem t195605_ok : checkTreeNode 11 72 13 [1,8,12,5,11,3,10,0,4,2] [7] [] t195605 = true := by
  dsimp only [t195605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214067_ok]
  decide +kernel
def t195604 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t195604_ok : checkTreeNode 11 72 13 [1,8,0,5,11,3,10,0,4,2] [12,7] [] t195604 = true := by
  decide +kernel
def t195603 : CertTree := (.conflictDup 2 4 7 9)
theorem t195603_ok : checkTreeNode 11 72 13 [1,8,11,5,0,3,10,12,4,2] [7] [] t195603 = true := by
  decide +kernel
def t195602 : CertTree := (.conflictDup 0 4 4 7)
theorem t195602_ok : checkTreeNode 11 72 13 [1,8,11,5,12,3,10,0,4,2] [7] [] t195602 = true := by
  decide +kernel
def t195601 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t195601_ok : checkTreeNode 11 72 13 [1,8,11,5,0,3,10,0,4,2] [12,7] [] t195601 = true := by
  decide +kernel
def t166947 : CertTree := (.branch false t195644 [(4,t195645),(6,t195646)])
theorem t166947_ok : checkTreeNode 11 72 12 [1,8,10,5,0,3,0,7,4,2] [] [] t166947 = true := by
  dsimp only [t166947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195644_ok,t195645_ok,t195646_ok]
  decide +kernel
def t166946 : CertTree := (.branch false t195640 [(2,t195641),(4,t195642),(6,t195643)])
theorem t166946_ok : checkTreeNode 11 72 12 [1,8,0,5,0,3,0,7,4,2] [10] [] t166946 = true := by
  dsimp only [t166946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195640_ok,t195641_ok,t195642_ok,t195643_ok]
  decide +kernel
def t166945 : CertTree := (.branch false t195637 [(1,t195638),(7,t195639)])
theorem t166945_ok : checkTreeNode 11 72 12 [1,0,9,5,8,3,7,0,4,2] [] [] t166945 = true := by
  dsimp only [t166945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195637_ok,t195638_ok,t195639_ok]
  decide +kernel
def t166944 : CertTree := (.conflictDup 3 6 7 10)
theorem t166944_ok : checkTreeNode 11 72 12 [1,0,8,5,9,3,7,11,4,2] [] [] t166944 = true := by
  decide +kernel
def t166943 : CertTree := (.conflictDup 1 3 4 7)
theorem t166943_ok : checkTreeNode 11 72 12 [1,11,8,5,9,3,7,0,4,2] [] [] t166943 = true := by
  decide +kernel
def t166942 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t166942_ok : checkTreeNode 11 72 12 [1,0,8,5,9,3,7,0,4,2] [11] [] t166942 = true := by
  decide +kernel
def t166941 : CertTree := (.branch false t195634 [(2,t195635),(4,t195636)])
theorem t166941_ok : checkTreeNode 11 72 12 [1,8,0,5,0,3,7,11,4,2] [] [] t166941 = true := by
  dsimp only [t166941, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195634_ok,t195635_ok,t195636_ok]
  decide +kernel
def t166940 : CertTree := (.branch false t195631 [(2,t195632),(7,t195633)])
theorem t166940_ok : checkTreeNode 11 72 12 [1,8,0,5,11,3,7,0,4,2] [] [] t166940 = true := by
  dsimp only [t166940, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195631_ok,t195632_ok,t195633_ok]
  decide +kernel
def t166939 : CertTree := (.branch false t195628 [(4,t195629),(7,t195630)])
theorem t166939_ok : checkTreeNode 11 72 12 [1,8,11,5,0,3,7,0,4,2] [] [] t166939 = true := by
  dsimp only [t166939, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195628_ok,t195629_ok,t195630_ok]
  decide +kernel
def t166938 : CertTree := (.dual 9 [(1,p 0x2a520e29061e394834418820c2),(1,p 0x529418c6)] [])
theorem t166938_ok : checkTreeNode 11 72 12 [1,8,0,5,0,3,7,0,4,2] [11] [] t166938 = true := by
  decide +kernel
def t166937 : CertTree := (.advance 3 5 t195627)
theorem t166937_ok : checkTreeNode 11 72 12 [1,0,9,5,7,3,8,0,4,2] [] [] t166937 = true := by
  dsimp only [t166937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195627_ok]
  decide +kernel
def t166936 : CertTree := (.conflictDup 3 6 7 9)
theorem t166936_ok : checkTreeNode 11 72 12 [1,8,0,5,7,3,0,11,4,2] [] [] t166936 = true := by
  decide +kernel
def t166935 : CertTree := (.advance 3 5 t195626)
theorem t166935_ok : checkTreeNode 11 72 12 [1,8,0,5,7,3,11,0,4,2] [] [] t166935 = true := by
  dsimp only [t166935, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195626_ok]
  decide +kernel
def t166934 : CertTree := (.advance 3 5 t195625)
theorem t166934_ok : checkTreeNode 11 72 12 [1,8,11,5,7,3,0,0,4,2] [] [] t166934 = true := by
  dsimp only [t166934, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195625_ok]
  decide +kernel
def t166933 : CertTree := (.dual 5 [(1,p 0x153c739839ca24318818c2),(1,p 0x113c739818c6)] [])
theorem t166933_ok : checkTreeNode 11 72 12 [1,8,0,5,7,3,0,0,4,2] [11] [] t166933 = true := by
  decide +kernel
def t166932 : CertTree := (.advance 2 4 t195624)
theorem t166932_ok : checkTreeNode 11 72 12 [1,9,7,5,0,3,8,0,4,2] [] [] t166932 = true := by
  dsimp only [t166932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195624_ok]
  decide +kernel
def t166931 : CertTree := (.conflictDup 1 3 7 9)
theorem t166931_ok : checkTreeNode 11 72 12 [1,8,7,5,0,3,10,11,4,2] [] [] t166931 = true := by
  decide +kernel
def t166930 : CertTree := (.conflictDup 0 3 3 5)
theorem t166930_ok : checkTreeNode 11 72 12 [1,8,7,5,11,3,10,0,4,2] [] [] t166930 = true := by
  decide +kernel
def t166929 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t166929_ok : checkTreeNode 11 72 12 [1,8,7,5,0,3,10,0,4,2] [11] [] t166929 = true := by
  decide +kernel
def t166928 : CertTree := (.dual 10002 [(1429,p 0x1e314824418820c2),(1428,p 0x2c529018c6)] [])
theorem t166928_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,11,9,4,2] [10] [] t166928 = true := by
  decide +kernel
def t166927 : CertTree := (.dual 2 [(1,p 0x3c739820c6)] [])
theorem t166927_ok : checkTreeNode 11 72 12 [1,7,0,5,11,3,0,9,4,2] [10] [] t166927 = true := by
  decide +kernel
def t166926 : CertTree := (.dual 8 [(1,p 0x1320e61a3148),(1,p 0x111ce61a3148)] [])
theorem t166926_ok : checkTreeNode 11 72 12 [1,7,11,5,0,3,0,9,4,2] [10] [] t166926 = true := by
  decide +kernel
def t166925 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166925_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,0,9,4,2] [11,10] [] t166925 = true := by
  decide +kernel
def t166924 : CertTree := (.conflictDup 3 5 7 10)
theorem t166924_ok : checkTreeNode 11 72 12 [1,7,0,5,11,3,9,10,4,2] [] [] t166924 = true := by
  decide +kernel
def t166923 : CertTree := (.conflictDup 2 4 7 10)
theorem t166923_ok : checkTreeNode 11 72 12 [1,7,11,5,0,3,9,10,4,2] [] [] t166923 = true := by
  decide +kernel
def t166922 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t166922_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,9,10,4,2] [11] [] t166922 = true := by
  decide +kernel
def t166921 : CertTree := (.conflictDup 3 5 7 9)
theorem t166921_ok : checkTreeNode 11 72 12 [1,7,0,5,10,3,9,11,4,2] [] [] t166921 = true := by
  decide +kernel
def t166920 : CertTree := (.conflictDup 1 3 3 6)
theorem t166920_ok : checkTreeNode 11 72 12 [1,7,11,5,10,3,9,0,4,2] [] [] t166920 = true := by
  decide +kernel
def t166919 : CertTree := (.advance 5 7 t195623)
theorem t166919_ok : checkTreeNode 11 72 12 [1,7,0,5,10,3,9,0,4,2] [11] [] t166919 = true := by
  dsimp only [t166919, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195623_ok]
  decide +kernel
def t166918 : CertTree := (.conflictDup 1 3 7 10)
theorem t166918_ok : checkTreeNode 11 72 12 [1,7,10,5,0,3,9,11,4,2] [] [] t166918 = true := by
  decide +kernel
def t166917 : CertTree := (.conflictDup 0 4 4 7)
theorem t166917_ok : checkTreeNode 11 72 12 [1,7,10,5,11,3,9,0,4,2] [] [] t166917 = true := by
  decide +kernel
def t166916 : CertTree := (.advance 5 7 t195622)
theorem t166916_ok : checkTreeNode 11 72 12 [1,7,10,5,0,3,9,0,4,2] [11] [] t166916 = true := by
  dsimp only [t166916, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195622_ok]
  decide +kernel
def t166915 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t166915_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,9,11,4,2] [10] [] t166915 = true := by
  decide +kernel
def t166914 : CertTree := (.advance 5 7 t195621)
theorem t166914_ok : checkTreeNode 11 72 12 [1,7,0,5,11,3,9,0,4,2] [10] [] t166914 = true := by
  dsimp only [t166914, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195621_ok]
  decide +kernel
def t166913 : CertTree := (.advance 5 7 t195620)
theorem t166913_ok : checkTreeNode 11 72 12 [1,7,11,5,0,3,9,0,4,2] [10] [] t166913 = true := by
  dsimp only [t166913, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195620_ok]
  decide +kernel
def t166912 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t166912_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,9,0,4,2] [11,10] [] t166912 = true := by
  decide +kernel
def t166911 : CertTree := (.conflictDup 3 6 7 10)
theorem t166911_ok : checkTreeNode 11 72 12 [1,7,0,5,9,3,10,11,4,2] [] [] t166911 = true := by
  decide +kernel
def t166910 : CertTree := (.advance 4 6 t195619)
theorem t166910_ok : checkTreeNode 11 72 12 [1,7,11,5,9,3,10,0,4,2] [] [] t166910 = true := by
  dsimp only [t166910, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195619_ok]
  decide +kernel
def t166909 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t166909_ok : checkTreeNode 11 72 12 [1,7,0,5,9,3,10,0,4,2] [11] [] t166909 = true := by
  decide +kernel
def t166908 : CertTree := (.conflictDup 3 6 7 10)
theorem t166908_ok : checkTreeNode 11 72 12 [1,7,0,5,9,3,0,11,4,2] [10] [] t166908 = true := by
  decide +kernel
def t166907 : CertTree := (.conflictDup 3 5 5 7)
theorem t166907_ok : checkTreeNode 11 72 12 [1,7,0,5,9,3,11,0,4,2] [10] [] t166907 = true := by
  decide +kernel
def t166906 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x89e39cc)] [])
theorem t166906_ok : checkTreeNode 11 72 12 [1,7,11,5,9,3,0,0,4,2] [10] [] t166906 = true := by
  decide +kernel
def t166905 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t166905_ok : checkTreeNode 11 72 12 [1,7,0,5,9,3,0,0,4,2] [11,10] [] t166905 = true := by
  decide +kernel
def t166904 : CertTree := (.conflictDup 0 3 7 10)
theorem t166904_ok : checkTreeNode 11 72 12 [1,7,9,5,0,3,10,11,4,2] [] [] t166904 = true := by
  decide +kernel
def t166903 : CertTree := (.conflictDup 2 4 4 6)
theorem t166903_ok : checkTreeNode 11 72 12 [1,7,9,5,11,3,10,0,4,2] [] [] t166903 = true := by
  decide +kernel
def t166902 : CertTree := (.branch false t195616 [(4,t195617),(7,t195618)])
theorem t166902_ok : checkTreeNode 11 72 12 [1,7,9,5,0,3,10,0,4,2] [11] [] t166902 = true := by
  dsimp only [t166902, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195616_ok,t195617_ok,t195618_ok]
  decide +kernel
def t166901 : CertTree := (.conflictDup 0 3 7 10)
theorem t166901_ok : checkTreeNode 11 72 12 [1,7,9,5,10,3,0,11,4,2] [] [] t166901 = true := by
  decide +kernel
def t166900 : CertTree := (.conflictDup 2 4 5 7)
theorem t166900_ok : checkTreeNode 11 72 12 [1,7,9,5,10,3,11,0,4,2] [] [] t166900 = true := by
  decide +kernel
def t166899 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c8),(2,p 0x1554839839ca),(2,p 0xa9e39cc),(1,p 0x39ce)] [])
theorem t166899_ok : checkTreeNode 11 72 12 [1,7,9,5,10,3,0,0,4,2] [11] [] t166899 = true := by
  decide +kernel
def t166898 : CertTree := (.conflictDup 5 7 7 9)
theorem t166898_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,11,10,4,2] [9] [] t166898 = true := by
  decide +kernel
def t166897 : CertTree := (.conflictDup 3 5 7 10)
theorem t166897_ok : checkTreeNode 11 72 12 [1,7,0,5,11,3,0,10,4,2] [9] [] t166897 = true := by
  decide +kernel
def t166896 : CertTree := (.conflictDup 2 4 7 10)
theorem t166896_ok : checkTreeNode 11 72 12 [1,7,11,5,0,3,0,10,4,2] [9] [] t166896 = true := by
  decide +kernel
def t166895 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t166895_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,0,10,4,2] [11,9] [] t166895 = true := by
  decide +kernel
def t166894 : CertTree := (.dual 10002 [(1429,p 0x1e394824418820c2),(1428,p 0x529418c6)] [])
theorem t166894_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,10,11,4,2] [9] [] t166894 = true := by
  decide +kernel
def t166893 : CertTree := (.branch false t195613 [(2,t195614),(7,t195615)])
theorem t166893_ok : checkTreeNode 11 72 12 [1,7,0,5,11,3,10,0,4,2] [9] [] t166893 = true := by
  dsimp only [t166893, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195613_ok,t195614_ok,t195615_ok]
  decide +kernel
def t166892 : CertTree := (.branch false t195610 [(4,t195611),(7,t195612)])
theorem t166892_ok : checkTreeNode 11 72 12 [1,7,11,5,0,3,10,0,4,2] [9] [] t166892 = true := by
  dsimp only [t166892, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195610_ok,t195611_ok,t195612_ok]
  decide +kernel
def t166891 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t166891_ok : checkTreeNode 11 72 12 [1,7,0,5,0,3,10,0,4,2] [11,9] [] t166891 = true := by
  decide +kernel
def t166890 : CertTree := (.conflictDup 3 5 7 9)
theorem t166890_ok : checkTreeNode 11 72 12 [1,7,0,5,10,3,0,11,4,2] [9] [] t166890 = true := by
  decide +kernel
def t166889 : CertTree := (.branch false t195607 [(2,t195608),(7,t195609)])
theorem t166889_ok : checkTreeNode 11 72 12 [1,7,0,5,10,3,11,0,4,2] [9] [] t166889 = true := by
  dsimp only [t166889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195607_ok,t195608_ok,t195609_ok]
  decide +kernel
def t166888 : CertTree := (.conflictDup 1 3 3 6)
theorem t166888_ok : checkTreeNode 11 72 12 [1,7,11,5,10,3,0,0,4,2] [9] [] t166888 = true := by
  decide +kernel
def t166887 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t166887_ok : checkTreeNode 11 72 12 [1,7,0,5,10,3,0,0,4,2] [11,9] [] t166887 = true := by
  decide +kernel
def t166886 : CertTree := (.dual 8 [(1,p 0x1e394834418820c2)] [])
theorem t166886_ok : checkTreeNode 11 72 12 [1,8,0,5,0,3,10,11,4,2] [7] [] t166886 = true := by
  decide +kernel
def t166885 : CertTree := (.branch false t195604 [(2,t195605),(7,t195606)])
theorem t166885_ok : checkTreeNode 11 72 12 [1,8,0,5,11,3,10,0,4,2] [7] [] t166885 = true := by
  dsimp only [t166885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195604_ok,t195605_ok,t195606_ok]
  decide +kernel
def t166884 : CertTree := (.branch false t195601 [(4,t195602),(7,t195603)])
theorem t166884_ok : checkTreeNode 11 72 12 [1,8,11,5,0,3,10,0,4,2] [7] [] t166884 = true := by
  dsimp only [t166884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t195601_ok,t195602_ok,t195603_ok]
  decide +kernel
def t166883 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t166883_ok : checkTreeNode 11 72 12 [1,8,0,5,0,3,10,0,4,2] [11,7] [] t166883 = true := by
  decide +kernel
def t130412 : CertTree := (.conflictDup 5 7 7 10)
theorem t130412_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,10,7,4,2] [] [] t130412 = true := by
  decide +kernel
def t130411 : CertTree := (.conflictDup 4 6 7 10)
theorem t130411_ok : checkTreeNode 11 72 11 [1,8,0,5,10,3,0,7,4,2] [] [] t130411 = true := by
  decide +kernel
def t130410 : CertTree := (.advance 7 9 t166947)
theorem t130410_ok : checkTreeNode 11 72 11 [1,8,10,5,0,3,0,7,4,2] [] [] t130410 = true := by
  dsimp only [t130410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166947_ok]
  decide +kernel
def t130409 : CertTree := (.advance 7 9 t166946)
theorem t130409_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,0,7,4,2] [10] [] t130409 = true := by
  dsimp only [t130409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166946_ok]
  decide +kernel
def t130408 : CertTree := (.advance 4 6 t166945)
theorem t130408_ok : checkTreeNode 11 72 11 [1,0,9,5,8,3,7,0,4,2] [] [] t130408 = true := by
  dsimp only [t130408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166945_ok]
  decide +kernel
def t130407 : CertTree := (.branch false t166942 [(1,t166943),(7,t166944)])
theorem t130407_ok : checkTreeNode 11 72 11 [1,0,8,5,9,3,7,0,4,2] [] [] t130407 = true := by
  dsimp only [t130407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166942_ok,t166943_ok,t166944_ok]
  decide +kernel
def t130406 : CertTree := (.branch false t166938 [(2,t166939),(4,t166940),(7,t166941)])
theorem t130406_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,7,0,4,2] [] [] t130406 = true := by
  dsimp only [t130406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166938_ok,t166939_ok,t166940_ok,t166941_ok]
  decide +kernel
def t130405 : CertTree := (.advance 5 7 t166937)
theorem t130405_ok : checkTreeNode 11 72 11 [1,0,9,5,7,3,8,0,4,2] [] [] t130405 = true := by
  dsimp only [t130405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166937_ok]
  decide +kernel
def t130404 : CertTree := (.branch false t166933 [(2,t166934),(6,t166935),(7,t166936)])
theorem t130404_ok : checkTreeNode 11 72 11 [1,8,0,5,7,3,0,0,4,2] [] [] t130404 = true := by
  dsimp only [t130404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166933_ok,t166934_ok,t166935_ok,t166936_ok]
  decide +kernel
def t130403 : CertTree := (.conflictDup 3 5 7 10)
theorem t130403_ok : checkTreeNode 11 72 11 [1,0,7,5,10,3,8,9,4,2] [] [] t130403 = true := by
  decide +kernel
def t130402 : CertTree := (.conflictDup 0 4 6 10)
theorem t130402_ok : checkTreeNode 11 72 11 [1,10,7,5,0,3,8,9,4,2] [] [] t130402 = true := by
  decide +kernel
def t130401 : CertTree := (.dual 30 [(1,p 0x22394818a3162882),(2,p 0x1e314814a3122082),(2,p 0xd14a40e1882),(1,p 0x14a50a1082)] [])
theorem t130401_ok : checkTreeNode 11 72 11 [1,0,7,5,0,3,8,9,4,2] [10] [] t130401 = true := by
  decide +kernel
def t130400 : CertTree := (.advance 5 7 t166932)
theorem t130400_ok : checkTreeNode 11 72 11 [1,9,7,5,0,3,8,0,4,2] [] [] t130400 = true := by
  dsimp only [t130400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166932_ok]
  decide +kernel
def t130399 : CertTree := (.conflictDup 0 3 7 10)
theorem t130399_ok : checkTreeNode 11 72 11 [1,8,7,5,0,3,0,10,4,2] [] [] t130399 = true := by
  decide +kernel
def t130398 : CertTree := (.branch false t166929 [(4,t166930),(7,t166931)])
theorem t130398_ok : checkTreeNode 11 72 11 [1,8,7,5,0,3,10,0,4,2] [] [] t130398 = true := by
  dsimp only [t130398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166929_ok,t166930_ok,t166931_ok]
  decide +kernel
def t130397 : CertTree := (.conflictDup 1 3 3 5)
theorem t130397_ok : checkTreeNode 11 72 11 [1,8,7,5,10,3,0,0,4,2] [] [] t130397 = true := by
  decide +kernel
def t130396 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t130396_ok : checkTreeNode 11 72 11 [1,8,7,5,0,3,0,0,4,2] [10] [] t130396 = true := by
  decide +kernel
def t130395 : CertTree := (.conflictDup 5 7 7 9)
theorem t130395_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,10,9,4,2] [] [] t130395 = true := by
  decide +kernel
def t130394 : CertTree := (.conflictDup 3 5 7 10)
theorem t130394_ok : checkTreeNode 11 72 11 [1,7,0,5,10,3,0,9,4,2] [] [] t130394 = true := by
  decide +kernel
def t130393 : CertTree := (.conflictDup 2 4 7 10)
theorem t130393_ok : checkTreeNode 11 72 11 [1,7,10,5,0,3,0,9,4,2] [] [] t130393 = true := by
  decide +kernel
def t130392 : CertTree := (.branch false t166925 [(2,t166926),(4,t166927),(6,t166928)])
theorem t130392_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,0,9,4,2] [10] [] t130392 = true := by
  dsimp only [t130392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166925_ok,t166926_ok,t166927_ok,t166928_ok]
  decide +kernel
def t130391 : CertTree := (.branch false t166922 [(2,t166923),(4,t166924)])
theorem t130391_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,9,10,4,2] [] [] t130391 = true := by
  dsimp only [t130391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166922_ok,t166923_ok,t166924_ok]
  decide +kernel
def t130390 : CertTree := (.branch false t166919 [(2,t166920),(7,t166921)])
theorem t130390_ok : checkTreeNode 11 72 11 [1,7,0,5,10,3,9,0,4,2] [] [] t130390 = true := by
  dsimp only [t130390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166919_ok,t166920_ok,t166921_ok]
  decide +kernel
def t130389 : CertTree := (.branch false t166916 [(4,t166917),(7,t166918)])
theorem t130389_ok : checkTreeNode 11 72 11 [1,7,10,5,0,3,9,0,4,2] [] [] t130389 = true := by
  dsimp only [t130389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166916_ok,t166917_ok,t166918_ok]
  decide +kernel
def t130388 : CertTree := (.branch false t166912 [(2,t166913),(4,t166914),(7,t166915)])
theorem t130388_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,9,0,4,2] [10] [] t130388 = true := by
  dsimp only [t130388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166912_ok,t166913_ok,t166914_ok,t166915_ok]
  decide +kernel
def t130387 : CertTree := (.conflictDup 3 5 7 9)
theorem t130387_ok : checkTreeNode 11 72 11 [1,7,0,5,9,3,0,10,4,2] [] [] t130387 = true := by
  decide +kernel
def t130386 : CertTree := (.branch false t166909 [(2,t166910),(7,t166911)])
theorem t130386_ok : checkTreeNode 11 72 11 [1,7,0,5,9,3,10,0,4,2] [] [] t130386 = true := by
  dsimp only [t130386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166909_ok,t166910_ok,t166911_ok]
  decide +kernel
def t130385 : CertTree := (.conflictDup 1 3 3 6)
theorem t130385_ok : checkTreeNode 11 72 11 [1,7,10,5,9,3,0,0,4,2] [] [] t130385 = true := by
  decide +kernel
def t130384 : CertTree := (.branch false t166905 [(2,t166906),(6,t166907),(7,t166908)])
theorem t130384_ok : checkTreeNode 11 72 11 [1,7,0,5,9,3,0,0,4,2] [10] [] t130384 = true := by
  dsimp only [t130384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166905_ok,t166906_ok,t166907_ok,t166908_ok]
  decide +kernel
def t130383 : CertTree := (.conflictDup 1 3 7 10)
theorem t130383_ok : checkTreeNode 11 72 11 [1,7,9,5,0,3,0,10,4,2] [] [] t130383 = true := by
  decide +kernel
def t130382 : CertTree := (.branch false t166902 [(4,t166903),(7,t166904)])
theorem t130382_ok : checkTreeNode 11 72 11 [1,7,9,5,0,3,10,0,4,2] [] [] t130382 = true := by
  dsimp only [t130382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166902_ok,t166903_ok,t166904_ok]
  decide +kernel
def t130381 : CertTree := (.branch false t166899 [(6,t166900),(7,t166901)])
theorem t130381_ok : checkTreeNode 11 72 11 [1,7,9,5,10,3,0,0,4,2] [] [] t130381 = true := by
  dsimp only [t130381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166899_ok,t166900_ok,t166901_ok]
  decide +kernel
def t130380 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t130380_ok : checkTreeNode 11 72 11 [1,7,9,5,0,3,0,0,4,2] [10] [] t130380 = true := by
  decide +kernel
def t130379 : CertTree := (.branch false t166895 [(2,t166896),(4,t166897),(6,t166898)])
theorem t130379_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,0,10,4,2] [9] [] t130379 = true := by
  dsimp only [t130379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166895_ok,t166896_ok,t166897_ok,t166898_ok]
  decide +kernel
def t130378 : CertTree := (.branch false t166891 [(2,t166892),(4,t166893),(7,t166894)])
theorem t130378_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,10,0,4,2] [9] [] t130378 = true := by
  dsimp only [t130378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166891_ok,t166892_ok,t166893_ok,t166894_ok]
  decide +kernel
def t130377 : CertTree := (.branch false t166887 [(2,t166888),(6,t166889),(7,t166890)])
theorem t130377_ok : checkTreeNode 11 72 11 [1,7,0,5,10,3,0,0,4,2] [9] [] t130377 = true := by
  dsimp only [t130377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166887_ok,t166888_ok,t166889_ok,t166890_ok]
  decide +kernel
def t130376 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t130376_ok : checkTreeNode 11 72 11 [1,7,10,5,0,3,0,0,4,2] [9] [] t130376 = true := by
  decide +kernel
def t130375 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t130375_ok : checkTreeNode 11 72 11 [1,7,0,5,0,3,0,0,4,2] [10,9] [] t130375 = true := by
  decide +kernel
def t130374 : CertTree := (.dual 10000 [(571,p 0x1528e61e31482c418820c2),(1429,p 0x111ce61a314824318818c2),(286,p 0x1e39cc34529018c6)] [])
theorem t130374_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,0,10,4,2] [7] [] t130374 = true := by
  decide +kernel
def t130373 : CertTree := (.branch false t166883 [(2,t166884),(4,t166885),(7,t166886)])
theorem t130373_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,10,0,4,2] [7] [] t130373 = true := by
  dsimp only [t130373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t166883_ok,t166884_ok,t166885_ok,t166886_ok]
  decide +kernel
def t130372 : CertTree := (.dual 10000 [(1667,p 0xa9e39cc24318818c2),(1666,p 0x153c739820c6)] [])
theorem t130372_ok : checkTreeNode 11 72 11 [1,8,0,5,10,3,0,0,4,2] [7] [] t130372 = true := by
  decide +kernel
def t130371 : CertTree := (.dual 4 [(1,p 0x5511ce61a3148)] [])
theorem t130371_ok : checkTreeNode 11 72 11 [1,8,10,5,0,3,0,0,4,2] [7] [] t130371 = true := by
  decide +kernel
def t130370 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t130370_ok : checkTreeNode 11 72 11 [1,8,0,5,0,3,0,0,4,2] [10,7] [] t130370 = true := by
  decide +kernel
def t90805 : CertTree := (.branch false t130409 [(2,t130410),(4,t130411),(6,t130412)])
theorem t90805_ok : checkTreeNode 11 72 10 [1,8,0,5,0,3,0,7,4,2] [] [] t90805 = true := by
  dsimp only [t90805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130409_ok,t130410_ok,t130411_ok,t130412_ok]
  decide +kernel
def t90804 : CertTree := (.conflictDup 3 5 7 9)
theorem t90804_ok : checkTreeNode 11 72 10 [1,0,0,5,8,3,7,9,4,2] [] [] t90804 = true := by
  decide +kernel
def t90803 : CertTree := (.advance 5 7 t130408)
theorem t90803_ok : checkTreeNode 11 72 10 [1,0,9,5,8,3,7,0,4,2] [] [] t90803 = true := by
  dsimp only [t90803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130408_ok]
  decide +kernel
def t90802 : CertTree := (.conflictDup 0 2 5 7)
theorem t90802_ok : checkTreeNode 11 72 10 [1,9,0,5,8,3,7,0,4,2] [] [] t90802 = true := by
  decide +kernel
def t90801 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t90801_ok : checkTreeNode 11 72 10 [1,0,0,5,8,3,7,0,4,2] [9] [] t90801 = true := by
  decide +kernel
def t90800 : CertTree := (.conflictDup 2 4 7 9)
theorem t90800_ok : checkTreeNode 11 72 10 [1,0,8,5,0,3,7,9,4,2] [] [] t90800 = true := by
  decide +kernel
def t90799 : CertTree := (.advance 5 7 t130407)
theorem t90799_ok : checkTreeNode 11 72 10 [1,0,8,5,9,3,7,0,4,2] [] [] t90799 = true := by
  dsimp only [t90799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130407_ok]
  decide +kernel
def t90798 : CertTree := (.conflictDup 0 2 5 7)
theorem t90798_ok : checkTreeNode 11 72 10 [1,9,8,5,0,3,7,0,4,2] [] [] t90798 = true := by
  decide +kernel
def t90797 : CertTree := (.dual 10 [(1,p 0x2a520e290622394818a3122082),(1,p 0x14a50a1082)] [])
theorem t90797_ok : checkTreeNode 11 72 10 [1,0,8,5,0,3,7,0,4,2] [9] [] t90797 = true := by
  decide +kernel
def t90796 : CertTree := (.advance 5 7 t130406)
theorem t90796_ok : checkTreeNode 11 72 10 [1,8,0,5,0,3,7,0,4,2] [] [] t90796 = true := by
  dsimp only [t90796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130406_ok]
  decide +kernel
def t90795 : CertTree := (.conflictDup 3 6 7 10)
theorem t90795_ok : checkTreeNode 11 72 10 [1,0,0,5,7,3,8,9,4,2] [] [] t90795 = true := by
  decide +kernel
def t90794 : CertTree := (.advance 4 6 t130405)
theorem t90794_ok : checkTreeNode 11 72 10 [1,0,9,5,7,3,8,0,4,2] [] [] t90794 = true := by
  dsimp only [t90794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130405_ok]
  decide +kernel
def t90793 : CertTree := (.conflictDup 0 2 4 6)
theorem t90793_ok : checkTreeNode 11 72 10 [1,9,0,5,7,3,8,0,4,2] [] [] t90793 = true := by
  decide +kernel
def t90792 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t90792_ok : checkTreeNode 11 72 10 [1,0,0,5,7,3,8,0,4,2] [9] [] t90792 = true := by
  decide +kernel
def t90791 : CertTree := (.conflictDup 3 6 7 10)
theorem t90791_ok : checkTreeNode 11 72 10 [1,0,8,5,7,3,0,9,4,2] [] [] t90791 = true := by
  decide +kernel
def t90790 : CertTree := (.conflictDup 3 5 5 7)
theorem t90790_ok : checkTreeNode 11 72 10 [1,0,8,5,7,3,9,0,4,2] [] [] t90790 = true := by
  decide +kernel
def t90789 : CertTree := (.conflictDup 0 2 4 6)
theorem t90789_ok : checkTreeNode 11 72 10 [1,9,8,5,7,3,0,0,4,2] [] [] t90789 = true := by
  decide +kernel
def t90788 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t90788_ok : checkTreeNode 11 72 10 [1,0,8,5,7,3,0,0,4,2] [9] [] t90788 = true := by
  decide +kernel
def t90787 : CertTree := (.advance 4 6 t130404)
theorem t90787_ok : checkTreeNode 11 72 10 [1,8,0,5,7,3,0,0,4,2] [] [] t90787 = true := by
  dsimp only [t90787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130404_ok]
  decide +kernel
def t90786 : CertTree := (.branch false t130401 [(1,t130402),(4,t130403)])
theorem t90786_ok : checkTreeNode 11 72 10 [1,0,7,5,0,3,8,9,4,2] [] [] t90786 = true := by
  dsimp only [t90786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130401_ok,t130402_ok,t130403_ok]
  decide +kernel
def t90785 : CertTree := (.conflictDup 2 4 4 6)
theorem t90785_ok : checkTreeNode 11 72 10 [1,0,7,5,9,3,8,0,4,2] [] [] t90785 = true := by
  decide +kernel
def t90784 : CertTree := (.advance 0 2 t130400)
theorem t90784_ok : checkTreeNode 11 72 10 [1,9,7,5,0,3,8,0,4,2] [] [] t90784 = true := by
  dsimp only [t90784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130400_ok]
  decide +kernel
def t90783 : CertTree := (.dual 10001 [(159,p 0x2a520e29061e39481ca31e3882),(952,p 0x2a520e29061e394818a3122082),(1111,p 0xa1082)] [])
theorem t90783_ok : checkTreeNode 11 72 10 [1,0,7,5,0,3,8,0,4,2] [9] [] t90783 = true := by
  decide +kernel
def t90782 : CertTree := (.conflictDup 3 5 7 9)
theorem t90782_ok : checkTreeNode 11 72 10 [1,0,7,5,8,3,0,9,4,2] [] [] t90782 = true := by
  decide +kernel
def t90781 : CertTree := (.conflictDup 2 4 5 7)
theorem t90781_ok : checkTreeNode 11 72 10 [1,0,7,5,8,3,9,0,4,2] [] [] t90781 = true := by
  decide +kernel
def t90780 : CertTree := (.conflictDup 1 3 3 6)
theorem t90780_ok : checkTreeNode 11 72 10 [1,9,7,5,8,3,0,0,4,2] [] [] t90780 = true := by
  decide +kernel
def t90779 : CertTree := (.dual 30 [(1,p 0x1554a39841ca1ce4162882),(2,p 0xaaa41cc1ce5122082),(2,p 0x54f1ce60e1882),(1,p 0x1ce70a1082)] [])
theorem t90779_ok : checkTreeNode 11 72 10 [1,0,7,5,8,3,0,0,4,2] [9] [] t90779 = true := by
  decide +kernel
def t90778 : CertTree := (.branch false t130396 [(4,t130397),(6,t130398),(7,t130399)])
theorem t90778_ok : checkTreeNode 11 72 10 [1,8,7,5,0,3,0,0,4,2] [] [] t90778 = true := by
  dsimp only [t90778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130396_ok,t130397_ok,t130398_ok,t130399_ok]
  decide +kernel
def t90777 : CertTree := (.branch false t130392 [(2,t130393),(4,t130394),(6,t130395)])
theorem t90777_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,0,9,4,2] [] [] t90777 = true := by
  dsimp only [t90777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130392_ok,t130393_ok,t130394_ok,t130395_ok]
  decide +kernel
def t90776 : CertTree := (.branch false t130388 [(2,t130389),(4,t130390),(7,t130391)])
theorem t90776_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,9,0,4,2] [] [] t90776 = true := by
  dsimp only [t90776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130388_ok,t130389_ok,t130390_ok,t130391_ok]
  decide +kernel
def t90775 : CertTree := (.branch false t130384 [(2,t130385),(6,t130386),(7,t130387)])
theorem t90775_ok : checkTreeNode 11 72 10 [1,7,0,5,9,3,0,0,4,2] [] [] t90775 = true := by
  dsimp only [t90775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130384_ok,t130385_ok,t130386_ok,t130387_ok]
  decide +kernel
def t90774 : CertTree := (.branch false t130380 [(4,t130381),(6,t130382),(7,t130383)])
theorem t90774_ok : checkTreeNode 11 72 10 [1,7,9,5,0,3,0,0,4,2] [] [] t90774 = true := by
  dsimp only [t90774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130380_ok,t130381_ok,t130382_ok,t130383_ok]
  decide +kernel
def t90773 : CertTree := (.branch false t130375 [(2,t130376),(4,t130377),(6,t130378),(7,t130379)])
theorem t90773_ok : checkTreeNode 11 72 10 [1,7,0,5,0,3,0,0,4,2] [9] [] t90773 = true := by
  dsimp only [t90773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130375_ok,t130376_ok,t130377_ok,t130378_ok,t130379_ok]
  decide +kernel
def t90772 : CertTree := (.branch false t130370 [(2,t130371),(4,t130372),(6,t130373),(7,t130374)])
theorem t90772_ok : checkTreeNode 11 72 10 [1,8,0,5,0,3,0,0,4,2] [7] [] t90772 = true := by
  dsimp only [t90772, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130370_ok,t130371_ok,t130372_ok,t130373_ok,t130374_ok]
  decide +kernel
def t54786 : CertTree := (.conflictDup 5 7 7 9)
theorem t54786_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,8,7,4,2] [] [] t54786 = true := by
  decide +kernel
def t54785 : CertTree := (.conflictDup 3 5 7 10)
theorem t54785_ok : checkTreeNode 11 72 9 [1,0,0,5,8,3,0,7,4,2] [] [] t54785 = true := by
  decide +kernel
def t54784 : CertTree := (.conflictDup 2 4 7 10)
theorem t54784_ok : checkTreeNode 11 72 9 [1,0,8,5,0,3,0,7,4,2] [] [] t54784 = true := by
  decide +kernel
def t54783 : CertTree := (.advance 0 2 t90805)
theorem t54783_ok : checkTreeNode 11 72 9 [1,8,0,5,0,3,0,7,4,2] [] [] t54783 = true := by
  dsimp only [t54783, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90805_ok]
  decide +kernel
def t54782 : CertTree := (.dual 10000 [(909,p 0x2a51cc3c62906922082),(455,p 0x1e39cc34629048e1882),(454,p 0x1e39cc34629048a1082)] [])
theorem t54782_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,0,7,4,2] [8] [] t54782 = true := by
  decide +kernel
def t54781 : CertTree := (.dual 16 [(1,p 0x3c72904922082),(1,p 0x3c62904922082),(1,p 0x3c629048e1882)] [])
theorem t54781_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,7,8,4,2] [] [] t54781 = true := by
  decide +kernel
def t54780 : CertTree := (.branch false t90801 [(1,t90802),(2,t90803),(7,t90804)])
theorem t54780_ok : checkTreeNode 11 72 9 [1,0,0,5,8,3,7,0,4,2] [] [] t54780 = true := by
  dsimp only [t54780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90801_ok,t90802_ok,t90803_ok,t90804_ok]
  decide +kernel
def t54779 : CertTree := (.branch false t90797 [(1,t90798),(4,t90799),(7,t90800)])
theorem t54779_ok : checkTreeNode 11 72 9 [1,0,8,5,0,3,7,0,4,2] [] [] t54779 = true := by
  dsimp only [t54779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90797_ok,t90798_ok,t90799_ok,t90800_ok]
  decide +kernel
def t54778 : CertTree := (.advance 0 2 t90796)
theorem t54778_ok : checkTreeNode 11 72 9 [1,8,0,5,0,3,7,0,4,2] [] [] t54778 = true := by
  dsimp only [t54778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90796_ok]
  decide +kernel
def t54777 : CertTree := (.dual 10001 [(159,p 0x54a41c520c3c729079e3882),(952,p 0x54a41c520c3c72906922082),(1111,p 0xa1082)] [])
theorem t54777_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,7,0,4,2] [8] [] t54777 = true := by
  decide +kernel
def t54776 : CertTree := (.conflictDup 3 5 7 9)
theorem t54776_ok : checkTreeNode 11 72 9 [1,0,0,5,7,3,0,8,4,2] [] [] t54776 = true := by
  decide +kernel
def t54775 : CertTree := (.branch false t90792 [(1,t90793),(2,t90794),(7,t90795)])
theorem t54775_ok : checkTreeNode 11 72 9 [1,0,0,5,7,3,8,0,4,2] [] [] t54775 = true := by
  dsimp only [t54775, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90792_ok,t90793_ok,t90794_ok,t90795_ok]
  decide +kernel
def t54774 : CertTree := (.branch false t90788 [(1,t90789),(6,t90790),(7,t90791)])
theorem t54774_ok : checkTreeNode 11 72 9 [1,0,8,5,7,3,0,0,4,2] [] [] t54774 = true := by
  dsimp only [t54774, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90788_ok,t90789_ok,t90790_ok,t90791_ok]
  decide +kernel
def t54773 : CertTree := (.advance 0 2 t90787)
theorem t54773_ok : checkTreeNode 11 72 9 [1,8,0,5,7,3,0,0,4,2] [] [] t54773 = true := by
  dsimp only [t54773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90787_ok]
  decide +kernel
def t54772 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t54772_ok : checkTreeNode 11 72 9 [1,0,0,5,7,3,0,0,4,2] [8] [] t54772 = true := by
  decide +kernel
def t54771 : CertTree := (.conflictDup 2 4 7 9)
theorem t54771_ok : checkTreeNode 11 72 9 [1,0,7,5,0,3,0,8,4,2] [] [] t54771 = true := by
  decide +kernel
def t54770 : CertTree := (.branch false t90783 [(1,t90784),(4,t90785),(7,t90786)])
theorem t54770_ok : checkTreeNode 11 72 9 [1,0,7,5,0,3,8,0,4,2] [] [] t54770 = true := by
  dsimp only [t54770, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90783_ok,t90784_ok,t90785_ok,t90786_ok]
  decide +kernel
def t54769 : CertTree := (.branch false t90779 [(1,t90780),(6,t90781),(7,t90782)])
theorem t54769_ok : checkTreeNode 11 72 9 [1,0,7,5,8,3,0,0,4,2] [] [] t54769 = true := by
  dsimp only [t54769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90779_ok,t90780_ok,t90781_ok,t90782_ok]
  decide +kernel
def t54768 : CertTree := (.advance 0 2 t90778)
theorem t54768_ok : checkTreeNode 11 72 9 [1,8,7,5,0,3,0,0,4,2] [] [] t54768 = true := by
  dsimp only [t54768, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90778_ok]
  decide +kernel
def t54767 : CertTree := (.dual 10001 [(349,p 0x55520e61e314818a3122082),(814,p 0x55520e61e314814a3122082),(349,p 0x5511ce61e314814a3122082),(116,p 0x2a78e730d14a40e1882),(116,p 0x89e39cc18a50e1882)] [])
theorem t54767_ok : checkTreeNode 11 72 9 [1,0,7,5,0,3,0,0,4,2] [8] [] t54767 = true := by
  decide +kernel
def t54766 : CertTree := (.branch false t90773 [(2,t90774),(4,t90775),(6,t90776),(7,t90777)])
theorem t54766_ok : checkTreeNode 11 72 9 [1,7,0,5,0,3,0,0,4,2] [] [] t54766 = true := by
  dsimp only [t54766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90773_ok,t90774_ok,t90775_ok,t90776_ok,t90777_ok]
  decide +kernel
def t54765 : CertTree := (.dual 10001 [(1111,p 0x2a49cc3c62906922082),(556,p 0x1e39cc34629048a1082)] [])
theorem t54765_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,0,8,4,2] [7] [] t54765 = true := by
  decide +kernel
def t54764 : CertTree := (.dual 10001 [(159,p 0x54a41c520c3c729079e3882),(952,p 0x54a41c520c3c72906922082),(1111,p 0xa1082)] [])
theorem t54764_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,8,0,4,2] [7] [] t54764 = true := by
  decide +kernel
def t54763 : CertTree := (.dual 10000 [(3333,p 0x153c739848a1082),(1667,p 0x3c739848a1082)] [])
theorem t54763_ok : checkTreeNode 11 72 9 [1,0,0,5,8,3,0,0,4,2] [7] [] t54763 = true := by
  decide +kernel
def t54762 : CertTree := (.dual 10001 [(349,p 0x55520e61e314818a3122082),(814,p 0x55520e61e314814a3122082),(349,p 0x5511ce61e314814a3122082),(116,p 0x2a78e730d14a40e1882),(116,p 0x89e39cc18a50e1882)] [])
theorem t54762_ok : checkTreeNode 11 72 9 [1,0,8,5,0,3,0,0,4,2] [7] [] t54762 = true := by
  decide +kernel
def t54761 : CertTree := (.advance 0 2 t90772)
theorem t54761_ok : checkTreeNode 11 72 9 [1,8,0,5,0,3,0,0,4,2] [7] [] t54761 = true := by
  dsimp only [t54761, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t90772_ok]
  decide +kernel
def t54760 : CertTree := (.dual 30 [(1,p 0xaaa51cc4472906962882),(2,p 0xaaa41cc3c62905922082),(2,p 0xa9e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t54760_ok : checkTreeNode 11 72 9 [1,0,0,5,0,3,0,0,4,2] [8,7] [] t54760 = true := by
  decide +kernel
def t28197 : CertTree := (.branch false t54782 [(1,t54783),(2,t54784),(4,t54785),(6,t54786)])
theorem t28197_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,7,4,2] [] [] t28197 = true := by
  dsimp only [t28197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54782_ok,t54783_ok,t54784_ok,t54785_ok,t54786_ok]
  decide +kernel
def t28196 : CertTree := (.branch false t54777 [(1,t54778),(2,t54779),(4,t54780),(7,t54781)])
theorem t28196_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,7,0,4,2] [] [] t28196 = true := by
  dsimp only [t28196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54777_ok,t54778_ok,t54779_ok,t54780_ok,t54781_ok]
  decide +kernel
def t28195 : CertTree := (.branch false t54772 [(1,t54773),(2,t54774),(6,t54775),(7,t54776)])
theorem t28195_ok : checkTreeNode 11 72 8 [1,0,0,5,7,3,0,0,4,2] [] [] t28195 = true := by
  dsimp only [t28195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54772_ok,t54773_ok,t54774_ok,t54775_ok,t54776_ok]
  decide +kernel
def t28194 : CertTree := (.branch false t54767 [(1,t54768),(4,t54769),(6,t54770),(7,t54771)])
theorem t28194_ok : checkTreeNode 11 72 8 [1,0,7,5,0,3,0,0,4,2] [] [] t28194 = true := by
  dsimp only [t28194, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54767_ok,t54768_ok,t54769_ok,t54770_ok,t54771_ok]
  decide +kernel
def t28193 : CertTree := (.advance 0 2 t54766)
theorem t28193_ok : checkTreeNode 11 72 8 [1,7,0,5,0,3,0,0,4,2] [] [] t28193 = true := by
  dsimp only [t28193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54766_ok]
  decide +kernel
def t28192 : CertTree := (.branch false t54760 [(1,t54761),(2,t54762),(4,t54763),(6,t54764),(7,t54765)])
theorem t28192_ok : checkTreeNode 11 72 8 [1,0,0,5,0,3,0,0,4,2] [7] [] t28192 = true := by
  dsimp only [t28192, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t54760_ok,t54761_ok,t54762_ok,t54763_ok,t54764_ok,t54765_ok]
  decide +kernel
def t11728 : CertTree := (.branch false t28192 [(1,t28193),(2,t28194),(4,t28195),(6,t28196),(7,t28197)])
theorem t11728_ok : checkTreeNode 11 72 7 [1,0,0,5,0,3,0,0,4,2] [] [] t11728 = true := by
  dsimp only [t11728, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28192_ok,t28193_ok,t28194_ok,t28195_ok,t28196_ok,t28197_ok]
  decide +kernel
def t3706 : CertTree := (.advance 8 10 t11728)
theorem t3706_ok : checkTreeNode 11 72 6 [1,0,0,5,0,3,0,0,4,2] [] [] t3706 = true := by
  dsimp only [t3706, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11728_ok]
  decide +kernel
end Pure11L72
