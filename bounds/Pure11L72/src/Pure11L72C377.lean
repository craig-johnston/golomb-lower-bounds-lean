import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t220295 : CertTree := (.conflictDup 2 5 7 10)
theorem t220295_ok : checkTreeNode 11 72 15 [1,2,14,4,7,5,8,10,9,6] [] [] t220295 = true := by
  decide +kernel
def t220294 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t220294_ok : checkTreeNode 11 72 15 [1,2,0,4,7,5,8,10,9,6] [14] [] t220294 = true := by
  decide +kernel
def t207599 : CertTree := (.conflictDup 2 4 7 9)
theorem t207599_ok : checkTreeNode 11 72 14 [1,2,13,4,7,5,10,9,8,6] [] [] t207599 = true := by
  decide +kernel
def t207598 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t207598_ok : checkTreeNode 11 72 14 [1,2,0,4,7,5,10,9,8,6] [13] [] t207598 = true := by
  decide +kernel
def t207597 : CertTree := (.branch false t220294 [(2,t220295)])
theorem t207597_ok : checkTreeNode 11 72 14 [1,2,0,4,7,5,8,10,9,6] [] [] t207597 = true := by
  dsimp only [t207597, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t220294_ok,t220295_ok]
  decide +kernel
def t183226 : CertTree := (.branch false t207598 [(2,t207599)])
theorem t183226_ok : checkTreeNode 11 72 13 [1,2,0,4,7,5,10,9,8,6] [] [] t183226 = true := by
  dsimp only [t183226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207598_ok,t207599_ok]
  decide +kernel
def t183225 : CertTree := (.advance 5 7 t207597)
theorem t183225_ok : checkTreeNode 11 72 13 [1,2,0,4,7,5,8,10,9,6] [] [] t183225 = true := by
  dsimp only [t183225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207597_ok]
  decide +kernel
def t183224 : CertTree := (.conflictDup 0 3 8 10)
theorem t183224_ok : checkTreeNode 11 72 13 [1,2,12,4,9,5,6,10,7,8] [] [] t183224 = true := by
  decide +kernel
def t183223 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t183223_ok : checkTreeNode 11 72 13 [1,2,0,4,9,5,6,10,7,8] [12] [] t183223 = true := by
  decide +kernel
def t150382 : CertTree := (.advance 4 6 t183226)
theorem t150382_ok : checkTreeNode 11 72 12 [1,2,0,4,7,5,10,9,8,6] [] [] t150382 = true := by
  dsimp only [t150382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183226_ok]
  decide +kernel
def t150381 : CertTree := (.advance 4 6 t183225)
theorem t150381_ok : checkTreeNode 11 72 12 [1,2,0,4,7,5,8,10,9,6] [] [] t150381 = true := by
  dsimp only [t150381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183225_ok]
  decide +kernel
def t150380 : CertTree := (.branch false t183223 [(2,t183224)])
theorem t150380_ok : checkTreeNode 11 72 12 [1,2,0,4,9,5,6,10,7,8] [] [] t150380 = true := by
  dsimp only [t150380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183223_ok,t183224_ok]
  decide +kernel
def t111264 : CertTree := (.conflictDup 4 6 7 9)
theorem t111264_ok : checkTreeNode 11 72 11 [1,2,0,4,10,5,9,8,7,6] [] [] t111264 = true := by
  decide +kernel
def t111263 : CertTree := (.conflictDup 0 3 8 10)
theorem t111263_ok : checkTreeNode 11 72 11 [1,2,10,4,0,5,9,8,7,6] [] [] t111263 = true := by
  decide +kernel
def t111262 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111262_ok : checkTreeNode 11 72 11 [1,2,0,4,0,5,9,8,7,6] [10] [] t111262 = true := by
  decide +kernel
def t111261 : CertTree := (.conflictDup 5 7 8 10)
theorem t111261_ok : checkTreeNode 11 72 11 [1,2,0,4,8,5,10,7,9,6] [] [] t111261 = true := by
  decide +kernel
def t111260 : CertTree := (.conflictDup 2 5 7 10)
theorem t111260_ok : checkTreeNode 11 72 11 [1,2,10,4,8,5,0,7,9,6] [] [] t111260 = true := by
  decide +kernel
def t111259 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111259_ok : checkTreeNode 11 72 11 [1,2,0,4,8,5,0,7,9,6] [10] [] t111259 = true := by
  decide +kernel
def t111258 : CertTree := (.conflictDup 6 8 8 10)
theorem t111258_ok : checkTreeNode 11 72 11 [1,2,0,4,8,5,9,7,10,6] [] [] t111258 = true := by
  decide +kernel
def t111257 : CertTree := (.conflictDup 1 4 6 8)
theorem t111257_ok : checkTreeNode 11 72 11 [1,2,10,4,8,5,9,7,0,6] [] [] t111257 = true := by
  decide +kernel
def t111256 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111256_ok : checkTreeNode 11 72 11 [1,2,0,4,8,5,9,7,0,6] [10] [] t111256 = true := by
  decide +kernel
def t111255 : CertTree := (.conflictDup 3 5 8 10)
theorem t111255_ok : checkTreeNode 11 72 11 [1,2,0,4,10,5,7,9,8,6] [] [] t111255 = true := by
  decide +kernel
def t111254 : CertTree := (.conflictDup 2 4 8 10)
theorem t111254_ok : checkTreeNode 11 72 11 [1,2,10,4,0,5,7,9,8,6] [] [] t111254 = true := by
  decide +kernel
def t111253 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111253_ok : checkTreeNode 11 72 11 [1,2,0,4,0,5,7,9,8,6] [10] [] t111253 = true := by
  decide +kernel
def t111252 : CertTree := (.conflictDup 3 6 7 9)
theorem t111252_ok : checkTreeNode 11 72 11 [1,2,0,4,9,5,7,8,10,6] [] [] t111252 = true := by
  decide +kernel
def t111251 : CertTree := (.conflictDup 1 3 5 7)
theorem t111251_ok : checkTreeNode 11 72 11 [1,2,10,4,9,5,7,8,0,6] [] [] t111251 = true := by
  decide +kernel
def t111250 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111250_ok : checkTreeNode 11 72 11 [1,2,0,4,9,5,7,8,0,6] [10] [] t111250 = true := by
  decide +kernel
def t111249 : CertTree := (.advance 3 5 t150382)
theorem t111249_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,10,9,8,6] [] [] t111249 = true := by
  dsimp only [t111249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150382_ok]
  decide +kernel
def t111248 : CertTree := (.conflictDup 2 4 8 10)
theorem t111248_ok : checkTreeNode 11 72 11 [1,2,10,4,7,5,0,9,8,6] [] [] t111248 = true := by
  decide +kernel
def t111247 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111247_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,0,9,8,6] [10] [] t111247 = true := by
  decide +kernel
def t111246 : CertTree := (.conflictDup 5 7 8 10)
theorem t111246_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,10,8,9,6] [] [] t111246 = true := by
  decide +kernel
def t111245 : CertTree := (.conflictDup 1 5 7 10)
theorem t111245_ok : checkTreeNode 11 72 11 [1,2,10,4,7,5,0,8,9,6] [] [] t111245 = true := by
  decide +kernel
def t111244 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111244_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,0,8,9,6] [10] [] t111244 = true := by
  decide +kernel
def t111243 : CertTree := (.conflictDup 3 6 8 10)
theorem t111243_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,9,8,10,6] [] [] t111243 = true := by
  decide +kernel
def t111242 : CertTree := (.conflictDup 0 4 6 8)
theorem t111242_ok : checkTreeNode 11 72 11 [1,2,10,4,7,5,9,8,0,6] [] [] t111242 = true := by
  decide +kernel
def t111241 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111241_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,9,8,0,6] [10] [] t111241 = true := by
  decide +kernel
def t111240 : CertTree := (.advance 3 5 t150381)
theorem t111240_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,8,10,9,6] [] [] t111240 = true := by
  dsimp only [t111240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150381_ok]
  decide +kernel
def t111239 : CertTree := (.conflictDup 0 3 5 7)
theorem t111239_ok : checkTreeNode 11 72 11 [1,2,10,4,7,5,8,0,9,6] [] [] t111239 = true := by
  decide +kernel
def t111238 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111238_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,8,0,9,6] [10] [] t111238 = true := by
  decide +kernel
def t111237 : CertTree := (.conflictDup 3 6 8 10)
theorem t111237_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,8,9,10,6] [] [] t111237 = true := by
  decide +kernel
def t111236 : CertTree := (.conflictDup 0 4 6 8)
theorem t111236_ok : checkTreeNode 11 72 11 [1,2,10,4,7,5,8,9,0,6] [] [] t111236 = true := by
  decide +kernel
def t111235 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t111235_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,8,9,0,6] [10] [] t111235 = true := by
  decide +kernel
def t111234 : CertTree := (.conflictDup 3 5 8 10)
theorem t111234_ok : checkTreeNode 11 72 11 [1,2,0,4,10,5,7,9,6,8] [] [] t111234 = true := by
  decide +kernel
def t111233 : CertTree := (.conflictDup 2 4 8 10)
theorem t111233_ok : checkTreeNode 11 72 11 [1,2,10,4,0,5,7,9,6,8] [] [] t111233 = true := by
  decide +kernel
def t111232 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111232_ok : checkTreeNode 11 72 11 [1,2,0,4,0,5,7,9,6,8] [10] [] t111232 = true := by
  decide +kernel
def t111231 : CertTree := (.conflictDup 5 7 7 9)
theorem t111231_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,10,9,6,8] [] [] t111231 = true := by
  decide +kernel
def t111230 : CertTree := (.conflictDup 2 4 8 10)
theorem t111230_ok : checkTreeNode 11 72 11 [1,2,10,4,7,5,0,9,6,8] [] [] t111230 = true := by
  decide +kernel
def t111229 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111229_ok : checkTreeNode 11 72 11 [1,2,0,4,7,5,0,9,6,8] [10] [] t111229 = true := by
  decide +kernel
def t111228 : CertTree := (.conflictDup 4 6 7 9)
theorem t111228_ok : checkTreeNode 11 72 11 [1,2,0,4,10,5,8,6,9,7] [] [] t111228 = true := by
  decide +kernel
def t111227 : CertTree := (.conflictDup 1 4 8 10)
theorem t111227_ok : checkTreeNode 11 72 11 [1,2,10,4,0,5,8,6,9,7] [] [] t111227 = true := by
  decide +kernel
def t111226 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111226_ok : checkTreeNode 11 72 11 [1,2,0,4,0,5,8,6,9,7] [10] [] t111226 = true := by
  decide +kernel
def t111225 : CertTree := (.conflictDup 6 8 8 10)
theorem t111225_ok : checkTreeNode 11 72 11 [1,2,0,4,8,5,10,6,9,7] [] [] t111225 = true := by
  decide +kernel
def t111224 : CertTree := (.conflictDup 1 4 8 10)
theorem t111224_ok : checkTreeNode 11 72 11 [1,2,10,4,8,5,0,6,9,7] [] [] t111224 = true := by
  decide +kernel
def t111223 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t111223_ok : checkTreeNode 11 72 11 [1,2,0,4,8,5,0,6,9,7] [10] [] t111223 = true := by
  decide +kernel
def t111222 : CertTree := (.conflictDup 3 6 7 9)
theorem t111222_ok : checkTreeNode 11 72 11 [1,2,0,4,9,5,6,10,8,7] [] [] t111222 = true := by
  decide +kernel
def t111221 : CertTree := (.conflictDup 2 4 4 6)
theorem t111221_ok : checkTreeNode 11 72 11 [1,2,10,4,9,5,6,0,8,7] [] [] t111221 = true := by
  decide +kernel
def t111220 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111220_ok : checkTreeNode 11 72 11 [1,2,0,4,9,5,6,0,8,7] [10] [] t111220 = true := by
  decide +kernel
def t111219 : CertTree := (.conflictDup 3 5 6 8)
theorem t111219_ok : checkTreeNode 11 72 11 [1,2,0,4,10,5,6,8,9,7] [] [] t111219 = true := by
  decide +kernel
def t111218 : CertTree := (.conflictDup 1 4 8 10)
theorem t111218_ok : checkTreeNode 11 72 11 [1,2,10,4,0,5,6,8,9,7] [] [] t111218 = true := by
  decide +kernel
def t111217 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t111217_ok : checkTreeNode 11 72 11 [1,2,0,4,0,5,6,8,9,7] [10] [] t111217 = true := by
  decide +kernel
def t111216 : CertTree := (.advance 5 7 t150380)
theorem t111216_ok : checkTreeNode 11 72 11 [1,2,0,4,9,5,6,10,7,8] [] [] t111216 = true := by
  dsimp only [t111216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t150380_ok]
  decide +kernel
def t111215 : CertTree := (.conflictDup 2 4 4 6)
theorem t111215_ok : checkTreeNode 11 72 11 [1,2,10,4,9,5,6,0,7,8] [] [] t111215 = true := by
  decide +kernel
def t111214 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t111214_ok : checkTreeNode 11 72 11 [1,2,0,4,9,5,6,0,7,8] [10] [] t111214 = true := by
  decide +kernel
def t71497 : CertTree := (.branch false t111262 [(2,t111263),(4,t111264)])
theorem t71497_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,9,8,7,6] [] [] t71497 = true := by
  dsimp only [t71497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111262_ok,t111263_ok,t111264_ok]
  decide +kernel
def t71496 : CertTree := (.conflictDup 3 5 8 10)
theorem t71496_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,0,8,7,6] [] [] t71496 = true := by
  decide +kernel
def t71495 : CertTree := (.conflictDup 2 4 8 10)
theorem t71495_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,0,8,7,6] [] [] t71495 = true := by
  decide +kernel
def t71494 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71494_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,0,8,7,6] [9] [] t71494 = true := by
  decide +kernel
def t71493 : CertTree := (.conflictDup 5 7 8 10)
theorem t71493_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,9,7,8,6] [] [] t71493 = true := by
  decide +kernel
def t71492 : CertTree := (.conflictDup 4 6 8 10)
theorem t71492_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,0,7,8,6] [] [] t71492 = true := by
  decide +kernel
def t71491 : CertTree := (.conflictDup 1 4 7 9)
theorem t71491_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,0,7,8,6] [] [] t71491 = true := by
  decide +kernel
def t71490 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71490_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,0,7,8,6] [9] [] t71490 = true := by
  decide +kernel
def t71489 : CertTree := (.conflictDup 6 8 8 10)
theorem t71489_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,8,7,9,6] [] [] t71489 = true := by
  decide +kernel
def t71488 : CertTree := (.conflictDup 3 5 5 7)
theorem t71488_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,8,7,0,6] [] [] t71488 = true := by
  decide +kernel
def t71487 : CertTree := (.conflictDup 1 4 6 8)
theorem t71487_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,8,7,0,6] [] [] t71487 = true := by
  decide +kernel
def t71486 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71486_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,8,7,0,6] [9] [] t71486 = true := by
  decide +kernel
def t71485 : CertTree := (.branch false t111259 [(2,t111260),(6,t111261)])
theorem t71485_ok : checkTreeNode 11 72 10 [1,2,0,4,8,5,0,7,9,6] [] [] t71485 = true := by
  dsimp only [t71485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111259_ok,t111260_ok,t111261_ok]
  decide +kernel
def t71484 : CertTree := (.branch false t111256 [(2,t111257),(8,t111258)])
theorem t71484_ok : checkTreeNode 11 72 10 [1,2,0,4,8,5,9,7,0,6] [] [] t71484 = true := by
  dsimp only [t71484, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111256_ok,t111257_ok,t111258_ok]
  decide +kernel
def t71483 : CertTree := (.conflictDup 2 4 4 6)
theorem t71483_ok : checkTreeNode 11 72 10 [1,2,9,4,8,5,0,7,0,6] [] [] t71483 = true := by
  decide +kernel
def t71482 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71482_ok : checkTreeNode 11 72 10 [1,2,0,4,8,5,0,7,0,6] [9] [] t71482 = true := by
  decide +kernel
def t71481 : CertTree := (.branch false t111253 [(2,t111254),(4,t111255)])
theorem t71481_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,7,9,8,6] [] [] t71481 = true := by
  dsimp only [t71481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111253_ok,t111254_ok,t111255_ok]
  decide +kernel
def t71480 : CertTree := (.conflictDup 4 6 8 10)
theorem t71480_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,7,0,8,6] [] [] t71480 = true := by
  decide +kernel
def t71479 : CertTree := (.conflictDup 0 3 5 7)
theorem t71479_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,7,0,8,6] [] [] t71479 = true := by
  decide +kernel
def t71478 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71478_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,7,0,8,6] [9] [] t71478 = true := by
  decide +kernel
def t71477 : CertTree := (.conflictDup 6 8 8 10)
theorem t71477_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,7,8,9,6] [] [] t71477 = true := by
  decide +kernel
def t71476 : CertTree := (.branch false t111250 [(2,t111251),(8,t111252)])
theorem t71476_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,7,8,0,6] [] [] t71476 = true := by
  dsimp only [t71476, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111250_ok,t111251_ok,t111252_ok]
  decide +kernel
def t71475 : CertTree := (.conflictDup 1 4 6 8)
theorem t71475_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,7,8,0,6] [] [] t71475 = true := by
  decide +kernel
def t71474 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71474_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,7,8,0,6] [9] [] t71474 = true := by
  decide +kernel
def t71473 : CertTree := (.branch false t111247 [(2,t111248),(6,t111249)])
theorem t71473_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,0,9,8,6] [] [] t71473 = true := by
  dsimp only [t71473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111247_ok,t111248_ok,t111249_ok]
  decide +kernel
def t71472 : CertTree := (.conflictDup 5 7 8 10)
theorem t71472_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,9,0,8,6] [] [] t71472 = true := by
  decide +kernel
def t71471 : CertTree := (.conflictDup 0 3 4 6)
theorem t71471_ok : checkTreeNode 11 72 10 [1,2,9,4,7,5,0,0,8,6] [] [] t71471 = true := by
  decide +kernel
def t71470 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t71470_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,0,0,8,6] [9] [] t71470 = true := by
  decide +kernel
def t71469 : CertTree := (.branch false t111244 [(2,t111245),(6,t111246)])
theorem t71469_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,0,8,9,6] [] [] t71469 = true := by
  dsimp only [t71469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111244_ok,t111245_ok,t111246_ok]
  decide +kernel
def t71468 : CertTree := (.branch false t111241 [(2,t111242),(8,t111243)])
theorem t71468_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,9,8,0,6] [] [] t71468 = true := by
  dsimp only [t71468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111241_ok,t111242_ok,t111243_ok]
  decide +kernel
def t71467 : CertTree := (.conflictDup 0 3 4 6)
theorem t71467_ok : checkTreeNode 11 72 10 [1,2,9,4,7,5,0,8,0,6] [] [] t71467 = true := by
  decide +kernel
def t71466 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71466_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,0,8,0,6] [9] [] t71466 = true := by
  decide +kernel
def t71465 : CertTree := (.branch false t111238 [(2,t111239),(7,t111240)])
theorem t71465_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,8,0,9,6] [] [] t71465 = true := by
  dsimp only [t71465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111238_ok,t111239_ok,t111240_ok]
  decide +kernel
def t71464 : CertTree := (.branch false t111235 [(2,t111236),(8,t111237)])
theorem t71464_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,8,9,0,6] [] [] t71464 = true := by
  dsimp only [t71464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111235_ok,t111236_ok,t111237_ok]
  decide +kernel
def t71463 : CertTree := (.conflictDup 2 4 5 7)
theorem t71463_ok : checkTreeNode 11 72 10 [1,2,9,4,7,5,8,0,0,6] [] [] t71463 = true := by
  decide +kernel
def t71462 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t71462_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,8,0,0,6] [9] [] t71462 = true := by
  decide +kernel
def t71461 : CertTree := (.conflictDup 5 7 7 9)
theorem t71461_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,9,8,6,7] [] [] t71461 = true := by
  decide +kernel
def t71460 : CertTree := (.conflictDup 3 5 8 10)
theorem t71460_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,0,8,6,7] [] [] t71460 = true := by
  decide +kernel
def t71459 : CertTree := (.conflictDup 2 4 8 10)
theorem t71459_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,0,8,6,7] [] [] t71459 = true := by
  decide +kernel
def t71458 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71458_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,0,8,6,7] [9] [] t71458 = true := by
  decide +kernel
def t71457 : CertTree := (.conflictDup 5 7 8 10)
theorem t71457_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,9,7,6,8] [] [] t71457 = true := by
  decide +kernel
def t71456 : CertTree := (.conflictDup 4 6 8 10)
theorem t71456_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,0,7,6,8] [] [] t71456 = true := by
  decide +kernel
def t71455 : CertTree := (.conflictDup 2 4 7 9)
theorem t71455_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,0,7,6,8] [] [] t71455 = true := by
  decide +kernel
def t71454 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71454_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,0,7,6,8] [9] [] t71454 = true := by
  decide +kernel
def t71453 : CertTree := (.branch false t111232 [(2,t111233),(4,t111234)])
theorem t71453_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,7,9,6,8] [] [] t71453 = true := by
  dsimp only [t71453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111232_ok,t111233_ok,t111234_ok]
  decide +kernel
def t71452 : CertTree := (.conflictDup 4 6 8 10)
theorem t71452_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,7,0,6,8] [] [] t71452 = true := by
  decide +kernel
def t71451 : CertTree := (.conflictDup 0 3 5 7)
theorem t71451_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,7,0,6,8] [] [] t71451 = true := by
  decide +kernel
def t71450 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71450_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,7,0,6,8] [9] [] t71450 = true := by
  decide +kernel
def t71449 : CertTree := (.branch false t111229 [(2,t111230),(6,t111231)])
theorem t71449_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,0,9,6,8] [] [] t71449 = true := by
  dsimp only [t71449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111229_ok,t111230_ok,t111231_ok]
  decide +kernel
def t71448 : CertTree := (.conflictDup 5 7 8 10)
theorem t71448_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,9,0,6,8] [] [] t71448 = true := by
  decide +kernel
def t71447 : CertTree := (.conflictDup 0 3 4 6)
theorem t71447_ok : checkTreeNode 11 72 10 [1,2,9,4,7,5,0,0,6,8] [] [] t71447 = true := by
  decide +kernel
def t71446 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t71446_ok : checkTreeNode 11 72 10 [1,2,0,4,7,5,0,0,6,8] [9] [] t71446 = true := by
  decide +kernel
def t71445 : CertTree := (.conflictDup 6 8 8 10)
theorem t71445_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,9,6,8,7] [] [] t71445 = true := by
  decide +kernel
def t71444 : CertTree := (.conflictDup 4 6 7 9)
theorem t71444_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,0,6,8,7] [] [] t71444 = true := by
  decide +kernel
def t71443 : CertTree := (.conflictDup 1 4 8 10)
theorem t71443_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,0,6,8,7] [] [] t71443 = true := by
  decide +kernel
def t71442 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71442_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,0,6,8,7] [9] [] t71442 = true := by
  decide +kernel
def t71441 : CertTree := (.branch false t111226 [(2,t111227),(4,t111228)])
theorem t71441_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,8,6,9,7] [] [] t71441 = true := by
  dsimp only [t71441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111226_ok,t111227_ok,t111228_ok]
  decide +kernel
def t71440 : CertTree := (.conflictDup 4 6 6 8)
theorem t71440_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,8,6,0,7] [] [] t71440 = true := by
  decide +kernel
def t71439 : CertTree := (.conflictDup 2 4 5 7)
theorem t71439_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,8,6,0,7] [] [] t71439 = true := by
  decide +kernel
def t71438 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71438_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,8,6,0,7] [9] [] t71438 = true := by
  decide +kernel
def t71437 : CertTree := (.branch false t111223 [(2,t111224),(6,t111225)])
theorem t71437_ok : checkTreeNode 11 72 10 [1,2,0,4,8,5,0,6,9,7] [] [] t71437 = true := by
  dsimp only [t71437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111223_ok,t111224_ok,t111225_ok]
  decide +kernel
def t71436 : CertTree := (.dual 12 [(1,p 0x15292814938a4984a4a34618830c2)] [])
theorem t71436_ok : checkTreeNode 11 72 10 [1,2,0,4,8,5,9,6,0,7] [] [] t71436 = true := by
  decide +kernel
def t71435 : CertTree := (.conflictDup 2 4 4 6)
theorem t71435_ok : checkTreeNode 11 72 10 [1,2,9,4,8,5,0,6,0,7] [] [] t71435 = true := by
  decide +kernel
def t71434 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t71434_ok : checkTreeNode 11 72 10 [1,2,0,4,8,5,0,6,0,7] [9] [] t71434 = true := by
  decide +kernel
def t71433 : CertTree := (.conflictDup 6 8 8 10)
theorem t71433_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,9,6,7,8] [] [] t71433 = true := by
  decide +kernel
def t71432 : CertTree := (.conflictDup 3 5 7 9)
theorem t71432_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,0,6,7,8] [] [] t71432 = true := by
  decide +kernel
def t71431 : CertTree := (.conflictDup 1 4 8 10)
theorem t71431_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,0,6,7,8] [] [] t71431 = true := by
  decide +kernel
def t71430 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t71430_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,0,6,7,8] [9] [] t71430 = true := by
  decide +kernel
def t71429 : CertTree := (.conflictDup 6 8 8 10)
theorem t71429_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,6,9,8,7] [] [] t71429 = true := by
  decide +kernel
def t71428 : CertTree := (.branch false t111220 [(2,t111221),(7,t111222)])
theorem t71428_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,6,0,8,7] [] [] t71428 = true := by
  dsimp only [t71428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111220_ok,t111221_ok,t111222_ok]
  decide +kernel
def t71427 : CertTree := (.conflictDup 1 4 8 10)
theorem t71427_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,6,0,8,7] [] [] t71427 = true := by
  decide +kernel
def t71426 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71426_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,6,0,8,7] [9] [] t71426 = true := by
  decide +kernel
def t71425 : CertTree := (.branch false t111217 [(2,t111218),(4,t111219)])
theorem t71425_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,6,8,9,7] [] [] t71425 = true := by
  dsimp only [t71425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111217_ok,t111218_ok,t111219_ok]
  decide +kernel
def t71424 : CertTree := (.conflictDup 4 6 6 8)
theorem t71424_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,6,8,0,7] [] [] t71424 = true := by
  decide +kernel
def t71423 : CertTree := (.conflictDup 1 3 5 7)
theorem t71423_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,6,8,0,7] [] [] t71423 = true := by
  decide +kernel
def t71422 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t71422_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,6,8,0,7] [9] [] t71422 = true := by
  decide +kernel
def t71421 : CertTree := (.conflictDup 6 8 8 10)
theorem t71421_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,6,9,7,8] [] [] t71421 = true := by
  decide +kernel
def t71420 : CertTree := (.branch false t111214 [(2,t111215),(7,t111216)])
theorem t71420_ok : checkTreeNode 11 72 10 [1,2,0,4,9,5,6,0,7,8] [] [] t71420 = true := by
  dsimp only [t71420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t111214_ok,t111215_ok,t111216_ok]
  decide +kernel
def t71419 : CertTree := (.conflictDup 1 4 8 10)
theorem t71419_ok : checkTreeNode 11 72 10 [1,2,9,4,0,5,6,0,7,8] [] [] t71419 = true := by
  decide +kernel
def t71418 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t71418_ok : checkTreeNode 11 72 10 [1,2,0,4,0,5,6,0,7,8] [9] [] t71418 = true := by
  decide +kernel
def t39473 : CertTree := (.branch false t71494 [(2,t71495),(4,t71496),(6,t71497)])
theorem t39473_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,8,7,6] [] [] t39473 = true := by
  dsimp only [t39473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71494_ok,t71495_ok,t71496_ok,t71497_ok]
  decide +kernel
def t39472 : CertTree := (.conflictDup 5 7 8 10)
theorem t39472_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,8,0,7,6] [] [] t39472 = true := by
  decide +kernel
def t39471 : CertTree := (.conflictDup 4 6 8 10)
theorem t39471_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,0,0,7,6] [] [] t39471 = true := by
  decide +kernel
def t39470 : CertTree := (.dual 2 [(1,p 0x4cf1ce6162948)] [])
theorem t39470_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,0,0,7,6] [] [] t39470 = true := by
  decide +kernel
def t39469 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t39469_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,0,7,6] [8] [] t39469 = true := by
  decide +kernel
def t39468 : CertTree := (.branch false t71490 [(2,t71491),(4,t71492),(6,t71493)])
theorem t39468_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,7,8,6] [] [] t39468 = true := by
  dsimp only [t39468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71490_ok,t71491_ok,t71492_ok,t71493_ok]
  decide +kernel
def t39467 : CertTree := (.branch false t71486 [(2,t71487),(4,t71488),(8,t71489)])
theorem t39467_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,8,7,0,6] [] [] t39467 = true := by
  dsimp only [t39467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71486_ok,t71487_ok,t71488_ok,t71489_ok]
  decide +kernel
def t39466 : CertTree := (.branch false t71482 [(2,t71483),(6,t71484),(8,t71485)])
theorem t39466_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,0,7,0,6] [] [] t39466 = true := by
  dsimp only [t39466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71482_ok,t71483_ok,t71484_ok,t71485_ok]
  decide +kernel
def t39465 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t39465_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,0,7,0,6] [] [] t39465 = true := by
  decide +kernel
def t39464 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t39464_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,7,0,6] [8] [] t39464 = true := by
  decide +kernel
def t39463 : CertTree := (.branch false t71478 [(2,t71479),(4,t71480),(7,t71481)])
theorem t39463_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,7,0,8,6] [] [] t39463 = true := by
  dsimp only [t39463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71478_ok,t71479_ok,t71480_ok,t71481_ok]
  decide +kernel
def t39462 : CertTree := (.branch false t71474 [(2,t71475),(4,t71476),(8,t71477)])
theorem t39462_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,7,8,0,6] [] [] t39462 = true := by
  dsimp only [t39462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71474_ok,t71475_ok,t71476_ok,t71477_ok]
  decide +kernel
def t39461 : CertTree := (.conflictDup 3 5 5 7)
theorem t39461_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,7,0,0,6] [] [] t39461 = true := by
  decide +kernel
def t39460 : CertTree := (.conflictDup 2 4 5 7)
theorem t39460_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,7,0,0,6] [] [] t39460 = true := by
  decide +kernel
def t39459 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t39459_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,7,0,0,6] [8] [] t39459 = true := by
  decide +kernel
def t39458 : CertTree := (.branch false t71470 [(2,t71471),(6,t71472),(7,t71473)])
theorem t39458_ok : checkTreeNode 11 72 9 [1,2,0,4,7,5,0,0,8,6] [] [] t39458 = true := by
  dsimp only [t39458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71470_ok,t71471_ok,t71472_ok,t71473_ok]
  decide +kernel
def t39457 : CertTree := (.branch false t71466 [(2,t71467),(6,t71468),(8,t71469)])
theorem t39457_ok : checkTreeNode 11 72 9 [1,2,0,4,7,5,0,8,0,6] [] [] t39457 = true := by
  dsimp only [t39457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71466_ok,t71467_ok,t71468_ok,t71469_ok]
  decide +kernel
def t39456 : CertTree := (.branch false t71462 [(2,t71463),(7,t71464),(8,t71465)])
theorem t39456_ok : checkTreeNode 11 72 9 [1,2,0,4,7,5,8,0,0,6] [] [] t39456 = true := by
  dsimp only [t39456, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71462_ok,t71463_ok,t71464_ok,t71465_ok]
  decide +kernel
def t39455 : CertTree := (.conflictDup 2 4 4 6)
theorem t39455_ok : checkTreeNode 11 72 9 [1,2,8,4,7,5,0,0,0,6] [] [] t39455 = true := by
  decide +kernel
def t39454 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t39454_ok : checkTreeNode 11 72 9 [1,2,0,4,7,5,0,0,0,6] [8] [] t39454 = true := by
  decide +kernel
def t39453 : CertTree := (.branch false t71458 [(2,t71459),(4,t71460),(6,t71461)])
theorem t39453_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,8,6,7] [] [] t39453 = true := by
  dsimp only [t39453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71458_ok,t71459_ok,t71460_ok,t71461_ok]
  decide +kernel
def t39452 : CertTree := (.conflictDup 5 7 8 10)
theorem t39452_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,8,0,6,7] [] [] t39452 = true := by
  decide +kernel
def t39451 : CertTree := (.conflictDup 4 6 8 10)
theorem t39451_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,0,0,6,7] [] [] t39451 = true := by
  decide +kernel
def t39450 : CertTree := (.dual 2 [(1,p 0x4cf1ce6162948)] [])
theorem t39450_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,0,0,6,7] [] [] t39450 = true := by
  decide +kernel
def t39449 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t39449_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,0,6,7] [8] [] t39449 = true := by
  decide +kernel
def t39448 : CertTree := (.branch false t71454 [(2,t71455),(4,t71456),(6,t71457)])
theorem t39448_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,7,6,8] [] [] t39448 = true := by
  dsimp only [t39448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71454_ok,t71455_ok,t71456_ok,t71457_ok]
  decide +kernel
def t39447 : CertTree := (.conflictDup 5 7 7 9)
theorem t39447_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,8,7,6,0] [] [] t39447 = true := by
  decide +kernel
def t39446 : CertTree := (.conflictDup 4 6 7 9)
theorem t39446_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,0,7,6,0] [] [] t39446 = true := by
  decide +kernel
def t39445 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t39445_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,0,7,6,0] [] [] t39445 = true := by
  decide +kernel
def t39444 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t39444_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,7,6,0] [8] [] t39444 = true := by
  decide +kernel
def t39443 : CertTree := (.branch false t71450 [(2,t71451),(4,t71452),(7,t71453)])
theorem t39443_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,7,0,6,8] [] [] t39443 = true := by
  dsimp only [t39443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71450_ok,t71451_ok,t71452_ok,t71453_ok]
  decide +kernel
def t39442 : CertTree := (.dual 6 [(1,p 0x2a529229481e394824418820c2)] [])
theorem t39442_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,7,8,6,0] [] [] t39442 = true := by
  decide +kernel
def t39441 : CertTree := (.conflictDup 3 5 5 7)
theorem t39441_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,7,0,6,0] [] [] t39441 = true := by
  decide +kernel
def t39440 : CertTree := (.conflictDup 2 4 5 7)
theorem t39440_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,7,0,6,0] [] [] t39440 = true := by
  decide +kernel
def t39439 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t39439_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,7,0,6,0] [8] [] t39439 = true := by
  decide +kernel
def t39438 : CertTree := (.branch false t71446 [(2,t71447),(6,t71448),(7,t71449)])
theorem t39438_ok : checkTreeNode 11 72 9 [1,2,0,4,7,5,0,0,6,8] [] [] t39438 = true := by
  dsimp only [t39438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71446_ok,t71447_ok,t71448_ok,t71449_ok]
  decide +kernel
def t39437 : CertTree := (.dual 9997 [(278,p 0xa94a48a520a94730939449c834618830c2),(555,p 0xa94a48a520a92730839441c834618830c2)] [])
theorem t39437_ok : checkTreeNode 11 72 9 [1,2,0,4,7,5,0,8,6,0] [] [] t39437 = true := by
  decide +kernel
def t39436 : CertTree := (.dual 51 [(1,p 0xa94a49529071483094144a083c718838c2),(2,p 0xa94a49529071483094144a0834618830c2),(1,p 0xa94a4952907148309414420834618830c2)] [])
theorem t39436_ok : checkTreeNode 11 72 9 [1,2,0,4,7,5,8,0,6,0] [] [] t39436 = true := by
  decide +kernel
def t39435 : CertTree := (.conflictDup 2 4 4 6)
theorem t39435_ok : checkTreeNode 11 72 9 [1,2,8,4,7,5,0,0,6,0] [] [] t39435 = true := by
  decide +kernel
def t39434 : CertTree := (.dual 30 [(1,p 0x1529492aa94730839439c834518828c2),(2,p 0xa94a49554839839ca2c418820c2),(2,p 0x54a524a9e39cc1c318818c2),(1,p 0x54a52439ce),(9,p 0x5294)] [])
theorem t39434_ok : checkTreeNode 11 72 9 [1,2,0,4,7,5,0,0,6,0] [8] [] t39434 = true := by
  decide +kernel
def t39433 : CertTree := (.branch false t71442 [(2,t71443),(4,t71444),(6,t71445)])
theorem t39433_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,6,8,7] [] [] t39433 = true := by
  dsimp only [t39433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71442_ok,t71443_ok,t71444_ok,t71445_ok]
  decide +kernel
def t39432 : CertTree := (.branch false t71438 [(2,t71439),(4,t71440),(8,t71441)])
theorem t39432_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,8,6,0,7] [] [] t39432 = true := by
  dsimp only [t39432, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71438_ok,t71439_ok,t71440_ok,t71441_ok]
  decide +kernel
def t39431 : CertTree := (.branch false t71434 [(2,t71435),(6,t71436),(8,t71437)])
theorem t39431_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,0,6,0,7] [] [] t39431 = true := by
  dsimp only [t39431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71434_ok,t71435_ok,t71436_ok,t71437_ok]
  decide +kernel
def t39430 : CertTree := (.dual 8 [(1,p 0x1529282241cc3462903146),(1,p 0xa94941120e6162948)] [])
theorem t39430_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,0,6,0,7] [] [] t39430 = true := by
  decide +kernel
def t39429 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t39429_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,6,0,7] [8] [] t39429 = true := by
  decide +kernel
def t39428 : CertTree := (.branch false t71430 [(2,t71431),(4,t71432),(6,t71433)])
theorem t39428_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,6,7,8] [] [] t39428 = true := by
  dsimp only [t39428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71430_ok,t71431_ok,t71432_ok,t71433_ok]
  decide +kernel
def t39427 : CertTree := (.conflictDup 5 7 7 9)
theorem t39427_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,8,6,7,0] [] [] t39427 = true := by
  decide +kernel
def t39426 : CertTree := (.conflictDup 4 6 7 9)
theorem t39426_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,0,6,7,0] [] [] t39426 = true := by
  decide +kernel
def t39425 : CertTree := (.dual 30 [(1,p 0xa94a48a520a9473111ca40c51852882942),(2,p 0x2a529229482a41cc3c62902946),(2,p 0x15294914a40f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t39425_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,0,6,7,0] [] [] t39425 = true := by
  decide +kernel
def t39424 : CertTree := (.dual 30 [(1,p 0x15294914a41528e622394834518828c2),(2,p 0x15294914a41520e61e31482c418820c2),(2,p 0x15294914a40f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t39424_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,0,6,7,0] [8] [] t39424 = true := by
  decide +kernel
def t39423 : CertTree := (.branch false t71426 [(2,t71427),(4,t71428),(7,t71429)])
theorem t39423_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,6,0,8,7] [] [] t39423 = true := by
  dsimp only [t39423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71426_ok,t71427_ok,t71428_ok,t71429_ok]
  decide +kernel
def t39422 : CertTree := (.branch false t71422 [(2,t71423),(4,t71424),(8,t71425)])
theorem t39422_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,6,8,0,7] [] [] t39422 = true := by
  dsimp only [t39422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71422_ok,t71423_ok,t71424_ok,t71425_ok]
  decide +kernel
def t39421 : CertTree := (.dual 12 [(1,p 0x5552907148309414420834618830c2)] [])
theorem t39421_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,6,0,0,7] [] [] t39421 = true := by
  decide +kernel
def t39420 : CertTree := (.conflictDup 0 3 5 7)
theorem t39420_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,6,0,0,7] [] [] t39420 = true := by
  decide +kernel
def t39419 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t39419_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,6,0,0,7] [8] [] t39419 = true := by
  decide +kernel
def t39418 : CertTree := (.branch false t71418 [(2,t71419),(4,t71420),(7,t71421)])
theorem t39418_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,6,0,7,8] [] [] t39418 = true := by
  dsimp only [t39418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t71418_ok,t71419_ok,t71420_ok,t71421_ok]
  decide +kernel
def t39417 : CertTree := (.dual 9999 [(667,p 0x54a524529029471e39482c518820c2),(666,p 0x54a524529029471e39482c418820c2),(4667,p 0x5294)] [])
theorem t39417_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,6,8,7,0] [] [] t39417 = true := by
  decide +kernel
def t39416 : CertTree := (.dual 10 [(1,p 0x54a524a94838a418420a34518828c2)] [])
theorem t39416_ok : checkTreeNode 11 72 9 [1,2,0,4,8,5,6,0,7,0] [] [] t39416 = true := by
  decide +kernel
def t39415 : CertTree := (.conflictDup 0 3 5 7)
theorem t39415_ok : checkTreeNode 11 72 9 [1,2,8,4,0,5,6,0,7,0] [] [] t39415 = true := by
  decide +kernel
def t39414 : CertTree := (.dual 30 [(1,p 0x1529492a520e290622394834518828c2),(2,p 0x1529492a520e21061e31482c418820c2),(2,p 0x2a529229081a29481c318818c2),(1,p 0x54a524294a),(9,p 0x5294)] [])
theorem t39414_ok : checkTreeNode 11 72 9 [1,2,0,4,0,5,6,0,7,0] [8] [] t39414 = true := by
  decide +kernel
def t39413 : CertTree := (.conflictDup 3 6 8 10)
theorem t39413_ok : checkTreeNode 11 72 9 [1,2,0,4,6,5,0,0,8,7] [] [] t39413 = true := by
  decide +kernel
def t39412 : CertTree := (.dual 9998 [(833,p 0x54a4a0a92730839441c834618830c2),(834,p 0x94a439ce),(3333,p 0x4a52)] [])
theorem t39412_ok : checkTreeNode 11 72 9 [1,2,0,4,6,5,0,8,0,7] [] [] t39412 = true := by
  decide +kernel
def t39411 : CertTree := (.dual 9998 [(833,p 0x5552907128308414420834618830c2),(1667,p 0x264210),(2500,p 0x4a52)] [])
theorem t39411_ok : checkTreeNode 11 72 9 [1,2,0,4,6,5,8,0,0,7] [] [] t39411 = true := by
  decide +kernel
def t39410 : CertTree := (.conflictDup 0 3 4 6)
theorem t39410_ok : checkTreeNode 11 72 9 [1,2,8,4,6,5,0,0,0,7] [] [] t39410 = true := by
  decide +kernel
def t39409 : CertTree := (.dual 30 [(1,p 0xaaaa94730839439c834518828c2),(2,p 0x55554839839ca2c418820c2),(2,p 0x2aa9e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t39409_ok : checkTreeNode 11 72 9 [1,2,0,4,6,5,0,0,0,7] [8] [] t39409 = true := by
  decide +kernel
def t19043 : CertTree := (.branch false t39469 [(2,t39470),(4,t39471),(6,t39472),(7,t39473)])
theorem t19043_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,0,0,7,6] [] [] t19043 = true := by
  dsimp only [t19043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39469_ok,t39470_ok,t39471_ok,t39472_ok,t39473_ok]
  decide +kernel
def t19042 : CertTree := (.branch false t39464 [(2,t39465),(4,t39466),(6,t39467),(8,t39468)])
theorem t19042_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,0,7,0,6] [] [] t19042 = true := by
  dsimp only [t19042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39464_ok,t39465_ok,t39466_ok,t39467_ok,t39468_ok]
  decide +kernel
def t19041 : CertTree := (.branch false t39459 [(2,t39460),(4,t39461),(7,t39462),(8,t39463)])
theorem t19041_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,7,0,0,6] [] [] t19041 = true := by
  dsimp only [t19041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39459_ok,t39460_ok,t39461_ok,t39462_ok,t39463_ok]
  decide +kernel
def t19040 : CertTree := (.branch false t39454 [(2,t39455),(6,t39456),(7,t39457),(8,t39458)])
theorem t19040_ok : checkTreeNode 11 72 8 [1,2,0,4,7,5,0,0,0,6] [] [] t19040 = true := by
  dsimp only [t19040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39454_ok,t39455_ok,t39456_ok,t39457_ok,t39458_ok]
  decide +kernel
def t19039 : CertTree := (.dual 10000 [(227,p 0x2aaa241cc3c72903146),(909,p 0x1555120e61a3148),(455,p 0x154d120e61a3148),(909,p 0x154cf1ce61a2948),(682,p 0x2a89e39cc)] [])
theorem t19039_ok : checkTreeNode 11 72 8 [1,2,7,4,0,5,0,0,0,6] [] [] t19039 = true := by
  decide +kernel
def t19038 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t19038_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,0,0,0,6] [7] [] t19038 = true := by
  decide +kernel
def t19037 : CertTree := (.branch false t39449 [(2,t39450),(4,t39451),(6,t39452),(7,t39453)])
theorem t19037_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,0,0,6,7] [] [] t19037 = true := by
  dsimp only [t19037, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39449_ok,t39450_ok,t39451_ok,t39452_ok,t39453_ok]
  decide +kernel
def t19036 : CertTree := (.branch false t39444 [(2,t39445),(4,t39446),(6,t39447),(9,t39448)])
theorem t19036_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,0,7,6,0] [] [] t19036 = true := by
  dsimp only [t19036, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39444_ok,t39445_ok,t39446_ok,t39447_ok,t39448_ok]
  decide +kernel
def t19035 : CertTree := (.branch false t39439 [(2,t39440),(4,t39441),(7,t39442),(9,t39443)])
theorem t19035_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,7,0,6,0] [] [] t19035 = true := by
  dsimp only [t19035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39439_ok,t39440_ok,t39441_ok,t39442_ok,t39443_ok]
  decide +kernel
def t19034 : CertTree := (.branch false t39434 [(2,t39435),(6,t39436),(7,t39437),(9,t39438)])
theorem t19034_ok : checkTreeNode 11 72 8 [1,2,0,4,7,5,0,0,6,0] [] [] t19034 = true := by
  dsimp only [t19034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39434_ok,t39435_ok,t39436_ok,t39437_ok,t39438_ok]
  decide +kernel
def t19033 : CertTree := (.dual 10000 [(385,p 0x1529492aa92730f1ca40e51852882942),(1153,p 0x54a524aa641cc3462902946),(385,p 0xa52839ce),(4615,p 0x5294)] [])
theorem t19033_ok : checkTreeNode 11 72 8 [1,2,7,4,0,5,0,0,6,0] [] [] t19033 = true := by
  decide +kernel
def t19032 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t19032_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,0,0,6,0] [7] [] t19032 = true := by
  decide +kernel
def t19031 : CertTree := (.branch false t39429 [(2,t39430),(4,t39431),(6,t39432),(8,t39433)])
theorem t19031_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,0,6,0,7] [] [] t19031 = true := by
  dsimp only [t19031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39429_ok,t39430_ok,t39431_ok,t39432_ok,t39433_ok]
  decide +kernel
def t19030 : CertTree := (.branch false t39424 [(2,t39425),(4,t39426),(6,t39427),(9,t39428)])
theorem t19030_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,0,6,7,0] [] [] t19030 = true := by
  dsimp only [t19030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39424_ok,t39425_ok,t39426_ok,t39427_ok,t39428_ok]
  decide +kernel
def t19029 : CertTree := (.dual 6 [(1,p 0x1554a4a04a4e25261e394824418820c2)] [])
theorem t19029_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,7,6,0,0] [] [] t19029 = true := by
  decide +kernel
def t19028 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839441c834618830c2),(4167,p 0x2a4a52)] [])
theorem t19028_ok : checkTreeNode 11 72 8 [1,2,0,4,7,5,0,6,0,0] [] [] t19028 = true := by
  decide +kernel
def t19027 : CertTree := (.dual 10000 [(263,p 0x1554a4a0a92730f1ca40e51852882942),(921,p 0x55529282a41cc3462903146),(132,p 0x55529282639cc3462903146),(263,p 0x55525282239cc2c52902946),(526,p 0x5494a439ce),(658,p 0x2a4a52),(3158,p 0x5294)] [])
theorem t19027_ok : checkTreeNode 11 72 8 [1,2,7,4,0,5,0,6,0,0] [] [] t19027 = true := by
  decide +kernel
def t19026 : CertTree := (.dual 30 [(1,p 0x2aa94941528e622394834518828c2),(2,p 0x2aa94941520e61e31482c418820c2),(2,p 0x2aa94940f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t19026_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,0,6,0,0] [7] [] t19026 = true := by
  decide +kernel
def t19025 : CertTree := (.branch false t39419 [(2,t39420),(4,t39421),(7,t39422),(8,t39423)])
theorem t19025_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,6,0,0,7] [] [] t19025 = true := by
  dsimp only [t19025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39419_ok,t39420_ok,t39421_ok,t39422_ok,t39423_ok]
  decide +kernel
def t19024 : CertTree := (.branch false t39414 [(2,t39415),(4,t39416),(7,t39417),(9,t39418)])
theorem t19024_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,6,0,7,0] [] [] t19024 = true := by
  dsimp only [t19024, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39414_ok,t39415_ok,t39416_ok,t39417_ok,t39418_ok]
  decide +kernel
def t19023 : CertTree := (.dual 6 [(1,p 0x1554a4a04a4e25261e394824418820c2)] [])
theorem t19023_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,6,7,0,0] [] [] t19023 = true := by
  decide +kernel
def t19022 : CertTree := (.conflictDup 3 5 5 7)
theorem t19022_ok : checkTreeNode 11 72 8 [1,2,0,4,7,5,6,0,0,0] [] [] t19022 = true := by
  decide +kernel
def t19021 : CertTree := (.conflictDup 2 4 5 7)
theorem t19021_ok : checkTreeNode 11 72 8 [1,2,7,4,0,5,6,0,0,0] [] [] t19021 = true := by
  decide +kernel
def t19020 : CertTree := (.dual 30 [(1,p 0x2aaaa520e290622394834518828c2),(2,p 0x2aaaa520e21061e31482c418820c2),(2,p 0x55529081a29481c318818c2),(1,p 0x54a4a4294a),(9,p 0x5294)] [])
theorem t19020_ok : checkTreeNode 11 72 8 [1,2,0,4,0,5,6,0,0,0] [7] [] t19020 = true := by
  decide +kernel
def t19019 : CertTree := (.branch false t39409 [(2,t39410),(6,t39411),(7,t39412),(8,t39413)])
theorem t19019_ok : checkTreeNode 11 72 8 [1,2,0,4,6,5,0,0,0,7] [] [] t19019 = true := by
  dsimp only [t19019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39409_ok,t39410_ok,t39411_ok,t39412_ok,t39413_ok]
  decide +kernel
def t19018 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730839441c834618830c2),(834,p 0x294a2239ce),(833,p 0xa5284210)] [])
theorem t19018_ok : checkTreeNode 11 72 8 [1,2,0,4,6,5,0,0,7,0] [] [] t19018 = true := by
  decide +kernel
def t19017 : CertTree := (.dual 9998 [(833,p 0x1554a4a0a92730839441c834618830c2),(4167,p 0x2a4a52)] [])
theorem t19017_ok : checkTreeNode 11 72 8 [1,2,0,4,6,5,0,7,0,0] [] [] t19017 = true := by
  decide +kernel
def t19016 : CertTree := (.dual 9999 [(588,p 0x15555290714830a41442083c718838c2),(392,p 0x2aaa2420e1c318818c2),(589,p 0x2a9a2420e),(392,p 0xaa64210),(4706,p 0x5294)] [])
theorem t19016_ok : checkTreeNode 11 72 8 [1,2,0,4,6,5,7,0,0,0] [] [] t19016 = true := by
  decide +kernel
def t19015 : CertTree := (.conflictDup 2 4 4 6)
theorem t19015_ok : checkTreeNode 11 72 8 [1,2,7,4,6,5,0,0,0,0] [] [] t19015 = true := by
  decide +kernel
def t19014 : CertTree := (.dual 30 [(1,p 0x2aaaaa94730839439c834518828c2),(2,p 0x1555554839839ca2c418820c2),(2,p 0xaaaa9e39cc1c318818c2),(1,p 0x54a4a439ce),(9,p 0x5294)] [])
theorem t19014_ok : checkTreeNode 11 72 8 [1,2,0,4,6,5,0,0,0,0] [7] [] t19014 = true := by
  decide +kernel
def t6932 : CertTree := (.branch false t19038 [(2,t19039),(4,t19040),(6,t19041),(7,t19042),(8,t19043)])
theorem t6932_ok : checkTreeNode 11 72 7 [1,2,0,4,0,5,0,0,0,6] [] [] t6932 = true := by
  dsimp only [t6932, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19038_ok,t19039_ok,t19040_ok,t19041_ok,t19042_ok,t19043_ok]
  decide +kernel
def t6931 : CertTree := (.branch false t19032 [(2,t19033),(4,t19034),(6,t19035),(7,t19036),(9,t19037)])
theorem t6931_ok : checkTreeNode 11 72 7 [1,2,0,4,0,5,0,0,6,0] [] [] t6931 = true := by
  dsimp only [t6931, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19032_ok,t19033_ok,t19034_ok,t19035_ok,t19036_ok,t19037_ok]
  decide +kernel
def t6930 : CertTree := (.branch false t19026 [(2,t19027),(4,t19028),(6,t19029),(8,t19030),(9,t19031)])
theorem t6930_ok : checkTreeNode 11 72 7 [1,2,0,4,0,5,0,6,0,0] [] [] t6930 = true := by
  dsimp only [t6930, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19026_ok,t19027_ok,t19028_ok,t19029_ok,t19030_ok,t19031_ok]
  decide +kernel
def t6929 : CertTree := (.branch false t19020 [(2,t19021),(4,t19022),(7,t19023),(8,t19024),(9,t19025)])
theorem t6929_ok : checkTreeNode 11 72 7 [1,2,0,4,0,5,6,0,0,0] [] [] t6929 = true := by
  dsimp only [t6929, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19020_ok,t19021_ok,t19022_ok,t19023_ok,t19024_ok,t19025_ok]
  decide +kernel
def t6928 : CertTree := (.branch false t19014 [(2,t19015),(6,t19016),(7,t19017),(8,t19018),(9,t19019)])
theorem t6928_ok : checkTreeNode 11 72 7 [1,2,0,4,6,5,0,0,0,0] [] [] t6928 = true := by
  dsimp only [t6928, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19014_ok,t19015_ok,t19016_ok,t19017_ok,t19018_ok,t19019_ok]
  decide +kernel
def t6927 : CertTree := (.dual 16 [(1,p 0x155554c939878c520628c3144),(1,p 0x15555448398394a),(1,p 0x155553c7398314a),(1,p 0x155513c7398314a),(5,p 0x5294)] [])
theorem t6927_ok : checkTreeNode 11 72 7 [1,2,6,4,0,5,0,0,0,0] [] [] t6927 = true := by
  decide +kernel
def t6926 : CertTree := (.dual 30 [(1,p 0x55555528e622394834518828c2),(2,p 0x55555520e61e31482c418820c2),(2,p 0x55554f1ce61a29481c318818c2),(1,p 0xa94948739c294a),(9,p 0x5294)] [])
theorem t6926_ok : checkTreeNode 11 72 7 [1,2,0,4,0,5,0,0,0,0] [6] [] t6926 = true := by
  decide +kernel
def t1978 : CertTree := (.branch false t6926 [(2,t6927),(4,t6928),(6,t6929),(7,t6930),(8,t6931),(9,t6932)])
theorem t1978_ok : checkTreeNode 11 72 6 [1,2,0,4,0,5,0,0,0,0] [] [] t1978 = true := by
  dsimp only [t1978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6926_ok,t6927_ok,t6928_ok,t6929_ok,t6930_ok,t6931_ok,t6932_ok]
  decide +kernel
end Pure11L72
