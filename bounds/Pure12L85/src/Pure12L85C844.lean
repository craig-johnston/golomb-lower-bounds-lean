import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211057 : CertTree := (.conflictDup 1 4 8 11)
theorem t211057_ok : checkTreeNode 12 85 18 [1,4,10,11,13,7,9,3,17,6,2] [] [] t211057 = true := by
  decide +kernel
def t211056 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t211056_ok : checkTreeNode 12 85 18 [1,4,10,11,13,7,9,3,0,6,2] [17] [] t211056 = true := by
  decide +kernel
def t211055 : CertTree := (.conflictDup 3 5 7 11)
theorem t211055_ok : checkTreeNode 12 85 18 [1,4,10,17,7,11,9,3,13,6,2] [] [] t211055 = true := by
  decide +kernel
def t211054 : CertTree := (.dual 48 [(2,p 0x78c41852082902),(1,p 0x68a41842082102),(2,p 0x68841842082102),(3,p 0x2908),(1,p 0x2108)] [])
theorem t211054_ok : checkTreeNode 12 85 18 [1,4,10,0,7,11,9,3,13,6,2] [17] [] t211054 = true := by
  decide +kernel
def t210687 : CertTree := (.branch false t211056 [(8,t211057)])
theorem t210687_ok : checkTreeNode 12 85 17 [1,4,10,11,13,7,9,3,0,6,2] [] [] t210687 = true := by
  dsimp only [t210687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211056_ok,t211057_ok]
  decide +kernel
def t210686 : CertTree := (.conflictDup 1 4 8 11)
theorem t210686_ok : checkTreeNode 12 85 17 [1,4,9,11,10,7,12,3,16,6,2] [] [] t210686 = true := by
  decide +kernel
def t210685 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c),(1,p 0x5cb4a04a4e),(2,p 0x2e5a50),(3,p 0x5a52)] [])
theorem t210685_ok : checkTreeNode 12 85 17 [1,4,9,11,10,7,12,3,0,6,2] [16] [] t210685 = true := by
  decide +kernel
def t210684 : CertTree := (.branch false t211054 [(3,t211055)])
theorem t210684_ok : checkTreeNode 12 85 17 [1,4,10,0,7,11,9,3,13,6,2] [] [] t210684 = true := by
  dsimp only [t210684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211054_ok,t211055_ok]
  decide +kernel
def t209614 : CertTree := (.advance 5 7 t210687)
theorem t209614_ok : checkTreeNode 12 85 16 [1,4,10,11,13,7,9,3,0,6,2] [] [] t209614 = true := by
  dsimp only [t209614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210687_ok]
  decide +kernel
def t209613 : CertTree := (.branch false t210685 [(8,t210686)])
theorem t209613_ok : checkTreeNode 12 85 16 [1,4,9,11,10,7,12,3,0,6,2] [] [] t209613 = true := by
  dsimp only [t209613, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210685_ok,t210686_ok]
  decide +kernel
def t209612 : CertTree := (.advance 7 9 t210684)
theorem t209612_ok : checkTreeNode 12 85 16 [1,4,10,0,7,11,9,3,13,6,2] [] [] t209612 = true := by
  dsimp only [t209612, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210684_ok]
  decide +kernel
def t205990 : CertTree := (.advance 0 3 t209614)
theorem t205990_ok : checkTreeNode 12 85 15 [1,4,10,11,13,7,9,3,0,6,2] [] [] t205990 = true := by
  dsimp only [t205990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209614_ok]
  decide +kernel
def t205989 : CertTree := (.advance 6 8 t209613)
theorem t205989_ok : checkTreeNode 12 85 15 [1,4,9,11,10,7,12,3,0,6,2] [] [] t205989 = true := by
  dsimp only [t205989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209613_ok]
  decide +kernel
def t205988 : CertTree := (.conflictDup 0 3 8 10)
theorem t205988_ok : checkTreeNode 12 85 15 [1,4,14,10,7,11,9,3,13,6,2] [] [] t205988 = true := by
  decide +kernel
def t205987 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t205987_ok : checkTreeNode 12 85 15 [1,4,0,10,7,11,9,3,13,6,2] [14] [] t205987 = true := by
  decide +kernel
def t205986 : CertTree := (.advance 0 3 t209612)
theorem t205986_ok : checkTreeNode 12 85 15 [1,4,10,0,7,11,9,3,13,6,2] [] [] t205986 = true := by
  dsimp only [t205986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209612_ok]
  decide +kernel
def t196269 : CertTree := (.conflictDup 5 8 8 10)
theorem t196269_ok : checkTreeNode 12 85 14 [1,4,0,12,11,9,7,3,13,6,2] [] [] t196269 = true := by
  decide +kernel
def t196268 : CertTree := (.conflictDup 0 4 4 8)
theorem t196268_ok : checkTreeNode 12 85 14 [1,4,13,12,11,9,7,3,0,6,2] [] [] t196268 = true := by
  decide +kernel
def t196267 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196267_ok : checkTreeNode 12 85 14 [1,4,0,12,11,9,7,3,0,6,2] [13] [] t196267 = true := by
  decide +kernel
def t196266 : CertTree := (.conflictDup 4 6 8 11)
theorem t196266_ok : checkTreeNode 12 85 14 [1,4,0,11,12,9,7,3,13,6,2] [] [] t196266 = true := by
  decide +kernel
def t196265 : CertTree := (.conflictDup 1 4 4 7)
theorem t196265_ok : checkTreeNode 12 85 14 [1,4,13,11,12,9,7,3,0,6,2] [] [] t196265 = true := by
  decide +kernel
def t196264 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196264_ok : checkTreeNode 12 85 14 [1,4,0,11,12,9,7,3,0,6,2] [13] [] t196264 = true := by
  decide +kernel
def t196263 : CertTree := (.conflictDup 5 8 8 11)
theorem t196263_ok : checkTreeNode 12 85 14 [1,4,12,0,9,11,7,3,13,6,2] [] [] t196263 = true := by
  decide +kernel
def t196262 : CertTree := (.conflictDup 0 4 4 8)
theorem t196262_ok : checkTreeNode 12 85 14 [1,4,12,13,9,11,7,3,0,6,2] [] [] t196262 = true := by
  decide +kernel
def t196261 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196261_ok : checkTreeNode 12 85 14 [1,4,12,0,9,11,7,3,0,6,2] [13] [] t196261 = true := by
  decide +kernel
def t196260 : CertTree := (.conflictDup 4 6 8 11)
theorem t196260_ok : checkTreeNode 12 85 14 [1,4,0,11,9,12,7,3,13,6,2] [] [] t196260 = true := by
  decide +kernel
def t196259 : CertTree := (.conflictDup 1 4 4 7)
theorem t196259_ok : checkTreeNode 12 85 14 [1,4,13,11,9,12,7,3,0,6,2] [] [] t196259 = true := by
  decide +kernel
def t196258 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196258_ok : checkTreeNode 12 85 14 [1,4,0,11,9,12,7,3,0,6,2] [13] [] t196258 = true := by
  decide +kernel
def t196257 : CertTree := (.conflictDup 1 3 7 9)
theorem t196257_ok : checkTreeNode 12 85 14 [1,4,12,11,9,0,7,3,13,6,2] [] [] t196257 = true := by
  decide +kernel
def t196256 : CertTree := (.conflictDup 2 4 5 8)
theorem t196256_ok : checkTreeNode 12 85 14 [1,4,12,11,9,13,7,3,0,6,2] [] [] t196256 = true := by
  decide +kernel
def t196255 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196255_ok : checkTreeNode 12 85 14 [1,4,12,11,9,0,7,3,0,6,2] [13] [] t196255 = true := by
  decide +kernel
def t196254 : CertTree := (.conflictDup 4 6 8 11)
theorem t196254_ok : checkTreeNode 12 85 14 [1,4,11,0,9,12,7,3,13,6,2] [] [] t196254 = true := by
  decide +kernel
def t196253 : CertTree := (.conflictDup 3 5 5 8)
theorem t196253_ok : checkTreeNode 12 85 14 [1,4,11,13,9,12,7,3,0,6,2] [] [] t196253 = true := by
  decide +kernel
def t196252 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196252_ok : checkTreeNode 12 85 14 [1,4,11,0,9,12,7,3,0,6,2] [13] [] t196252 = true := by
  decide +kernel
def t196251 : CertTree := (.conflictDup 3 5 8 11)
theorem t196251_ok : checkTreeNode 12 85 14 [1,4,11,12,9,0,7,3,13,6,2] [] [] t196251 = true := by
  decide +kernel
def t196250 : CertTree := (.conflictDup 2 4 5 8)
theorem t196250_ok : checkTreeNode 12 85 14 [1,4,11,12,9,13,7,3,0,6,2] [] [] t196250 = true := by
  decide +kernel
def t196249 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196249_ok : checkTreeNode 12 85 14 [1,4,11,12,9,0,7,3,0,6,2] [13] [] t196249 = true := by
  decide +kernel
def t196248 : CertTree := (.conflictDup 5 7 8 10)
theorem t196248_ok : checkTreeNode 12 85 14 [1,4,0,9,11,12,7,3,13,6,2] [] [] t196248 = true := by
  decide +kernel
def t196247 : CertTree := (.conflictDup 2 4 5 8)
theorem t196247_ok : checkTreeNode 12 85 14 [1,4,13,9,11,12,7,3,0,6,2] [] [] t196247 = true := by
  decide +kernel
def t196246 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196246_ok : checkTreeNode 12 85 14 [1,4,0,9,11,12,7,3,0,6,2] [13] [] t196246 = true := by
  decide +kernel
def t196245 : CertTree := (.conflictDup 2 4 8 11)
theorem t196245_ok : checkTreeNode 12 85 14 [1,4,12,9,11,0,7,3,13,6,2] [] [] t196245 = true := by
  decide +kernel
def t196244 : CertTree := (.conflictDup 3 5 5 7)
theorem t196244_ok : checkTreeNode 12 85 14 [1,4,12,9,11,13,7,3,0,6,2] [] [] t196244 = true := by
  decide +kernel
def t196243 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196243_ok : checkTreeNode 12 85 14 [1,4,12,9,11,0,7,3,0,6,2] [13] [] t196243 = true := by
  decide +kernel
def t196242 : CertTree := (.conflictDup 5 7 8 10)
theorem t196242_ok : checkTreeNode 12 85 14 [1,4,11,9,0,12,7,3,13,6,2] [] [] t196242 = true := by
  decide +kernel
def t196241 : CertTree := (.conflictDup 3 5 5 8)
theorem t196241_ok : checkTreeNode 12 85 14 [1,4,11,9,13,12,7,3,0,6,2] [] [] t196241 = true := by
  decide +kernel
def t196240 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196240_ok : checkTreeNode 12 85 14 [1,4,11,9,0,12,7,3,0,6,2] [13] [] t196240 = true := by
  decide +kernel
def t196239 : CertTree := (.conflictDup 3 5 8 11)
theorem t196239_ok : checkTreeNode 12 85 14 [1,4,11,9,12,0,7,3,13,6,2] [] [] t196239 = true := by
  decide +kernel
def t196238 : CertTree := (.conflictDup 2 4 5 7)
theorem t196238_ok : checkTreeNode 12 85 14 [1,4,11,9,12,13,7,3,0,6,2] [] [] t196238 = true := by
  decide +kernel
def t196237 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196237_ok : checkTreeNode 12 85 14 [1,4,11,9,12,0,7,3,0,6,2] [13] [] t196237 = true := by
  decide +kernel
def t196236 : CertTree := (.conflictDup 3 5 8 11)
theorem t196236_ok : checkTreeNode 12 85 14 [1,4,0,11,10,7,9,3,13,6,2] [] [] t196236 = true := by
  decide +kernel
def t196235 : CertTree := (.conflictDup 0 4 4 8)
theorem t196235_ok : checkTreeNode 12 85 14 [1,4,13,11,10,7,9,3,0,6,2] [] [] t196235 = true := by
  decide +kernel
def t196234 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196234_ok : checkTreeNode 12 85 14 [1,4,0,11,10,7,9,3,0,6,2] [13] [] t196234 = true := by
  decide +kernel
def t196233 : CertTree := (.conflictDup 3 5 8 11)
theorem t196233_ok : checkTreeNode 12 85 14 [1,4,0,10,11,7,9,3,13,6,2] [] [] t196233 = true := by
  decide +kernel
def t196232 : CertTree := (.conflictDup 1 4 4 7)
theorem t196232_ok : checkTreeNode 12 85 14 [1,4,13,10,11,7,9,3,0,6,2] [] [] t196232 = true := by
  decide +kernel
def t196231 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196231_ok : checkTreeNode 12 85 14 [1,4,0,10,11,7,9,3,0,6,2] [13] [] t196231 = true := by
  decide +kernel
def t196230 : CertTree := (.conflictDup 5 8 8 10)
theorem t196230_ok : checkTreeNode 12 85 14 [1,4,10,0,11,7,9,3,13,6,2] [] [] t196230 = true := by
  decide +kernel
def t196229 : CertTree := (.conflictDup 1 4 4 7)
theorem t196229_ok : checkTreeNode 12 85 14 [1,4,10,13,11,7,9,3,0,6,2] [] [] t196229 = true := by
  decide +kernel
def t196228 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196228_ok : checkTreeNode 12 85 14 [1,4,10,0,11,7,9,3,0,6,2] [13] [] t196228 = true := by
  decide +kernel
def t196227 : CertTree := (.conflictDup 2 4 8 11)
theorem t196227_ok : checkTreeNode 12 85 14 [1,4,10,11,0,7,9,3,13,6,2] [] [] t196227 = true := by
  decide +kernel
def t196226 : CertTree := (.advance 1 3 t205990)
theorem t196226_ok : checkTreeNode 12 85 14 [1,4,10,11,13,7,9,3,0,6,2] [] [] t196226 = true := by
  dsimp only [t196226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205990_ok]
  decide +kernel
def t196225 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t196225_ok : checkTreeNode 12 85 14 [1,4,10,11,0,7,9,3,0,6,2] [13] [] t196225 = true := by
  decide +kernel
def t196224 : CertTree := (.advance 0 3 t205989)
theorem t196224_ok : checkTreeNode 12 85 14 [1,4,9,11,10,7,12,3,0,6,2] [] [] t196224 = true := by
  dsimp only [t196224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205989_ok]
  decide +kernel
def t196223 : CertTree := (.conflictDup 5 7 8 10)
theorem t196223_ok : checkTreeNode 12 85 14 [1,4,0,11,7,10,9,3,13,6,2] [] [] t196223 = true := by
  decide +kernel
def t196222 : CertTree := (.conflictDup 0 4 4 8)
theorem t196222_ok : checkTreeNode 12 85 14 [1,4,13,11,7,10,9,3,0,6,2] [] [] t196222 = true := by
  decide +kernel
def t196221 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196221_ok : checkTreeNode 12 85 14 [1,4,0,11,7,10,9,3,0,6,2] [13] [] t196221 = true := by
  decide +kernel
def t196220 : CertTree := (.conflictDup 5 7 8 10)
theorem t196220_ok : checkTreeNode 12 85 14 [1,4,11,0,7,10,9,3,13,6,2] [] [] t196220 = true := by
  decide +kernel
def t196219 : CertTree := (.conflictDup 0 4 4 8)
theorem t196219_ok : checkTreeNode 12 85 14 [1,4,11,13,7,10,9,3,0,6,2] [] [] t196219 = true := by
  decide +kernel
def t196218 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196218_ok : checkTreeNode 12 85 14 [1,4,11,0,7,10,9,3,0,6,2] [13] [] t196218 = true := by
  decide +kernel
def t196217 : CertTree := (.branch false t205987 [(2,t205988)])
theorem t196217_ok : checkTreeNode 12 85 14 [1,4,0,10,7,11,9,3,13,6,2] [] [] t196217 = true := by
  dsimp only [t196217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205987_ok,t205988_ok]
  decide +kernel
def t196216 : CertTree := (.conflictDup 2 4 5 8)
theorem t196216_ok : checkTreeNode 12 85 14 [1,4,13,10,7,11,9,3,0,6,2] [] [] t196216 = true := by
  decide +kernel
def t196215 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t196215_ok : checkTreeNode 12 85 14 [1,4,0,10,7,11,9,3,0,6,2] [13] [] t196215 = true := by
  decide +kernel
def t196214 : CertTree := (.conflictDup 2 4 8 11)
theorem t196214_ok : checkTreeNode 12 85 14 [1,4,11,10,7,0,9,3,13,6,2] [] [] t196214 = true := by
  decide +kernel
def t196213 : CertTree := (.conflictDup 1 4 5 8)
theorem t196213_ok : checkTreeNode 12 85 14 [1,4,11,10,7,13,9,3,0,6,2] [] [] t196213 = true := by
  decide +kernel
def t196212 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196212_ok : checkTreeNode 12 85 14 [1,4,11,10,7,0,9,3,0,6,2] [13] [] t196212 = true := by
  decide +kernel
def t196211 : CertTree := (.advance 1 3 t205986)
theorem t196211_ok : checkTreeNode 12 85 14 [1,4,10,0,7,11,9,3,13,6,2] [] [] t196211 = true := by
  dsimp only [t196211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205986_ok]
  decide +kernel
def t196210 : CertTree := (.conflictDup 2 4 5 8)
theorem t196210_ok : checkTreeNode 12 85 14 [1,4,10,13,7,11,9,3,0,6,2] [] [] t196210 = true := by
  decide +kernel
def t196209 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t196209_ok : checkTreeNode 12 85 14 [1,4,10,0,7,11,9,3,0,6,2] [13] [] t196209 = true := by
  decide +kernel
def t196208 : CertTree := (.conflictDup 2 4 8 11)
theorem t196208_ok : checkTreeNode 12 85 14 [1,4,10,11,7,0,9,3,13,6,2] [] [] t196208 = true := by
  decide +kernel
def t196207 : CertTree := (.conflictDup 1 4 5 8)
theorem t196207_ok : checkTreeNode 12 85 14 [1,4,10,11,7,13,9,3,0,6,2] [] [] t196207 = true := by
  decide +kernel
def t196206 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t196206_ok : checkTreeNode 12 85 14 [1,4,10,11,7,0,9,3,0,6,2] [13] [] t196206 = true := by
  decide +kernel
def t176040 : CertTree := (.conflictDup 4 6 8 11)
theorem t176040_ok : checkTreeNode 12 85 13 [1,4,0,0,11,9,7,3,12,6,2] [] [] t176040 = true := by
  decide +kernel
def t176039 : CertTree := (.branch false t196267 [(2,t196268),(8,t196269)])
theorem t176039_ok : checkTreeNode 12 85 13 [1,4,0,12,11,9,7,3,0,6,2] [] [] t176039 = true := by
  dsimp only [t176039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196267_ok,t196268_ok,t196269_ok]
  decide +kernel
def t176038 : CertTree := (.conflictDup 1 3 5 7)
theorem t176038_ok : checkTreeNode 12 85 13 [1,4,12,0,11,9,7,3,0,6,2] [] [] t176038 = true := by
  decide +kernel
def t176037 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176037_ok : checkTreeNode 12 85 13 [1,4,0,0,11,9,7,3,0,6,2] [12] [] t176037 = true := by
  decide +kernel
def t176036 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t176036_ok : checkTreeNode 12 85 13 [1,4,0,11,0,9,7,3,12,6,2] [] [] t176036 = true := by
  decide +kernel
def t176035 : CertTree := (.branch false t196264 [(2,t196265),(8,t196266)])
theorem t176035_ok : checkTreeNode 12 85 13 [1,4,0,11,12,9,7,3,0,6,2] [] [] t176035 = true := by
  dsimp only [t176035, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196264_ok,t196265_ok,t196266_ok]
  decide +kernel
def t176034 : CertTree := (.conflictDup 1 3 5 7)
theorem t176034_ok : checkTreeNode 12 85 13 [1,4,12,11,0,9,7,3,0,6,2] [] [] t176034 = true := by
  decide +kernel
def t176033 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176033_ok : checkTreeNode 12 85 13 [1,4,0,11,0,9,7,3,0,6,2] [12] [] t176033 = true := by
  decide +kernel
def t176032 : CertTree := (.conflictDup 4 6 8 11)
theorem t176032_ok : checkTreeNode 12 85 13 [1,4,0,0,9,11,7,3,12,6,2] [] [] t176032 = true := by
  decide +kernel
def t176031 : CertTree := (.conflictDup 3 5 5 8)
theorem t176031_ok : checkTreeNode 12 85 13 [1,4,0,12,9,11,7,3,0,6,2] [] [] t176031 = true := by
  decide +kernel
def t176030 : CertTree := (.branch false t196261 [(3,t196262),(8,t196263)])
theorem t176030_ok : checkTreeNode 12 85 13 [1,4,12,0,9,11,7,3,0,6,2] [] [] t176030 = true := by
  dsimp only [t176030, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196261_ok,t196262_ok,t196263_ok]
  decide +kernel
def t176029 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t176029_ok : checkTreeNode 12 85 13 [1,4,0,0,9,11,7,3,0,6,2] [12] [] t176029 = true := by
  decide +kernel
def t176028 : CertTree := (.conflictDup 3 5 8 11)
theorem t176028_ok : checkTreeNode 12 85 13 [1,4,0,11,9,0,7,3,12,6,2] [] [] t176028 = true := by
  decide +kernel
def t176027 : CertTree := (.branch false t196258 [(2,t196259),(8,t196260)])
theorem t176027_ok : checkTreeNode 12 85 13 [1,4,0,11,9,12,7,3,0,6,2] [] [] t176027 = true := by
  dsimp only [t176027, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196258_ok,t196259_ok,t196260_ok]
  decide +kernel
def t176026 : CertTree := (.branch false t196255 [(5,t196256),(8,t196257)])
theorem t176026_ok : checkTreeNode 12 85 13 [1,4,12,11,9,0,7,3,0,6,2] [] [] t176026 = true := by
  dsimp only [t176026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196255_ok,t196256_ok,t196257_ok]
  decide +kernel
def t176025 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t176025_ok : checkTreeNode 12 85 13 [1,4,0,11,9,0,7,3,0,6,2] [12] [] t176025 = true := by
  decide +kernel
def t176024 : CertTree := (.conflictDup 1 3 7 9)
theorem t176024_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,7,3,12,6,2] [] [] t176024 = true := by
  decide +kernel
def t176023 : CertTree := (.branch false t196252 [(3,t196253),(8,t196254)])
theorem t176023_ok : checkTreeNode 12 85 13 [1,4,11,0,9,12,7,3,0,6,2] [] [] t176023 = true := by
  dsimp only [t176023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196252_ok,t196253_ok,t196254_ok]
  decide +kernel
def t176022 : CertTree := (.branch false t196249 [(5,t196250),(8,t196251)])
theorem t176022_ok : checkTreeNode 12 85 13 [1,4,11,12,9,0,7,3,0,6,2] [] [] t176022 = true := by
  dsimp only [t176022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196249_ok,t196250_ok,t196251_ok]
  decide +kernel
def t176021 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t176021_ok : checkTreeNode 12 85 13 [1,4,11,0,9,0,7,3,0,6,2] [12] [] t176021 = true := by
  decide +kernel
def t176020 : CertTree := (.conflictDup 5 7 8 10)
theorem t176020_ok : checkTreeNode 12 85 13 [1,4,0,9,0,11,7,3,12,6,2] [] [] t176020 = true := by
  decide +kernel
def t176019 : CertTree := (.conflictDup 3 5 5 8)
theorem t176019_ok : checkTreeNode 12 85 13 [1,4,0,9,12,11,7,3,0,6,2] [] [] t176019 = true := by
  decide +kernel
def t176018 : CertTree := (.conflictDup 2 4 5 8)
theorem t176018_ok : checkTreeNode 12 85 13 [1,4,12,9,0,11,7,3,0,6,2] [] [] t176018 = true := by
  decide +kernel
def t176017 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t176017_ok : checkTreeNode 12 85 13 [1,4,0,9,0,11,7,3,0,6,2] [12] [] t176017 = true := by
  decide +kernel
def t176016 : CertTree := (.conflictDup 3 5 8 11)
theorem t176016_ok : checkTreeNode 12 85 13 [1,4,0,9,11,0,7,3,12,6,2] [] [] t176016 = true := by
  decide +kernel
def t176015 : CertTree := (.branch false t196246 [(2,t196247),(8,t196248)])
theorem t176015_ok : checkTreeNode 12 85 13 [1,4,0,9,11,12,7,3,0,6,2] [] [] t176015 = true := by
  dsimp only [t176015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196246_ok,t196247_ok,t196248_ok]
  decide +kernel
def t176014 : CertTree := (.branch false t196243 [(5,t196244),(8,t196245)])
theorem t176014_ok : checkTreeNode 12 85 13 [1,4,12,9,11,0,7,3,0,6,2] [] [] t176014 = true := by
  dsimp only [t176014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196243_ok,t196244_ok,t196245_ok]
  decide +kernel
def t176013 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t176013_ok : checkTreeNode 12 85 13 [1,4,0,9,11,0,7,3,0,6,2] [12] [] t176013 = true := by
  decide +kernel
def t176012 : CertTree := (.conflictDup 2 4 8 11)
theorem t176012_ok : checkTreeNode 12 85 13 [1,4,11,9,0,0,7,3,12,6,2] [] [] t176012 = true := by
  decide +kernel
def t176011 : CertTree := (.branch false t196240 [(4,t196241),(8,t196242)])
theorem t176011_ok : checkTreeNode 12 85 13 [1,4,11,9,0,12,7,3,0,6,2] [] [] t176011 = true := by
  dsimp only [t176011, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196240_ok,t196241_ok,t196242_ok]
  decide +kernel
def t176010 : CertTree := (.branch false t196237 [(5,t196238),(8,t196239)])
theorem t176010_ok : checkTreeNode 12 85 13 [1,4,11,9,12,0,7,3,0,6,2] [] [] t176010 = true := by
  dsimp only [t176010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196237_ok,t196238_ok,t196239_ok]
  decide +kernel
def t176009 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4d11ca40c51852882942),(1,p 0x172d281293913c62902946),(2,p 0x5cb4a089e3148),(3,p 0xb4a479a2948),(1,p 0x1a294a)] [])
theorem t176009_ok : checkTreeNode 12 85 13 [1,4,11,9,0,0,7,3,0,6,2] [12] [] t176009 = true := by
  decide +kernel
def t176008 : CertTree := (.branch false t196234 [(2,t196235),(8,t196236)])
theorem t176008_ok : checkTreeNode 12 85 13 [1,4,0,11,10,7,9,3,0,6,2] [] [] t176008 = true := by
  dsimp only [t176008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196234_ok,t196235_ok,t196236_ok]
  decide +kernel
def t176007 : CertTree := (.branch false t196231 [(2,t196232),(8,t196233)])
theorem t176007_ok : checkTreeNode 12 85 13 [1,4,0,10,11,7,9,3,0,6,2] [] [] t176007 = true := by
  dsimp only [t176007, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196231_ok,t196232_ok,t196233_ok]
  decide +kernel
def t176006 : CertTree := (.branch false t196228 [(3,t196229),(8,t196230)])
theorem t176006_ok : checkTreeNode 12 85 13 [1,4,10,0,11,7,9,3,0,6,2] [] [] t176006 = true := by
  dsimp only [t176006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196228_ok,t196229_ok,t196230_ok]
  decide +kernel
def t176005 : CertTree := (.branch false t196225 [(4,t196226),(8,t196227)])
theorem t176005_ok : checkTreeNode 12 85 13 [1,4,10,11,0,7,9,3,0,6,2] [] [] t176005 = true := by
  dsimp only [t176005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196225_ok,t196226_ok,t196227_ok]
  decide +kernel
def t176004 : CertTree := (.conflictDup 5 7 8 10)
theorem t176004_ok : checkTreeNode 12 85 13 [1,4,0,10,9,7,11,3,12,6,2] [] [] t176004 = true := by
  decide +kernel
def t176003 : CertTree := (.conflictDup 0 4 4 7)
theorem t176003_ok : checkTreeNode 12 85 13 [1,4,12,10,9,7,11,3,0,6,2] [] [] t176003 = true := by
  decide +kernel
def t176002 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t176002_ok : checkTreeNode 12 85 13 [1,4,0,10,9,7,11,3,0,6,2] [12] [] t176002 = true := by
  decide +kernel
def t176001 : CertTree := (.conflictDup 3 5 8 11)
theorem t176001_ok : checkTreeNode 12 85 13 [1,4,10,11,9,7,0,3,12,6,2] [] [] t176001 = true := by
  decide +kernel
def t176000 : CertTree := (.conflictDup 0 3 6 8)
theorem t176000_ok : checkTreeNode 12 85 13 [1,4,10,11,9,7,12,3,0,6,2] [] [] t176000 = true := by
  decide +kernel
def t175999 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175999_ok : checkTreeNode 12 85 13 [1,4,10,11,9,7,0,3,0,6,2] [12] [] t175999 = true := by
  decide +kernel
def t175998 : CertTree := (.conflictDup 5 7 8 10)
theorem t175998_ok : checkTreeNode 12 85 13 [1,4,0,9,10,7,11,3,12,6,2] [] [] t175998 = true := by
  decide +kernel
def t175997 : CertTree := (.conflictDup 2 4 5 8)
theorem t175997_ok : checkTreeNode 12 85 13 [1,4,12,9,10,7,11,3,0,6,2] [] [] t175997 = true := by
  decide +kernel
def t175996 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175996_ok : checkTreeNode 12 85 13 [1,4,0,9,10,7,11,3,0,6,2] [12] [] t175996 = true := by
  decide +kernel
def t175995 : CertTree := (.conflictDup 2 4 8 11)
theorem t175995_ok : checkTreeNode 12 85 13 [1,4,11,9,10,7,0,3,12,6,2] [] [] t175995 = true := by
  decide +kernel
def t175994 : CertTree := (.conflictDup 1 3 6 8)
theorem t175994_ok : checkTreeNode 12 85 13 [1,4,11,9,10,7,12,3,0,6,2] [] [] t175994 = true := by
  decide +kernel
def t175993 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175993_ok : checkTreeNode 12 85 13 [1,4,11,9,10,7,0,3,0,6,2] [12] [] t175993 = true := by
  decide +kernel
def t175992 : CertTree := (.conflictDup 3 5 8 11)
theorem t175992_ok : checkTreeNode 12 85 13 [1,4,10,9,11,7,0,3,12,6,2] [] [] t175992 = true := by
  decide +kernel
def t175991 : CertTree := (.conflictDup 0 3 6 8)
theorem t175991_ok : checkTreeNode 12 85 13 [1,4,10,9,11,7,12,3,0,6,2] [] [] t175991 = true := by
  decide +kernel
def t175990 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175990_ok : checkTreeNode 12 85 13 [1,4,10,9,11,7,0,3,0,6,2] [12] [] t175990 = true := by
  decide +kernel
def t175989 : CertTree := (.conflictDup 2 4 8 11)
theorem t175989_ok : checkTreeNode 12 85 13 [1,4,9,11,10,7,0,3,12,6,2] [] [] t175989 = true := by
  decide +kernel
def t175988 : CertTree := (.advance 1 3 t196224)
theorem t175988_ok : checkTreeNode 12 85 13 [1,4,9,11,10,7,12,3,0,6,2] [] [] t175988 = true := by
  dsimp only [t175988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196224_ok]
  decide +kernel
def t175987 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175987_ok : checkTreeNode 12 85 13 [1,4,9,11,10,7,0,3,0,6,2] [12] [] t175987 = true := by
  decide +kernel
def t175986 : CertTree := (.conflictDup 4 6 8 10)
theorem t175986_ok : checkTreeNode 12 85 13 [1,4,9,10,11,7,0,3,12,6,2] [] [] t175986 = true := by
  decide +kernel
def t175985 : CertTree := (.conflictDup 2 4 5 7)
theorem t175985_ok : checkTreeNode 12 85 13 [1,4,9,10,11,7,12,3,0,6,2] [] [] t175985 = true := by
  decide +kernel
def t175984 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175984_ok : checkTreeNode 12 85 13 [1,4,9,10,11,7,0,3,0,6,2] [12] [] t175984 = true := by
  decide +kernel
def t175983 : CertTree := (.branch false t196221 [(2,t196222),(8,t196223)])
theorem t175983_ok : checkTreeNode 12 85 13 [1,4,0,11,7,10,9,3,0,6,2] [] [] t175983 = true := by
  dsimp only [t175983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196221_ok,t196222_ok,t196223_ok]
  decide +kernel
def t175982 : CertTree := (.branch false t196218 [(3,t196219),(8,t196220)])
theorem t175982_ok : checkTreeNode 12 85 13 [1,4,11,0,7,10,9,3,0,6,2] [] [] t175982 = true := by
  dsimp only [t175982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196218_ok,t196219_ok,t196220_ok]
  decide +kernel
def t175981 : CertTree := (.branch false t196215 [(2,t196216),(8,t196217)])
theorem t175981_ok : checkTreeNode 12 85 13 [1,4,0,10,7,11,9,3,0,6,2] [] [] t175981 = true := by
  dsimp only [t175981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196215_ok,t196216_ok,t196217_ok]
  decide +kernel
def t175980 : CertTree := (.branch false t196212 [(5,t196213),(8,t196214)])
theorem t175980_ok : checkTreeNode 12 85 13 [1,4,11,10,7,0,9,3,0,6,2] [] [] t175980 = true := by
  dsimp only [t175980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196212_ok,t196213_ok,t196214_ok]
  decide +kernel
def t175979 : CertTree := (.branch false t196209 [(3,t196210),(8,t196211)])
theorem t175979_ok : checkTreeNode 12 85 13 [1,4,10,0,7,11,9,3,0,6,2] [] [] t175979 = true := by
  dsimp only [t175979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196209_ok,t196210_ok,t196211_ok]
  decide +kernel
def t175978 : CertTree := (.branch false t196206 [(5,t196207),(8,t196208)])
theorem t175978_ok : checkTreeNode 12 85 13 [1,4,10,11,7,0,9,3,0,6,2] [] [] t175978 = true := by
  dsimp only [t175978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196206_ok,t196207_ok,t196208_ok]
  decide +kernel
def t175977 : CertTree := (.conflictDup 3 5 8 10)
theorem t175977_ok : checkTreeNode 12 85 13 [1,4,0,11,7,9,10,3,12,6,2] [] [] t175977 = true := by
  decide +kernel
def t175976 : CertTree := (.conflictDup 1 3 4 6)
theorem t175976_ok : checkTreeNode 12 85 13 [1,4,12,11,7,9,10,3,0,6,2] [] [] t175976 = true := by
  decide +kernel
def t175975 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175975_ok : checkTreeNode 12 85 13 [1,4,0,11,7,9,10,3,0,6,2] [12] [] t175975 = true := by
  decide +kernel
def t175974 : CertTree := (.conflictDup 5 7 8 11)
theorem t175974_ok : checkTreeNode 12 85 13 [1,4,0,10,7,9,11,3,12,6,2] [] [] t175974 = true := by
  decide +kernel
def t175973 : CertTree := (.conflictDup 0 4 4 7)
theorem t175973_ok : checkTreeNode 12 85 13 [1,4,12,10,7,9,11,3,0,6,2] [] [] t175973 = true := by
  decide +kernel
def t175972 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175972_ok : checkTreeNode 12 85 13 [1,4,0,10,7,9,11,3,0,6,2] [12] [] t175972 = true := by
  decide +kernel
def t175971 : CertTree := (.conflictDup 3 5 8 10)
theorem t175971_ok : checkTreeNode 12 85 13 [1,4,10,11,7,9,0,3,12,6,2] [] [] t175971 = true := by
  decide +kernel
def t175970 : CertTree := (.conflictDup 0 3 6 8)
theorem t175970_ok : checkTreeNode 12 85 13 [1,4,10,11,7,9,12,3,0,6,2] [] [] t175970 = true := by
  decide +kernel
def t175969 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175969_ok : checkTreeNode 12 85 13 [1,4,10,11,7,9,0,3,0,6,2] [12] [] t175969 = true := by
  decide +kernel
def t175968 : CertTree := (.conflictDup 4 6 8 11)
theorem t175968_ok : checkTreeNode 12 85 13 [1,4,0,9,7,12,10,3,11,6,2] [] [] t175968 = true := by
  decide +kernel
def t175967 : CertTree := (.conflictDup 0 3 8 10)
theorem t175967_ok : checkTreeNode 12 85 13 [1,4,12,9,7,0,10,3,11,6,2] [] [] t175967 = true := by
  decide +kernel
def t175966 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t175966_ok : checkTreeNode 12 85 13 [1,4,0,9,7,0,10,3,11,6,2] [12] [] t175966 = true := by
  decide +kernel
def t175965 : CertTree := (.conflictDup 4 6 8 10)
theorem t175965_ok : checkTreeNode 12 85 13 [1,4,0,9,7,11,10,3,12,6,2] [] [] t175965 = true := by
  decide +kernel
def t175964 : CertTree := (.conflictDup 2 4 5 7)
theorem t175964_ok : checkTreeNode 12 85 13 [1,4,12,9,7,11,10,3,0,6,2] [] [] t175964 = true := by
  decide +kernel
def t175963 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175963_ok : checkTreeNode 12 85 13 [1,4,0,9,7,11,10,3,0,6,2] [12] [] t175963 = true := by
  decide +kernel
def t175962 : CertTree := (.conflictDup 5 7 7 10)
theorem t175962_ok : checkTreeNode 12 85 13 [1,4,0,9,7,10,11,3,12,6,2] [] [] t175962 = true := by
  decide +kernel
def t175961 : CertTree := (.conflictDup 2 4 5 7)
theorem t175961_ok : checkTreeNode 12 85 13 [1,4,12,9,7,10,11,3,0,6,2] [] [] t175961 = true := by
  decide +kernel
def t175960 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t175960_ok : checkTreeNode 12 85 13 [1,4,0,9,7,10,11,3,0,6,2] [12] [] t175960 = true := by
  decide +kernel
def t175959 : CertTree := (.conflictDup 4 6 8 10)
theorem t175959_ok : checkTreeNode 12 85 13 [1,4,10,9,7,11,0,3,12,6,2] [] [] t175959 = true := by
  decide +kernel
def t175958 : CertTree := (.conflictDup 0 3 6 8)
theorem t175958_ok : checkTreeNode 12 85 13 [1,4,10,9,7,11,12,3,0,6,2] [] [] t175958 = true := by
  decide +kernel
def t175957 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175957_ok : checkTreeNode 12 85 13 [1,4,10,9,7,11,0,3,0,6,2] [12] [] t175957 = true := by
  decide +kernel
def t175956 : CertTree := (.conflictDup 2 4 8 11)
theorem t175956_ok : checkTreeNode 12 85 13 [1,4,9,11,7,10,0,3,12,6,2] [] [] t175956 = true := by
  decide +kernel
def t175955 : CertTree := (.conflictDup 0 4 5 8)
theorem t175955_ok : checkTreeNode 12 85 13 [1,4,9,11,7,10,12,3,0,6,2] [] [] t175955 = true := by
  decide +kernel
def t175954 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175954_ok : checkTreeNode 12 85 13 [1,4,9,11,7,10,0,3,0,6,2] [12] [] t175954 = true := by
  decide +kernel
def t175953 : CertTree := (.conflictDup 4 6 8 10)
theorem t175953_ok : checkTreeNode 12 85 13 [1,4,9,10,7,11,0,3,12,6,2] [] [] t175953 = true := by
  decide +kernel
def t175952 : CertTree := (.conflictDup 2 5 5 8)
theorem t175952_ok : checkTreeNode 12 85 13 [1,4,9,10,7,11,12,3,0,6,2] [] [] t175952 = true := by
  decide +kernel
def t175951 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t175951_ok : checkTreeNode 12 85 13 [1,4,9,10,7,11,0,3,0,6,2] [12] [] t175951 = true := by
  decide +kernel
def t142494 : CertTree := (.conflictDup 5 8 8 11)
theorem t142494_ok : checkTreeNode 12 85 12 [1,4,0,0,0,9,7,3,11,6,2] [] [] t142494 = true := by
  decide +kernel
def t142493 : CertTree := (.branch false t176037 [(2,t176038),(3,t176039),(8,t176040)])
theorem t142493_ok : checkTreeNode 12 85 12 [1,4,0,0,11,9,7,3,0,6,2] [] [] t142493 = true := by
  dsimp only [t142493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176037_ok,t176038_ok,t176039_ok,t176040_ok]
  decide +kernel
def t142492 : CertTree := (.branch false t176033 [(2,t176034),(4,t176035),(8,t176036)])
theorem t142492_ok : checkTreeNode 12 85 12 [1,4,0,11,0,9,7,3,0,6,2] [] [] t142492 = true := by
  dsimp only [t142492, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176033_ok,t176034_ok,t176035_ok,t176036_ok]
  decide +kernel
def t142491 : CertTree := (.conflictDup 0 3 5 7)
theorem t142491_ok : checkTreeNode 12 85 12 [1,4,11,0,0,9,7,3,0,6,2] [] [] t142491 = true := by
  decide +kernel
def t142490 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t142490_ok : checkTreeNode 12 85 12 [1,4,0,0,0,9,7,3,0,6,2] [11] [] t142490 = true := by
  decide +kernel
def t142489 : CertTree := (.dual 10003 [(714,p 0x990628d2c418820c2),(715,p 0x88e628d2c418820c2)] [])
theorem t142489_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,7,3,11,6,2] [] [] t142489 = true := by
  decide +kernel
def t142488 : CertTree := (.branch false t176029 [(2,t176030),(3,t176031),(8,t176032)])
theorem t142488_ok : checkTreeNode 12 85 12 [1,4,0,0,9,11,7,3,0,6,2] [] [] t142488 = true := by
  dsimp only [t142488, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176029_ok,t176030_ok,t176031_ok,t176032_ok]
  decide +kernel
def t142487 : CertTree := (.branch false t176025 [(2,t176026),(5,t176027),(8,t176028)])
theorem t142487_ok : checkTreeNode 12 85 12 [1,4,0,11,9,0,7,3,0,6,2] [] [] t142487 = true := by
  dsimp only [t142487, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176025_ok,t176026_ok,t176027_ok,t176028_ok]
  decide +kernel
def t142486 : CertTree := (.branch false t176021 [(3,t176022),(5,t176023),(8,t176024)])
theorem t142486_ok : checkTreeNode 12 85 12 [1,4,11,0,9,0,7,3,0,6,2] [] [] t142486 = true := by
  dsimp only [t142486, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176021_ok,t176022_ok,t176023_ok,t176024_ok]
  decide +kernel
def t142485 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t142485_ok : checkTreeNode 12 85 12 [1,4,0,0,9,0,7,3,0,6,2] [11] [] t142485 = true := by
  decide +kernel
def t142484 : CertTree := (.dual 10000 [(526,p 0x9a239482c418820c2),(1053,p 0x89e294824418820c2)] [])
theorem t142484_ok : checkTreeNode 12 85 12 [1,4,0,9,0,0,7,3,11,6,2] [] [] t142484 = true := by
  decide +kernel
def t142483 : CertTree := (.branch false t176017 [(2,t176018),(4,t176019),(8,t176020)])
theorem t142483_ok : checkTreeNode 12 85 12 [1,4,0,9,0,11,7,3,0,6,2] [] [] t142483 = true := by
  dsimp only [t142483, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176017_ok,t176018_ok,t176019_ok,t176020_ok]
  decide +kernel
def t142482 : CertTree := (.branch false t176013 [(2,t176014),(5,t176015),(8,t176016)])
theorem t142482_ok : checkTreeNode 12 85 12 [1,4,0,9,11,0,7,3,0,6,2] [] [] t142482 = true := by
  dsimp only [t142482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176013_ok,t176014_ok,t176015_ok,t176016_ok]
  decide +kernel
def t142481 : CertTree := (.branch false t176009 [(4,t176010),(5,t176011),(8,t176012)])
theorem t142481_ok : checkTreeNode 12 85 12 [1,4,11,9,0,0,7,3,0,6,2] [] [] t142481 = true := by
  dsimp only [t142481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176009_ok,t176010_ok,t176011_ok,t176012_ok]
  decide +kernel
def t142480 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t142480_ok : checkTreeNode 12 85 12 [1,4,0,9,0,0,7,3,0,6,2] [11] [] t142480 = true := by
  decide +kernel
def t142479 : CertTree := (.conflictDup 5 8 8 11)
theorem t142479_ok : checkTreeNode 12 85 12 [1,4,0,0,10,7,9,3,11,6,2] [] [] t142479 = true := by
  decide +kernel
def t142478 : CertTree := (.advance 6 8 t176008)
theorem t142478_ok : checkTreeNode 12 85 12 [1,4,0,11,10,7,9,3,0,6,2] [] [] t142478 = true := by
  dsimp only [t142478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176008_ok]
  decide +kernel
def t142477 : CertTree := (.conflictDup 0 3 5 7)
theorem t142477_ok : checkTreeNode 12 85 12 [1,4,11,0,10,7,9,3,0,6,2] [] [] t142477 = true := by
  decide +kernel
def t142476 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142476_ok : checkTreeNode 12 85 12 [1,4,0,0,10,7,9,3,0,6,2] [11] [] t142476 = true := by
  decide +kernel
def t142475 : CertTree := (.conflictDup 5 8 8 11)
theorem t142475_ok : checkTreeNode 12 85 12 [1,4,0,10,0,7,9,3,11,6,2] [] [] t142475 = true := by
  decide +kernel
def t142474 : CertTree := (.advance 6 8 t176007)
theorem t142474_ok : checkTreeNode 12 85 12 [1,4,0,10,11,7,9,3,0,6,2] [] [] t142474 = true := by
  dsimp only [t142474, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176007_ok]
  decide +kernel
def t142473 : CertTree := (.conflictDup 0 3 5 7)
theorem t142473_ok : checkTreeNode 12 85 12 [1,4,11,10,0,7,9,3,0,6,2] [] [] t142473 = true := by
  decide +kernel
def t142472 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142472_ok : checkTreeNode 12 85 12 [1,4,0,10,0,7,9,3,0,6,2] [11] [] t142472 = true := by
  decide +kernel
def t142471 : CertTree := (.conflictDup 5 8 8 11)
theorem t142471_ok : checkTreeNode 12 85 12 [1,4,10,0,0,7,9,3,11,6,2] [] [] t142471 = true := by
  decide +kernel
def t142470 : CertTree := (.advance 6 8 t176006)
theorem t142470_ok : checkTreeNode 12 85 12 [1,4,10,0,11,7,9,3,0,6,2] [] [] t142470 = true := by
  dsimp only [t142470, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176006_ok]
  decide +kernel
def t142469 : CertTree := (.advance 6 8 t176005)
theorem t142469_ok : checkTreeNode 12 85 12 [1,4,10,11,0,7,9,3,0,6,2] [] [] t142469 = true := by
  dsimp only [t142469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176005_ok]
  decide +kernel
def t142468 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e25262278c41852082902),(1,p 0x2e5a5025271e68a41842082102),(2,p 0x172d281e68841842082102),(3,p 0x2d291a2908),(1,p 0x162108)] [])
theorem t142468_ok : checkTreeNode 12 85 12 [1,4,10,0,0,7,9,3,0,6,2] [11] [] t142468 = true := by
  decide +kernel
def t142467 : CertTree := (.conflictDup 5 7 8 10)
theorem t142467_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,10,3,11,6,2] [] [] t142467 = true := by
  decide +kernel
def t142466 : CertTree := (.conflictDup 3 5 5 8)
theorem t142466_ok : checkTreeNode 12 85 12 [1,4,0,11,9,7,10,3,0,6,2] [] [] t142466 = true := by
  decide +kernel
def t142465 : CertTree := (.conflictDup 0 3 4 6)
theorem t142465_ok : checkTreeNode 12 85 12 [1,4,11,0,9,7,10,3,0,6,2] [] [] t142465 = true := by
  decide +kernel
def t142464 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142464_ok : checkTreeNode 12 85 12 [1,4,0,0,9,7,10,3,0,6,2] [11] [] t142464 = true := by
  decide +kernel
def t142463 : CertTree := (.conflictDup 3 5 8 11)
theorem t142463_ok : checkTreeNode 12 85 12 [1,4,0,10,9,7,0,3,11,6,2] [] [] t142463 = true := by
  decide +kernel
def t142462 : CertTree := (.branch false t176002 [(2,t176003),(8,t176004)])
theorem t142462_ok : checkTreeNode 12 85 12 [1,4,0,10,9,7,11,3,0,6,2] [] [] t142462 = true := by
  dsimp only [t142462, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t176002_ok,t176003_ok,t176004_ok]
  decide +kernel
def t142461 : CertTree := (.conflictDup 0 3 4 6)
theorem t142461_ok : checkTreeNode 12 85 12 [1,4,11,10,9,7,0,3,0,6,2] [] [] t142461 = true := by
  decide +kernel
def t142460 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142460_ok : checkTreeNode 12 85 12 [1,4,0,10,9,7,0,3,0,6,2] [11] [] t142460 = true := by
  decide +kernel
def t142459 : CertTree := (.conflictDup 1 3 7 9)
theorem t142459_ok : checkTreeNode 12 85 12 [1,4,10,0,9,7,0,3,11,6,2] [] [] t142459 = true := by
  decide +kernel
def t142458 : CertTree := (.conflictDup 1 3 6 8)
theorem t142458_ok : checkTreeNode 12 85 12 [1,4,10,0,9,7,11,3,0,6,2] [] [] t142458 = true := by
  decide +kernel
def t142457 : CertTree := (.branch false t175999 [(6,t176000),(8,t176001)])
theorem t142457_ok : checkTreeNode 12 85 12 [1,4,10,11,9,7,0,3,0,6,2] [] [] t142457 = true := by
  dsimp only [t142457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175999_ok,t176000_ok,t176001_ok]
  decide +kernel
def t142456 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142456_ok : checkTreeNode 12 85 12 [1,4,10,0,9,7,0,3,0,6,2] [11] [] t142456 = true := by
  decide +kernel
def t142455 : CertTree := (.conflictDup 5 7 8 11)
theorem t142455_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,11,3,10,6,2] [] [] t142455 = true := by
  decide +kernel
def t142454 : CertTree := (.conflictDup 4 6 8 11)
theorem t142454_ok : checkTreeNode 12 85 12 [1,4,0,9,11,7,0,3,10,6,2] [] [] t142454 = true := by
  decide +kernel
def t142453 : CertTree := (.conflictDup 0 3 8 10)
theorem t142453_ok : checkTreeNode 12 85 12 [1,4,11,9,0,7,0,3,10,6,2] [] [] t142453 = true := by
  decide +kernel
def t142452 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t142452_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,0,3,10,6,2] [11] [] t142452 = true := by
  decide +kernel
def t142451 : CertTree := (.conflictDup 5 7 8 10)
theorem t142451_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,10,3,11,6,2] [] [] t142451 = true := by
  decide +kernel
def t142450 : CertTree := (.conflictDup 3 5 5 8)
theorem t142450_ok : checkTreeNode 12 85 12 [1,4,0,9,11,7,10,3,0,6,2] [] [] t142450 = true := by
  decide +kernel
def t142449 : CertTree := (.conflictDup 2 4 5 8)
theorem t142449_ok : checkTreeNode 12 85 12 [1,4,11,9,0,7,10,3,0,6,2] [] [] t142449 = true := by
  decide +kernel
def t142448 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t142448_ok : checkTreeNode 12 85 12 [1,4,0,9,0,7,10,3,0,6,2] [11] [] t142448 = true := by
  decide +kernel
def t142447 : CertTree := (.conflictDup 3 5 8 11)
theorem t142447_ok : checkTreeNode 12 85 12 [1,4,0,9,10,7,0,3,11,6,2] [] [] t142447 = true := by
  decide +kernel
def t142446 : CertTree := (.branch false t175996 [(2,t175997),(8,t175998)])
theorem t142446_ok : checkTreeNode 12 85 12 [1,4,0,9,10,7,11,3,0,6,2] [] [] t142446 = true := by
  dsimp only [t142446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175996_ok,t175997_ok,t175998_ok]
  decide +kernel
def t142445 : CertTree := (.branch false t175993 [(6,t175994),(8,t175995)])
theorem t142445_ok : checkTreeNode 12 85 12 [1,4,11,9,10,7,0,3,0,6,2] [] [] t142445 = true := by
  dsimp only [t142445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175993_ok,t175994_ok,t175995_ok]
  decide +kernel
def t142444 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142444_ok : checkTreeNode 12 85 12 [1,4,0,9,10,7,0,3,0,6,2] [11] [] t142444 = true := by
  decide +kernel
def t142443 : CertTree := (.conflictDup 2 4 8 11)
theorem t142443_ok : checkTreeNode 12 85 12 [1,4,10,9,0,7,0,3,11,6,2] [] [] t142443 = true := by
  decide +kernel
def t142442 : CertTree := (.conflictDup 1 3 6 8)
theorem t142442_ok : checkTreeNode 12 85 12 [1,4,10,9,0,7,11,3,0,6,2] [] [] t142442 = true := by
  decide +kernel
def t142441 : CertTree := (.branch false t175990 [(6,t175991),(8,t175992)])
theorem t142441_ok : checkTreeNode 12 85 12 [1,4,10,9,11,7,0,3,0,6,2] [] [] t142441 = true := by
  dsimp only [t142441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175990_ok,t175991_ok,t175992_ok]
  decide +kernel
def t142440 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142440_ok : checkTreeNode 12 85 12 [1,4,10,9,0,7,0,3,0,6,2] [11] [] t142440 = true := by
  decide +kernel
def t142439 : CertTree := (.conflictDup 4 6 8 10)
theorem t142439_ok : checkTreeNode 12 85 12 [1,4,9,0,10,7,0,3,11,6,2] [] [] t142439 = true := by
  decide +kernel
def t142438 : CertTree := (.conflictDup 0 3 6 8)
theorem t142438_ok : checkTreeNode 12 85 12 [1,4,9,0,10,7,11,3,0,6,2] [] [] t142438 = true := by
  decide +kernel
def t142437 : CertTree := (.branch false t175987 [(6,t175988),(8,t175989)])
theorem t142437_ok : checkTreeNode 12 85 12 [1,4,9,11,10,7,0,3,0,6,2] [] [] t142437 = true := by
  dsimp only [t142437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175987_ok,t175988_ok,t175989_ok]
  decide +kernel
def t142436 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142436_ok : checkTreeNode 12 85 12 [1,4,9,0,10,7,0,3,0,6,2] [11] [] t142436 = true := by
  decide +kernel
def t142435 : CertTree := (.conflictDup 2 4 8 11)
theorem t142435_ok : checkTreeNode 12 85 12 [1,4,9,10,0,7,0,3,11,6,2] [] [] t142435 = true := by
  decide +kernel
def t142434 : CertTree := (.conflictDup 0 3 6 8)
theorem t142434_ok : checkTreeNode 12 85 12 [1,4,9,10,0,7,11,3,0,6,2] [] [] t142434 = true := by
  decide +kernel
def t142433 : CertTree := (.branch false t175984 [(6,t175985),(8,t175986)])
theorem t142433_ok : checkTreeNode 12 85 12 [1,4,9,10,11,7,0,3,0,6,2] [] [] t142433 = true := by
  dsimp only [t142433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175984_ok,t175985_ok,t175986_ok]
  decide +kernel
def t142432 : CertTree := (.dual 48 [(2,p 0x5cb4a0b9273111ca40c51852882942),(1,p 0x172d282641cc3c62902946),(2,p 0xb96941120e61e3148),(3,p 0x1694911ce61a2948),(1,p 0x739c294a)] [])
theorem t142432_ok : checkTreeNode 12 85 12 [1,4,9,10,0,7,0,3,0,6,2] [11] [] t142432 = true := by
  decide +kernel
def t142431 : CertTree := (.conflictDup 5 7 8 11)
theorem t142431_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,9,3,11,6,2] [] [] t142431 = true := by
  decide +kernel
def t142430 : CertTree := (.advance 6 8 t175983)
theorem t142430_ok : checkTreeNode 12 85 12 [1,4,0,11,7,10,9,3,0,6,2] [] [] t142430 = true := by
  dsimp only [t142430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175983_ok]
  decide +kernel
def t142429 : CertTree := (.advance 6 8 t175982)
theorem t142429_ok : checkTreeNode 12 85 12 [1,4,11,0,7,10,9,3,0,6,2] [] [] t142429 = true := by
  dsimp only [t142429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175982_ok]
  decide +kernel
def t142428 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142428_ok : checkTreeNode 12 85 12 [1,4,0,0,7,10,9,3,0,6,2] [11] [] t142428 = true := by
  decide +kernel
def t142427 : CertTree := (.conflictDup 3 5 8 10)
theorem t142427_ok : checkTreeNode 12 85 12 [1,4,0,10,7,0,9,3,11,6,2] [] [] t142427 = true := by
  decide +kernel
def t142426 : CertTree := (.advance 6 8 t175981)
theorem t142426_ok : checkTreeNode 12 85 12 [1,4,0,10,7,11,9,3,0,6,2] [] [] t142426 = true := by
  dsimp only [t142426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175981_ok]
  decide +kernel
def t142425 : CertTree := (.advance 6 8 t175980)
theorem t142425_ok : checkTreeNode 12 85 12 [1,4,11,10,7,0,9,3,0,6,2] [] [] t142425 = true := by
  dsimp only [t142425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175980_ok]
  decide +kernel
def t142424 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142424_ok : checkTreeNode 12 85 12 [1,4,0,10,7,0,9,3,0,6,2] [11] [] t142424 = true := by
  decide +kernel
def t142423 : CertTree := (.conflictDup 1 3 7 9)
theorem t142423_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,9,3,11,6,2] [] [] t142423 = true := by
  decide +kernel
def t142422 : CertTree := (.advance 6 8 t175979)
theorem t142422_ok : checkTreeNode 12 85 12 [1,4,10,0,7,11,9,3,0,6,2] [] [] t142422 = true := by
  dsimp only [t142422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175979_ok]
  decide +kernel
def t142421 : CertTree := (.advance 6 8 t175978)
theorem t142421_ok : checkTreeNode 12 85 12 [1,4,10,11,7,0,9,3,0,6,2] [] [] t142421 = true := by
  dsimp only [t142421, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175978_ok]
  decide +kernel
def t142420 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t142420_ok : checkTreeNode 12 85 12 [1,4,10,0,7,0,9,3,0,6,2] [11] [] t142420 = true := by
  decide +kernel
def t142419 : CertTree := (.conflictDup 5 7 8 11)
theorem t142419_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,10,3,11,6,2] [] [] t142419 = true := by
  decide +kernel
def t142418 : CertTree := (.branch false t175975 [(2,t175976),(8,t175977)])
theorem t142418_ok : checkTreeNode 12 85 12 [1,4,0,11,7,9,10,3,0,6,2] [] [] t142418 = true := by
  dsimp only [t142418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175975_ok,t175976_ok,t175977_ok]
  decide +kernel
def t142417 : CertTree := (.conflictDup 0 3 4 6)
theorem t142417_ok : checkTreeNode 12 85 12 [1,4,11,0,7,9,10,3,0,6,2] [] [] t142417 = true := by
  decide +kernel
def t142416 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t142416_ok : checkTreeNode 12 85 12 [1,4,0,0,7,9,10,3,0,6,2] [11] [] t142416 = true := by
  decide +kernel
def t142415 : CertTree := (.conflictDup 3 5 8 10)
theorem t142415_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,0,3,11,6,2] [] [] t142415 = true := by
  decide +kernel
def t142414 : CertTree := (.branch false t175972 [(2,t175973),(8,t175974)])
theorem t142414_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,11,3,0,6,2] [] [] t142414 = true := by
  dsimp only [t142414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175972_ok,t175973_ok,t175974_ok]
  decide +kernel
def t142413 : CertTree := (.conflictDup 0 3 4 6)
theorem t142413_ok : checkTreeNode 12 85 12 [1,4,11,10,7,9,0,3,0,6,2] [] [] t142413 = true := by
  decide +kernel
def t142412 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142412_ok : checkTreeNode 12 85 12 [1,4,0,10,7,9,0,3,0,6,2] [11] [] t142412 = true := by
  decide +kernel
def t142411 : CertTree := (.conflictDup 1 3 7 9)
theorem t142411_ok : checkTreeNode 12 85 12 [1,4,10,0,7,9,0,3,11,6,2] [] [] t142411 = true := by
  decide +kernel
def t142410 : CertTree := (.conflictDup 1 3 6 8)
theorem t142410_ok : checkTreeNode 12 85 12 [1,4,10,0,7,9,11,3,0,6,2] [] [] t142410 = true := by
  decide +kernel
def t142409 : CertTree := (.branch false t175969 [(6,t175970),(8,t175971)])
theorem t142409_ok : checkTreeNode 12 85 12 [1,4,10,11,7,9,0,3,0,6,2] [] [] t142409 = true := by
  dsimp only [t142409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175969_ok,t175970_ok,t175971_ok]
  decide +kernel
def t142408 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142408_ok : checkTreeNode 12 85 12 [1,4,10,0,7,9,0,3,0,6,2] [11] [] t142408 = true := by
  decide +kernel
def t142407 : CertTree := (.branch false t175966 [(2,t175967),(5,t175968)])
theorem t142407_ok : checkTreeNode 12 85 12 [1,4,0,9,7,0,10,3,11,6,2] [] [] t142407 = true := by
  dsimp only [t142407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175966_ok,t175967_ok,t175968_ok]
  decide +kernel
def t142406 : CertTree := (.branch false t175963 [(2,t175964),(8,t175965)])
theorem t142406_ok : checkTreeNode 12 85 12 [1,4,0,9,7,11,10,3,0,6,2] [] [] t142406 = true := by
  dsimp only [t142406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175963_ok,t175964_ok,t175965_ok]
  decide +kernel
def t142405 : CertTree := (.conflictDup 0 3 3 5)
theorem t142405_ok : checkTreeNode 12 85 12 [1,4,11,9,7,0,10,3,0,6,2] [] [] t142405 = true := by
  decide +kernel
def t142404 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t142404_ok : checkTreeNode 12 85 12 [1,4,0,9,7,0,10,3,0,6,2] [11] [] t142404 = true := by
  decide +kernel
def t142403 : CertTree := (.conflictDup 4 6 8 10)
theorem t142403_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,0,3,11,6,2] [] [] t142403 = true := by
  decide +kernel
def t142402 : CertTree := (.branch false t175960 [(2,t175961),(8,t175962)])
theorem t142402_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,11,3,0,6,2] [] [] t142402 = true := by
  dsimp only [t142402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175960_ok,t175961_ok,t175962_ok]
  decide +kernel
def t142401 : CertTree := (.conflictDup 0 3 3 5)
theorem t142401_ok : checkTreeNode 12 85 12 [1,4,11,9,7,10,0,3,0,6,2] [] [] t142401 = true := by
  decide +kernel
def t142400 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t142400_ok : checkTreeNode 12 85 12 [1,4,0,9,7,10,0,3,0,6,2] [11] [] t142400 = true := by
  decide +kernel
def t142399 : CertTree := (.conflictDup 2 4 8 11)
theorem t142399_ok : checkTreeNode 12 85 12 [1,4,10,9,7,0,0,3,11,6,2] [] [] t142399 = true := by
  decide +kernel
def t142398 : CertTree := (.conflictDup 1 3 6 8)
theorem t142398_ok : checkTreeNode 12 85 12 [1,4,10,9,7,0,11,3,0,6,2] [] [] t142398 = true := by
  decide +kernel
def t142397 : CertTree := (.branch false t175957 [(6,t175958),(8,t175959)])
theorem t142397_ok : checkTreeNode 12 85 12 [1,4,10,9,7,11,0,3,0,6,2] [] [] t142397 = true := by
  dsimp only [t142397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175957_ok,t175958_ok,t175959_ok]
  decide +kernel
def t142396 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t142396_ok : checkTreeNode 12 85 12 [1,4,10,9,7,0,0,3,0,6,2] [11] [] t142396 = true := by
  decide +kernel
def t142395 : CertTree := (.conflictDup 4 6 8 10)
theorem t142395_ok : checkTreeNode 12 85 12 [1,4,9,0,7,10,0,3,11,6,2] [] [] t142395 = true := by
  decide +kernel
def t142394 : CertTree := (.conflictDup 0 3 6 8)
theorem t142394_ok : checkTreeNode 12 85 12 [1,4,9,0,7,10,11,3,0,6,2] [] [] t142394 = true := by
  decide +kernel
def t142393 : CertTree := (.branch false t175954 [(6,t175955),(8,t175956)])
theorem t142393_ok : checkTreeNode 12 85 12 [1,4,9,11,7,10,0,3,0,6,2] [] [] t142393 = true := by
  dsimp only [t142393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175954_ok,t175955_ok,t175956_ok]
  decide +kernel
def t142392 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t142392_ok : checkTreeNode 12 85 12 [1,4,9,0,7,10,0,3,0,6,2] [11] [] t142392 = true := by
  decide +kernel
def t142391 : CertTree := (.conflictDup 2 4 8 11)
theorem t142391_ok : checkTreeNode 12 85 12 [1,4,9,10,7,0,0,3,11,6,2] [] [] t142391 = true := by
  decide +kernel
def t142390 : CertTree := (.conflictDup 0 3 6 8)
theorem t142390_ok : checkTreeNode 12 85 12 [1,4,9,10,7,0,11,3,0,6,2] [] [] t142390 = true := by
  decide +kernel
def t142389 : CertTree := (.branch false t175951 [(6,t175952),(8,t175953)])
theorem t142389_ok : checkTreeNode 12 85 12 [1,4,9,10,7,11,0,3,0,6,2] [] [] t142389 = true := by
  dsimp only [t142389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t175951_ok,t175952_ok,t175953_ok]
  decide +kernel
def t142388 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t142388_ok : checkTreeNode 12 85 12 [1,4,9,10,7,0,0,3,0,6,2] [11] [] t142388 = true := by
  decide +kernel
def t103405 : CertTree := (.branch false t142490 [(2,t142491),(3,t142492),(4,t142493),(8,t142494)])
theorem t103405_ok : checkTreeNode 12 85 11 [1,4,0,0,0,9,7,3,0,6,2] [] [] t103405 = true := by
  dsimp only [t103405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142490_ok,t142491_ok,t142492_ok,t142493_ok,t142494_ok]
  decide +kernel
def t103404 : CertTree := (.branch false t142485 [(2,t142486),(3,t142487),(5,t142488),(8,t142489)])
theorem t103404_ok : checkTreeNode 12 85 11 [1,4,0,0,9,0,7,3,0,6,2] [] [] t103404 = true := by
  dsimp only [t103404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142485_ok,t142486_ok,t142487_ok,t142488_ok,t142489_ok]
  decide +kernel
def t103403 : CertTree := (.branch false t142480 [(2,t142481),(4,t142482),(5,t142483),(8,t142484)])
theorem t103403_ok : checkTreeNode 12 85 11 [1,4,0,9,0,0,7,3,0,6,2] [] [] t103403 = true := by
  dsimp only [t103403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142480_ok,t142481_ok,t142482_ok,t142483_ok,t142484_ok]
  decide +kernel
def t103402 : CertTree := (.conflictDup 5 7 8 10)
theorem t103402_ok : checkTreeNode 12 85 11 [1,4,0,0,0,7,9,3,10,6,2] [] [] t103402 = true := by
  decide +kernel
def t103401 : CertTree := (.branch false t142476 [(2,t142477),(3,t142478),(8,t142479)])
theorem t103401_ok : checkTreeNode 12 85 11 [1,4,0,0,10,7,9,3,0,6,2] [] [] t103401 = true := by
  dsimp only [t103401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142476_ok,t142477_ok,t142478_ok,t142479_ok]
  decide +kernel
def t103400 : CertTree := (.branch false t142472 [(2,t142473),(4,t142474),(8,t142475)])
theorem t103400_ok : checkTreeNode 12 85 11 [1,4,0,10,0,7,9,3,0,6,2] [] [] t103400 = true := by
  dsimp only [t103400, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142472_ok,t142473_ok,t142474_ok,t142475_ok]
  decide +kernel
def t103399 : CertTree := (.branch false t142468 [(3,t142469),(4,t142470),(8,t142471)])
theorem t103399_ok : checkTreeNode 12 85 11 [1,4,10,0,0,7,9,3,0,6,2] [] [] t103399 = true := by
  dsimp only [t103399, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142468_ok,t142469_ok,t142470_ok,t142471_ok]
  decide +kernel
def t103398 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c44f34518828c2),(1,p 0x5cb4a04a4e3cd2c418820c2),(2,p 0x2e5a503cd24418820c2),(3,p 0x5a5234b1c318818c2),(1,p 0x162108)] [])
theorem t103398_ok : checkTreeNode 12 85 11 [1,4,0,0,0,7,9,3,0,6,2] [10] [] t103398 = true := by
  decide +kernel
def t103397 : CertTree := (.conflictDup 4 6 8 10)
theorem t103397_ok : checkTreeNode 12 85 11 [1,4,0,0,9,7,0,3,10,6,2] [] [] t103397 = true := by
  decide +kernel
def t103396 : CertTree := (.branch false t142464 [(2,t142465),(3,t142466),(8,t142467)])
theorem t103396_ok : checkTreeNode 12 85 11 [1,4,0,0,9,7,10,3,0,6,2] [] [] t103396 = true := by
  dsimp only [t103396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142464_ok,t142465_ok,t142466_ok,t142467_ok]
  decide +kernel
def t103395 : CertTree := (.branch false t142460 [(2,t142461),(6,t142462),(8,t142463)])
theorem t103395_ok : checkTreeNode 12 85 11 [1,4,0,10,9,7,0,3,0,6,2] [] [] t103395 = true := by
  dsimp only [t103395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142460_ok,t142461_ok,t142462_ok,t142463_ok]
  decide +kernel
def t103394 : CertTree := (.branch false t142456 [(3,t142457),(6,t142458),(8,t142459)])
theorem t103394_ok : checkTreeNode 12 85 11 [1,4,10,0,9,7,0,3,0,6,2] [] [] t103394 = true := by
  dsimp only [t103394, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142456_ok,t142457_ok,t142458_ok,t142459_ok]
  decide +kernel
def t103393 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t103393_ok : checkTreeNode 12 85 11 [1,4,0,0,9,7,0,3,0,6,2] [10] [] t103393 = true := by
  decide +kernel
def t103392 : CertTree := (.branch false t142452 [(2,t142453),(4,t142454),(6,t142455)])
theorem t103392_ok : checkTreeNode 12 85 11 [1,4,0,9,0,7,0,3,10,6,2] [] [] t103392 = true := by
  dsimp only [t103392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142452_ok,t142453_ok,t142454_ok,t142455_ok]
  decide +kernel
def t103391 : CertTree := (.branch false t142448 [(2,t142449),(4,t142450),(8,t142451)])
theorem t103391_ok : checkTreeNode 12 85 11 [1,4,0,9,0,7,10,3,0,6,2] [] [] t103391 = true := by
  dsimp only [t103391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142448_ok,t142449_ok,t142450_ok,t142451_ok]
  decide +kernel
def t103390 : CertTree := (.branch false t142444 [(2,t142445),(6,t142446),(8,t142447)])
theorem t103390_ok : checkTreeNode 12 85 11 [1,4,0,9,10,7,0,3,0,6,2] [] [] t103390 = true := by
  dsimp only [t103390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142444_ok,t142445_ok,t142446_ok,t142447_ok]
  decide +kernel
def t103389 : CertTree := (.branch false t142440 [(4,t142441),(6,t142442),(8,t142443)])
theorem t103389_ok : checkTreeNode 12 85 11 [1,4,10,9,0,7,0,3,0,6,2] [] [] t103389 = true := by
  dsimp only [t103389, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142440_ok,t142441_ok,t142442_ok,t142443_ok]
  decide +kernel
def t103388 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t103388_ok : checkTreeNode 12 85 11 [1,4,0,9,0,7,0,3,0,6,2] [10] [] t103388 = true := by
  decide +kernel
def t103387 : CertTree := (.conflictDup 1 3 7 9)
theorem t103387_ok : checkTreeNode 12 85 11 [1,4,9,0,0,7,0,3,10,6,2] [] [] t103387 = true := by
  decide +kernel
def t103386 : CertTree := (.conflictDup 1 3 6 8)
theorem t103386_ok : checkTreeNode 12 85 11 [1,4,9,0,0,7,10,3,0,6,2] [] [] t103386 = true := by
  decide +kernel
def t103385 : CertTree := (.branch false t142436 [(3,t142437),(6,t142438),(8,t142439)])
theorem t103385_ok : checkTreeNode 12 85 11 [1,4,9,0,10,7,0,3,0,6,2] [] [] t103385 = true := by
  dsimp only [t103385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142436_ok,t142437_ok,t142438_ok,t142439_ok]
  decide +kernel
def t103384 : CertTree := (.branch false t142432 [(4,t142433),(6,t142434),(8,t142435)])
theorem t103384_ok : checkTreeNode 12 85 11 [1,4,9,10,0,7,0,3,0,6,2] [] [] t103384 = true := by
  dsimp only [t103384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142432_ok,t142433_ok,t142434_ok,t142435_ok]
  decide +kernel
def t103383 : CertTree := (.dual 48 [(2,p 0xb96941724e62278c41852082902),(1,p 0xb96941320e61e68a41842082102),(2,p 0xb96941120e61e68841842082102),(3,p 0x1694911ce61a2908),(1,p 0x1ce7162108)] [])
theorem t103383_ok : checkTreeNode 12 85 11 [1,4,9,0,0,7,0,3,0,6,2] [10] [] t103383 = true := by
  decide +kernel
def t103382 : CertTree := (.dual 3 [(1,p 0x78c628b1c318818c2)] [])
theorem t103382_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,9,3,10,6,2] [] [] t103382 = true := by
  decide +kernel
def t103381 : CertTree := (.branch false t142428 [(2,t142429),(3,t142430),(8,t142431)])
theorem t103381_ok : checkTreeNode 12 85 11 [1,4,0,0,7,10,9,3,0,6,2] [] [] t103381 = true := by
  dsimp only [t103381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142428_ok,t142429_ok,t142430_ok,t142431_ok]
  decide +kernel
def t103380 : CertTree := (.branch false t142424 [(2,t142425),(5,t142426),(8,t142427)])
theorem t103380_ok : checkTreeNode 12 85 11 [1,4,0,10,7,0,9,3,0,6,2] [] [] t103380 = true := by
  dsimp only [t103380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142424_ok,t142425_ok,t142426_ok,t142427_ok]
  decide +kernel
def t103379 : CertTree := (.branch false t142420 [(3,t142421),(5,t142422),(8,t142423)])
theorem t103379_ok : checkTreeNode 12 85 11 [1,4,10,0,7,0,9,3,0,6,2] [] [] t103379 = true := by
  dsimp only [t103379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142420_ok,t142421_ok,t142422_ok,t142423_ok]
  decide +kernel
def t103378 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t103378_ok : checkTreeNode 12 85 11 [1,4,0,0,7,0,9,3,0,6,2] [10] [] t103378 = true := by
  decide +kernel
def t103377 : CertTree := (.conflictDup 4 6 8 10)
theorem t103377_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,0,3,10,6,2] [] [] t103377 = true := by
  decide +kernel
def t103376 : CertTree := (.branch false t142416 [(2,t142417),(3,t142418),(8,t142419)])
theorem t103376_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,10,3,0,6,2] [] [] t103376 = true := by
  dsimp only [t103376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142416_ok,t142417_ok,t142418_ok,t142419_ok]
  decide +kernel
def t103375 : CertTree := (.branch false t142412 [(2,t142413),(6,t142414),(8,t142415)])
theorem t103375_ok : checkTreeNode 12 85 11 [1,4,0,10,7,9,0,3,0,6,2] [] [] t103375 = true := by
  dsimp only [t103375, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142412_ok,t142413_ok,t142414_ok,t142415_ok]
  decide +kernel
def t103374 : CertTree := (.branch false t142408 [(3,t142409),(6,t142410),(8,t142411)])
theorem t103374_ok : checkTreeNode 12 85 11 [1,4,10,0,7,9,0,3,0,6,2] [] [] t103374 = true := by
  dsimp only [t103374, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142408_ok,t142409_ok,t142410_ok,t142411_ok]
  decide +kernel
def t103373 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t103373_ok : checkTreeNode 12 85 11 [1,4,0,0,7,9,0,3,0,6,2] [10] [] t103373 = true := by
  decide +kernel
def t103372 : CertTree := (.conflictDup 3 5 8 10)
theorem t103372_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,0,3,10,6,2] [] [] t103372 = true := by
  decide +kernel
def t103371 : CertTree := (.branch false t142404 [(2,t142405),(5,t142406),(8,t142407)])
theorem t103371_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,10,3,0,6,2] [] [] t103371 = true := by
  dsimp only [t103371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142404_ok,t142405_ok,t142406_ok,t142407_ok]
  decide +kernel
def t103370 : CertTree := (.branch false t142400 [(2,t142401),(6,t142402),(8,t142403)])
theorem t103370_ok : checkTreeNode 12 85 11 [1,4,0,9,7,10,0,3,0,6,2] [] [] t103370 = true := by
  dsimp only [t103370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142400_ok,t142401_ok,t142402_ok,t142403_ok]
  decide +kernel
def t103369 : CertTree := (.branch false t142396 [(5,t142397),(6,t142398),(8,t142399)])
theorem t103369_ok : checkTreeNode 12 85 11 [1,4,10,9,7,0,0,3,0,6,2] [] [] t103369 = true := by
  dsimp only [t103369, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142396_ok,t142397_ok,t142398_ok,t142399_ok]
  decide +kernel
def t103368 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t103368_ok : checkTreeNode 12 85 11 [1,4,0,9,7,0,0,3,0,6,2] [10] [] t103368 = true := by
  decide +kernel
def t103367 : CertTree := (.conflictDup 1 3 7 9)
theorem t103367_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,0,3,10,6,2] [] [] t103367 = true := by
  decide +kernel
def t103366 : CertTree := (.conflictDup 1 3 6 8)
theorem t103366_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,10,3,0,6,2] [] [] t103366 = true := by
  decide +kernel
def t103365 : CertTree := (.branch false t142392 [(3,t142393),(6,t142394),(8,t142395)])
theorem t103365_ok : checkTreeNode 12 85 11 [1,4,9,0,7,10,0,3,0,6,2] [] [] t103365 = true := by
  dsimp only [t103365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142392_ok,t142393_ok,t142394_ok,t142395_ok]
  decide +kernel
def t103364 : CertTree := (.branch false t142388 [(5,t142389),(6,t142390),(8,t142391)])
theorem t103364_ok : checkTreeNode 12 85 11 [1,4,9,10,7,0,0,3,0,6,2] [] [] t103364 = true := by
  dsimp only [t103364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t142388_ok,t142389_ok,t142390_ok,t142391_ok]
  decide +kernel
def t103363 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t103363_ok : checkTreeNode 12 85 11 [1,4,9,0,7,0,0,3,0,6,2] [10] [] t103363 = true := by
  decide +kernel
def t65393 : CertTree := (.dual 48 [(2,p 0x1344f34518828c2),(1,p 0x113cd2c418820c2),(2,p 0x113cd24418820c2),(3,p 0xf34b1c318818c2),(1,p 0x6962108)] [])
theorem t65393_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,7,3,9,6,2] [] [] t65393 = true := by
  decide +kernel
def t65392 : CertTree := (.advance 6 8 t103405)
theorem t65392_ok : checkTreeNode 12 85 10 [1,4,0,0,0,9,7,3,0,6,2] [] [] t65392 = true := by
  dsimp only [t65392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103405_ok]
  decide +kernel
def t65391 : CertTree := (.advance 6 8 t103404)
theorem t65391_ok : checkTreeNode 12 85 10 [1,4,0,0,9,0,7,3,0,6,2] [] [] t65391 = true := by
  dsimp only [t65391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103404_ok]
  decide +kernel
def t65390 : CertTree := (.advance 6 8 t103403)
theorem t65390_ok : checkTreeNode 12 85 10 [1,4,0,9,0,0,7,3,0,6,2] [] [] t65390 = true := by
  dsimp only [t65390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103403_ok]
  decide +kernel
def t65389 : CertTree := (.dual 2 [(1,p 0x4c94a06962108),(1,p 0x6962108)] [])
theorem t65389_ok : checkTreeNode 12 85 10 [1,4,9,0,0,0,7,3,0,6,2] [] [] t65389 = true := by
  decide +kernel
def t65388 : CertTree := (.dual 48 [(2,p 0x172d2816939344f34518828c2),(1,p 0x172d281293913cd2c418820c2),(2,p 0xb9694113cd24418820c2),(3,p 0x16948f34b1c318818c2),(1,p 0x6962108)] [])
theorem t65388_ok : checkTreeNode 12 85 10 [1,4,0,0,0,0,7,3,0,6,2] [9] [] t65388 = true := by
  decide +kernel
def t65387 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t65387_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,0,3,9,6,2] [] [] t65387 = true := by
  decide +kernel
def t65386 : CertTree := (.branch false t103398 [(2,t103399),(3,t103400),(4,t103401),(8,t103402)])
theorem t65386_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,9,3,0,6,2] [] [] t65386 = true := by
  dsimp only [t65386, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103398_ok,t103399_ok,t103400_ok,t103401_ok,t103402_ok]
  decide +kernel
def t65385 : CertTree := (.branch false t103393 [(2,t103394),(3,t103395),(6,t103396),(8,t103397)])
theorem t65385_ok : checkTreeNode 12 85 10 [1,4,0,0,9,7,0,3,0,6,2] [] [] t65385 = true := by
  dsimp only [t65385, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103393_ok,t103394_ok,t103395_ok,t103396_ok,t103397_ok]
  decide +kernel
def t65384 : CertTree := (.branch false t103388 [(2,t103389),(4,t103390),(6,t103391),(8,t103392)])
theorem t65384_ok : checkTreeNode 12 85 10 [1,4,0,9,0,7,0,3,0,6,2] [] [] t65384 = true := by
  dsimp only [t65384, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103388_ok,t103389_ok,t103390_ok,t103391_ok,t103392_ok]
  decide +kernel
def t65383 : CertTree := (.branch false t103383 [(3,t103384),(4,t103385),(6,t103386),(8,t103387)])
theorem t65383_ok : checkTreeNode 12 85 10 [1,4,9,0,0,7,0,3,0,6,2] [] [] t65383 = true := by
  dsimp only [t65383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103383_ok,t103384_ok,t103385_ok,t103386_ok,t103387_ok]
  decide +kernel
def t65382 : CertTree := (.dual 48 [(2,p 0x172d282e49cc44f34518828c2),(1,p 0x172d282641cc3cd2c418820c2),(2,p 0x172d282241cc3cd24418820c2),(3,p 0x2d292239cc34b1c318818c2),(1,p 0x1ce7162108)] [])
theorem t65382_ok : checkTreeNode 12 85 10 [1,4,0,0,0,7,0,3,0,6,2] [9] [] t65382 = true := by
  decide +kernel
def t65381 : CertTree := (.dual 3 [(1,p 0x2278c628b1c318818c2)] [])
theorem t65381_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,0,3,9,6,2] [] [] t65381 = true := by
  decide +kernel
def t65380 : CertTree := (.branch false t103378 [(2,t103379),(3,t103380),(5,t103381),(8,t103382)])
theorem t65380_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,9,3,0,6,2] [] [] t65380 = true := by
  dsimp only [t65380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103378_ok,t103379_ok,t103380_ok,t103381_ok,t103382_ok]
  decide +kernel
def t65379 : CertTree := (.branch false t103373 [(2,t103374),(3,t103375),(6,t103376),(8,t103377)])
theorem t65379_ok : checkTreeNode 12 85 10 [1,4,0,0,7,9,0,3,0,6,2] [] [] t65379 = true := by
  dsimp only [t65379, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103373_ok,t103374_ok,t103375_ok,t103376_ok,t103377_ok]
  decide +kernel
def t65378 : CertTree := (.branch false t103368 [(2,t103369),(5,t103370),(6,t103371),(8,t103372)])
theorem t65378_ok : checkTreeNode 12 85 10 [1,4,0,9,7,0,0,3,0,6,2] [] [] t65378 = true := by
  dsimp only [t65378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103368_ok,t103369_ok,t103370_ok,t103371_ok,t103372_ok]
  decide +kernel
def t65377 : CertTree := (.branch false t103363 [(3,t103364),(5,t103365),(6,t103366),(8,t103367)])
theorem t65377_ok : checkTreeNode 12 85 10 [1,4,9,0,7,0,0,3,0,6,2] [] [] t65377 = true := by
  dsimp only [t65377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t103363_ok,t103364_ok,t103365_ok,t103366_ok,t103367_ok]
  decide +kernel
def t65376 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t65376_ok : checkTreeNode 12 85 10 [1,4,0,0,7,0,0,3,0,6,2] [9] [] t65376 = true := by
  decide +kernel
def t35050 : CertTree := (.branch false t65388 [(2,t65389),(3,t65390),(4,t65391),(5,t65392),(8,t65393)])
theorem t35050_ok : checkTreeNode 12 85 9 [1,4,0,0,0,0,7,3,0,6,2] [] [] t35050 = true := by
  dsimp only [t35050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65388_ok,t65389_ok,t65390_ok,t65391_ok,t65392_ok,t65393_ok]
  decide +kernel
def t35049 : CertTree := (.branch false t65382 [(2,t65383),(3,t65384),(4,t65385),(6,t65386),(8,t65387)])
theorem t35049_ok : checkTreeNode 12 85 9 [1,4,0,0,0,7,0,3,0,6,2] [] [] t35049 = true := by
  dsimp only [t35049, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65382_ok,t65383_ok,t65384_ok,t65385_ok,t65386_ok,t65387_ok]
  decide +kernel
def t35048 : CertTree := (.branch false t65376 [(2,t65377),(3,t65378),(5,t65379),(6,t65380),(8,t65381)])
theorem t35048_ok : checkTreeNode 12 85 9 [1,4,0,0,7,0,0,3,0,6,2] [] [] t35048 = true := by
  dsimp only [t35048, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t65376_ok,t65377_ok,t65378_ok,t65379_ok,t65380_ok,t65381_ok]
  decide +kernel
def t17868 : CertTree := (.dual 48 [(2,p 0x5d72d282e49cc44f34518828c2),(1,p 0x5d72d282641cc3cd2c418820c2),(2,p 0x5d72d282241cc3cd24418820c2),(3,p 0x172d292239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t17868_ok : checkTreeNode 12 85 8 [1,5,0,0,0,4,0,3,0,0,2] [7] [] t17868 = true := by
  decide +kernel
def t17704 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t17704_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,0,3,7,6,2] [] [] t17704 = true := by
  decide +kernel
def t17703 : CertTree := (.advance 9 11 t35050)
theorem t17703_ok : checkTreeNode 12 85 8 [1,4,0,0,0,0,7,3,0,6,2] [] [] t17703 = true := by
  dsimp only [t17703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35050_ok]
  decide +kernel
def t17702 : CertTree := (.advance 9 11 t35049)
theorem t17702_ok : checkTreeNode 12 85 8 [1,4,0,0,0,7,0,3,0,6,2] [] [] t17702 = true := by
  dsimp only [t17702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35049_ok]
  decide +kernel
def t17701 : CertTree := (.advance 9 11 t35048)
theorem t17701_ok : checkTreeNode 12 85 8 [1,4,0,0,7,0,0,3,0,6,2] [] [] t17701 = true := by
  dsimp only [t17701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35048_ok]
  decide +kernel
end Pure12L85
