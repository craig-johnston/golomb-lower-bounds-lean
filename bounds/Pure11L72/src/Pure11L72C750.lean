import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t222610 : CertTree := (.conflictDup 0 4 6 10)
theorem t222610_ok : checkTreeNode 11 72 15 [1,3,14,6,10,11,9,8,5,2] [12] [] t222610 = true := by
  decide +kernel
def t222609 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222609_ok : checkTreeNode 11 72 15 [1,3,0,6,10,11,9,8,5,2] [14,12] [] t222609 = true := by
  decide +kernel
def t222608 : CertTree := (.conflictDup 1 4 6 9)
theorem t222608_ok : checkTreeNode 11 72 15 [1,3,14,6,11,9,10,8,5,2] [12] [] t222608 = true := by
  decide +kernel
def t222607 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t222607_ok : checkTreeNode 11 72 15 [1,3,0,6,11,9,10,8,5,2] [14,12] [] t222607 = true := by
  decide +kernel
def t212710 : CertTree := (.branch false t222609 [(2,t222610)])
theorem t212710_ok : checkTreeNode 11 72 14 [1,3,0,6,10,11,9,8,5,2] [12] [] t212710 = true := by
  dsimp only [t212710, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222609_ok,t222610_ok]
  decide +kernel
def t212709 : CertTree := (.branch false t222607 [(2,t222608)])
theorem t212709_ok : checkTreeNode 11 72 14 [1,3,0,6,11,9,10,8,5,2] [12] [] t212709 = true := by
  dsimp only [t212709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t222607_ok,t222608_ok]
  decide +kernel
def t212708 : CertTree := (.conflictDup 1 3 7 9)
theorem t212708_ok : checkTreeNode 11 72 14 [1,3,13,6,9,12,8,11,5,2] [10] [] t212708 = true := by
  decide +kernel
def t212707 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212707_ok : checkTreeNode 11 72 14 [1,3,0,6,9,12,8,11,5,2] [13,10] [] t212707 = true := by
  decide +kernel
def t212706 : CertTree := (.conflictDup 1 3 7 10)
theorem t212706_ok : checkTreeNode 11 72 14 [1,3,13,6,11,8,12,9,5,2] [10] [] t212706 = true := by
  decide +kernel
def t212705 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212705_ok : checkTreeNode 11 72 14 [1,3,0,6,11,8,12,9,5,2] [13,10] [] t212705 = true := by
  decide +kernel
def t212704 : CertTree := (.conflictDup 5 7 7 10)
theorem t212704_ok : checkTreeNode 11 72 14 [1,3,12,6,8,11,9,13,5,2] [10] [] t212704 = true := by
  decide +kernel
def t212703 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212703_ok : checkTreeNode 11 72 14 [1,3,12,6,8,11,9,0,5,2] [13,10] [] t212703 = true := by
  decide +kernel
def t212702 : CertTree := (.conflictDup 1 3 7 9)
theorem t212702_ok : checkTreeNode 11 72 14 [1,3,13,6,8,9,10,11,5,2] [12] [] t212702 = true := by
  decide +kernel
def t212701 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t212701_ok : checkTreeNode 11 72 14 [1,3,0,6,8,9,10,11,5,2] [13,12] [] t212701 = true := by
  decide +kernel
def t212700 : CertTree := (.conflictDup 2 4 7 9)
theorem t212700_ok : checkTreeNode 11 72 14 [1,3,12,6,8,9,10,13,5,2] [11] [] t212700 = true := by
  decide +kernel
def t212699 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t212699_ok : checkTreeNode 11 72 14 [1,3,12,6,8,9,10,0,5,2] [13,11] [] t212699 = true := by
  decide +kernel
def t193244 : CertTree := (.conflictDup 1 3 7 10)
theorem t193244_ok : checkTreeNode 11 72 13 [1,3,12,6,10,11,9,8,5,2] [] [] t193244 = true := by
  decide +kernel
def t193243 : CertTree := (.advance 7 9 t212710)
theorem t193243_ok : checkTreeNode 11 72 13 [1,3,0,6,10,11,9,8,5,2] [12] [] t193243 = true := by
  dsimp only [t193243, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212710_ok]
  decide +kernel
def t193242 : CertTree := (.conflictDup 1 3 7 10)
theorem t193242_ok : checkTreeNode 11 72 13 [1,3,12,6,11,9,10,8,5,2] [] [] t193242 = true := by
  decide +kernel
def t193241 : CertTree := (.advance 7 9 t212709)
theorem t193241_ok : checkTreeNode 11 72 13 [1,3,0,6,11,9,10,8,5,2] [12] [] t193241 = true := by
  dsimp only [t193241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212709_ok]
  decide +kernel
def t193240 : CertTree := (.conflictDup 3 5 6 8)
theorem t193240_ok : checkTreeNode 11 72 13 [1,3,0,6,12,9,10,8,5,2] [11] [] t193240 = true := by
  decide +kernel
def t193239 : CertTree := (.conflictDup 1 3 7 10)
theorem t193239_ok : checkTreeNode 11 72 13 [1,3,12,6,0,9,10,8,5,2] [11] [] t193239 = true := by
  decide +kernel
def t193238 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193238_ok : checkTreeNode 11 72 13 [1,3,0,6,0,9,10,8,5,2] [12,11] [] t193238 = true := by
  decide +kernel
def t193237 : CertTree := (.conflictDup 3 6 6 9)
theorem t193237_ok : checkTreeNode 11 72 13 [1,3,0,6,10,9,12,8,5,2] [11] [] t193237 = true := by
  decide +kernel
def t193236 : CertTree := (.conflictDup 1 3 7 10)
theorem t193236_ok : checkTreeNode 11 72 13 [1,3,12,6,10,9,0,8,5,2] [11] [] t193236 = true := by
  decide +kernel
def t193235 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193235_ok : checkTreeNode 11 72 13 [1,3,0,6,10,9,0,8,5,2] [12,11] [] t193235 = true := by
  decide +kernel
def t193234 : CertTree := (.conflictDup 4 6 6 8)
theorem t193234_ok : checkTreeNode 11 72 13 [1,3,0,6,11,9,12,8,5,2] [10] [] t193234 = true := by
  decide +kernel
def t193233 : CertTree := (.conflictDup 1 3 7 10)
theorem t193233_ok : checkTreeNode 11 72 13 [1,3,12,6,11,9,0,8,5,2] [10] [] t193233 = true := by
  decide +kernel
def t193232 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193232_ok : checkTreeNode 11 72 13 [1,3,0,6,11,9,0,8,5,2] [12,10] [] t193232 = true := by
  decide +kernel
def t193231 : CertTree := (.conflictDup 4 6 6 9)
theorem t193231_ok : checkTreeNode 11 72 13 [1,3,0,6,12,10,8,9,5,2] [11] [] t193231 = true := by
  decide +kernel
def t193230 : CertTree := (.conflictDup 0 3 7 10)
theorem t193230_ok : checkTreeNode 11 72 13 [1,3,12,6,0,10,8,9,5,2] [11] [] t193230 = true := by
  decide +kernel
def t193229 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193229_ok : checkTreeNode 11 72 13 [1,3,0,6,0,10,8,9,5,2] [12,11] [] t193229 = true := by
  decide +kernel
def t193228 : CertTree := (.conflictDup 4 6 7 10)
theorem t193228_ok : checkTreeNode 11 72 13 [1,3,0,6,10,9,8,12,5,2] [11] [] t193228 = true := by
  decide +kernel
def t193227 : CertTree := (.conflictDup 0 3 3 5)
theorem t193227_ok : checkTreeNode 11 72 13 [1,3,12,6,10,9,8,0,5,2] [11] [] t193227 = true := by
  decide +kernel
def t193226 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193226_ok : checkTreeNode 11 72 13 [1,3,0,6,10,9,8,0,5,2] [12,11] [] t193226 = true := by
  decide +kernel
def t193225 : CertTree := (.conflictDup 3 5 7 10)
theorem t193225_ok : checkTreeNode 11 72 13 [1,3,0,6,12,9,8,11,5,2] [10] [] t193225 = true := by
  decide +kernel
def t193224 : CertTree := (.conflictDup 2 4 7 10)
theorem t193224_ok : checkTreeNode 11 72 13 [1,3,12,6,0,9,8,11,5,2] [10] [] t193224 = true := by
  decide +kernel
def t193223 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193223_ok : checkTreeNode 11 72 13 [1,3,0,6,0,9,8,11,5,2] [12,10] [] t193223 = true := by
  decide +kernel
def t193222 : CertTree := (.conflictDup 4 6 7 10)
theorem t193222_ok : checkTreeNode 11 72 13 [1,3,0,6,9,10,8,12,5,2] [11] [] t193222 = true := by
  decide +kernel
def t193221 : CertTree := (.conflictDup 2 4 5 7)
theorem t193221_ok : checkTreeNode 11 72 13 [1,3,12,6,9,10,8,0,5,2] [11] [] t193221 = true := by
  decide +kernel
def t193220 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193220_ok : checkTreeNode 11 72 13 [1,3,0,6,9,10,8,0,5,2] [12,11] [] t193220 = true := by
  decide +kernel
def t193219 : CertTree := (.branch false t212707 [(2,t212708)])
theorem t193219_ok : checkTreeNode 11 72 13 [1,3,0,6,9,12,8,11,5,2] [10] [] t193219 = true := by
  dsimp only [t193219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212707_ok,t212708_ok]
  decide +kernel
def t193218 : CertTree := (.conflictDup 2 4 7 10)
theorem t193218_ok : checkTreeNode 11 72 13 [1,3,12,6,9,0,8,11,5,2] [10] [] t193218 = true := by
  decide +kernel
def t193217 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193217_ok : checkTreeNode 11 72 13 [1,3,0,6,9,0,8,11,5,2] [12,10] [] t193217 = true := by
  decide +kernel
def t193216 : CertTree := (.conflictDup 5 7 7 10)
theorem t193216_ok : checkTreeNode 11 72 13 [1,3,0,6,9,11,8,12,5,2] [10] [] t193216 = true := by
  decide +kernel
def t193215 : CertTree := (.conflictDup 1 3 3 5)
theorem t193215_ok : checkTreeNode 11 72 13 [1,3,12,6,9,11,8,0,5,2] [10] [] t193215 = true := by
  decide +kernel
def t193214 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193214_ok : checkTreeNode 11 72 13 [1,3,0,6,9,11,8,0,5,2] [12,10] [] t193214 = true := by
  decide +kernel
def t193213 : CertTree := (.conflictDup 3 5 7 9)
theorem t193213_ok : checkTreeNode 11 72 13 [1,3,0,6,11,10,8,12,5,2] [9] [] t193213 = true := by
  decide +kernel
def t193212 : CertTree := (.conflictDup 2 4 5 7)
theorem t193212_ok : checkTreeNode 11 72 13 [1,3,12,6,11,10,8,0,5,2] [9] [] t193212 = true := by
  decide +kernel
def t193211 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193211_ok : checkTreeNode 11 72 13 [1,3,0,6,11,10,8,0,5,2] [12,9] [] t193211 = true := by
  decide +kernel
def t193210 : CertTree := (.conflictDup 5 7 7 10)
theorem t193210_ok : checkTreeNode 11 72 13 [1,3,0,6,10,11,8,12,5,2] [9] [] t193210 = true := by
  decide +kernel
def t193209 : CertTree := (.conflictDup 1 4 4 6)
theorem t193209_ok : checkTreeNode 11 72 13 [1,3,12,6,10,11,8,0,5,2] [9] [] t193209 = true := by
  decide +kernel
def t193208 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193208_ok : checkTreeNode 11 72 13 [1,3,0,6,10,11,8,0,5,2] [12,9] [] t193208 = true := by
  decide +kernel
def t193207 : CertTree := (.conflictDup 3 6 6 10)
theorem t193207_ok : checkTreeNode 11 72 13 [1,3,0,6,12,8,10,9,5,2] [11] [] t193207 = true := by
  decide +kernel
def t193206 : CertTree := (.conflictDup 0 3 7 10)
theorem t193206_ok : checkTreeNode 11 72 13 [1,3,12,6,0,8,10,9,5,2] [11] [] t193206 = true := by
  decide +kernel
def t193205 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193205_ok : checkTreeNode 11 72 13 [1,3,0,6,0,8,10,9,5,2] [12,11] [] t193205 = true := by
  decide +kernel
def t193204 : CertTree := (.conflictDup 4 6 6 8)
theorem t193204_ok : checkTreeNode 11 72 13 [1,3,0,6,12,8,11,9,5,2] [10] [] t193204 = true := by
  decide +kernel
def t193203 : CertTree := (.conflictDup 0 3 7 10)
theorem t193203_ok : checkTreeNode 11 72 13 [1,3,12,6,0,8,11,9,5,2] [10] [] t193203 = true := by
  decide +kernel
def t193202 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193202_ok : checkTreeNode 11 72 13 [1,3,0,6,0,8,11,9,5,2] [12,10] [] t193202 = true := by
  decide +kernel
def t193201 : CertTree := (.branch false t212705 [(2,t212706)])
theorem t193201_ok : checkTreeNode 11 72 13 [1,3,0,6,11,8,12,9,5,2] [10] [] t193201 = true := by
  dsimp only [t193201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212705_ok,t212706_ok]
  decide +kernel
def t193200 : CertTree := (.conflictDup 0 3 7 10)
theorem t193200_ok : checkTreeNode 11 72 13 [1,3,12,6,11,8,0,9,5,2] [10] [] t193200 = true := by
  decide +kernel
def t193199 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193199_ok : checkTreeNode 11 72 13 [1,3,0,6,11,8,0,9,5,2] [12,10] [] t193199 = true := by
  decide +kernel
def t193198 : CertTree := (.conflictDup 5 7 7 9)
theorem t193198_ok : checkTreeNode 11 72 13 [1,3,0,6,10,8,9,12,5,2] [11] [] t193198 = true := by
  decide +kernel
def t193197 : CertTree := (.conflictDup 2 4 4 6)
theorem t193197_ok : checkTreeNode 11 72 13 [1,3,12,6,10,8,9,0,5,2] [11] [] t193197 = true := by
  decide +kernel
def t193196 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193196_ok : checkTreeNode 11 72 13 [1,3,0,6,10,8,9,0,5,2] [12,11] [] t193196 = true := by
  decide +kernel
def t193195 : CertTree := (.conflictDup 3 5 7 10)
theorem t193195_ok : checkTreeNode 11 72 13 [1,3,0,6,12,8,9,11,5,2] [10] [] t193195 = true := by
  decide +kernel
def t193194 : CertTree := (.conflictDup 2 4 7 10)
theorem t193194_ok : checkTreeNode 11 72 13 [1,3,12,6,0,8,9,11,5,2] [10] [] t193194 = true := by
  decide +kernel
def t193193 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t193193_ok : checkTreeNode 11 72 13 [1,3,0,6,0,8,9,11,5,2] [12,10] [] t193193 = true := by
  decide +kernel
def t193192 : CertTree := (.conflictDup 4 6 7 9)
theorem t193192_ok : checkTreeNode 11 72 13 [1,3,0,6,9,8,10,12,5,2] [11] [] t193192 = true := by
  decide +kernel
def t193191 : CertTree := (.conflictDup 2 4 5 7)
theorem t193191_ok : checkTreeNode 11 72 13 [1,3,12,6,9,8,10,0,5,2] [11] [] t193191 = true := by
  decide +kernel
def t193190 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193190_ok : checkTreeNode 11 72 13 [1,3,0,6,9,8,10,0,5,2] [12,11] [] t193190 = true := by
  decide +kernel
def t193189 : CertTree := (.conflictDup 3 6 6 8)
theorem t193189_ok : checkTreeNode 11 72 13 [1,3,0,6,9,8,12,11,5,2] [10] [] t193189 = true := by
  decide +kernel
def t193188 : CertTree := (.conflictDup 2 4 7 10)
theorem t193188_ok : checkTreeNode 11 72 13 [1,3,12,6,9,8,0,11,5,2] [10] [] t193188 = true := by
  decide +kernel
def t193187 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193187_ok : checkTreeNode 11 72 13 [1,3,0,6,9,8,0,11,5,2] [12,10] [] t193187 = true := by
  decide +kernel
def t193186 : CertTree := (.conflictDup 5 7 7 10)
theorem t193186_ok : checkTreeNode 11 72 13 [1,3,0,6,9,8,11,12,5,2] [10] [] t193186 = true := by
  decide +kernel
def t193185 : CertTree := (.conflictDup 1 3 3 5)
theorem t193185_ok : checkTreeNode 11 72 13 [1,3,12,6,9,8,11,0,5,2] [10] [] t193185 = true := by
  decide +kernel
def t193184 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193184_ok : checkTreeNode 11 72 13 [1,3,0,6,9,8,11,0,5,2] [12,10] [] t193184 = true := by
  decide +kernel
def t193183 : CertTree := (.conflictDup 4 6 7 10)
theorem t193183_ok : checkTreeNode 11 72 13 [1,3,0,6,11,8,10,12,5,2] [9] [] t193183 = true := by
  decide +kernel
def t193182 : CertTree := (.conflictDup 2 4 5 7)
theorem t193182_ok : checkTreeNode 11 72 13 [1,3,12,6,11,8,10,0,5,2] [9] [] t193182 = true := by
  decide +kernel
def t193181 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193181_ok : checkTreeNode 11 72 13 [1,3,0,6,11,8,10,0,5,2] [12,9] [] t193181 = true := by
  decide +kernel
def t193180 : CertTree := (.conflictDup 3 6 6 10)
theorem t193180_ok : checkTreeNode 11 72 13 [1,3,0,6,8,12,9,10,5,2] [11] [] t193180 = true := by
  decide +kernel
def t193179 : CertTree := (.conflictDup 1 3 7 9)
theorem t193179_ok : checkTreeNode 11 72 13 [1,3,12,6,8,0,9,10,5,2] [11] [] t193179 = true := by
  decide +kernel
def t193178 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193178_ok : checkTreeNode 11 72 13 [1,3,0,6,8,0,9,10,5,2] [12,11] [] t193178 = true := by
  decide +kernel
def t193177 : CertTree := (.conflictDup 5 7 7 10)
theorem t193177_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,9,12,5,2] [11] [] t193177 = true := by
  decide +kernel
def t193176 : CertTree := (.conflictDup 2 4 4 6)
theorem t193176_ok : checkTreeNode 11 72 13 [1,3,12,6,8,10,9,0,5,2] [11] [] t193176 = true := by
  decide +kernel
def t193175 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193175_ok : checkTreeNode 11 72 13 [1,3,0,6,8,10,9,0,5,2] [12,11] [] t193175 = true := by
  decide +kernel
def t193174 : CertTree := (.conflictDup 4 6 6 8)
theorem t193174_ok : checkTreeNode 11 72 13 [1,3,0,6,8,12,9,11,5,2] [10] [] t193174 = true := by
  decide +kernel
def t193173 : CertTree := (.conflictDup 2 4 7 10)
theorem t193173_ok : checkTreeNode 11 72 13 [1,3,12,6,8,0,9,11,5,2] [10] [] t193173 = true := by
  decide +kernel
def t193172 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t193172_ok : checkTreeNode 11 72 13 [1,3,0,6,8,0,9,11,5,2] [12,10] [] t193172 = true := by
  decide +kernel
def t193171 : CertTree := (.conflictDup 4 6 7 10)
theorem t193171_ok : checkTreeNode 11 72 13 [1,3,0,6,8,11,9,12,5,2] [10] [] t193171 = true := by
  decide +kernel
def t193170 : CertTree := (.branch false t212703 [(7,t212704)])
theorem t193170_ok : checkTreeNode 11 72 13 [1,3,12,6,8,11,9,0,5,2] [10] [] t193170 = true := by
  dsimp only [t193170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212703_ok,t212704_ok]
  decide +kernel
def t193169 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193169_ok : checkTreeNode 11 72 13 [1,3,0,6,8,11,9,0,5,2] [12,10] [] t193169 = true := by
  decide +kernel
def t193168 : CertTree := (.conflictDup 2 4 7 10)
theorem t193168_ok : checkTreeNode 11 72 13 [1,3,12,6,8,9,10,11,5,2] [] [] t193168 = true := by
  decide +kernel
def t193167 : CertTree := (.branch false t212701 [(2,t212702)])
theorem t193167_ok : checkTreeNode 11 72 13 [1,3,0,6,8,9,10,11,5,2] [12] [] t193167 = true := by
  dsimp only [t193167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212701_ok,t212702_ok]
  decide +kernel
def t193166 : CertTree := (.conflictDup 5 7 7 10)
theorem t193166_ok : checkTreeNode 11 72 13 [1,3,0,6,8,9,10,12,5,2] [11] [] t193166 = true := by
  decide +kernel
def t193165 : CertTree := (.branch false t212699 [(7,t212700)])
theorem t193165_ok : checkTreeNode 11 72 13 [1,3,12,6,8,9,10,0,5,2] [11] [] t193165 = true := by
  dsimp only [t193165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t212699_ok,t212700_ok]
  decide +kernel
def t193164 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193164_ok : checkTreeNode 11 72 13 [1,3,0,6,8,9,10,0,5,2] [12,11] [] t193164 = true := by
  decide +kernel
def t193163 : CertTree := (.conflictDup 3 6 6 8)
theorem t193163_ok : checkTreeNode 11 72 13 [1,3,0,6,8,9,12,11,5,2] [10] [] t193163 = true := by
  decide +kernel
def t193162 : CertTree := (.conflictDup 2 4 7 10)
theorem t193162_ok : checkTreeNode 11 72 13 [1,3,12,6,8,9,0,11,5,2] [10] [] t193162 = true := by
  decide +kernel
def t193161 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t193161_ok : checkTreeNode 11 72 13 [1,3,0,6,8,9,0,11,5,2] [12,10] [] t193161 = true := by
  decide +kernel
def t193160 : CertTree := (.conflictDup 4 6 7 9)
theorem t193160_ok : checkTreeNode 11 72 13 [1,3,0,6,8,9,11,12,5,2] [10] [] t193160 = true := by
  decide +kernel
def t193159 : CertTree := (.dual 3 [(1,p 0x5210)] [])
theorem t193159_ok : checkTreeNode 11 72 13 [1,3,12,6,8,9,11,0,5,2] [10] [] t193159 = true := by
  decide +kernel
def t193158 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193158_ok : checkTreeNode 11 72 13 [1,3,0,6,8,9,11,0,5,2] [12,10] [] t193158 = true := by
  decide +kernel
def t193157 : CertTree := (.conflictDup 4 6 7 10)
theorem t193157_ok : checkTreeNode 11 72 13 [1,3,0,6,8,11,10,12,5,2] [9] [] t193157 = true := by
  decide +kernel
def t193156 : CertTree := (.conflictDup 1 4 5 7)
theorem t193156_ok : checkTreeNode 11 72 13 [1,3,12,6,8,11,10,0,5,2] [9] [] t193156 = true := by
  decide +kernel
def t193155 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t193155_ok : checkTreeNode 11 72 13 [1,3,0,6,8,11,10,0,5,2] [12,9] [] t193155 = true := by
  decide +kernel
def t164172 : CertTree := (.conflictDup 3 5 6 8)
theorem t164172_ok : checkTreeNode 11 72 12 [1,3,0,6,11,10,9,8,5,2] [] [] t164172 = true := by
  decide +kernel
def t164171 : CertTree := (.conflictDup 0 3 7 10)
theorem t164171_ok : checkTreeNode 11 72 12 [1,3,11,6,0,10,9,8,5,2] [] [] t164171 = true := by
  decide +kernel
def t164170 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t164170_ok : checkTreeNode 11 72 12 [1,3,0,6,0,10,9,8,5,2] [11] [] t164170 = true := by
  decide +kernel
def t164169 : CertTree := (.branch false t193243 [(2,t193244)])
theorem t164169_ok : checkTreeNode 11 72 12 [1,3,0,6,10,11,9,8,5,2] [] [] t164169 = true := by
  dsimp only [t164169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193243_ok,t193244_ok]
  decide +kernel
def t164168 : CertTree := (.conflictDup 0 3 7 10)
theorem t164168_ok : checkTreeNode 11 72 12 [1,3,11,6,10,0,9,8,5,2] [] [] t164168 = true := by
  decide +kernel
def t164167 : CertTree := (.dual 6 [(1,p 0x1e318a24418820c2)] [])
theorem t164167_ok : checkTreeNode 11 72 12 [1,3,0,6,10,0,9,8,5,2] [11] [] t164167 = true := by
  decide +kernel
def t164166 : CertTree := (.branch false t193241 [(2,t193242)])
theorem t164166_ok : checkTreeNode 11 72 12 [1,3,0,6,11,9,10,8,5,2] [] [] t164166 = true := by
  dsimp only [t164166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193241_ok,t193242_ok]
  decide +kernel
def t164165 : CertTree := (.conflictDup 0 3 7 10)
theorem t164165_ok : checkTreeNode 11 72 12 [1,3,11,6,0,9,10,8,5,2] [] [] t164165 = true := by
  decide +kernel
def t164164 : CertTree := (.branch false t193238 [(2,t193239),(4,t193240)])
theorem t164164_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,10,8,5,2] [11] [] t164164 = true := by
  dsimp only [t164164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193238_ok,t193239_ok,t193240_ok]
  decide +kernel
def t164163 : CertTree := (.conflictDup 4 6 6 8)
theorem t164163_ok : checkTreeNode 11 72 12 [1,3,0,6,10,9,11,8,5,2] [] [] t164163 = true := by
  decide +kernel
def t164162 : CertTree := (.conflictDup 0 3 7 10)
theorem t164162_ok : checkTreeNode 11 72 12 [1,3,11,6,10,9,0,8,5,2] [] [] t164162 = true := by
  decide +kernel
def t164161 : CertTree := (.branch false t193235 [(2,t193236),(6,t193237)])
theorem t164161_ok : checkTreeNode 11 72 12 [1,3,0,6,10,9,0,8,5,2] [11] [] t164161 = true := by
  dsimp only [t164161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193235_ok,t193236_ok,t193237_ok]
  decide +kernel
def t164160 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t164160_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,11,8,5,2] [10] [] t164160 = true := by
  decide +kernel
def t164159 : CertTree := (.branch false t193232 [(2,t193233),(6,t193234)])
theorem t164159_ok : checkTreeNode 11 72 12 [1,3,0,6,11,9,0,8,5,2] [10] [] t164159 = true := by
  dsimp only [t164159, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193232_ok,t193233_ok,t193234_ok]
  decide +kernel
def t164158 : CertTree := (.conflictDup 0 3 7 10)
theorem t164158_ok : checkTreeNode 11 72 12 [1,3,11,6,0,9,0,8,5,2] [10] [] t164158 = true := by
  decide +kernel
def t164157 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t164157_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,0,8,5,2] [11,10] [] t164157 = true := by
  decide +kernel
def t164156 : CertTree := (.conflictDup 3 5 6 8)
theorem t164156_ok : checkTreeNode 11 72 12 [1,3,0,6,11,10,8,9,5,2] [] [] t164156 = true := by
  decide +kernel
def t164155 : CertTree := (.conflictDup 1 3 7 9)
theorem t164155_ok : checkTreeNode 11 72 12 [1,3,11,6,0,10,8,9,5,2] [] [] t164155 = true := by
  decide +kernel
def t164154 : CertTree := (.branch false t193229 [(2,t193230),(4,t193231)])
theorem t164154_ok : checkTreeNode 11 72 12 [1,3,0,6,0,10,8,9,5,2] [11] [] t164154 = true := by
  dsimp only [t164154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193229_ok,t193230_ok,t193231_ok]
  decide +kernel
def t164153 : CertTree := (.conflictDup 3 5 7 9)
theorem t164153_ok : checkTreeNode 11 72 12 [1,3,0,6,10,9,8,11,5,2] [] [] t164153 = true := by
  decide +kernel
def t164152 : CertTree := (.conflictDup 2 4 5 7)
theorem t164152_ok : checkTreeNode 11 72 12 [1,3,11,6,10,9,8,0,5,2] [] [] t164152 = true := by
  decide +kernel
def t164151 : CertTree := (.branch false t193226 [(2,t193227),(7,t193228)])
theorem t164151_ok : checkTreeNode 11 72 12 [1,3,0,6,10,9,8,0,5,2] [11] [] t164151 = true := by
  dsimp only [t164151, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193226_ok,t193227_ok,t193228_ok]
  decide +kernel
def t164150 : CertTree := (.conflictDup 2 4 7 9)
theorem t164150_ok : checkTreeNode 11 72 12 [1,3,10,6,0,9,8,11,5,2] [] [] t164150 = true := by
  decide +kernel
def t164149 : CertTree := (.conflictDup 3 5 5 7)
theorem t164149_ok : checkTreeNode 11 72 12 [1,3,10,6,11,9,8,0,5,2] [] [] t164149 = true := by
  decide +kernel
def t164148 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t164148_ok : checkTreeNode 11 72 12 [1,3,10,6,0,9,8,0,5,2] [11] [] t164148 = true := by
  decide +kernel
def t164147 : CertTree := (.branch false t193223 [(2,t193224),(4,t193225)])
theorem t164147_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,8,11,5,2] [10] [] t164147 = true := by
  dsimp only [t164147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193223_ok,t193224_ok,t193225_ok]
  decide +kernel
def t164146 : CertTree := (.conflictDup 3 5 5 7)
theorem t164146_ok : checkTreeNode 11 72 12 [1,3,0,6,11,9,8,0,5,2] [10] [] t164146 = true := by
  decide +kernel
def t164145 : CertTree := (.conflictDup 2 4 5 7)
theorem t164145_ok : checkTreeNode 11 72 12 [1,3,11,6,0,9,8,0,5,2] [10] [] t164145 = true := by
  decide +kernel
def t164144 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164144_ok : checkTreeNode 11 72 12 [1,3,0,6,0,9,8,0,5,2] [11,10] [] t164144 = true := by
  decide +kernel
def t164143 : CertTree := (.conflictDup 5 7 7 10)
theorem t164143_ok : checkTreeNode 11 72 12 [1,3,0,6,9,10,8,11,5,2] [] [] t164143 = true := by
  decide +kernel
def t164142 : CertTree := (.conflictDup 0 3 3 5)
theorem t164142_ok : checkTreeNode 11 72 12 [1,3,11,6,9,10,8,0,5,2] [] [] t164142 = true := by
  decide +kernel
def t164141 : CertTree := (.branch false t193220 [(2,t193221),(7,t193222)])
theorem t164141_ok : checkTreeNode 11 72 12 [1,3,0,6,9,10,8,0,5,2] [11] [] t164141 = true := by
  dsimp only [t164141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193220_ok,t193221_ok,t193222_ok]
  decide +kernel
def t164140 : CertTree := (.conflictDup 2 4 7 9)
theorem t164140_ok : checkTreeNode 11 72 12 [1,3,10,6,9,0,8,11,5,2] [] [] t164140 = true := by
  decide +kernel
def t164139 : CertTree := (.conflictDup 1 4 5 7)
theorem t164139_ok : checkTreeNode 11 72 12 [1,3,10,6,9,11,8,0,5,2] [] [] t164139 = true := by
  decide +kernel
def t164138 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t164138_ok : checkTreeNode 11 72 12 [1,3,10,6,9,0,8,0,5,2] [11] [] t164138 = true := by
  decide +kernel
def t164137 : CertTree := (.branch false t193217 [(2,t193218),(5,t193219)])
theorem t164137_ok : checkTreeNode 11 72 12 [1,3,0,6,9,0,8,11,5,2] [10] [] t164137 = true := by
  dsimp only [t164137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193217_ok,t193218_ok,t193219_ok]
  decide +kernel
def t164136 : CertTree := (.branch false t193214 [(2,t193215),(7,t193216)])
theorem t164136_ok : checkTreeNode 11 72 12 [1,3,0,6,9,11,8,0,5,2] [10] [] t164136 = true := by
  dsimp only [t164136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193214_ok,t193215_ok,t193216_ok]
  decide +kernel
def t164135 : CertTree := (.conflictDup 0 3 3 5)
theorem t164135_ok : checkTreeNode 11 72 12 [1,3,11,6,9,0,8,0,5,2] [10] [] t164135 = true := by
  decide +kernel
def t164134 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164134_ok : checkTreeNode 11 72 12 [1,3,0,6,9,0,8,0,5,2] [11,10] [] t164134 = true := by
  decide +kernel
def t164133 : CertTree := (.conflictDup 1 4 7 10)
theorem t164133_ok : checkTreeNode 11 72 12 [1,3,9,6,10,0,8,11,5,2] [] [] t164133 = true := by
  decide +kernel
def t164132 : CertTree := (.conflictDup 0 4 5 7)
theorem t164132_ok : checkTreeNode 11 72 12 [1,3,9,6,10,11,8,0,5,2] [] [] t164132 = true := by
  decide +kernel
def t164131 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t164131_ok : checkTreeNode 11 72 12 [1,3,9,6,10,0,8,0,5,2] [11] [] t164131 = true := by
  decide +kernel
def t164130 : CertTree := (.conflictDup 5 7 7 10)
theorem t164130_ok : checkTreeNode 11 72 12 [1,3,0,6,0,10,8,11,5,2] [9] [] t164130 = true := by
  decide +kernel
def t164129 : CertTree := (.branch false t193211 [(2,t193212),(7,t193213)])
theorem t164129_ok : checkTreeNode 11 72 12 [1,3,0,6,11,10,8,0,5,2] [9] [] t164129 = true := by
  dsimp only [t164129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193211_ok,t193212_ok,t193213_ok]
  decide +kernel
def t164128 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t164128_ok : checkTreeNode 11 72 12 [1,3,11,6,0,10,8,0,5,2] [9] [] t164128 = true := by
  decide +kernel
def t164127 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164127_ok : checkTreeNode 11 72 12 [1,3,0,6,0,10,8,0,5,2] [11,9] [] t164127 = true := by
  decide +kernel
def t164126 : CertTree := (.conflictDup 3 5 7 9)
theorem t164126_ok : checkTreeNode 11 72 12 [1,3,0,6,10,0,8,11,5,2] [9] [] t164126 = true := by
  decide +kernel
def t164125 : CertTree := (.branch false t193208 [(2,t193209),(7,t193210)])
theorem t164125_ok : checkTreeNode 11 72 12 [1,3,0,6,10,11,8,0,5,2] [9] [] t164125 = true := by
  dsimp only [t164125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193208_ok,t193209_ok,t193210_ok]
  decide +kernel
def t164124 : CertTree := (.dual 6 [(1,p 0x2a520e3c73143188)] [])
theorem t164124_ok : checkTreeNode 11 72 12 [1,3,11,6,10,0,8,0,5,2] [9] [] t164124 = true := by
  decide +kernel
def t164123 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164123_ok : checkTreeNode 11 72 12 [1,3,0,6,10,0,8,0,5,2] [11,9] [] t164123 = true := by
  decide +kernel
def t164122 : CertTree := (.conflictDup 4 6 6 8)
theorem t164122_ok : checkTreeNode 11 72 12 [1,3,0,6,11,8,10,9,5,2] [] [] t164122 = true := by
  decide +kernel
def t164121 : CertTree := (.conflictDup 1 3 7 9)
theorem t164121_ok : checkTreeNode 11 72 12 [1,3,11,6,0,8,10,9,5,2] [] [] t164121 = true := by
  decide +kernel
def t164120 : CertTree := (.branch false t193205 [(2,t193206),(4,t193207)])
theorem t164120_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,10,9,5,2] [11] [] t164120 = true := by
  dsimp only [t164120, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193205_ok,t193206_ok,t193207_ok]
  decide +kernel
def t164119 : CertTree := (.branch false t193202 [(2,t193203),(4,t193204)])
theorem t164119_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,11,9,5,2] [10] [] t164119 = true := by
  dsimp only [t164119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193202_ok,t193203_ok,t193204_ok]
  decide +kernel
def t164118 : CertTree := (.branch false t193199 [(2,t193200),(6,t193201)])
theorem t164118_ok : checkTreeNode 11 72 12 [1,3,0,6,11,8,0,9,5,2] [10] [] t164118 = true := by
  dsimp only [t164118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193199_ok,t193200_ok,t193201_ok]
  decide +kernel
def t164117 : CertTree := (.conflictDup 1 3 7 9)
theorem t164117_ok : checkTreeNode 11 72 12 [1,3,11,6,0,8,0,9,5,2] [10] [] t164117 = true := by
  decide +kernel
def t164116 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t164116_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,0,9,5,2] [11,10] [] t164116 = true := by
  decide +kernel
def t164115 : CertTree := (.conflictDup 4 6 7 10)
theorem t164115_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,9,11,5,2] [] [] t164115 = true := by
  decide +kernel
def t164114 : CertTree := (.conflictDup 2 4 5 7)
theorem t164114_ok : checkTreeNode 11 72 12 [1,3,11,6,10,8,9,0,5,2] [] [] t164114 = true := by
  decide +kernel
def t164113 : CertTree := (.branch false t193196 [(2,t193197),(7,t193198)])
theorem t164113_ok : checkTreeNode 11 72 12 [1,3,0,6,10,8,9,0,5,2] [11] [] t164113 = true := by
  dsimp only [t164113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193196_ok,t193197_ok,t193198_ok]
  decide +kernel
def t164112 : CertTree := (.conflictDup 2 4 7 9)
theorem t164112_ok : checkTreeNode 11 72 12 [1,3,10,6,0,8,9,11,5,2] [] [] t164112 = true := by
  decide +kernel
def t164111 : CertTree := (.conflictDup 3 5 5 7)
theorem t164111_ok : checkTreeNode 11 72 12 [1,3,10,6,11,8,9,0,5,2] [] [] t164111 = true := by
  decide +kernel
def t164110 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t164110_ok : checkTreeNode 11 72 12 [1,3,10,6,0,8,9,0,5,2] [11] [] t164110 = true := by
  decide +kernel
def t164109 : CertTree := (.branch false t193193 [(2,t193194),(4,t193195)])
theorem t164109_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,9,11,5,2] [10] [] t164109 = true := by
  dsimp only [t164109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193193_ok,t193194_ok,t193195_ok]
  decide +kernel
def t164108 : CertTree := (.conflictDup 3 5 5 7)
theorem t164108_ok : checkTreeNode 11 72 12 [1,3,0,6,11,8,9,0,5,2] [10] [] t164108 = true := by
  decide +kernel
def t164107 : CertTree := (.conflictDup 2 4 5 7)
theorem t164107_ok : checkTreeNode 11 72 12 [1,3,11,6,0,8,9,0,5,2] [10] [] t164107 = true := by
  decide +kernel
def t164106 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164106_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,9,0,5,2] [11,10] [] t164106 = true := by
  decide +kernel
def t164105 : CertTree := (.conflictDup 5 7 7 10)
theorem t164105_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,10,11,5,2] [] [] t164105 = true := by
  decide +kernel
def t164104 : CertTree := (.conflictDup 2 4 4 6)
theorem t164104_ok : checkTreeNode 11 72 12 [1,3,11,6,9,8,10,0,5,2] [] [] t164104 = true := by
  decide +kernel
def t164103 : CertTree := (.branch false t193190 [(2,t193191),(7,t193192)])
theorem t164103_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,10,0,5,2] [11] [] t164103 = true := by
  dsimp only [t164103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193190_ok,t193191_ok,t193192_ok]
  decide +kernel
def t164102 : CertTree := (.conflictDup 2 4 7 9)
theorem t164102_ok : checkTreeNode 11 72 12 [1,3,10,6,9,8,0,11,5,2] [] [] t164102 = true := by
  decide +kernel
def t164101 : CertTree := (.conflictDup 1 4 5 7)
theorem t164101_ok : checkTreeNode 11 72 12 [1,3,10,6,9,8,11,0,5,2] [] [] t164101 = true := by
  decide +kernel
def t164100 : CertTree := (.dual 5 [(1,p 0x153c739839ca),(1,p 0x99e39cc)] [])
theorem t164100_ok : checkTreeNode 11 72 12 [1,3,10,6,9,8,0,0,5,2] [11] [] t164100 = true := by
  decide +kernel
def t164099 : CertTree := (.branch false t193187 [(2,t193188),(6,t193189)])
theorem t164099_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,0,11,5,2] [10] [] t164099 = true := by
  dsimp only [t164099, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193187_ok,t193188_ok,t193189_ok]
  decide +kernel
def t164098 : CertTree := (.branch false t193184 [(2,t193185),(7,t193186)])
theorem t164098_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,11,0,5,2] [10] [] t164098 = true := by
  dsimp only [t164098, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193184_ok,t193185_ok,t193186_ok]
  decide +kernel
def t164097 : CertTree := (.conflictDup 2 4 4 6)
theorem t164097_ok : checkTreeNode 11 72 12 [1,3,11,6,9,8,0,0,5,2] [10] [] t164097 = true := by
  decide +kernel
def t164096 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164096_ok : checkTreeNode 11 72 12 [1,3,0,6,9,8,0,0,5,2] [11,10] [] t164096 = true := by
  decide +kernel
def t164095 : CertTree := (.conflictDup 5 7 7 10)
theorem t164095_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,10,11,5,2] [9] [] t164095 = true := by
  decide +kernel
def t164094 : CertTree := (.branch false t193181 [(2,t193182),(7,t193183)])
theorem t164094_ok : checkTreeNode 11 72 12 [1,3,0,6,11,8,10,0,5,2] [9] [] t164094 = true := by
  dsimp only [t164094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193181_ok,t193182_ok,t193183_ok]
  decide +kernel
def t164093 : CertTree := (.dual 4 [(1,p 0x1521071a3148)] [])
theorem t164093_ok : checkTreeNode 11 72 12 [1,3,11,6,0,8,10,0,5,2] [9] [] t164093 = true := by
  decide +kernel
def t164092 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t164092_ok : checkTreeNode 11 72 12 [1,3,0,6,0,8,10,0,5,2] [11,9] [] t164092 = true := by
  decide +kernel
def t164091 : CertTree := (.conflictDup 4 6 6 8)
theorem t164091_ok : checkTreeNode 11 72 12 [1,3,0,6,8,11,9,10,5,2] [] [] t164091 = true := by
  decide +kernel
def t164090 : CertTree := (.conflictDup 2 4 7 10)
theorem t164090_ok : checkTreeNode 11 72 12 [1,3,11,6,8,0,9,10,5,2] [] [] t164090 = true := by
  decide +kernel
def t164089 : CertTree := (.branch false t193178 [(2,t193179),(5,t193180)])
theorem t164089_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,9,10,5,2] [11] [] t164089 = true := by
  dsimp only [t164089, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193178_ok,t193179_ok,t193180_ok]
  decide +kernel
def t164088 : CertTree := (.conflictDup 4 6 7 10)
theorem t164088_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,9,11,5,2] [] [] t164088 = true := by
  decide +kernel
def t164087 : CertTree := (.conflictDup 1 3 3 5)
theorem t164087_ok : checkTreeNode 11 72 12 [1,3,11,6,8,10,9,0,5,2] [] [] t164087 = true := by
  decide +kernel
def t164086 : CertTree := (.branch false t193175 [(2,t193176),(7,t193177)])
theorem t164086_ok : checkTreeNode 11 72 12 [1,3,0,6,8,10,9,0,5,2] [11] [] t164086 = true := by
  dsimp only [t164086, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193175_ok,t193176_ok,t193177_ok]
  decide +kernel
def t164085 : CertTree := (.branch false t193172 [(2,t193173),(5,t193174)])
theorem t164085_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,9,11,5,2] [10] [] t164085 = true := by
  dsimp only [t164085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193172_ok,t193173_ok,t193174_ok]
  decide +kernel
def t164084 : CertTree := (.branch false t193169 [(2,t193170),(7,t193171)])
theorem t164084_ok : checkTreeNode 11 72 12 [1,3,0,6,8,11,9,0,5,2] [10] [] t164084 = true := by
  dsimp only [t164084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193169_ok,t193170_ok,t193171_ok]
  decide +kernel
def t164083 : CertTree := (.conflictDup 1 3 3 5)
theorem t164083_ok : checkTreeNode 11 72 12 [1,3,11,6,8,0,9,0,5,2] [10] [] t164083 = true := by
  decide +kernel
def t164082 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164082_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,9,0,5,2] [11,10] [] t164082 = true := by
  decide +kernel
def t164081 : CertTree := (.branch false t193167 [(2,t193168)])
theorem t164081_ok : checkTreeNode 11 72 12 [1,3,0,6,8,9,10,11,5,2] [] [] t164081 = true := by
  dsimp only [t164081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193167_ok,t193168_ok]
  decide +kernel
def t164080 : CertTree := (.conflictDup 2 4 4 6)
theorem t164080_ok : checkTreeNode 11 72 12 [1,3,11,6,8,9,10,0,5,2] [] [] t164080 = true := by
  decide +kernel
def t164079 : CertTree := (.branch false t193164 [(2,t193165),(7,t193166)])
theorem t164079_ok : checkTreeNode 11 72 12 [1,3,0,6,8,9,10,0,5,2] [11] [] t164079 = true := by
  dsimp only [t164079, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193164_ok,t193165_ok,t193166_ok]
  decide +kernel
def t164078 : CertTree := (.branch false t193161 [(2,t193162),(6,t193163)])
theorem t164078_ok : checkTreeNode 11 72 12 [1,3,0,6,8,9,0,11,5,2] [10] [] t164078 = true := by
  dsimp only [t164078, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193161_ok,t193162_ok,t193163_ok]
  decide +kernel
def t164077 : CertTree := (.branch false t193158 [(2,t193159),(7,t193160)])
theorem t164077_ok : checkTreeNode 11 72 12 [1,3,0,6,8,9,11,0,5,2] [10] [] t164077 = true := by
  dsimp only [t164077, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193158_ok,t193159_ok,t193160_ok]
  decide +kernel
def t164076 : CertTree := (.conflictDup 2 4 4 6)
theorem t164076_ok : checkTreeNode 11 72 12 [1,3,11,6,8,9,0,0,5,2] [10] [] t164076 = true := by
  decide +kernel
def t164075 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t164075_ok : checkTreeNode 11 72 12 [1,3,0,6,8,9,0,0,5,2] [11,10] [] t164075 = true := by
  decide +kernel
def t164074 : CertTree := (.conflictDup 1 4 7 10)
theorem t164074_ok : checkTreeNode 11 72 12 [1,3,9,6,8,0,10,11,5,2] [] [] t164074 = true := by
  decide +kernel
def t164073 : CertTree := (.conflictDup 0 4 4 6)
theorem t164073_ok : checkTreeNode 11 72 12 [1,3,9,6,8,11,10,0,5,2] [] [] t164073 = true := by
  decide +kernel
def t164072 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t164072_ok : checkTreeNode 11 72 12 [1,3,9,6,8,0,10,0,5,2] [11] [] t164072 = true := by
  decide +kernel
def t164071 : CertTree := (.dual 6 [(1,p 0x1e318a24418820c2)] [])
theorem t164071_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,10,11,5,2] [9] [] t164071 = true := by
  decide +kernel
def t164070 : CertTree := (.branch false t193155 [(2,t193156),(7,t193157)])
theorem t164070_ok : checkTreeNode 11 72 12 [1,3,0,6,8,11,10,0,5,2] [9] [] t164070 = true := by
  dsimp only [t164070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t193155_ok,t193156_ok,t193157_ok]
  decide +kernel
def t164069 : CertTree := (.conflictDup 1 3 3 5)
theorem t164069_ok : checkTreeNode 11 72 12 [1,3,11,6,8,0,10,0,5,2] [9] [] t164069 = true := by
  decide +kernel
def t164068 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t164068_ok : checkTreeNode 11 72 12 [1,3,0,6,8,0,10,0,5,2] [11,9] [] t164068 = true := by
  decide +kernel
def t127709 : CertTree := (.branch false t164170 [(2,t164171),(4,t164172)])
theorem t127709_ok : checkTreeNode 11 72 11 [1,3,0,6,0,10,9,8,5,2] [] [] t127709 = true := by
  dsimp only [t127709, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164170_ok,t164171_ok,t164172_ok]
  decide +kernel
def t127708 : CertTree := (.branch false t164167 [(2,t164168),(5,t164169)])
theorem t127708_ok : checkTreeNode 11 72 11 [1,3,0,6,10,0,9,8,5,2] [] [] t127708 = true := by
  dsimp only [t127708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164167_ok,t164168_ok,t164169_ok]
  decide +kernel
def t127707 : CertTree := (.conflictDup 1 3 7 9)
theorem t127707_ok : checkTreeNode 11 72 11 [1,3,10,6,0,0,9,8,5,2] [] [] t127707 = true := by
  decide +kernel
def t127706 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127706_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,9,8,5,2] [10] [] t127706 = true := by
  decide +kernel
def t127705 : CertTree := (.branch false t164164 [(2,t164165),(4,t164166)])
theorem t127705_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,10,8,5,2] [] [] t127705 = true := by
  dsimp only [t127705, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164164_ok,t164165_ok,t164166_ok]
  decide +kernel
def t127704 : CertTree := (.branch false t164161 [(2,t164162),(6,t164163)])
theorem t127704_ok : checkTreeNode 11 72 11 [1,3,0,6,10,9,0,8,5,2] [] [] t127704 = true := by
  dsimp only [t127704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164161_ok,t164162_ok,t164163_ok]
  decide +kernel
def t127703 : CertTree := (.conflictDup 1 3 7 9)
theorem t127703_ok : checkTreeNode 11 72 11 [1,3,10,6,0,9,0,8,5,2] [] [] t127703 = true := by
  decide +kernel
def t127702 : CertTree := (.branch false t164157 [(2,t164158),(4,t164159),(6,t164160)])
theorem t127702_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,0,8,5,2] [10] [] t127702 = true := by
  dsimp only [t127702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164157_ok,t164158_ok,t164159_ok,t164160_ok]
  decide +kernel
def t127701 : CertTree := (.branch false t164154 [(2,t164155),(4,t164156)])
theorem t127701_ok : checkTreeNode 11 72 11 [1,3,0,6,0,10,8,9,5,2] [] [] t127701 = true := by
  dsimp only [t127701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164154_ok,t164155_ok,t164156_ok]
  decide +kernel
def t127700 : CertTree := (.conflictDup 3 5 7 10)
theorem t127700_ok : checkTreeNode 11 72 11 [1,3,0,6,10,0,8,9,5,2] [] [] t127700 = true := by
  decide +kernel
def t127699 : CertTree := (.conflictDup 2 4 7 10)
theorem t127699_ok : checkTreeNode 11 72 11 [1,3,10,6,0,0,8,9,5,2] [] [] t127699 = true := by
  decide +kernel
def t127698 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127698_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,8,9,5,2] [10] [] t127698 = true := by
  decide +kernel
def t127697 : CertTree := (.conflictDup 5 7 7 10)
theorem t127697_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,8,10,5,2] [] [] t127697 = true := by
  decide +kernel
def t127696 : CertTree := (.branch false t164151 [(2,t164152),(7,t164153)])
theorem t127696_ok : checkTreeNode 11 72 11 [1,3,0,6,10,9,8,0,5,2] [] [] t127696 = true := by
  dsimp only [t127696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164151_ok,t164152_ok,t164153_ok]
  decide +kernel
def t127695 : CertTree := (.branch false t164148 [(4,t164149),(7,t164150)])
theorem t127695_ok : checkTreeNode 11 72 11 [1,3,10,6,0,9,8,0,5,2] [] [] t127695 = true := by
  dsimp only [t127695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164148_ok,t164149_ok,t164150_ok]
  decide +kernel
def t127694 : CertTree := (.branch false t164144 [(2,t164145),(4,t164146),(7,t164147)])
theorem t127694_ok : checkTreeNode 11 72 11 [1,3,0,6,0,9,8,0,5,2] [10] [] t127694 = true := by
  dsimp only [t127694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164144_ok,t164145_ok,t164146_ok,t164147_ok]
  decide +kernel
def t127693 : CertTree := (.conflictDup 3 5 7 9)
theorem t127693_ok : checkTreeNode 11 72 11 [1,3,0,6,9,0,8,10,5,2] [] [] t127693 = true := by
  decide +kernel
def t127692 : CertTree := (.branch false t164141 [(2,t164142),(7,t164143)])
theorem t127692_ok : checkTreeNode 11 72 11 [1,3,0,6,9,10,8,0,5,2] [] [] t127692 = true := by
  dsimp only [t127692, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164141_ok,t164142_ok,t164143_ok]
  decide +kernel
def t127691 : CertTree := (.branch false t164138 [(5,t164139),(7,t164140)])
theorem t127691_ok : checkTreeNode 11 72 11 [1,3,10,6,9,0,8,0,5,2] [] [] t127691 = true := by
  dsimp only [t127691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164138_ok,t164139_ok,t164140_ok]
  decide +kernel
def t127690 : CertTree := (.branch false t164134 [(2,t164135),(5,t164136),(7,t164137)])
theorem t127690_ok : checkTreeNode 11 72 11 [1,3,0,6,9,0,8,0,5,2] [10] [] t127690 = true := by
  dsimp only [t127690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164134_ok,t164135_ok,t164136_ok,t164137_ok]
  decide +kernel
def t127689 : CertTree := (.conflictDup 2 4 7 9)
theorem t127689_ok : checkTreeNode 11 72 11 [1,3,9,6,0,0,8,10,5,2] [] [] t127689 = true := by
  decide +kernel
def t127688 : CertTree := (.conflictDup 1 4 5 7)
theorem t127688_ok : checkTreeNode 11 72 11 [1,3,9,6,0,10,8,0,5,2] [] [] t127688 = true := by
  decide +kernel
def t127687 : CertTree := (.branch false t164131 [(5,t164132),(7,t164133)])
theorem t127687_ok : checkTreeNode 11 72 11 [1,3,9,6,10,0,8,0,5,2] [] [] t127687 = true := by
  dsimp only [t127687, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164131_ok,t164132_ok,t164133_ok]
  decide +kernel
def t127686 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t127686_ok : checkTreeNode 11 72 11 [1,3,9,6,0,0,8,0,5,2] [10] [] t127686 = true := by
  decide +kernel
def t127685 : CertTree := (.dual 10002 [(1667,p 0x89a314824418820c2),(1666,p 0x1a294a)] [])
theorem t127685_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,8,10,5,2] [9] [] t127685 = true := by
  decide +kernel
def t127684 : CertTree := (.branch false t164127 [(2,t164128),(4,t164129),(7,t164130)])
theorem t127684_ok : checkTreeNode 11 72 11 [1,3,0,6,0,10,8,0,5,2] [9] [] t127684 = true := by
  dsimp only [t127684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164127_ok,t164128_ok,t164129_ok,t164130_ok]
  decide +kernel
def t127683 : CertTree := (.branch false t164123 [(2,t164124),(5,t164125),(7,t164126)])
theorem t127683_ok : checkTreeNode 11 72 11 [1,3,0,6,10,0,8,0,5,2] [9] [] t127683 = true := by
  dsimp only [t127683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164123_ok,t164124_ok,t164125_ok,t164126_ok]
  decide +kernel
def t127682 : CertTree := (.dual 4 [(1,p 0x54841c79a2948),(1,p 0x1a294a)] [])
theorem t127682_ok : checkTreeNode 11 72 11 [1,3,10,6,0,0,8,0,5,2] [9] [] t127682 = true := by
  decide +kernel
def t127681 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t127681_ok : checkTreeNode 11 72 11 [1,3,0,6,0,0,8,0,5,2] [10,9] [] t127681 = true := by
  decide +kernel
def t127680 : CertTree := (.branch false t164120 [(2,t164121),(4,t164122)])
theorem t127680_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,10,9,5,2] [] [] t127680 = true := by
  dsimp only [t127680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164120_ok,t164121_ok,t164122_ok]
  decide +kernel
def t127679 : CertTree := (.conflictDup 3 5 7 10)
theorem t127679_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,0,9,5,2] [] [] t127679 = true := by
  decide +kernel
def t127678 : CertTree := (.conflictDup 2 4 7 10)
theorem t127678_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,0,9,5,2] [] [] t127678 = true := by
  decide +kernel
def t127677 : CertTree := (.branch false t164116 [(2,t164117),(4,t164118),(6,t164119)])
theorem t127677_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,0,9,5,2] [10] [] t127677 = true := by
  dsimp only [t127677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164116_ok,t164117_ok,t164118_ok,t164119_ok]
  decide +kernel
def t127676 : CertTree := (.conflictDup 5 7 7 10)
theorem t127676_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,9,10,5,2] [] [] t127676 = true := by
  decide +kernel
def t127675 : CertTree := (.branch false t164113 [(2,t164114),(7,t164115)])
theorem t127675_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,9,0,5,2] [] [] t127675 = true := by
  dsimp only [t127675, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164113_ok,t164114_ok,t164115_ok]
  decide +kernel
def t127674 : CertTree := (.branch false t164110 [(4,t164111),(7,t164112)])
theorem t127674_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,9,0,5,2] [] [] t127674 = true := by
  dsimp only [t127674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164110_ok,t164111_ok,t164112_ok]
  decide +kernel
def t127673 : CertTree := (.branch false t164106 [(2,t164107),(4,t164108),(7,t164109)])
theorem t127673_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,9,0,5,2] [10] [] t127673 = true := by
  dsimp only [t127673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164106_ok,t164107_ok,t164108_ok,t164109_ok]
  decide +kernel
def t127672 : CertTree := (.conflictDup 4 6 7 10)
theorem t127672_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,0,10,5,2] [] [] t127672 = true := by
  decide +kernel
def t127671 : CertTree := (.branch false t164103 [(2,t164104),(7,t164105)])
theorem t127671_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,10,0,5,2] [] [] t127671 = true := by
  dsimp only [t127671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164103_ok,t164104_ok,t164105_ok]
  decide +kernel
def t127670 : CertTree := (.branch false t164100 [(6,t164101),(7,t164102)])
theorem t127670_ok : checkTreeNode 11 72 11 [1,3,10,6,9,8,0,0,5,2] [] [] t127670 = true := by
  dsimp only [t127670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164100_ok,t164101_ok,t164102_ok]
  decide +kernel
def t127669 : CertTree := (.branch false t164096 [(2,t164097),(6,t164098),(7,t164099)])
theorem t127669_ok : checkTreeNode 11 72 11 [1,3,0,6,9,8,0,0,5,2] [10] [] t127669 = true := by
  dsimp only [t127669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164096_ok,t164097_ok,t164098_ok,t164099_ok]
  decide +kernel
def t127668 : CertTree := (.conflictDup 2 4 7 9)
theorem t127668_ok : checkTreeNode 11 72 11 [1,3,9,6,0,8,0,10,5,2] [] [] t127668 = true := by
  decide +kernel
def t127667 : CertTree := (.conflictDup 1 4 5 7)
theorem t127667_ok : checkTreeNode 11 72 11 [1,3,9,6,0,8,10,0,5,2] [] [] t127667 = true := by
  decide +kernel
def t127666 : CertTree := (.conflictDup 1 4 4 6)
theorem t127666_ok : checkTreeNode 11 72 11 [1,3,9,6,10,8,0,0,5,2] [] [] t127666 = true := by
  decide +kernel
def t127665 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t127665_ok : checkTreeNode 11 72 11 [1,3,9,6,0,8,0,0,5,2] [10] [] t127665 = true := by
  decide +kernel
def t127664 : CertTree := (.dual 10002 [(1667,p 0x111ce61a314824418820c2),(3333,p 0x739c294a)] [])
theorem t127664_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,0,10,5,2] [9] [] t127664 = true := by
  decide +kernel
def t127663 : CertTree := (.branch false t164092 [(2,t164093),(4,t164094),(7,t164095)])
theorem t127663_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,10,0,5,2] [9] [] t127663 = true := by
  dsimp only [t127663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164092_ok,t164093_ok,t164094_ok,t164095_ok]
  decide +kernel
def t127662 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t127662_ok : checkTreeNode 11 72 11 [1,3,0,6,10,8,0,0,5,2] [9] [] t127662 = true := by
  decide +kernel
def t127661 : CertTree := (.dual 10000 [(294,p 0x1554739878a520528c2944),(1471,p 0x5511ce61e2948),(588,p 0x153c7398314a),(294,p 0x4c739c294a),(882,p 0x739c294a)] [])
theorem t127661_ok : checkTreeNode 11 72 11 [1,3,10,6,0,8,0,0,5,2] [9] [] t127661 = true := by
  decide +kernel
def t127660 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t127660_ok : checkTreeNode 11 72 11 [1,3,0,6,0,8,0,0,5,2] [10,9] [] t127660 = true := by
  decide +kernel
def t127659 : CertTree := (.branch false t164089 [(2,t164090),(5,t164091)])
theorem t127659_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,9,10,5,2] [] [] t127659 = true := by
  dsimp only [t127659, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164089_ok,t164090_ok,t164091_ok]
  decide +kernel
def t127658 : CertTree := (.branch false t164086 [(2,t164087),(7,t164088)])
theorem t127658_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,9,0,5,2] [] [] t127658 = true := by
  dsimp only [t127658, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164086_ok,t164087_ok,t164088_ok]
  decide +kernel
def t127657 : CertTree := (.conflictDup 0 3 3 5)
theorem t127657_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,9,0,5,2] [] [] t127657 = true := by
  decide +kernel
def t127656 : CertTree := (.branch false t164082 [(2,t164083),(5,t164084),(7,t164085)])
theorem t127656_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,9,0,5,2] [10] [] t127656 = true := by
  dsimp only [t127656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164082_ok,t164083_ok,t164084_ok,t164085_ok]
  decide +kernel
def t127655 : CertTree := (.conflictDup 4 6 7 10)
theorem t127655_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,10,5,2] [] [] t127655 = true := by
  decide +kernel
def t127654 : CertTree := (.branch false t164079 [(2,t164080),(7,t164081)])
theorem t127654_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,10,0,5,2] [] [] t127654 = true := by
  dsimp only [t127654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164079_ok,t164080_ok,t164081_ok]
  decide +kernel
def t127653 : CertTree := (.conflictDup 0 3 3 5)
theorem t127653_ok : checkTreeNode 11 72 11 [1,3,10,6,8,9,0,0,5,2] [] [] t127653 = true := by
  decide +kernel
def t127652 : CertTree := (.branch false t164075 [(2,t164076),(6,t164077),(7,t164078)])
theorem t127652_ok : checkTreeNode 11 72 11 [1,3,0,6,8,9,0,0,5,2] [10] [] t127652 = true := by
  dsimp only [t127652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164075_ok,t164076_ok,t164077_ok,t164078_ok]
  decide +kernel
def t127651 : CertTree := (.conflictDup 2 4 7 9)
theorem t127651_ok : checkTreeNode 11 72 11 [1,3,9,6,8,0,0,10,5,2] [] [] t127651 = true := by
  decide +kernel
def t127650 : CertTree := (.branch false t164072 [(5,t164073),(7,t164074)])
theorem t127650_ok : checkTreeNode 11 72 11 [1,3,9,6,8,0,10,0,5,2] [] [] t127650 = true := by
  dsimp only [t127650, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164072_ok,t164073_ok,t164074_ok]
  decide +kernel
def t127649 : CertTree := (.conflictDup 1 4 4 6)
theorem t127649_ok : checkTreeNode 11 72 11 [1,3,9,6,8,10,0,0,5,2] [] [] t127649 = true := by
  decide +kernel
def t127648 : CertTree := (.dual 30 [(1,p 0xaaaa9062873103186),(2,p 0x5554473143188),(2,p 0x2a79e318a),(1,p 0x1e318c)] [])
theorem t127648_ok : checkTreeNode 11 72 11 [1,3,9,6,8,0,0,0,5,2] [10] [] t127648 = true := by
  decide +kernel
def t127647 : CertTree := (.dual 10002 [(1667,p 0x89e318a24418820c2),(5000,p 0x1e318c)] [])
theorem t127647_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,0,10,5,2] [9] [] t127647 = true := by
  decide +kernel
def t127646 : CertTree := (.branch false t164068 [(2,t164069),(5,t164070),(7,t164071)])
theorem t127646_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,10,0,5,2] [9] [] t127646 = true := by
  dsimp only [t127646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t164068_ok,t164069_ok,t164070_ok,t164071_ok]
  decide +kernel
def t127645 : CertTree := (.dual 10002 [(1667,p 0xaa239cc24418820c2),(3333,p 0x2239ce)] [])
theorem t127645_ok : checkTreeNode 11 72 11 [1,3,0,6,8,10,0,0,5,2] [9] [] t127645 = true := by
  decide +kernel
def t127644 : CertTree := (.conflictDup 0 3 3 5)
theorem t127644_ok : checkTreeNode 11 72 11 [1,3,10,6,8,0,0,0,5,2] [9] [] t127644 = true := by
  decide +kernel
def t127643 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t127643_ok : checkTreeNode 11 72 11 [1,3,0,6,8,0,0,0,5,2] [10,9] [] t127643 = true := by
  decide +kernel
def t88371 : CertTree := (.branch false t127706 [(2,t127707),(4,t127708),(5,t127709)])
theorem t88371_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,9,8,5,2] [] [] t88371 = true := by
  dsimp only [t88371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127706_ok,t127707_ok,t127708_ok,t127709_ok]
  decide +kernel
def t88370 : CertTree := (.branch false t127702 [(2,t127703),(4,t127704),(6,t127705)])
theorem t88370_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,0,8,5,2] [] [] t88370 = true := by
  dsimp only [t88370, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127702_ok,t127703_ok,t127704_ok,t127705_ok]
  decide +kernel
def t88369 : CertTree := (.conflictDup 3 5 7 10)
theorem t88369_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,0,8,5,2] [] [] t88369 = true := by
  decide +kernel
def t88368 : CertTree := (.conflictDup 2 4 7 10)
theorem t88368_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,0,8,5,2] [] [] t88368 = true := by
  decide +kernel
def t88367 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t88367_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,0,8,5,2] [9] [] t88367 = true := by
  decide +kernel
def t88366 : CertTree := (.branch false t127698 [(2,t127699),(4,t127700),(5,t127701)])
theorem t88366_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,8,9,5,2] [] [] t88366 = true := by
  dsimp only [t88366, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127698_ok,t127699_ok,t127700_ok,t127701_ok]
  decide +kernel
def t88365 : CertTree := (.branch false t127694 [(2,t127695),(4,t127696),(7,t127697)])
theorem t88365_ok : checkTreeNode 11 72 10 [1,3,0,6,0,9,8,0,5,2] [] [] t88365 = true := by
  dsimp only [t88365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127694_ok,t127695_ok,t127696_ok,t127697_ok]
  decide +kernel
def t88364 : CertTree := (.branch false t127690 [(2,t127691),(5,t127692),(7,t127693)])
theorem t88364_ok : checkTreeNode 11 72 10 [1,3,0,6,9,0,8,0,5,2] [] [] t88364 = true := by
  dsimp only [t88364, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127690_ok,t127691_ok,t127692_ok,t127693_ok]
  decide +kernel
def t88363 : CertTree := (.branch false t127686 [(4,t127687),(5,t127688),(7,t127689)])
theorem t88363_ok : checkTreeNode 11 72 10 [1,3,9,6,0,0,8,0,5,2] [] [] t88363 = true := by
  dsimp only [t88363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127686_ok,t127687_ok,t127688_ok,t127689_ok]
  decide +kernel
def t88362 : CertTree := (.branch false t127681 [(2,t127682),(4,t127683),(5,t127684),(7,t127685)])
theorem t88362_ok : checkTreeNode 11 72 10 [1,3,0,6,0,0,8,0,5,2] [9] [] t88362 = true := by
  dsimp only [t88362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127681_ok,t127682_ok,t127683_ok,t127684_ok,t127685_ok]
  decide +kernel
def t88361 : CertTree := (.branch false t127677 [(2,t127678),(4,t127679),(6,t127680)])
theorem t88361_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,9,5,2] [] [] t88361 = true := by
  dsimp only [t88361, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127677_ok,t127678_ok,t127679_ok,t127680_ok]
  decide +kernel
def t88360 : CertTree := (.branch false t127673 [(2,t127674),(4,t127675),(7,t127676)])
theorem t88360_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,9,0,5,2] [] [] t88360 = true := by
  dsimp only [t88360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127673_ok,t127674_ok,t127675_ok,t127676_ok]
  decide +kernel
def t88359 : CertTree := (.branch false t127669 [(2,t127670),(6,t127671),(7,t127672)])
theorem t88359_ok : checkTreeNode 11 72 10 [1,3,0,6,9,8,0,0,5,2] [] [] t88359 = true := by
  dsimp only [t88359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127669_ok,t127670_ok,t127671_ok,t127672_ok]
  decide +kernel
def t88358 : CertTree := (.branch false t127665 [(4,t127666),(6,t127667),(7,t127668)])
theorem t88358_ok : checkTreeNode 11 72 10 [1,3,9,6,0,8,0,0,5,2] [] [] t88358 = true := by
  dsimp only [t88358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127665_ok,t127666_ok,t127667_ok,t127668_ok]
  decide +kernel
def t88357 : CertTree := (.branch false t127660 [(2,t127661),(4,t127662),(6,t127663),(7,t127664)])
theorem t88357_ok : checkTreeNode 11 72 10 [1,3,0,6,0,8,0,0,5,2] [9] [] t88357 = true := by
  dsimp only [t88357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127660_ok,t127661_ok,t127662_ok,t127663_ok,t127664_ok]
  decide +kernel
def t88356 : CertTree := (.conflictDup 3 5 7 9)
theorem t88356_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,9,5,2] [] [] t88356 = true := by
  decide +kernel
def t88355 : CertTree := (.branch false t127656 [(2,t127657),(5,t127658),(7,t127659)])
theorem t88355_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,9,0,5,2] [] [] t88355 = true := by
  dsimp only [t88355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127656_ok,t127657_ok,t127658_ok,t127659_ok]
  decide +kernel
def t88354 : CertTree := (.branch false t127652 [(2,t127653),(6,t127654),(7,t127655)])
theorem t88354_ok : checkTreeNode 11 72 10 [1,3,0,6,8,9,0,0,5,2] [] [] t88354 = true := by
  dsimp only [t88354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127652_ok,t127653_ok,t127654_ok,t127655_ok]
  decide +kernel
def t88353 : CertTree := (.branch false t127648 [(5,t127649),(6,t127650),(7,t127651)])
theorem t88353_ok : checkTreeNode 11 72 10 [1,3,9,6,8,0,0,0,5,2] [] [] t88353 = true := by
  dsimp only [t88353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127648_ok,t127649_ok,t127650_ok,t127651_ok]
  decide +kernel
def t88352 : CertTree := (.branch false t127643 [(2,t127644),(5,t127645),(6,t127646),(7,t127647)])
theorem t88352_ok : checkTreeNode 11 72 10 [1,3,0,6,8,0,0,0,5,2] [9] [] t88352 = true := by
  dsimp only [t88352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t127643_ok,t127644_ok,t127645_ok,t127646_ok,t127647_ok]
  decide +kernel
def t52990 : CertTree := (.branch false t88367 [(2,t88368),(4,t88369),(5,t88370),(6,t88371)])
theorem t52990_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,8,5,2] [] [] t52990 = true := by
  dsimp only [t52990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88367_ok,t88368_ok,t88369_ok,t88370_ok,t88371_ok]
  decide +kernel
def t52989 : CertTree := (.branch false t88362 [(2,t88363),(4,t88364),(5,t88365),(7,t88366)])
theorem t52989_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,8,0,5,2] [] [] t52989 = true := by
  dsimp only [t52989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88362_ok,t88363_ok,t88364_ok,t88365_ok,t88366_ok]
  decide +kernel
def t52988 : CertTree := (.branch false t88357 [(2,t88358),(4,t88359),(6,t88360),(7,t88361)])
theorem t52988_ok : checkTreeNode 11 72 9 [1,3,0,6,0,8,0,0,5,2] [] [] t52988 = true := by
  dsimp only [t52988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88357_ok,t88358_ok,t88359_ok,t88360_ok,t88361_ok]
  decide +kernel
def t52987 : CertTree := (.branch false t88352 [(2,t88353),(5,t88354),(6,t88355),(7,t88356)])
theorem t52987_ok : checkTreeNode 11 72 9 [1,3,0,6,8,0,0,0,5,2] [] [] t52987 = true := by
  dsimp only [t52987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88352_ok,t88353_ok,t88354_ok,t88355_ok,t88356_ok]
  decide +kernel
def t52986 : CertTree := (.dual 1 [(1,p 0x2279a294a)] [])
theorem t52986_ok : checkTreeNode 11 72 9 [1,3,8,6,0,0,0,0,5,2] [] [] t52986 = true := by
  decide +kernel
def t52985 : CertTree := (.dual 10002 [(1667,p 0xaa679a314824418820c2),(1666,p 0x2279a294a),(1667,p 0x79a294a)] [])
theorem t52985_ok : checkTreeNode 11 72 9 [1,3,0,6,0,0,0,0,5,2] [8] [] t52985 = true := by
  decide +kernel
def t27061 : CertTree := (.branch false t52985 [(2,t52986),(4,t52987),(5,t52988),(6,t52989),(7,t52990)])
theorem t27061_ok : checkTreeNode 11 72 8 [1,3,0,6,0,0,0,0,5,2] [] [] t27061 = true := by
  dsimp only [t27061, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52985_ok,t52986_ok,t52987_ok,t52988_ok,t52989_ok,t52990_ok]
  decide +kernel
def t11103 : CertTree := (.advance 8 10 t27061)
theorem t11103_ok : checkTreeNode 11 72 7 [1,3,0,6,0,0,0,0,5,2] [] [] t11103 = true := by
  dsimp only [t11103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27061_ok]
  decide +kernel
end Pure11L72
