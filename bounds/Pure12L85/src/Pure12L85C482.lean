import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t201819 : CertTree := (.conflictDup 1 4 7 10)
theorem t201819_ok : checkTreeNode 12 85 15 [1,2,14,7,9,13,8,12,5,6,4] [] [] t201819 = true := by
  decide +kernel
def t201818 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201818_ok : checkTreeNode 12 85 15 [1,2,0,7,9,13,8,12,5,6,4] [14] [] t201818 = true := by
  decide +kernel
def t187226 : CertTree := (.conflictDup 4 7 7 10)
theorem t187226_ok : checkTreeNode 12 85 14 [1,2,0,12,8,9,7,13,5,6,4] [] [] t187226 = true := by
  decide +kernel
def t187225 : CertTree := (.conflictDup 1 3 8 11)
theorem t187225_ok : checkTreeNode 12 85 14 [1,2,13,12,8,9,7,0,5,6,4] [] [] t187225 = true := by
  decide +kernel
def t187224 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187224_ok : checkTreeNode 12 85 14 [1,2,0,12,8,9,7,0,5,6,4] [13] [] t187224 = true := by
  decide +kernel
def t187223 : CertTree := (.conflictDup 4 6 6 8)
theorem t187223_ok : checkTreeNode 12 85 14 [1,2,0,9,8,12,7,13,5,6,4] [] [] t187223 = true := by
  decide +kernel
def t187222 : CertTree := (.conflictDup 1 3 8 11)
theorem t187222_ok : checkTreeNode 12 85 14 [1,2,13,9,8,12,7,0,5,6,4] [] [] t187222 = true := by
  decide +kernel
def t187221 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187221_ok : checkTreeNode 12 85 14 [1,2,0,9,8,12,7,0,5,6,4] [13] [] t187221 = true := by
  decide +kernel
def t187220 : CertTree := (.conflictDup 3 6 6 10)
theorem t187220_ok : checkTreeNode 12 85 14 [1,2,0,8,13,9,7,12,5,6,4] [] [] t187220 = true := by
  decide +kernel
def t187219 : CertTree := (.conflictDup 1 3 8 11)
theorem t187219_ok : checkTreeNode 12 85 14 [1,2,13,8,0,9,7,12,5,6,4] [] [] t187219 = true := by
  decide +kernel
def t187218 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187218_ok : checkTreeNode 12 85 14 [1,2,0,8,0,9,7,12,5,6,4] [13] [] t187218 = true := by
  decide +kernel
def t187217 : CertTree := (.conflictDup 4 7 7 11)
theorem t187217_ok : checkTreeNode 12 85 14 [1,2,0,8,12,9,7,13,5,6,4] [] [] t187217 = true := by
  decide +kernel
def t187216 : CertTree := (.conflictDup 1 3 8 11)
theorem t187216_ok : checkTreeNode 12 85 14 [1,2,13,8,12,9,7,0,5,6,4] [] [] t187216 = true := by
  decide +kernel
def t187215 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187215_ok : checkTreeNode 12 85 14 [1,2,0,8,12,9,7,0,5,6,4] [13] [] t187215 = true := by
  decide +kernel
def t187214 : CertTree := (.conflictDup 4 7 7 11)
theorem t187214_ok : checkTreeNode 12 85 14 [1,2,0,8,9,12,7,13,5,6,4] [] [] t187214 = true := by
  decide +kernel
def t187213 : CertTree := (.conflictDup 1 3 8 11)
theorem t187213_ok : checkTreeNode 12 85 14 [1,2,13,8,9,12,7,0,5,6,4] [] [] t187213 = true := by
  decide +kernel
def t187212 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187212_ok : checkTreeNode 12 85 14 [1,2,0,8,9,12,7,0,5,6,4] [13] [] t187212 = true := by
  decide +kernel
def t187211 : CertTree := (.conflictDup 3 5 6 8)
theorem t187211_ok : checkTreeNode 12 85 14 [1,2,0,8,13,7,9,12,5,6,4] [] [] t187211 = true := by
  decide +kernel
def t187210 : CertTree := (.conflictDup 1 3 8 11)
theorem t187210_ok : checkTreeNode 12 85 14 [1,2,13,8,0,7,9,12,5,6,4] [] [] t187210 = true := by
  decide +kernel
def t187209 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187209_ok : checkTreeNode 12 85 14 [1,2,0,8,0,7,9,12,5,6,4] [13] [] t187209 = true := by
  decide +kernel
def t187208 : CertTree := (.conflictDup 4 7 7 11)
theorem t187208_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,9,13,5,6,4] [] [] t187208 = true := by
  decide +kernel
def t187207 : CertTree := (.conflictDup 1 3 8 11)
theorem t187207_ok : checkTreeNode 12 85 14 [1,2,13,8,12,7,9,0,5,6,4] [] [] t187207 = true := by
  decide +kernel
def t187206 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187206_ok : checkTreeNode 12 85 14 [1,2,0,8,12,7,9,0,5,6,4] [13] [] t187206 = true := by
  decide +kernel
def t187205 : CertTree := (.conflictDup 4 7 7 11)
theorem t187205_ok : checkTreeNode 12 85 14 [1,2,0,8,9,7,12,13,5,6,4] [] [] t187205 = true := by
  decide +kernel
def t187204 : CertTree := (.conflictDup 1 3 8 11)
theorem t187204_ok : checkTreeNode 12 85 14 [1,2,13,8,9,7,12,0,5,6,4] [] [] t187204 = true := by
  decide +kernel
def t187203 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187203_ok : checkTreeNode 12 85 14 [1,2,0,8,9,7,12,0,5,6,4] [13] [] t187203 = true := by
  decide +kernel
def t187202 : CertTree := (.conflictDup 3 6 7 11)
theorem t187202_ok : checkTreeNode 12 85 14 [1,2,0,12,7,9,8,13,5,6,4] [] [] t187202 = true := by
  decide +kernel
def t187201 : CertTree := (.conflictDup 1 3 8 11)
theorem t187201_ok : checkTreeNode 12 85 14 [1,2,13,12,7,9,8,0,5,6,4] [] [] t187201 = true := by
  decide +kernel
def t187200 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187200_ok : checkTreeNode 12 85 14 [1,2,0,12,7,9,8,0,5,6,4] [13] [] t187200 = true := by
  decide +kernel
def t187199 : CertTree := (.conflictDup 4 6 6 8)
theorem t187199_ok : checkTreeNode 12 85 14 [1,2,0,9,7,13,8,12,5,6,4] [] [] t187199 = true := by
  decide +kernel
def t187198 : CertTree := (.conflictDup 1 3 8 11)
theorem t187198_ok : checkTreeNode 12 85 14 [1,2,13,9,7,0,8,12,5,6,4] [] [] t187198 = true := by
  decide +kernel
def t187197 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187197_ok : checkTreeNode 12 85 14 [1,2,0,9,7,0,8,12,5,6,4] [13] [] t187197 = true := by
  decide +kernel
def t187196 : CertTree := (.conflictDup 3 6 7 11)
theorem t187196_ok : checkTreeNode 12 85 14 [1,2,0,9,7,12,8,13,5,6,4] [] [] t187196 = true := by
  decide +kernel
def t187195 : CertTree := (.conflictDup 1 3 8 11)
theorem t187195_ok : checkTreeNode 12 85 14 [1,2,13,9,7,12,8,0,5,6,4] [] [] t187195 = true := by
  decide +kernel
def t187194 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187194_ok : checkTreeNode 12 85 14 [1,2,0,9,7,12,8,0,5,6,4] [13] [] t187194 = true := by
  decide +kernel
def t187193 : CertTree := (.conflictDup 3 6 7 11)
theorem t187193_ok : checkTreeNode 12 85 14 [1,2,0,7,12,9,8,13,5,6,4] [] [] t187193 = true := by
  decide +kernel
def t187192 : CertTree := (.conflictDup 1 3 8 11)
theorem t187192_ok : checkTreeNode 12 85 14 [1,2,13,7,12,9,8,0,5,6,4] [] [] t187192 = true := by
  decide +kernel
def t187191 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187191_ok : checkTreeNode 12 85 14 [1,2,0,7,12,9,8,0,5,6,4] [13] [] t187191 = true := by
  decide +kernel
def t187190 : CertTree := (.branch false t201818 [(2,t201819)])
theorem t187190_ok : checkTreeNode 12 85 14 [1,2,0,7,9,13,8,12,5,6,4] [] [] t187190 = true := by
  dsimp only [t187190, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201818_ok,t201819_ok]
  decide +kernel
def t187189 : CertTree := (.conflictDup 1 3 8 11)
theorem t187189_ok : checkTreeNode 12 85 14 [1,2,13,7,9,0,8,12,5,6,4] [] [] t187189 = true := by
  decide +kernel
def t187188 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187188_ok : checkTreeNode 12 85 14 [1,2,0,7,9,0,8,12,5,6,4] [13] [] t187188 = true := by
  decide +kernel
def t187187 : CertTree := (.conflictDup 3 6 7 11)
theorem t187187_ok : checkTreeNode 12 85 14 [1,2,0,7,9,12,8,13,5,6,4] [] [] t187187 = true := by
  decide +kernel
def t187186 : CertTree := (.conflictDup 1 3 8 11)
theorem t187186_ok : checkTreeNode 12 85 14 [1,2,13,7,9,12,8,0,5,6,4] [] [] t187186 = true := by
  decide +kernel
def t187185 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187185_ok : checkTreeNode 12 85 14 [1,2,0,7,9,12,8,0,5,6,4] [13] [] t187185 = true := by
  decide +kernel
def t187184 : CertTree := (.conflictDup 3 6 6 9)
theorem t187184_ok : checkTreeNode 12 85 14 [1,2,0,7,12,8,9,13,5,6,4] [] [] t187184 = true := by
  decide +kernel
def t187183 : CertTree := (.conflictDup 1 3 8 11)
theorem t187183_ok : checkTreeNode 12 85 14 [1,2,13,7,12,8,9,0,5,6,4] [] [] t187183 = true := by
  decide +kernel
def t187182 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187182_ok : checkTreeNode 12 85 14 [1,2,0,7,12,8,9,0,5,6,4] [13] [] t187182 = true := by
  decide +kernel
def t187181 : CertTree := (.conflictDup 3 6 7 10)
theorem t187181_ok : checkTreeNode 12 85 14 [1,2,0,7,9,8,12,13,5,6,4] [] [] t187181 = true := by
  decide +kernel
def t187180 : CertTree := (.conflictDup 1 3 8 11)
theorem t187180_ok : checkTreeNode 12 85 14 [1,2,13,7,9,8,12,0,5,6,4] [] [] t187180 = true := by
  decide +kernel
def t187179 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187179_ok : checkTreeNode 12 85 14 [1,2,0,7,9,8,12,0,5,6,4] [13] [] t187179 = true := by
  decide +kernel
def t159314 : CertTree := (.conflictDup 4 6 7 9)
theorem t159314_ok : checkTreeNode 12 85 13 [1,2,0,0,8,9,7,12,5,6,4] [] [] t159314 = true := by
  decide +kernel
def t159313 : CertTree := (.branch false t187224 [(2,t187225),(7,t187226)])
theorem t159313_ok : checkTreeNode 12 85 13 [1,2,0,12,8,9,7,0,5,6,4] [] [] t159313 = true := by
  dsimp only [t159313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187224_ok,t187225_ok,t187226_ok]
  decide +kernel
def t159312 : CertTree := (.conflictDup 0 3 8 11)
theorem t159312_ok : checkTreeNode 12 85 13 [1,2,12,0,8,9,7,0,5,6,4] [] [] t159312 = true := by
  decide +kernel
def t159311 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t159311_ok : checkTreeNode 12 85 13 [1,2,0,0,8,9,7,0,5,6,4] [12] [] t159311 = true := by
  decide +kernel
def t159310 : CertTree := (.conflictDup 3 5 7 9)
theorem t159310_ok : checkTreeNode 12 85 13 [1,2,0,9,8,0,7,12,5,6,4] [] [] t159310 = true := by
  decide +kernel
def t159309 : CertTree := (.branch false t187221 [(2,t187222),(7,t187223)])
theorem t159309_ok : checkTreeNode 12 85 13 [1,2,0,9,8,12,7,0,5,6,4] [] [] t159309 = true := by
  dsimp only [t159309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187221_ok,t187222_ok,t187223_ok]
  decide +kernel
def t159308 : CertTree := (.conflictDup 0 3 8 11)
theorem t159308_ok : checkTreeNode 12 85 13 [1,2,12,9,8,0,7,0,5,6,4] [] [] t159308 = true := by
  decide +kernel
def t159307 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t159307_ok : checkTreeNode 12 85 13 [1,2,0,9,8,0,7,0,5,6,4] [12] [] t159307 = true := by
  decide +kernel
def t159306 : CertTree := (.branch false t187218 [(2,t187219),(4,t187220)])
theorem t159306_ok : checkTreeNode 12 85 13 [1,2,0,8,0,9,7,12,5,6,4] [] [] t159306 = true := by
  dsimp only [t159306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187218_ok,t187219_ok,t187220_ok]
  decide +kernel
def t159305 : CertTree := (.branch false t187215 [(2,t187216),(7,t187217)])
theorem t159305_ok : checkTreeNode 12 85 13 [1,2,0,8,12,9,7,0,5,6,4] [] [] t159305 = true := by
  dsimp only [t159305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187215_ok,t187216_ok,t187217_ok]
  decide +kernel
def t159304 : CertTree := (.conflictDup 0 3 8 11)
theorem t159304_ok : checkTreeNode 12 85 13 [1,2,12,8,0,9,7,0,5,6,4] [] [] t159304 = true := by
  decide +kernel
def t159303 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159303_ok : checkTreeNode 12 85 13 [1,2,0,8,0,9,7,0,5,6,4] [12] [] t159303 = true := by
  decide +kernel
def t159302 : CertTree := (.conflictDup 3 5 7 9)
theorem t159302_ok : checkTreeNode 12 85 13 [1,2,0,8,9,0,7,12,5,6,4] [] [] t159302 = true := by
  decide +kernel
def t159301 : CertTree := (.branch false t187212 [(2,t187213),(7,t187214)])
theorem t159301_ok : checkTreeNode 12 85 13 [1,2,0,8,9,12,7,0,5,6,4] [] [] t159301 = true := by
  dsimp only [t159301, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187212_ok,t187213_ok,t187214_ok]
  decide +kernel
def t159300 : CertTree := (.conflictDup 0 3 8 11)
theorem t159300_ok : checkTreeNode 12 85 13 [1,2,12,8,9,0,7,0,5,6,4] [] [] t159300 = true := by
  decide +kernel
def t159299 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t159299_ok : checkTreeNode 12 85 13 [1,2,0,8,9,0,7,0,5,6,4] [12] [] t159299 = true := by
  decide +kernel
def t159298 : CertTree := (.branch false t187209 [(2,t187210),(4,t187211)])
theorem t159298_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,9,12,5,6,4] [] [] t159298 = true := by
  dsimp only [t159298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187209_ok,t187210_ok,t187211_ok]
  decide +kernel
def t159297 : CertTree := (.branch false t187206 [(2,t187207),(7,t187208)])
theorem t159297_ok : checkTreeNode 12 85 13 [1,2,0,8,12,7,9,0,5,6,4] [] [] t159297 = true := by
  dsimp only [t159297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187206_ok,t187207_ok,t187208_ok]
  decide +kernel
def t159296 : CertTree := (.conflictDup 0 3 8 11)
theorem t159296_ok : checkTreeNode 12 85 13 [1,2,12,8,0,7,9,0,5,6,4] [] [] t159296 = true := by
  decide +kernel
def t159295 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159295_ok : checkTreeNode 12 85 13 [1,2,0,8,0,7,9,0,5,6,4] [12] [] t159295 = true := by
  decide +kernel
def t159294 : CertTree := (.conflictDup 3 5 7 9)
theorem t159294_ok : checkTreeNode 12 85 13 [1,2,0,8,9,7,0,12,5,6,4] [] [] t159294 = true := by
  decide +kernel
def t159293 : CertTree := (.branch false t187203 [(2,t187204),(7,t187205)])
theorem t159293_ok : checkTreeNode 12 85 13 [1,2,0,8,9,7,12,0,5,6,4] [] [] t159293 = true := by
  dsimp only [t159293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187203_ok,t187204_ok,t187205_ok]
  decide +kernel
def t159292 : CertTree := (.conflictDup 0 3 8 11)
theorem t159292_ok : checkTreeNode 12 85 13 [1,2,12,8,9,7,0,0,5,6,4] [] [] t159292 = true := by
  decide +kernel
def t159291 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t159291_ok : checkTreeNode 12 85 13 [1,2,0,8,9,7,0,0,5,6,4] [12] [] t159291 = true := by
  decide +kernel
def t159290 : CertTree := (.conflictDup 5 7 7 9)
theorem t159290_ok : checkTreeNode 12 85 13 [1,2,0,0,7,9,8,12,5,6,4] [] [] t159290 = true := by
  decide +kernel
def t159289 : CertTree := (.branch false t187200 [(2,t187201),(7,t187202)])
theorem t159289_ok : checkTreeNode 12 85 13 [1,2,0,12,7,9,8,0,5,6,4] [] [] t159289 = true := by
  dsimp only [t159289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187200_ok,t187201_ok,t187202_ok]
  decide +kernel
def t159288 : CertTree := (.conflictDup 0 3 8 11)
theorem t159288_ok : checkTreeNode 12 85 13 [1,2,12,0,7,9,8,0,5,6,4] [] [] t159288 = true := by
  decide +kernel
def t159287 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t159287_ok : checkTreeNode 12 85 13 [1,2,0,0,7,9,8,0,5,6,4] [12] [] t159287 = true := by
  decide +kernel
def t159286 : CertTree := (.branch false t187197 [(2,t187198),(5,t187199)])
theorem t159286_ok : checkTreeNode 12 85 13 [1,2,0,9,7,0,8,12,5,6,4] [] [] t159286 = true := by
  dsimp only [t159286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187197_ok,t187198_ok,t187199_ok]
  decide +kernel
def t159285 : CertTree := (.branch false t187194 [(2,t187195),(7,t187196)])
theorem t159285_ok : checkTreeNode 12 85 13 [1,2,0,9,7,12,8,0,5,6,4] [] [] t159285 = true := by
  dsimp only [t159285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187194_ok,t187195_ok,t187196_ok]
  decide +kernel
def t159284 : CertTree := (.conflictDup 0 3 8 11)
theorem t159284_ok : checkTreeNode 12 85 13 [1,2,12,9,7,0,8,0,5,6,4] [] [] t159284 = true := by
  decide +kernel
def t159283 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t159283_ok : checkTreeNode 12 85 13 [1,2,0,9,7,0,8,0,5,6,4] [12] [] t159283 = true := by
  decide +kernel
def t159282 : CertTree := (.conflictDup 5 7 7 9)
theorem t159282_ok : checkTreeNode 12 85 13 [1,2,0,7,0,9,8,12,5,6,4] [] [] t159282 = true := by
  decide +kernel
def t159281 : CertTree := (.branch false t187191 [(2,t187192),(7,t187193)])
theorem t159281_ok : checkTreeNode 12 85 13 [1,2,0,7,12,9,8,0,5,6,4] [] [] t159281 = true := by
  dsimp only [t159281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187191_ok,t187192_ok,t187193_ok]
  decide +kernel
def t159280 : CertTree := (.conflictDup 0 3 8 11)
theorem t159280_ok : checkTreeNode 12 85 13 [1,2,12,7,0,9,8,0,5,6,4] [] [] t159280 = true := by
  decide +kernel
def t159279 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159279_ok : checkTreeNode 12 85 13 [1,2,0,7,0,9,8,0,5,6,4] [12] [] t159279 = true := by
  decide +kernel
def t159278 : CertTree := (.branch false t187188 [(2,t187189),(5,t187190)])
theorem t159278_ok : checkTreeNode 12 85 13 [1,2,0,7,9,0,8,12,5,6,4] [] [] t159278 = true := by
  dsimp only [t159278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187188_ok,t187189_ok,t187190_ok]
  decide +kernel
def t159277 : CertTree := (.branch false t187185 [(2,t187186),(7,t187187)])
theorem t159277_ok : checkTreeNode 12 85 13 [1,2,0,7,9,12,8,0,5,6,4] [] [] t159277 = true := by
  dsimp only [t159277, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187185_ok,t187186_ok,t187187_ok]
  decide +kernel
def t159276 : CertTree := (.conflictDup 0 3 8 11)
theorem t159276_ok : checkTreeNode 12 85 13 [1,2,12,7,9,0,8,0,5,6,4] [] [] t159276 = true := by
  decide +kernel
def t159275 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t159275_ok : checkTreeNode 12 85 13 [1,2,0,7,9,0,8,0,5,6,4] [12] [] t159275 = true := by
  decide +kernel
def t159274 : CertTree := (.conflictDup 5 7 7 9)
theorem t159274_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,9,12,5,6,4] [] [] t159274 = true := by
  decide +kernel
def t159273 : CertTree := (.branch false t187182 [(2,t187183),(7,t187184)])
theorem t159273_ok : checkTreeNode 12 85 13 [1,2,0,7,12,8,9,0,5,6,4] [] [] t159273 = true := by
  dsimp only [t159273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187182_ok,t187183_ok,t187184_ok]
  decide +kernel
def t159272 : CertTree := (.conflictDup 0 3 8 11)
theorem t159272_ok : checkTreeNode 12 85 13 [1,2,12,7,0,8,9,0,5,6,4] [] [] t159272 = true := by
  decide +kernel
def t159271 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t159271_ok : checkTreeNode 12 85 13 [1,2,0,7,0,8,9,0,5,6,4] [12] [] t159271 = true := by
  decide +kernel
def t159270 : CertTree := (.conflictDup 4 6 7 9)
theorem t159270_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,0,12,5,6,4] [] [] t159270 = true := by
  decide +kernel
def t159269 : CertTree := (.branch false t187179 [(2,t187180),(7,t187181)])
theorem t159269_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,12,0,5,6,4] [] [] t159269 = true := by
  dsimp only [t159269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187179_ok,t187180_ok,t187181_ok]
  decide +kernel
def t159268 : CertTree := (.conflictDup 0 3 8 11)
theorem t159268_ok : checkTreeNode 12 85 13 [1,2,12,7,9,8,0,0,5,6,4] [] [] t159268 = true := by
  decide +kernel
def t159267 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t159267_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,0,0,5,6,4] [12] [] t159267 = true := by
  decide +kernel
def t159266 : CertTree := (.conflictDup 5 7 8 11)
theorem t159266_ok : checkTreeNode 12 85 13 [1,2,0,8,9,7,12,6,5,10,4] [] [] t159266 = true := by
  decide +kernel
def t159265 : CertTree := (.conflictDup 1 3 9 11)
theorem t159265_ok : checkTreeNode 12 85 13 [1,2,12,8,9,7,0,6,5,10,4] [] [] t159265 = true := by
  decide +kernel
def t159264 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159264_ok : checkTreeNode 12 85 13 [1,2,0,8,9,7,0,6,5,10,4] [12] [] t159264 = true := by
  decide +kernel
def t159263 : CertTree := (.conflictDup 6 8 8 11)
theorem t159263_ok : checkTreeNode 12 85 13 [1,2,0,10,7,8,12,6,5,9,4] [] [] t159263 = true := by
  decide +kernel
def t159262 : CertTree := (.conflictDup 1 3 8 10)
theorem t159262_ok : checkTreeNode 12 85 13 [1,2,12,10,7,8,0,6,5,9,4] [] [] t159262 = true := by
  decide +kernel
def t159261 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159261_ok : checkTreeNode 12 85 13 [1,2,0,10,7,8,0,6,5,9,4] [12] [] t159261 = true := by
  decide +kernel
def t159260 : CertTree := (.conflictDup 6 8 8 11)
theorem t159260_ok : checkTreeNode 12 85 13 [1,2,0,8,7,10,12,6,5,9,4] [] [] t159260 = true := by
  decide +kernel
def t159259 : CertTree := (.conflictDup 1 3 8 10)
theorem t159259_ok : checkTreeNode 12 85 13 [1,2,12,8,7,10,0,6,5,9,4] [] [] t159259 = true := by
  decide +kernel
def t159258 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159258_ok : checkTreeNode 12 85 13 [1,2,0,8,7,10,0,6,5,9,4] [12] [] t159258 = true := by
  decide +kernel
def t159257 : CertTree := (.dual 6 [(1,p 0x24418820c2)] [])
theorem t159257_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,12,6,5,10,4] [] [] t159257 = true := by
  decide +kernel
def t159256 : CertTree := (.conflictDup 1 3 9 11)
theorem t159256_ok : checkTreeNode 12 85 13 [1,2,12,7,9,8,0,6,5,10,4] [] [] t159256 = true := by
  decide +kernel
def t159255 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159255_ok : checkTreeNode 12 85 13 [1,2,0,7,9,8,0,6,5,10,4] [12] [] t159255 = true := by
  decide +kernel
def t120334 : CertTree := (.branch false t159311 [(2,t159312),(3,t159313),(7,t159314)])
theorem t120334_ok : checkTreeNode 12 85 12 [1,2,0,0,8,9,7,0,5,6,4] [] [] t120334 = true := by
  dsimp only [t120334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159311_ok,t159312_ok,t159313_ok,t159314_ok]
  decide +kernel
def t120333 : CertTree := (.branch false t159307 [(2,t159308),(5,t159309),(7,t159310)])
theorem t120333_ok : checkTreeNode 12 85 12 [1,2,0,9,8,0,7,0,5,6,4] [] [] t120333 = true := by
  dsimp only [t120333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159307_ok,t159308_ok,t159309_ok,t159310_ok]
  decide +kernel
def t120332 : CertTree := (.branch false t159303 [(2,t159304),(4,t159305),(7,t159306)])
theorem t120332_ok : checkTreeNode 12 85 12 [1,2,0,8,0,9,7,0,5,6,4] [] [] t120332 = true := by
  dsimp only [t120332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159303_ok,t159304_ok,t159305_ok,t159306_ok]
  decide +kernel
def t120331 : CertTree := (.branch false t159299 [(2,t159300),(5,t159301),(7,t159302)])
theorem t120331_ok : checkTreeNode 12 85 12 [1,2,0,8,9,0,7,0,5,6,4] [] [] t120331 = true := by
  dsimp only [t120331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159299_ok,t159300_ok,t159301_ok,t159302_ok]
  decide +kernel
def t120330 : CertTree := (.branch false t159295 [(2,t159296),(4,t159297),(7,t159298)])
theorem t120330_ok : checkTreeNode 12 85 12 [1,2,0,8,0,7,9,0,5,6,4] [] [] t120330 = true := by
  dsimp only [t120330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159295_ok,t159296_ok,t159297_ok,t159298_ok]
  decide +kernel
def t120329 : CertTree := (.branch false t159291 [(2,t159292),(6,t159293),(7,t159294)])
theorem t120329_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,0,0,5,6,4] [] [] t120329 = true := by
  dsimp only [t120329, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159291_ok,t159292_ok,t159293_ok,t159294_ok]
  decide +kernel
def t120328 : CertTree := (.branch false t159287 [(2,t159288),(3,t159289),(7,t159290)])
theorem t120328_ok : checkTreeNode 12 85 12 [1,2,0,0,7,9,8,0,5,6,4] [] [] t120328 = true := by
  dsimp only [t120328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159287_ok,t159288_ok,t159289_ok,t159290_ok]
  decide +kernel
def t120327 : CertTree := (.branch false t159283 [(2,t159284),(5,t159285),(7,t159286)])
theorem t120327_ok : checkTreeNode 12 85 12 [1,2,0,9,7,0,8,0,5,6,4] [] [] t120327 = true := by
  dsimp only [t120327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159283_ok,t159284_ok,t159285_ok,t159286_ok]
  decide +kernel
def t120326 : CertTree := (.branch false t159279 [(2,t159280),(4,t159281),(7,t159282)])
theorem t120326_ok : checkTreeNode 12 85 12 [1,2,0,7,0,9,8,0,5,6,4] [] [] t120326 = true := by
  dsimp only [t120326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159279_ok,t159280_ok,t159281_ok,t159282_ok]
  decide +kernel
def t120325 : CertTree := (.branch false t159275 [(2,t159276),(5,t159277),(7,t159278)])
theorem t120325_ok : checkTreeNode 12 85 12 [1,2,0,7,9,0,8,0,5,6,4] [] [] t120325 = true := by
  dsimp only [t120325, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159275_ok,t159276_ok,t159277_ok,t159278_ok]
  decide +kernel
def t120324 : CertTree := (.branch false t159271 [(2,t159272),(4,t159273),(7,t159274)])
theorem t120324_ok : checkTreeNode 12 85 12 [1,2,0,7,0,8,9,0,5,6,4] [] [] t120324 = true := by
  dsimp only [t120324, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159271_ok,t159272_ok,t159273_ok,t159274_ok]
  decide +kernel
def t120323 : CertTree := (.branch false t159267 [(2,t159268),(6,t159269),(7,t159270)])
theorem t120323_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,0,0,5,6,4] [] [] t120323 = true := by
  dsimp only [t120323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159267_ok,t159268_ok,t159269_ok,t159270_ok]
  decide +kernel
def t120322 : CertTree := (.branch false t159264 [(2,t159265),(6,t159266)])
theorem t120322_ok : checkTreeNode 12 85 12 [1,2,0,8,9,7,0,6,5,10,4] [] [] t120322 = true := by
  dsimp only [t120322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159264_ok,t159265_ok,t159266_ok]
  decide +kernel
def t120321 : CertTree := (.branch false t159261 [(2,t159262),(6,t159263)])
theorem t120321_ok : checkTreeNode 12 85 12 [1,2,0,10,7,8,0,6,5,9,4] [] [] t120321 = true := by
  dsimp only [t120321, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159261_ok,t159262_ok,t159263_ok]
  decide +kernel
def t120320 : CertTree := (.branch false t159258 [(2,t159259),(6,t159260)])
theorem t120320_ok : checkTreeNode 12 85 12 [1,2,0,8,7,10,0,6,5,9,4] [] [] t120320 = true := by
  dsimp only [t120320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159258_ok,t159259_ok,t159260_ok]
  decide +kernel
def t120319 : CertTree := (.branch false t159255 [(2,t159256),(6,t159257)])
theorem t120319_ok : checkTreeNode 12 85 12 [1,2,0,7,9,8,0,6,5,10,4] [] [] t120319 = true := by
  dsimp only [t120319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159255_ok,t159256_ok,t159257_ok]
  decide +kernel
def t83360 : CertTree := (.advance 8 10 t120334)
theorem t83360_ok : checkTreeNode 12 85 11 [1,2,0,0,8,9,7,0,5,6,4] [] [] t83360 = true := by
  dsimp only [t83360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120334_ok]
  decide +kernel
def t83359 : CertTree := (.advance 8 10 t120333)
theorem t83359_ok : checkTreeNode 12 85 11 [1,2,0,9,8,0,7,0,5,6,4] [] [] t83359 = true := by
  dsimp only [t83359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120333_ok]
  decide +kernel
def t83358 : CertTree := (.advance 8 10 t120332)
theorem t83358_ok : checkTreeNode 12 85 11 [1,2,0,8,0,9,7,0,5,6,4] [] [] t83358 = true := by
  dsimp only [t83358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120332_ok]
  decide +kernel
def t83357 : CertTree := (.advance 8 10 t120331)
theorem t83357_ok : checkTreeNode 12 85 11 [1,2,0,8,9,0,7,0,5,6,4] [] [] t83357 = true := by
  dsimp only [t83357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120331_ok]
  decide +kernel
def t83356 : CertTree := (.advance 8 10 t120330)
theorem t83356_ok : checkTreeNode 12 85 11 [1,2,0,8,0,7,9,0,5,6,4] [] [] t83356 = true := by
  dsimp only [t83356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120330_ok]
  decide +kernel
def t83355 : CertTree := (.advance 8 10 t120329)
theorem t83355_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,0,5,6,4] [] [] t83355 = true := by
  dsimp only [t83355, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120329_ok]
  decide +kernel
def t83354 : CertTree := (.advance 8 10 t120328)
theorem t83354_ok : checkTreeNode 12 85 11 [1,2,0,0,7,9,8,0,5,6,4] [] [] t83354 = true := by
  dsimp only [t83354, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120328_ok]
  decide +kernel
def t83353 : CertTree := (.advance 8 10 t120327)
theorem t83353_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,8,0,5,6,4] [] [] t83353 = true := by
  dsimp only [t83353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120327_ok]
  decide +kernel
def t83352 : CertTree := (.advance 8 10 t120326)
theorem t83352_ok : checkTreeNode 12 85 11 [1,2,0,7,0,9,8,0,5,6,4] [] [] t83352 = true := by
  dsimp only [t83352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120326_ok]
  decide +kernel
def t83351 : CertTree := (.advance 8 10 t120325)
theorem t83351_ok : checkTreeNode 12 85 11 [1,2,0,7,9,0,8,0,5,6,4] [] [] t83351 = true := by
  dsimp only [t83351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120325_ok]
  decide +kernel
def t83350 : CertTree := (.advance 8 10 t120324)
theorem t83350_ok : checkTreeNode 12 85 11 [1,2,0,7,0,8,9,0,5,6,4] [] [] t83350 = true := by
  dsimp only [t83350, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120324_ok]
  decide +kernel
def t83349 : CertTree := (.advance 8 10 t120323)
theorem t83349_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,0,5,6,4] [] [] t83349 = true := by
  dsimp only [t83349, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120323_ok]
  decide +kernel
def t83348 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t83348_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,10,6,5,9,4] [] [] t83348 = true := by
  decide +kernel
def t83347 : CertTree := (.conflictDup 3 5 8 11)
theorem t83347_ok : checkTreeNode 12 85 11 [1,2,0,10,8,7,0,6,5,9,4] [] [] t83347 = true := by
  decide +kernel
def t83346 : CertTree := (.conflictDup 0 3 9 11)
theorem t83346_ok : checkTreeNode 12 85 11 [1,2,10,0,8,7,0,6,5,9,4] [] [] t83346 = true := by
  decide +kernel
def t83345 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83345_ok : checkTreeNode 12 85 11 [1,2,0,0,8,7,0,6,5,9,4] [10] [] t83345 = true := by
  decide +kernel
def t83344 : CertTree := (.conflictDup 4 6 8 10)
theorem t83344_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,6,5,10,4] [] [] t83344 = true := by
  decide +kernel
def t83343 : CertTree := (.conflictDup 3 5 5 7)
theorem t83343_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,10,6,5,0,4] [] [] t83343 = true := by
  decide +kernel
def t83342 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t83342_ok : checkTreeNode 12 85 11 [1,2,10,9,8,7,0,6,5,0,4] [] [] t83342 = true := by
  decide +kernel
def t83341 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83341_ok : checkTreeNode 12 85 11 [1,2,0,9,8,7,0,6,5,0,4] [10] [] t83341 = true := by
  decide +kernel
def t83340 : CertTree := (.advance 7 9 t120322)
theorem t83340_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,6,5,10,4] [] [] t83340 = true := by
  dsimp only [t83340, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120322_ok]
  decide +kernel
def t83339 : CertTree := (.conflictDup 4 6 6 8)
theorem t83339_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,10,6,5,0,4] [] [] t83339 = true := by
  decide +kernel
def t83338 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t83338_ok : checkTreeNode 12 85 11 [1,2,10,8,9,7,0,6,5,0,4] [] [] t83338 = true := by
  decide +kernel
def t83337 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83337_ok : checkTreeNode 12 85 11 [1,2,0,8,9,7,0,6,5,0,4] [10] [] t83337 = true := by
  decide +kernel
def t83336 : CertTree := (.conflictDup 3 5 6 8)
theorem t83336_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,10,6,5,8,4] [] [] t83336 = true := by
  decide +kernel
def t83335 : CertTree := (.conflictDup 4 6 8 11)
theorem t83335_ok : checkTreeNode 12 85 11 [1,2,0,9,7,10,0,6,5,8,4] [] [] t83335 = true := by
  decide +kernel
def t83334 : CertTree := (.conflictDup 1 3 9 11)
theorem t83334_ok : checkTreeNode 12 85 11 [1,2,10,9,7,0,0,6,5,8,4] [] [] t83334 = true := by
  decide +kernel
def t83333 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83333_ok : checkTreeNode 12 85 11 [1,2,0,9,7,0,0,6,5,8,4] [10] [] t83333 = true := by
  decide +kernel
def t83332 : CertTree := (.conflictDup 5 7 8 11)
theorem t83332_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,10,6,5,9,4] [] [] t83332 = true := by
  decide +kernel
def t83331 : CertTree := (.advance 7 9 t120321)
theorem t83331_ok : checkTreeNode 12 85 11 [1,2,0,10,7,8,0,6,5,9,4] [] [] t83331 = true := by
  dsimp only [t83331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120321_ok]
  decide +kernel
def t83330 : CertTree := (.conflictDup 0 3 9 11)
theorem t83330_ok : checkTreeNode 12 85 11 [1,2,10,0,7,8,0,6,5,9,4] [] [] t83330 = true := by
  decide +kernel
def t83329 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t83329_ok : checkTreeNode 12 85 11 [1,2,0,0,7,8,0,6,5,9,4] [10] [] t83329 = true := by
  decide +kernel
def t83328 : CertTree := (.conflictDup 4 6 8 10)
theorem t83328_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,6,5,10,4] [] [] t83328 = true := by
  decide +kernel
def t83327 : CertTree := (.conflictDup 3 5 6 8)
theorem t83327_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,10,6,5,0,4] [] [] t83327 = true := by
  decide +kernel
def t83326 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t83326_ok : checkTreeNode 12 85 11 [1,2,10,9,7,8,0,6,5,0,4] [] [] t83326 = true := by
  decide +kernel
def t83325 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83325_ok : checkTreeNode 12 85 11 [1,2,0,9,7,8,0,6,5,0,4] [10] [] t83325 = true := by
  decide +kernel
def t83324 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t83324_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,10,6,5,9,4] [] [] t83324 = true := by
  decide +kernel
def t83323 : CertTree := (.advance 7 9 t120320)
theorem t83323_ok : checkTreeNode 12 85 11 [1,2,0,8,7,10,0,6,5,9,4] [] [] t83323 = true := by
  dsimp only [t83323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120320_ok]
  decide +kernel
def t83322 : CertTree := (.conflictDup 0 3 9 11)
theorem t83322_ok : checkTreeNode 12 85 11 [1,2,10,8,7,0,0,6,5,9,4] [] [] t83322 = true := by
  decide +kernel
def t83321 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83321_ok : checkTreeNode 12 85 11 [1,2,0,8,7,0,0,6,5,9,4] [10] [] t83321 = true := by
  decide +kernel
def t83320 : CertTree := (.conflictDup 3 5 8 10)
theorem t83320_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,6,5,10,4] [] [] t83320 = true := by
  decide +kernel
def t83319 : CertTree := (.conflictDup 4 6 6 8)
theorem t83319_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,10,6,5,0,4] [] [] t83319 = true := by
  decide +kernel
def t83318 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c8),(1,p 0x5cb5245a904c839839ca),(2,p 0x5cb5245a9044839839ca),(3,p 0x172d492239cc),(1,p 0xb52839ce)] [])
theorem t83318_ok : checkTreeNode 12 85 11 [1,2,10,8,7,9,0,6,5,0,4] [] [] t83318 = true := by
  decide +kernel
def t83317 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83317_ok : checkTreeNode 12 85 11 [1,2,0,8,7,9,0,6,5,0,4] [10] [] t83317 = true := by
  decide +kernel
def t83316 : CertTree := (.advance 7 9 t120319)
theorem t83316_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,6,5,10,4] [] [] t83316 = true := by
  dsimp only [t83316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120319_ok]
  decide +kernel
def t83315 : CertTree := (.conflictDup 3 5 6 8)
theorem t83315_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,10,6,5,0,4] [] [] t83315 = true := by
  decide +kernel
def t83314 : CertTree := (.conflictDup 2 4 4 6)
theorem t83314_ok : checkTreeNode 12 85 11 [1,2,10,7,9,8,0,6,5,0,4] [] [] t83314 = true := by
  decide +kernel
def t83313 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83313_ok : checkTreeNode 12 85 11 [1,2,0,7,9,8,0,6,5,0,4] [10] [] t83313 = true := by
  decide +kernel
def t83312 : CertTree := (.dual 9 [(1,p 0x4c831439882c518828c2)] [])
theorem t83312_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,10,6,5,9,4] [] [] t83312 = true := by
  decide +kernel
def t83311 : CertTree := (.conflictDup 4 6 8 11)
theorem t83311_ok : checkTreeNode 12 85 11 [1,2,0,7,8,10,0,6,5,9,4] [] [] t83311 = true := by
  decide +kernel
def t83310 : CertTree := (.conflictDup 0 3 9 11)
theorem t83310_ok : checkTreeNode 12 85 11 [1,2,10,7,8,0,0,6,5,9,4] [] [] t83310 = true := by
  decide +kernel
def t83309 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83309_ok : checkTreeNode 12 85 11 [1,2,0,7,8,0,0,6,5,9,4] [10] [] t83309 = true := by
  decide +kernel
def t83308 : CertTree := (.conflictDup 3 5 8 10)
theorem t83308_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,6,5,10,4] [] [] t83308 = true := by
  decide +kernel
def t83307 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t83307_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,10,6,5,0,4] [] [] t83307 = true := by
  decide +kernel
def t83306 : CertTree := (.conflictDup 2 4 4 6)
theorem t83306_ok : checkTreeNode 12 85 11 [1,2,10,7,8,9,0,6,5,0,4] [] [] t83306 = true := by
  decide +kernel
def t83305 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t83305_ok : checkTreeNode 12 85 11 [1,2,0,7,8,9,0,6,5,0,4] [10] [] t83305 = true := by
  decide +kernel
def t47653 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t47653_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,9,5,6,4] [] [] t47653 = true := by
  decide +kernel
def t47652 : CertTree := (.advance 9 11 t83360)
theorem t47652_ok : checkTreeNode 12 85 10 [1,2,0,0,8,9,7,0,5,6,4] [] [] t47652 = true := by
  dsimp only [t47652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83360_ok]
  decide +kernel
def t47651 : CertTree := (.advance 9 11 t83359)
theorem t47651_ok : checkTreeNode 12 85 10 [1,2,0,9,8,0,7,0,5,6,4] [] [] t47651 = true := by
  dsimp only [t47651, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83359_ok]
  decide +kernel
def t47650 : CertTree := (.conflictDup 1 3 8 10)
theorem t47650_ok : checkTreeNode 12 85 10 [1,2,9,0,8,0,7,0,5,6,4] [] [] t47650 = true := by
  decide +kernel
def t47649 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t47649_ok : checkTreeNode 12 85 10 [1,2,0,0,8,0,7,0,5,6,4] [9] [] t47649 = true := by
  decide +kernel
def t47648 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47648_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,9,5,6,4] [] [] t47648 = true := by
  decide +kernel
def t47647 : CertTree := (.advance 9 11 t83358)
theorem t47647_ok : checkTreeNode 12 85 10 [1,2,0,8,0,9,7,0,5,6,4] [] [] t47647 = true := by
  dsimp only [t47647, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83358_ok]
  decide +kernel
def t47646 : CertTree := (.advance 9 11 t83357)
theorem t47646_ok : checkTreeNode 12 85 10 [1,2,0,8,9,0,7,0,5,6,4] [] [] t47646 = true := by
  dsimp only [t47646, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83357_ok]
  decide +kernel
def t47645 : CertTree := (.conflictDup 1 3 8 10)
theorem t47645_ok : checkTreeNode 12 85 10 [1,2,9,8,0,0,7,0,5,6,4] [] [] t47645 = true := by
  decide +kernel
def t47644 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t47644_ok : checkTreeNode 12 85 10 [1,2,0,8,0,0,7,0,5,6,4] [9] [] t47644 = true := by
  decide +kernel
def t47643 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t47643_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,9,5,6,4] [] [] t47643 = true := by
  decide +kernel
def t47642 : CertTree := (.advance 9 11 t83356)
theorem t47642_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,9,0,5,6,4] [] [] t47642 = true := by
  dsimp only [t47642, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83356_ok]
  decide +kernel
def t47641 : CertTree := (.advance 9 11 t83355)
theorem t47641_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,0,0,5,6,4] [] [] t47641 = true := by
  dsimp only [t47641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83355_ok]
  decide +kernel
def t47640 : CertTree := (.conflictDup 1 3 8 10)
theorem t47640_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,0,0,5,6,4] [] [] t47640 = true := by
  decide +kernel
def t47639 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t47639_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,0,5,6,4] [9] [] t47639 = true := by
  decide +kernel
def t47638 : CertTree := (.dual 10000 [(3333,p 0x78c628b1c318818c2),(3334,p 0x2108)] [])
theorem t47638_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,9,5,6,4] [] [] t47638 = true := by
  decide +kernel
def t47637 : CertTree := (.advance 9 11 t83354)
theorem t47637_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,8,0,5,6,4] [] [] t47637 = true := by
  dsimp only [t47637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83354_ok]
  decide +kernel
def t47636 : CertTree := (.advance 9 11 t83353)
theorem t47636_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,8,0,5,6,4] [] [] t47636 = true := by
  dsimp only [t47636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83353_ok]
  decide +kernel
def t47635 : CertTree := (.conflictDup 1 3 8 10)
theorem t47635_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,8,0,5,6,4] [] [] t47635 = true := by
  decide +kernel
def t47634 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t47634_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,8,0,5,6,4] [9] [] t47634 = true := by
  decide +kernel
def t47633 : CertTree := (.dual 10002 [(1667,p 0x89e314824418820c2),(1666,p 0x294a)] [])
theorem t47633_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,9,5,6,4] [] [] t47633 = true := by
  decide +kernel
def t47632 : CertTree := (.advance 9 11 t83352)
theorem t47632_ok : checkTreeNode 12 85 10 [1,2,0,7,0,9,8,0,5,6,4] [] [] t47632 = true := by
  dsimp only [t47632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83352_ok]
  decide +kernel
def t47631 : CertTree := (.advance 9 11 t83351)
theorem t47631_ok : checkTreeNode 12 85 10 [1,2,0,7,9,0,8,0,5,6,4] [] [] t47631 = true := by
  dsimp only [t47631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83351_ok]
  decide +kernel
def t47630 : CertTree := (.conflictDup 1 3 8 10)
theorem t47630_ok : checkTreeNode 12 85 10 [1,2,9,7,0,0,8,0,5,6,4] [] [] t47630 = true := by
  decide +kernel
def t47629 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t47629_ok : checkTreeNode 12 85 10 [1,2,0,7,0,0,8,0,5,6,4] [9] [] t47629 = true := by
  decide +kernel
def t47628 : CertTree := (.dual 10002 [(1667,p 0x1320e61a314824418820c2),(1666,p 0x739c294a),(1667,p 0x294a)] [])
theorem t47628_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,9,5,6,4] [] [] t47628 = true := by
  decide +kernel
def t47627 : CertTree := (.advance 9 11 t83350)
theorem t47627_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,9,0,5,6,4] [] [] t47627 = true := by
  dsimp only [t47627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83350_ok]
  decide +kernel
def t47626 : CertTree := (.advance 9 11 t83349)
theorem t47626_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,0,0,5,6,4] [] [] t47626 = true := by
  dsimp only [t47626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83349_ok]
  decide +kernel
def t47625 : CertTree := (.conflictDup 1 3 8 10)
theorem t47625_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,0,0,5,6,4] [] [] t47625 = true := by
  decide +kernel
def t47624 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t47624_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,0,5,6,4] [9] [] t47624 = true := by
  decide +kernel
def t47623 : CertTree := (.branch false t83345 [(2,t83346),(3,t83347),(6,t83348)])
theorem t47623_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,6,5,9,4] [] [] t47623 = true := by
  dsimp only [t47623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83345_ok,t83346_ok,t83347_ok,t83348_ok]
  decide +kernel
def t47622 : CertTree := (.conflictDup 4 6 6 8)
theorem t47622_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,9,6,5,0,4] [] [] t47622 = true := by
  decide +kernel
def t47621 : CertTree := (.branch false t83341 [(2,t83342),(6,t83343),(9,t83344)])
theorem t47621_ok : checkTreeNode 12 85 10 [1,2,0,9,8,7,0,6,5,0,4] [] [] t47621 = true := by
  dsimp only [t47621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83341_ok,t83342_ok,t83343_ok,t83344_ok]
  decide +kernel
def t47620 : CertTree := (.conflictDup 1 3 7 9)
theorem t47620_ok : checkTreeNode 12 85 10 [1,2,9,0,8,7,0,6,5,0,4] [] [] t47620 = true := by
  decide +kernel
def t47619 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t47619_ok : checkTreeNode 12 85 10 [1,2,0,0,8,7,0,6,5,0,4] [9] [] t47619 = true := by
  decide +kernel
def t47618 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t47618_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,6,5,9,4] [] [] t47618 = true := by
  decide +kernel
def t47617 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47617_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,9,6,5,0,4] [] [] t47617 = true := by
  decide +kernel
def t47616 : CertTree := (.branch false t83337 [(2,t83338),(6,t83339),(9,t83340)])
theorem t47616_ok : checkTreeNode 12 85 10 [1,2,0,8,9,7,0,6,5,0,4] [] [] t47616 = true := by
  dsimp only [t47616, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83337_ok,t83338_ok,t83339_ok,t83340_ok]
  decide +kernel
def t47615 : CertTree := (.conflictDup 1 3 7 9)
theorem t47615_ok : checkTreeNode 12 85 10 [1,2,9,8,0,7,0,6,5,0,4] [] [] t47615 = true := by
  decide +kernel
def t47614 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47614_ok : checkTreeNode 12 85 10 [1,2,0,8,0,7,0,6,5,0,4] [9] [] t47614 = true := by
  decide +kernel
def t47613 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t47613_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,9,6,5,8,4] [] [] t47613 = true := by
  decide +kernel
def t47612 : CertTree := (.dual 10000 [(3333,p 0x88e730b1c318818c2),(3334,p 0x2108)] [])
theorem t47612_ok : checkTreeNode 12 85 10 [1,2,0,0,7,9,0,6,5,8,4] [] [] t47612 = true := by
  decide +kernel
def t47611 : CertTree := (.branch false t83333 [(2,t83334),(5,t83335),(6,t83336)])
theorem t47611_ok : checkTreeNode 12 85 10 [1,2,0,9,7,0,0,6,5,8,4] [] [] t47611 = true := by
  dsimp only [t47611, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83333_ok,t83334_ok,t83335_ok,t83336_ok]
  decide +kernel
def t47610 : CertTree := (.conflictDup 0 3 9 11)
theorem t47610_ok : checkTreeNode 12 85 10 [1,2,9,0,7,0,0,6,5,8,4] [] [] t47610 = true := by
  decide +kernel
def t47609 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t47609_ok : checkTreeNode 12 85 10 [1,2,0,0,7,0,0,6,5,8,4] [9] [] t47609 = true := by
  decide +kernel
def t47608 : CertTree := (.branch false t83329 [(2,t83330),(3,t83331),(6,t83332)])
theorem t47608_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,6,5,9,4] [] [] t47608 = true := by
  dsimp only [t47608, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83329_ok,t83330_ok,t83331_ok,t83332_ok]
  decide +kernel
def t47607 : CertTree := (.conflictDup 4 6 6 8)
theorem t47607_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,9,6,5,0,4] [] [] t47607 = true := by
  decide +kernel
def t47606 : CertTree := (.branch false t83325 [(2,t83326),(6,t83327),(9,t83328)])
theorem t47606_ok : checkTreeNode 12 85 10 [1,2,0,9,7,8,0,6,5,0,4] [] [] t47606 = true := by
  dsimp only [t47606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83325_ok,t83326_ok,t83327_ok,t83328_ok]
  decide +kernel
def t47605 : CertTree := (.conflictDup 1 3 7 9)
theorem t47605_ok : checkTreeNode 12 85 10 [1,2,9,0,7,8,0,6,5,0,4] [] [] t47605 = true := by
  decide +kernel
def t47604 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t47604_ok : checkTreeNode 12 85 10 [1,2,0,0,7,8,0,6,5,0,4] [9] [] t47604 = true := by
  decide +kernel
def t47603 : CertTree := (.branch false t83321 [(2,t83322),(5,t83323),(6,t83324)])
theorem t47603_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,6,5,9,4] [] [] t47603 = true := by
  dsimp only [t47603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83321_ok,t83322_ok,t83323_ok,t83324_ok]
  decide +kernel
def t47602 : CertTree := (.conflictDup 3 5 6 8)
theorem t47602_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,9,6,5,0,4] [] [] t47602 = true := by
  decide +kernel
def t47601 : CertTree := (.branch false t83317 [(2,t83318),(6,t83319),(9,t83320)])
theorem t47601_ok : checkTreeNode 12 85 10 [1,2,0,8,7,9,0,6,5,0,4] [] [] t47601 = true := by
  dsimp only [t47601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83317_ok,t83318_ok,t83319_ok,t83320_ok]
  decide +kernel
def t47600 : CertTree := (.conflictDup 1 3 7 9)
theorem t47600_ok : checkTreeNode 12 85 10 [1,2,9,8,7,0,0,6,5,0,4] [] [] t47600 = true := by
  decide +kernel
def t47599 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t47599_ok : checkTreeNode 12 85 10 [1,2,0,8,7,0,0,6,5,0,4] [9] [] t47599 = true := by
  decide +kernel
def t47598 : CertTree := (.dual 10002 [(1667,p 0x1320e61e314824418820c2),(1666,p 0x294a)] [])
theorem t47598_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,6,5,9,4] [] [] t47598 = true := by
  decide +kernel
def t47597 : CertTree := (.dual 10003 [(167,p 0xb96a48b5205a8e2d4626494834618830c2),(333,p 0x5cb5245a90294722394824418820c2),(1000,p 0x2e5a922d481e314824418820c2)] [])
theorem t47597_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,9,6,5,0,4] [] [] t47597 = true := by
  decide +kernel
def t47596 : CertTree := (.branch false t83313 [(2,t83314),(6,t83315),(9,t83316)])
theorem t47596_ok : checkTreeNode 12 85 10 [1,2,0,7,9,8,0,6,5,0,4] [] [] t47596 = true := by
  dsimp only [t47596, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83313_ok,t83314_ok,t83315_ok,t83316_ok]
  decide +kernel
def t47595 : CertTree := (.conflictDup 1 3 7 9)
theorem t47595_ok : checkTreeNode 12 85 10 [1,2,9,7,0,8,0,6,5,0,4] [] [] t47595 = true := by
  decide +kernel
def t47594 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t47594_ok : checkTreeNode 12 85 10 [1,2,0,7,0,8,0,6,5,0,4] [9] [] t47594 = true := by
  decide +kernel
def t47593 : CertTree := (.branch false t83309 [(2,t83310),(5,t83311),(6,t83312)])
theorem t47593_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,6,5,9,4] [] [] t47593 = true := by
  dsimp only [t47593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83309_ok,t83310_ok,t83311_ok,t83312_ok]
  decide +kernel
def t47592 : CertTree := (.conflictDup 3 5 6 8)
theorem t47592_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,9,6,5,0,4] [] [] t47592 = true := by
  decide +kernel
def t47591 : CertTree := (.branch false t83305 [(2,t83306),(6,t83307),(9,t83308)])
theorem t47591_ok : checkTreeNode 12 85 10 [1,2,0,7,8,9,0,6,5,0,4] [] [] t47591 = true := by
  dsimp only [t47591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83305_ok,t83306_ok,t83307_ok,t83308_ok]
  decide +kernel
def t47590 : CertTree := (.conflictDup 1 3 7 9)
theorem t47590_ok : checkTreeNode 12 85 10 [1,2,9,7,8,0,0,6,5,0,4] [] [] t47590 = true := by
  decide +kernel
def t47589 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t47589_ok : checkTreeNode 12 85 10 [1,2,0,7,8,0,0,6,5,0,4] [9] [] t47589 = true := by
  decide +kernel
def t24176 : CertTree := (.conflictDup 6 8 8 11)
theorem t24176_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,8,5,6,4] [] [] t24176 = true := by
  decide +kernel
def t24175 : CertTree := (.conflictDup 5 7 8 11)
theorem t24175_ok : checkTreeNode 12 85 9 [1,2,0,0,0,8,7,0,5,6,4] [] [] t24175 = true := by
  decide +kernel
def t24174 : CertTree := (.branch false t47649 [(2,t47650),(3,t47651),(5,t47652),(7,t47653)])
theorem t24174_ok : checkTreeNode 12 85 9 [1,2,0,0,8,0,7,0,5,6,4] [] [] t24174 = true := by
  dsimp only [t24174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47649_ok,t47650_ok,t47651_ok,t47652_ok,t47653_ok]
  decide +kernel
def t24173 : CertTree := (.branch false t47644 [(2,t47645),(4,t47646),(5,t47647),(7,t47648)])
theorem t24173_ok : checkTreeNode 12 85 9 [1,2,0,8,0,0,7,0,5,6,4] [] [] t24173 = true := by
  dsimp only [t24173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47644_ok,t47645_ok,t47646_ok,t47647_ok,t47648_ok]
  decide +kernel
def t24172 : CertTree := (.conflictDup 1 3 9 11)
theorem t24172_ok : checkTreeNode 12 85 9 [1,2,8,0,0,0,7,0,5,6,4] [] [] t24172 = true := by
  decide +kernel
def t24171 : CertTree := (.dual 48 [(2,p 0xb96839344f34518828c2),(1,p 0xb9283913cd2c418820c2),(2,p 0xb9083913cd24418820c2),(3,p 0x890838f34b1c318818c2),(1,p 0x84206962108)] [])
theorem t24171_ok : checkTreeNode 12 85 9 [1,2,0,0,0,0,7,0,5,6,4] [8] [] t24171 = true := by
  decide +kernel
def t24170 : CertTree := (.dual 16 [(1,p 0x2641cc34d24418820c2),(1,p 0x2641cc34d24318818c2),(2,p 0x2239cc34b1c318818c2),(2,p 0x162108)] [])
theorem t24170_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,8,5,6,4] [] [] t24170 = true := by
  decide +kernel
def t24169 : CertTree := (.conflictDup 5 7 8 11)
theorem t24169_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,0,5,6,4] [] [] t24169 = true := by
  decide +kernel
def t24168 : CertTree := (.conflictDup 4 6 8 11)
theorem t24168_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,0,5,6,4] [] [] t24168 = true := by
  decide +kernel
def t24167 : CertTree := (.branch false t47639 [(2,t47640),(4,t47641),(6,t47642),(7,t47643)])
theorem t24167_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,0,5,6,4] [] [] t24167 = true := by
  dsimp only [t24167, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47639_ok,t47640_ok,t47641_ok,t47642_ok,t47643_ok]
  decide +kernel
def t24166 : CertTree := (.conflictDup 1 3 9 11)
theorem t24166_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,0,5,6,4] [] [] t24166 = true := by
  decide +kernel
def t24165 : CertTree := (.dual 48 [(2,p 0xbae49cc44f34518828c2),(1,p 0xba641cc3cd2c418820c2),(2,p 0xba241cc3cd24418820c2),(3,p 0x8a239cc34b1c318818c2),(1,p 0x111ce7162108)] [])
theorem t24165_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,0,5,6,4] [8] [] t24165 = true := by
  decide +kernel
def t24164 : CertTree := (.dual 10000 [(3333,p 0x2268c628b1c318818c2),(3334,p 0x3c63182108)] [])
theorem t24164_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,8,5,6,4] [] [] t24164 = true := by
  decide +kernel
def t24163 : CertTree := (.branch false t47634 [(2,t47635),(3,t47636),(5,t47637),(7,t47638)])
theorem t24163_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,0,5,6,4] [] [] t24163 = true := by
  dsimp only [t24163, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47634_ok,t47635_ok,t47636_ok,t47637_ok,t47638_ok]
  decide +kernel
def t24162 : CertTree := (.conflictDup 4 6 8 11)
theorem t24162_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,0,5,6,4] [] [] t24162 = true := by
  decide +kernel
def t24161 : CertTree := (.conflictDup 3 5 8 11)
theorem t24161_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,0,5,6,4] [] [] t24161 = true := by
  decide +kernel
def t24160 : CertTree := (.conflictDup 1 3 9 11)
theorem t24160_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,0,5,6,4] [] [] t24160 = true := by
  decide +kernel
def t24159 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t24159_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,0,5,6,4] [8] [] t24159 = true := by
  decide +kernel
def t24158 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t24158_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,8,5,6,4] [] [] t24158 = true := by
  decide +kernel
def t24157 : CertTree := (.branch false t47629 [(2,t47630),(4,t47631),(5,t47632),(7,t47633)])
theorem t24157_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,0,5,6,4] [] [] t24157 = true := by
  dsimp only [t24157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47629_ok,t47630_ok,t47631_ok,t47632_ok,t47633_ok]
  decide +kernel
def t24156 : CertTree := (.branch false t47624 [(2,t47625),(4,t47626),(6,t47627),(7,t47628)])
theorem t24156_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,0,5,6,4] [] [] t24156 = true := by
  dsimp only [t24156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47624_ok,t47625_ok,t47626_ok,t47627_ok,t47628_ok]
  decide +kernel
def t24155 : CertTree := (.conflictDup 3 5 8 11)
theorem t24155_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,0,5,6,4] [] [] t24155 = true := by
  decide +kernel
def t24154 : CertTree := (.conflictDup 1 3 9 11)
theorem t24154_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,0,5,6,4] [] [] t24154 = true := by
  decide +kernel
def t24153 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t24153_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,0,5,6,4] [8] [] t24153 = true := by
  decide +kernel
def t24152 : CertTree := (.dual 16 [(1,p 0x2641cc34d24418820c2),(1,p 0x2641cc34d24318818c2),(2,p 0x2239cc34b1c318818c2),(2,p 0x162108)] [])
theorem t24152_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,6,5,8,4] [] [] t24152 = true := by
  decide +kernel
def t24151 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e44f34518828c2),(1,p 0x5cb5245a903cd2c418820c2),(2,p 0x5cb5245a903cd24418820c2),(3,p 0x2e5a9234b1c318818c2),(1,p 0x2d4a162108)] [])
theorem t24151_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,8,6,5,0,4] [] [] t24151 = true := by
  decide +kernel
def t24150 : CertTree := (.branch false t47619 [(2,t47620),(3,t47621),(6,t47622),(9,t47623)])
theorem t24150_ok : checkTreeNode 12 85 9 [1,2,0,0,8,7,0,6,5,0,4] [] [] t24150 = true := by
  dsimp only [t24150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47619_ok,t47620_ok,t47621_ok,t47622_ok,t47623_ok]
  decide +kernel
def t24149 : CertTree := (.branch false t47614 [(2,t47615),(4,t47616),(6,t47617),(9,t47618)])
theorem t24149_ok : checkTreeNode 12 85 9 [1,2,0,8,0,7,0,6,5,0,4] [] [] t24149 = true := by
  dsimp only [t24149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47614_ok,t47615_ok,t47616_ok,t47617_ok,t47618_ok]
  decide +kernel
def t24148 : CertTree := (.conflictDup 0 3 7 9)
theorem t24148_ok : checkTreeNode 12 85 9 [1,2,8,0,0,7,0,6,5,0,4] [] [] t24148 = true := by
  decide +kernel
def t24147 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e49cc44f34518828c2),(1,p 0x2e5a922d482641cc3cd2c418820c2),(2,p 0x2e5a922d482241cc3cd24418820c2),(3,p 0x172d492239cc34b1c318818c2),(1,p 0x5a941ce7162108)] [])
theorem t24147_ok : checkTreeNode 12 85 9 [1,2,0,0,0,7,0,6,5,0,4] [8] [] t24147 = true := by
  decide +kernel
def t24146 : CertTree := (.branch false t47609 [(2,t47610),(3,t47611),(5,t47612),(6,t47613)])
theorem t24146_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,6,5,8,4] [] [] t24146 = true := by
  dsimp only [t24146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47609_ok,t47610_ok,t47611_ok,t47612_ok,t47613_ok]
  decide +kernel
def t24145 : CertTree := (.dual 9999 [(333,p 0x172d4916a40b51c992628f2c518828c2),(667,p 0x172d4916a40b51c990628d2c518828c2),(333,p 0xb96a48a52078e628b1c318818c2)] [])
theorem t24145_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,8,6,5,0,4] [] [] t24145 = true := by
  decide +kernel
def t24144 : CertTree := (.branch false t47604 [(2,t47605),(3,t47606),(6,t47607),(9,t47608)])
theorem t24144_ok : checkTreeNode 12 85 9 [1,2,0,0,7,8,0,6,5,0,4] [] [] t24144 = true := by
  dsimp only [t24144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47604_ok,t47605_ok,t47606_ok,t47607_ok,t47608_ok]
  decide +kernel
def t24143 : CertTree := (.branch false t47599 [(2,t47600),(5,t47601),(6,t47602),(9,t47603)])
theorem t24143_ok : checkTreeNode 12 85 9 [1,2,0,8,7,0,0,6,5,0,4] [] [] t24143 = true := by
  dsimp only [t24143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47599_ok,t47600_ok,t47601_ok,t47602_ok,t47603_ok]
  decide +kernel
def t24142 : CertTree := (.conflictDup 0 3 7 9)
theorem t24142_ok : checkTreeNode 12 85 9 [1,2,8,0,7,0,0,6,5,0,4] [] [] t24142 = true := by
  decide +kernel
def t24141 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e990628f34518828c2),(1,p 0x2e5a922d482688e628d2c418820c2),(2,p 0x2e5a922d482288e628d24418820c2),(3,p 0x172d492278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t24141_ok : checkTreeNode 12 85 9 [1,2,0,0,7,0,0,6,5,0,4] [8] [] t24141 = true := by
  decide +kernel
def t24140 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t24140_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,6,5,8,4] [] [] t24140 = true := by
  decide +kernel
def t24139 : CertTree := (.dual 10000 [(256,p 0x172d4916a40b51c9a239482c518828c2),(513,p 0x172d4916a40b51c99e39482c518828c2),(257,p 0x172d4916a40b51c99e394824418820c2),(256,p 0xb96a48b52089e314824418820c2)] [])
theorem t24139_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,8,6,5,0,4] [] [] t24139 = true := by
  decide +kernel
def t24138 : CertTree := (.branch false t47594 [(2,t47595),(4,t47596),(6,t47597),(9,t47598)])
theorem t24138_ok : checkTreeNode 12 85 9 [1,2,0,7,0,8,0,6,5,0,4] [] [] t24138 = true := by
  dsimp only [t24138, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47594_ok,t47595_ok,t47596_ok,t47597_ok,t47598_ok]
  decide +kernel
def t24137 : CertTree := (.branch false t47589 [(2,t47590),(5,t47591),(6,t47592),(9,t47593)])
theorem t24137_ok : checkTreeNode 12 85 9 [1,2,0,7,8,0,0,6,5,0,4] [] [] t24137 = true := by
  dsimp only [t24137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47589_ok,t47590_ok,t47591_ok,t47592_ok,t47593_ok]
  decide +kernel
def t24136 : CertTree := (.conflictDup 0 3 7 9)
theorem t24136_ok : checkTreeNode 12 85 9 [1,2,8,7,0,0,0,6,5,0,4] [] [] t24136 = true := by
  decide +kernel
def t24135 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t24135_ok : checkTreeNode 12 85 9 [1,2,0,7,0,0,0,6,5,0,4] [8] [] t24135 = true := by
  decide +kernel
def t11462 : CertTree := (.dual 3 [(1,p 0x44f34b1c318818c2)] [])
theorem t11462_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,7,5,6,4] [] [] t11462 = true := by
  decide +kernel
def t11461 : CertTree := (.branch false t24171 [(2,t24172),(3,t24173),(4,t24174),(5,t24175),(7,t24176)])
theorem t11461_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,0,5,6,4] [] [] t11461 = true := by
  dsimp only [t11461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24171_ok,t24172_ok,t24173_ok,t24174_ok,t24175_ok,t24176_ok]
  decide +kernel
def t11460 : CertTree := (.branch false t24165 [(2,t24166),(3,t24167),(4,t24168),(6,t24169),(7,t24170)])
theorem t11460_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,0,5,6,4] [] [] t11460 = true := by
  dsimp only [t11460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24165_ok,t24166_ok,t24167_ok,t24168_ok,t24169_ok,t24170_ok]
  decide +kernel
def t11459 : CertTree := (.branch false t24159 [(2,t24160),(3,t24161),(5,t24162),(6,t24163),(7,t24164)])
theorem t11459_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,0,5,6,4] [] [] t11459 = true := by
  dsimp only [t11459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24159_ok,t24160_ok,t24161_ok,t24162_ok,t24163_ok,t24164_ok]
  decide +kernel
def t11458 : CertTree := (.branch false t24153 [(2,t24154),(4,t24155),(5,t24156),(6,t24157),(7,t24158)])
theorem t11458_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,0,5,6,4] [] [] t11458 = true := by
  dsimp only [t11458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24153_ok,t24154_ok,t24155_ok,t24156_ok,t24157_ok,t24158_ok]
  decide +kernel
def t11457 : CertTree := (.conflictDup 0 3 9 11)
theorem t11457_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,0,5,6,4] [] [] t11457 = true := by
  decide +kernel
def t11456 : CertTree := (.dual 48 [(2,p 0x175d344f34518828c2),(1,p 0x174d13cd2c418820c2),(2,p 0x174513cd24418820c2),(3,p 0x1144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t11456_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,0,5,6,4] [7] [] t11456 = true := by
  decide +kernel
def t11455 : CertTree := (.conflictDup 7 9 9 11)
theorem t11455_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,6,5,7,4] [] [] t11455 = true := by
  decide +kernel
def t11454 : CertTree := (.dual 10000 [(227,p 0x2e5a922d4816a39344f34518828c2),(455,p 0x2e5a922d4816a39344d2c518828c2),(113,p 0x2e5a922d4816a39344d24418820c2),(455,p 0x2e5a922d4816a3933cd24418820c2)] [])
theorem t11454_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,7,6,5,0,4] [] [] t11454 = true := by
  decide +kernel
def t11453 : CertTree := (.branch false t24147 [(2,t24148),(3,t24149),(4,t24150),(6,t24151),(9,t24152)])
theorem t11453_ok : checkTreeNode 12 85 8 [1,2,0,0,0,7,0,6,5,0,4] [] [] t11453 = true := by
  dsimp only [t11453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24147_ok,t24148_ok,t24149_ok,t24150_ok,t24151_ok,t24152_ok]
  decide +kernel
def t11452 : CertTree := (.branch false t24141 [(2,t24142),(3,t24143),(5,t24144),(6,t24145),(9,t24146)])
theorem t11452_ok : checkTreeNode 12 85 8 [1,2,0,0,7,0,0,6,5,0,4] [] [] t11452 = true := by
  dsimp only [t11452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24141_ok,t24142_ok,t24143_ok,t24144_ok,t24145_ok,t24146_ok]
  decide +kernel
def t11451 : CertTree := (.branch false t24135 [(2,t24136),(4,t24137),(5,t24138),(6,t24139),(9,t24140)])
theorem t11451_ok : checkTreeNode 12 85 8 [1,2,0,7,0,0,0,6,5,0,4] [] [] t11451 = true := by
  dsimp only [t11451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24135_ok,t24136_ok,t24137_ok,t24138_ok,t24139_ok,t24140_ok]
  decide +kernel
def t11450 : CertTree := (.dual 8 [(1,p 0x2e5a922d482689e68a41842082102),(1,p 0x2d4a1e6962108),(1,p 0x79a294a)] [])
theorem t11450_ok : checkTreeNode 12 85 8 [1,2,7,0,0,0,0,6,5,0,4] [] [] t11450 = true := by
  decide +kernel
def t11449 : CertTree := (.dual 48 [(2,p 0x5cb5245a905d344f34518828c2),(1,p 0x5cb5245a904d13cd2c418820c2),(2,p 0x5cb5245a904513cd24418820c2),(3,p 0x2e5a9244f34b1c318818c2),(1,p 0x2d4a1e6962108)] [])
theorem t11449_ok : checkTreeNode 12 85 8 [1,2,0,0,0,0,0,6,5,0,4] [7] [] t11449 = true := by
  decide +kernel
def t4597 : CertTree := (.conflictDup 0 3 9 11)
theorem t4597_ok : checkTreeNode 12 85 7 [1,2,6,0,0,0,0,0,0,5,4] [] [] t4597 = true := by
  decide +kernel
def t4596 : CertTree := (.dual 48 [(2,p 0x5d75d344f34518828c2),(1,p 0x5d74d13cd2c418820c2),(2,p 0x5d74513cd24418820c2),(3,p 0x5d144f34b1c318818c2),(1,p 0x89e6962108)] [])
theorem t4596_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,0,5,4] [6] [] t4596 = true := by
  decide +kernel
def t4595 : CertTree := (.branch false t11456 [(2,t11457),(3,t11458),(4,t11459),(5,t11460),(6,t11461),(7,t11462)])
theorem t4595_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,0,5,6,4] [] [] t4595 = true := by
  dsimp only [t4595, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11456_ok,t11457_ok,t11458_ok,t11459_ok,t11460_ok,t11461_ok,t11462_ok]
  decide +kernel
def t4594 : CertTree := (.branch false t11449 [(2,t11450),(3,t11451),(4,t11452),(5,t11453),(6,t11454),(9,t11455)])
theorem t4594_ok : checkTreeNode 12 85 7 [1,2,0,0,0,0,0,6,5,0,4] [] [] t4594 = true := by
  dsimp only [t4594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11449_ok,t11450_ok,t11451_ok,t11452_ok,t11453_ok,t11454_ok,t11455_ok]
  decide +kernel
end Pure12L85
