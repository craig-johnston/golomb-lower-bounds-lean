import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208211 : CertTree := (.conflictDup 2 5 7 10)
theorem t208211_ok : checkTreeNode 12 85 16 [1,2,15,7,6,8,10,12,11,5,4] [] [] t208211 = true := by
  decide +kernel
def t208210 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208210_ok : checkTreeNode 12 85 16 [1,2,0,7,6,8,10,12,11,5,4] [15] [] t208210 = true := by
  decide +kernel
def t208209 : CertTree := (.conflictDup 1 3 7 9)
theorem t208209_ok : checkTreeNode 12 85 16 [1,2,15,6,8,11,13,10,7,5,4] [] [] t208209 = true := by
  decide +kernel
def t208208 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t208208_ok : checkTreeNode 12 85 16 [1,2,0,6,8,11,13,10,7,5,4] [15] [] t208208 = true := by
  decide +kernel
def t201825 : CertTree := (.branch false t208210 [(2,t208211)])
theorem t201825_ok : checkTreeNode 12 85 15 [1,2,0,7,6,8,10,12,11,5,4] [] [] t201825 = true := by
  dsimp only [t201825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208210_ok,t208211_ok]
  decide +kernel
def t201824 : CertTree := (.branch false t208208 [(2,t208209)])
theorem t201824_ok : checkTreeNode 12 85 15 [1,2,0,6,8,11,13,10,7,5,4] [] [] t201824 = true := by
  dsimp only [t201824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208208_ok,t208209_ok]
  decide +kernel
def t201823 : CertTree := (.conflictDup 0 3 8 11)
theorem t201823_ok : checkTreeNode 12 85 15 [1,2,14,6,10,12,11,7,8,5,4] [] [] t201823 = true := by
  decide +kernel
def t201822 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t201822_ok : checkTreeNode 12 85 15 [1,2,0,6,10,12,11,7,8,5,4] [14] [] t201822 = true := by
  decide +kernel
def t187260 : CertTree := (.advance 4 6 t201825)
theorem t187260_ok : checkTreeNode 12 85 14 [1,2,0,7,6,8,10,12,11,5,4] [] [] t187260 = true := by
  dsimp only [t187260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201825_ok]
  decide +kernel
def t187259 : CertTree := (.conflictDup 3 6 6 10)
theorem t187259_ok : checkTreeNode 12 85 14 [1,2,0,6,13,11,8,10,7,5,4] [] [] t187259 = true := by
  decide +kernel
def t187258 : CertTree := (.conflictDup 0 3 8 11)
theorem t187258_ok : checkTreeNode 12 85 14 [1,2,13,6,0,11,8,10,7,5,4] [] [] t187258 = true := by
  decide +kernel
def t187257 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187257_ok : checkTreeNode 12 85 14 [1,2,0,6,0,11,8,10,7,5,4] [13] [] t187257 = true := by
  decide +kernel
def t187256 : CertTree := (.conflictDup 4 7 7 11)
theorem t187256_ok : checkTreeNode 12 85 14 [1,2,0,6,11,10,8,13,7,5,4] [] [] t187256 = true := by
  decide +kernel
def t187255 : CertTree := (.conflictDup 0 3 8 11)
theorem t187255_ok : checkTreeNode 12 85 14 [1,2,13,6,11,10,8,0,7,5,4] [] [] t187255 = true := by
  decide +kernel
def t187254 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187254_ok : checkTreeNode 12 85 14 [1,2,0,6,11,10,8,0,7,5,4] [13] [] t187254 = true := by
  decide +kernel
def t187253 : CertTree := (.conflictDup 4 6 6 8)
theorem t187253_ok : checkTreeNode 12 85 14 [1,2,0,6,13,8,11,10,7,5,4] [] [] t187253 = true := by
  decide +kernel
def t187252 : CertTree := (.conflictDup 0 3 8 11)
theorem t187252_ok : checkTreeNode 12 85 14 [1,2,13,6,0,8,11,10,7,5,4] [] [] t187252 = true := by
  decide +kernel
def t187251 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t187251_ok : checkTreeNode 12 85 14 [1,2,0,6,0,8,11,10,7,5,4] [13] [] t187251 = true := by
  decide +kernel
def t187250 : CertTree := (.conflictDup 4 7 7 11)
theorem t187250_ok : checkTreeNode 12 85 14 [1,2,0,6,11,8,10,13,7,5,4] [] [] t187250 = true := by
  decide +kernel
def t187249 : CertTree := (.conflictDup 0 3 8 11)
theorem t187249_ok : checkTreeNode 12 85 14 [1,2,13,6,11,8,10,0,7,5,4] [] [] t187249 = true := by
  decide +kernel
def t187248 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187248_ok : checkTreeNode 12 85 14 [1,2,0,6,11,8,10,0,7,5,4] [13] [] t187248 = true := by
  decide +kernel
def t187247 : CertTree := (.conflictDup 4 6 6 8)
theorem t187247_ok : checkTreeNode 12 85 14 [1,2,0,6,8,13,11,10,7,5,4] [] [] t187247 = true := by
  decide +kernel
def t187246 : CertTree := (.conflictDup 0 3 8 11)
theorem t187246_ok : checkTreeNode 12 85 14 [1,2,13,6,8,0,11,10,7,5,4] [] [] t187246 = true := by
  decide +kernel
def t187245 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187245_ok : checkTreeNode 12 85 14 [1,2,0,6,8,0,11,10,7,5,4] [13] [] t187245 = true := by
  decide +kernel
def t187244 : CertTree := (.advance 3 5 t201824)
theorem t187244_ok : checkTreeNode 12 85 14 [1,2,0,6,8,11,13,10,7,5,4] [] [] t187244 = true := by
  dsimp only [t187244, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201824_ok]
  decide +kernel
def t187243 : CertTree := (.conflictDup 0 3 8 11)
theorem t187243_ok : checkTreeNode 12 85 14 [1,2,13,6,8,11,0,10,7,5,4] [] [] t187243 = true := by
  decide +kernel
def t187242 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t187242_ok : checkTreeNode 12 85 14 [1,2,0,6,8,11,0,10,7,5,4] [13] [] t187242 = true := by
  decide +kernel
def t187241 : CertTree := (.conflictDup 3 6 7 11)
theorem t187241_ok : checkTreeNode 12 85 14 [1,2,0,6,8,13,10,11,7,5,4] [] [] t187241 = true := by
  decide +kernel
def t187240 : CertTree := (.conflictDup 0 3 8 11)
theorem t187240_ok : checkTreeNode 12 85 14 [1,2,13,6,8,0,10,11,7,5,4] [] [] t187240 = true := by
  decide +kernel
def t187239 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t187239_ok : checkTreeNode 12 85 14 [1,2,0,6,8,0,10,11,7,5,4] [13] [] t187239 = true := by
  decide +kernel
def t187238 : CertTree := (.conflictDup 4 7 7 11)
theorem t187238_ok : checkTreeNode 12 85 14 [1,2,0,6,8,11,10,13,7,5,4] [] [] t187238 = true := by
  decide +kernel
def t187237 : CertTree := (.conflictDup 0 3 8 11)
theorem t187237_ok : checkTreeNode 12 85 14 [1,2,13,6,8,11,10,0,7,5,4] [] [] t187237 = true := by
  decide +kernel
def t187236 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187236_ok : checkTreeNode 12 85 14 [1,2,0,6,8,11,10,0,7,5,4] [13] [] t187236 = true := by
  decide +kernel
def t187235 : CertTree := (.conflictDup 4 7 7 11)
theorem t187235_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,11,13,7,5,4] [] [] t187235 = true := by
  decide +kernel
def t187234 : CertTree := (.conflictDup 0 3 8 11)
theorem t187234_ok : checkTreeNode 12 85 14 [1,2,13,6,8,10,11,0,7,5,4] [] [] t187234 = true := by
  decide +kernel
def t187233 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t187233_ok : checkTreeNode 12 85 14 [1,2,0,6,8,10,11,0,7,5,4] [13] [] t187233 = true := by
  decide +kernel
def t187232 : CertTree := (.branch false t201822 [(2,t201823)])
theorem t187232_ok : checkTreeNode 12 85 14 [1,2,0,6,10,12,11,7,8,5,4] [] [] t187232 = true := by
  dsimp only [t187232, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201822_ok,t201823_ok]
  decide +kernel
def t159434 : CertTree := (.conflictDup 5 7 7 10)
theorem t159434_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,12,8,10,5,4] [] [] t159434 = true := by
  decide +kernel
def t159433 : CertTree := (.conflictDup 2 4 8 11)
theorem t159433_ok : checkTreeNode 12 85 13 [1,2,12,7,6,11,0,8,10,5,4] [] [] t159433 = true := by
  decide +kernel
def t159432 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159432_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,0,8,10,5,4] [12] [] t159432 = true := by
  decide +kernel
def t159431 : CertTree := (.conflictDup 4 7 7 11)
theorem t159431_ok : checkTreeNode 12 85 13 [1,2,0,7,6,12,10,8,11,5,4] [] [] t159431 = true := by
  decide +kernel
def t159430 : CertTree := (.conflictDup 0 5 7 11)
theorem t159430_ok : checkTreeNode 12 85 13 [1,2,12,7,6,0,10,8,11,5,4] [] [] t159430 = true := by
  decide +kernel
def t159429 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159429_ok : checkTreeNode 12 85 13 [1,2,0,7,6,0,10,8,11,5,4] [12] [] t159429 = true := by
  decide +kernel
def t159428 : CertTree := (.conflictDup 5 7 8 11)
theorem t159428_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,10,8,12,5,4] [] [] t159428 = true := by
  decide +kernel
def t159427 : CertTree := (.conflictDup 1 4 5 7)
theorem t159427_ok : checkTreeNode 12 85 13 [1,2,12,7,6,11,10,8,0,5,4] [] [] t159427 = true := by
  decide +kernel
def t159426 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159426_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,10,8,0,5,4] [12] [] t159426 = true := by
  decide +kernel
def t159425 : CertTree := (.conflictDup 5 7 8 11)
theorem t159425_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,11,8,12,5,4] [] [] t159425 = true := by
  decide +kernel
def t159424 : CertTree := (.conflictDup 2 4 6 8)
theorem t159424_ok : checkTreeNode 12 85 13 [1,2,12,7,6,10,11,8,0,5,4] [] [] t159424 = true := by
  decide +kernel
def t159423 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159423_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,11,8,0,5,4] [12] [] t159423 = true := by
  decide +kernel
def t159422 : CertTree := (.conflictDup 5 7 8 11)
theorem t159422_ok : checkTreeNode 12 85 13 [1,2,0,7,6,12,8,10,11,5,4] [] [] t159422 = true := by
  decide +kernel
def t159421 : CertTree := (.conflictDup 1 4 7 9)
theorem t159421_ok : checkTreeNode 12 85 13 [1,2,12,7,6,0,8,10,11,5,4] [] [] t159421 = true := by
  decide +kernel
def t159420 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159420_ok : checkTreeNode 12 85 13 [1,2,0,7,6,0,8,10,11,5,4] [12] [] t159420 = true := by
  decide +kernel
def t159419 : CertTree := (.conflictDup 4 6 8 10)
theorem t159419_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,8,10,12,5,4] [] [] t159419 = true := by
  decide +kernel
def t159418 : CertTree := (.conflictDup 2 4 5 7)
theorem t159418_ok : checkTreeNode 12 85 13 [1,2,12,7,6,11,8,10,0,5,4] [] [] t159418 = true := by
  decide +kernel
def t159417 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159417_ok : checkTreeNode 12 85 13 [1,2,0,7,6,11,8,10,0,5,4] [12] [] t159417 = true := by
  decide +kernel
def t159416 : CertTree := (.conflictDup 3 6 7 9)
theorem t159416_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,8,11,12,5,4] [] [] t159416 = true := by
  decide +kernel
def t159415 : CertTree := (.conflictDup 2 4 6 8)
theorem t159415_ok : checkTreeNode 12 85 13 [1,2,12,7,6,10,8,11,0,5,4] [] [] t159415 = true := by
  decide +kernel
def t159414 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159414_ok : checkTreeNode 12 85 13 [1,2,0,7,6,10,8,11,0,5,4] [12] [] t159414 = true := by
  decide +kernel
def t159413 : CertTree := (.advance 3 5 t187260)
theorem t159413_ok : checkTreeNode 12 85 13 [1,2,0,7,6,8,10,12,11,5,4] [] [] t159413 = true := by
  dsimp only [t159413, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187260_ok]
  decide +kernel
def t159412 : CertTree := (.conflictDup 1 3 4 6)
theorem t159412_ok : checkTreeNode 12 85 13 [1,2,12,7,6,8,10,0,11,5,4] [] [] t159412 = true := by
  decide +kernel
def t159411 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t159411_ok : checkTreeNode 12 85 13 [1,2,0,7,6,8,10,0,11,5,4] [12] [] t159411 = true := by
  decide +kernel
def t159410 : CertTree := (.branch false t187257 [(2,t187258),(4,t187259)])
theorem t159410_ok : checkTreeNode 12 85 13 [1,2,0,6,0,11,8,10,7,5,4] [] [] t159410 = true := by
  dsimp only [t159410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187257_ok,t187258_ok,t187259_ok]
  decide +kernel
def t159409 : CertTree := (.branch false t187254 [(2,t187255),(7,t187256)])
theorem t159409_ok : checkTreeNode 12 85 13 [1,2,0,6,11,10,8,0,7,5,4] [] [] t159409 = true := by
  dsimp only [t159409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187254_ok,t187255_ok,t187256_ok]
  decide +kernel
def t159408 : CertTree := (.branch false t187251 [(2,t187252),(4,t187253)])
theorem t159408_ok : checkTreeNode 12 85 13 [1,2,0,6,0,8,11,10,7,5,4] [] [] t159408 = true := by
  dsimp only [t159408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187251_ok,t187252_ok,t187253_ok]
  decide +kernel
def t159407 : CertTree := (.branch false t187248 [(2,t187249),(7,t187250)])
theorem t159407_ok : checkTreeNode 12 85 13 [1,2,0,6,11,8,10,0,7,5,4] [] [] t159407 = true := by
  dsimp only [t159407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187248_ok,t187249_ok,t187250_ok]
  decide +kernel
def t159406 : CertTree := (.branch false t187245 [(2,t187246),(5,t187247)])
theorem t159406_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,11,10,7,5,4] [] [] t159406 = true := by
  dsimp only [t159406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187245_ok,t187246_ok,t187247_ok]
  decide +kernel
def t159405 : CertTree := (.branch false t187242 [(2,t187243),(6,t187244)])
theorem t159405_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,0,10,7,5,4] [] [] t159405 = true := by
  dsimp only [t159405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187242_ok,t187243_ok,t187244_ok]
  decide +kernel
def t159404 : CertTree := (.branch false t187239 [(2,t187240),(5,t187241)])
theorem t159404_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,10,11,7,5,4] [] [] t159404 = true := by
  dsimp only [t159404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187239_ok,t187240_ok,t187241_ok]
  decide +kernel
def t159403 : CertTree := (.branch false t187236 [(2,t187237),(7,t187238)])
theorem t159403_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,10,0,7,5,4] [] [] t159403 = true := by
  dsimp only [t159403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187236_ok,t187237_ok,t187238_ok]
  decide +kernel
def t159402 : CertTree := (.branch false t187233 [(2,t187234),(7,t187235)])
theorem t159402_ok : checkTreeNode 12 85 13 [1,2,0,6,8,10,11,0,7,5,4] [] [] t159402 = true := by
  dsimp only [t159402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187233_ok,t187234_ok,t187235_ok]
  decide +kernel
def t159401 : CertTree := (.advance 8 10 t187232)
theorem t159401_ok : checkTreeNode 12 85 13 [1,2,0,6,10,12,11,7,8,5,4] [] [] t159401 = true := by
  dsimp only [t159401, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187232_ok]
  decide +kernel
def t159400 : CertTree := (.conflictDup 1 4 7 10)
theorem t159400_ok : checkTreeNode 12 85 13 [1,2,12,6,10,0,11,7,8,5,4] [] [] t159400 = true := by
  decide +kernel
def t159399 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159399_ok : checkTreeNode 12 85 13 [1,2,0,6,10,0,11,7,8,5,4] [12] [] t159399 = true := by
  decide +kernel
def t159398 : CertTree := (.conflictDup 3 6 6 9)
theorem t159398_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,12,7,8,5,4] [] [] t159398 = true := by
  decide +kernel
def t159397 : CertTree := (.conflictDup 1 4 7 10)
theorem t159397_ok : checkTreeNode 12 85 13 [1,2,12,6,10,11,0,7,8,5,4] [] [] t159397 = true := by
  decide +kernel
def t159396 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t159396_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,0,7,8,5,4] [12] [] t159396 = true := by
  decide +kernel
def t159395 : CertTree := (.conflictDup 4 6 8 11)
theorem t159395_ok : checkTreeNode 12 85 13 [1,2,0,6,11,10,8,7,12,5,4] [] [] t159395 = true := by
  decide +kernel
def t159394 : CertTree := (.conflictDup 0 3 6 8)
theorem t159394_ok : checkTreeNode 12 85 13 [1,2,12,6,11,10,8,7,0,5,4] [] [] t159394 = true := by
  decide +kernel
def t159393 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159393_ok : checkTreeNode 12 85 13 [1,2,0,6,11,10,8,7,0,5,4] [12] [] t159393 = true := by
  decide +kernel
def t159392 : CertTree := (.conflictDup 2 4 8 10)
theorem t159392_ok : checkTreeNode 12 85 13 [1,2,11,6,0,10,8,7,12,5,4] [] [] t159392 = true := by
  decide +kernel
def t159391 : CertTree := (.conflictDup 3 5 5 7)
theorem t159391_ok : checkTreeNode 12 85 13 [1,2,11,6,12,10,8,7,0,5,4] [] [] t159391 = true := by
  decide +kernel
def t159390 : CertTree := (.dual 48 [(2,p 0x2e5a502d271293111ca40c51852882942),(1,p 0x5cb4a04a4e3c62902946),(2,p 0x172d281e3148),(3,p 0x2d291a2948),(1,p 0x294a)] [])
theorem t159390_ok : checkTreeNode 12 85 13 [1,2,11,6,0,10,8,7,0,5,4] [12] [] t159390 = true := by
  decide +kernel
def t159389 : CertTree := (.conflictDup 4 6 8 11)
theorem t159389_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,8,7,12,5,4] [] [] t159389 = true := by
  decide +kernel
def t159388 : CertTree := (.conflictDup 0 3 6 8)
theorem t159388_ok : checkTreeNode 12 85 13 [1,2,12,6,10,11,8,7,0,5,4] [] [] t159388 = true := by
  decide +kernel
def t159387 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159387_ok : checkTreeNode 12 85 13 [1,2,0,6,10,11,8,7,0,5,4] [12] [] t159387 = true := by
  decide +kernel
def t159386 : CertTree := (.conflictDup 3 6 7 11)
theorem t159386_ok : checkTreeNode 12 85 13 [1,2,0,6,8,12,11,7,10,5,4] [] [] t159386 = true := by
  decide +kernel
def t159385 : CertTree := (.conflictDup 0 3 8 10)
theorem t159385_ok : checkTreeNode 12 85 13 [1,2,12,6,8,0,11,7,10,5,4] [] [] t159385 = true := by
  decide +kernel
def t159384 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159384_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,11,7,10,5,4] [12] [] t159384 = true := by
  decide +kernel
def t159383 : CertTree := (.conflictDup 4 6 8 11)
theorem t159383_ok : checkTreeNode 12 85 13 [1,2,0,6,8,12,10,7,11,5,4] [] [] t159383 = true := by
  decide +kernel
def t159382 : CertTree := (.conflictDup 1 4 8 11)
theorem t159382_ok : checkTreeNode 12 85 13 [1,2,12,6,8,0,10,7,11,5,4] [] [] t159382 = true := by
  decide +kernel
def t159381 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t159381_ok : checkTreeNode 12 85 13 [1,2,0,6,8,0,10,7,11,5,4] [12] [] t159381 = true := by
  decide +kernel
def t159380 : CertTree := (.conflictDup 5 7 8 11)
theorem t159380_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,10,7,12,5,4] [] [] t159380 = true := by
  decide +kernel
def t159379 : CertTree := (.conflictDup 1 5 5 8)
theorem t159379_ok : checkTreeNode 12 85 13 [1,2,12,6,8,11,10,7,0,5,4] [] [] t159379 = true := by
  decide +kernel
def t159378 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t159378_ok : checkTreeNode 12 85 13 [1,2,0,6,8,11,10,7,0,5,4] [12] [] t159378 = true := by
  decide +kernel
def t120534 : CertTree := (.conflictDup 6 8 8 11)
theorem t120534_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,11,8,10,5,4] [] [] t120534 = true := by
  decide +kernel
def t120533 : CertTree := (.branch false t159432 [(2,t159433),(6,t159434)])
theorem t120533_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,0,8,10,5,4] [] [] t120533 = true := by
  dsimp only [t120533, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159432_ok,t159433_ok,t159434_ok]
  decide +kernel
def t120532 : CertTree := (.conflictDup 0 5 7 11)
theorem t120532_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,0,8,10,5,4] [] [] t120532 = true := by
  decide +kernel
def t120531 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120531_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,0,8,10,5,4] [11] [] t120531 = true := by
  decide +kernel
def t120530 : CertTree := (.branch false t159429 [(2,t159430),(5,t159431)])
theorem t120530_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,10,8,11,5,4] [] [] t120530 = true := by
  dsimp only [t120530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159429_ok,t159430_ok,t159431_ok]
  decide +kernel
def t120529 : CertTree := (.branch false t159426 [(2,t159427),(8,t159428)])
theorem t120529_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,10,8,0,5,4] [] [] t120529 = true := by
  dsimp only [t120529, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159426_ok,t159427_ok,t159428_ok]
  decide +kernel
def t120528 : CertTree := (.conflictDup 2 4 6 8)
theorem t120528_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,10,8,0,5,4] [] [] t120528 = true := by
  decide +kernel
def t120527 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120527_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,10,8,0,5,4] [11] [] t120527 = true := by
  decide +kernel
def t120526 : CertTree := (.conflictDup 4 6 8 10)
theorem t120526_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,0,8,11,5,4] [] [] t120526 = true := by
  decide +kernel
def t120525 : CertTree := (.branch false t159423 [(2,t159424),(8,t159425)])
theorem t120525_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,11,8,0,5,4] [] [] t120525 = true := by
  dsimp only [t120525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159423_ok,t159424_ok,t159425_ok]
  decide +kernel
def t120524 : CertTree := (.conflictDup 1 3 3 5)
theorem t120524_ok : checkTreeNode 12 85 12 [1,2,11,7,6,10,0,8,0,5,4] [] [] t120524 = true := by
  decide +kernel
def t120523 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120523_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,0,8,0,5,4] [11] [] t120523 = true := by
  decide +kernel
def t120522 : CertTree := (.conflictDup 6 8 8 11)
theorem t120522_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,8,11,10,5,4] [] [] t120522 = true := by
  decide +kernel
def t120521 : CertTree := (.conflictDup 5 7 8 11)
theorem t120521_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,8,0,10,5,4] [] [] t120521 = true := by
  decide +kernel
def t120520 : CertTree := (.conflictDup 1 3 3 5)
theorem t120520_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,8,0,10,5,4] [] [] t120520 = true := by
  decide +kernel
def t120519 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120519_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,8,0,10,5,4] [11] [] t120519 = true := by
  decide +kernel
def t120518 : CertTree := (.branch false t159420 [(2,t159421),(5,t159422)])
theorem t120518_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,8,10,11,5,4] [] [] t120518 = true := by
  dsimp only [t120518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159420_ok,t159421_ok,t159422_ok]
  decide +kernel
def t120517 : CertTree := (.branch false t159417 [(2,t159418),(8,t159419)])
theorem t120517_ok : checkTreeNode 12 85 12 [1,2,0,7,6,11,8,10,0,5,4] [] [] t120517 = true := by
  dsimp only [t120517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159417_ok,t159418_ok,t159419_ok]
  decide +kernel
def t120516 : CertTree := (.conflictDup 2 4 6 8)
theorem t120516_ok : checkTreeNode 12 85 12 [1,2,11,7,6,0,8,10,0,5,4] [] [] t120516 = true := by
  decide +kernel
def t120515 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120515_ok : checkTreeNode 12 85 12 [1,2,0,7,6,0,8,10,0,5,4] [11] [] t120515 = true := by
  decide +kernel
def t120514 : CertTree := (.conflictDup 4 6 8 10)
theorem t120514_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,8,0,11,5,4] [] [] t120514 = true := by
  decide +kernel
def t120513 : CertTree := (.branch false t159414 [(2,t159415),(8,t159416)])
theorem t120513_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,8,11,0,5,4] [] [] t120513 = true := by
  dsimp only [t120513, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159414_ok,t159415_ok,t159416_ok]
  decide +kernel
def t120512 : CertTree := (.conflictDup 2 4 5 7)
theorem t120512_ok : checkTreeNode 12 85 12 [1,2,11,7,6,10,8,0,0,5,4] [] [] t120512 = true := by
  decide +kernel
def t120511 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120511_ok : checkTreeNode 12 85 12 [1,2,0,7,6,10,8,0,0,5,4] [11] [] t120511 = true := by
  decide +kernel
def t120510 : CertTree := (.conflictDup 3 6 7 9)
theorem t120510_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,0,11,10,5,4] [] [] t120510 = true := by
  decide +kernel
def t120509 : CertTree := (.conflictDup 5 7 8 11)
theorem t120509_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,11,0,10,5,4] [] [] t120509 = true := by
  decide +kernel
def t120508 : CertTree := (.conflictDup 0 3 4 6)
theorem t120508_ok : checkTreeNode 12 85 12 [1,2,11,7,6,8,0,0,10,5,4] [] [] t120508 = true := by
  decide +kernel
def t120507 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t120507_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,0,0,10,5,4] [11] [] t120507 = true := by
  decide +kernel
def t120506 : CertTree := (.conflictDup 3 6 7 9)
theorem t120506_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,0,10,11,5,4] [] [] t120506 = true := by
  decide +kernel
def t120505 : CertTree := (.conflictDup 3 6 6 8)
theorem t120505_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,11,10,0,5,4] [] [] t120505 = true := by
  decide +kernel
def t120504 : CertTree := (.conflictDup 0 3 4 6)
theorem t120504_ok : checkTreeNode 12 85 12 [1,2,11,7,6,8,0,10,0,5,4] [] [] t120504 = true := by
  decide +kernel
def t120503 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120503_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,0,10,0,5,4] [11] [] t120503 = true := by
  decide +kernel
def t120502 : CertTree := (.branch false t159411 [(2,t159412),(7,t159413)])
theorem t120502_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,10,0,11,5,4] [] [] t120502 = true := by
  dsimp only [t120502, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159411_ok,t159412_ok,t159413_ok]
  decide +kernel
def t120501 : CertTree := (.conflictDup 3 6 6 8)
theorem t120501_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,10,11,0,5,4] [] [] t120501 = true := by
  decide +kernel
def t120500 : CertTree := (.conflictDup 2 4 5 7)
theorem t120500_ok : checkTreeNode 12 85 12 [1,2,11,7,6,8,10,0,0,5,4] [] [] t120500 = true := by
  decide +kernel
def t120499 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t120499_ok : checkTreeNode 12 85 12 [1,2,0,7,6,8,10,0,0,5,4] [11] [] t120499 = true := by
  decide +kernel
def t120498 : CertTree := (.advance 8 10 t159410)
theorem t120498_ok : checkTreeNode 12 85 12 [1,2,0,6,0,11,8,10,7,5,4] [] [] t120498 = true := by
  dsimp only [t120498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159410_ok]
  decide +kernel
def t120497 : CertTree := (.conflictDup 3 5 7 9)
theorem t120497_ok : checkTreeNode 12 85 12 [1,2,0,6,11,0,8,10,7,5,4] [] [] t120497 = true := by
  decide +kernel
def t120496 : CertTree := (.conflictDup 2 4 7 9)
theorem t120496_ok : checkTreeNode 12 85 12 [1,2,11,6,0,0,8,10,7,5,4] [] [] t120496 = true := by
  decide +kernel
def t120495 : CertTree := (.dual 48 [(2,p 0x9a2394834518828c2),(1,p 0x89e31482c418820c2),(2,p 0x89e314824418820c2),(3,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t120495_ok : checkTreeNode 12 85 12 [1,2,0,6,0,0,8,10,7,5,4] [11] [] t120495 = true := by
  decide +kernel
def t120494 : CertTree := (.conflictDup 5 7 7 9)
theorem t120494_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,8,11,7,5,4] [] [] t120494 = true := by
  decide +kernel
def t120493 : CertTree := (.advance 8 10 t159409)
theorem t120493_ok : checkTreeNode 12 85 12 [1,2,0,6,11,10,8,0,7,5,4] [] [] t120493 = true := by
  dsimp only [t120493, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159409_ok]
  decide +kernel
def t120492 : CertTree := (.dual 4 [(1,p 0x1121071a2948),(1,p 0x8420294a),(1,p 0x4210)] [])
theorem t120492_ok : checkTreeNode 12 85 12 [1,2,11,6,0,10,8,0,7,5,4] [] [] t120492 = true := by
  decide +kernel
def t120491 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120491_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,8,0,7,5,4] [11] [] t120491 = true := by
  decide +kernel
def t120490 : CertTree := (.advance 8 10 t159408)
theorem t120490_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,11,10,7,5,4] [] [] t120490 = true := by
  dsimp only [t120490, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159408_ok]
  decide +kernel
def t120489 : CertTree := (.conflictDup 3 5 7 9)
theorem t120489_ok : checkTreeNode 12 85 12 [1,2,0,6,11,8,0,10,7,5,4] [] [] t120489 = true := by
  decide +kernel
def t120488 : CertTree := (.conflictDup 2 4 7 9)
theorem t120488_ok : checkTreeNode 12 85 12 [1,2,11,6,0,8,0,10,7,5,4] [] [] t120488 = true := by
  decide +kernel
def t120487 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120487_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,0,10,7,5,4] [11] [] t120487 = true := by
  decide +kernel
def t120486 : CertTree := (.conflictDup 5 7 7 9)
theorem t120486_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,10,11,7,5,4] [] [] t120486 = true := by
  decide +kernel
def t120485 : CertTree := (.advance 8 10 t159407)
theorem t120485_ok : checkTreeNode 12 85 12 [1,2,0,6,11,8,10,0,7,5,4] [] [] t120485 = true := by
  dsimp only [t120485, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159407_ok]
  decide +kernel
def t120484 : CertTree := (.dual 2 [(1,p 0x8420314a)] [])
theorem t120484_ok : checkTreeNode 12 85 12 [1,2,11,6,0,8,10,0,7,5,4] [] [] t120484 = true := by
  decide +kernel
def t120483 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t120483_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,10,0,7,5,4] [11] [] t120483 = true := by
  decide +kernel
def t120482 : CertTree := (.advance 8 10 t159406)
theorem t120482_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,11,10,7,5,4] [] [] t120482 = true := by
  dsimp only [t120482, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159406_ok]
  decide +kernel
def t120481 : CertTree := (.advance 8 10 t159405)
theorem t120481_ok : checkTreeNode 12 85 12 [1,2,0,6,8,11,0,10,7,5,4] [] [] t120481 = true := by
  dsimp only [t120481, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159405_ok]
  decide +kernel
def t120480 : CertTree := (.conflictDup 2 4 7 9)
theorem t120480_ok : checkTreeNode 12 85 12 [1,2,11,6,8,0,0,10,7,5,4] [] [] t120480 = true := by
  decide +kernel
def t120479 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120479_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,0,10,7,5,4] [11] [] t120479 = true := by
  decide +kernel
def t120478 : CertTree := (.advance 8 10 t159404)
theorem t120478_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,10,11,7,5,4] [] [] t120478 = true := by
  dsimp only [t120478, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159404_ok]
  decide +kernel
def t120477 : CertTree := (.advance 8 10 t159403)
theorem t120477_ok : checkTreeNode 12 85 12 [1,2,0,6,8,11,10,0,7,5,4] [] [] t120477 = true := by
  dsimp only [t120477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159403_ok]
  decide +kernel
def t120476 : CertTree := (.conflictDup 0 3 3 5)
theorem t120476_ok : checkTreeNode 12 85 12 [1,2,11,6,8,0,10,0,7,5,4] [] [] t120476 = true := by
  decide +kernel
def t120475 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t120475_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,10,0,7,5,4] [11] [] t120475 = true := by
  decide +kernel
def t120474 : CertTree := (.conflictDup 4 6 7 9)
theorem t120474_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,0,11,7,5,4] [] [] t120474 = true := by
  decide +kernel
def t120473 : CertTree := (.advance 8 10 t159402)
theorem t120473_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,11,0,7,5,4] [] [] t120473 = true := by
  dsimp only [t120473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159402_ok]
  decide +kernel
def t120472 : CertTree := (.conflictDup 0 3 3 5)
theorem t120472_ok : checkTreeNode 12 85 12 [1,2,11,6,8,10,0,0,7,5,4] [] [] t120472 = true := by
  decide +kernel
def t120471 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t120471_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,0,0,7,5,4] [11] [] t120471 = true := by
  decide +kernel
def t120470 : CertTree := (.dual 6 [(1,p 0x1a314824418820c2)] [])
theorem t120470_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,11,7,8,5,4] [] [] t120470 = true := by
  decide +kernel
def t120469 : CertTree := (.conflictDup 3 5 8 11)
theorem t120469_ok : checkTreeNode 12 85 12 [1,2,0,6,11,10,0,7,8,5,4] [] [] t120469 = true := by
  decide +kernel
def t120468 : CertTree := (.conflictDup 2 4 8 11)
theorem t120468_ok : checkTreeNode 12 85 12 [1,2,11,6,0,10,0,7,8,5,4] [] [] t120468 = true := by
  decide +kernel
def t120467 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120467_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,0,7,8,5,4] [11] [] t120467 = true := by
  decide +kernel
def t120466 : CertTree := (.branch false t159399 [(2,t159400),(5,t159401)])
theorem t120466_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,11,7,8,5,4] [] [] t120466 = true := by
  dsimp only [t120466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159399_ok,t159400_ok,t159401_ok]
  decide +kernel
def t120465 : CertTree := (.branch false t159396 [(2,t159397),(6,t159398)])
theorem t120465_ok : checkTreeNode 12 85 12 [1,2,0,6,10,11,0,7,8,5,4] [] [] t120465 = true := by
  dsimp only [t120465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159396_ok,t159397_ok,t159398_ok]
  decide +kernel
def t120464 : CertTree := (.conflictDup 2 4 8 11)
theorem t120464_ok : checkTreeNode 12 85 12 [1,2,11,6,10,0,0,7,8,5,4] [] [] t120464 = true := by
  decide +kernel
def t120463 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120463_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,0,7,8,5,4] [11] [] t120463 = true := by
  decide +kernel
def t120462 : CertTree := (.conflictDup 5 7 7 9)
theorem t120462_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,8,7,11,5,4] [] [] t120462 = true := by
  decide +kernel
def t120461 : CertTree := (.branch false t159393 [(2,t159394),(8,t159395)])
theorem t120461_ok : checkTreeNode 12 85 12 [1,2,0,6,11,10,8,7,0,5,4] [] [] t120461 = true := by
  dsimp only [t120461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159393_ok,t159394_ok,t159395_ok]
  decide +kernel
def t120460 : CertTree := (.branch false t159390 [(4,t159391),(8,t159392)])
theorem t120460_ok : checkTreeNode 12 85 12 [1,2,11,6,0,10,8,7,0,5,4] [] [] t120460 = true := by
  dsimp only [t120460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159390_ok,t159391_ok,t159392_ok]
  decide +kernel
def t120459 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120459_ok : checkTreeNode 12 85 12 [1,2,0,6,0,10,8,7,0,5,4] [11] [] t120459 = true := by
  decide +kernel
def t120458 : CertTree := (.conflictDup 3 5 8 10)
theorem t120458_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,8,7,11,5,4] [] [] t120458 = true := by
  decide +kernel
def t120457 : CertTree := (.branch false t159387 [(2,t159388),(8,t159389)])
theorem t120457_ok : checkTreeNode 12 85 12 [1,2,0,6,10,11,8,7,0,5,4] [] [] t120457 = true := by
  dsimp only [t120457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159387_ok,t159388_ok,t159389_ok]
  decide +kernel
def t120456 : CertTree := (.dual 8 [(1,p 0x5cb4a04a4e4473143188),(1,p 0x94a4398c)] [])
theorem t120456_ok : checkTreeNode 12 85 12 [1,2,11,6,10,0,8,7,0,5,4] [] [] t120456 = true := by
  decide +kernel
def t120455 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120455_ok : checkTreeNode 12 85 12 [1,2,0,6,10,0,8,7,0,5,4] [11] [] t120455 = true := by
  decide +kernel
def t120454 : CertTree := (.conflictDup 5 7 8 11)
theorem t120454_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,11,7,10,5,4] [] [] t120454 = true := by
  decide +kernel
def t120453 : CertTree := (.conflictDup 4 6 8 11)
theorem t120453_ok : checkTreeNode 12 85 12 [1,2,0,6,11,8,0,7,10,5,4] [] [] t120453 = true := by
  decide +kernel
def t120452 : CertTree := (.conflictDup 1 4 8 11)
theorem t120452_ok : checkTreeNode 12 85 12 [1,2,11,6,0,8,0,7,10,5,4] [] [] t120452 = true := by
  decide +kernel
def t120451 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t120451_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,0,7,10,5,4] [11] [] t120451 = true := by
  decide +kernel
def t120450 : CertTree := (.conflictDup 5 7 7 9)
theorem t120450_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,10,7,11,5,4] [] [] t120450 = true := by
  decide +kernel
def t120449 : CertTree := (.conflictDup 3 5 6 8)
theorem t120449_ok : checkTreeNode 12 85 12 [1,2,0,6,11,8,10,7,0,5,4] [] [] t120449 = true := by
  decide +kernel
def t120448 : CertTree := (.conflictDup 2 4 6 8)
theorem t120448_ok : checkTreeNode 12 85 12 [1,2,11,6,0,8,10,7,0,5,4] [] [] t120448 = true := by
  decide +kernel
def t120447 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t120447_ok : checkTreeNode 12 85 12 [1,2,0,6,0,8,10,7,0,5,4] [11] [] t120447 = true := by
  decide +kernel
def t120446 : CertTree := (.conflictDup 3 5 8 10)
theorem t120446_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,0,7,11,5,4] [] [] t120446 = true := by
  decide +kernel
def t120445 : CertTree := (.conflictDup 4 6 6 8)
theorem t120445_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,11,7,0,5,4] [] [] t120445 = true := by
  decide +kernel
def t120444 : CertTree := (.dual 13 [(1,p 0x5cb4a0990730839439c8),(1,p 0x2e5a5044839839ca)] [])
theorem t120444_ok : checkTreeNode 12 85 12 [1,2,11,6,10,8,0,7,0,5,4] [] [] t120444 = true := by
  decide +kernel
def t120443 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120443_ok : checkTreeNode 12 85 12 [1,2,0,6,10,8,0,7,0,5,4] [11] [] t120443 = true := by
  decide +kernel
def t120442 : CertTree := (.branch false t159384 [(2,t159385),(5,t159386)])
theorem t120442_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,11,7,10,5,4] [] [] t120442 = true := by
  dsimp only [t120442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159384_ok,t159385_ok,t159386_ok]
  decide +kernel
def t120441 : CertTree := (.conflictDup 4 6 8 11)
theorem t120441_ok : checkTreeNode 12 85 12 [1,2,0,6,8,11,0,7,10,5,4] [] [] t120441 = true := by
  decide +kernel
def t120440 : CertTree := (.conflictDup 1 4 8 11)
theorem t120440_ok : checkTreeNode 12 85 12 [1,2,11,6,8,0,0,7,10,5,4] [] [] t120440 = true := by
  decide +kernel
def t120439 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t120439_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,0,7,10,5,4] [11] [] t120439 = true := by
  decide +kernel
def t120438 : CertTree := (.branch false t159381 [(2,t159382),(5,t159383)])
theorem t120438_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,10,7,11,5,4] [] [] t120438 = true := by
  dsimp only [t120438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159381_ok,t159382_ok,t159383_ok]
  decide +kernel
def t120437 : CertTree := (.branch false t159378 [(2,t159379),(8,t159380)])
theorem t120437_ok : checkTreeNode 12 85 12 [1,2,0,6,8,11,10,7,0,5,4] [] [] t120437 = true := by
  dsimp only [t120437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t159378_ok,t159379_ok,t159380_ok]
  decide +kernel
def t120436 : CertTree := (.conflictDup 2 4 6 8)
theorem t120436_ok : checkTreeNode 12 85 12 [1,2,11,6,8,0,10,7,0,5,4] [] [] t120436 = true := by
  decide +kernel
def t120435 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t120435_ok : checkTreeNode 12 85 12 [1,2,0,6,8,0,10,7,0,5,4] [11] [] t120435 = true := by
  decide +kernel
def t120434 : CertTree := (.conflictDup 4 6 7 9)
theorem t120434_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,0,7,11,5,4] [] [] t120434 = true := by
  decide +kernel
def t120433 : CertTree := (.conflictDup 4 6 6 8)
theorem t120433_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,11,7,0,5,4] [] [] t120433 = true := by
  decide +kernel
def t120432 : CertTree := (.conflictDup 0 3 3 5)
theorem t120432_ok : checkTreeNode 12 85 12 [1,2,11,6,8,10,0,7,0,5,4] [] [] t120432 = true := by
  decide +kernel
def t120431 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t120431_ok : checkTreeNode 12 85 12 [1,2,0,6,8,10,0,7,0,5,4] [11] [] t120431 = true := by
  decide +kernel
def t83465 : CertTree := (.branch false t120531 [(2,t120532),(5,t120533),(6,t120534)])
theorem t83465_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,0,8,10,5,4] [] [] t83465 = true := by
  dsimp only [t83465, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120531_ok,t120532_ok,t120533_ok,t120534_ok]
  decide +kernel
def t83464 : CertTree := (.branch false t120527 [(2,t120528),(5,t120529),(8,t120530)])
theorem t83464_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,10,8,0,5,4] [] [] t83464 = true := by
  dsimp only [t83464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120527_ok,t120528_ok,t120529_ok,t120530_ok]
  decide +kernel
def t83463 : CertTree := (.branch false t120523 [(2,t120524),(6,t120525),(8,t120526)])
theorem t83463_ok : checkTreeNode 12 85 11 [1,2,0,7,6,10,0,8,0,5,4] [] [] t83463 = true := by
  dsimp only [t83463, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120523_ok,t120524_ok,t120525_ok,t120526_ok]
  decide +kernel
def t83462 : CertTree := (.conflictDup 0 3 3 5)
theorem t83462_ok : checkTreeNode 12 85 11 [1,2,10,7,6,0,0,8,0,5,4] [] [] t83462 = true := by
  decide +kernel
def t83461 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83461_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,0,8,0,5,4] [10] [] t83461 = true := by
  decide +kernel
def t83460 : CertTree := (.branch false t120519 [(2,t120520),(5,t120521),(7,t120522)])
theorem t83460_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,8,0,10,5,4] [] [] t83460 = true := by
  dsimp only [t83460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120519_ok,t120520_ok,t120521_ok,t120522_ok]
  decide +kernel
def t83459 : CertTree := (.branch false t120515 [(2,t120516),(5,t120517),(8,t120518)])
theorem t83459_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,8,10,0,5,4] [] [] t83459 = true := by
  dsimp only [t83459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120515_ok,t120516_ok,t120517_ok,t120518_ok]
  decide +kernel
def t83458 : CertTree := (.branch false t120511 [(2,t120512),(7,t120513),(8,t120514)])
theorem t83458_ok : checkTreeNode 12 85 11 [1,2,0,7,6,10,8,0,0,5,4] [] [] t83458 = true := by
  dsimp only [t83458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120511_ok,t120512_ok,t120513_ok,t120514_ok]
  decide +kernel
def t83457 : CertTree := (.conflictDup 0 3 3 5)
theorem t83457_ok : checkTreeNode 12 85 11 [1,2,10,7,6,0,8,0,0,5,4] [] [] t83457 = true := by
  decide +kernel
def t83456 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t83456_ok : checkTreeNode 12 85 11 [1,2,0,7,6,0,8,0,0,5,4] [10] [] t83456 = true := by
  decide +kernel
def t83455 : CertTree := (.branch false t120507 [(2,t120508),(6,t120509),(7,t120510)])
theorem t83455_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,0,0,10,5,4] [] [] t83455 = true := by
  dsimp only [t83455, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120507_ok,t120508_ok,t120509_ok,t120510_ok]
  decide +kernel
def t83454 : CertTree := (.branch false t120503 [(2,t120504),(6,t120505),(8,t120506)])
theorem t83454_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,0,10,0,5,4] [] [] t83454 = true := by
  dsimp only [t83454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120503_ok,t120504_ok,t120505_ok,t120506_ok]
  decide +kernel
def t83453 : CertTree := (.branch false t120499 [(2,t120500),(7,t120501),(8,t120502)])
theorem t83453_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,10,0,0,5,4] [] [] t83453 = true := by
  dsimp only [t83453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120499_ok,t120500_ok,t120501_ok,t120502_ok]
  decide +kernel
def t83452 : CertTree := (.conflictDup 0 3 3 5)
theorem t83452_ok : checkTreeNode 12 85 11 [1,2,10,7,6,8,0,0,0,5,4] [] [] t83452 = true := by
  decide +kernel
def t83451 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t83451_ok : checkTreeNode 12 85 11 [1,2,0,7,6,8,0,0,0,5,4] [10] [] t83451 = true := by
  decide +kernel
def t83450 : CertTree := (.branch false t120495 [(2,t120496),(4,t120497),(5,t120498)])
theorem t83450_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,8,10,7,5,4] [] [] t83450 = true := by
  dsimp only [t83450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120495_ok,t120496_ok,t120497_ok,t120498_ok]
  decide +kernel
def t83449 : CertTree := (.branch false t120491 [(2,t120492),(4,t120493),(7,t120494)])
theorem t83449_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,8,0,7,5,4] [] [] t83449 = true := by
  dsimp only [t83449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120491_ok,t120492_ok,t120493_ok,t120494_ok]
  decide +kernel
def t83448 : CertTree := (.conflictDup 3 5 8 11)
theorem t83448_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,8,0,7,5,4] [] [] t83448 = true := by
  decide +kernel
def t83447 : CertTree := (.conflictDup 2 4 8 11)
theorem t83447_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,8,0,7,5,4] [] [] t83447 = true := by
  decide +kernel
def t83446 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t83446_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,8,0,7,5,4] [10] [] t83446 = true := by
  decide +kernel
def t83445 : CertTree := (.branch false t120487 [(2,t120488),(4,t120489),(6,t120490)])
theorem t83445_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,10,7,5,4] [] [] t83445 = true := by
  dsimp only [t83445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120487_ok,t120488_ok,t120489_ok,t120490_ok]
  decide +kernel
def t83444 : CertTree := (.branch false t120483 [(2,t120484),(4,t120485),(7,t120486)])
theorem t83444_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,10,0,7,5,4] [] [] t83444 = true := by
  dsimp only [t83444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120483_ok,t120484_ok,t120485_ok,t120486_ok]
  decide +kernel
def t83443 : CertTree := (.conflictDup 3 5 8 11)
theorem t83443_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,0,0,7,5,4] [] [] t83443 = true := by
  decide +kernel
def t83442 : CertTree := (.conflictDup 2 4 8 11)
theorem t83442_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,0,0,7,5,4] [] [] t83442 = true := by
  decide +kernel
def t83441 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t83441_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,0,7,5,4] [10] [] t83441 = true := by
  decide +kernel
def t83440 : CertTree := (.branch false t120479 [(2,t120480),(5,t120481),(6,t120482)])
theorem t83440_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,10,7,5,4] [] [] t83440 = true := by
  dsimp only [t83440, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120479_ok,t120480_ok,t120481_ok,t120482_ok]
  decide +kernel
def t83439 : CertTree := (.branch false t120475 [(2,t120476),(5,t120477),(7,t120478)])
theorem t83439_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,10,0,7,5,4] [] [] t83439 = true := by
  dsimp only [t83439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120475_ok,t120476_ok,t120477_ok,t120478_ok]
  decide +kernel
def t83438 : CertTree := (.branch false t120471 [(2,t120472),(6,t120473),(7,t120474)])
theorem t83438_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,0,0,7,5,4] [] [] t83438 = true := by
  dsimp only [t83438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120471_ok,t120472_ok,t120473_ok,t120474_ok]
  decide +kernel
def t83437 : CertTree := (.conflictDup 2 4 8 11)
theorem t83437_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,0,0,7,5,4] [] [] t83437 = true := by
  decide +kernel
def t83436 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t83436_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,0,7,5,4] [10] [] t83436 = true := by
  decide +kernel
def t83435 : CertTree := (.conflictDup 6 8 8 11)
theorem t83435_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,10,7,8,5,4] [] [] t83435 = true := by
  decide +kernel
def t83434 : CertTree := (.branch false t120467 [(2,t120468),(4,t120469),(6,t120470)])
theorem t83434_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,0,7,8,5,4] [] [] t83434 = true := by
  dsimp only [t83434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120467_ok,t120468_ok,t120469_ok,t120470_ok]
  decide +kernel
def t83433 : CertTree := (.branch false t120463 [(2,t120464),(5,t120465),(6,t120466)])
theorem t83433_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,0,7,8,5,4] [] [] t83433 = true := by
  dsimp only [t83433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120463_ok,t120464_ok,t120465_ok,t120466_ok]
  decide +kernel
def t83432 : CertTree := (.conflictDup 0 3 8 10)
theorem t83432_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,0,7,8,5,4] [] [] t83432 = true := by
  decide +kernel
def t83431 : CertTree := (.dual 48 [(2,p 0x2e9a2394834518828c2),(1,p 0x2689e31482c418820c2),(2,p 0x2289e314824418820c2),(3,p 0x2279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t83431_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,0,7,8,5,4] [10] [] t83431 = true := by
  decide +kernel
def t83430 : CertTree := (.conflictDup 6 8 8 10)
theorem t83430_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,8,7,10,5,4] [] [] t83430 = true := by
  decide +kernel
def t83429 : CertTree := (.branch false t120459 [(2,t120460),(4,t120461),(8,t120462)])
theorem t83429_ok : checkTreeNode 12 85 11 [1,2,0,6,0,10,8,7,0,5,4] [] [] t83429 = true := by
  dsimp only [t83429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120459_ok,t120460_ok,t120461_ok,t120462_ok]
  decide +kernel
def t83428 : CertTree := (.branch false t120455 [(2,t120456),(5,t120457),(8,t120458)])
theorem t83428_ok : checkTreeNode 12 85 11 [1,2,0,6,10,0,8,7,0,5,4] [] [] t83428 = true := by
  dsimp only [t83428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120455_ok,t120456_ok,t120457_ok,t120458_ok]
  decide +kernel
def t83427 : CertTree := (.dual 3 [(1,p 0xb4a479a2948)] [])
theorem t83427_ok : checkTreeNode 12 85 11 [1,2,10,6,0,0,8,7,0,5,4] [] [] t83427 = true := by
  decide +kernel
def t83426 : CertTree := (.dual 48 [(2,p 0xb96940b49c9a2394834518828c2),(1,p 0xb96940949c89e31482c418820c2),(2,p 0x5cb4a089e314824418820c2),(3,p 0xb4a479a29481c318818c2),(1,p 0x1a294a)] [])
theorem t83426_ok : checkTreeNode 12 85 11 [1,2,0,6,0,0,8,7,0,5,4] [10] [] t83426 = true := by
  decide +kernel
def t83425 : CertTree := (.branch false t120451 [(2,t120452),(4,t120453),(6,t120454)])
theorem t83425_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,7,10,5,4] [] [] t83425 = true := by
  dsimp only [t83425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120451_ok,t120452_ok,t120453_ok,t120454_ok]
  decide +kernel
def t83424 : CertTree := (.branch false t120447 [(2,t120448),(4,t120449),(8,t120450)])
theorem t83424_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,10,7,0,5,4] [] [] t83424 = true := by
  dsimp only [t83424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120447_ok,t120448_ok,t120449_ok,t120450_ok]
  decide +kernel
def t83423 : CertTree := (.branch false t120443 [(2,t120444),(6,t120445),(8,t120446)])
theorem t83423_ok : checkTreeNode 12 85 11 [1,2,0,6,10,8,0,7,0,5,4] [] [] t83423 = true := by
  dsimp only [t83423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120443_ok,t120444_ok,t120445_ok,t120446_ok]
  decide +kernel
def t83422 : CertTree := (.dual 5 [(1,p 0xb94941120e61a3148),(1,p 0x739c294a)] [])
theorem t83422_ok : checkTreeNode 12 85 11 [1,2,10,6,0,8,0,7,0,5,4] [] [] t83422 = true := by
  decide +kernel
def t83421 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t83421_ok : checkTreeNode 12 85 11 [1,2,0,6,0,8,0,7,0,5,4] [10] [] t83421 = true := by
  decide +kernel
def t83420 : CertTree := (.branch false t120439 [(2,t120440),(5,t120441),(6,t120442)])
theorem t83420_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,7,10,5,4] [] [] t83420 = true := by
  dsimp only [t83420, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120439_ok,t120440_ok,t120441_ok,t120442_ok]
  decide +kernel
def t83419 : CertTree := (.branch false t120435 [(2,t120436),(5,t120437),(8,t120438)])
theorem t83419_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,10,7,0,5,4] [] [] t83419 = true := by
  dsimp only [t83419, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120435_ok,t120436_ok,t120437_ok,t120438_ok]
  decide +kernel
def t83418 : CertTree := (.branch false t120431 [(2,t120432),(6,t120433),(8,t120434)])
theorem t83418_ok : checkTreeNode 12 85 11 [1,2,0,6,8,10,0,7,0,5,4] [] [] t83418 = true := by
  dsimp only [t83418, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t120431_ok,t120432_ok,t120433_ok,t120434_ok]
  decide +kernel
def t83417 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t83417_ok : checkTreeNode 12 85 11 [1,2,10,6,8,0,0,7,0,5,4] [] [] t83417 = true := by
  decide +kernel
def t83416 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398834518828c2),(1,p 0xb96941344731431882c418820c2),(2,p 0xb969411447314318824418820c2),(3,p 0xb4a489e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t83416_ok : checkTreeNode 12 85 11 [1,2,0,6,8,0,0,7,0,5,4] [10] [] t83416 = true := by
  decide +kernel
def t47674 : CertTree := (.branch false t83461 [(2,t83462),(5,t83463),(6,t83464),(8,t83465)])
theorem t47674_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,0,8,0,5,4] [] [] t47674 = true := by
  dsimp only [t47674, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83461_ok,t83462_ok,t83463_ok,t83464_ok,t83465_ok]
  decide +kernel
def t47673 : CertTree := (.branch false t83456 [(2,t83457),(5,t83458),(7,t83459),(8,t83460)])
theorem t47673_ok : checkTreeNode 12 85 10 [1,2,0,7,6,0,8,0,0,5,4] [] [] t47673 = true := by
  dsimp only [t47673, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83456_ok,t83457_ok,t83458_ok,t83459_ok,t83460_ok]
  decide +kernel
def t47672 : CertTree := (.branch false t83451 [(2,t83452),(6,t83453),(7,t83454),(8,t83455)])
theorem t47672_ok : checkTreeNode 12 85 10 [1,2,0,7,6,8,0,0,0,5,4] [] [] t47672 = true := by
  dsimp only [t47672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83451_ok,t83452_ok,t83453_ok,t83454_ok,t83455_ok]
  decide +kernel
def t47671 : CertTree := (.branch false t83446 [(2,t83447),(4,t83448),(5,t83449),(7,t83450)])
theorem t47671_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,0,7,5,4] [] [] t47671 = true := by
  dsimp only [t47671, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83446_ok,t83447_ok,t83448_ok,t83449_ok,t83450_ok]
  decide +kernel
def t47670 : CertTree := (.branch false t83441 [(2,t83442),(4,t83443),(6,t83444),(7,t83445)])
theorem t47670_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,0,7,5,4] [] [] t47670 = true := by
  dsimp only [t47670, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83441_ok,t83442_ok,t83443_ok,t83444_ok,t83445_ok]
  decide +kernel
def t47669 : CertTree := (.branch false t83436 [(2,t83437),(5,t83438),(6,t83439),(7,t83440)])
theorem t47669_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,0,7,5,4] [] [] t47669 = true := by
  dsimp only [t47669, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83436_ok,t83437_ok,t83438_ok,t83439_ok,t83440_ok]
  decide +kernel
def t47668 : CertTree := (.branch false t83431 [(2,t83432),(4,t83433),(5,t83434),(6,t83435)])
theorem t47668_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,0,7,8,5,4] [] [] t47668 = true := by
  dsimp only [t47668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83431_ok,t83432_ok,t83433_ok,t83434_ok,t83435_ok]
  decide +kernel
def t47667 : CertTree := (.branch false t83426 [(2,t83427),(4,t83428),(5,t83429),(8,t83430)])
theorem t47667_ok : checkTreeNode 12 85 10 [1,2,0,6,0,0,8,7,0,5,4] [] [] t47667 = true := by
  dsimp only [t47667, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83426_ok,t83427_ok,t83428_ok,t83429_ok,t83430_ok]
  decide +kernel
def t47666 : CertTree := (.branch false t83421 [(2,t83422),(4,t83423),(6,t83424),(8,t83425)])
theorem t47666_ok : checkTreeNode 12 85 10 [1,2,0,6,0,8,0,7,0,5,4] [] [] t47666 = true := by
  dsimp only [t47666, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83421_ok,t83422_ok,t83423_ok,t83424_ok,t83425_ok]
  decide +kernel
def t47665 : CertTree := (.branch false t83416 [(2,t83417),(5,t83418),(6,t83419),(8,t83420)])
theorem t47665_ok : checkTreeNode 12 85 10 [1,2,0,6,8,0,0,7,0,5,4] [] [] t47665 = true := by
  dsimp only [t47665, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t83416_ok,t83417_ok,t83418_ok,t83419_ok,t83420_ok]
  decide +kernel
def t24212 : CertTree := (.conflictDup 3 5 8 10)
theorem t24212_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,0,8,5,4] [] [] t24212 = true := by
  decide +kernel
def t24211 : CertTree := (.advance 9 11 t47674)
theorem t24211_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,8,0,5,4] [] [] t24211 = true := by
  dsimp only [t24211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47674_ok]
  decide +kernel
def t24210 : CertTree := (.advance 9 11 t47673)
theorem t24210_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,8,0,0,5,4] [] [] t24210 = true := by
  dsimp only [t24210, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47673_ok]
  decide +kernel
def t24209 : CertTree := (.advance 9 11 t47672)
theorem t24209_ok : checkTreeNode 12 85 9 [1,2,0,7,6,8,0,0,0,5,4] [] [] t24209 = true := by
  dsimp only [t24209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47672_ok]
  decide +kernel
def t24208 : CertTree := (.dual 48 [(2,p 0x2ebae99062873103186),(1,p 0x175d34473143188),(2,p 0x175d14473143188),(3,p 0xba289e318a),(1,p 0x89e318c)] [])
theorem t24208_ok : checkTreeNode 12 85 9 [1,2,8,7,6,0,0,0,0,5,4] [] [] t24208 = true := by
  decide +kernel
def t24207 : CertTree := (.dual 48 [(2,p 0x175d74c8314398834518828c2),(1,p 0x175d344731431882c418820c2),(2,p 0x175d1447314318824418820c2),(3,p 0xba289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t24207_ok : checkTreeNode 12 85 9 [1,2,0,7,6,0,0,0,0,5,4] [8] [] t24207 = true := by
  decide +kernel
def t24206 : CertTree := (.dual 10002 [(1667,p 0x2679a314824418820c2),(3333,p 0x79a294a)] [])
theorem t24206_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,8,7,5,4] [] [] t24206 = true := by
  decide +kernel
def t24205 : CertTree := (.advance 9 11 t47671)
theorem t24205_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,0,7,5,4] [] [] t24205 = true := by
  dsimp only [t24205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47671_ok]
  decide +kernel
def t24204 : CertTree := (.advance 9 11 t47670)
theorem t24204_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,0,7,5,4] [] [] t24204 = true := by
  dsimp only [t24204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47670_ok]
  decide +kernel
def t24203 : CertTree := (.advance 9 11 t47669)
theorem t24203_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,0,7,5,4] [] [] t24203 = true := by
  dsimp only [t24203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47669_ok]
  decide +kernel
def t24202 : CertTree := (.conflictDup 1 4 8 11)
theorem t24202_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,0,7,5,4] [] [] t24202 = true := by
  decide +kernel
def t24201 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t24201_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,0,7,5,4] [8] [] t24201 = true := by
  decide +kernel
def t24200 : CertTree := (.advance 9 11 t47668)
theorem t24200_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,7,8,5,4] [] [] t24200 = true := by
  dsimp only [t24200, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47668_ok]
  decide +kernel
def t24199 : CertTree := (.advance 9 11 t47667)
theorem t24199_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,8,7,0,5,4] [] [] t24199 = true := by
  dsimp only [t24199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47667_ok]
  decide +kernel
def t24198 : CertTree := (.advance 9 11 t47666)
theorem t24198_ok : checkTreeNode 12 85 9 [1,2,0,6,0,8,0,7,0,5,4] [] [] t24198 = true := by
  dsimp only [t24198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47666_ok]
  decide +kernel
def t24197 : CertTree := (.advance 9 11 t47665)
theorem t24197_ok : checkTreeNode 12 85 9 [1,2,0,6,8,0,0,7,0,5,4] [] [] t24197 = true := by
  dsimp only [t24197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47665_ok]
  decide +kernel
def t24196 : CertTree := (.dual 10000 [(64,p 0xb96941344f18a40c51852882942),(1019,p 0x2e5a504d13c62902946),(63,p 0x2e4a504d13c62902946),(128,p 0x1725282289e2948),(382,p 0x2d292279a2948),(446,p 0x94a479a314a),(382,p 0x79a294a)] [])
theorem t24196_ok : checkTreeNode 12 85 9 [1,2,8,6,0,0,0,7,0,5,4] [] [] t24196 = true := by
  decide +kernel
def t24195 : CertTree := (.dual 48 [(2,p 0x172d282e9a2394834518828c2),(1,p 0x172d282689e31482c418820c2),(2,p 0x172d282289e314824418820c2),(3,p 0x2d292279a29481c318818c2),(1,p 0x79a294a)] [])
theorem t24195_ok : checkTreeNode 12 85 9 [1,2,0,6,0,0,0,7,0,5,4] [8] [] t24195 = true := by
  decide +kernel
def t11472 : CertTree := (.branch false t24207 [(2,t24208),(5,t24209),(6,t24210),(7,t24211),(8,t24212)])
theorem t11472_ok : checkTreeNode 12 85 8 [1,2,0,7,6,0,0,0,0,5,4] [] [] t11472 = true := by
  dsimp only [t11472, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24207_ok,t24208_ok,t24209_ok,t24210_ok,t24211_ok,t24212_ok]
  decide +kernel
def t11471 : CertTree := (.conflictDup 1 3 9 11)
theorem t11471_ok : checkTreeNode 12 85 8 [1,2,7,0,6,0,0,0,0,5,4] [] [] t11471 = true := by
  decide +kernel
def t11470 : CertTree := (.dual 48 [(2,p 0x2ebae990628f34518828c2),(1,p 0x2eba688e628d2c418820c2),(2,p 0x2eba288e628d24418820c2),(3,p 0x2e8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t11470_ok : checkTreeNode 12 85 8 [1,2,0,0,6,0,0,0,0,5,4] [7] [] t11470 = true := by
  decide +kernel
def t11469 : CertTree := (.branch false t24201 [(2,t24202),(4,t24203),(5,t24204),(6,t24205),(7,t24206)])
theorem t11469_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,0,7,5,4] [] [] t11469 = true := by
  dsimp only [t11469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24201_ok,t24202_ok,t24203_ok,t24204_ok,t24205_ok,t24206_ok]
  decide +kernel
def t11468 : CertTree := (.branch false t24195 [(2,t24196),(4,t24197),(5,t24198),(6,t24199),(8,t24200)])
theorem t11468_ok : checkTreeNode 12 85 8 [1,2,0,6,0,0,0,7,0,5,4] [] [] t11468 = true := by
  dsimp only [t11468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t24195_ok,t24196_ok,t24197_ok,t24198_ok,t24199_ok,t24200_ok]
  decide +kernel
end Pure12L85
