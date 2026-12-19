import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t228144 : CertTree := (.conflictDup 1 4 7 10)
theorem t228144_ok : checkTreeNode 11 72 16 [3,2,15,1,10,9,7,6,8,4] [] [] t228144 = true := by
  decide +kernel
def t228143 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t228143_ok : checkTreeNode 11 72 16 [3,2,0,1,10,9,7,6,8,4] [15] [] t228143 = true := by
  decide +kernel
def t225138 : CertTree := (.conflictDup 1 4 7 10)
theorem t225138_ok : checkTreeNode 11 72 15 [3,2,14,1,8,12,10,6,7,4] [] [] t225138 = true := by
  decide +kernel
def t225137 : CertTree := (.dual 7 [(1,p 0x2c418820c2)] [])
theorem t225137_ok : checkTreeNode 11 72 15 [3,2,0,1,8,12,10,6,7,4] [14] [] t225137 = true := by
  decide +kernel
def t225136 : CertTree := (.branch false t228143 [(2,t228144)])
theorem t225136_ok : checkTreeNode 11 72 15 [3,2,0,1,10,9,7,6,8,4] [] [] t225136 = true := by
  dsimp only [t225136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t228143_ok,t228144_ok]
  decide +kernel
def t218622 : CertTree := (.branch false t225137 [(2,t225138)])
theorem t218622_ok : checkTreeNode 11 72 14 [3,2,0,1,8,12,10,6,7,4] [] [] t218622 = true := by
  dsimp only [t218622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225137_ok,t225138_ok]
  decide +kernel
def t218621 : CertTree := (.advance 7 9 t225136)
theorem t218621_ok : checkTreeNode 11 72 14 [3,2,0,1,10,9,7,6,8,4] [] [] t218621 = true := by
  dsimp only [t218621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225136_ok]
  decide +kernel
def t204583 : CertTree := (.conflictDup 4 6 6 9)
theorem t204583_ok : checkTreeNode 11 72 13 [3,2,0,1,9,12,8,6,7,4] [] [] t204583 = true := by
  decide +kernel
def t204582 : CertTree := (.conflictDup 0 3 7 10)
theorem t204582_ok : checkTreeNode 11 72 13 [3,2,12,1,9,0,8,6,7,4] [] [] t204582 = true := by
  decide +kernel
def t204581 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204581_ok : checkTreeNode 11 72 13 [3,2,0,1,9,0,8,6,7,4] [12] [] t204581 = true := by
  decide +kernel
def t204580 : CertTree := (.advance 7 9 t218622)
theorem t204580_ok : checkTreeNode 11 72 13 [3,2,0,1,8,12,10,6,7,4] [] [] t204580 = true := by
  dsimp only [t204580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218622_ok]
  decide +kernel
def t204579 : CertTree := (.conflictDup 0 3 7 10)
theorem t204579_ok : checkTreeNode 11 72 13 [3,2,12,1,8,0,10,6,7,4] [] [] t204579 = true := by
  decide +kernel
def t204578 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204578_ok : checkTreeNode 11 72 13 [3,2,0,1,8,0,10,6,7,4] [12] [] t204578 = true := by
  decide +kernel
def t204577 : CertTree := (.conflictDup 4 6 6 8)
theorem t204577_ok : checkTreeNode 11 72 13 [3,2,0,1,8,10,12,6,7,4] [] [] t204577 = true := by
  decide +kernel
def t204576 : CertTree := (.conflictDup 0 3 7 10)
theorem t204576_ok : checkTreeNode 11 72 13 [3,2,12,1,8,10,0,6,7,4] [] [] t204576 = true := by
  decide +kernel
def t204575 : CertTree := (.dual 10 [(1,p 0xa90730739439c834518828c2)] [])
theorem t204575_ok : checkTreeNode 11 72 13 [3,2,0,1,8,10,0,6,7,4] [12] [] t204575 = true := by
  decide +kernel
def t204574 : CertTree := (.advance 6 8 t218621)
theorem t204574_ok : checkTreeNode 11 72 13 [3,2,0,1,10,9,7,6,8,4] [] [] t204574 = true := by
  dsimp only [t204574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t218621_ok]
  decide +kernel
def t204573 : CertTree := (.conflictDup 4 6 6 9)
theorem t204573_ok : checkTreeNode 11 72 13 [3,2,0,1,9,12,6,8,7,4] [] [] t204573 = true := by
  decide +kernel
def t204572 : CertTree := (.conflictDup 1 4 7 9)
theorem t204572_ok : checkTreeNode 11 72 13 [3,2,12,1,9,0,6,8,7,4] [] [] t204572 = true := by
  decide +kernel
def t204571 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t204571_ok : checkTreeNode 11 72 13 [3,2,0,1,9,0,6,8,7,4] [12] [] t204571 = true := by
  decide +kernel
def t204570 : CertTree := (.conflictDup 4 7 7 10)
theorem t204570_ok : checkTreeNode 11 72 13 [3,2,0,1,9,8,6,12,7,4] [] [] t204570 = true := by
  decide +kernel
def t204569 : CertTree := (.conflictDup 1 3 5 7)
theorem t204569_ok : checkTreeNode 11 72 13 [3,2,12,1,9,8,6,0,7,4] [] [] t204569 = true := by
  decide +kernel
def t204568 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t204568_ok : checkTreeNode 11 72 13 [3,2,0,1,9,8,6,0,7,4] [12] [] t204568 = true := by
  decide +kernel
def t204567 : CertTree := (.conflictDup 3 6 7 10)
theorem t204567_ok : checkTreeNode 11 72 13 [3,2,0,1,8,12,6,10,7,4] [] [] t204567 = true := by
  decide +kernel
def t204566 : CertTree := (.conflictDup 2 5 7 10)
theorem t204566_ok : checkTreeNode 11 72 13 [3,2,12,1,8,0,6,10,7,4] [] [] t204566 = true := by
  decide +kernel
def t204565 : CertTree := (.dual 9 [(1,p 0x44731431882c518828c2)] [])
theorem t204565_ok : checkTreeNode 11 72 13 [3,2,0,1,8,0,6,10,7,4] [12] [] t204565 = true := by
  decide +kernel
def t204564 : CertTree := (.conflictDup 3 6 7 9)
theorem t204564_ok : checkTreeNode 11 72 13 [3,2,0,1,8,10,6,12,7,4] [] [] t204564 = true := by
  decide +kernel
def t204563 : CertTree := (.conflictDup 0 4 4 6)
theorem t204563_ok : checkTreeNode 11 72 13 [3,2,12,1,8,10,6,0,7,4] [] [] t204563 = true := by
  decide +kernel
def t204562 : CertTree := (.dual 11 [(1,p 0xa94838a418420a34618828c2),(1,p 0x4210)] [])
theorem t204562_ok : checkTreeNode 11 72 13 [3,2,0,1,8,10,6,0,7,4] [12] [] t204562 = true := by
  decide +kernel
def t179275 : CertTree := (.branch false t204581 [(2,t204582),(5,t204583)])
theorem t179275_ok : checkTreeNode 11 72 12 [3,2,0,1,9,0,8,6,7,4] [] [] t179275 = true := by
  dsimp only [t179275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204581_ok,t204582_ok,t204583_ok]
  decide +kernel
def t179274 : CertTree := (.branch false t204578 [(2,t204579),(5,t204580)])
theorem t179274_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,10,6,7,4] [] [] t179274 = true := by
  dsimp only [t179274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204578_ok,t204579_ok,t204580_ok]
  decide +kernel
def t179273 : CertTree := (.branch false t204575 [(2,t204576),(6,t204577)])
theorem t179273_ok : checkTreeNode 11 72 12 [3,2,0,1,8,10,0,6,7,4] [] [] t179273 = true := by
  dsimp only [t179273, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204575_ok,t204576_ok,t204577_ok]
  decide +kernel
def t179272 : CertTree := (.advance 8 10 t204574)
theorem t179272_ok : checkTreeNode 11 72 12 [3,2,0,1,10,9,7,6,8,4] [] [] t179272 = true := by
  dsimp only [t179272, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204574_ok]
  decide +kernel
def t179271 : CertTree := (.conflictDup 5 7 7 10)
theorem t179271_ok : checkTreeNode 11 72 12 [3,2,0,1,9,11,7,6,8,4] [] [] t179271 = true := by
  decide +kernel
def t179270 : CertTree := (.conflictDup 2 4 8 10)
theorem t179270_ok : checkTreeNode 11 72 12 [3,2,11,1,9,0,7,6,8,4] [] [] t179270 = true := by
  decide +kernel
def t179269 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179269_ok : checkTreeNode 11 72 12 [3,2,0,1,9,0,7,6,8,4] [11] [] t179269 = true := by
  decide +kernel
def t179268 : CertTree := (.conflictDup 5 7 8 10)
theorem t179268_ok : checkTreeNode 11 72 12 [3,2,0,1,9,8,7,6,11,4] [] [] t179268 = true := by
  decide +kernel
def t179267 : CertTree := (.conflictDup 1 3 6 8)
theorem t179267_ok : checkTreeNode 11 72 12 [3,2,11,1,9,8,7,6,0,4] [] [] t179267 = true := by
  decide +kernel
def t179266 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179266_ok : checkTreeNode 11 72 12 [3,2,0,1,9,8,7,6,0,4] [11] [] t179266 = true := by
  decide +kernel
def t179265 : CertTree := (.conflictDup 3 6 7 10)
theorem t179265_ok : checkTreeNode 11 72 12 [3,2,0,1,8,11,7,6,10,4] [] [] t179265 = true := by
  decide +kernel
def t179264 : CertTree := (.conflictDup 1 4 8 10)
theorem t179264_ok : checkTreeNode 11 72 12 [3,2,11,1,8,0,7,6,10,4] [] [] t179264 = true := by
  decide +kernel
def t179263 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179263_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,7,6,10,4] [11] [] t179263 = true := by
  decide +kernel
def t179262 : CertTree := (.conflictDup 5 7 7 9)
theorem t179262_ok : checkTreeNode 11 72 12 [3,2,0,1,8,10,7,6,11,4] [] [] t179262 = true := by
  decide +kernel
def t179261 : CertTree := (.conflictDup 1 3 6 8)
theorem t179261_ok : checkTreeNode 11 72 12 [3,2,11,1,8,10,7,6,0,4] [] [] t179261 = true := by
  decide +kernel
def t179260 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179260_ok : checkTreeNode 11 72 12 [3,2,0,1,8,10,7,6,0,4] [11] [] t179260 = true := by
  decide +kernel
def t179259 : CertTree := (.conflictDup 5 7 7 10)
theorem t179259_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,11,6,8,4] [] [] t179259 = true := by
  decide +kernel
def t179258 : CertTree := (.conflictDup 2 4 8 10)
theorem t179258_ok : checkTreeNode 11 72 12 [3,2,11,1,9,7,0,6,8,4] [] [] t179258 = true := by
  decide +kernel
def t179257 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179257_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,0,6,8,4] [11] [] t179257 = true := by
  decide +kernel
def t179256 : CertTree := (.conflictDup 5 7 8 10)
theorem t179256_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,8,6,11,4] [] [] t179256 = true := by
  decide +kernel
def t179255 : CertTree := (.conflictDup 1 4 6 8)
theorem t179255_ok : checkTreeNode 11 72 12 [3,2,11,1,9,7,8,6,0,4] [] [] t179255 = true := by
  decide +kernel
def t179254 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179254_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,8,6,0,4] [11] [] t179254 = true := by
  decide +kernel
def t179253 : CertTree := (.conflictDup 3 6 7 10)
theorem t179253_ok : checkTreeNode 11 72 12 [3,2,0,1,7,11,10,6,9,4] [] [] t179253 = true := by
  decide +kernel
def t179252 : CertTree := (.conflictDup 1 3 8 10)
theorem t179252_ok : checkTreeNode 11 72 12 [3,2,11,1,7,0,10,6,9,4] [] [] t179252 = true := by
  decide +kernel
def t179251 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179251_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,10,6,9,4] [11] [] t179251 = true := by
  decide +kernel
def t179250 : CertTree := (.conflictDup 4 6 6 8)
theorem t179250_ok : checkTreeNode 11 72 12 [3,2,0,1,7,10,11,6,9,4] [] [] t179250 = true := by
  decide +kernel
def t179249 : CertTree := (.conflictDup 1 3 8 10)
theorem t179249_ok : checkTreeNode 11 72 12 [3,2,11,1,7,10,0,6,9,4] [] [] t179249 = true := by
  decide +kernel
def t179248 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t179248_ok : checkTreeNode 11 72 12 [3,2,0,1,7,10,0,6,9,4] [11] [] t179248 = true := by
  decide +kernel
def t179247 : CertTree := (.conflictDup 5 7 7 10)
theorem t179247_ok : checkTreeNode 11 72 12 [3,2,0,1,7,11,9,6,10,4] [] [] t179247 = true := by
  decide +kernel
def t179246 : CertTree := (.conflictDup 1 4 8 10)
theorem t179246_ok : checkTreeNode 11 72 12 [3,2,11,1,7,0,9,6,10,4] [] [] t179246 = true := by
  decide +kernel
def t179245 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179245_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,9,6,10,4] [11] [] t179245 = true := by
  decide +kernel
def t179244 : CertTree := (.conflictDup 6 8 8 10)
theorem t179244_ok : checkTreeNode 11 72 12 [3,2,0,1,7,10,9,6,11,4] [] [] t179244 = true := by
  decide +kernel
def t179243 : CertTree := (.conflictDup 2 5 5 7)
theorem t179243_ok : checkTreeNode 11 72 12 [3,2,11,1,7,10,9,6,0,4] [] [] t179243 = true := by
  decide +kernel
def t179242 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179242_ok : checkTreeNode 11 72 12 [3,2,0,1,7,10,9,6,0,4] [11] [] t179242 = true := by
  decide +kernel
def t179241 : CertTree := (.branch false t204571 [(2,t204572),(5,t204573)])
theorem t179241_ok : checkTreeNode 11 72 12 [3,2,0,1,9,0,6,8,7,4] [] [] t179241 = true := by
  dsimp only [t179241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204571_ok,t204572_ok,t204573_ok]
  decide +kernel
def t179240 : CertTree := (.branch false t204568 [(2,t204569),(7,t204570)])
theorem t179240_ok : checkTreeNode 11 72 12 [3,2,0,1,9,8,6,0,7,4] [] [] t179240 = true := by
  dsimp only [t179240, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204568_ok,t204569_ok,t204570_ok]
  decide +kernel
def t179239 : CertTree := (.branch false t204565 [(2,t204566),(5,t204567)])
theorem t179239_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,6,10,7,4] [] [] t179239 = true := by
  dsimp only [t179239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204565_ok,t204566_ok,t204567_ok]
  decide +kernel
def t179238 : CertTree := (.branch false t204562 [(2,t204563),(7,t204564)])
theorem t179238_ok : checkTreeNode 11 72 12 [3,2,0,1,8,10,6,0,7,4] [] [] t179238 = true := by
  dsimp only [t179238, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204562_ok,t204563_ok,t204564_ok]
  decide +kernel
def t179237 : CertTree := (.conflictDup 3 6 6 9)
theorem t179237_ok : checkTreeNode 11 72 12 [3,2,0,1,9,11,6,7,8,4] [] [] t179237 = true := by
  decide +kernel
def t179236 : CertTree := (.conflictDup 2 4 8 10)
theorem t179236_ok : checkTreeNode 11 72 12 [3,2,11,1,9,0,6,7,8,4] [] [] t179236 = true := by
  decide +kernel
def t179235 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179235_ok : checkTreeNode 11 72 12 [3,2,0,1,9,0,6,7,8,4] [11] [] t179235 = true := by
  decide +kernel
def t179234 : CertTree := (.conflictDup 3 6 7 9)
theorem t179234_ok : checkTreeNode 11 72 12 [3,2,0,1,9,8,6,7,11,4] [] [] t179234 = true := by
  decide +kernel
def t179233 : CertTree := (.conflictDup 1 3 6 8)
theorem t179233_ok : checkTreeNode 11 72 12 [3,2,11,1,9,8,6,7,0,4] [] [] t179233 = true := by
  decide +kernel
def t179232 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179232_ok : checkTreeNode 11 72 12 [3,2,0,1,9,8,6,7,0,4] [11] [] t179232 = true := by
  decide +kernel
def t179231 : CertTree := (.conflictDup 5 7 7 9)
theorem t179231_ok : checkTreeNode 11 72 12 [3,2,0,1,8,11,6,7,10,4] [] [] t179231 = true := by
  decide +kernel
def t179230 : CertTree := (.conflictDup 1 4 8 10)
theorem t179230_ok : checkTreeNode 11 72 12 [3,2,11,1,8,0,6,7,10,4] [] [] t179230 = true := by
  decide +kernel
def t179229 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179229_ok : checkTreeNode 11 72 12 [3,2,0,1,8,0,6,7,10,4] [11] [] t179229 = true := by
  decide +kernel
def t179228 : CertTree := (.conflictDup 4 6 7 9)
theorem t179228_ok : checkTreeNode 11 72 12 [3,2,0,1,8,10,6,7,11,4] [] [] t179228 = true := by
  decide +kernel
def t179227 : CertTree := (.conflictDup 1 3 6 8)
theorem t179227_ok : checkTreeNode 11 72 12 [3,2,11,1,8,10,6,7,0,4] [] [] t179227 = true := by
  decide +kernel
def t179226 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179226_ok : checkTreeNode 11 72 12 [3,2,0,1,8,10,6,7,0,4] [11] [] t179226 = true := by
  decide +kernel
def t179225 : CertTree := (.conflictDup 3 7 7 10)
theorem t179225_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,6,11,8,4] [] [] t179225 = true := by
  decide +kernel
def t179224 : CertTree := (.conflictDup 2 4 8 10)
theorem t179224_ok : checkTreeNode 11 72 12 [3,2,11,1,9,7,6,0,8,4] [] [] t179224 = true := by
  decide +kernel
def t179223 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179223_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,6,0,8,4] [11] [] t179223 = true := by
  decide +kernel
def t179222 : CertTree := (.conflictDup 3 7 7 10)
theorem t179222_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,6,8,11,4] [] [] t179222 = true := by
  decide +kernel
def t179221 : CertTree := (.conflictDup 1 4 6 8)
theorem t179221_ok : checkTreeNode 11 72 12 [3,2,11,1,9,7,6,8,0,4] [] [] t179221 = true := by
  decide +kernel
def t179220 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t179220_ok : checkTreeNode 11 72 12 [3,2,0,1,9,7,6,8,0,4] [11] [] t179220 = true := by
  decide +kernel
def t179219 : CertTree := (.conflictDup 4 7 7 9)
theorem t179219_ok : checkTreeNode 11 72 12 [3,2,0,1,8,7,6,11,10,4] [] [] t179219 = true := by
  decide +kernel
def t179218 : CertTree := (.conflictDup 1 4 8 10)
theorem t179218_ok : checkTreeNode 11 72 12 [3,2,11,1,8,7,6,0,10,4] [] [] t179218 = true := by
  decide +kernel
def t179217 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179217_ok : checkTreeNode 11 72 12 [3,2,0,1,8,7,6,0,10,4] [11] [] t179217 = true := by
  decide +kernel
def t179216 : CertTree := (.conflictDup 3 6 7 9)
theorem t179216_ok : checkTreeNode 11 72 12 [3,2,0,1,7,11,6,10,9,4] [] [] t179216 = true := by
  decide +kernel
def t179215 : CertTree := (.conflictDup 1 3 8 10)
theorem t179215_ok : checkTreeNode 11 72 12 [3,2,11,1,7,0,6,10,9,4] [] [] t179215 = true := by
  decide +kernel
def t179214 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179214_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,6,10,9,4] [11] [] t179214 = true := by
  decide +kernel
def t179213 : CertTree := (.conflictDup 3 7 7 10)
theorem t179213_ok : checkTreeNode 11 72 12 [3,2,0,1,7,10,6,11,9,4] [] [] t179213 = true := by
  decide +kernel
def t179212 : CertTree := (.conflictDup 1 3 8 10)
theorem t179212_ok : checkTreeNode 11 72 12 [3,2,11,1,7,10,6,0,9,4] [] [] t179212 = true := by
  decide +kernel
def t179211 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179211_ok : checkTreeNode 11 72 12 [3,2,0,1,7,10,6,0,9,4] [11] [] t179211 = true := by
  decide +kernel
def t179210 : CertTree := (.conflictDup 3 6 7 9)
theorem t179210_ok : checkTreeNode 11 72 12 [3,2,0,1,7,11,6,9,10,4] [] [] t179210 = true := by
  decide +kernel
def t179209 : CertTree := (.conflictDup 1 4 8 10)
theorem t179209_ok : checkTreeNode 11 72 12 [3,2,11,1,7,0,6,9,10,4] [] [] t179209 = true := by
  decide +kernel
def t179208 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t179208_ok : checkTreeNode 11 72 12 [3,2,0,1,7,0,6,9,10,4] [11] [] t179208 = true := by
  decide +kernel
def t179207 : CertTree := (.conflictDup 3 6 6 8)
theorem t179207_ok : checkTreeNode 11 72 12 [3,2,0,1,7,9,6,11,10,4] [] [] t179207 = true := by
  decide +kernel
def t179206 : CertTree := (.conflictDup 1 4 8 10)
theorem t179206_ok : checkTreeNode 11 72 12 [3,2,11,1,7,9,6,0,10,4] [] [] t179206 = true := by
  decide +kernel
def t179205 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t179205_ok : checkTreeNode 11 72 12 [3,2,0,1,7,9,6,0,10,4] [11] [] t179205 = true := by
  decide +kernel
def t145469 : CertTree := (.advance 8 10 t179275)
theorem t145469_ok : checkTreeNode 11 72 11 [3,2,0,1,9,0,8,6,7,4] [] [] t145469 = true := by
  dsimp only [t145469, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179275_ok]
  decide +kernel
def t145468 : CertTree := (.advance 8 10 t179274)
theorem t145468_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,10,6,7,4] [] [] t145468 = true := by
  dsimp only [t145468, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179274_ok]
  decide +kernel
def t145467 : CertTree := (.advance 8 10 t179273)
theorem t145467_ok : checkTreeNode 11 72 11 [3,2,0,1,8,10,0,6,7,4] [] [] t145467 = true := by
  dsimp only [t145467, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179273_ok]
  decide +kernel
def t145466 : CertTree := (.conflictDup 2 4 8 10)
theorem t145466_ok : checkTreeNode 11 72 11 [3,2,10,1,8,0,0,6,7,4] [] [] t145466 = true := by
  decide +kernel
def t145465 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t145465_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,0,6,7,4] [10] [] t145465 = true := by
  decide +kernel
def t145464 : CertTree := (.advance 3 5 t179272)
theorem t145464_ok : checkTreeNode 11 72 11 [3,2,0,1,10,9,7,6,8,4] [] [] t145464 = true := by
  dsimp only [t145464, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179272_ok]
  decide +kernel
def t145463 : CertTree := (.conflictDup 1 3 8 10)
theorem t145463_ok : checkTreeNode 11 72 11 [3,2,10,1,0,9,7,6,8,4] [] [] t145463 = true := by
  decide +kernel
def t145462 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145462_ok : checkTreeNode 11 72 11 [3,2,0,1,0,9,7,6,8,4] [10] [] t145462 = true := by
  decide +kernel
def t145461 : CertTree := (.branch false t179269 [(2,t179270),(5,t179271)])
theorem t145461_ok : checkTreeNode 11 72 11 [3,2,0,1,9,0,7,6,8,4] [] [] t145461 = true := by
  dsimp only [t145461, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179269_ok,t179270_ok,t179271_ok]
  decide +kernel
def t145460 : CertTree := (.branch false t179266 [(2,t179267),(8,t179268)])
theorem t145460_ok : checkTreeNode 11 72 11 [3,2,0,1,9,8,7,6,0,4] [] [] t145460 = true := by
  dsimp only [t145460, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179266_ok,t179267_ok,t179268_ok]
  decide +kernel
def t145459 : CertTree := (.branch false t179263 [(2,t179264),(5,t179265)])
theorem t145459_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,7,6,10,4] [] [] t145459 = true := by
  dsimp only [t145459, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179263_ok,t179264_ok,t179265_ok]
  decide +kernel
def t145458 : CertTree := (.branch false t179260 [(2,t179261),(8,t179262)])
theorem t145458_ok : checkTreeNode 11 72 11 [3,2,0,1,8,10,7,6,0,4] [] [] t145458 = true := by
  dsimp only [t145458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179260_ok,t179261_ok,t179262_ok]
  decide +kernel
def t145457 : CertTree := (.conflictDup 1 4 6 8)
theorem t145457_ok : checkTreeNode 11 72 11 [3,2,10,1,8,0,7,6,0,4] [] [] t145457 = true := by
  decide +kernel
def t145456 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145456_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,7,6,0,4] [10] [] t145456 = true := by
  decide +kernel
def t145455 : CertTree := (.conflictDup 3 6 7 10)
theorem t145455_ok : checkTreeNode 11 72 11 [3,2,0,1,10,7,9,6,8,4] [] [] t145455 = true := by
  decide +kernel
def t145454 : CertTree := (.conflictDup 1 3 8 10)
theorem t145454_ok : checkTreeNode 11 72 11 [3,2,10,1,0,7,9,6,8,4] [] [] t145454 = true := by
  decide +kernel
def t145453 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145453_ok : checkTreeNode 11 72 11 [3,2,0,1,0,7,9,6,8,4] [10] [] t145453 = true := by
  decide +kernel
def t145452 : CertTree := (.branch false t179257 [(2,t179258),(6,t179259)])
theorem t145452_ok : checkTreeNode 11 72 11 [3,2,0,1,9,7,0,6,8,4] [] [] t145452 = true := by
  dsimp only [t145452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179257_ok,t179258_ok,t179259_ok]
  decide +kernel
def t145451 : CertTree := (.branch false t179254 [(2,t179255),(8,t179256)])
theorem t145451_ok : checkTreeNode 11 72 11 [3,2,0,1,9,7,8,6,0,4] [] [] t145451 = true := by
  dsimp only [t145451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179254_ok,t179255_ok,t179256_ok]
  decide +kernel
def t145450 : CertTree := (.conflictDup 3 6 7 9)
theorem t145450_ok : checkTreeNode 11 72 11 [3,2,0,1,8,7,0,6,10,4] [] [] t145450 = true := by
  decide +kernel
def t145449 : CertTree := (.conflictDup 3 6 6 8)
theorem t145449_ok : checkTreeNode 11 72 11 [3,2,0,1,8,7,10,6,0,4] [] [] t145449 = true := by
  decide +kernel
def t145448 : CertTree := (.conflictDup 0 3 4 6)
theorem t145448_ok : checkTreeNode 11 72 11 [3,2,10,1,8,7,0,6,0,4] [] [] t145448 = true := by
  decide +kernel
def t145447 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145447_ok : checkTreeNode 11 72 11 [3,2,0,1,8,7,0,6,0,4] [10] [] t145447 = true := by
  decide +kernel
def t145446 : CertTree := (.branch false t179251 [(2,t179252),(5,t179253)])
theorem t145446_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,10,6,9,4] [] [] t145446 = true := by
  dsimp only [t145446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179251_ok,t179252_ok,t179253_ok]
  decide +kernel
def t145445 : CertTree := (.branch false t179248 [(2,t179249),(6,t179250)])
theorem t145445_ok : checkTreeNode 11 72 11 [3,2,0,1,7,10,0,6,9,4] [] [] t145445 = true := by
  dsimp only [t145445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179248_ok,t179249_ok,t179250_ok]
  decide +kernel
def t145444 : CertTree := (.conflictDup 1 4 8 10)
theorem t145444_ok : checkTreeNode 11 72 11 [3,2,10,1,7,0,0,6,9,4] [] [] t145444 = true := by
  decide +kernel
def t145443 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t145443_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,0,6,9,4] [10] [] t145443 = true := by
  decide +kernel
def t145442 : CertTree := (.branch false t179245 [(2,t179246),(5,t179247)])
theorem t145442_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,9,6,10,4] [] [] t145442 = true := by
  dsimp only [t145442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179245_ok,t179246_ok,t179247_ok]
  decide +kernel
def t145441 : CertTree := (.branch false t179242 [(2,t179243),(8,t179244)])
theorem t145441_ok : checkTreeNode 11 72 11 [3,2,0,1,7,10,9,6,0,4] [] [] t145441 = true := by
  dsimp only [t145441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179242_ok,t179243_ok,t179244_ok]
  decide +kernel
def t145440 : CertTree := (.conflictDup 0 3 6 8)
theorem t145440_ok : checkTreeNode 11 72 11 [3,2,10,1,7,0,9,6,0,4] [] [] t145440 = true := by
  decide +kernel
def t145439 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145439_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,9,6,0,4] [10] [] t145439 = true := by
  decide +kernel
def t145438 : CertTree := (.conflictDup 4 6 7 9)
theorem t145438_ok : checkTreeNode 11 72 11 [3,2,0,1,7,9,0,6,10,4] [] [] t145438 = true := by
  decide +kernel
def t145437 : CertTree := (.conflictDup 4 6 6 8)
theorem t145437_ok : checkTreeNode 11 72 11 [3,2,0,1,7,9,10,6,0,4] [] [] t145437 = true := by
  decide +kernel
def t145436 : CertTree := (.conflictDup 0 4 4 6)
theorem t145436_ok : checkTreeNode 11 72 11 [3,2,10,1,7,9,0,6,0,4] [] [] t145436 = true := by
  decide +kernel
def t145435 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t145435_ok : checkTreeNode 11 72 11 [3,2,0,1,7,9,0,6,0,4] [10] [] t145435 = true := by
  decide +kernel
def t145434 : CertTree := (.advance 8 10 t179241)
theorem t145434_ok : checkTreeNode 11 72 11 [3,2,0,1,9,0,6,8,7,4] [] [] t145434 = true := by
  dsimp only [t145434, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179241_ok]
  decide +kernel
def t145433 : CertTree := (.conflictDup 3 5 8 10)
theorem t145433_ok : checkTreeNode 11 72 11 [3,2,0,1,10,8,6,9,7,4] [] [] t145433 = true := by
  decide +kernel
def t145432 : CertTree := (.conflictDup 2 4 8 10)
theorem t145432_ok : checkTreeNode 11 72 11 [3,2,10,1,0,8,6,9,7,4] [] [] t145432 = true := by
  decide +kernel
def t145431 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145431_ok : checkTreeNode 11 72 11 [3,2,0,1,0,8,6,9,7,4] [10] [] t145431 = true := by
  decide +kernel
def t145430 : CertTree := (.advance 8 10 t179240)
theorem t145430_ok : checkTreeNode 11 72 11 [3,2,0,1,9,8,6,0,7,4] [] [] t145430 = true := by
  dsimp only [t145430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179240_ok]
  decide +kernel
def t145429 : CertTree := (.advance 8 10 t179239)
theorem t145429_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,6,10,7,4] [] [] t145429 = true := by
  dsimp only [t145429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179239_ok]
  decide +kernel
def t145428 : CertTree := (.advance 8 10 t179238)
theorem t145428_ok : checkTreeNode 11 72 11 [3,2,0,1,8,10,6,0,7,4] [] [] t145428 = true := by
  dsimp only [t145428, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179238_ok]
  decide +kernel
def t145427 : CertTree := (.conflictDup 2 4 8 10)
theorem t145427_ok : checkTreeNode 11 72 11 [3,2,10,1,8,0,6,0,7,4] [] [] t145427 = true := by
  decide +kernel
def t145426 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145426_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,6,0,7,4] [10] [] t145426 = true := by
  decide +kernel
def t145425 : CertTree := (.branch false t179235 [(2,t179236),(5,t179237)])
theorem t145425_ok : checkTreeNode 11 72 11 [3,2,0,1,9,0,6,7,8,4] [] [] t145425 = true := by
  dsimp only [t145425, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179235_ok,t179236_ok,t179237_ok]
  decide +kernel
def t145424 : CertTree := (.branch false t179232 [(2,t179233),(8,t179234)])
theorem t145424_ok : checkTreeNode 11 72 11 [3,2,0,1,9,8,6,7,0,4] [] [] t145424 = true := by
  dsimp only [t145424, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179232_ok,t179233_ok,t179234_ok]
  decide +kernel
def t145423 : CertTree := (.branch false t179229 [(2,t179230),(5,t179231)])
theorem t145423_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,6,7,10,4] [] [] t145423 = true := by
  dsimp only [t145423, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179229_ok,t179230_ok,t179231_ok]
  decide +kernel
def t145422 : CertTree := (.branch false t179226 [(2,t179227),(8,t179228)])
theorem t145422_ok : checkTreeNode 11 72 11 [3,2,0,1,8,10,6,7,0,4] [] [] t145422 = true := by
  dsimp only [t145422, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179226_ok,t179227_ok,t179228_ok]
  decide +kernel
def t145421 : CertTree := (.conflictDup 1 4 6 8)
theorem t145421_ok : checkTreeNode 11 72 11 [3,2,10,1,8,0,6,7,0,4] [] [] t145421 = true := by
  decide +kernel
def t145420 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145420_ok : checkTreeNode 11 72 11 [3,2,0,1,8,0,6,7,0,4] [10] [] t145420 = true := by
  decide +kernel
def t145419 : CertTree := (.conflictDup 4 6 7 9)
theorem t145419_ok : checkTreeNode 11 72 11 [3,2,0,1,10,7,6,9,8,4] [] [] t145419 = true := by
  decide +kernel
def t145418 : CertTree := (.conflictDup 1 3 8 10)
theorem t145418_ok : checkTreeNode 11 72 11 [3,2,10,1,0,7,6,9,8,4] [] [] t145418 = true := by
  decide +kernel
def t145417 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t145417_ok : checkTreeNode 11 72 11 [3,2,0,1,0,7,6,9,8,4] [10] [] t145417 = true := by
  decide +kernel
def t145416 : CertTree := (.branch false t179223 [(2,t179224),(7,t179225)])
theorem t145416_ok : checkTreeNode 11 72 11 [3,2,0,1,9,7,6,0,8,4] [] [] t145416 = true := by
  dsimp only [t145416, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179223_ok,t179224_ok,t179225_ok]
  decide +kernel
def t145415 : CertTree := (.branch false t179220 [(2,t179221),(8,t179222)])
theorem t145415_ok : checkTreeNode 11 72 11 [3,2,0,1,9,7,6,8,0,4] [] [] t145415 = true := by
  dsimp only [t145415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179220_ok,t179221_ok,t179222_ok]
  decide +kernel
def t145414 : CertTree := (.branch false t179217 [(2,t179218),(7,t179219)])
theorem t145414_ok : checkTreeNode 11 72 11 [3,2,0,1,8,7,6,0,10,4] [] [] t145414 = true := by
  dsimp only [t145414, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179217_ok,t179218_ok,t179219_ok]
  decide +kernel
def t145413 : CertTree := (.conflictDup 3 6 6 8)
theorem t145413_ok : checkTreeNode 11 72 11 [3,2,0,1,8,7,6,10,0,4] [] [] t145413 = true := by
  decide +kernel
def t145412 : CertTree := (.conflictDup 1 4 5 7)
theorem t145412_ok : checkTreeNode 11 72 11 [3,2,10,1,8,7,6,0,0,4] [] [] t145412 = true := by
  decide +kernel
def t145411 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t145411_ok : checkTreeNode 11 72 11 [3,2,0,1,8,7,6,0,0,4] [10] [] t145411 = true := by
  decide +kernel
def t145410 : CertTree := (.branch false t179214 [(2,t179215),(5,t179216)])
theorem t145410_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,6,10,9,4] [] [] t145410 = true := by
  dsimp only [t145410, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179214_ok,t179215_ok,t179216_ok]
  decide +kernel
def t145409 : CertTree := (.branch false t179211 [(2,t179212),(7,t179213)])
theorem t145409_ok : checkTreeNode 11 72 11 [3,2,0,1,7,10,6,0,9,4] [] [] t145409 = true := by
  dsimp only [t145409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179211_ok,t179212_ok,t179213_ok]
  decide +kernel
def t145408 : CertTree := (.conflictDup 1 4 8 10)
theorem t145408_ok : checkTreeNode 11 72 11 [3,2,10,1,7,0,6,0,9,4] [] [] t145408 = true := by
  decide +kernel
def t145407 : CertTree := (.dual 8 [(1,p 0x2a520e3c731431882c518820c2),(2,p 0x8420318c)] [])
theorem t145407_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,6,0,9,4] [10] [] t145407 = true := by
  decide +kernel
def t145406 : CertTree := (.branch false t179208 [(2,t179209),(5,t179210)])
theorem t145406_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,6,9,10,4] [] [] t145406 = true := by
  dsimp only [t145406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179208_ok,t179209_ok,t179210_ok]
  decide +kernel
def t145405 : CertTree := (.dual 9 [(1,p 0x54a4a0524e2c518828c2)] [])
theorem t145405_ok : checkTreeNode 11 72 11 [3,2,0,1,7,10,6,9,0,4] [] [] t145405 = true := by
  decide +kernel
def t145404 : CertTree := (.conflictDup 0 3 6 8)
theorem t145404_ok : checkTreeNode 11 72 11 [3,2,10,1,7,0,6,9,0,4] [] [] t145404 = true := by
  decide +kernel
def t145403 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t145403_ok : checkTreeNode 11 72 11 [3,2,0,1,7,0,6,9,0,4] [10] [] t145403 = true := by
  decide +kernel
def t145402 : CertTree := (.branch false t179205 [(2,t179206),(7,t179207)])
theorem t145402_ok : checkTreeNode 11 72 11 [3,2,0,1,7,9,6,0,10,4] [] [] t145402 = true := by
  dsimp only [t145402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t179205_ok,t179206_ok,t179207_ok]
  decide +kernel
def t145401 : CertTree := (.conflictDup 4 6 6 8)
theorem t145401_ok : checkTreeNode 11 72 11 [3,2,0,1,7,9,6,10,0,4] [] [] t145401 = true := by
  decide +kernel
def t145400 : CertTree := (.conflictDup 0 3 5 7)
theorem t145400_ok : checkTreeNode 11 72 11 [3,2,10,1,7,9,6,0,0,4] [] [] t145400 = true := by
  decide +kernel
def t145399 : CertTree := (.dual 30 [(1,p 0x2aa94838a418420a34518828c2),(2,p 0x1554a41c420c2c418820c2),(2,p 0x2a52101c318818c2),(1,p 0x5252)] [])
theorem t145399_ok : checkTreeNode 11 72 11 [3,2,0,1,7,9,6,0,0,4] [10] [] t145399 = true := by
  decide +kernel
def t106235 : CertTree := (.conflictDup 5 7 7 10)
theorem t106235_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,8,6,7,4] [] [] t106235 = true := by
  decide +kernel
def t106234 : CertTree := (.advance 3 5 t145469)
theorem t106234_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,8,6,7,4] [] [] t106234 = true := by
  dsimp only [t106234, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145469_ok]
  decide +kernel
def t106233 : CertTree := (.conflictDup 1 3 8 10)
theorem t106233_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,8,6,7,4] [] [] t106233 = true := by
  decide +kernel
def t106232 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106232_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,8,6,7,4] [9] [] t106232 = true := by
  decide +kernel
def t106231 : CertTree := (.conflictDup 5 7 7 10)
theorem t106231_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,9,6,7,4] [] [] t106231 = true := by
  decide +kernel
def t106230 : CertTree := (.conflictDup 4 6 7 10)
theorem t106230_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,0,6,7,4] [] [] t106230 = true := by
  decide +kernel
def t106229 : CertTree := (.conflictDup 1 3 8 10)
theorem t106229_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,0,6,7,4] [] [] t106229 = true := by
  decide +kernel
def t106228 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106228_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,0,6,7,4] [9] [] t106228 = true := by
  decide +kernel
def t106227 : CertTree := (.branch false t145465 [(2,t145466),(5,t145467),(6,t145468)])
theorem t106227_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,0,6,7,4] [] [] t106227 = true := by
  dsimp only [t106227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145465_ok,t145466_ok,t145467_ok,t145468_ok]
  decide +kernel
def t106226 : CertTree := (.branch false t145462 [(2,t145463),(4,t145464)])
theorem t106226_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,7,6,8,4] [] [] t106226 = true := by
  dsimp only [t106226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145462_ok,t145463_ok,t145464_ok]
  decide +kernel
def t106225 : CertTree := (.advance 3 5 t145461)
theorem t106225_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,7,6,8,4] [] [] t106225 = true := by
  dsimp only [t106225, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145461_ok]
  decide +kernel
def t106224 : CertTree := (.conflictDup 1 4 8 10)
theorem t106224_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,7,6,8,4] [] [] t106224 = true := by
  decide +kernel
def t106223 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106223_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,7,6,8,4] [9] [] t106223 = true := by
  decide +kernel
def t106222 : CertTree := (.conflictDup 6 8 8 10)
theorem t106222_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,7,6,9,4] [] [] t106222 = true := by
  decide +kernel
def t106221 : CertTree := (.advance 3 5 t145460)
theorem t106221_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,7,6,0,4] [] [] t106221 = true := by
  dsimp only [t106221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145460_ok]
  decide +kernel
def t106220 : CertTree := (.conflictDup 0 4 5 7)
theorem t106220_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,7,6,0,4] [] [] t106220 = true := by
  decide +kernel
def t106219 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106219_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,7,6,0,4] [9] [] t106219 = true := by
  decide +kernel
def t106218 : CertTree := (.branch false t145456 [(2,t145457),(5,t145458),(8,t145459)])
theorem t106218_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,7,6,0,4] [] [] t106218 = true := by
  dsimp only [t106218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145456_ok,t145457_ok,t145458_ok,t145459_ok]
  decide +kernel
def t106217 : CertTree := (.branch false t145453 [(2,t145454),(4,t145455)])
theorem t106217_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,9,6,8,4] [] [] t106217 = true := by
  dsimp only [t106217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145453_ok,t145454_ok,t145455_ok]
  decide +kernel
def t106216 : CertTree := (.advance 3 5 t145452)
theorem t106216_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,0,6,8,4] [] [] t106216 = true := by
  dsimp only [t106216, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145452_ok]
  decide +kernel
def t106215 : CertTree := (.conflictDup 1 4 8 10)
theorem t106215_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,0,6,8,4] [] [] t106215 = true := by
  decide +kernel
def t106214 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t106214_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,0,6,8,4] [9] [] t106214 = true := by
  decide +kernel
def t106213 : CertTree := (.conflictDup 5 7 7 9)
theorem t106213_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,8,6,9,4] [] [] t106213 = true := by
  decide +kernel
def t106212 : CertTree := (.advance 3 5 t145451)
theorem t106212_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,8,6,0,4] [] [] t106212 = true := by
  dsimp only [t106212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145451_ok]
  decide +kernel
def t106211 : CertTree := (.conflictDup 0 3 6 8)
theorem t106211_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,8,6,0,4] [] [] t106211 = true := by
  decide +kernel
def t106210 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106210_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,8,6,0,4] [9] [] t106210 = true := by
  decide +kernel
def t106209 : CertTree := (.branch false t145447 [(2,t145448),(6,t145449),(8,t145450)])
theorem t106209_ok : checkTreeNode 11 72 10 [3,2,0,1,8,7,0,6,0,4] [] [] t106209 = true := by
  dsimp only [t106209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145447_ok,t145448_ok,t145449_ok,t145450_ok]
  decide +kernel
def t106208 : CertTree := (.branch false t145443 [(2,t145444),(5,t145445),(6,t145446)])
theorem t106208_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,0,6,9,4] [] [] t106208 = true := by
  dsimp only [t106208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145443_ok,t145444_ok,t145445_ok,t145446_ok]
  decide +kernel
def t106207 : CertTree := (.branch false t145439 [(2,t145440),(5,t145441),(8,t145442)])
theorem t106207_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,9,6,0,4] [] [] t106207 = true := by
  dsimp only [t106207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145439_ok,t145440_ok,t145441_ok,t145442_ok]
  decide +kernel
def t106206 : CertTree := (.branch false t145435 [(2,t145436),(6,t145437),(8,t145438)])
theorem t106206_ok : checkTreeNode 11 72 10 [3,2,0,1,7,9,0,6,0,4] [] [] t106206 = true := by
  dsimp only [t106206, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145435_ok,t145436_ok,t145437_ok,t145438_ok]
  decide +kernel
def t106205 : CertTree := (.dual 30 [(1,p 0x1529282aa9062873103186),(2,p 0xa9494154473143188),(2,p 0x54a4a079e318a),(1,p 0x29291e318c)] [])
theorem t106205_ok : checkTreeNode 11 72 10 [3,2,9,1,7,0,0,6,0,4] [] [] t106205 = true := by
  decide +kernel
def t106204 : CertTree := (.dual 30 [(1,p 0xa949415548314398834518828c2),(2,p 0xa94941544731431882c418820c2),(2,p 0x54a4a079e318a1c318818c2),(1,p 0x29291e318c)] [])
theorem t106204_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,0,6,0,4] [9] [] t106204 = true := by
  decide +kernel
def t106203 : CertTree := (.conflictDup 5 7 7 9)
theorem t106203_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,6,8,7,4] [] [] t106203 = true := by
  decide +kernel
def t106202 : CertTree := (.advance 3 5 t145434)
theorem t106202_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,6,8,7,4] [] [] t106202 = true := by
  dsimp only [t106202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145434_ok]
  decide +kernel
def t106201 : CertTree := (.conflictDup 1 3 8 10)
theorem t106201_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,6,8,7,4] [] [] t106201 = true := by
  decide +kernel
def t106200 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106200_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,6,8,7,4] [9] [] t106200 = true := by
  decide +kernel
def t106199 : CertTree := (.branch false t145431 [(2,t145432),(4,t145433)])
theorem t106199_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,6,9,7,4] [] [] t106199 = true := by
  dsimp only [t106199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145431_ok,t145432_ok,t145433_ok]
  decide +kernel
def t106198 : CertTree := (.advance 3 5 t145430)
theorem t106198_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,6,0,7,4] [] [] t106198 = true := by
  dsimp only [t106198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145430_ok]
  decide +kernel
def t106197 : CertTree := (.conflictDup 1 3 8 10)
theorem t106197_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,6,0,7,4] [] [] t106197 = true := by
  decide +kernel
def t106196 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106196_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,6,0,7,4] [9] [] t106196 = true := by
  decide +kernel
def t106195 : CertTree := (.branch false t145426 [(2,t145427),(5,t145428),(7,t145429)])
theorem t106195_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,6,0,7,4] [] [] t106195 = true := by
  dsimp only [t106195, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145426_ok,t145427_ok,t145428_ok,t145429_ok]
  decide +kernel
def t106194 : CertTree := (.conflictDup 5 7 7 9)
theorem t106194_ok : checkTreeNode 11 72 10 [3,2,0,1,0,9,6,7,8,4] [] [] t106194 = true := by
  decide +kernel
def t106193 : CertTree := (.advance 3 5 t145425)
theorem t106193_ok : checkTreeNode 11 72 10 [3,2,0,1,9,0,6,7,8,4] [] [] t106193 = true := by
  dsimp only [t106193, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145425_ok]
  decide +kernel
def t106192 : CertTree := (.conflictDup 1 4 8 10)
theorem t106192_ok : checkTreeNode 11 72 10 [3,2,9,1,0,0,6,7,8,4] [] [] t106192 = true := by
  decide +kernel
def t106191 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t106191_ok : checkTreeNode 11 72 10 [3,2,0,1,0,0,6,7,8,4] [9] [] t106191 = true := by
  decide +kernel
def t106190 : CertTree := (.conflictDup 6 8 8 10)
theorem t106190_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,6,7,9,4] [] [] t106190 = true := by
  decide +kernel
def t106189 : CertTree := (.advance 3 5 t145424)
theorem t106189_ok : checkTreeNode 11 72 10 [3,2,0,1,9,8,6,7,0,4] [] [] t106189 = true := by
  dsimp only [t106189, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145424_ok]
  decide +kernel
def t106188 : CertTree := (.conflictDup 0 3 5 7)
theorem t106188_ok : checkTreeNode 11 72 10 [3,2,9,1,0,8,6,7,0,4] [] [] t106188 = true := by
  decide +kernel
def t106187 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106187_ok : checkTreeNode 11 72 10 [3,2,0,1,0,8,6,7,0,4] [9] [] t106187 = true := by
  decide +kernel
def t106186 : CertTree := (.branch false t145420 [(2,t145421),(5,t145422),(8,t145423)])
theorem t106186_ok : checkTreeNode 11 72 10 [3,2,0,1,8,0,6,7,0,4] [] [] t106186 = true := by
  dsimp only [t106186, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145420_ok,t145421_ok,t145422_ok,t145423_ok]
  decide +kernel
def t106185 : CertTree := (.branch false t145417 [(2,t145418),(4,t145419)])
theorem t106185_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,6,9,8,4] [] [] t106185 = true := by
  dsimp only [t106185, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145417_ok,t145418_ok,t145419_ok]
  decide +kernel
def t106184 : CertTree := (.advance 3 5 t145416)
theorem t106184_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,6,0,8,4] [] [] t106184 = true := by
  dsimp only [t106184, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145416_ok]
  decide +kernel
def t106183 : CertTree := (.conflictDup 1 4 8 10)
theorem t106183_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,6,0,8,4] [] [] t106183 = true := by
  decide +kernel
def t106182 : CertTree := (.dual 9998 [(1034,p 0x2a520e21061e39482c418820c2),(345,p 0x1521071a314824418820c2),(345,p 0x521034629020c6)] [])
theorem t106182_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,6,0,8,4] [9] [] t106182 = true := by
  decide +kernel
def t106181 : CertTree := (.conflictDup 5 7 8 10)
theorem t106181_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,6,8,9,4] [] [] t106181 = true := by
  decide +kernel
def t106180 : CertTree := (.advance 3 5 t145415)
theorem t106180_ok : checkTreeNode 11 72 10 [3,2,0,1,9,7,6,8,0,4] [] [] t106180 = true := by
  dsimp only [t106180, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145415_ok]
  decide +kernel
def t106179 : CertTree := (.conflictDup 0 3 6 8)
theorem t106179_ok : checkTreeNode 11 72 10 [3,2,9,1,0,7,6,8,0,4] [] [] t106179 = true := by
  decide +kernel
def t106178 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t106178_ok : checkTreeNode 11 72 10 [3,2,0,1,0,7,6,8,0,4] [9] [] t106178 = true := by
  decide +kernel
def t106177 : CertTree := (.branch false t145411 [(2,t145412),(7,t145413),(8,t145414)])
theorem t106177_ok : checkTreeNode 11 72 10 [3,2,0,1,8,7,6,0,0,4] [] [] t106177 = true := by
  dsimp only [t106177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145411_ok,t145412_ok,t145413_ok,t145414_ok]
  decide +kernel
def t106176 : CertTree := (.branch false t145407 [(2,t145408),(5,t145409),(7,t145410)])
theorem t106176_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,6,0,9,4] [] [] t106176 = true := by
  dsimp only [t106176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145407_ok,t145408_ok,t145409_ok,t145410_ok]
  decide +kernel
def t106175 : CertTree := (.branch false t145403 [(2,t145404),(5,t145405),(8,t145406)])
theorem t106175_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,6,9,0,4] [] [] t106175 = true := by
  dsimp only [t106175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145403_ok,t145404_ok,t145405_ok,t145406_ok]
  decide +kernel
def t106174 : CertTree := (.branch false t145399 [(2,t145400),(7,t145401),(8,t145402)])
theorem t106174_ok : checkTreeNode 11 72 10 [3,2,0,1,7,9,6,0,0,4] [] [] t106174 = true := by
  dsimp only [t106174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t145399_ok,t145400_ok,t145401_ok,t145402_ok]
  decide +kernel
def t106173 : CertTree := (.dual 30 [(1,p 0x1554a41ca9062873103186),(2,p 0xaaa520e4473143188),(2,p 0x1529081e318a),(1,p 0xa4a4318c)] [])
theorem t106173_ok : checkTreeNode 11 72 10 [3,2,9,1,7,0,6,0,0,4] [] [] t106173 = true := by
  decide +kernel
def t106172 : CertTree := (.dual 30 [(1,p 0xaaa520e548314398834518828c2),(2,p 0xaaa520e44731431882c418820c2),(2,p 0x1529081e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t106172_ok : checkTreeNode 11 72 10 [3,2,0,1,7,0,6,0,0,4] [9] [] t106172 = true := by
  decide +kernel
def t66984 : CertTree := (.branch false t106232 [(2,t106233),(4,t106234),(5,t106235)])
theorem t66984_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,8,6,7,4] [] [] t66984 = true := by
  dsimp only [t66984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106232_ok,t106233_ok,t106234_ok,t106235_ok]
  decide +kernel
def t66983 : CertTree := (.branch false t106228 [(2,t106229),(4,t106230),(6,t106231)])
theorem t66983_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,0,6,7,4] [] [] t66983 = true := by
  dsimp only [t66983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106228_ok,t106229_ok,t106230_ok,t106231_ok]
  decide +kernel
def t66982 : CertTree := (.advance 3 5 t106227)
theorem t66982_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,0,6,7,4] [] [] t66982 = true := by
  dsimp only [t66982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106227_ok]
  decide +kernel
def t66981 : CertTree := (.conflictDup 1 4 8 10)
theorem t66981_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,0,6,7,4] [] [] t66981 = true := by
  decide +kernel
def t66980 : CertTree := (.dual 30 [(1,p 0x2aaa2394834518828c2),(2,p 0x2a89e31482c418820c2),(2,p 0x1e79a29481c318818c2),(1,p 0x79a294a)] [])
theorem t66980_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,0,6,7,4] [8] [] t66980 = true := by
  decide +kernel
def t66979 : CertTree := (.branch false t106223 [(2,t106224),(4,t106225),(5,t106226)])
theorem t66979_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,7,6,8,4] [] [] t66979 = true := by
  dsimp only [t66979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106223_ok,t106224_ok,t106225_ok,t106226_ok]
  decide +kernel
def t66978 : CertTree := (.branch false t106219 [(2,t106220),(4,t106221),(8,t106222)])
theorem t66978_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,7,6,0,4] [] [] t66978 = true := by
  dsimp only [t66978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106219_ok,t106220_ok,t106221_ok,t106222_ok]
  decide +kernel
def t66977 : CertTree := (.advance 3 5 t106218)
theorem t66977_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,7,6,0,4] [] [] t66977 = true := by
  dsimp only [t66977, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106218_ok]
  decide +kernel
def t66976 : CertTree := (.conflictDup 0 3 6 8)
theorem t66976_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,7,6,0,4] [] [] t66976 = true := by
  decide +kernel
def t66975 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66975_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,7,6,0,4] [8] [] t66975 = true := by
  decide +kernel
def t66974 : CertTree := (.branch false t106214 [(2,t106215),(4,t106216),(6,t106217)])
theorem t66974_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,6,8,4] [] [] t66974 = true := by
  dsimp only [t66974, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106214_ok,t106215_ok,t106216_ok,t106217_ok]
  decide +kernel
def t66973 : CertTree := (.branch false t106210 [(2,t106211),(4,t106212),(8,t106213)])
theorem t66973_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,8,6,0,4] [] [] t66973 = true := by
  dsimp only [t66973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106210_ok,t106211_ok,t106212_ok,t106213_ok]
  decide +kernel
def t66972 : CertTree := (.advance 3 5 t106209)
theorem t66972_ok : checkTreeNode 11 72 9 [3,2,0,1,8,7,0,6,0,4] [] [] t66972 = true := by
  dsimp only [t66972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106209_ok]
  decide +kernel
def t66971 : CertTree := (.dual 10000 [(833,p 0x2a525044839868c520528c2944),(1667,p 0xa94941120e61a2948)] [])
theorem t66971_ok : checkTreeNode 11 72 9 [3,2,8,1,0,7,0,6,0,4] [] [] t66971 = true := by
  decide +kernel
def t66970 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t66970_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,0,6,0,4] [8] [] t66970 = true := by
  decide +kernel
def t66969 : CertTree := (.branch false t106204 [(2,t106205),(5,t106206),(6,t106207),(8,t106208)])
theorem t66969_ok : checkTreeNode 11 72 9 [3,2,0,1,7,0,0,6,0,4] [] [] t66969 = true := by
  dsimp only [t66969, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106204_ok,t106205_ok,t106206_ok,t106207_ok,t106208_ok]
  decide +kernel
def t66968 : CertTree := (.branch false t106200 [(2,t106201),(4,t106202),(5,t106203)])
theorem t66968_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,6,8,7,4] [] [] t66968 = true := by
  dsimp only [t66968, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106200_ok,t106201_ok,t106202_ok,t106203_ok]
  decide +kernel
def t66967 : CertTree := (.branch false t106196 [(2,t106197),(4,t106198),(7,t106199)])
theorem t66967_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,6,0,7,4] [] [] t66967 = true := by
  dsimp only [t66967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106196_ok,t106197_ok,t106198_ok,t106199_ok]
  decide +kernel
def t66966 : CertTree := (.advance 3 5 t106195)
theorem t66966_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,6,0,7,4] [] [] t66966 = true := by
  dsimp only [t66966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106195_ok]
  decide +kernel
def t66965 : CertTree := (.conflictDup 1 4 8 10)
theorem t66965_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,6,0,7,4] [] [] t66965 = true := by
  decide +kernel
def t66964 : CertTree := (.dual 30 [(1,p 0x54a41caa2394834518828c2),(2,p 0x54a41c89e31482c418820c2),(2,p 0xa42079a29481c318818c2),(1,p 0x1a294a)] [])
theorem t66964_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,6,0,7,4] [8] [] t66964 = true := by
  decide +kernel
def t66963 : CertTree := (.branch false t106191 [(2,t106192),(4,t106193),(5,t106194)])
theorem t66963_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,6,7,8,4] [] [] t66963 = true := by
  dsimp only [t66963, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106191_ok,t106192_ok,t106193_ok,t106194_ok]
  decide +kernel
def t66962 : CertTree := (.branch false t106187 [(2,t106188),(4,t106189),(8,t106190)])
theorem t66962_ok : checkTreeNode 11 72 9 [3,2,0,1,0,8,6,7,0,4] [] [] t66962 = true := by
  dsimp only [t66962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106187_ok,t106188_ok,t106189_ok,t106190_ok]
  decide +kernel
def t66961 : CertTree := (.advance 3 5 t106186)
theorem t66961_ok : checkTreeNode 11 72 9 [3,2,0,1,8,0,6,7,0,4] [] [] t66961 = true := by
  dsimp only [t66961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106186_ok]
  decide +kernel
def t66960 : CertTree := (.conflictDup 0 3 6 8)
theorem t66960_ok : checkTreeNode 11 72 9 [3,2,8,1,0,0,6,7,0,4] [] [] t66960 = true := by
  decide +kernel
def t66959 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t66959_ok : checkTreeNode 11 72 9 [3,2,0,1,0,0,6,7,0,4] [8] [] t66959 = true := by
  decide +kernel
def t66958 : CertTree := (.branch false t106182 [(2,t106183),(4,t106184),(7,t106185)])
theorem t66958_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,6,0,8,4] [] [] t66958 = true := by
  dsimp only [t66958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106182_ok,t106183_ok,t106184_ok,t106185_ok]
  decide +kernel
def t66957 : CertTree := (.branch false t106178 [(2,t106179),(4,t106180),(8,t106181)])
theorem t66957_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,6,8,0,4] [] [] t66957 = true := by
  dsimp only [t66957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106178_ok,t106179_ok,t106180_ok,t106181_ok]
  decide +kernel
def t66956 : CertTree := (.advance 3 5 t106177)
theorem t66956_ok : checkTreeNode 11 72 9 [3,2,0,1,8,7,6,0,0,4] [] [] t66956 = true := by
  dsimp only [t66956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106177_ok]
  decide +kernel
def t66955 : CertTree := (.conflictDup 0 3 5 7)
theorem t66955_ok : checkTreeNode 11 72 9 [3,2,8,1,0,7,6,0,0,4] [] [] t66955 = true := by
  decide +kernel
def t66954 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t66954_ok : checkTreeNode 11 72 9 [3,2,0,1,0,7,6,0,0,4] [8] [] t66954 = true := by
  decide +kernel
def t66953 : CertTree := (.branch false t106172 [(2,t106173),(5,t106174),(7,t106175),(8,t106176)])
theorem t66953_ok : checkTreeNode 11 72 9 [3,2,0,1,7,0,6,0,0,4] [] [] t66953 = true := by
  dsimp only [t66953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t106172_ok,t106173_ok,t106174_ok,t106175_ok,t106176_ok]
  decide +kernel
def t35518 : CertTree := (.branch false t66980 [(2,t66981),(4,t66982),(5,t66983),(6,t66984)])
theorem t35518_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,6,7,4] [] [] t35518 = true := by
  dsimp only [t35518, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66980_ok,t66981_ok,t66982_ok,t66983_ok,t66984_ok]
  decide +kernel
def t35517 : CertTree := (.branch false t66975 [(2,t66976),(4,t66977),(5,t66978),(8,t66979)])
theorem t35517_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,7,6,0,4] [] [] t35517 = true := by
  dsimp only [t35517, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66975_ok,t66976_ok,t66977_ok,t66978_ok,t66979_ok]
  decide +kernel
def t35516 : CertTree := (.branch false t66970 [(2,t66971),(4,t66972),(6,t66973),(8,t66974)])
theorem t35516_ok : checkTreeNode 11 72 8 [3,2,0,1,0,7,0,6,0,4] [] [] t35516 = true := by
  dsimp only [t35516, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66970_ok,t66971_ok,t66972_ok,t66973_ok,t66974_ok]
  decide +kernel
def t35515 : CertTree := (.advance 3 5 t66969)
theorem t35515_ok : checkTreeNode 11 72 8 [3,2,0,1,7,0,0,6,0,4] [] [] t35515 = true := by
  dsimp only [t35515, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66969_ok]
  decide +kernel
def t35514 : CertTree := (.dual 30 [(1,p 0xa9494155511ca40c51852882942),(2,p 0x2a52505513c62902946),(2,p 0x1529281e79a2948),(1,p 0xa4a479a294a)] [])
theorem t35514_ok : checkTreeNode 11 72 8 [3,2,7,1,0,0,0,6,0,4] [] [] t35514 = true := by
  decide +kernel
def t35513 : CertTree := (.dual 30 [(1,p 0x1529282aaa2394834518828c2),(2,p 0x1529282a89e31482c418820c2),(2,p 0x1529281e79a29481c318818c2),(1,p 0xa4a479a294a)] [])
theorem t35513_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,0,6,0,4] [7] [] t35513 = true := by
  decide +kernel
def t35512 : CertTree := (.branch false t66964 [(2,t66965),(4,t66966),(5,t66967),(7,t66968)])
theorem t35512_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,6,0,7,4] [] [] t35512 = true := by
  dsimp only [t35512, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66964_ok,t66965_ok,t66966_ok,t66967_ok,t66968_ok]
  decide +kernel
def t35511 : CertTree := (.branch false t66959 [(2,t66960),(4,t66961),(5,t66962),(8,t66963)])
theorem t35511_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,6,7,0,4] [] [] t35511 = true := by
  dsimp only [t35511, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66959_ok,t66960_ok,t66961_ok,t66962_ok,t66963_ok]
  decide +kernel
def t35510 : CertTree := (.branch false t66954 [(2,t66955),(4,t66956),(7,t66957),(8,t66958)])
theorem t35510_ok : checkTreeNode 11 72 8 [3,2,0,1,0,7,6,0,0,4] [] [] t35510 = true := by
  dsimp only [t35510, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66954_ok,t66955_ok,t66956_ok,t66957_ok,t66958_ok]
  decide +kernel
def t35509 : CertTree := (.advance 3 5 t66953)
theorem t35509_ok : checkTreeNode 11 72 8 [3,2,0,1,7,0,6,0,0,4] [] [] t35509 = true := by
  dsimp only [t35509, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t66953_ok]
  decide +kernel
def t35508 : CertTree := (.dual 8 [(1,p 0x1554841c79a2948),(1,p 0x1544841c79a2948),(1,p 0x1544841c7962948)] [])
theorem t35508_ok : checkTreeNode 11 72 8 [3,2,7,1,0,0,6,0,0,4] [] [] t35508 = true := by
  decide +kernel
def t35507 : CertTree := (.dual 30 [(1,p 0x1554a41caa2394834518828c2),(2,p 0x1554a41c89e31482c418820c2),(2,p 0x54a42079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t35507_ok : checkTreeNode 11 72 8 [3,2,0,1,0,0,6,0,0,4] [7] [] t35507 = true := by
  decide +kernel
def t15981 : CertTree := (.branch false t35513 [(2,t35514),(4,t35515),(5,t35516),(6,t35517),(8,t35518)])
theorem t15981_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,0,6,0,4] [] [] t15981 = true := by
  dsimp only [t15981, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35513_ok,t35514_ok,t35515_ok,t35516_ok,t35517_ok,t35518_ok]
  decide +kernel
def t15980 : CertTree := (.branch false t35507 [(2,t35508),(4,t35509),(5,t35510),(7,t35511),(8,t35512)])
theorem t15980_ok : checkTreeNode 11 72 7 [3,2,0,1,0,0,6,0,0,4] [] [] t15980 = true := by
  dsimp only [t15980, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t35507_ok,t35508_ok,t35509_ok,t35510_ok,t35511_ok,t35512_ok]
  decide +kernel
end Pure11L72
