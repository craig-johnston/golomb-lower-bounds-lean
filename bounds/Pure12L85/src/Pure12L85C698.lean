import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t211248 : CertTree := (.conflictDup 1 4 7 10)
theorem t211248_ok : checkTreeNode 12 85 20 [3,1,19,6,7,8,10,12,5,9,2] [] [] t211248 = true := by
  decide +kernel
def t211247 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211247_ok : checkTreeNode 12 85 20 [3,1,0,6,7,8,10,12,5,9,2] [19] [] t211247 = true := by
  decide +kernel
def t211208 : CertTree := (.branch false t211247 [(2,t211248)])
theorem t211208_ok : checkTreeNode 12 85 19 [3,1,0,6,7,8,10,12,5,9,2] [] [] t211208 = true := by
  dsimp only [t211208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211247_ok,t211248_ok]
  decide +kernel
def t211108 : CertTree := (.conflictDup 1 4 7 10)
theorem t211108_ok : checkTreeNode 12 85 18 [3,1,17,6,7,12,8,10,5,9,2] [] [] t211108 = true := by
  decide +kernel
def t211107 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t211107_ok : checkTreeNode 12 85 18 [3,1,0,6,7,12,8,10,5,9,2] [17] [] t211107 = true := by
  decide +kernel
def t211106 : CertTree := (.advance 5 7 t211208)
theorem t211106_ok : checkTreeNode 12 85 18 [3,1,0,6,7,8,10,12,5,9,2] [] [] t211106 = true := by
  dsimp only [t211106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211208_ok]
  decide +kernel
def t210843 : CertTree := (.conflictDup 2 4 7 10)
theorem t210843_ok : checkTreeNode 12 85 17 [3,1,16,6,11,8,13,10,5,7,2] [] [] t210843 = true := by
  decide +kernel
def t210842 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t210842_ok : checkTreeNode 12 85 17 [3,1,0,6,11,8,13,10,5,7,2] [16] [] t210842 = true := by
  decide +kernel
def t210841 : CertTree := (.branch false t211107 [(2,t211108)])
theorem t210841_ok : checkTreeNode 12 85 17 [3,1,0,6,7,12,8,10,5,9,2] [] [] t210841 = true := by
  dsimp only [t210841, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211107_ok,t211108_ok]
  decide +kernel
def t210840 : CertTree := (.advance 7 9 t211106)
theorem t210840_ok : checkTreeNode 12 85 17 [3,1,0,6,7,8,10,12,5,9,2] [] [] t210840 = true := by
  dsimp only [t210840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t211106_ok]
  decide +kernel
def t210042 : CertTree := (.branch false t210842 [(2,t210843)])
theorem t210042_ok : checkTreeNode 12 85 16 [3,1,0,6,11,8,13,10,5,7,2] [] [] t210042 = true := by
  dsimp only [t210042, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210842_ok,t210843_ok]
  decide +kernel
def t210041 : CertTree := (.advance 8 11 t210841)
theorem t210041_ok : checkTreeNode 12 85 16 [3,1,0,6,7,12,8,10,5,9,2] [] [] t210041 = true := by
  dsimp only [t210041, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210841_ok]
  decide +kernel
def t210040 : CertTree := (.advance 8 11 t210840)
theorem t210040_ok : checkTreeNode 12 85 16 [3,1,0,6,7,8,10,12,5,9,2] [] [] t210040 = true := by
  dsimp only [t210040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210840_ok]
  decide +kernel
def t207431 : CertTree := (.advance 7 9 t210042)
theorem t207431_ok : checkTreeNode 12 85 15 [3,1,0,6,11,8,13,10,5,7,2] [] [] t207431 = true := by
  dsimp only [t207431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210042_ok]
  decide +kernel
def t207430 : CertTree := (.advance 7 9 t210041)
theorem t207430_ok : checkTreeNode 12 85 15 [3,1,0,6,7,12,8,10,5,9,2] [] [] t207430 = true := by
  dsimp only [t207430, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210041_ok]
  decide +kernel
def t207429 : CertTree := (.advance 4 6 t210040)
theorem t207429_ok : checkTreeNode 12 85 15 [3,1,0,6,7,8,10,12,5,9,2] [] [] t207429 = true := by
  dsimp only [t207429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210040_ok]
  decide +kernel
def t200226 : CertTree := (.conflictDup 4 6 7 10)
theorem t200226_ok : checkTreeNode 12 85 14 [3,1,0,6,13,10,8,11,5,7,2] [] [] t200226 = true := by
  decide +kernel
def t200225 : CertTree := (.conflictDup 1 3 8 11)
theorem t200225_ok : checkTreeNode 12 85 14 [3,1,13,6,0,10,8,11,5,7,2] [] [] t200225 = true := by
  decide +kernel
def t200224 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200224_ok : checkTreeNode 12 85 14 [3,1,0,6,0,10,8,11,5,7,2] [13] [] t200224 = true := by
  decide +kernel
def t200223 : CertTree := (.conflictDup 3 6 7 11)
theorem t200223_ok : checkTreeNode 12 85 14 [3,1,0,6,11,10,8,13,5,7,2] [] [] t200223 = true := by
  decide +kernel
def t200222 : CertTree := (.conflictDup 1 3 8 11)
theorem t200222_ok : checkTreeNode 12 85 14 [3,1,13,6,11,10,8,0,5,7,2] [] [] t200222 = true := by
  decide +kernel
def t200221 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200221_ok : checkTreeNode 12 85 14 [3,1,0,6,11,10,8,0,5,7,2] [13] [] t200221 = true := by
  decide +kernel
def t200220 : CertTree := (.conflictDup 3 6 7 11)
theorem t200220_ok : checkTreeNode 12 85 14 [3,1,0,6,10,11,8,13,5,7,2] [] [] t200220 = true := by
  decide +kernel
def t200219 : CertTree := (.conflictDup 1 3 8 11)
theorem t200219_ok : checkTreeNode 12 85 14 [3,1,13,6,10,11,8,0,5,7,2] [] [] t200219 = true := by
  decide +kernel
def t200218 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200218_ok : checkTreeNode 12 85 14 [3,1,0,6,10,11,8,0,5,7,2] [13] [] t200218 = true := by
  decide +kernel
def t200217 : CertTree := (.advance 8 11 t207431)
theorem t200217_ok : checkTreeNode 12 85 14 [3,1,0,6,11,8,13,10,5,7,2] [] [] t200217 = true := by
  dsimp only [t200217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207431_ok]
  decide +kernel
def t200216 : CertTree := (.conflictDup 1 3 8 11)
theorem t200216_ok : checkTreeNode 12 85 14 [3,1,13,6,11,8,0,10,5,7,2] [] [] t200216 = true := by
  decide +kernel
def t200215 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t200215_ok : checkTreeNode 12 85 14 [3,1,0,6,11,8,0,10,5,7,2] [13] [] t200215 = true := by
  decide +kernel
def t200214 : CertTree := (.conflictDup 4 6 6 8)
theorem t200214_ok : checkTreeNode 12 85 14 [3,1,0,6,13,8,10,11,5,7,2] [] [] t200214 = true := by
  decide +kernel
def t200213 : CertTree := (.conflictDup 1 3 8 11)
theorem t200213_ok : checkTreeNode 12 85 14 [3,1,13,6,0,8,10,11,5,7,2] [] [] t200213 = true := by
  decide +kernel
def t200212 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t200212_ok : checkTreeNode 12 85 14 [3,1,0,6,0,8,10,11,5,7,2] [13] [] t200212 = true := by
  decide +kernel
def t200211 : CertTree := (.conflictDup 3 6 7 10)
theorem t200211_ok : checkTreeNode 12 85 14 [3,1,0,6,11,8,10,13,5,7,2] [] [] t200211 = true := by
  decide +kernel
def t200210 : CertTree := (.conflictDup 1 3 8 11)
theorem t200210_ok : checkTreeNode 12 85 14 [3,1,13,6,11,8,10,0,5,7,2] [] [] t200210 = true := by
  decide +kernel
def t200209 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200209_ok : checkTreeNode 12 85 14 [3,1,0,6,11,8,10,0,5,7,2] [13] [] t200209 = true := by
  decide +kernel
def t200208 : CertTree := (.conflictDup 4 6 7 9)
theorem t200208_ok : checkTreeNode 12 85 14 [3,1,0,6,10,8,11,13,5,7,2] [] [] t200208 = true := by
  decide +kernel
def t200207 : CertTree := (.conflictDup 1 3 8 11)
theorem t200207_ok : checkTreeNode 12 85 14 [3,1,13,6,10,8,11,0,5,7,2] [] [] t200207 = true := by
  decide +kernel
def t200206 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t200206_ok : checkTreeNode 12 85 14 [3,1,0,6,10,8,11,0,5,7,2] [13] [] t200206 = true := by
  decide +kernel
def t200205 : CertTree := (.advance 8 10 t207430)
theorem t200205_ok : checkTreeNode 12 85 14 [3,1,0,6,7,12,8,10,5,9,2] [] [] t200205 = true := by
  dsimp only [t200205, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207430_ok]
  decide +kernel
def t200204 : CertTree := (.advance 8 10 t207429)
theorem t200204_ok : checkTreeNode 12 85 14 [3,1,0,6,7,8,10,12,5,9,2] [] [] t200204 = true := by
  dsimp only [t200204, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207429_ok]
  decide +kernel
def t183309 : CertTree := (.branch false t200224 [(2,t200225),(4,t200226)])
theorem t183309_ok : checkTreeNode 12 85 13 [3,1,0,6,0,10,8,11,5,7,2] [] [] t183309 = true := by
  dsimp only [t183309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200224_ok,t200225_ok,t200226_ok]
  decide +kernel
def t183308 : CertTree := (.branch false t200221 [(2,t200222),(7,t200223)])
theorem t183308_ok : checkTreeNode 12 85 13 [3,1,0,6,11,10,8,0,5,7,2] [] [] t183308 = true := by
  dsimp only [t183308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200221_ok,t200222_ok,t200223_ok]
  decide +kernel
def t183307 : CertTree := (.branch false t200218 [(2,t200219),(7,t200220)])
theorem t183307_ok : checkTreeNode 12 85 13 [3,1,0,6,10,11,8,0,5,7,2] [] [] t183307 = true := by
  dsimp only [t183307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200218_ok,t200219_ok,t200220_ok]
  decide +kernel
def t183306 : CertTree := (.branch false t200215 [(2,t200216),(6,t200217)])
theorem t183306_ok : checkTreeNode 12 85 13 [3,1,0,6,11,8,0,10,5,7,2] [] [] t183306 = true := by
  dsimp only [t183306, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200215_ok,t200216_ok,t200217_ok]
  decide +kernel
def t183305 : CertTree := (.branch false t200212 [(2,t200213),(4,t200214)])
theorem t183305_ok : checkTreeNode 12 85 13 [3,1,0,6,0,8,10,11,5,7,2] [] [] t183305 = true := by
  dsimp only [t183305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200212_ok,t200213_ok,t200214_ok]
  decide +kernel
def t183304 : CertTree := (.branch false t200209 [(2,t200210),(7,t200211)])
theorem t183304_ok : checkTreeNode 12 85 13 [3,1,0,6,11,8,10,0,5,7,2] [] [] t183304 = true := by
  dsimp only [t183304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200209_ok,t200210_ok,t200211_ok]
  decide +kernel
def t183303 : CertTree := (.branch false t200206 [(2,t200207),(7,t200208)])
theorem t183303_ok : checkTreeNode 12 85 13 [3,1,0,6,10,8,11,0,5,7,2] [] [] t183303 = true := by
  dsimp only [t183303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200206_ok,t200207_ok,t200208_ok]
  decide +kernel
def t183302 : CertTree := (.conflictDup 4 7 7 11)
theorem t183302_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,7,12,5,8,2] [] [] t183302 = true := by
  decide +kernel
def t183301 : CertTree := (.conflictDup 1 3 8 10)
theorem t183301_ok : checkTreeNode 12 85 13 [3,1,12,6,11,9,7,0,5,8,2] [] [] t183301 = true := by
  decide +kernel
def t183300 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183300_ok : checkTreeNode 12 85 13 [3,1,0,6,11,9,7,0,5,8,2] [12] [] t183300 = true := by
  decide +kernel
def t183299 : CertTree := (.conflictDup 3 6 6 9)
theorem t183299_ok : checkTreeNode 12 85 13 [3,1,0,6,12,7,11,9,5,8,2] [] [] t183299 = true := by
  decide +kernel
def t183298 : CertTree := (.conflictDup 1 3 8 10)
theorem t183298_ok : checkTreeNode 12 85 13 [3,1,12,6,0,7,11,9,5,8,2] [] [] t183298 = true := by
  decide +kernel
def t183297 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t183297_ok : checkTreeNode 12 85 13 [3,1,0,6,0,7,11,9,5,8,2] [12] [] t183297 = true := by
  decide +kernel
def t183296 : CertTree := (.conflictDup 4 7 7 11)
theorem t183296_ok : checkTreeNode 12 85 13 [3,1,0,6,11,7,9,12,5,8,2] [] [] t183296 = true := by
  decide +kernel
def t183295 : CertTree := (.conflictDup 1 3 8 10)
theorem t183295_ok : checkTreeNode 12 85 13 [3,1,12,6,11,7,9,0,5,8,2] [] [] t183295 = true := by
  decide +kernel
def t183294 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183294_ok : checkTreeNode 12 85 13 [3,1,0,6,11,7,9,0,5,8,2] [12] [] t183294 = true := by
  decide +kernel
def t183293 : CertTree := (.advance 3 5 t200205)
theorem t183293_ok : checkTreeNode 12 85 13 [3,1,0,6,7,12,8,10,5,9,2] [] [] t183293 = true := by
  dsimp only [t183293, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200205_ok]
  decide +kernel
def t183292 : CertTree := (.conflictDup 0 3 8 11)
theorem t183292_ok : checkTreeNode 12 85 13 [3,1,12,6,7,0,8,10,5,9,2] [] [] t183292 = true := by
  decide +kernel
def t183291 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t183291_ok : checkTreeNode 12 85 13 [3,1,0,6,7,0,8,10,5,9,2] [12] [] t183291 = true := by
  decide +kernel
def t183290 : CertTree := (.conflictDup 4 6 7 9)
theorem t183290_ok : checkTreeNode 12 85 13 [3,1,0,6,7,10,8,12,5,9,2] [] [] t183290 = true := by
  decide +kernel
def t183289 : CertTree := (.conflictDup 0 3 8 11)
theorem t183289_ok : checkTreeNode 12 85 13 [3,1,12,6,7,10,8,0,5,9,2] [] [] t183289 = true := by
  decide +kernel
def t183288 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183288_ok : checkTreeNode 12 85 13 [3,1,0,6,7,10,8,0,5,9,2] [12] [] t183288 = true := by
  decide +kernel
def t183287 : CertTree := (.advance 3 5 t200204)
theorem t183287_ok : checkTreeNode 12 85 13 [3,1,0,6,7,8,10,12,5,9,2] [] [] t183287 = true := by
  dsimp only [t183287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t200204_ok]
  decide +kernel
def t183286 : CertTree := (.conflictDup 0 3 8 11)
theorem t183286_ok : checkTreeNode 12 85 13 [3,1,12,6,7,8,10,0,5,9,2] [] [] t183286 = true := by
  decide +kernel
def t183285 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t183285_ok : checkTreeNode 12 85 13 [3,1,0,6,7,8,10,0,5,9,2] [12] [] t183285 = true := by
  decide +kernel
def t153331 : CertTree := (.advance 8 10 t183309)
theorem t153331_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,11,5,7,2] [] [] t153331 = true := by
  dsimp only [t153331, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183309_ok]
  decide +kernel
def t153330 : CertTree := (.advance 8 10 t183308)
theorem t153330_ok : checkTreeNode 12 85 12 [3,1,0,6,11,10,8,0,5,7,2] [] [] t153330 = true := by
  dsimp only [t153330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183308_ok]
  decide +kernel
def t153329 : CertTree := (.conflictDup 1 3 8 10)
theorem t153329_ok : checkTreeNode 12 85 12 [3,1,11,6,0,10,8,0,5,7,2] [] [] t153329 = true := by
  decide +kernel
def t153328 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153328_ok : checkTreeNode 12 85 12 [3,1,0,6,0,10,8,0,5,7,2] [11] [] t153328 = true := by
  decide +kernel
def t153327 : CertTree := (.conflictDup 3 5 7 9)
theorem t153327_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,8,11,5,7,2] [] [] t153327 = true := by
  decide +kernel
def t153326 : CertTree := (.advance 8 10 t183307)
theorem t153326_ok : checkTreeNode 12 85 12 [3,1,0,6,10,11,8,0,5,7,2] [] [] t153326 = true := by
  dsimp only [t153326, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183307_ok]
  decide +kernel
def t153325 : CertTree := (.conflictDup 1 3 8 10)
theorem t153325_ok : checkTreeNode 12 85 12 [3,1,11,6,10,0,8,0,5,7,2] [] [] t153325 = true := by
  decide +kernel
def t153324 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t153324_ok : checkTreeNode 12 85 12 [3,1,0,6,10,0,8,0,5,7,2] [11] [] t153324 = true := by
  decide +kernel
def t153323 : CertTree := (.dual 10002 [(1667,p 0x1a314824418820c2),(3333,p 0x294a)] [])
theorem t153323_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,11,10,5,7,2] [] [] t153323 = true := by
  decide +kernel
def t153322 : CertTree := (.advance 8 10 t183306)
theorem t153322_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,0,10,5,7,2] [] [] t153322 = true := by
  dsimp only [t153322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183306_ok]
  decide +kernel
def t153321 : CertTree := (.conflictDup 1 3 8 10)
theorem t153321_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,0,10,5,7,2] [] [] t153321 = true := by
  decide +kernel
def t153320 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153320_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,0,10,5,7,2] [11] [] t153320 = true := by
  decide +kernel
def t153319 : CertTree := (.advance 8 10 t183305)
theorem t153319_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,11,5,7,2] [] [] t153319 = true := by
  dsimp only [t153319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183305_ok]
  decide +kernel
def t153318 : CertTree := (.advance 8 10 t183304)
theorem t153318_ok : checkTreeNode 12 85 12 [3,1,0,6,11,8,10,0,5,7,2] [] [] t153318 = true := by
  dsimp only [t153318, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183304_ok]
  decide +kernel
def t153317 : CertTree := (.conflictDup 1 3 8 10)
theorem t153317_ok : checkTreeNode 12 85 12 [3,1,11,6,0,8,10,0,5,7,2] [] [] t153317 = true := by
  decide +kernel
def t153316 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153316_ok : checkTreeNode 12 85 12 [3,1,0,6,0,8,10,0,5,7,2] [11] [] t153316 = true := by
  decide +kernel
def t153315 : CertTree := (.conflictDup 3 5 7 9)
theorem t153315_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,0,11,5,7,2] [] [] t153315 = true := by
  decide +kernel
def t153314 : CertTree := (.advance 8 10 t183303)
theorem t153314_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,11,0,5,7,2] [] [] t153314 = true := by
  dsimp only [t153314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183303_ok]
  decide +kernel
def t153313 : CertTree := (.conflictDup 1 3 8 10)
theorem t153313_ok : checkTreeNode 12 85 12 [3,1,11,6,10,8,0,0,5,7,2] [] [] t153313 = true := by
  decide +kernel
def t153312 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t153312_ok : checkTreeNode 12 85 12 [3,1,0,6,10,8,0,0,5,7,2] [11] [] t153312 = true := by
  decide +kernel
def t153311 : CertTree := (.conflictDup 5 7 7 9)
theorem t153311_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,7,11,5,8,2] [] [] t153311 = true := by
  decide +kernel
def t153310 : CertTree := (.branch false t183300 [(2,t183301),(7,t183302)])
theorem t153310_ok : checkTreeNode 12 85 12 [3,1,0,6,11,9,7,0,5,8,2] [] [] t153310 = true := by
  dsimp only [t153310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183300_ok,t183301_ok,t183302_ok]
  decide +kernel
def t153309 : CertTree := (.conflictDup 0 3 8 11)
theorem t153309_ok : checkTreeNode 12 85 12 [3,1,11,6,0,9,7,0,5,8,2] [] [] t153309 = true := by
  decide +kernel
def t153308 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153308_ok : checkTreeNode 12 85 12 [3,1,0,6,0,9,7,0,5,8,2] [11] [] t153308 = true := by
  decide +kernel
def t153307 : CertTree := (.branch false t183297 [(2,t183298),(4,t183299)])
theorem t153307_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,11,9,5,8,2] [] [] t153307 = true := by
  dsimp only [t153307, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183297_ok,t183298_ok,t183299_ok]
  decide +kernel
def t153306 : CertTree := (.conflictDup 3 6 7 11)
theorem t153306_ok : checkTreeNode 12 85 12 [3,1,0,6,11,7,0,9,5,8,2] [] [] t153306 = true := by
  decide +kernel
def t153305 : CertTree := (.conflictDup 0 3 8 11)
theorem t153305_ok : checkTreeNode 12 85 12 [3,1,11,6,0,7,0,9,5,8,2] [] [] t153305 = true := by
  decide +kernel
def t153304 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t153304_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,0,9,5,8,2] [11] [] t153304 = true := by
  decide +kernel
def t153303 : CertTree := (.conflictDup 5 7 7 9)
theorem t153303_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,9,11,5,8,2] [] [] t153303 = true := by
  decide +kernel
def t153302 : CertTree := (.branch false t183294 [(2,t183295),(7,t183296)])
theorem t153302_ok : checkTreeNode 12 85 12 [3,1,0,6,11,7,9,0,5,8,2] [] [] t153302 = true := by
  dsimp only [t153302, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183294_ok,t183295_ok,t183296_ok]
  decide +kernel
def t153301 : CertTree := (.conflictDup 0 3 8 11)
theorem t153301_ok : checkTreeNode 12 85 12 [3,1,11,6,0,7,9,0,5,8,2] [] [] t153301 = true := by
  decide +kernel
def t153300 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t153300_ok : checkTreeNode 12 85 12 [3,1,0,6,0,7,9,0,5,8,2] [11] [] t153300 = true := by
  decide +kernel
def t153299 : CertTree := (.branch false t183291 [(2,t183292),(5,t183293)])
theorem t153299_ok : checkTreeNode 12 85 12 [3,1,0,6,7,0,8,10,5,9,2] [] [] t153299 = true := by
  dsimp only [t153299, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183291_ok,t183292_ok,t183293_ok]
  decide +kernel
def t153298 : CertTree := (.branch false t183288 [(2,t183289),(7,t183290)])
theorem t153298_ok : checkTreeNode 12 85 12 [3,1,0,6,7,10,8,0,5,9,2] [] [] t153298 = true := by
  dsimp only [t153298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183288_ok,t183289_ok,t183290_ok]
  decide +kernel
def t153297 : CertTree := (.branch false t183285 [(2,t183286),(7,t183287)])
theorem t153297_ok : checkTreeNode 12 85 12 [3,1,0,6,7,8,10,0,5,9,2] [] [] t153297 = true := by
  dsimp only [t153297, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t183285_ok,t183286_ok,t183287_ok]
  decide +kernel
def t113686 : CertTree := (.dual 6 [(1,p 0x89e314824418820c2)] [])
theorem t113686_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,10,5,7,2] [] [] t113686 = true := by
  decide +kernel
def t113685 : CertTree := (.branch false t153328 [(2,t153329),(4,t153330),(7,t153331)])
theorem t113685_ok : checkTreeNode 12 85 11 [3,1,0,6,0,10,8,0,5,7,2] [] [] t113685 = true := by
  dsimp only [t113685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153328_ok,t153329_ok,t153330_ok,t153331_ok]
  decide +kernel
def t113684 : CertTree := (.branch false t153324 [(2,t153325),(5,t153326),(7,t153327)])
theorem t113684_ok : checkTreeNode 12 85 11 [3,1,0,6,10,0,8,0,5,7,2] [] [] t113684 = true := by
  dsimp only [t113684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153324_ok,t153325_ok,t153326_ok,t153327_ok]
  decide +kernel
def t113683 : CertTree := (.conflictDup 0 3 8 11)
theorem t113683_ok : checkTreeNode 12 85 11 [3,1,10,6,0,0,8,0,5,7,2] [] [] t113683 = true := by
  decide +kernel
def t113682 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t113682_ok : checkTreeNode 12 85 11 [3,1,0,6,0,0,8,0,5,7,2] [10] [] t113682 = true := by
  decide +kernel
def t113681 : CertTree := (.branch false t153320 [(2,t153321),(4,t153322),(6,t153323)])
theorem t113681_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,10,5,7,2] [] [] t113681 = true := by
  dsimp only [t113681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153320_ok,t153321_ok,t153322_ok,t153323_ok]
  decide +kernel
def t113680 : CertTree := (.branch false t153316 [(2,t153317),(4,t153318),(7,t153319)])
theorem t113680_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,10,0,5,7,2] [] [] t113680 = true := by
  dsimp only [t113680, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153316_ok,t153317_ok,t153318_ok,t153319_ok]
  decide +kernel
def t113679 : CertTree := (.branch false t153312 [(2,t153313),(6,t153314),(7,t153315)])
theorem t113679_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,0,0,5,7,2] [] [] t113679 = true := by
  dsimp only [t113679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153312_ok,t153313_ok,t153314_ok,t153315_ok]
  decide +kernel
def t113678 : CertTree := (.conflictDup 0 3 8 11)
theorem t113678_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,0,0,5,7,2] [] [] t113678 = true := by
  decide +kernel
def t113677 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t113677_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,0,5,7,2] [10] [] t113677 = true := by
  decide +kernel
def t113676 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t113676_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,10,7,5,9,2] [] [] t113676 = true := by
  decide +kernel
def t113675 : CertTree := (.conflictDup 3 5 8 11)
theorem t113675_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,0,7,5,9,2] [] [] t113675 = true := by
  decide +kernel
def t113674 : CertTree := (.conflictDup 1 3 9 11)
theorem t113674_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,0,7,5,9,2] [] [] t113674 = true := by
  decide +kernel
def t113673 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113673_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,0,7,5,9,2] [10] [] t113673 = true := by
  decide +kernel
def t113672 : CertTree := (.conflictDup 7 9 9 11)
theorem t113672_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,7,5,10,2] [] [] t113672 = true := by
  decide +kernel
def t113671 : CertTree := (.conflictDup 4 6 6 8)
theorem t113671_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,10,7,5,0,2] [] [] t113671 = true := by
  decide +kernel
def t113670 : CertTree := (.conflictDup 1 4 4 6)
theorem t113670_ok : checkTreeNode 12 85 11 [3,1,10,6,9,8,0,7,5,0,2] [] [] t113670 = true := by
  decide +kernel
def t113669 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113669_ok : checkTreeNode 12 85 11 [3,1,0,6,9,8,0,7,5,0,2] [10] [] t113669 = true := by
  decide +kernel
def t113668 : CertTree := (.conflictDup 7 9 9 11)
theorem t113668_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,7,5,10,2] [] [] t113668 = true := by
  decide +kernel
def t113667 : CertTree := (.conflictDup 4 6 6 8)
theorem t113667_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,10,7,5,0,2] [] [] t113667 = true := by
  decide +kernel
def t113666 : CertTree := (.conflictDup 1 4 4 6)
theorem t113666_ok : checkTreeNode 12 85 11 [3,1,10,6,8,9,0,7,5,0,2] [] [] t113666 = true := by
  decide +kernel
def t113665 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113665_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,0,7,5,0,2] [10] [] t113665 = true := by
  decide +kernel
def t113664 : CertTree := (.branch false t153308 [(2,t153309),(4,t153310),(7,t153311)])
theorem t113664_ok : checkTreeNode 12 85 11 [3,1,0,6,0,9,7,0,5,8,2] [] [] t113664 = true := by
  dsimp only [t113664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153308_ok,t153309_ok,t153310_ok,t153311_ok]
  decide +kernel
def t113663 : CertTree := (.conflictDup 5 7 7 9)
theorem t113663_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,7,10,5,9,2] [] [] t113663 = true := by
  decide +kernel
def t113662 : CertTree := (.conflictDup 3 5 8 11)
theorem t113662_ok : checkTreeNode 12 85 11 [3,1,0,6,10,8,7,0,5,9,2] [] [] t113662 = true := by
  decide +kernel
def t113661 : CertTree := (.conflictDup 1 3 9 11)
theorem t113661_ok : checkTreeNode 12 85 11 [3,1,10,6,0,8,7,0,5,9,2] [] [] t113661 = true := by
  decide +kernel
def t113660 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113660_ok : checkTreeNode 12 85 11 [3,1,0,6,0,8,7,0,5,9,2] [10] [] t113660 = true := by
  decide +kernel
def t113659 : CertTree := (.conflictDup 4 6 8 11)
theorem t113659_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,7,0,5,10,2] [] [] t113659 = true := by
  decide +kernel
def t113658 : CertTree := (.conflictDup 4 6 6 8)
theorem t113658_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,7,10,5,0,2] [] [] t113658 = true := by
  decide +kernel
def t113657 : CertTree := (.conflictDup 2 4 5 7)
theorem t113657_ok : checkTreeNode 12 85 11 [3,1,10,6,8,9,7,0,5,0,2] [] [] t113657 = true := by
  decide +kernel
def t113656 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113656_ok : checkTreeNode 12 85 11 [3,1,0,6,8,9,7,0,5,0,2] [10] [] t113656 = true := by
  decide +kernel
def t113655 : CertTree := (.branch false t153304 [(2,t153305),(4,t153306),(6,t153307)])
theorem t113655_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,0,9,5,8,2] [] [] t113655 = true := by
  dsimp only [t113655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153304_ok,t153305_ok,t153306_ok,t153307_ok]
  decide +kernel
def t113654 : CertTree := (.branch false t153300 [(2,t153301),(4,t153302),(7,t153303)])
theorem t113654_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,9,0,5,8,2] [] [] t113654 = true := by
  dsimp only [t113654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153300_ok,t153301_ok,t153302_ok,t153303_ok]
  decide +kernel
def t113653 : CertTree := (.dual 10002 [(833,p 0x1e314824418820c2),(834,p 0x1a314824418820c2),(2500,p 0x294a)] [])
theorem t113653_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,10,8,5,9,2] [] [] t113653 = true := by
  decide +kernel
def t113652 : CertTree := (.conflictDup 3 5 8 11)
theorem t113652_ok : checkTreeNode 12 85 11 [3,1,0,6,10,7,0,8,5,9,2] [] [] t113652 = true := by
  decide +kernel
def t113651 : CertTree := (.conflictDup 1 3 9 11)
theorem t113651_ok : checkTreeNode 12 85 11 [3,1,10,6,0,7,0,8,5,9,2] [] [] t113651 = true := by
  decide +kernel
def t113650 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t113650_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,0,8,5,9,2] [10] [] t113650 = true := by
  decide +kernel
def t113649 : CertTree := (.conflictDup 3 5 8 10)
theorem t113649_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,0,8,5,10,2] [] [] t113649 = true := by
  decide +kernel
def t113648 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113648_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,10,8,5,0,2] [] [] t113648 = true := by
  decide +kernel
def t113647 : CertTree := (.conflictDup 2 4 4 6)
theorem t113647_ok : checkTreeNode 12 85 11 [3,1,10,6,9,7,0,8,5,0,2] [] [] t113647 = true := by
  decide +kernel
def t113646 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113646_ok : checkTreeNode 12 85 11 [3,1,0,6,9,7,0,8,5,0,2] [10] [] t113646 = true := by
  decide +kernel
def t113645 : CertTree := (.conflictDup 5 7 7 9)
theorem t113645_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,8,10,5,9,2] [] [] t113645 = true := by
  decide +kernel
def t113644 : CertTree := (.conflictDup 3 5 8 11)
theorem t113644_ok : checkTreeNode 12 85 11 [3,1,0,6,10,7,8,0,5,9,2] [] [] t113644 = true := by
  decide +kernel
def t113643 : CertTree := (.conflictDup 1 3 9 11)
theorem t113643_ok : checkTreeNode 12 85 11 [3,1,10,6,0,7,8,0,5,9,2] [] [] t113643 = true := by
  decide +kernel
def t113642 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t113642_ok : checkTreeNode 12 85 11 [3,1,0,6,0,7,8,0,5,9,2] [10] [] t113642 = true := by
  decide +kernel
def t113641 : CertTree := (.conflictDup 4 6 8 10)
theorem t113641_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,9,0,5,10,2] [] [] t113641 = true := by
  decide +kernel
def t113640 : CertTree := (.conflictDup 4 6 7 9)
theorem t113640_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,9,10,5,0,2] [] [] t113640 = true := by
  decide +kernel
def t113639 : CertTree := (.conflictDup 2 4 5 7)
theorem t113639_ok : checkTreeNode 12 85 11 [3,1,10,6,8,7,9,0,5,0,2] [] [] t113639 = true := by
  decide +kernel
def t113638 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113638_ok : checkTreeNode 12 85 11 [3,1,0,6,8,7,9,0,5,0,2] [10] [] t113638 = true := by
  decide +kernel
def t113637 : CertTree := (.advance 9 11 t153299)
theorem t113637_ok : checkTreeNode 12 85 11 [3,1,0,6,7,0,8,10,5,9,2] [] [] t113637 = true := by
  dsimp only [t113637, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153299_ok]
  decide +kernel
def t113636 : CertTree := (.advance 9 11 t153298)
theorem t113636_ok : checkTreeNode 12 85 11 [3,1,0,6,7,10,8,0,5,9,2] [] [] t113636 = true := by
  dsimp only [t113636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153298_ok]
  decide +kernel
def t113635 : CertTree := (.conflictDup 1 3 9 11)
theorem t113635_ok : checkTreeNode 12 85 11 [3,1,10,6,7,0,8,0,5,9,2] [] [] t113635 = true := by
  decide +kernel
def t113634 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t113634_ok : checkTreeNode 12 85 11 [3,1,0,6,7,0,8,0,5,9,2] [10] [] t113634 = true := by
  decide +kernel
def t113633 : CertTree := (.conflictDup 5 7 8 11)
theorem t113633_ok : checkTreeNode 12 85 11 [3,1,0,6,7,9,8,0,5,10,2] [] [] t113633 = true := by
  decide +kernel
def t113632 : CertTree := (.dual 10000 [(625,p 0xb96a48b5205a8e2c518828c2),(625,p 0xb96a48b5205a8e2c418820c2)] [])
theorem t113632_ok : checkTreeNode 12 85 11 [3,1,0,6,7,9,8,10,5,0,2] [] [] t113632 = true := by
  decide +kernel
def t113631 : CertTree := (.conflictDup 1 4 5 7)
theorem t113631_ok : checkTreeNode 12 85 11 [3,1,10,6,7,9,8,0,5,0,2] [] [] t113631 = true := by
  decide +kernel
def t113630 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113630_ok : checkTreeNode 12 85 11 [3,1,0,6,7,9,8,0,5,0,2] [10] [] t113630 = true := by
  decide +kernel
def t113629 : CertTree := (.conflictDup 4 6 7 9)
theorem t113629_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,0,10,5,9,2] [] [] t113629 = true := by
  decide +kernel
def t113628 : CertTree := (.advance 9 11 t153297)
theorem t113628_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,10,0,5,9,2] [] [] t113628 = true := by
  dsimp only [t113628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t153297_ok]
  decide +kernel
def t113627 : CertTree := (.conflictDup 1 3 9 11)
theorem t113627_ok : checkTreeNode 12 85 11 [3,1,10,6,7,8,0,0,5,9,2] [] [] t113627 = true := by
  decide +kernel
def t113626 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t113626_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,0,0,5,9,2] [10] [] t113626 = true := by
  decide +kernel
def t113625 : CertTree := (.conflictDup 4 6 8 10)
theorem t113625_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,0,9,5,10,2] [] [] t113625 = true := by
  decide +kernel
def t113624 : CertTree := (.dual 10 [(1,p 0xb96a48b5205a8e34518828c2)] [])
theorem t113624_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,10,9,5,0,2] [] [] t113624 = true := by
  decide +kernel
def t113623 : CertTree := (.conflictDup 0 3 7 9)
theorem t113623_ok : checkTreeNode 12 85 11 [3,1,10,6,7,8,0,9,5,0,2] [] [] t113623 = true := by
  decide +kernel
def t113622 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t113622_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,0,9,5,0,2] [10] [] t113622 = true := by
  decide +kernel
def t113621 : CertTree := (.conflictDup 5 7 8 11)
theorem t113621_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,9,0,5,10,2] [] [] t113621 = true := by
  decide +kernel
def t113620 : CertTree := (.conflictDup 4 6 7 9)
theorem t113620_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,9,10,5,0,2] [] [] t113620 = true := by
  decide +kernel
def t113619 : CertTree := (.conflictDup 1 4 5 7)
theorem t113619_ok : checkTreeNode 12 85 11 [3,1,10,6,7,8,9,0,5,0,2] [] [] t113619 = true := by
  decide +kernel
def t113618 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t113618_ok : checkTreeNode 12 85 11 [3,1,0,6,7,8,9,0,5,0,2] [10] [] t113618 = true := by
  decide +kernel
def t74833 : CertTree := (.branch false t113682 [(2,t113683),(4,t113684),(5,t113685),(7,t113686)])
theorem t74833_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,8,0,5,7,2] [] [] t74833 = true := by
  dsimp only [t74833, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113682_ok,t113683_ok,t113684_ok,t113685_ok,t113686_ok]
  decide +kernel
def t74832 : CertTree := (.branch false t113677 [(2,t113678),(4,t113679),(6,t113680),(7,t113681)])
theorem t74832_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,0,5,7,2] [] [] t74832 = true := by
  dsimp only [t74832, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113677_ok,t113678_ok,t113679_ok,t113680_ok,t113681_ok]
  decide +kernel
def t74831 : CertTree := (.branch false t113673 [(2,t113674),(4,t113675),(6,t113676)])
theorem t74831_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,7,5,9,2] [] [] t74831 = true := by
  dsimp only [t74831, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113673_ok,t113674_ok,t113675_ok,t113676_ok]
  decide +kernel
def t74830 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74830_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,9,7,5,0,2] [] [] t74830 = true := by
  decide +kernel
def t74829 : CertTree := (.branch false t113669 [(2,t113670),(6,t113671),(9,t113672)])
theorem t74829_ok : checkTreeNode 12 85 10 [3,1,0,6,9,8,0,7,5,0,2] [] [] t74829 = true := by
  dsimp only [t74829, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113669_ok,t113670_ok,t113671_ok,t113672_ok]
  decide +kernel
def t74828 : CertTree := (.dual 48 [(2,p 0xb96a48b520b9273111ca40c51852882942),(1,p 0x2e5a922d482641cc3c62902946),(2,p 0x172d4916a41120e61e3148),(3,p 0xb96a4911ce61a2948),(1,p 0x16a50739c294a)] [])
theorem t74828_ok : checkTreeNode 12 85 10 [3,1,9,6,0,8,0,7,5,0,2] [] [] t74828 = true := by
  decide +kernel
def t74827 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74827_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,0,7,5,0,2] [9] [] t74827 = true := by
  decide +kernel
def t74826 : CertTree := (.conflictDup 3 5 8 10)
theorem t74826_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,7,5,9,2] [] [] t74826 = true := by
  decide +kernel
def t74825 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t74825_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,9,7,5,0,2] [] [] t74825 = true := by
  decide +kernel
def t74824 : CertTree := (.branch false t113665 [(2,t113666),(6,t113667),(9,t113668)])
theorem t74824_ok : checkTreeNode 12 85 10 [3,1,0,6,8,9,0,7,5,0,2] [] [] t74824 = true := by
  dsimp only [t74824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113665_ok,t113666_ok,t113667_ok,t113668_ok]
  decide +kernel
def t74823 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e99062873103186),(1,p 0x172d4916a4134473143188),(2,p 0x172d4916a4114473143188),(3,p 0x5cb52489e318a),(1,p 0x2d4a1e318c)] [])
theorem t74823_ok : checkTreeNode 12 85 10 [3,1,9,6,8,0,0,7,5,0,2] [] [] t74823 = true := by
  decide +kernel
def t74822 : CertTree := (.dual 48 [(2,p 0x172d4916a4174c8314398834518828c2),(1,p 0x172d4916a41344731431882c418820c2),(2,p 0x172d4916a411447314318824418820c2),(3,p 0x5cb52489e318a1c318818c2),(1,p 0x2d4a1e318c)] [])
theorem t74822_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,0,7,5,0,2] [9] [] t74822 = true := by
  decide +kernel
def t74821 : CertTree := (.dual 9999 [(667,p 0x9a239482c518820c2),(666,p 0x89e31482c418820c2)] [])
theorem t74821_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,7,9,5,8,2] [] [] t74821 = true := by
  decide +kernel
def t74820 : CertTree := (.advance 9 11 t113664)
theorem t74820_ok : checkTreeNode 12 85 10 [3,1,0,6,0,9,7,0,5,8,2] [] [] t74820 = true := by
  dsimp only [t74820, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113664_ok]
  decide +kernel
def t74819 : CertTree := (.conflictDup 3 5 8 11)
theorem t74819_ok : checkTreeNode 12 85 10 [3,1,0,6,9,0,7,0,5,8,2] [] [] t74819 = true := by
  decide +kernel
def t74818 : CertTree := (.conflictDup 1 3 9 11)
theorem t74818_ok : checkTreeNode 12 85 10 [3,1,9,6,0,0,7,0,5,8,2] [] [] t74818 = true := by
  decide +kernel
def t74817 : CertTree := (.dual 48 [(2,p 0x5cb41c9a2394834518828c2),(1,p 0x5c941c89e31482c418820c2),(2,p 0x5c841c89e314824418820c2),(3,p 0x44841c79a29481c318818c2),(1,p 0x21081a294a)] [])
theorem t74817_ok : checkTreeNode 12 85 10 [3,1,0,6,0,0,7,0,5,8,2] [9] [] t74817 = true := by
  decide +kernel
def t74816 : CertTree := (.branch false t113660 [(2,t113661),(4,t113662),(7,t113663)])
theorem t74816_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,7,0,5,9,2] [] [] t74816 = true := by
  dsimp only [t74816, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113660_ok,t113661_ok,t113662_ok,t113663_ok]
  decide +kernel
def t74815 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74815_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,7,9,5,0,2] [] [] t74815 = true := by
  decide +kernel
def t74814 : CertTree := (.conflictDup 3 5 5 7)
theorem t74814_ok : checkTreeNode 12 85 10 [3,1,0,6,9,8,7,0,5,0,2] [] [] t74814 = true := by
  decide +kernel
def t74813 : CertTree := (.conflictDup 2 4 5 7)
theorem t74813_ok : checkTreeNode 12 85 10 [3,1,9,6,0,8,7,0,5,0,2] [] [] t74813 = true := by
  decide +kernel
def t74812 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74812_ok : checkTreeNode 12 85 10 [3,1,0,6,0,8,7,0,5,0,2] [9] [] t74812 = true := by
  decide +kernel
def t74811 : CertTree := (.conflictDup 3 5 8 10)
theorem t74811_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,7,0,5,9,2] [] [] t74811 = true := by
  decide +kernel
def t74810 : CertTree := (.conflictDup 3 5 7 9)
theorem t74810_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,7,9,5,0,2] [] [] t74810 = true := by
  decide +kernel
def t74809 : CertTree := (.branch false t113656 [(2,t113657),(7,t113658),(9,t113659)])
theorem t74809_ok : checkTreeNode 12 85 10 [3,1,0,6,8,9,7,0,5,0,2] [] [] t74809 = true := by
  dsimp only [t74809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113656_ok,t113657_ok,t113658_ok,t113659_ok]
  decide +kernel
def t74808 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c99062873103186),(1,p 0x172d492e4a0e4473143188),(2,p 0x172d492e420e4473143188),(3,p 0xb96a49121071e318a),(1,p 0x16a508420318c)] [])
theorem t74808_ok : checkTreeNode 12 85 10 [3,1,9,6,8,0,7,0,5,0,2] [] [] t74808 = true := by
  decide +kernel
def t74807 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74807_ok : checkTreeNode 12 85 10 [3,1,0,6,8,0,7,0,5,0,2] [9] [] t74807 = true := by
  decide +kernel
def t74806 : CertTree := (.advance 9 11 t113655)
theorem t74806_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,0,9,5,8,2] [] [] t74806 = true := by
  dsimp only [t74806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113655_ok]
  decide +kernel
def t74805 : CertTree := (.advance 9 11 t113654)
theorem t74805_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,9,0,5,8,2] [] [] t74805 = true := by
  dsimp only [t74805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113654_ok]
  decide +kernel
def t74804 : CertTree := (.conflictDup 3 5 8 11)
theorem t74804_ok : checkTreeNode 12 85 10 [3,1,0,6,9,7,0,0,5,8,2] [] [] t74804 = true := by
  decide +kernel
def t74803 : CertTree := (.conflictDup 1 3 9 11)
theorem t74803_ok : checkTreeNode 12 85 10 [3,1,9,6,0,7,0,0,5,8,2] [] [] t74803 = true := by
  decide +kernel
def t74802 : CertTree := (.dual 48 [(2,p 0x5d724e622394834518828c2),(1,p 0x5d320e61e31482c418820c2),(2,p 0x5d120e61e314824418820c2),(3,p 0x4511ce61a29481c318818c2),(1,p 0x44739c294a)] [])
theorem t74802_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,0,0,5,8,2] [9] [] t74802 = true := by
  decide +kernel
def t74801 : CertTree := (.branch false t113650 [(2,t113651),(4,t113652),(6,t113653)])
theorem t74801_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,0,8,5,9,2] [] [] t74801 = true := by
  dsimp only [t74801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113650_ok,t113651_ok,t113652_ok,t113653_ok]
  decide +kernel
def t74800 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74800_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,9,8,5,0,2] [] [] t74800 = true := by
  decide +kernel
def t74799 : CertTree := (.branch false t113646 [(2,t113647),(6,t113648),(9,t113649)])
theorem t74799_ok : checkTreeNode 12 85 10 [3,1,0,6,9,7,0,8,5,0,2] [] [] t74799 = true := by
  dsimp only [t74799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113646_ok,t113647_ok,t113648_ok,t113649_ok]
  decide +kernel
def t74798 : CertTree := (.conflictDup 0 3 7 9)
theorem t74798_ok : checkTreeNode 12 85 10 [3,1,9,6,0,7,0,8,5,0,2] [] [] t74798 = true := by
  decide +kernel
def t74797 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t74797_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,0,8,5,0,2] [9] [] t74797 = true := by
  decide +kernel
def t74796 : CertTree := (.branch false t113642 [(2,t113643),(4,t113644),(7,t113645)])
theorem t74796_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,8,0,5,9,2] [] [] t74796 = true := by
  dsimp only [t74796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113642_ok,t113643_ok,t113644_ok,t113645_ok]
  decide +kernel
def t74795 : CertTree := (.dual 20 [(1,p 0x5cb5245a902d472241482c518820c2),(2,p 0x2e5a922d481e314824418820c2)] [])
theorem t74795_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,8,9,5,0,2] [] [] t74795 = true := by
  decide +kernel
def t74794 : CertTree := (.conflictDup 3 5 5 7)
theorem t74794_ok : checkTreeNode 12 85 10 [3,1,0,6,9,7,8,0,5,0,2] [] [] t74794 = true := by
  decide +kernel
def t74793 : CertTree := (.conflictDup 2 4 5 7)
theorem t74793_ok : checkTreeNode 12 85 10 [3,1,9,6,0,7,8,0,5,0,2] [] [] t74793 = true := by
  decide +kernel
def t74792 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t74792_ok : checkTreeNode 12 85 10 [3,1,0,6,0,7,8,0,5,0,2] [9] [] t74792 = true := by
  decide +kernel
def t74791 : CertTree := (.conflictDup 3 5 8 10)
theorem t74791_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,0,0,5,9,2] [] [] t74791 = true := by
  decide +kernel
def t74790 : CertTree := (.conflictDup 3 5 7 9)
theorem t74790_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,0,9,5,0,2] [] [] t74790 = true := by
  decide +kernel
def t74789 : CertTree := (.branch false t113638 [(2,t113639),(7,t113640),(9,t113641)])
theorem t74789_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,9,0,5,0,2] [] [] t74789 = true := by
  dsimp only [t74789, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113638_ok,t113639_ok,t113640_ok,t113641_ok]
  decide +kernel
def t74788 : CertTree := (.conflictDup 2 4 4 6)
theorem t74788_ok : checkTreeNode 12 85 10 [3,1,9,6,8,7,0,0,5,0,2] [] [] t74788 = true := by
  decide +kernel
def t74787 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t74787_ok : checkTreeNode 12 85 10 [3,1,0,6,8,7,0,0,5,0,2] [9] [] t74787 = true := by
  decide +kernel
def t74786 : CertTree := (.branch false t113634 [(2,t113635),(5,t113636),(7,t113637)])
theorem t74786_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,8,0,5,9,2] [] [] t74786 = true := by
  dsimp only [t74786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113634_ok,t113635_ok,t113636_ok,t113637_ok]
  decide +kernel
def t74785 : CertTree := (.dual 9 [(1,p 0xb96a48b5205a8e4c831439882c518828c2)] [])
theorem t74785_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,8,9,5,0,2] [] [] t74785 = true := by
  decide +kernel
def t74784 : CertTree := (.branch false t113630 [(2,t113631),(7,t113632),(9,t113633)])
theorem t74784_ok : checkTreeNode 12 85 10 [3,1,0,6,7,9,8,0,5,0,2] [] [] t74784 = true := by
  dsimp only [t74784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113630_ok,t113631_ok,t113632_ok,t113633_ok]
  decide +kernel
def t74783 : CertTree := (.conflictDup 0 3 3 5)
theorem t74783_ok : checkTreeNode 12 85 10 [3,1,9,6,7,0,8,0,5,0,2] [] [] t74783 = true := by
  decide +kernel
def t74782 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e4c8314398834518828c2),(1,p 0x172d492e4a0e44731431882c418820c2),(2,p 0x172d492e420e447314318824418820c2),(3,p 0xb96a49121071e318a1c318818c2),(1,p 0x16a508420318c)] [])
theorem t74782_ok : checkTreeNode 12 85 10 [3,1,0,6,7,0,8,0,5,0,2] [9] [] t74782 = true := by
  decide +kernel
def t74781 : CertTree := (.branch false t113626 [(2,t113627),(6,t113628),(7,t113629)])
theorem t74781_ok : checkTreeNode 12 85 10 [3,1,0,6,7,8,0,0,5,9,2] [] [] t74781 = true := by
  dsimp only [t74781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113626_ok,t113627_ok,t113628_ok,t113629_ok]
  decide +kernel
def t74780 : CertTree := (.branch false t113622 [(2,t113623),(6,t113624),(9,t113625)])
theorem t74780_ok : checkTreeNode 12 85 10 [3,1,0,6,7,8,0,9,5,0,2] [] [] t74780 = true := by
  dsimp only [t74780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113622_ok,t113623_ok,t113624_ok,t113625_ok]
  decide +kernel
def t74779 : CertTree := (.branch false t113618 [(2,t113619),(7,t113620),(9,t113621)])
theorem t74779_ok : checkTreeNode 12 85 10 [3,1,0,6,7,8,9,0,5,0,2] [] [] t74779 = true := by
  dsimp only [t74779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t113618_ok,t113619_ok,t113620_ok,t113621_ok]
  decide +kernel
def t74778 : CertTree := (.conflictDup 2 4 4 6)
theorem t74778_ok : checkTreeNode 12 85 10 [3,1,9,6,7,8,0,0,5,0,2] [] [] t74778 = true := by
  decide +kernel
def t74777 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t74777_ok : checkTreeNode 12 85 10 [3,1,0,6,7,8,0,0,5,0,2] [9] [] t74777 = true := by
  decide +kernel
def t40268 : CertTree := (.dual 5 [(1,p 0x2679a314824418818c2),(1,p 0x79a294a)] [])
theorem t40268_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,8,5,7,2] [] [] t40268 = true := by
  decide +kernel
def t40267 : CertTree := (.advance 9 11 t74833)
theorem t40267_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,8,0,5,7,2] [] [] t40267 = true := by
  dsimp only [t40267, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74833_ok]
  decide +kernel
def t40266 : CertTree := (.advance 9 11 t74832)
theorem t40266_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,0,0,5,7,2] [] [] t40266 = true := by
  dsimp only [t40266, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74832_ok]
  decide +kernel
def t40265 : CertTree := (.conflictDup 3 5 8 11)
theorem t40265_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,0,0,5,7,2] [] [] t40265 = true := by
  decide +kernel
def t40264 : CertTree := (.conflictDup 1 3 9 11)
theorem t40264_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,0,0,5,7,2] [] [] t40264 = true := by
  decide +kernel
def t40263 : CertTree := (.dual 48 [(2,p 0xbae9a2394834518828c2),(1,p 0xba689e31482c418820c2),(2,p 0xba289e314824418820c2),(3,p 0x8a279a29481c318818c2),(1,p 0x2279a294a)] [])
theorem t40263_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,0,5,7,2] [8] [] t40263 = true := by
  decide +kernel
def t40262 : CertTree := (.dual 5 [(1,p 0x2679a314824418818c2),(1,p 0x79a294a)] [])
theorem t40262_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,7,5,8,2] [] [] t40262 = true := by
  decide +kernel
def t40261 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40261_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,8,7,5,0,2] [] [] t40261 = true := by
  decide +kernel
def t40260 : CertTree := (.branch false t74827 [(2,t74828),(4,t74829),(6,t74830),(9,t74831)])
theorem t40260_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,0,7,5,0,2] [] [] t40260 = true := by
  dsimp only [t40260, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74827_ok,t74828_ok,t74829_ok,t74830_ok,t74831_ok]
  decide +kernel
def t40259 : CertTree := (.branch false t74822 [(2,t74823),(5,t74824),(6,t74825),(9,t74826)])
theorem t40259_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,0,7,5,0,2] [] [] t40259 = true := by
  dsimp only [t40259, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74822_ok,t74823_ok,t74824_ok,t74825_ok,t74826_ok]
  decide +kernel
def t40258 : CertTree := (.conflictDup 0 3 7 9)
theorem t40258_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,0,7,5,0,2] [] [] t40258 = true := by
  decide +kernel
def t40257 : CertTree := (.dual 48 [(2,p 0x2e5a922d482e9a2394834518828c2),(1,p 0x2e5a922d482689e31482c418820c2),(2,p 0x2e5a922d482289e314824418820c2),(3,p 0x172d492279a29481c318818c2),(1,p 0xb52879a294a)] [])
theorem t40257_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,0,7,5,0,2] [8] [] t40257 = true := by
  decide +kernel
def t40256 : CertTree := (.branch false t74817 [(2,t74818),(4,t74819),(5,t74820),(7,t74821)])
theorem t40256_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,7,0,5,8,2] [] [] t40256 = true := by
  dsimp only [t40256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74817_ok,t74818_ok,t74819_ok,t74820_ok,t74821_ok]
  decide +kernel
def t40255 : CertTree := (.dual 9999 [(345,p 0x172d4916a40b51c9a239482c518828c2),(460,p 0x172d4916a40b51c99e39482c518828c2),(344,p 0x172d4916a40b51c99e394824418820c2),(115,p 0x172d4916a40a51c89a294824418820c2)] [])
theorem t40255_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,7,8,5,0,2] [] [] t40255 = true := by
  decide +kernel
def t40254 : CertTree := (.branch false t74812 [(2,t74813),(4,t74814),(7,t74815),(9,t74816)])
theorem t40254_ok : checkTreeNode 12 85 9 [3,1,0,6,0,8,7,0,5,0,2] [] [] t40254 = true := by
  dsimp only [t40254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74812_ok,t74813_ok,t74814_ok,t74815_ok,t74816_ok]
  decide +kernel
def t40253 : CertTree := (.branch false t74807 [(2,t74808),(5,t74809),(7,t74810),(9,t74811)])
theorem t40253_ok : checkTreeNode 12 85 9 [3,1,0,6,8,0,7,0,5,0,2] [] [] t40253 = true := by
  dsimp only [t40253, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74807_ok,t74808_ok,t74809_ok,t74810_ok,t74811_ok]
  decide +kernel
def t40252 : CertTree := (.dual 10000 [(64,p 0x172d492e4a0e44f18a40c51852882942),(1019,p 0x5cb524b9283913c62902946),(63,p 0x5cb52499283913c62902946),(128,p 0x2e5a924c841c89e2948),(382,p 0x2e5a9244841c79a2948),(382,p 0x5a9421081a314a),(64,p 0x529421081a314a),(382,p 0x529421081a294a)] [])
theorem t40252_ok : checkTreeNode 12 85 9 [3,1,8,6,0,0,7,0,5,0,2] [] [] t40252 = true := by
  decide +kernel
def t40251 : CertTree := (.dual 48 [(2,p 0x2e5a925cb41c9a2394834518828c2),(1,p 0x2e5a925c941c89e31482c418820c2),(2,p 0x2e5a925c841c89e314824418820c2),(3,p 0x2e5a9244841c79a29481c318818c2),(1,p 0x5a9421081a294a)] [])
theorem t40251_ok : checkTreeNode 12 85 9 [3,1,0,6,0,0,7,0,5,0,2] [8] [] t40251 = true := by
  decide +kernel
def t40250 : CertTree := (.branch false t74802 [(2,t74803),(4,t74804),(6,t74805),(7,t74806)])
theorem t40250_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,0,0,5,8,2] [] [] t40250 = true := by
  dsimp only [t40250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74802_ok,t74803_ok,t74804_ok,t74805_ok,t74806_ok]
  decide +kernel
def t40249 : CertTree := (.branch false t74797 [(2,t74798),(4,t74799),(6,t74800),(9,t74801)])
theorem t40249_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,0,8,5,0,2] [] [] t40249 = true := by
  dsimp only [t40249, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74797_ok,t74798_ok,t74799_ok,t74800_ok,t74801_ok]
  decide +kernel
def t40248 : CertTree := (.branch false t74792 [(2,t74793),(4,t74794),(7,t74795),(9,t74796)])
theorem t40248_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,8,0,5,0,2] [] [] t40248 = true := by
  dsimp only [t40248, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74792_ok,t74793_ok,t74794_ok,t74795_ok,t74796_ok]
  decide +kernel
def t40247 : CertTree := (.branch false t74787 [(2,t74788),(6,t74789),(7,t74790),(9,t74791)])
theorem t40247_ok : checkTreeNode 12 85 9 [3,1,0,6,8,7,0,0,5,0,2] [] [] t40247 = true := by
  dsimp only [t40247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74787_ok,t74788_ok,t74789_ok,t74790_ok,t74791_ok]
  decide +kernel
def t40246 : CertTree := (.dual 100 [(1,p 0x172d492e99273111ca40c51862883142),(11,p 0x5cb524ba641cc3c62902946),(7,p 0x2e5a924511ce61a2948)] [])
theorem t40246_ok : checkTreeNode 12 85 9 [3,1,8,6,0,7,0,0,5,0,2] [] [] t40246 = true := by
  decide +kernel
def t40245 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e622394834518828c2),(1,p 0x2e5a925d320e61e31482c418820c2),(2,p 0x2e5a925d120e61e314824418820c2),(3,p 0x2e5a924511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t40245_ok : checkTreeNode 12 85 9 [3,1,0,6,0,7,0,0,5,0,2] [8] [] t40245 = true := by
  decide +kernel
def t40244 : CertTree := (.conflictDup 3 5 8 10)
theorem t40244_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,0,0,5,8,2] [] [] t40244 = true := by
  decide +kernel
def t40243 : CertTree := (.conflictDup 3 5 7 9)
theorem t40243_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,0,8,5,0,2] [] [] t40243 = true := by
  decide +kernel
def t40242 : CertTree := (.branch false t74782 [(2,t74783),(5,t74784),(7,t74785),(9,t74786)])
theorem t40242_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,8,0,5,0,2] [] [] t40242 = true := by
  dsimp only [t40242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74782_ok,t74783_ok,t74784_ok,t74785_ok,t74786_ok]
  decide +kernel
def t40241 : CertTree := (.branch false t74777 [(2,t74778),(6,t74779),(7,t74780),(9,t74781)])
theorem t40241_ok : checkTreeNode 12 85 9 [3,1,0,6,7,8,0,0,5,0,2] [] [] t40241 = true := by
  dsimp only [t40241, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t74777_ok,t74778_ok,t74779_ok,t74780_ok,t74781_ok]
  decide +kernel
def t40240 : CertTree := (.dual 48 [(2,p 0x5cb524bae99062873103186),(1,p 0x2e5a925d34473143188),(2,p 0x2e5a925d14473143188),(3,p 0x172d492289e318a),(1,p 0xb52889e318c)] [])
theorem t40240_ok : checkTreeNode 12 85 9 [3,1,8,6,7,0,0,0,5,0,2] [] [] t40240 = true := by
  decide +kernel
def t40239 : CertTree := (.dual 48 [(2,p 0x2e5a925d74c8314398834518828c2),(1,p 0x2e5a925d344731431882c418820c2),(2,p 0x2e5a925d1447314318824418820c2),(3,p 0x172d492289e318a1c318818c2),(1,p 0xb52889e318c)] [])
theorem t40239_ok : checkTreeNode 12 85 9 [3,1,0,6,7,0,0,0,5,0,2] [8] [] t40239 = true := by
  decide +kernel
def t19825 : CertTree := (.branch false t40263 [(2,t40264),(4,t40265),(5,t40266),(6,t40267),(7,t40268)])
theorem t19825_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,0,0,5,7,2] [] [] t19825 = true := by
  dsimp only [t19825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40263_ok,t40264_ok,t40265_ok,t40266_ok,t40267_ok,t40268_ok]
  decide +kernel
def t19824 : CertTree := (.branch false t40257 [(2,t40258),(4,t40259),(5,t40260),(6,t40261),(9,t40262)])
theorem t19824_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,0,7,5,0,2] [] [] t19824 = true := by
  dsimp only [t19824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40257_ok,t40258_ok,t40259_ok,t40260_ok,t40261_ok,t40262_ok]
  decide +kernel
def t19823 : CertTree := (.branch false t40251 [(2,t40252),(4,t40253),(5,t40254),(7,t40255),(9,t40256)])
theorem t19823_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,7,0,5,0,2] [] [] t19823 = true := by
  dsimp only [t19823, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40251_ok,t40252_ok,t40253_ok,t40254_ok,t40255_ok,t40256_ok]
  decide +kernel
def t19822 : CertTree := (.branch false t40245 [(2,t40246),(4,t40247),(6,t40248),(7,t40249),(9,t40250)])
theorem t19822_ok : checkTreeNode 12 85 8 [3,1,0,6,0,7,0,0,5,0,2] [] [] t19822 = true := by
  dsimp only [t19822, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40245_ok,t40246_ok,t40247_ok,t40248_ok,t40249_ok,t40250_ok]
  decide +kernel
def t19821 : CertTree := (.branch false t40239 [(2,t40240),(5,t40241),(6,t40242),(7,t40243),(9,t40244)])
theorem t19821_ok : checkTreeNode 12 85 8 [3,1,0,6,7,0,0,0,5,0,2] [] [] t19821 = true := by
  dsimp only [t19821, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t40239_ok,t40240_ok,t40241_ok,t40242_ok,t40243_ok,t40244_ok]
  decide +kernel
def t19820 : CertTree := (.dual 48 [(2,p 0x2e5a925d74d11ca40c51852882942),(1,p 0xb96a4974d13c62902946),(2,p 0x5cb524ba289e3148),(3,p 0x5cb5248a279a2948),(1,p 0x2d4a2279a294a)] [])
theorem t19820_ok : checkTreeNode 12 85 8 [3,1,7,6,0,0,0,0,5,0,2] [] [] t19820 = true := by
  decide +kernel
def t19819 : CertTree := (.dual 48 [(2,p 0x5cb524bae9a2394834518828c2),(1,p 0x5cb524ba689e31482c418820c2),(2,p 0x5cb524ba289e314824418820c2),(3,p 0x5cb5248a279a29481c318818c2),(1,p 0x2d4a2279a294a)] [])
theorem t19819_ok : checkTreeNode 12 85 8 [3,1,0,6,0,0,0,0,5,0,2] [7] [] t19819 = true := by
  decide +kernel
def t9091 : CertTree := (.branch false t19819 [(2,t19820),(4,t19821),(5,t19822),(6,t19823),(7,t19824),(9,t19825)])
theorem t9091_ok : checkTreeNode 12 85 7 [3,1,0,6,0,0,0,0,5,0,2] [] [] t9091 = true := by
  dsimp only [t9091, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19819_ok,t19820_ok,t19821_ok,t19822_ok,t19823_ok,t19824_ok,t19825_ok]
  decide +kernel
end Pure12L85
