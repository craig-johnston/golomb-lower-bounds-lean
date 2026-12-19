import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t227620 : CertTree := (.conflictDup 0 6 6 10)
theorem t227620_ok : checkTreeNode 11 72 16 [6,1,15,3,8,2,14,12,5,4] [] [] t227620 = true := by
  decide +kernel
def t227619 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t227619_ok : checkTreeNode 11 72 16 [6,1,0,3,8,2,14,12,5,4] [15] [] t227619 = true := by
  decide +kernel
def t224170 : CertTree := (.branch false t227619 [(2,t227620)])
theorem t224170_ok : checkTreeNode 11 72 15 [6,1,0,3,8,2,14,12,5,4] [] [] t224170 = true := by
  dsimp only [t224170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227619_ok,t227620_ok]
  decide +kernel
def t224169 : CertTree := (.conflictDup 0 3 7 10)
theorem t224169_ok : checkTreeNode 11 72 15 [6,1,14,3,8,2,0,12,5,4] [] [] t224169 = true := by
  decide +kernel
def t224168 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t224168_ok : checkTreeNode 11 72 15 [6,1,0,3,8,2,0,12,5,4] [14] [] t224168 = true := by
  decide +kernel
def t216088 : CertTree := (.conflictDup 0 3 7 9)
theorem t216088_ok : checkTreeNode 11 72 14 [6,1,11,3,0,2,8,13,5,4] [] [] t216088 = true := by
  decide +kernel
def t216087 : CertTree := (.conflictDup 1 4 4 6)
theorem t216087_ok : checkTreeNode 11 72 14 [6,1,11,3,13,2,8,0,5,4] [] [] t216087 = true := by
  decide +kernel
def t216086 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216086_ok : checkTreeNode 11 72 14 [6,1,11,3,0,2,8,0,5,4] [13] [] t216086 = true := by
  decide +kernel
def t216085 : CertTree := (.branch false t224168 [(2,t224169),(6,t224170)])
theorem t216085_ok : checkTreeNode 11 72 14 [6,1,0,3,8,2,0,12,5,4] [] [] t216085 = true := by
  dsimp only [t216085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t224168_ok,t224169_ok,t224170_ok]
  decide +kernel
def t216084 : CertTree := (.conflictDup 0 4 6 8)
theorem t216084_ok : checkTreeNode 11 72 14 [6,1,11,3,0,2,8,13,4,5] [] [] t216084 = true := by
  decide +kernel
def t216083 : CertTree := (.conflictDup 1 4 4 6)
theorem t216083_ok : checkTreeNode 11 72 14 [6,1,11,3,13,2,8,0,4,5] [] [] t216083 = true := by
  decide +kernel
def t216082 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t216082_ok : checkTreeNode 11 72 14 [6,1,11,3,0,2,8,0,4,5] [13] [] t216082 = true := by
  decide +kernel
def t199574 : CertTree := (.conflictDup 4 7 7 10)
theorem t199574_ok : checkTreeNode 11 72 13 [6,1,0,3,11,2,8,12,5,4] [] [] t199574 = true := by
  decide +kernel
def t199573 : CertTree := (.conflictDup 1 3 4 6)
theorem t199573_ok : checkTreeNode 11 72 13 [6,1,12,3,11,2,8,0,5,4] [] [] t199573 = true := by
  decide +kernel
def t199572 : CertTree := (.dual 30 [(1,p 0xa94838a418420a34518828c2),(2,p 0x54a41c420c2c418820c2),(2,p 0x52101c318818c2)] [])
theorem t199572_ok : checkTreeNode 11 72 13 [6,1,0,3,11,2,8,0,5,4] [12] [] t199572 = true := by
  decide +kernel
def t199571 : CertTree := (.branch false t216086 [(4,t216087),(7,t216088)])
theorem t199571_ok : checkTreeNode 11 72 13 [6,1,11,3,0,2,8,0,5,4] [] [] t199571 = true := by
  dsimp only [t199571, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216086_ok,t216087_ok,t216088_ok]
  decide +kernel
def t199570 : CertTree := (.advance 3 6 t216085)
theorem t199570_ok : checkTreeNode 11 72 13 [6,1,0,3,8,2,0,12,5,4] [] [] t199570 = true := by
  dsimp only [t199570, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216085_ok]
  decide +kernel
def t199569 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t199569_ok : checkTreeNode 11 72 13 [6,1,0,3,8,2,12,0,5,4] [] [] t199569 = true := by
  decide +kernel
def t199568 : CertTree := (.conflictDup 1 3 3 6)
theorem t199568_ok : checkTreeNode 11 72 13 [6,1,12,3,8,2,0,0,5,4] [] [] t199568 = true := by
  decide +kernel
def t199567 : CertTree := (.dual 30 [(1,p 0x2aa94730839439c834518828c2),(2,p 0x1554839839ca2c418820c2),(2,p 0xa9e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199567_ok : checkTreeNode 11 72 13 [6,1,0,3,8,2,0,0,5,4] [12] [] t199567 = true := by
  decide +kernel
def t199566 : CertTree := (.conflictDup 3 5 5 7)
theorem t199566_ok : checkTreeNode 11 72 13 [7,1,0,3,11,2,12,6,4,5] [] [] t199566 = true := by
  decide +kernel
def t199565 : CertTree := (.conflictDup 2 4 7 10)
theorem t199565_ok : checkTreeNode 11 72 13 [7,1,12,3,11,2,0,6,4,5] [] [] t199565 = true := by
  decide +kernel
def t199564 : CertTree := (.dual 30 [(1,p 0xa94730839439c834518828c2),(2,p 0x54839839ca2c418820c2),(2,p 0x1e39cc1c318818c2),(1,p 0x39ce)] [])
theorem t199564_ok : checkTreeNode 11 72 13 [7,1,0,3,11,2,0,6,4,5] [12] [] t199564 = true := by
  decide +kernel
def t199563 : CertTree := (.branch false t216082 [(4,t216083),(7,t216084)])
theorem t199563_ok : checkTreeNode 11 72 13 [6,1,11,3,0,2,8,0,4,5] [] [] t199563 = true := by
  dsimp only [t199563, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t216082_ok,t216083_ok,t216084_ok]
  decide +kernel
def t172334 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t172334_ok : checkTreeNode 11 72 12 [6,1,0,3,0,2,8,11,5,4] [] [] t172334 = true := by
  decide +kernel
def t172333 : CertTree := (.branch false t199572 [(2,t199573),(7,t199574)])
theorem t172333_ok : checkTreeNode 11 72 12 [6,1,0,3,11,2,8,0,5,4] [] [] t172333 = true := by
  dsimp only [t172333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199572_ok,t199573_ok,t199574_ok]
  decide +kernel
def t172332 : CertTree := (.advance 1 3 t199571)
theorem t172332_ok : checkTreeNode 11 72 12 [6,1,11,3,0,2,8,0,5,4] [] [] t172332 = true := by
  dsimp only [t172332, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199571_ok]
  decide +kernel
def t172331 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t172331_ok : checkTreeNode 11 72 12 [6,1,0,3,0,2,8,0,5,4] [11] [] t172331 = true := by
  decide +kernel
def t172330 : CertTree := (.branch false t199567 [(2,t199568),(6,t199569),(7,t199570)])
theorem t172330_ok : checkTreeNode 11 72 12 [6,1,0,3,8,2,0,0,5,4] [] [] t172330 = true := by
  dsimp only [t172330, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199567_ok,t199568_ok,t199569_ok,t199570_ok]
  decide +kernel
def t172329 : CertTree := (.dual 4 [(1,p 0xd18a41220c4)] [])
theorem t172329_ok : checkTreeNode 11 72 12 [7,1,0,3,0,2,11,6,4,5] [] [] t172329 = true := by
  decide +kernel
def t172328 : CertTree := (.branch false t199564 [(2,t199565),(6,t199566)])
theorem t172328_ok : checkTreeNode 11 72 12 [7,1,0,3,11,2,0,6,4,5] [] [] t172328 = true := by
  dsimp only [t172328, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199564_ok,t199565_ok,t199566_ok]
  decide +kernel
def t172327 : CertTree := (.conflictDup 1 4 7 10)
theorem t172327_ok : checkTreeNode 11 72 12 [7,1,11,3,0,2,0,6,4,5] [] [] t172327 = true := by
  decide +kernel
def t172326 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t172326_ok : checkTreeNode 11 72 12 [7,1,0,3,0,2,0,6,4,5] [11] [] t172326 = true := by
  decide +kernel
def t172325 : CertTree := (.dual 9998 [(667,p 0x1e39482c518820c2),(666,p 0x1e39482c418820c2)] [])
theorem t172325_ok : checkTreeNode 11 72 12 [6,1,0,3,0,2,8,11,4,5] [] [] t172325 = true := by
  decide +kernel
def t172324 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t172324_ok : checkTreeNode 11 72 12 [6,1,0,3,11,2,8,0,4,5] [] [] t172324 = true := by
  decide +kernel
def t172323 : CertTree := (.advance 1 3 t199563)
theorem t172323_ok : checkTreeNode 11 72 12 [6,1,11,3,0,2,8,0,4,5] [] [] t172323 = true := by
  dsimp only [t172323, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199563_ok]
  decide +kernel
def t172322 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t172322_ok : checkTreeNode 11 72 12 [6,1,0,3,0,2,8,0,4,5] [11] [] t172322 = true := by
  decide +kernel
def t137221 : CertTree := (.dual 7 [(1,p 0x1e31482c418820c2)] [])
theorem t137221_ok : checkTreeNode 11 72 11 [7,1,0,3,0,2,10,6,5,4] [] [] t137221 = true := by
  decide +kernel
def t137220 : CertTree := (.conflictDup 3 6 7 10)
theorem t137220_ok : checkTreeNode 11 72 11 [7,1,0,3,10,2,0,6,5,4] [] [] t137220 = true := by
  decide +kernel
def t137219 : CertTree := (.conflictDup 1 3 7 9)
theorem t137219_ok : checkTreeNode 11 72 11 [7,1,10,3,0,2,0,6,5,4] [] [] t137219 = true := by
  decide +kernel
def t137218 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137218_ok : checkTreeNode 11 72 11 [7,1,0,3,0,2,0,6,5,4] [10] [] t137218 = true := by
  decide +kernel
def t137217 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t137217_ok : checkTreeNode 11 72 11 [6,1,0,3,0,2,10,8,5,4] [] [] t137217 = true := by
  decide +kernel
def t137216 : CertTree := (.conflictDup 3 5 7 9)
theorem t137216_ok : checkTreeNode 11 72 11 [6,1,0,3,10,2,0,8,5,4] [] [] t137216 = true := by
  decide +kernel
def t137215 : CertTree := (.conflictDup 0 3 7 10)
theorem t137215_ok : checkTreeNode 11 72 11 [6,1,10,3,0,2,0,8,5,4] [] [] t137215 = true := by
  decide +kernel
def t137214 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137214_ok : checkTreeNode 11 72 11 [6,1,0,3,0,2,0,8,5,4] [10] [] t137214 = true := by
  decide +kernel
def t137213 : CertTree := (.branch false t172331 [(2,t172332),(4,t172333),(7,t172334)])
theorem t137213_ok : checkTreeNode 11 72 11 [6,1,0,3,0,2,8,0,5,4] [] [] t137213 = true := by
  dsimp only [t137213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172331_ok,t172332_ok,t172333_ok,t172334_ok]
  decide +kernel
def t137212 : CertTree := (.advance 3 5 t172330)
theorem t137212_ok : checkTreeNode 11 72 11 [6,1,0,3,8,2,0,0,5,4] [] [] t137212 = true := by
  dsimp only [t137212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172330_ok]
  decide +kernel
def t137211 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t137211_ok : checkTreeNode 11 72 11 [5,1,0,3,0,2,7,10,8,4] [] [] t137211 = true := by
  decide +kernel
def t137210 : CertTree := (.conflictDup 4 6 8 10)
theorem t137210_ok : checkTreeNode 11 72 11 [5,1,0,3,10,2,7,0,8,4] [] [] t137210 = true := by
  decide +kernel
def t137209 : CertTree := (.dual 1 [(1,p 0x8420294a)] [])
theorem t137209_ok : checkTreeNode 11 72 11 [5,1,10,3,0,2,7,0,8,4] [] [] t137209 = true := by
  decide +kernel
def t137208 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t137208_ok : checkTreeNode 11 72 11 [5,1,0,3,0,2,7,0,8,4] [10] [] t137208 = true := by
  decide +kernel
def t137207 : CertTree := (.branch false t172326 [(2,t172327),(4,t172328),(6,t172329)])
theorem t137207_ok : checkTreeNode 11 72 11 [7,1,0,3,0,2,0,6,4,5] [] [] t137207 = true := by
  dsimp only [t137207, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172326_ok,t172327_ok,t172328_ok,t172329_ok]
  decide +kernel
def t137206 : CertTree := (.conflictDup 5 7 7 9)
theorem t137206_ok : checkTreeNode 11 72 11 [6,1,0,3,0,2,10,8,4,5] [] [] t137206 = true := by
  decide +kernel
def t137205 : CertTree := (.conflictDup 4 6 7 9)
theorem t137205_ok : checkTreeNode 11 72 11 [6,1,0,3,10,2,0,8,4,5] [] [] t137205 = true := by
  decide +kernel
def t137204 : CertTree := (.conflictDup 0 3 7 10)
theorem t137204_ok : checkTreeNode 11 72 11 [6,1,10,3,0,2,0,8,4,5] [] [] t137204 = true := by
  decide +kernel
def t137203 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t137203_ok : checkTreeNode 11 72 11 [6,1,0,3,0,2,0,8,4,5] [10] [] t137203 = true := by
  decide +kernel
def t137202 : CertTree := (.branch false t172322 [(2,t172323),(4,t172324),(7,t172325)])
theorem t137202_ok : checkTreeNode 11 72 11 [6,1,0,3,0,2,8,0,4,5] [] [] t137202 = true := by
  dsimp only [t137202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t172322_ok,t172323_ok,t172324_ok,t172325_ok]
  decide +kernel
def t98360 : CertTree := (.branch false t137218 [(2,t137219),(4,t137220),(6,t137221)])
theorem t98360_ok : checkTreeNode 11 72 10 [7,1,0,3,0,2,0,6,5,4] [] [] t98360 = true := by
  dsimp only [t98360, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137218_ok,t137219_ok,t137220_ok,t137221_ok]
  decide +kernel
def t98359 : CertTree := (.branch false t137214 [(2,t137215),(4,t137216),(6,t137217)])
theorem t98359_ok : checkTreeNode 11 72 10 [6,1,0,3,0,2,0,8,5,4] [] [] t98359 = true := by
  dsimp only [t98359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137214_ok,t137215_ok,t137216_ok,t137217_ok]
  decide +kernel
def t98358 : CertTree := (.advance 5 7 t137213)
theorem t98358_ok : checkTreeNode 11 72 10 [6,1,0,3,0,2,8,0,5,4] [] [] t98358 = true := by
  dsimp only [t98358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137213_ok]
  decide +kernel
def t98357 : CertTree := (.advance 4 6 t137212)
theorem t98357_ok : checkTreeNode 11 72 10 [6,1,0,3,8,2,0,0,5,4] [] [] t98357 = true := by
  dsimp only [t98357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137212_ok]
  decide +kernel
def t98356 : CertTree := (.conflictDup 5 7 7 9)
theorem t98356_ok : checkTreeNode 11 72 10 [7,1,0,3,0,2,9,5,6,4] [] [] t98356 = true := by
  decide +kernel
def t98355 : CertTree := (.conflictDup 4 6 7 9)
theorem t98355_ok : checkTreeNode 11 72 10 [7,1,0,3,9,2,0,5,6,4] [] [] t98355 = true := by
  decide +kernel
def t98354 : CertTree := (.conflictDup 1 3 8 10)
theorem t98354_ok : checkTreeNode 11 72 10 [7,1,9,3,0,2,0,5,6,4] [] [] t98354 = true := by
  decide +kernel
def t98353 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98353_ok : checkTreeNode 11 72 10 [7,1,0,3,0,2,0,5,6,4] [9] [] t98353 = true := by
  decide +kernel
def t98352 : CertTree := (.dual 10002 [(952,p 0x22394824418820c2),(477,p 0x1e314824418820c2),(476,p 0x314a1c318818c2)] [])
theorem t98352_ok : checkTreeNode 11 72 10 [6,1,0,3,0,2,9,5,8,4] [] [] t98352 = true := by
  decide +kernel
def t98351 : CertTree := (.conflictDup 3 5 8 10)
theorem t98351_ok : checkTreeNode 11 72 10 [6,1,0,3,9,2,0,5,8,4] [] [] t98351 = true := by
  decide +kernel
def t98350 : CertTree := (.conflictDup 2 4 8 10)
theorem t98350_ok : checkTreeNode 11 72 10 [6,1,9,3,0,2,0,5,8,4] [] [] t98350 = true := by
  decide +kernel
def t98349 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98349_ok : checkTreeNode 11 72 10 [6,1,0,3,0,2,0,5,8,4] [9] [] t98349 = true := by
  decide +kernel
def t98348 : CertTree := (.conflictDup 5 7 8 10)
theorem t98348_ok : checkTreeNode 11 72 10 [5,1,0,3,0,2,9,8,7,4] [] [] t98348 = true := by
  decide +kernel
def t98347 : CertTree := (.conflictDup 4 6 8 10)
theorem t98347_ok : checkTreeNode 11 72 10 [5,1,0,3,9,2,0,8,7,4] [] [] t98347 = true := by
  decide +kernel
def t98346 : CertTree := (.conflictDup 0 3 7 9)
theorem t98346_ok : checkTreeNode 11 72 10 [5,1,9,3,0,2,0,8,7,4] [] [] t98346 = true := by
  decide +kernel
def t98345 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98345_ok : checkTreeNode 11 72 10 [5,1,0,3,0,2,0,8,7,4] [9] [] t98345 = true := by
  decide +kernel
def t98344 : CertTree := (.dual 6 [(1,p 0x1e394824418820c2)] [])
theorem t98344_ok : checkTreeNode 11 72 10 [5,1,0,3,0,2,8,9,7,4] [] [] t98344 = true := by
  decide +kernel
def t98343 : CertTree := (.conflictDup 4 6 8 10)
theorem t98343_ok : checkTreeNode 11 72 10 [5,1,0,3,9,2,8,0,7,4] [] [] t98343 = true := by
  decide +kernel
def t98342 : CertTree := (.conflictDup 1 3 5 7)
theorem t98342_ok : checkTreeNode 11 72 10 [5,1,9,3,0,2,8,0,7,4] [] [] t98342 = true := by
  decide +kernel
def t98341 : CertTree := (.dual 30 [(1,p 0x2a520e290622394834518828c2),(2,p 0x2a520e21061e31482c418820c2),(2,p 0x29081a29481c318818c2),(1,p 0x294a)] [])
theorem t98341_ok : checkTreeNode 11 72 10 [5,1,0,3,0,2,8,0,7,4] [9] [] t98341 = true := by
  decide +kernel
def t98340 : CertTree := (.dual 10002 [(833,p 0x22394824418820c2),(834,p 0x1e314824418820c2)] [])
theorem t98340_ok : checkTreeNode 11 72 10 [5,1,0,3,0,2,9,7,8,4] [] [] t98340 = true := by
  decide +kernel
def t98339 : CertTree := (.conflictDup 3 5 8 10)
theorem t98339_ok : checkTreeNode 11 72 10 [5,1,0,3,9,2,0,7,8,4] [] [] t98339 = true := by
  decide +kernel
def t98338 : CertTree := (.conflictDup 2 4 8 10)
theorem t98338_ok : checkTreeNode 11 72 10 [5,1,9,3,0,2,0,7,8,4] [] [] t98338 = true := by
  decide +kernel
def t98337 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98337_ok : checkTreeNode 11 72 10 [5,1,0,3,0,2,0,7,8,4] [9] [] t98337 = true := by
  decide +kernel
def t98336 : CertTree := (.branch false t137208 [(2,t137209),(4,t137210),(7,t137211)])
theorem t98336_ok : checkTreeNode 11 72 10 [5,1,0,3,0,2,7,0,8,4] [] [] t98336 = true := by
  dsimp only [t98336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137208_ok,t137209_ok,t137210_ok,t137211_ok]
  decide +kernel
def t98335 : CertTree := (.advance 7 9 t137207)
theorem t98335_ok : checkTreeNode 11 72 10 [7,1,0,3,0,2,0,6,4,5] [] [] t98335 = true := by
  dsimp only [t98335, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137207_ok]
  decide +kernel
def t98334 : CertTree := (.branch false t137203 [(2,t137204),(4,t137205),(6,t137206)])
theorem t98334_ok : checkTreeNode 11 72 10 [6,1,0,3,0,2,0,8,4,5] [] [] t98334 = true := by
  dsimp only [t98334, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137203_ok,t137204_ok,t137205_ok,t137206_ok]
  decide +kernel
def t98333 : CertTree := (.advance 5 7 t137202)
theorem t98333_ok : checkTreeNode 11 72 10 [6,1,0,3,0,2,8,0,4,5] [] [] t98333 = true := by
  dsimp only [t98333, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t137202_ok]
  decide +kernel
def t98332 : CertTree := (.conflictDup 5 7 8 10)
theorem t98332_ok : checkTreeNode 11 72 10 [5,1,0,3,0,2,9,8,4,7] [] [] t98332 = true := by
  decide +kernel
def t98331 : CertTree := (.conflictDup 4 6 8 10)
theorem t98331_ok : checkTreeNode 11 72 10 [5,1,0,3,9,2,0,8,4,7] [] [] t98331 = true := by
  decide +kernel
def t98330 : CertTree := (.conflictDup 2 4 7 9)
theorem t98330_ok : checkTreeNode 11 72 10 [5,1,9,3,0,2,0,8,4,7] [] [] t98330 = true := by
  decide +kernel
def t98329 : CertTree := (.dual 30 [(1,p 0x1528e622394834518828c2),(2,p 0x1520e61e31482c418820c2),(2,p 0xf1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t98329_ok : checkTreeNode 11 72 10 [5,1,0,3,0,2,0,8,4,7] [9] [] t98329 = true := by
  decide +kernel
def t60409 : CertTree := (.advance 8 10 t98360)
theorem t60409_ok : checkTreeNode 11 72 9 [7,1,0,3,0,2,0,6,5,4] [] [] t60409 = true := by
  dsimp only [t60409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98360_ok]
  decide +kernel
def t60408 : CertTree := (.advance 8 10 t98359)
theorem t60408_ok : checkTreeNode 11 72 9 [6,1,0,3,0,2,0,8,5,4] [] [] t60408 = true := by
  dsimp only [t60408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98359_ok]
  decide +kernel
def t60407 : CertTree := (.advance 8 10 t98358)
theorem t60407_ok : checkTreeNode 11 72 9 [6,1,0,3,0,2,8,0,5,4] [] [] t60407 = true := by
  dsimp only [t60407, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98358_ok]
  decide +kernel
def t60406 : CertTree := (.advance 8 10 t98357)
theorem t60406_ok : checkTreeNode 11 72 9 [6,1,0,3,8,2,0,0,5,4] [] [] t60406 = true := by
  dsimp only [t60406, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98357_ok]
  decide +kernel
def t60405 : CertTree := (.conflictDup 1 3 8 10)
theorem t60405_ok : checkTreeNode 11 72 9 [6,1,8,3,0,2,0,0,5,4] [] [] t60405 = true := by
  decide +kernel
def t60404 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60404_ok : checkTreeNode 11 72 9 [6,1,0,3,0,2,0,0,5,4] [8] [] t60404 = true := by
  decide +kernel
def t60403 : CertTree := (.branch false t98353 [(2,t98354),(4,t98355),(6,t98356)])
theorem t60403_ok : checkTreeNode 11 72 9 [7,1,0,3,0,2,0,5,6,4] [] [] t60403 = true := by
  dsimp only [t60403, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98353_ok,t98354_ok,t98355_ok,t98356_ok]
  decide +kernel
def t60402 : CertTree := (.branch false t98349 [(2,t98350),(4,t98351),(6,t98352)])
theorem t60402_ok : checkTreeNode 11 72 9 [6,1,0,3,0,2,0,5,8,4] [] [] t60402 = true := by
  dsimp only [t60402, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98349_ok,t98350_ok,t98351_ok,t98352_ok]
  decide +kernel
def t60401 : CertTree := (.dual 50 [(3,p 0x54a4a0524e29262241482c518820c2),(2,p 0x54a4a0524e25261e31482c418820c2),(2,p 0x2a525029271a314824418820c2)] [])
theorem t60401_ok : checkTreeNode 11 72 9 [6,1,0,3,0,2,8,5,0,4] [] [] t60401 = true := by
  decide +kernel
def t60400 : CertTree := (.dual 9996 [(694,p 0x54a4a0a94730939441c834618830c2),(139,p 0x54a4a0890730839439c834618830c2),(834,p 0x4a52)] [])
theorem t60400_ok : checkTreeNode 11 72 9 [6,1,0,3,8,2,0,5,0,4] [] [] t60400 = true := by
  decide +kernel
def t60399 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60399_ok : checkTreeNode 11 72 9 [6,1,8,3,0,2,0,5,0,4] [] [] t60399 = true := by
  decide +kernel
def t60398 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60398_ok : checkTreeNode 11 72 9 [6,1,0,3,0,2,0,5,0,4] [8] [] t60398 = true := by
  decide +kernel
def t60397 : CertTree := (.branch false t98345 [(2,t98346),(4,t98347),(6,t98348)])
theorem t60397_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,0,8,7,4] [] [] t60397 = true := by
  dsimp only [t60397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98345_ok,t98346_ok,t98347_ok,t98348_ok]
  decide +kernel
def t60396 : CertTree := (.branch false t98341 [(2,t98342),(4,t98343),(7,t98344)])
theorem t60396_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,8,0,7,4] [] [] t60396 = true := by
  dsimp only [t60396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98341_ok,t98342_ok,t98343_ok,t98344_ok]
  decide +kernel
def t60395 : CertTree := (.conflictDup 3 5 8 10)
theorem t60395_ok : checkTreeNode 11 72 9 [5,1,0,3,8,2,0,0,7,4] [] [] t60395 = true := by
  decide +kernel
def t60394 : CertTree := (.conflictDup 2 4 8 10)
theorem t60394_ok : checkTreeNode 11 72 9 [5,1,8,3,0,2,0,0,7,4] [] [] t60394 = true := by
  decide +kernel
def t60393 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60393_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,0,0,7,4] [8] [] t60393 = true := by
  decide +kernel
def t60392 : CertTree := (.branch false t98337 [(2,t98338),(4,t98339),(6,t98340)])
theorem t60392_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,0,7,8,4] [] [] t60392 = true := by
  dsimp only [t60392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98337_ok,t98338_ok,t98339_ok,t98340_ok]
  decide +kernel
def t60391 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t60391_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,8,7,0,4] [] [] t60391 = true := by
  decide +kernel
def t60390 : CertTree := (.dual 9996 [(694,p 0x54a4a0a94730939441c834618830c2),(139,p 0x54a4a0890730839439c834618830c2),(834,p 0x4a52)] [])
theorem t60390_ok : checkTreeNode 11 72 9 [5,1,0,3,8,2,0,7,0,4] [] [] t60390 = true := by
  decide +kernel
def t60389 : CertTree := (.dual 4 [(1,p 0x1529282241cc3452902946)] [])
theorem t60389_ok : checkTreeNode 11 72 9 [5,1,8,3,0,2,0,7,0,4] [] [] t60389 = true := by
  decide +kernel
def t60388 : CertTree := (.dual 30 [(1,p 0xa94941528e622394834518828c2),(2,p 0xa94941520e61e31482c418820c2),(2,p 0xa94940f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t60388_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,0,7,0,4] [8] [] t60388 = true := by
  decide +kernel
def t60387 : CertTree := (.advance 5 7 t98336)
theorem t60387_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,7,0,8,4] [] [] t60387 = true := by
  dsimp only [t60387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98336_ok]
  decide +kernel
def t60386 : CertTree := (.dual 10000 [(189,p 0x54a4a0524e292622414834618828c2),(943,p 0x54a4a0524e25261e394824418820c2),(377,p 0x2a525025271e314824418820c2)] [])
theorem t60386_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,7,8,0,4] [] [] t60386 = true := by
  decide +kernel
def t60385 : CertTree := (.dual 17 [(1,p 0x555290714830a41442083c718830c2),(1,p 0x154c841c420c1c318818c2)] [])
theorem t60385_ok : checkTreeNode 11 72 9 [5,1,0,3,8,2,7,0,0,4] [] [] t60385 = true := by
  decide +kernel
def t60384 : CertTree := (.conflictDup 1 3 5 7)
theorem t60384_ok : checkTreeNode 11 72 9 [5,1,8,3,0,2,7,0,0,4] [] [] t60384 = true := by
  decide +kernel
def t60383 : CertTree := (.dual 30 [(1,p 0xaaa520e290622394834518828c2),(2,p 0xaaa520e21061e31482c418820c2),(2,p 0x1529081a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t60383_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,7,0,0,4] [8] [] t60383 = true := by
  decide +kernel
def t60382 : CertTree := (.advance 8 10 t98335)
theorem t60382_ok : checkTreeNode 11 72 9 [7,1,0,3,0,2,0,6,4,5] [] [] t60382 = true := by
  dsimp only [t60382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98335_ok]
  decide +kernel
def t60381 : CertTree := (.advance 8 10 t98334)
theorem t60381_ok : checkTreeNode 11 72 9 [6,1,0,3,0,2,0,8,4,5] [] [] t60381 = true := by
  dsimp only [t60381, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98334_ok]
  decide +kernel
def t60380 : CertTree := (.advance 8 10 t98333)
theorem t60380_ok : checkTreeNode 11 72 9 [6,1,0,3,0,2,8,0,4,5] [] [] t60380 = true := by
  dsimp only [t60380, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98333_ok]
  decide +kernel
def t60379 : CertTree := (.dual 9996 [(694,p 0x2aa94730939441c834618830c2),(139,p 0x2a890730839439c834618830c2),(834,p 0x4210)] [])
theorem t60379_ok : checkTreeNode 11 72 9 [6,1,0,3,8,2,0,0,4,5] [] [] t60379 = true := by
  decide +kernel
def t60378 : CertTree := (.conflictDup 1 3 8 10)
theorem t60378_ok : checkTreeNode 11 72 9 [6,1,8,3,0,2,0,0,4,5] [] [] t60378 = true := by
  decide +kernel
def t60377 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60377_ok : checkTreeNode 11 72 9 [6,1,0,3,0,2,0,0,4,5] [8] [] t60377 = true := by
  decide +kernel
def t60376 : CertTree := (.branch false t98329 [(2,t98330),(4,t98331),(6,t98332)])
theorem t60376_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,0,8,4,7] [] [] t60376 = true := by
  dsimp only [t60376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t98329_ok,t98330_ok,t98331_ok,t98332_ok]
  decide +kernel
def t60375 : CertTree := (.dual 6 [(1,p 0x2a4a0e21061e394824418820c2)] [])
theorem t60375_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,8,0,4,7] [] [] t60375 = true := by
  decide +kernel
def t60374 : CertTree := (.conflictDup 3 5 8 10)
theorem t60374_ok : checkTreeNode 11 72 9 [5,1,0,3,8,2,0,0,4,7] [] [] t60374 = true := by
  decide +kernel
def t60373 : CertTree := (.conflictDup 2 4 8 10)
theorem t60373_ok : checkTreeNode 11 72 9 [5,1,8,3,0,2,0,0,4,7] [] [] t60373 = true := by
  decide +kernel
def t60372 : CertTree := (.dual 30 [(1,p 0x55528e622394834518828c2),(2,p 0x55520e61e31482c418820c2),(2,p 0x54f1ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t60372_ok : checkTreeNode 11 72 9 [5,1,0,3,0,2,0,0,4,7] [8] [] t60372 = true := by
  decide +kernel
def t30790 : CertTree := (.conflictDup 5 7 8 10)
theorem t30790_ok : checkTreeNode 11 72 8 [0,1,0,3,0,2,7,6,5,4] [] [] t30790 = true := by
  decide +kernel
def t30789 : CertTree := (.conflictDup 4 6 8 10)
theorem t30789_ok : checkTreeNode 11 72 8 [0,1,0,3,7,2,0,6,5,4] [] [] t30789 = true := by
  decide +kernel
def t30788 : CertTree := (.conflictDup 1 4 7 9)
theorem t30788_ok : checkTreeNode 11 72 8 [0,1,7,3,0,2,0,6,5,4] [] [] t30788 = true := by
  decide +kernel
def t30787 : CertTree := (.advance 0 2 t60409)
theorem t30787_ok : checkTreeNode 11 72 8 [7,1,0,3,0,2,0,6,5,4] [] [] t30787 = true := by
  dsimp only [t30787, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60409_ok]
  decide +kernel
def t30786 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30786_ok : checkTreeNode 11 72 8 [0,1,0,3,0,2,0,6,5,4] [7] [] t30786 = true := by
  decide +kernel
def t30785 : CertTree := (.branch false t60404 [(2,t60405),(4,t60406),(6,t60407),(7,t60408)])
theorem t30785_ok : checkTreeNode 11 72 8 [6,1,0,3,0,2,0,0,5,4] [] [] t30785 = true := by
  dsimp only [t30785, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60404_ok,t60405_ok,t60406_ok,t60407_ok,t60408_ok]
  decide +kernel
def t30784 : CertTree := (.dual 30 [(1,p 0x44729068a310b),(2,p 0x3c62905883109),(2,p 0x3452903863107),(1,p 0xa5285),(9,p 0x3)] [])
theorem t30784_ok : checkTreeNode 11 72 8 [0,1,0,3,0,2,7,5,6,4] [] [] t30784 = true := by
  decide +kernel
def t30783 : CertTree := (.conflictDup 3 5 8 10)
theorem t30783_ok : checkTreeNode 11 72 8 [0,1,0,3,7,2,0,5,6,4] [] [] t30783 = true := by
  decide +kernel
def t30782 : CertTree := (.conflictDup 2 4 8 10)
theorem t30782_ok : checkTreeNode 11 72 8 [0,1,7,3,0,2,0,5,6,4] [] [] t30782 = true := by
  decide +kernel
def t30781 : CertTree := (.advance 0 2 t60403)
theorem t30781_ok : checkTreeNode 11 72 8 [7,1,0,3,0,2,0,5,6,4] [] [] t30781 = true := by
  dsimp only [t30781, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60403_ok]
  decide +kernel
def t30780 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30780_ok : checkTreeNode 11 72 8 [0,1,0,3,0,2,0,5,6,4] [7] [] t30780 = true := by
  decide +kernel
def t30779 : CertTree := (.branch false t60398 [(2,t60399),(4,t60400),(6,t60401),(8,t60402)])
theorem t30779_ok : checkTreeNode 11 72 8 [6,1,0,3,0,2,0,5,0,4] [] [] t30779 = true := by
  dsimp only [t30779, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60398_ok,t60399_ok,t60400_ok,t60401_ok,t60402_ok]
  decide +kernel
def t30778 : CertTree := (.branch false t60393 [(2,t60394),(4,t60395),(6,t60396),(7,t60397)])
theorem t30778_ok : checkTreeNode 11 72 8 [5,1,0,3,0,2,0,0,7,4] [] [] t30778 = true := by
  dsimp only [t30778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60393_ok,t60394_ok,t60395_ok,t60396_ok,t60397_ok]
  decide +kernel
def t30777 : CertTree := (.branch false t60388 [(2,t60389),(4,t60390),(6,t60391),(8,t60392)])
theorem t30777_ok : checkTreeNode 11 72 8 [5,1,0,3,0,2,0,7,0,4] [] [] t30777 = true := by
  dsimp only [t30777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60388_ok,t60389_ok,t60390_ok,t60391_ok,t60392_ok]
  decide +kernel
def t30776 : CertTree := (.branch false t60383 [(2,t60384),(4,t60385),(7,t60386),(8,t60387)])
theorem t30776_ok : checkTreeNode 11 72 8 [5,1,0,3,0,2,7,0,0,4] [] [] t30776 = true := by
  dsimp only [t30776, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60383_ok,t60384_ok,t60385_ok,t60386_ok,t60387_ok]
  decide +kernel
def t30775 : CertTree := (.dual 9998 [(833,p 0xaaaa90730839439c834618830c2),(1389,p 0xaa239ce),(1111,p 0x9a239ce),(834,p 0x264210),(277,p 0x4a52)] [])
theorem t30775_ok : checkTreeNode 11 72 8 [5,1,0,3,7,2,0,0,0,4] [] [] t30775 = true := by
  decide +kernel
def t30774 : CertTree := (.dual 2 [(1,p 0x5513c7398314a)] [])
theorem t30774_ok : checkTreeNode 11 72 8 [5,1,7,3,0,2,0,0,0,4] [] [] t30774 = true := by
  decide +kernel
def t30773 : CertTree := (.dual 30 [(1,p 0x1555528e622394834518828c2),(2,p 0x1555520e61e31482c418820c2),(2,p 0x1554f1ce61a29481c318818c2),(1,p 0x14948739c294a)] [])
theorem t30773_ok : checkTreeNode 11 72 8 [5,1,0,3,0,2,0,0,0,4] [7] [] t30773 = true := by
  decide +kernel
def t30772 : CertTree := (.conflictDup 5 7 8 10)
theorem t30772_ok : checkTreeNode 11 72 8 [0,1,0,3,0,2,7,6,4,5] [] [] t30772 = true := by
  decide +kernel
def t30771 : CertTree := (.conflictDup 4 6 8 10)
theorem t30771_ok : checkTreeNode 11 72 8 [0,1,0,3,7,2,0,6,4,5] [] [] t30771 = true := by
  decide +kernel
def t30770 : CertTree := (.conflictDup 2 4 7 9)
theorem t30770_ok : checkTreeNode 11 72 8 [0,1,7,3,0,2,0,6,4,5] [] [] t30770 = true := by
  decide +kernel
def t30769 : CertTree := (.advance 0 2 t60382)
theorem t30769_ok : checkTreeNode 11 72 8 [7,1,0,3,0,2,0,6,4,5] [] [] t30769 = true := by
  dsimp only [t30769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60382_ok]
  decide +kernel
def t30768 : CertTree := (.dual 30 [(1,p 0x2a51cc44729068a310b),(2,p 0x2a41cc3c62905883109),(2,p 0x1e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t30768_ok : checkTreeNode 11 72 8 [0,1,0,3,0,2,0,6,4,5] [7] [] t30768 = true := by
  decide +kernel
def t30767 : CertTree := (.branch false t60377 [(2,t60378),(4,t60379),(6,t60380),(7,t60381)])
theorem t30767_ok : checkTreeNode 11 72 8 [6,1,0,3,0,2,0,0,4,5] [] [] t30767 = true := by
  dsimp only [t30767, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60377_ok,t60378_ok,t60379_ok,t60380_ok,t60381_ok]
  decide +kernel
def t30766 : CertTree := (.branch false t60372 [(2,t60373),(4,t60374),(6,t60375),(7,t60376)])
theorem t30766_ok : checkTreeNode 11 72 8 [5,1,0,3,0,2,0,0,4,7] [] [] t30766 = true := by
  dsimp only [t30766, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t60372_ok,t60373_ok,t60374_ok,t60375_ok,t60376_ok]
  decide +kernel
def t30765 : CertTree := (.dual 10003 [(417,p 0x15294914a41528e626414834618830c2),(416,p 0x15294914a41324e61e314824418820c2),(417,p 0x15294914a41120e61a314824418820c2)] [])
theorem t30765_ok : checkTreeNode 11 72 8 [5,1,0,3,0,2,0,7,4,0] [] [] t30765 = true := by
  decide +kernel
def t30764 : CertTree := (.dual 10003 [(213,p 0x1529492a520e29062239483c718830c2),(1064,p 0x1529492a4a0e25061e394824418820c2),(106,p 0x15294926420e21061a314824418820c2)] [])
theorem t30764_ok : checkTreeNode 11 72 8 [5,1,0,3,0,2,7,0,4,0] [] [] t30764 = true := by
  decide +kernel
def t30763 : CertTree := (.dual 9997 [(833,p 0x1529492aa92730939441c834618830c2),(834,p 0xa5284210)] [])
theorem t30763_ok : checkTreeNode 11 72 8 [5,1,0,3,7,2,0,0,4,0] [] [] t30763 = true := by
  decide +kernel
def t30762 : CertTree := (.dual 30 [(1,p 0x1529492aa9473111ca40c51852882942),(2,p 0x54a524aaa41cc3c62902946),(2,p 0x2a529254f1ce61a2948),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30762_ok : checkTreeNode 11 72 8 [5,1,7,3,0,2,0,0,4,0] [] [] t30762 = true := by
  decide +kernel
def t30761 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394834518828c2),(2,p 0x2a529255520e61e31482c418820c2),(2,p 0x2a529254f1ce61a29481c318818c2),(1,p 0xa94a48739c294a),(9,p 0x5294)] [])
theorem t30761_ok : checkTreeNode 11 72 8 [5,1,0,3,0,2,0,0,4,0] [7] [] t30761 = true := by
  decide +kernel
def t12790 : CertTree := (.branch false t30786 [(0,t30787),(2,t30788),(4,t30789),(6,t30790)])
theorem t12790_ok : checkTreeNode 11 72 7 [0,1,0,3,0,2,0,6,5,4] [] [] t12790 = true := by
  dsimp only [t12790, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30786_ok,t30787_ok,t30788_ok,t30789_ok,t30790_ok]
  decide +kernel
def t12789 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t12789_ok : checkTreeNode 11 72 7 [0,1,0,3,0,2,6,0,5,4] [] [] t12789 = true := by
  decide +kernel
def t12788 : CertTree := (.conflictDup 3 5 8 10)
theorem t12788_ok : checkTreeNode 11 72 7 [0,1,0,3,6,2,0,0,5,4] [] [] t12788 = true := by
  decide +kernel
def t12787 : CertTree := (.conflictDup 2 4 8 10)
theorem t12787_ok : checkTreeNode 11 72 7 [0,1,6,3,0,2,0,0,5,4] [] [] t12787 = true := by
  decide +kernel
def t12786 : CertTree := (.advance 0 2 t30785)
theorem t12786_ok : checkTreeNode 11 72 7 [6,1,0,3,0,2,0,0,5,4] [] [] t12786 = true := by
  dsimp only [t12786, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30785_ok]
  decide +kernel
def t12785 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12785_ok : checkTreeNode 11 72 7 [0,1,0,3,0,2,0,0,5,4] [6] [] t12785 = true := by
  decide +kernel
def t12784 : CertTree := (.branch false t30780 [(0,t30781),(2,t30782),(4,t30783),(6,t30784)])
theorem t12784_ok : checkTreeNode 11 72 7 [0,1,0,3,0,2,0,5,6,4] [] [] t12784 = true := by
  dsimp only [t12784, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30780_ok,t30781_ok,t30782_ok,t30783_ok,t30784_ok]
  decide +kernel
def t12783 : CertTree := (.dual 10004 [(179,p 0xa94940a49c524c44729068a310b),(535,p 0xa94940a49c524c4472905883109),(179,p 0x54a4a0524e3c62905883109),(536,p 0x54a4a0524e3c62904883109)] [])
theorem t12783_ok : checkTreeNode 11 72 7 [0,1,0,3,0,2,6,5,0,4] [] [] t12783 = true := by
  decide +kernel
def t12782 : CertTree := (.dual 10002 [(370,p 0xa94941524e610728839068c310d),(618,p 0xa94941520e60e728739058a310b),(308,p 0x1525280e7385),(679,p 0x29290e7385),(62,p 0x149485),(1296,p 0x129485)] [])
theorem t12782_ok : checkTreeNode 11 72 7 [0,1,0,3,6,2,0,5,0,4] [] [] t12782 = true := by
  decide +kernel
def t12781 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a30a510b),(2,p 0x54a4a0a90730f18a40a5189),(2,p 0x2a52503c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12781_ok : checkTreeNode 11 72 7 [0,1,6,3,0,2,0,5,0,4] [] [] t12781 = true := by
  decide +kernel
def t12780 : CertTree := (.advance 0 2 t30779)
theorem t12780_ok : checkTreeNode 11 72 7 [6,1,0,3,0,2,0,5,0,4] [] [] t12780 = true := by
  dsimp only [t12780, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30779_ok]
  decide +kernel
def t12779 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44729068a310b),(2,p 0x1529282a41cc3c62905883109),(2,p 0x1529281e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t12779_ok : checkTreeNode 11 72 7 [0,1,0,3,0,2,0,5,0,4] [6] [] t12779 = true := by
  decide +kernel
def t12778 : CertTree := (.branch false t30773 [(2,t30774),(4,t30775),(6,t30776),(7,t30777),(8,t30778)])
theorem t12778_ok : checkTreeNode 11 72 7 [5,1,0,3,0,2,0,0,0,4] [] [] t12778 = true := by
  dsimp only [t12778, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30773_ok,t30774_ok,t30775_ok,t30776_ok,t30777_ok,t30778_ok]
  decide +kernel
def t12777 : CertTree := (.branch false t30768 [(0,t30769),(2,t30770),(4,t30771),(6,t30772)])
theorem t12777_ok : checkTreeNode 11 72 7 [0,1,0,3,0,2,0,6,4,5] [] [] t12777 = true := by
  dsimp only [t12777, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30768_ok,t30769_ok,t30770_ok,t30771_ok,t30772_ok]
  decide +kernel
def t12776 : CertTree := (.dual 10000 [(556,p 0x54a41c520c3c729068c3109),(555,p 0x54a41c520c3c729058a3109),(2778,p 0x5)] [])
theorem t12776_ok : checkTreeNode 11 72 7 [0,1,0,3,0,2,6,0,4,5] [] [] t12776 = true := by
  decide +kernel
def t12775 : CertTree := (.conflictDup 3 5 8 10)
theorem t12775_ok : checkTreeNode 11 72 7 [0,1,0,3,6,2,0,0,4,5] [] [] t12775 = true := by
  decide +kernel
def t12774 : CertTree := (.conflictDup 2 4 8 10)
theorem t12774_ok : checkTreeNode 11 72 7 [0,1,6,3,0,2,0,0,4,5] [] [] t12774 = true := by
  decide +kernel
def t12773 : CertTree := (.advance 0 2 t30767)
theorem t12773_ok : checkTreeNode 11 72 7 [6,1,0,3,0,2,0,0,4,5] [] [] t12773 = true := by
  dsimp only [t12773, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30767_ok]
  decide +kernel
def t12772 : CertTree := (.dual 30 [(1,p 0xaaa51cc44729068a310b),(2,p 0xaaa41cc3c62905883109),(2,p 0xa9e39cc3452903863107),(1,p 0x1ce70a5285),(9,p 0x3)] [])
theorem t12772_ok : checkTreeNode 11 72 7 [0,1,0,3,0,2,0,0,4,5] [6] [] t12772 = true := by
  decide +kernel
def t12771 : CertTree := (.branch false t30761 [(2,t30762),(4,t30763),(6,t30764),(7,t30765),(9,t30766)])
theorem t12771_ok : checkTreeNode 11 72 7 [5,1,0,3,0,2,0,0,4,0] [] [] t12771 = true := by
  dsimp only [t12771, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30761_ok,t30762_ok,t30763_ok,t30764_ok,t30765_ok,t30766_ok]
  decide +kernel
def t4052 : CertTree := (.branch false t12785 [(0,t12786),(2,t12787),(4,t12788),(6,t12789),(7,t12790)])
theorem t4052_ok : checkTreeNode 11 72 6 [0,1,0,3,0,2,0,0,5,4] [] [] t4052 = true := by
  dsimp only [t4052, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12785_ok,t12786_ok,t12787_ok,t12788_ok,t12789_ok,t12790_ok]
  decide +kernel
def t4051 : CertTree := (.branch false t12779 [(0,t12780),(2,t12781),(4,t12782),(6,t12783),(8,t12784)])
theorem t4051_ok : checkTreeNode 11 72 6 [0,1,0,3,0,2,0,5,0,4] [] [] t4051 = true := by
  dsimp only [t4051, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12779_ok,t12780_ok,t12781_ok,t12782_ok,t12783_ok,t12784_ok]
  decide +kernel
def t4050 : CertTree := (.dual 9999 [(833,p 0x1554a41c520c3c729068c3109),(278,p 0x1554a41c520c3c72904883109),(1111,p 0x129485)] [])
theorem t4050_ok : checkTreeNode 11 72 6 [0,1,0,3,0,2,5,0,0,4] [] [] t4050 = true := by
  decide +kernel
def t4049 : CertTree := (.dual 9999 [(909,p 0x1555520e610728739068c310b),(1818,p 0x2a88e7385),(909,p 0x9908405)] [])
theorem t4049_ok : checkTreeNode 11 72 6 [0,1,0,3,5,2,0,0,0,4] [] [] t4049 = true := by
  decide +kernel
def t4048 : CertTree := (.dual 30 [(1,p 0x1555528e622394818a30a510b),(2,p 0xaaaa90730f18a40a5189),(2,p 0x5553c739868a5207),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t4048_ok : checkTreeNode 11 72 6 [0,1,5,3,0,2,0,0,0,4] [] [] t4048 = true := by
  decide +kernel
def t4047 : CertTree := (.advance 0 2 t12778)
theorem t4047_ok : checkTreeNode 11 72 6 [5,1,0,3,0,2,0,0,0,4] [] [] t4047 = true := by
  dsimp only [t4047, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12778_ok]
  decide +kernel
def t4046 : CertTree := (.dual 30 [(1,p 0x2aaaa51cc44729068a310b),(2,p 0x2aaaa41cc3c62905883109),(2,p 0x2aa9e39cc3452903863107),(1,p 0x52521ce70a5285),(9,p 0x3)] [])
theorem t4046_ok : checkTreeNode 11 72 6 [0,1,0,3,0,2,0,0,0,4] [5] [] t4046 = true := by
  decide +kernel
def t4045 : CertTree := (.branch false t12772 [(0,t12773),(2,t12774),(4,t12775),(6,t12776),(7,t12777)])
theorem t4045_ok : checkTreeNode 11 72 6 [0,1,0,3,0,2,0,0,4,5] [] [] t4045 = true := by
  dsimp only [t4045, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12772_ok,t12773_ok,t12774_ok,t12775_ok,t12776_ok,t12777_ok]
  decide +kernel
def t4044 : CertTree := (.dual 10006 [(455,p 0x2a529229482a51cc44829068c310d),(909,p 0x2a529229482641cc3462904883107),(1818,p 0x14a505),(909,p 0x14a503)] [])
theorem t4044_ok : checkTreeNode 11 72 6 [0,1,0,3,0,2,0,5,4,0] [] [] t4044 = true := by
  decide +kernel
def t4043 : CertTree := (.dual 8 [(1,p 0x2a529254a41c4a0c3c729058a3109),(2,p 0xa94a485)] [])
theorem t4043_ok : checkTreeNode 11 72 6 [0,1,0,3,0,2,5,0,4,0] [] [] t4043 = true := by
  decide +kernel
def t4042 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728739068a310b),(2,p 0x1529492aa9073073945883109),(2,p 0xa94a4953c73983863107),(1,p 0x1529490e7385),(9,p 0x14a503)] [])
theorem t4042_ok : checkTreeNode 11 72 6 [0,1,0,3,5,2,0,0,4,0] [] [] t4042 = true := by
  decide +kernel
def t4041 : CertTree := (.dual 30 [(1,p 0x2a529255528e622394818a30a510b),(2,p 0x1529492aa90730f18a40a5189),(2,p 0xa94a4953c739868a5207),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t4041_ok : checkTreeNode 11 72 6 [0,1,5,3,0,2,0,0,4,0] [] [] t4041 = true := by
  decide +kernel
def t4040 : CertTree := (.advance 0 2 t12771)
theorem t4040_ok : checkTreeNode 11 72 6 [5,1,0,3,0,2,0,0,4,0] [] [] t4040 = true := by
  dsimp only [t4040, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t12771_ok]
  decide +kernel
def t4039 : CertTree := (.dual 30 [(1,p 0x54a524aaa51cc44729068a310b),(2,p 0x54a524aaa41cc3c62905883109),(2,p 0x54a524a9e39cc3452903863107),(1,p 0x2a52921ce70a5285),(9,p 0x14a503)] [])
theorem t4039_ok : checkTreeNode 11 72 6 [0,1,0,3,0,2,0,0,4,0] [5] [] t4039 = true := by
  decide +kernel
def t955 : CertTree := (.dual 30 [(1,p 0xa94a49554a39889e68a310b),(2,p 0xa94a49554839879a5883109),(2,p 0xa94a4953c73986963863107),(1,p 0xa94a48739c5884205),(9,p 0x14a503)] [])
theorem t955_ok : checkTreeNode 11 72 5 [0,1,0,0,0,2,0,0,3,0] [4] [] t955 = true := by
  decide +kernel
def t938 : CertTree := (.branch false t4046 [(0,t4047),(2,t4048),(4,t4049),(6,t4050),(7,t4051),(8,t4052)])
theorem t938_ok : checkTreeNode 11 72 5 [0,1,0,3,0,2,0,0,0,4] [] [] t938 = true := by
  dsimp only [t938, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4046_ok,t4047_ok,t4048_ok,t4049_ok,t4050_ok,t4051_ok,t4052_ok]
  decide +kernel
def t937 : CertTree := (.branch false t4039 [(0,t4040),(2,t4041),(4,t4042),(6,t4043),(7,t4044),(9,t4045)])
theorem t937_ok : checkTreeNode 11 72 5 [0,1,0,3,0,2,0,0,4,0] [] [] t937 = true := by
  dsimp only [t937, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t4039_ok,t4040_ok,t4041_ok,t4042_ok,t4043_ok,t4044_ok,t4045_ok]
  decide +kernel
end Pure11L72
