import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t207237 : CertTree := (.conflictDup 1 3 8 10)
theorem t207237_ok : checkTreeNode 12 85 15 [3,1,14,13,5,6,10,12,8,7,2] [] [] t207237 = true := by
  decide +kernel
def t207236 : CertTree := (.dual 48 [(2,p 0x34518828c2),(1,p 0x2c418820c2),(2,p 0x24418820c2),(3,p 0x1c318818c2)] [])
theorem t207236_ok : checkTreeNode 12 85 15 [3,1,0,13,5,6,10,12,8,7,2] [14] [] t207236 = true := by
  decide +kernel
def t207235 : CertTree := (.conflictDup 4 7 7 10)
theorem t207235_ok : checkTreeNode 12 85 15 [3,1,12,0,5,6,14,8,10,7,2] [] [] t207235 = true := by
  decide +kernel
def t207234 : CertTree := (.conflictDup 3 5 8 11)
theorem t207234_ok : checkTreeNode 12 85 15 [3,1,12,14,5,6,0,8,10,7,2] [] [] t207234 = true := by
  decide +kernel
def t207233 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207233_ok : checkTreeNode 12 85 15 [3,1,12,0,5,6,0,8,10,7,2] [14] [] t207233 = true := by
  decide +kernel
def t207232 : CertTree := (.conflictDup 5 8 8 10)
theorem t207232_ok : checkTreeNode 12 85 15 [3,1,0,12,5,6,7,9,14,8,2] [] [] t207232 = true := by
  decide +kernel
def t207231 : CertTree := (.conflictDup 1 4 4 8)
theorem t207231_ok : checkTreeNode 12 85 15 [3,1,14,12,5,6,7,9,0,8,2] [] [] t207231 = true := by
  decide +kernel
def t207230 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t207230_ok : checkTreeNode 12 85 15 [3,1,0,12,5,6,7,9,0,8,2] [14] [] t207230 = true := by
  decide +kernel
def t199590 : CertTree := (.branch false t207236 [(2,t207237)])
theorem t199590_ok : checkTreeNode 12 85 14 [3,1,0,13,5,6,10,12,8,7,2] [] [] t199590 = true := by
  dsimp only [t199590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207236_ok,t207237_ok]
  decide +kernel
def t199589 : CertTree := (.conflictDup 0 3 8 11)
theorem t199589_ok : checkTreeNode 12 85 14 [3,1,13,0,5,6,10,12,8,7,2] [] [] t199589 = true := by
  decide +kernel
def t199588 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199588_ok : checkTreeNode 12 85 14 [3,1,0,0,5,6,10,12,8,7,2] [13] [] t199588 = true := by
  decide +kernel
def t199587 : CertTree := (.branch false t207233 [(3,t207234),(6,t207235)])
theorem t199587_ok : checkTreeNode 12 85 14 [3,1,12,0,5,6,0,8,10,7,2] [] [] t199587 = true := by
  dsimp only [t199587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207233_ok,t207234_ok,t207235_ok]
  decide +kernel
def t199586 : CertTree := (.conflictDup 4 7 7 9)
theorem t199586_ok : checkTreeNode 12 85 14 [3,1,0,12,5,6,10,8,13,7,2] [] [] t199586 = true := by
  decide +kernel
def t199585 : CertTree := (.conflictDup 0 4 4 8)
theorem t199585_ok : checkTreeNode 12 85 14 [3,1,13,12,5,6,10,8,0,7,2] [] [] t199585 = true := by
  decide +kernel
def t199584 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199584_ok : checkTreeNode 12 85 14 [3,1,0,12,5,6,10,8,0,7,2] [13] [] t199584 = true := by
  decide +kernel
def t199583 : CertTree := (.conflictDup 6 8 8 10)
theorem t199583_ok : checkTreeNode 12 85 14 [3,1,0,10,5,6,12,8,13,7,2] [] [] t199583 = true := by
  decide +kernel
def t199582 : CertTree := (.conflictDup 2 4 4 7)
theorem t199582_ok : checkTreeNode 12 85 14 [3,1,13,10,5,6,12,8,0,7,2] [] [] t199582 = true := by
  decide +kernel
def t199581 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199581_ok : checkTreeNode 12 85 14 [3,1,0,10,5,6,12,8,0,7,2] [13] [] t199581 = true := by
  decide +kernel
def t199580 : CertTree := (.conflictDup 3 6 7 9)
theorem t199580_ok : checkTreeNode 12 85 14 [3,1,0,12,5,6,8,10,13,7,2] [] [] t199580 = true := by
  decide +kernel
def t199579 : CertTree := (.conflictDup 1 3 5 7)
theorem t199579_ok : checkTreeNode 12 85 14 [3,1,13,12,5,6,8,10,0,7,2] [] [] t199579 = true := by
  decide +kernel
def t199578 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199578_ok : checkTreeNode 12 85 14 [3,1,0,12,5,6,8,10,0,7,2] [13] [] t199578 = true := by
  decide +kernel
def t199577 : CertTree := (.conflictDup 6 8 8 10)
theorem t199577_ok : checkTreeNode 12 85 14 [3,1,0,10,5,6,8,12,13,7,2] [] [] t199577 = true := by
  decide +kernel
def t199576 : CertTree := (.conflictDup 1 3 5 7)
theorem t199576_ok : checkTreeNode 12 85 14 [3,1,13,10,5,6,8,12,0,7,2] [] [] t199576 = true := by
  decide +kernel
def t199575 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199575_ok : checkTreeNode 12 85 14 [3,1,0,10,5,6,8,12,0,7,2] [13] [] t199575 = true := by
  decide +kernel
def t199574 : CertTree := (.conflictDup 3 6 7 10)
theorem t199574_ok : checkTreeNode 12 85 14 [3,1,0,13,5,6,12,9,7,8,2] [] [] t199574 = true := by
  decide +kernel
def t199573 : CertTree := (.conflictDup 0 3 8 11)
theorem t199573_ok : checkTreeNode 12 85 14 [3,1,13,0,5,6,12,9,7,8,2] [] [] t199573 = true := by
  decide +kernel
def t199572 : CertTree := (.dual 48 [(2,p 0xf34518828c2),(1,p 0xd2c418820c2),(2,p 0xd24418820c2),(3,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t199572_ok : checkTreeNode 12 85 14 [3,1,0,0,5,6,12,9,7,8,2] [13] [] t199572 = true := by
  decide +kernel
def t199571 : CertTree := (.conflictDup 5 7 7 9)
theorem t199571_ok : checkTreeNode 12 85 14 [3,1,0,9,5,6,13,12,7,8,2] [] [] t199571 = true := by
  decide +kernel
def t199570 : CertTree := (.conflictDup 0 3 8 11)
theorem t199570_ok : checkTreeNode 12 85 14 [3,1,13,9,5,6,0,12,7,8,2] [] [] t199570 = true := by
  decide +kernel
def t199569 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199569_ok : checkTreeNode 12 85 14 [3,1,0,9,5,6,0,12,7,8,2] [13] [] t199569 = true := by
  decide +kernel
def t199568 : CertTree := (.conflictDup 3 6 7 9)
theorem t199568_ok : checkTreeNode 12 85 14 [3,1,0,9,5,6,12,13,7,8,2] [] [] t199568 = true := by
  decide +kernel
def t199567 : CertTree := (.conflictDup 0 3 8 11)
theorem t199567_ok : checkTreeNode 12 85 14 [3,1,13,9,5,6,12,0,7,8,2] [] [] t199567 = true := by
  decide +kernel
def t199566 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t199566_ok : checkTreeNode 12 85 14 [3,1,0,9,5,6,12,0,7,8,2] [13] [] t199566 = true := by
  decide +kernel
def t199565 : CertTree := (.conflictDup 5 7 8 11)
theorem t199565_ok : checkTreeNode 12 85 14 [3,1,0,9,5,6,13,8,7,10,2] [] [] t199565 = true := by
  decide +kernel
def t199564 : CertTree := (.conflictDup 0 3 8 10)
theorem t199564_ok : checkTreeNode 12 85 14 [3,1,13,9,5,6,0,8,7,10,2] [] [] t199564 = true := by
  decide +kernel
def t199563 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t199563_ok : checkTreeNode 12 85 14 [3,1,0,9,5,6,0,8,7,10,2] [13] [] t199563 = true := by
  decide +kernel
def t199562 : CertTree := (.conflictDup 3 6 8 11)
theorem t199562_ok : checkTreeNode 12 85 14 [3,1,0,12,5,6,9,7,13,8,2] [] [] t199562 = true := by
  decide +kernel
def t199561 : CertTree := (.conflictDup 0 3 3 5)
theorem t199561_ok : checkTreeNode 12 85 14 [3,1,13,12,5,6,9,7,0,8,2] [] [] t199561 = true := by
  decide +kernel
def t199560 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199560_ok : checkTreeNode 12 85 14 [3,1,0,12,5,6,9,7,0,8,2] [13] [] t199560 = true := by
  decide +kernel
def t199559 : CertTree := (.conflictDup 4 7 8 11)
theorem t199559_ok : checkTreeNode 12 85 14 [3,1,0,9,5,6,12,7,13,8,2] [] [] t199559 = true := by
  decide +kernel
def t199558 : CertTree := (.conflictDup 1 4 4 7)
theorem t199558_ok : checkTreeNode 12 85 14 [3,1,13,9,5,6,12,7,0,8,2] [] [] t199558 = true := by
  decide +kernel
def t199557 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t199557_ok : checkTreeNode 12 85 14 [3,1,0,9,5,6,12,7,0,8,2] [13] [] t199557 = true := by
  decide +kernel
def t199556 : CertTree := (.branch false t207230 [(2,t207231),(8,t207232)])
theorem t199556_ok : checkTreeNode 12 85 14 [3,1,0,12,5,6,7,9,0,8,2] [] [] t199556 = true := by
  dsimp only [t199556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207230_ok,t207231_ok,t207232_ok]
  decide +kernel
def t182267 : CertTree := (.conflictDup 5 7 7 9)
theorem t182267_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,12,10,8,7,2] [] [] t182267 = true := by
  decide +kernel
def t182266 : CertTree := (.conflictDup 3 5 8 11)
theorem t182266_ok : checkTreeNode 12 85 13 [3,1,0,12,5,6,0,10,8,7,2] [] [] t182266 = true := by
  decide +kernel
def t182265 : CertTree := (.dual 2 [(1,p 0x3c73982908)] [])
theorem t182265_ok : checkTreeNode 12 85 13 [3,1,12,0,5,6,0,10,8,7,2] [] [] t182265 = true := by
  decide +kernel
def t182264 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182264_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,0,10,8,7,2] [12] [] t182264 = true := by
  decide +kernel
def t182263 : CertTree := (.branch false t199588 [(2,t199589),(3,t199590)])
theorem t182263_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,10,12,8,7,2] [] [] t182263 = true := by
  dsimp only [t182263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199588_ok,t199589_ok,t199590_ok]
  decide +kernel
def t182262 : CertTree := (.conflictDup 3 5 8 11)
theorem t182262_ok : checkTreeNode 12 85 13 [3,1,0,12,5,6,10,0,8,7,2] [] [] t182262 = true := by
  decide +kernel
def t182261 : CertTree := (.conflictDup 0 3 5 7)
theorem t182261_ok : checkTreeNode 12 85 13 [3,1,12,0,5,6,10,0,8,7,2] [] [] t182261 = true := by
  decide +kernel
def t182260 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t182260_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,10,0,8,7,2] [12] [] t182260 = true := by
  decide +kernel
def t182259 : CertTree := (.conflictDup 5 7 7 9)
theorem t182259_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,12,8,10,7,2] [] [] t182259 = true := by
  decide +kernel
def t182258 : CertTree := (.conflictDup 3 5 8 10)
theorem t182258_ok : checkTreeNode 12 85 13 [3,1,0,12,5,6,0,8,10,7,2] [] [] t182258 = true := by
  decide +kernel
def t182257 : CertTree := (.advance 1 3 t199587)
theorem t182257_ok : checkTreeNode 12 85 13 [3,1,12,0,5,6,0,8,10,7,2] [] [] t182257 = true := by
  dsimp only [t182257, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199587_ok]
  decide +kernel
def t182256 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182256_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,0,8,10,7,2] [12] [] t182256 = true := by
  decide +kernel
def t182255 : CertTree := (.conflictDup 4 7 8 11)
theorem t182255_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,10,8,12,7,2] [] [] t182255 = true := by
  decide +kernel
def t182254 : CertTree := (.branch false t199584 [(2,t199585),(8,t199586)])
theorem t182254_ok : checkTreeNode 12 85 13 [3,1,0,12,5,6,10,8,0,7,2] [] [] t182254 = true := by
  dsimp only [t182254, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199584_ok,t199585_ok,t199586_ok]
  decide +kernel
def t182253 : CertTree := (.conflictDup 0 3 5 7)
theorem t182253_ok : checkTreeNode 12 85 13 [3,1,12,0,5,6,10,8,0,7,2] [] [] t182253 = true := by
  decide +kernel
def t182252 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182252_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,10,8,0,7,2] [12] [] t182252 = true := by
  decide +kernel
def t182251 : CertTree := (.conflictDup 3 6 8 11)
theorem t182251_ok : checkTreeNode 12 85 13 [3,1,0,10,5,6,0,8,12,7,2] [] [] t182251 = true := by
  decide +kernel
def t182250 : CertTree := (.branch false t199581 [(2,t199582),(8,t199583)])
theorem t182250_ok : checkTreeNode 12 85 13 [3,1,0,10,5,6,12,8,0,7,2] [] [] t182250 = true := by
  dsimp only [t182250, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199581_ok,t199582_ok,t199583_ok]
  decide +kernel
def t182249 : CertTree := (.dual 10002 [(714,p 0x5cb4a0992730839439c8),(715,p 0x2e5a5044839839ca)] [])
theorem t182249_ok : checkTreeNode 12 85 13 [3,1,12,10,5,6,0,8,0,7,2] [] [] t182249 = true := by
  decide +kernel
def t182248 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182248_ok : checkTreeNode 12 85 13 [3,1,0,10,5,6,0,8,0,7,2] [12] [] t182248 = true := by
  decide +kernel
def t182247 : CertTree := (.conflictDup 4 7 8 10)
theorem t182247_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,8,10,12,7,2] [] [] t182247 = true := by
  decide +kernel
def t182246 : CertTree := (.branch false t199578 [(2,t199579),(8,t199580)])
theorem t182246_ok : checkTreeNode 12 85 13 [3,1,0,12,5,6,8,10,0,7,2] [] [] t182246 = true := by
  dsimp only [t182246, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199578_ok,t199579_ok,t199580_ok]
  decide +kernel
def t182245 : CertTree := (.dual 2 [(1,p 0x94a42908),(1,p 0x4a52)] [])
theorem t182245_ok : checkTreeNode 12 85 13 [3,1,12,0,5,6,8,10,0,7,2] [] [] t182245 = true := by
  decide +kernel
def t182244 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182244_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,8,10,0,7,2] [12] [] t182244 = true := by
  decide +kernel
def t182243 : CertTree := (.conflictDup 3 6 8 11)
theorem t182243_ok : checkTreeNode 12 85 13 [3,1,0,10,5,6,8,0,12,7,2] [] [] t182243 = true := by
  decide +kernel
def t182242 : CertTree := (.branch false t199575 [(2,t199576),(8,t199577)])
theorem t182242_ok : checkTreeNode 12 85 13 [3,1,0,10,5,6,8,12,0,7,2] [] [] t182242 = true := by
  dsimp only [t182242, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199575_ok,t199576_ok,t199577_ok]
  decide +kernel
def t182241 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a),(1,p 0x175c941c420c),(2,p 0x175c841c420c),(3,p 0xba2420e),(1,p 0x4210)] [])
theorem t182241_ok : checkTreeNode 12 85 13 [3,1,12,10,5,6,8,0,0,7,2] [] [] t182241 = true := by
  decide +kernel
def t182240 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182240_ok : checkTreeNode 12 85 13 [3,1,0,10,5,6,8,0,0,7,2] [12] [] t182240 = true := by
  decide +kernel
def t182239 : CertTree := (.conflictDup 3 6 8 10)
theorem t182239_ok : checkTreeNode 12 85 13 [3,1,0,8,5,6,0,10,12,7,2] [] [] t182239 = true := by
  decide +kernel
def t182238 : CertTree := (.dual 9998 [(833,p 0x5cb4a04a4e34618830c2),(4167,p 0x4a52)] [])
theorem t182238_ok : checkTreeNode 12 85 13 [3,1,0,8,5,6,12,10,0,7,2] [] [] t182238 = true := by
  decide +kernel
def t182237 : CertTree := (.conflictDup 1 3 3 5)
theorem t182237_ok : checkTreeNode 12 85 13 [3,1,12,8,5,6,0,10,0,7,2] [] [] t182237 = true := by
  decide +kernel
def t182236 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182236_ok : checkTreeNode 12 85 13 [3,1,0,8,5,6,0,10,0,7,2] [12] [] t182236 = true := by
  decide +kernel
def t182235 : CertTree := (.conflictDup 4 7 8 11)
theorem t182235_ok : checkTreeNode 12 85 13 [3,1,0,8,5,6,10,0,12,7,2] [] [] t182235 = true := by
  decide +kernel
def t182234 : CertTree := (.dual 9998 [(833,p 0x5cb4a04a4e34618830c2),(4167,p 0x4a52)] [])
theorem t182234_ok : checkTreeNode 12 85 13 [3,1,0,8,5,6,10,12,0,7,2] [] [] t182234 = true := by
  decide +kernel
def t182233 : CertTree := (.conflictDup 0 3 5 7)
theorem t182233_ok : checkTreeNode 12 85 13 [3,1,12,8,5,6,10,0,0,7,2] [] [] t182233 = true := by
  decide +kernel
def t182232 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182232_ok : checkTreeNode 12 85 13 [3,1,0,8,5,6,10,0,0,7,2] [12] [] t182232 = true := by
  decide +kernel
def t182231 : CertTree := (.branch false t199572 [(2,t199573),(3,t199574)])
theorem t182231_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,12,9,7,8,2] [] [] t182231 = true := by
  dsimp only [t182231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199572_ok,t199573_ok,t199574_ok]
  decide +kernel
def t182230 : CertTree := (.conflictDup 3 5 8 11)
theorem t182230_ok : checkTreeNode 12 85 13 [3,1,0,12,5,6,0,9,7,8,2] [] [] t182230 = true := by
  decide +kernel
def t182229 : CertTree := (.conflictDup 0 3 7 9)
theorem t182229_ok : checkTreeNode 12 85 13 [3,1,12,0,5,6,0,9,7,8,2] [] [] t182229 = true := by
  decide +kernel
def t182228 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182228_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,0,9,7,8,2] [12] [] t182228 = true := by
  decide +kernel
def t182227 : CertTree := (.branch false t199569 [(2,t199570),(6,t199571)])
theorem t182227_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,0,12,7,8,2] [] [] t182227 = true := by
  dsimp only [t182227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199569_ok,t199570_ok,t199571_ok]
  decide +kernel
def t182226 : CertTree := (.branch false t199566 [(2,t199567),(7,t199568)])
theorem t182226_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,12,0,7,8,2] [] [] t182226 = true := by
  dsimp only [t182226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199566_ok,t199567_ok,t199568_ok]
  decide +kernel
def t182225 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c8),(1,p 0x174c839839ca),(2,p 0x1744839839ca),(3,p 0x8a239cc),(1,p 0x2239ce)] [])
theorem t182225_ok : checkTreeNode 12 85 13 [3,1,12,9,5,6,0,0,7,8,2] [] [] t182225 = true := by
  decide +kernel
def t182224 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t182224_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,0,0,7,8,2] [12] [] t182224 = true := by
  decide +kernel
def t182223 : CertTree := (.branch false t199563 [(2,t199564),(6,t199565)])
theorem t182223_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,0,8,7,10,2] [] [] t182223 = true := by
  dsimp only [t182223, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199563_ok,t199564_ok,t199565_ok]
  decide +kernel
def t182222 : CertTree := (.conflictDup 6 8 8 11)
theorem t182222_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,12,7,9,8,2] [] [] t182222 = true := by
  decide +kernel
def t182221 : CertTree := (.conflictDup 3 5 8 10)
theorem t182221_ok : checkTreeNode 12 85 13 [3,1,0,12,5,6,0,7,9,8,2] [] [] t182221 = true := by
  decide +kernel
def t182220 : CertTree := (.conflictDup 0 3 7 9)
theorem t182220_ok : checkTreeNode 12 85 13 [3,1,12,0,5,6,0,7,9,8,2] [] [] t182220 = true := by
  decide +kernel
def t182219 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t182219_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,0,7,9,8,2] [12] [] t182219 = true := by
  decide +kernel
def t182218 : CertTree := (.conflictDup 5 8 8 11)
theorem t182218_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,9,7,12,8,2] [] [] t182218 = true := by
  decide +kernel
def t182217 : CertTree := (.branch false t199560 [(2,t199561),(8,t199562)])
theorem t182217_ok : checkTreeNode 12 85 13 [3,1,0,12,5,6,9,7,0,8,2] [] [] t182217 = true := by
  dsimp only [t182217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199560_ok,t199561_ok,t199562_ok]
  decide +kernel
def t182216 : CertTree := (.conflictDup 0 3 6 8)
theorem t182216_ok : checkTreeNode 12 85 13 [3,1,12,0,5,6,9,7,0,8,2] [] [] t182216 = true := by
  decide +kernel
def t182215 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182215_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,9,7,0,8,2] [12] [] t182215 = true := by
  decide +kernel
def t182214 : CertTree := (.conflictDup 3 6 8 10)
theorem t182214_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,0,7,12,8,2] [] [] t182214 = true := by
  decide +kernel
def t182213 : CertTree := (.branch false t199557 [(2,t199558),(8,t199559)])
theorem t182213_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,12,7,0,8,2] [] [] t182213 = true := by
  dsimp only [t182213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199557_ok,t199558_ok,t199559_ok]
  decide +kernel
def t182212 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t182212_ok : checkTreeNode 12 85 13 [3,1,12,9,5,6,0,7,0,8,2] [] [] t182212 = true := by
  decide +kernel
def t182211 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t182211_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,0,7,0,8,2] [12] [] t182211 = true := by
  decide +kernel
def t182210 : CertTree := (.conflictDup 5 8 8 11)
theorem t182210_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,7,9,12,8,2] [] [] t182210 = true := by
  decide +kernel
def t182209 : CertTree := (.advance 5 7 t199556)
theorem t182209_ok : checkTreeNode 12 85 13 [3,1,0,12,5,6,7,9,0,8,2] [] [] t182209 = true := by
  dsimp only [t182209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t199556_ok]
  decide +kernel
def t182208 : CertTree := (.conflictDup 0 3 6 8)
theorem t182208_ok : checkTreeNode 12 85 13 [3,1,12,0,5,6,7,9,0,8,2] [] [] t182208 = true := by
  decide +kernel
def t182207 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t182207_ok : checkTreeNode 12 85 13 [3,1,0,0,5,6,7,9,0,8,2] [12] [] t182207 = true := by
  decide +kernel
def t182206 : CertTree := (.conflictDup 3 6 8 10)
theorem t182206_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,7,0,12,8,2] [] [] t182206 = true := by
  decide +kernel
def t182205 : CertTree := (.dual 9998 [(833,p 0xb96940949c4a4c34618830c2),(3334,p 0x4a52)] [])
theorem t182205_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,7,12,0,8,2] [] [] t182205 = true := by
  decide +kernel
def t182204 : CertTree := (.conflictDup 1 3 5 7)
theorem t182204_ok : checkTreeNode 12 85 13 [3,1,12,9,5,6,7,0,0,8,2] [] [] t182204 = true := by
  decide +kernel
def t182203 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t182203_ok : checkTreeNode 12 85 13 [3,1,0,9,5,6,7,0,0,8,2] [12] [] t182203 = true := by
  decide +kernel
def t151810 : CertTree := (.branch false t182264 [(2,t182265),(3,t182266),(6,t182267)])
theorem t151810_ok : checkTreeNode 12 85 12 [3,1,0,0,5,6,0,10,8,7,2] [] [] t151810 = true := by
  dsimp only [t151810, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182264_ok,t182265_ok,t182266_ok,t182267_ok]
  decide +kernel
def t151809 : CertTree := (.branch false t182260 [(2,t182261),(3,t182262),(7,t182263)])
theorem t151809_ok : checkTreeNode 12 85 12 [3,1,0,0,5,6,10,0,8,7,2] [] [] t151809 = true := by
  dsimp only [t151809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182260_ok,t182261_ok,t182262_ok,t182263_ok]
  decide +kernel
def t151808 : CertTree := (.branch false t182256 [(2,t182257),(3,t182258),(6,t182259)])
theorem t151808_ok : checkTreeNode 12 85 12 [3,1,0,0,5,6,0,8,10,7,2] [] [] t151808 = true := by
  dsimp only [t151808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182256_ok,t182257_ok,t182258_ok,t182259_ok]
  decide +kernel
def t151807 : CertTree := (.branch false t182252 [(2,t182253),(3,t182254),(8,t182255)])
theorem t151807_ok : checkTreeNode 12 85 12 [3,1,0,0,5,6,10,8,0,7,2] [] [] t151807 = true := by
  dsimp only [t151807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182252_ok,t182253_ok,t182254_ok,t182255_ok]
  decide +kernel
def t151806 : CertTree := (.branch false t182248 [(2,t182249),(6,t182250),(8,t182251)])
theorem t151806_ok : checkTreeNode 12 85 12 [3,1,0,10,5,6,0,8,0,7,2] [] [] t151806 = true := by
  dsimp only [t151806, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182248_ok,t182249_ok,t182250_ok,t182251_ok]
  decide +kernel
def t151805 : CertTree := (.branch false t182244 [(2,t182245),(3,t182246),(8,t182247)])
theorem t151805_ok : checkTreeNode 12 85 12 [3,1,0,0,5,6,8,10,0,7,2] [] [] t151805 = true := by
  dsimp only [t151805, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182244_ok,t182245_ok,t182246_ok,t182247_ok]
  decide +kernel
def t151804 : CertTree := (.branch false t182240 [(2,t182241),(7,t182242),(8,t182243)])
theorem t151804_ok : checkTreeNode 12 85 12 [3,1,0,10,5,6,8,0,0,7,2] [] [] t151804 = true := by
  dsimp only [t151804, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182240_ok,t182241_ok,t182242_ok,t182243_ok]
  decide +kernel
def t151803 : CertTree := (.branch false t182236 [(2,t182237),(6,t182238),(8,t182239)])
theorem t151803_ok : checkTreeNode 12 85 12 [3,1,0,8,5,6,0,10,0,7,2] [] [] t151803 = true := by
  dsimp only [t151803, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182236_ok,t182237_ok,t182238_ok,t182239_ok]
  decide +kernel
def t151802 : CertTree := (.branch false t182232 [(2,t182233),(7,t182234),(8,t182235)])
theorem t151802_ok : checkTreeNode 12 85 12 [3,1,0,8,5,6,10,0,0,7,2] [] [] t151802 = true := by
  dsimp only [t151802, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182232_ok,t182233_ok,t182234_ok,t182235_ok]
  decide +kernel
def t151801 : CertTree := (.branch false t182228 [(2,t182229),(3,t182230),(6,t182231)])
theorem t151801_ok : checkTreeNode 12 85 12 [3,1,0,0,5,6,0,9,7,8,2] [] [] t151801 = true := by
  dsimp only [t151801, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182228_ok,t182229_ok,t182230_ok,t182231_ok]
  decide +kernel
def t151800 : CertTree := (.branch false t182224 [(2,t182225),(6,t182226),(7,t182227)])
theorem t151800_ok : checkTreeNode 12 85 12 [3,1,0,9,5,6,0,0,7,8,2] [] [] t151800 = true := by
  dsimp only [t151800, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182224_ok,t182225_ok,t182226_ok,t182227_ok]
  decide +kernel
def t151799 : CertTree := (.advance 9 11 t182223)
theorem t151799_ok : checkTreeNode 12 85 12 [3,1,0,9,5,6,0,8,7,10,2] [] [] t151799 = true := by
  dsimp only [t151799, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182223_ok]
  decide +kernel
def t151798 : CertTree := (.branch false t182219 [(2,t182220),(3,t182221),(6,t182222)])
theorem t151798_ok : checkTreeNode 12 85 12 [3,1,0,0,5,6,0,7,9,8,2] [] [] t151798 = true := by
  dsimp only [t151798, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182219_ok,t182220_ok,t182221_ok,t182222_ok]
  decide +kernel
def t151797 : CertTree := (.branch false t182215 [(2,t182216),(3,t182217),(8,t182218)])
theorem t151797_ok : checkTreeNode 12 85 12 [3,1,0,0,5,6,9,7,0,8,2] [] [] t151797 = true := by
  dsimp only [t151797, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182215_ok,t182216_ok,t182217_ok,t182218_ok]
  decide +kernel
def t151796 : CertTree := (.branch false t182211 [(2,t182212),(6,t182213),(8,t182214)])
theorem t151796_ok : checkTreeNode 12 85 12 [3,1,0,9,5,6,0,7,0,8,2] [] [] t151796 = true := by
  dsimp only [t151796, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182211_ok,t182212_ok,t182213_ok,t182214_ok]
  decide +kernel
def t151795 : CertTree := (.branch false t182207 [(2,t182208),(3,t182209),(8,t182210)])
theorem t151795_ok : checkTreeNode 12 85 12 [3,1,0,0,5,6,7,9,0,8,2] [] [] t151795 = true := by
  dsimp only [t151795, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182207_ok,t182208_ok,t182209_ok,t182210_ok]
  decide +kernel
def t151794 : CertTree := (.branch false t182203 [(2,t182204),(7,t182205),(8,t182206)])
theorem t151794_ok : checkTreeNode 12 85 12 [3,1,0,9,5,6,7,0,0,8,2] [] [] t151794 = true := by
  dsimp only [t151794, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t182203_ok,t182204_ok,t182205_ok,t182206_ok]
  decide +kernel
def t112130 : CertTree := (.advance 4 6 t151810)
theorem t112130_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,0,10,8,7,2] [] [] t112130 = true := by
  dsimp only [t112130, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151810_ok]
  decide +kernel
def t112129 : CertTree := (.advance 4 6 t151809)
theorem t112129_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,10,0,8,7,2] [] [] t112129 = true := by
  dsimp only [t112129, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151809_ok]
  decide +kernel
def t112128 : CertTree := (.conflictDup 3 5 8 10)
theorem t112128_ok : checkTreeNode 12 85 11 [3,1,0,10,5,6,0,0,8,7,2] [] [] t112128 = true := by
  decide +kernel
def t112127 : CertTree := (.conflictDup 1 3 4 6)
theorem t112127_ok : checkTreeNode 12 85 11 [3,1,10,0,5,6,0,0,8,7,2] [] [] t112127 = true := by
  decide +kernel
def t112126 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t112126_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,0,0,8,7,2] [10] [] t112126 = true := by
  decide +kernel
def t112125 : CertTree := (.advance 4 6 t151808)
theorem t112125_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,0,8,10,7,2] [] [] t112125 = true := by
  dsimp only [t112125, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151808_ok]
  decide +kernel
def t112124 : CertTree := (.advance 4 6 t151807)
theorem t112124_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,10,8,0,7,2] [] [] t112124 = true := by
  dsimp only [t112124, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151807_ok]
  decide +kernel
def t112123 : CertTree := (.advance 4 6 t151806)
theorem t112123_ok : checkTreeNode 12 85 11 [3,1,0,10,5,6,0,8,0,7,2] [] [] t112123 = true := by
  dsimp only [t112123, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151806_ok]
  decide +kernel
def t112122 : CertTree := (.conflictDup 1 3 4 6)
theorem t112122_ok : checkTreeNode 12 85 11 [3,1,10,0,5,6,0,8,0,7,2] [] [] t112122 = true := by
  decide +kernel
def t112121 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t112121_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,0,8,0,7,2] [10] [] t112121 = true := by
  decide +kernel
def t112120 : CertTree := (.conflictDup 4 7 8 11)
theorem t112120_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,8,0,10,7,2] [] [] t112120 = true := by
  decide +kernel
def t112119 : CertTree := (.advance 4 6 t151805)
theorem t112119_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,8,10,0,7,2] [] [] t112119 = true := by
  dsimp only [t112119, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151805_ok]
  decide +kernel
def t112118 : CertTree := (.advance 4 6 t151804)
theorem t112118_ok : checkTreeNode 12 85 11 [3,1,0,10,5,6,8,0,0,7,2] [] [] t112118 = true := by
  dsimp only [t112118, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151804_ok]
  decide +kernel
def t112117 : CertTree := (.conflictDup 0 3 5 7)
theorem t112117_ok : checkTreeNode 12 85 11 [3,1,10,0,5,6,8,0,0,7,2] [] [] t112117 = true := by
  decide +kernel
def t112116 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t112116_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,8,0,0,7,2] [10] [] t112116 = true := by
  decide +kernel
def t112115 : CertTree := (.conflictDup 3 6 8 11)
theorem t112115_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,0,0,10,7,2] [] [] t112115 = true := by
  decide +kernel
def t112114 : CertTree := (.advance 4 6 t151803)
theorem t112114_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,0,10,0,7,2] [] [] t112114 = true := by
  dsimp only [t112114, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151803_ok]
  decide +kernel
def t112113 : CertTree := (.advance 4 6 t151802)
theorem t112113_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,10,0,0,7,2] [] [] t112113 = true := by
  dsimp only [t112113, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151802_ok]
  decide +kernel
def t112112 : CertTree := (.conflictDup 1 3 4 6)
theorem t112112_ok : checkTreeNode 12 85 11 [3,1,10,8,5,6,0,0,0,7,2] [] [] t112112 = true := by
  decide +kernel
def t112111 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t112111_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,0,0,0,7,2] [10] [] t112111 = true := by
  decide +kernel
def t112110 : CertTree := (.advance 4 6 t151801)
theorem t112110_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,0,9,7,8,2] [] [] t112110 = true := by
  dsimp only [t112110, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151801_ok]
  decide +kernel
def t112109 : CertTree := (.advance 4 6 t151800)
theorem t112109_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,0,0,7,8,2] [] [] t112109 = true := by
  dsimp only [t112109, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151800_ok]
  decide +kernel
def t112108 : CertTree := (.advance 4 6 t151799)
theorem t112108_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,0,8,7,10,2] [] [] t112108 = true := by
  dsimp only [t112108, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151799_ok]
  decide +kernel
def t112107 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112107_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,10,8,7,0,2] [] [] t112107 = true := by
  decide +kernel
def t112106 : CertTree := (.conflictDup 1 3 4 6)
theorem t112106_ok : checkTreeNode 12 85 11 [3,1,10,9,5,6,0,8,7,0,2] [] [] t112106 = true := by
  decide +kernel
def t112105 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112105_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,0,8,7,0,2] [10] [] t112105 = true := by
  decide +kernel
def t112104 : CertTree := (.conflictDup 3 6 8 11)
theorem t112104_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,0,9,7,10,2] [] [] t112104 = true := by
  decide +kernel
def t112103 : CertTree := (.conflictDup 5 7 7 9)
theorem t112103_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,10,9,7,0,2] [] [] t112103 = true := by
  decide +kernel
def t112102 : CertTree := (.conflictDup 1 3 4 6)
theorem t112102_ok : checkTreeNode 12 85 11 [3,1,10,8,5,6,0,9,7,0,2] [] [] t112102 = true := by
  decide +kernel
def t112101 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112101_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,0,9,7,0,2] [10] [] t112101 = true := by
  decide +kernel
def t112100 : CertTree := (.conflictDup 3 6 8 11)
theorem t112100_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,9,0,7,10,2] [] [] t112100 = true := by
  decide +kernel
def t112099 : CertTree := (.conflictDup 3 6 6 8)
theorem t112099_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,9,10,7,0,2] [] [] t112099 = true := by
  decide +kernel
def t112098 : CertTree := (.conflictDup 1 3 4 6)
theorem t112098_ok : checkTreeNode 12 85 11 [3,1,10,8,5,6,9,0,7,0,2] [] [] t112098 = true := by
  decide +kernel
def t112097 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112097_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,9,0,7,0,2] [10] [] t112097 = true := by
  decide +kernel
def t112096 : CertTree := (.advance 4 6 t151798)
theorem t112096_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,0,7,9,8,2] [] [] t112096 = true := by
  dsimp only [t112096, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151798_ok]
  decide +kernel
def t112095 : CertTree := (.advance 4 6 t151797)
theorem t112095_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,9,7,0,8,2] [] [] t112095 = true := by
  dsimp only [t112095, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151797_ok]
  decide +kernel
def t112094 : CertTree := (.advance 4 6 t151796)
theorem t112094_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,0,7,0,8,2] [] [] t112094 = true := by
  dsimp only [t112094, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151796_ok]
  decide +kernel
def t112093 : CertTree := (.conflictDup 3 6 8 11)
theorem t112093_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,0,7,8,10,2] [] [] t112093 = true := by
  decide +kernel
def t112092 : CertTree := (.dual 48 [(2,p 0xb96a48b5205a8e34518828c2),(1,p 0x5cb5245a902c418820c2),(2,p 0x5cb5245a9024418820c2),(3,p 0x2e5a921c318818c2),(1,p 0x5a94)] [])
theorem t112092_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,10,7,8,0,2] [] [] t112092 = true := by
  decide +kernel
def t112091 : CertTree := (.conflictDup 1 3 4 6)
theorem t112091_ok : checkTreeNode 12 85 11 [3,1,10,9,5,6,0,7,8,0,2] [] [] t112091 = true := by
  decide +kernel
def t112090 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112090_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,0,7,8,0,2] [10] [] t112090 = true := by
  decide +kernel
def t112089 : CertTree := (.conflictDup 3 6 8 10)
theorem t112089_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,0,7,9,10,2] [] [] t112089 = true := by
  decide +kernel
def t112088 : CertTree := (.conflictDup 5 7 7 9)
theorem t112088_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,10,7,9,0,2] [] [] t112088 = true := by
  decide +kernel
def t112087 : CertTree := (.conflictDup 1 3 4 6)
theorem t112087_ok : checkTreeNode 12 85 11 [3,1,10,8,5,6,0,7,9,0,2] [] [] t112087 = true := by
  decide +kernel
def t112086 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t112086_ok : checkTreeNode 12 85 11 [3,1,0,8,5,6,0,7,9,0,2] [10] [] t112086 = true := by
  decide +kernel
def t112085 : CertTree := (.advance 4 6 t151795)
theorem t112085_ok : checkTreeNode 12 85 11 [3,1,0,0,5,6,7,9,0,8,2] [] [] t112085 = true := by
  dsimp only [t112085, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151795_ok]
  decide +kernel
def t112084 : CertTree := (.advance 4 6 t151794)
theorem t112084_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,7,0,0,8,2] [] [] t112084 = true := by
  dsimp only [t112084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t151794_ok]
  decide +kernel
def t112083 : CertTree := (.conflictDup 3 6 8 11)
theorem t112083_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,7,0,8,10,2] [] [] t112083 = true := by
  decide +kernel
def t112082 : CertTree := (.conflictDup 4 7 7 9)
theorem t112082_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,7,10,8,0,2] [] [] t112082 = true := by
  decide +kernel
def t112081 : CertTree := (.conflictDup 1 3 4 6)
theorem t112081_ok : checkTreeNode 12 85 11 [3,1,10,9,5,6,7,0,8,0,2] [] [] t112081 = true := by
  decide +kernel
def t112080 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t112080_ok : checkTreeNode 12 85 11 [3,1,0,9,5,6,7,0,8,0,2] [10] [] t112080 = true := by
  decide +kernel
def t73625 : CertTree := (.branch false t112126 [(2,t112127),(3,t112128),(6,t112129),(7,t112130)])
theorem t73625_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,0,8,7,2] [] [] t73625 = true := by
  dsimp only [t73625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112126_ok,t112127_ok,t112128_ok,t112129_ok,t112130_ok]
  decide +kernel
def t73624 : CertTree := (.branch false t112121 [(2,t112122),(3,t112123),(6,t112124),(8,t112125)])
theorem t73624_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,8,0,7,2] [] [] t73624 = true := by
  dsimp only [t73624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112121_ok,t112122_ok,t112123_ok,t112124_ok,t112125_ok]
  decide +kernel
def t73623 : CertTree := (.branch false t112116 [(2,t112117),(3,t112118),(7,t112119),(8,t112120)])
theorem t73623_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,8,0,0,7,2] [] [] t73623 = true := by
  dsimp only [t73623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112116_ok,t112117_ok,t112118_ok,t112119_ok,t112120_ok]
  decide +kernel
def t73622 : CertTree := (.branch false t112111 [(2,t112112),(6,t112113),(7,t112114),(8,t112115)])
theorem t73622_ok : checkTreeNode 12 85 10 [3,1,0,8,5,6,0,0,0,7,2] [] [] t73622 = true := by
  dsimp only [t73622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112111_ok,t112112_ok,t112113_ok,t112114_ok,t112115_ok]
  decide +kernel
def t73621 : CertTree := (.advance 9 11 t112110)
theorem t73621_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,9,7,8,2] [] [] t73621 = true := by
  dsimp only [t73621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112110_ok]
  decide +kernel
def t73620 : CertTree := (.conflictDup 5 7 8 10)
theorem t73620_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,9,0,7,8,2] [] [] t73620 = true := by
  decide +kernel
def t73619 : CertTree := (.advance 9 11 t112109)
theorem t73619_ok : checkTreeNode 12 85 10 [3,1,0,9,5,6,0,0,7,8,2] [] [] t73619 = true := by
  dsimp only [t73619, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112109_ok]
  decide +kernel
def t73618 : CertTree := (.conflictDup 1 3 9 11)
theorem t73618_ok : checkTreeNode 12 85 10 [3,1,9,0,5,6,0,0,7,8,2] [] [] t73618 = true := by
  decide +kernel
def t73617 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t73617_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,0,7,8,2] [9] [] t73617 = true := by
  decide +kernel
def t73616 : CertTree := (.conflictDup 4 6 9 11)
theorem t73616_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,8,7,9,2] [] [] t73616 = true := by
  decide +kernel
def t73615 : CertTree := (.conflictDup 5 7 7 9)
theorem t73615_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,9,8,7,0,2] [] [] t73615 = true := by
  decide +kernel
def t73614 : CertTree := (.branch false t112105 [(2,t112106),(6,t112107),(9,t112108)])
theorem t73614_ok : checkTreeNode 12 85 10 [3,1,0,9,5,6,0,8,7,0,2] [] [] t73614 = true := by
  dsimp only [t73614, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112105_ok,t112106_ok,t112107_ok,t112108_ok]
  decide +kernel
def t73613 : CertTree := (.dual 10005 [(556,p 0xb96a48b520b92730939478c41862083102),(2777,p 0x16a50739c2108),(556,p 0x39ce)] [])
theorem t73613_ok : checkTreeNode 12 85 10 [3,1,9,0,5,6,0,8,7,0,2] [] [] t73613 = true := by
  decide +kernel
def t73612 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t73612_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,8,7,0,2] [9] [] t73612 = true := by
  decide +kernel
def t73611 : CertTree := (.conflictDup 4 6 9 11)
theorem t73611_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,8,0,7,9,2] [] [] t73611 = true := by
  decide +kernel
def t73610 : CertTree := (.dual 10002 [(654,p 0x2e5a922d4816a38f34518828c2),(94,p 0x2e5a922d4816a38f2c518828c2),(841,p 0xb96a48b1c318818c2),(93,p 0x172d491618c6),(94,p 0x2e5292)] [])
theorem t73610_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,8,9,7,0,2] [] [] t73610 = true := by
  decide +kernel
def t73609 : CertTree := (.conflictDup 3 5 5 7)
theorem t73609_ok : checkTreeNode 12 85 10 [3,1,0,9,5,6,8,0,7,0,2] [] [] t73609 = true := by
  decide +kernel
def t73608 : CertTree := (.dual 10000 [(526,p 0xb96a497290712830941478c41862083102),(1053,p 0x2e5a924c841c2908),(1053,p 0x16a5084202108)] [])
theorem t73608_ok : checkTreeNode 12 85 10 [3,1,9,0,5,6,8,0,7,0,2] [] [] t73608 = true := by
  decide +kernel
def t73607 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t73607_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,8,0,7,0,2] [9] [] t73607 = true := by
  decide +kernel
def t73606 : CertTree := (.conflictDup 4 6 9 11)
theorem t73606_ok : checkTreeNode 12 85 10 [3,1,0,8,5,6,0,0,7,9,2] [] [] t73606 = true := by
  decide +kernel
def t73605 : CertTree := (.branch false t112101 [(2,t112102),(6,t112103),(9,t112104)])
theorem t73605_ok : checkTreeNode 12 85 10 [3,1,0,8,5,6,0,9,7,0,2] [] [] t73605 = true := by
  dsimp only [t73605, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112101_ok,t112102_ok,t112103_ok,t112104_ok]
  decide +kernel
def t73604 : CertTree := (.branch false t112097 [(2,t112098),(7,t112099),(9,t112100)])
theorem t73604_ok : checkTreeNode 12 85 10 [3,1,0,8,5,6,9,0,7,0,2] [] [] t73604 = true := by
  dsimp only [t73604, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112097_ok,t112098_ok,t112099_ok,t112100_ok]
  decide +kernel
def t73603 : CertTree := (.conflictDup 0 3 3 5)
theorem t73603_ok : checkTreeNode 12 85 10 [3,1,9,8,5,6,0,0,7,0,2] [] [] t73603 = true := by
  decide +kernel
def t73602 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73602_ok : checkTreeNode 12 85 10 [3,1,0,8,5,6,0,0,7,0,2] [9] [] t73602 = true := by
  decide +kernel
def t73601 : CertTree := (.advance 9 11 t112096)
theorem t73601_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,7,9,8,2] [] [] t73601 = true := by
  dsimp only [t73601, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112096_ok]
  decide +kernel
def t73600 : CertTree := (.advance 9 11 t112095)
theorem t73600_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,9,7,0,8,2] [] [] t73600 = true := by
  dsimp only [t73600, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112095_ok]
  decide +kernel
def t73599 : CertTree := (.advance 9 11 t112094)
theorem t73599_ok : checkTreeNode 12 85 10 [3,1,0,9,5,6,0,7,0,8,2] [] [] t73599 = true := by
  dsimp only [t73599, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112094_ok]
  decide +kernel
def t73598 : CertTree := (.conflictDup 1 3 9 11)
theorem t73598_ok : checkTreeNode 12 85 10 [3,1,9,0,5,6,0,7,0,8,2] [] [] t73598 = true := by
  decide +kernel
def t73597 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t73597_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,7,0,8,2] [9] [] t73597 = true := by
  decide +kernel
def t73596 : CertTree := (.conflictDup 4 6 9 11)
theorem t73596_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,7,8,9,2] [] [] t73596 = true := by
  decide +kernel
def t73595 : CertTree := (.conflictDup 5 7 7 9)
theorem t73595_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,9,7,8,0,2] [] [] t73595 = true := by
  decide +kernel
def t73594 : CertTree := (.branch false t112090 [(2,t112091),(6,t112092),(9,t112093)])
theorem t73594_ok : checkTreeNode 12 85 10 [3,1,0,9,5,6,0,7,8,0,2] [] [] t73594 = true := by
  dsimp only [t73594, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112090_ok,t112091_ok,t112092_ok,t112093_ok]
  decide +kernel
def t73593 : CertTree := (.dual 10005 [(556,p 0xb96a48b520b92730939478c41862083102),(2777,p 0x16a50739c2108),(556,p 0x39ce)] [])
theorem t73593_ok : checkTreeNode 12 85 10 [3,1,9,0,5,6,0,7,8,0,2] [] [] t73593 = true := by
  decide +kernel
def t73592 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e610728f34518828c2),(1,p 0x172d4916a41320e60e728d2c418820c2),(2,p 0x172d4916a41120e60e728d24418820c2),(3,p 0x5cb52488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t73592_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,0,7,8,0,2] [9] [] t73592 = true := by
  decide +kernel
def t73591 : CertTree := (.conflictDup 4 6 9 11)
theorem t73591_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,8,7,0,9,2] [] [] t73591 = true := by
  decide +kernel
def t73590 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t73590_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,8,7,9,0,2] [] [] t73590 = true := by
  decide +kernel
def t73589 : CertTree := (.conflictDup 3 5 5 7)
theorem t73589_ok : checkTreeNode 12 85 10 [3,1,0,9,5,6,8,7,0,0,2] [] [] t73589 = true := by
  decide +kernel
def t73588 : CertTree := (.dual 9998 [(294,p 0xbae5a502d2714930a49488e41862083102),(294,p 0xbae5a50292712930949478c41862083102),(588,p 0x175c94a03108),(883,p 0x2e4a52),(882,p 0x5294)] [])
theorem t73588_ok : checkTreeNode 12 85 10 [3,1,9,0,5,6,8,7,0,0,2] [] [] t73588 = true := by
  decide +kernel
def t73587 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t73587_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,8,7,0,0,2] [9] [] t73587 = true := by
  decide +kernel
def t73586 : CertTree := (.conflictDup 4 6 9 11)
theorem t73586_ok : checkTreeNode 12 85 10 [3,1,0,8,5,6,0,7,0,9,2] [] [] t73586 = true := by
  decide +kernel
def t73585 : CertTree := (.branch false t112086 [(2,t112087),(6,t112088),(9,t112089)])
theorem t73585_ok : checkTreeNode 12 85 10 [3,1,0,8,5,6,0,7,9,0,2] [] [] t73585 = true := by
  dsimp only [t73585, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112086_ok,t112087_ok,t112088_ok,t112089_ok]
  decide +kernel
def t73584 : CertTree := (.dual 10 [(1,p 0x2eb96940b49c4a4c34518828c2)] [])
theorem t73584_ok : checkTreeNode 12 85 10 [3,1,0,8,5,6,9,7,0,0,2] [] [] t73584 = true := by
  decide +kernel
def t73583 : CertTree := (.conflictDup 0 3 3 5)
theorem t73583_ok : checkTreeNode 12 85 10 [3,1,9,8,5,6,0,7,0,0,2] [] [] t73583 = true := by
  decide +kernel
def t73582 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t73582_ok : checkTreeNode 12 85 10 [3,1,0,8,5,6,0,7,0,0,2] [9] [] t73582 = true := by
  decide +kernel
def t73581 : CertTree := (.dual 3 [(1,p 0x990838d1c318818c2)] [])
theorem t73581_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,7,0,9,8,2] [] [] t73581 = true := by
  decide +kernel
def t73580 : CertTree := (.advance 9 11 t112085)
theorem t73580_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,7,9,0,8,2] [] [] t73580 = true := by
  dsimp only [t73580, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112085_ok]
  decide +kernel
def t73579 : CertTree := (.advance 9 11 t112084)
theorem t73579_ok : checkTreeNode 12 85 10 [3,1,0,9,5,6,7,0,0,8,2] [] [] t73579 = true := by
  dsimp only [t73579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112084_ok]
  decide +kernel
def t73578 : CertTree := (.conflictDup 1 3 9 11)
theorem t73578_ok : checkTreeNode 12 85 10 [3,1,9,0,5,6,7,0,0,8,2] [] [] t73578 = true := by
  decide +kernel
def t73577 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t73577_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,7,0,0,8,2] [9] [] t73577 = true := by
  decide +kernel
def t73576 : CertTree := (.conflictDup 4 6 9 11)
theorem t73576_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,7,0,8,9,2] [] [] t73576 = true := by
  decide +kernel
def t73575 : CertTree := (.dual 10003 [(105,p 0x5cb5245a902d4716a30f3c718838c2),(93,p 0x5cb5245a902d4714a30f2c518828c2),(513,p 0x2e5a922d4816a38f2c518828c2),(93,p 0x2e5a922d4816a38f24418820c2),(24,p 0xb96a48f24418820c2),(652,p 0xb96a48b1c318818c2),(105,p 0xb96a4891c318818c2),(35,p 0x5cb5242108)] [])
theorem t73575_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,7,9,8,0,2] [] [] t73575 = true := by
  decide +kernel
def t73574 : CertTree := (.branch false t112080 [(2,t112081),(7,t112082),(9,t112083)])
theorem t73574_ok : checkTreeNode 12 85 10 [3,1,0,9,5,6,7,0,8,0,2] [] [] t73574 = true := by
  dsimp only [t73574, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t112080_ok,t112081_ok,t112082_ok,t112083_ok]
  decide +kernel
def t73573 : CertTree := (.conflictDup 0 3 5 7)
theorem t73573_ok : checkTreeNode 12 85 10 [3,1,9,0,5,6,7,0,8,0,2] [] [] t73573 = true := by
  decide +kernel
def t73572 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250610828f34518828c2),(1,p 0xb96a497250710830d2c418820c2),(2,p 0xb96a497210710830d24418820c2),(3,p 0x5cb524890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t73572_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,7,0,8,0,2] [9] [] t73572 = true := by
  decide +kernel
def t73571 : CertTree := (.conflictDup 4 6 9 11)
theorem t73571_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,7,8,0,9,2] [] [] t73571 = true := by
  decide +kernel
def t73570 : CertTree := (.dual 48 [(2,p 0x2e5a922d4816a38f34518828c2),(1,p 0x172d4916a40d2c418820c2),(2,p 0x172d4916a40d24418820c2),(3,p 0xb96a48b1c318818c2),(1,p 0xb5282108)] [])
theorem t73570_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,7,8,9,0,2] [] [] t73570 = true := by
  decide +kernel
def t73569 : CertTree := (.dual 9998 [(294,p 0x5d72d2816938a498524a3c618830c2),(294,p 0x5d72d281493894984a4a34618830c2),(588,p 0xbae4a501c318818c2),(883,p 0x5c94a418c6),(882,p 0x5294)] [])
theorem t73569_ok : checkTreeNode 12 85 10 [3,1,0,9,5,6,7,8,0,0,2] [] [] t73569 = true := by
  decide +kernel
def t73568 : CertTree := (.conflictDup 0 3 5 7)
theorem t73568_ok : checkTreeNode 12 85 10 [3,1,9,0,5,6,7,8,0,0,2] [] [] t73568 = true := by
  decide +kernel
def t73567 : CertTree := (.dual 48 [(2,p 0xbae5a502d2712930f34518828c2),(1,p 0x5d72d2812938d2c418820c2),(2,p 0x2eb96940d24418820c2),(3,p 0xb96948b1c318818c2),(1,p 0xb5282108)] [])
theorem t73567_ok : checkTreeNode 12 85 10 [3,1,0,0,5,6,7,8,0,0,2] [9] [] t73567 = true := by
  decide +kernel
def t73566 : CertTree := (.conflictDup 4 6 9 11)
theorem t73566_ok : checkTreeNode 12 85 10 [3,1,0,7,5,6,0,0,8,9,2] [] [] t73566 = true := by
  decide +kernel
def t73565 : CertTree := (.dual 9998 [(571,p 0xb96a48b520b92730939441c834618830c2),(286,p 0xb96a48b520992730839439c834618828c2),(1857,p 0x5a94)] [])
theorem t73565_ok : checkTreeNode 12 85 10 [3,1,0,7,5,6,0,9,8,0,2] [] [] t73565 = true := by
  decide +kernel
def t73564 : CertTree := (.dual 9998 [(714,p 0xb96a4972d0712830941442083c718830c2),(715,p 0xb5284210),(1428,p 0x5a94)] [])
theorem t73564_ok : checkTreeNode 12 85 10 [3,1,0,7,5,6,9,0,8,0,2] [] [] t73564 = true := by
  decide +kernel
def t73563 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c8),(1,p 0xb96a4974c839839ca),(2,p 0xb96a49744839839ca),(3,p 0x5cb5248a239cc),(1,p 0x2d4a2239ce)] [])
theorem t73563_ok : checkTreeNode 12 85 10 [3,1,9,7,5,6,0,0,8,0,2] [] [] t73563 = true := by
  decide +kernel
def t73562 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t73562_ok : checkTreeNode 12 85 10 [3,1,0,7,5,6,0,0,8,0,2] [9] [] t73562 = true := by
  decide +kernel
def t39703 : CertTree := (.advance 9 11 t73625)
theorem t39703_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,0,0,8,7,2] [] [] t39703 = true := by
  dsimp only [t39703, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73625_ok]
  decide +kernel
def t39702 : CertTree := (.advance 9 11 t73624)
theorem t39702_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,0,8,0,7,2] [] [] t39702 = true := by
  dsimp only [t39702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73624_ok]
  decide +kernel
def t39701 : CertTree := (.advance 9 11 t73623)
theorem t39701_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,8,0,0,7,2] [] [] t39701 = true := by
  dsimp only [t39701, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73623_ok]
  decide +kernel
def t39700 : CertTree := (.advance 9 11 t73622)
theorem t39700_ok : checkTreeNode 12 85 9 [3,1,0,8,5,6,0,0,0,7,2] [] [] t39700 = true := by
  dsimp only [t39700, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73622_ok]
  decide +kernel
def t39699 : CertTree := (.conflictDup 1 3 9 11)
theorem t39699_ok : checkTreeNode 12 85 9 [3,1,8,0,5,6,0,0,0,7,2] [] [] t39699 = true := by
  decide +kernel
def t39698 : CertTree := (.dual 48 [(2,p 0x175d724e610728f34518828c2),(1,p 0x175d320e60e728d2c418820c2),(2,p 0x175d120e60e728d24418820c2),(3,p 0xba288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t39698_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,0,0,0,7,2] [8] [] t39698 = true := by
  decide +kernel
def t39697 : CertTree := (.branch false t73617 [(2,t73618),(3,t73619),(6,t73620),(7,t73621)])
theorem t39697_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,0,0,7,8,2] [] [] t39697 = true := by
  dsimp only [t39697, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73617_ok,t73618_ok,t73619_ok,t73620_ok,t73621_ok]
  decide +kernel
def t39696 : CertTree := (.branch false t73612 [(2,t73613),(3,t73614),(6,t73615),(9,t73616)])
theorem t39696_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,0,8,7,0,2] [] [] t39696 = true := by
  dsimp only [t39696, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73612_ok,t73613_ok,t73614_ok,t73615_ok,t73616_ok]
  decide +kernel
def t39695 : CertTree := (.branch false t73607 [(2,t73608),(3,t73609),(7,t73610),(9,t73611)])
theorem t39695_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,8,0,7,0,2] [] [] t39695 = true := by
  dsimp only [t39695, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73607_ok,t73608_ok,t73609_ok,t73610_ok,t73611_ok]
  decide +kernel
def t39694 : CertTree := (.branch false t73602 [(2,t73603),(6,t73604),(7,t73605),(9,t73606)])
theorem t39694_ok : checkTreeNode 12 85 9 [3,1,0,8,5,6,0,0,7,0,2] [] [] t39694 = true := by
  dsimp only [t39694, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73602_ok,t73603_ok,t73604_ok,t73605_ok,t73606_ok]
  decide +kernel
def t39693 : CertTree := (.dual 20 [(1,p 0x172d492e992730939478c41862083102),(7,p 0x5a9444739c2108),(3,p 0x2239ce)] [])
theorem t39693_ok : checkTreeNode 12 85 9 [3,1,8,0,5,6,0,0,7,0,2] [] [] t39693 = true := by
  decide +kernel
def t39692 : CertTree := (.dual 48 [(2,p 0x2e5a925d724e610728f34518828c2),(1,p 0x2e5a925d320e60e728d2c418820c2),(2,p 0x2e5a925d120e60e728d24418820c2),(3,p 0x172d492288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t39692_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,0,0,7,0,2] [8] [] t39692 = true := by
  decide +kernel
def t39691 : CertTree := (.branch false t73597 [(2,t73598),(3,t73599),(6,t73600),(8,t73601)])
theorem t39691_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,0,7,0,8,2] [] [] t39691 = true := by
  dsimp only [t39691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73597_ok,t73598_ok,t73599_ok,t73600_ok,t73601_ok]
  decide +kernel
def t39690 : CertTree := (.branch false t73592 [(2,t73593),(3,t73594),(6,t73595),(9,t73596)])
theorem t39690_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,0,7,8,0,2] [] [] t39690 = true := by
  dsimp only [t39690, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73592_ok,t73593_ok,t73594_ok,t73595_ok,t73596_ok]
  decide +kernel
def t39689 : CertTree := (.branch false t73587 [(2,t73588),(3,t73589),(8,t73590),(9,t73591)])
theorem t39689_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,8,7,0,0,2] [] [] t39689 = true := by
  dsimp only [t39689, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73587_ok,t73588_ok,t73589_ok,t73590_ok,t73591_ok]
  decide +kernel
def t39688 : CertTree := (.branch false t73582 [(2,t73583),(6,t73584),(8,t73585),(9,t73586)])
theorem t39688_ok : checkTreeNode 12 85 9 [3,1,0,8,5,6,0,7,0,0,2] [] [] t39688 = true := by
  dsimp only [t39688, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73582_ok,t73583_ok,t73584_ok,t73585_ok,t73586_ok]
  decide +kernel
def t39687 : CertTree := (.dual 25 [(1,p 0x175cb4a0b94730939478c41862083102),(1,p 0x175cb4a0990730839468c41862083102),(5,p 0x5c94a439ce)] [])
theorem t39687_ok : checkTreeNode 12 85 9 [3,1,8,0,5,6,0,7,0,0,2] [] [] t39687 = true := by
  decide +kernel
def t39686 : CertTree := (.dual 48 [(2,p 0x2eb96941724e610728f34518828c2),(1,p 0x2eb96941320e60e728d2c418820c2),(2,p 0x2eb96941120e60e728d24418820c2),(3,p 0x5cb4a488e730b1c318818c2),(1,p 0x16a50739c2108)] [])
theorem t39686_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,0,7,0,0,2] [8] [] t39686 = true := by
  decide +kernel
def t39685 : CertTree := (.branch false t73577 [(2,t73578),(3,t73579),(7,t73580),(8,t73581)])
theorem t39685_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,7,0,0,8,2] [] [] t39685 = true := by
  dsimp only [t39685, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73577_ok,t73578_ok,t73579_ok,t73580_ok,t73581_ok]
  decide +kernel
def t39684 : CertTree := (.branch false t73572 [(2,t73573),(3,t73574),(7,t73575),(9,t73576)])
theorem t39684_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,7,0,8,0,2] [] [] t39684 = true := by
  dsimp only [t39684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73572_ok,t73573_ok,t73574_ok,t73575_ok,t73576_ok]
  decide +kernel
def t39683 : CertTree := (.branch false t73567 [(2,t73568),(3,t73569),(8,t73570),(9,t73571)])
theorem t39683_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,7,8,0,0,2] [] [] t39683 = true := by
  dsimp only [t39683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73567_ok,t73568_ok,t73569_ok,t73570_ok,t73571_ok]
  decide +kernel
def t39682 : CertTree := (.conflictDup 3 5 5 7)
theorem t39682_ok : checkTreeNode 12 85 9 [3,1,0,8,5,6,7,0,0,0,2] [] [] t39682 = true := by
  decide +kernel
def t39681 : CertTree := (.dual 10006 [(385,p 0x175d72d0712830941488e41872083902),(3461,p 0x174c84202108)] [])
theorem t39681_ok : checkTreeNode 12 85 9 [3,1,8,0,5,6,7,0,0,0,2] [] [] t39681 = true := by
  decide +kernel
def t39680 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250610828f34518828c2),(1,p 0x175d7250710830d2c418820c2),(2,p 0x175d7210710830d24418820c2),(3,p 0xbae890838b1c318818c2),(1,p 0x16a5084202108)] [])
theorem t39680_ok : checkTreeNode 12 85 9 [3,1,0,0,5,6,7,0,0,0,2] [8] [] t39680 = true := by
  decide +kernel
def t39679 : CertTree := (.dual 11 [(1,p 0xbae990730839439c834618828c2),(3,p 0x9a239ce),(1,p 0x4a52)] [])
theorem t39679_ok : checkTreeNode 12 85 9 [3,1,0,7,5,6,0,0,0,8,2] [] [] t39679 = true := by
  decide +kernel
def t39678 : CertTree := (.branch false t73562 [(2,t73563),(6,t73564),(7,t73565),(9,t73566)])
theorem t39678_ok : checkTreeNode 12 85 9 [3,1,0,7,5,6,0,0,8,0,2] [] [] t39678 = true := by
  dsimp only [t39678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t73562_ok,t73563_ok,t73564_ok,t73565_ok,t73566_ok]
  decide +kernel
def t39677 : CertTree := (.dual 10000 [(417,p 0x175cb4a0b92730939441c834618830c2),(416,p 0x175cb4a0992730839439c834618830c2),(834,p 0x5c94a439ce),(1250,p 0x2e4a52)] [])
theorem t39677_ok : checkTreeNode 12 85 9 [3,1,0,7,5,6,0,8,0,0,2] [] [] t39677 = true := by
  decide +kernel
def t39676 : CertTree := (.dual 9998 [(714,p 0x175d72d0712830941442083c718830c2),(715,p 0xba64210),(1428,p 0x2e4a52)] [])
theorem t39676_ok : checkTreeNode 12 85 9 [3,1,0,7,5,6,8,0,0,0,2] [] [] t39676 = true := by
  decide +kernel
def t39675 : CertTree := (.conflictDup 0 3 3 5)
theorem t39675_ok : checkTreeNode 12 85 9 [3,1,8,7,5,6,0,0,0,0,2] [] [] t39675 = true := by
  decide +kernel
def t39674 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t39674_ok : checkTreeNode 12 85 9 [3,1,0,7,5,6,0,0,0,0,2] [8] [] t39674 = true := by
  decide +kernel
def t19664 : CertTree := (.branch false t39698 [(2,t39699),(3,t39700),(6,t39701),(7,t39702),(8,t39703)])
theorem t19664_ok : checkTreeNode 12 85 8 [3,1,0,0,5,6,0,0,0,7,2] [] [] t19664 = true := by
  dsimp only [t19664, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39698_ok,t39699_ok,t39700_ok,t39701_ok,t39702_ok,t39703_ok]
  decide +kernel
def t19663 : CertTree := (.branch false t39692 [(2,t39693),(3,t39694),(6,t39695),(7,t39696),(9,t39697)])
theorem t19663_ok : checkTreeNode 12 85 8 [3,1,0,0,5,6,0,0,7,0,2] [] [] t19663 = true := by
  dsimp only [t19663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39692_ok,t39693_ok,t39694_ok,t39695_ok,t39696_ok,t39697_ok]
  decide +kernel
def t19662 : CertTree := (.branch false t39686 [(2,t39687),(3,t39688),(6,t39689),(8,t39690),(9,t39691)])
theorem t19662_ok : checkTreeNode 12 85 8 [3,1,0,0,5,6,0,7,0,0,2] [] [] t19662 = true := by
  dsimp only [t19662, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39686_ok,t39687_ok,t39688_ok,t39689_ok,t39690_ok,t39691_ok]
  decide +kernel
def t19661 : CertTree := (.branch false t39680 [(2,t39681),(3,t39682),(7,t39683),(8,t39684),(9,t39685)])
theorem t19661_ok : checkTreeNode 12 85 8 [3,1,0,0,5,6,7,0,0,0,2] [] [] t19661 = true := by
  dsimp only [t19661, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39680_ok,t39681_ok,t39682_ok,t39683_ok,t39684_ok,t39685_ok]
  decide +kernel
def t19660 : CertTree := (.branch false t39674 [(2,t39675),(6,t39676),(7,t39677),(8,t39678),(9,t39679)])
theorem t19660_ok : checkTreeNode 12 85 8 [3,1,0,7,5,6,0,0,0,0,2] [] [] t19660 = true := by
  dsimp only [t19660, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t39674_ok,t39675_ok,t39676_ok,t39677_ok,t39678_ok,t39679_ok]
  decide +kernel
def t19659 : CertTree := (.conflictDup 0 3 4 6)
theorem t19659_ok : checkTreeNode 12 85 8 [3,1,7,0,5,6,0,0,0,0,2] [] [] t19659 = true := by
  decide +kernel
def t19658 : CertTree := (.dual 48 [(2,p 0x5d75d724e610728f34518828c2),(1,p 0x5d75d320e60e728d2c418820c2),(2,p 0x5d75d120e60e728d24418820c2),(3,p 0x2eba288e730b1c318818c2),(1,p 0x5a9444739c2108)] [])
theorem t19658_ok : checkTreeNode 12 85 8 [3,1,0,0,5,6,0,0,0,0,2] [7] [] t19658 = true := by
  decide +kernel
def t9060 : CertTree := (.branch false t19658 [(2,t19659),(3,t19660),(6,t19661),(7,t19662),(8,t19663),(9,t19664)])
theorem t9060_ok : checkTreeNode 12 85 7 [3,1,0,0,5,6,0,0,0,0,2] [] [] t9060 = true := by
  dsimp only [t9060, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t19658_ok,t19659_ok,t19660_ok,t19661_ok,t19662_ok,t19663_ok,t19664_ok]
  decide +kernel
end Pure12L85
