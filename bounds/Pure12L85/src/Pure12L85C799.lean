import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t208967 : CertTree := (.conflictDup 3 7 8 11)
theorem t208967_ok : checkTreeNode 12 85 16 [1,3,0,6,8,5,7,10,15,9,2] [] [] t208967 = true := by
  decide +kernel
def t208966 : CertTree := (.conflictDup 0 3 3 6)
theorem t208966_ok : checkTreeNode 12 85 16 [1,3,15,6,8,5,7,10,0,9,2] [] [] t208966 = true := by
  decide +kernel
def t208965 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208965_ok : checkTreeNode 12 85 16 [1,3,0,6,8,5,7,10,0,9,2] [15] [] t208965 = true := by
  decide +kernel
def t208964 : CertTree := (.conflictDup 5 8 8 11)
theorem t208964_ok : checkTreeNode 12 85 16 [1,3,0,6,7,5,9,11,15,8,2] [] [] t208964 = true := by
  decide +kernel
def t208963 : CertTree := (.conflictDup 0 4 5 8)
theorem t208963_ok : checkTreeNode 12 85 16 [1,3,15,6,7,5,9,11,0,8,2] [] [] t208963 = true := by
  decide +kernel
def t208962 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t208962_ok : checkTreeNode 12 85 16 [1,3,0,6,7,5,9,11,0,8,2] [15] [] t208962 = true := by
  decide +kernel
def t204222 : CertTree := (.branch false t208965 [(2,t208966),(8,t208967)])
theorem t204222_ok : checkTreeNode 12 85 15 [1,3,0,6,8,5,7,10,0,9,2] [] [] t204222 = true := by
  dsimp only [t204222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208965_ok,t208966_ok,t208967_ok]
  decide +kernel
def t204221 : CertTree := (.conflictDup 5 7 8 11)
theorem t204221_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,14,11,9,8,2] [] [] t204221 = true := by
  decide +kernel
def t204220 : CertTree := (.conflictDup 1 3 8 10)
theorem t204220_ok : checkTreeNode 12 85 15 [1,3,14,6,7,5,0,11,9,8,2] [] [] t204220 = true := by
  decide +kernel
def t204219 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204219_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,0,11,9,8,2] [14] [] t204219 = true := by
  decide +kernel
def t204218 : CertTree := (.conflictDup 4 7 7 9)
theorem t204218_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,11,14,9,8,2] [] [] t204218 = true := by
  decide +kernel
def t204217 : CertTree := (.conflictDup 1 3 8 10)
theorem t204217_ok : checkTreeNode 12 85 15 [1,3,14,6,7,5,11,0,9,8,2] [] [] t204217 = true := by
  decide +kernel
def t204216 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204216_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,11,0,9,8,2] [14] [] t204216 = true := by
  decide +kernel
def t204215 : CertTree := (.conflictDup 5 7 8 10)
theorem t204215_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,14,9,11,8,2] [] [] t204215 = true := by
  decide +kernel
def t204214 : CertTree := (.conflictDup 1 5 7 11)
theorem t204214_ok : checkTreeNode 12 85 15 [1,3,14,6,7,5,0,9,11,8,2] [] [] t204214 = true := by
  decide +kernel
def t204213 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t204213_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,0,9,11,8,2] [14] [] t204213 = true := by
  decide +kernel
def t204212 : CertTree := (.conflictDup 4 7 7 9)
theorem t204212_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,11,9,14,8,2] [] [] t204212 = true := by
  decide +kernel
def t204211 : CertTree := (.conflictDup 2 4 6 8)
theorem t204211_ok : checkTreeNode 12 85 15 [1,3,14,6,7,5,11,9,0,8,2] [] [] t204211 = true := by
  decide +kernel
def t204210 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t204210_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,11,9,0,8,2] [14] [] t204210 = true := by
  decide +kernel
def t204209 : CertTree := (.branch false t208962 [(2,t208963),(8,t208964)])
theorem t204209_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,9,11,0,8,2] [] [] t204209 = true := by
  dsimp only [t204209, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t208962_ok,t208963_ok,t208964_ok]
  decide +kernel
def t204208 : CertTree := (.conflictDup 4 7 7 9)
theorem t204208_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,10,14,8,9,2] [] [] t204208 = true := by
  decide +kernel
def t204207 : CertTree := (.conflictDup 1 3 8 10)
theorem t204207_ok : checkTreeNode 12 85 15 [1,3,14,6,7,5,10,0,8,9,2] [] [] t204207 = true := by
  decide +kernel
def t204206 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t204206_ok : checkTreeNode 12 85 15 [1,3,0,6,7,5,10,0,8,9,2] [14] [] t204206 = true := by
  decide +kernel
def t192751 : CertTree := (.conflictDup 3 5 8 11)
theorem t192751_ok : checkTreeNode 12 85 14 [1,3,0,6,13,5,7,11,9,8,2] [] [] t192751 = true := by
  decide +kernel
def t192750 : CertTree := (.conflictDup 2 4 8 11)
theorem t192750_ok : checkTreeNode 12 85 14 [1,3,13,6,0,5,7,11,9,8,2] [] [] t192750 = true := by
  decide +kernel
def t192749 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192749_ok : checkTreeNode 12 85 14 [1,3,0,6,0,5,7,11,9,8,2] [13] [] t192749 = true := by
  decide +kernel
def t192748 : CertTree := (.conflictDup 5 8 8 11)
theorem t192748_ok : checkTreeNode 12 85 14 [1,3,0,6,9,5,7,11,13,8,2] [] [] t192748 = true := by
  decide +kernel
def t192747 : CertTree := (.conflictDup 0 4 5 8)
theorem t192747_ok : checkTreeNode 12 85 14 [1,3,13,6,9,5,7,11,0,8,2] [] [] t192747 = true := by
  decide +kernel
def t192746 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t192746_ok : checkTreeNode 12 85 14 [1,3,0,6,9,5,7,11,0,8,2] [13] [] t192746 = true := by
  decide +kernel
def t192745 : CertTree := (.conflictDup 3 6 7 9)
theorem t192745_ok : checkTreeNode 12 85 14 [1,3,0,6,10,5,7,13,8,9,2] [] [] t192745 = true := by
  decide +kernel
def t192744 : CertTree := (.conflictDup 2 4 8 11)
theorem t192744_ok : checkTreeNode 12 85 14 [1,3,13,6,10,5,7,0,8,9,2] [] [] t192744 = true := by
  decide +kernel
def t192743 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t192743_ok : checkTreeNode 12 85 14 [1,3,0,6,10,5,7,0,8,9,2] [13] [] t192743 = true := by
  decide +kernel
def t192742 : CertTree := (.conflictDup 3 5 8 10)
theorem t192742_ok : checkTreeNode 12 85 14 [1,3,0,6,13,5,7,8,10,9,2] [] [] t192742 = true := by
  decide +kernel
def t192741 : CertTree := (.conflictDup 2 4 8 10)
theorem t192741_ok : checkTreeNode 12 85 14 [1,3,13,6,0,5,7,8,10,9,2] [] [] t192741 = true := by
  decide +kernel
def t192740 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t192740_ok : checkTreeNode 12 85 14 [1,3,0,6,0,5,7,8,10,9,2] [13] [] t192740 = true := by
  decide +kernel
def t192739 : CertTree := (.advance 3 5 t204222)
theorem t192739_ok : checkTreeNode 12 85 14 [1,3,0,6,8,5,7,10,0,9,2] [] [] t192739 = true := by
  dsimp only [t192739, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204222_ok]
  decide +kernel
def t192738 : CertTree := (.branch false t204219 [(2,t204220),(6,t204221)])
theorem t192738_ok : checkTreeNode 12 85 14 [1,3,0,6,7,5,0,11,9,8,2] [] [] t192738 = true := by
  dsimp only [t192738, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204219_ok,t204220_ok,t204221_ok]
  decide +kernel
def t192737 : CertTree := (.branch false t204216 [(2,t204217),(7,t204218)])
theorem t192737_ok : checkTreeNode 12 85 14 [1,3,0,6,7,5,11,0,9,8,2] [] [] t192737 = true := by
  dsimp only [t192737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204216_ok,t204217_ok,t204218_ok]
  decide +kernel
def t192736 : CertTree := (.branch false t204213 [(2,t204214),(6,t204215)])
theorem t192736_ok : checkTreeNode 12 85 14 [1,3,0,6,7,5,0,9,11,8,2] [] [] t192736 = true := by
  dsimp only [t192736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204213_ok,t204214_ok,t204215_ok]
  decide +kernel
def t192735 : CertTree := (.branch false t204210 [(2,t204211),(8,t204212)])
theorem t192735_ok : checkTreeNode 12 85 14 [1,3,0,6,7,5,11,9,0,8,2] [] [] t192735 = true := by
  dsimp only [t192735, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204210_ok,t204211_ok,t204212_ok]
  decide +kernel
def t192734 : CertTree := (.advance 5 7 t204209)
theorem t192734_ok : checkTreeNode 12 85 14 [1,3,0,6,7,5,9,11,0,8,2] [] [] t192734 = true := by
  dsimp only [t192734, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204209_ok]
  decide +kernel
def t192733 : CertTree := (.branch false t204206 [(2,t204207),(7,t204208)])
theorem t192733_ok : checkTreeNode 12 85 14 [1,3,0,6,7,5,10,0,8,9,2] [] [] t192733 = true := by
  dsimp only [t192733, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t204206_ok,t204207_ok,t204208_ok]
  decide +kernel
def t169300 : CertTree := (.conflictDup 6 8 8 10)
theorem t169300_ok : checkTreeNode 12 85 13 [1,3,0,6,9,5,12,7,11,8,2] [] [] t169300 = true := by
  decide +kernel
def t169299 : CertTree := (.conflictDup 1 4 8 11)
theorem t169299_ok : checkTreeNode 12 85 13 [1,3,12,6,9,5,0,7,11,8,2] [] [] t169299 = true := by
  decide +kernel
def t169298 : CertTree := (.dual 48 [(2,p 0xb92730839439c834518828c2),(1,p 0x4c839839ca2c418820c2),(2,p 0x44839839ca24418820c2),(3,p 0x2239cc1c318818c2),(1,p 0x39ce)] [])
theorem t169298_ok : checkTreeNode 12 85 13 [1,3,0,6,9,5,0,7,11,8,2] [12] [] t169298 = true := by
  decide +kernel
def t169297 : CertTree := (.conflictDup 3 6 8 10)
theorem t169297_ok : checkTreeNode 12 85 13 [1,3,0,6,9,5,11,7,12,8,2] [] [] t169297 = true := by
  decide +kernel
def t169296 : CertTree := (.conflictDup 2 4 6 8)
theorem t169296_ok : checkTreeNode 12 85 13 [1,3,12,6,9,5,11,7,0,8,2] [] [] t169296 = true := by
  decide +kernel
def t169295 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169295_ok : checkTreeNode 12 85 13 [1,3,0,6,9,5,11,7,0,8,2] [12] [] t169295 = true := by
  decide +kernel
def t169294 : CertTree := (.conflictDup 4 6 7 9)
theorem t169294_ok : checkTreeNode 12 85 13 [1,3,0,6,12,5,8,7,10,9,2] [] [] t169294 = true := by
  decide +kernel
def t169293 : CertTree := (.conflictDup 1 4 8 11)
theorem t169293_ok : checkTreeNode 12 85 13 [1,3,12,6,0,5,8,7,10,9,2] [] [] t169293 = true := by
  decide +kernel
def t169292 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t169292_ok : checkTreeNode 12 85 13 [1,3,0,6,0,5,8,7,10,9,2] [12] [] t169292 = true := by
  decide +kernel
def t169291 : CertTree := (.conflictDup 4 7 8 11)
theorem t169291_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,10,7,12,9,2] [] [] t169291 = true := by
  decide +kernel
def t169290 : CertTree := (.conflictDup 0 4 5 8)
theorem t169290_ok : checkTreeNode 12 85 13 [1,3,12,6,8,5,10,7,0,9,2] [] [] t169290 = true := by
  decide +kernel
def t169289 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t169289_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,10,7,0,9,2] [12] [] t169289 = true := by
  decide +kernel
def t169288 : CertTree := (.branch false t192749 [(2,t192750),(4,t192751)])
theorem t169288_ok : checkTreeNode 12 85 13 [1,3,0,6,0,5,7,11,9,8,2] [] [] t169288 = true := by
  dsimp only [t169288, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192749_ok,t192750_ok,t192751_ok]
  decide +kernel
def t169287 : CertTree := (.branch false t192746 [(2,t192747),(8,t192748)])
theorem t169287_ok : checkTreeNode 12 85 13 [1,3,0,6,9,5,7,11,0,8,2] [] [] t169287 = true := by
  dsimp only [t169287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192746_ok,t192747_ok,t192748_ok]
  decide +kernel
def t169286 : CertTree := (.branch false t192743 [(2,t192744),(7,t192745)])
theorem t169286_ok : checkTreeNode 12 85 13 [1,3,0,6,10,5,7,0,8,9,2] [] [] t169286 = true := by
  dsimp only [t169286, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192743_ok,t192744_ok,t192745_ok]
  decide +kernel
def t169285 : CertTree := (.branch false t192740 [(2,t192741),(4,t192742)])
theorem t169285_ok : checkTreeNode 12 85 13 [1,3,0,6,0,5,7,8,10,9,2] [] [] t169285 = true := by
  dsimp only [t169285, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192740_ok,t192741_ok,t192742_ok]
  decide +kernel
def t169284 : CertTree := (.advance 4 6 t192739)
theorem t169284_ok : checkTreeNode 12 85 13 [1,3,0,6,8,5,7,10,0,9,2] [] [] t169284 = true := by
  dsimp only [t169284, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192739_ok]
  decide +kernel
def t169283 : CertTree := (.advance 3 5 t192738)
theorem t169283_ok : checkTreeNode 12 85 13 [1,3,0,6,7,5,0,11,9,8,2] [] [] t169283 = true := by
  dsimp only [t169283, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192738_ok]
  decide +kernel
def t169282 : CertTree := (.advance 3 5 t192737)
theorem t169282_ok : checkTreeNode 12 85 13 [1,3,0,6,7,5,11,0,9,8,2] [] [] t169282 = true := by
  dsimp only [t169282, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192737_ok]
  decide +kernel
def t169281 : CertTree := (.advance 3 5 t192736)
theorem t169281_ok : checkTreeNode 12 85 13 [1,3,0,6,7,5,0,9,11,8,2] [] [] t169281 = true := by
  dsimp only [t169281, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192736_ok]
  decide +kernel
def t169280 : CertTree := (.advance 3 5 t192735)
theorem t169280_ok : checkTreeNode 12 85 13 [1,3,0,6,7,5,11,9,0,8,2] [] [] t169280 = true := by
  dsimp only [t169280, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192735_ok]
  decide +kernel
def t169279 : CertTree := (.advance 3 5 t192734)
theorem t169279_ok : checkTreeNode 12 85 13 [1,3,0,6,7,5,9,11,0,8,2] [] [] t169279 = true := by
  dsimp only [t169279, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192734_ok]
  decide +kernel
def t169278 : CertTree := (.advance 3 5 t192733)
theorem t169278_ok : checkTreeNode 12 85 13 [1,3,0,6,7,5,10,0,8,9,2] [] [] t169278 = true := by
  dsimp only [t169278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t192733_ok]
  decide +kernel
def t169249 : CertTree := (.conflictDup 4 6 7 9)
theorem t169249_ok : checkTreeNode 12 85 13 [1,3,0,11,5,12,9,10,7,6,2] [] [] t169249 = true := by
  decide +kernel
def t169248 : CertTree := (.conflictDup 1 3 8 11)
theorem t169248_ok : checkTreeNode 12 85 13 [1,3,12,11,5,0,9,10,7,6,2] [] [] t169248 = true := by
  decide +kernel
def t169247 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169247_ok : checkTreeNode 12 85 13 [1,3,0,11,5,0,9,10,7,6,2] [12] [] t169247 = true := by
  decide +kernel
def t169246 : CertTree := (.conflictDup 3 6 7 10)
theorem t169246_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,10,12,7,6,2] [] [] t169246 = true := by
  decide +kernel
def t169245 : CertTree := (.conflictDup 1 3 8 11)
theorem t169245_ok : checkTreeNode 12 85 13 [1,3,12,11,5,9,10,0,7,6,2] [] [] t169245 = true := by
  decide +kernel
def t169244 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169244_ok : checkTreeNode 12 85 13 [1,3,0,11,5,9,10,0,7,6,2] [12] [] t169244 = true := by
  decide +kernel
def t169243 : CertTree := (.conflictDup 5 7 7 10)
theorem t169243_ok : checkTreeNode 12 85 13 [1,3,0,9,5,12,11,10,7,6,2] [] [] t169243 = true := by
  decide +kernel
def t169242 : CertTree := (.conflictDup 1 3 8 11)
theorem t169242_ok : checkTreeNode 12 85 13 [1,3,12,9,5,0,11,10,7,6,2] [] [] t169242 = true := by
  decide +kernel
def t169241 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169241_ok : checkTreeNode 12 85 13 [1,3,0,9,5,0,11,10,7,6,2] [12] [] t169241 = true := by
  decide +kernel
def t169240 : CertTree := (.conflictDup 3 6 7 11)
theorem t169240_ok : checkTreeNode 12 85 13 [1,3,0,9,5,12,10,11,7,6,2] [] [] t169240 = true := by
  decide +kernel
def t169239 : CertTree := (.conflictDup 1 3 8 11)
theorem t169239_ok : checkTreeNode 12 85 13 [1,3,12,9,5,0,10,11,7,6,2] [] [] t169239 = true := by
  decide +kernel
def t169238 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t169238_ok : checkTreeNode 12 85 13 [1,3,0,9,5,0,10,11,7,6,2] [12] [] t169238 = true := by
  decide +kernel
def t169237 : CertTree := (.conflictDup 3 6 7 10)
theorem t169237_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,10,12,7,6,2] [] [] t169237 = true := by
  decide +kernel
def t169236 : CertTree := (.conflictDup 1 3 8 11)
theorem t169236_ok : checkTreeNode 12 85 13 [1,3,12,9,5,11,10,0,7,6,2] [] [] t169236 = true := by
  decide +kernel
def t169235 : CertTree := (.dual 48 [(2,p 0xb968389418420a34518828c2),(1,p 0x5c941c420c2c418820c2),(2,p 0x5c841c420c24418820c2),(3,p 0x22420e1c318818c2),(1,p 0x4210)] [])
theorem t169235_ok : checkTreeNode 12 85 13 [1,3,0,9,5,11,10,0,7,6,2] [12] [] t169235 = true := by
  decide +kernel
def t134034 : CertTree := (.conflictDup 5 7 7 9)
theorem t134034_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,11,7,9,8,2] [] [] t134034 = true := by
  decide +kernel
def t134033 : CertTree := (.conflictDup 3 5 8 10)
theorem t134033_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,0,7,9,8,2] [] [] t134033 = true := by
  decide +kernel
def t134032 : CertTree := (.conflictDup 2 4 8 10)
theorem t134032_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,0,7,9,8,2] [] [] t134032 = true := by
  decide +kernel
def t134031 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t134031_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,0,7,9,8,2] [11] [] t134031 = true := by
  decide +kernel
def t134030 : CertTree := (.conflictDup 5 8 8 11)
theorem t134030_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,9,7,11,8,2] [] [] t134030 = true := by
  decide +kernel
def t134029 : CertTree := (.conflictDup 4 6 6 8)
theorem t134029_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,9,7,0,8,2] [] [] t134029 = true := by
  decide +kernel
def t134028 : CertTree := (.conflictDup 0 4 5 8)
theorem t134028_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,9,7,0,8,2] [] [] t134028 = true := by
  decide +kernel
def t134027 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134027_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,9,7,0,8,2] [11] [] t134027 = true := by
  decide +kernel
def t134026 : CertTree := (.branch false t169298 [(2,t169299),(6,t169300)])
theorem t134026_ok : checkTreeNode 12 85 12 [1,3,0,6,9,5,0,7,11,8,2] [] [] t134026 = true := by
  dsimp only [t134026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169298_ok,t169299_ok,t169300_ok]
  decide +kernel
def t134025 : CertTree := (.branch false t169295 [(2,t169296),(8,t169297)])
theorem t134025_ok : checkTreeNode 12 85 12 [1,3,0,6,9,5,11,7,0,8,2] [] [] t134025 = true := by
  dsimp only [t134025, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169295_ok,t169296_ok,t169297_ok]
  decide +kernel
def t134024 : CertTree := (.conflictDup 1 3 4 6)
theorem t134024_ok : checkTreeNode 12 85 12 [1,3,11,6,9,5,0,7,0,8,2] [] [] t134024 = true := by
  decide +kernel
def t134023 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t134023_ok : checkTreeNode 12 85 12 [1,3,0,6,9,5,0,7,0,8,2] [11] [] t134023 = true := by
  decide +kernel
def t134022 : CertTree := (.conflictDup 4 7 7 10)
theorem t134022_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,9,7,8,10,2] [] [] t134022 = true := by
  decide +kernel
def t134021 : CertTree := (.conflictDup 1 4 8 11)
theorem t134021_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,9,7,8,10,2] [] [] t134021 = true := by
  decide +kernel
def t134020 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134020_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,9,7,8,10,2] [11] [] t134020 = true := by
  decide +kernel
def t134019 : CertTree := (.branch false t169292 [(2,t169293),(4,t169294)])
theorem t134019_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,7,10,9,2] [] [] t134019 = true := by
  dsimp only [t134019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169292_ok,t169293_ok,t169294_ok]
  decide +kernel
def t134018 : CertTree := (.conflictDup 4 6 7 9)
theorem t134018_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,8,7,9,10,2] [] [] t134018 = true := by
  decide +kernel
def t134017 : CertTree := (.conflictDup 0 4 8 11)
theorem t134017_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,8,7,9,10,2] [] [] t134017 = true := by
  decide +kernel
def t134016 : CertTree := (.dual 48 [(2,p 0x22394834518828c2),(1,p 0x1e31482c418820c2),(2,p 0x1e314824418820c2),(3,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t134016_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,8,7,9,10,2] [11] [] t134016 = true := by
  decide +kernel
def t134015 : CertTree := (.branch false t169289 [(2,t169290),(8,t169291)])
theorem t134015_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,10,7,0,9,2] [] [] t134015 = true := by
  dsimp only [t134015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169289_ok,t169290_ok,t169291_ok]
  decide +kernel
def t134014 : CertTree := (.advance 5 7 t169288)
theorem t134014_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,7,11,9,8,2] [] [] t134014 = true := by
  dsimp only [t134014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169288_ok]
  decide +kernel
def t134013 : CertTree := (.conflictDup 3 5 8 10)
theorem t134013_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,7,0,9,8,2] [] [] t134013 = true := by
  decide +kernel
def t134012 : CertTree := (.conflictDup 2 4 8 10)
theorem t134012_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,7,0,9,8,2] [] [] t134012 = true := by
  decide +kernel
def t134011 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t134011_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,7,0,9,8,2] [11] [] t134011 = true := by
  decide +kernel
def t134010 : CertTree := (.conflictDup 5 8 8 11)
theorem t134010_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,7,9,11,8,2] [] [] t134010 = true := by
  decide +kernel
def t134009 : CertTree := (.conflictDup 4 6 6 8)
theorem t134009_ok : checkTreeNode 12 85 12 [1,3,0,6,11,5,7,9,0,8,2] [] [] t134009 = true := by
  decide +kernel
def t134008 : CertTree := (.conflictDup 0 4 5 8)
theorem t134008_ok : checkTreeNode 12 85 12 [1,3,11,6,0,5,7,9,0,8,2] [] [] t134008 = true := by
  decide +kernel
def t134007 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t134007_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,7,9,0,8,2] [11] [] t134007 = true := by
  decide +kernel
def t134006 : CertTree := (.conflictDup 4 7 8 11)
theorem t134006_ok : checkTreeNode 12 85 12 [1,3,0,6,9,5,7,0,11,8,2] [] [] t134006 = true := by
  decide +kernel
def t134005 : CertTree := (.advance 5 7 t169287)
theorem t134005_ok : checkTreeNode 12 85 12 [1,3,0,6,9,5,7,11,0,8,2] [] [] t134005 = true := by
  dsimp only [t134005, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169287_ok]
  decide +kernel
def t134004 : CertTree := (.conflictDup 0 4 4 7)
theorem t134004_ok : checkTreeNode 12 85 12 [1,3,11,6,9,5,7,0,0,8,2] [] [] t134004 = true := by
  decide +kernel
def t134003 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t134003_ok : checkTreeNode 12 85 12 [1,3,0,6,9,5,7,0,0,8,2] [11] [] t134003 = true := by
  decide +kernel
def t134002 : CertTree := (.advance 5 7 t169286)
theorem t134002_ok : checkTreeNode 12 85 12 [1,3,0,6,10,5,7,0,8,9,2] [] [] t134002 = true := by
  dsimp only [t134002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169286_ok]
  decide +kernel
def t134001 : CertTree := (.advance 5 7 t169285)
theorem t134001_ok : checkTreeNode 12 85 12 [1,3,0,6,0,5,7,8,10,9,2] [] [] t134001 = true := by
  dsimp only [t134001, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169285_ok]
  decide +kernel
def t134000 : CertTree := (.advance 5 7 t169284)
theorem t134000_ok : checkTreeNode 12 85 12 [1,3,0,6,8,5,7,10,0,9,2] [] [] t134000 = true := by
  dsimp only [t134000, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169284_ok]
  decide +kernel
def t133999 : CertTree := (.advance 4 6 t169283)
theorem t133999_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,0,11,9,8,2] [] [] t133999 = true := by
  dsimp only [t133999, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169283_ok]
  decide +kernel
def t133998 : CertTree := (.advance 4 6 t169282)
theorem t133998_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,11,0,9,8,2] [] [] t133998 = true := by
  dsimp only [t133998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169282_ok]
  decide +kernel
def t133997 : CertTree := (.conflictDup 2 4 8 10)
theorem t133997_ok : checkTreeNode 12 85 12 [1,3,11,6,7,5,0,0,9,8,2] [] [] t133997 = true := by
  decide +kernel
def t133996 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t133996_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,0,0,9,8,2] [11] [] t133996 = true := by
  decide +kernel
def t133995 : CertTree := (.advance 4 6 t169281)
theorem t133995_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,0,9,11,8,2] [] [] t133995 = true := by
  dsimp only [t133995, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169281_ok]
  decide +kernel
def t133994 : CertTree := (.advance 4 6 t169280)
theorem t133994_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,11,9,0,8,2] [] [] t133994 = true := by
  dsimp only [t133994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169280_ok]
  decide +kernel
def t133993 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c8),(1,p 0x2e5a504c839839ca),(2,p 0x2e5a5044839839ca),(3,p 0x2d292239cc),(1,p 0x39ce)] [])
theorem t133993_ok : checkTreeNode 12 85 12 [1,3,11,6,7,5,0,9,0,8,2] [] [] t133993 = true := by
  decide +kernel
def t133992 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t133992_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,0,9,0,8,2] [11] [] t133992 = true := by
  decide +kernel
def t133991 : CertTree := (.conflictDup 4 7 8 11)
theorem t133991_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,9,0,11,8,2] [] [] t133991 = true := by
  decide +kernel
def t133990 : CertTree := (.advance 4 6 t169279)
theorem t133990_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,9,11,0,8,2] [] [] t133990 = true := by
  dsimp only [t133990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169279_ok]
  decide +kernel
def t133989 : CertTree := (.conflictDup 1 3 5 7)
theorem t133989_ok : checkTreeNode 12 85 12 [1,3,11,6,7,5,9,0,0,8,2] [] [] t133989 = true := by
  decide +kernel
def t133988 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t133988_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,9,0,0,8,2] [11] [] t133988 = true := by
  decide +kernel
def t133987 : CertTree := (.advance 4 6 t169278)
theorem t133987_ok : checkTreeNode 12 85 12 [1,3,0,6,7,5,10,0,8,9,2] [] [] t133987 = true := by
  dsimp only [t133987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169278_ok]
  decide +kernel
def t133966 : CertTree := (.conflictDup 4 6 7 9)
theorem t133966_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,10,9,7,6,2] [] [] t133966 = true := by
  decide +kernel
def t133965 : CertTree := (.conflictDup 3 5 7 9)
theorem t133965_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,10,9,7,6,2] [] [] t133965 = true := by
  decide +kernel
def t133964 : CertTree := (.conflictDup 0 3 8 11)
theorem t133964_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,10,9,7,6,2] [] [] t133964 = true := by
  decide +kernel
def t133963 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133963_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,10,9,7,6,2] [11] [] t133963 = true := by
  decide +kernel
def t133962 : CertTree := (.conflictDup 4 7 7 11)
theorem t133962_ok : checkTreeNode 12 85 12 [1,3,0,0,5,11,9,10,7,6,2] [] [] t133962 = true := by
  decide +kernel
def t133961 : CertTree := (.branch false t169247 [(2,t169248),(5,t169249)])
theorem t133961_ok : checkTreeNode 12 85 12 [1,3,0,11,5,0,9,10,7,6,2] [] [] t133961 = true := by
  dsimp only [t133961, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169247_ok,t169248_ok,t169249_ok]
  decide +kernel
def t133960 : CertTree := (.conflictDup 0 3 8 11)
theorem t133960_ok : checkTreeNode 12 85 12 [1,3,11,0,5,0,9,10,7,6,2] [] [] t133960 = true := by
  decide +kernel
def t133959 : CertTree := (.dual 48 [(2,p 0x990628f34518828c2),(1,p 0x88e628d2c418820c2),(2,p 0x88e628d24418820c2),(3,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t133959_ok : checkTreeNode 12 85 12 [1,3,0,0,5,0,9,10,7,6,2] [11] [] t133959 = true := by
  decide +kernel
def t133958 : CertTree := (.conflictDup 4 7 7 11)
theorem t133958_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,11,10,7,6,2] [] [] t133958 = true := by
  decide +kernel
def t133957 : CertTree := (.conflictDup 3 6 7 11)
theorem t133957_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,0,10,7,6,2] [] [] t133957 = true := by
  decide +kernel
def t133956 : CertTree := (.conflictDup 0 3 8 11)
theorem t133956_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,0,10,7,6,2] [] [] t133956 = true := by
  decide +kernel
def t133955 : CertTree := (.dual 48 [(2,p 0x1724e610728f34518828c2),(1,p 0x1320e60e728d2c418820c2),(2,p 0x1120e60e728d24418820c2),(3,p 0x88e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t133955_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,0,10,7,6,2] [11] [] t133955 = true := by
  decide +kernel
def t133954 : CertTree := (.conflictDup 4 7 7 10)
theorem t133954_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,10,11,7,6,2] [] [] t133954 = true := by
  decide +kernel
def t133953 : CertTree := (.branch false t169244 [(2,t169245),(7,t169246)])
theorem t133953_ok : checkTreeNode 12 85 12 [1,3,0,11,5,9,10,0,7,6,2] [] [] t133953 = true := by
  dsimp only [t133953, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169244_ok,t169245_ok,t169246_ok]
  decide +kernel
def t133952 : CertTree := (.conflictDup 0 3 8 11)
theorem t133952_ok : checkTreeNode 12 85 12 [1,3,11,0,5,9,10,0,7,6,2] [] [] t133952 = true := by
  decide +kernel
def t133951 : CertTree := (.dual 48 [(2,p 0x2e5a0e250610828f34518828c2),(1,p 0x17250710830d2c418820c2),(2,p 0x17210710830d24418820c2),(3,p 0x890838b1c318818c2),(1,p 0x84202108)] [])
theorem t133951_ok : checkTreeNode 12 85 12 [1,3,0,0,5,9,10,0,7,6,2] [11] [] t133951 = true := by
  decide +kernel
def t133950 : CertTree := (.branch false t169241 [(2,t169242),(5,t169243)])
theorem t133950_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,11,10,7,6,2] [] [] t133950 = true := by
  dsimp only [t133950, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169241_ok,t169242_ok,t169243_ok]
  decide +kernel
def t133949 : CertTree := (.conflictDup 3 6 7 11)
theorem t133949_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,0,10,7,6,2] [] [] t133949 = true := by
  decide +kernel
def t133948 : CertTree := (.conflictDup 0 3 8 11)
theorem t133948_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,0,10,7,6,2] [] [] t133948 = true := by
  decide +kernel
def t133947 : CertTree := (.dual 48 [(2,p 0x174c8314398834518828c2),(1,p 0x1344731431882c418820c2),(2,p 0x11447314318824418820c2),(3,p 0x89e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t133947_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,0,10,7,6,2] [11] [] t133947 = true := by
  decide +kernel
def t133946 : CertTree := (.branch false t169238 [(2,t169239),(5,t169240)])
theorem t133946_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,10,11,7,6,2] [] [] t133946 = true := by
  dsimp only [t133946, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169238_ok,t169239_ok,t169240_ok]
  decide +kernel
def t133945 : CertTree := (.branch false t169235 [(2,t169236),(7,t169237)])
theorem t133945_ok : checkTreeNode 12 85 12 [1,3,0,9,5,11,10,0,7,6,2] [] [] t133945 = true := by
  dsimp only [t133945, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t169235_ok,t169236_ok,t169237_ok]
  decide +kernel
def t133944 : CertTree := (.conflictDup 0 3 8 11)
theorem t133944_ok : checkTreeNode 12 85 12 [1,3,11,9,5,0,10,0,7,6,2] [] [] t133944 = true := by
  decide +kernel
def t133943 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t133943_ok : checkTreeNode 12 85 12 [1,3,0,9,5,0,10,0,7,6,2] [11] [] t133943 = true := by
  decide +kernel
def t95683 : CertTree := (.branch false t134031 [(2,t134032),(4,t134033),(6,t134034)])
theorem t95683_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,7,9,8,2] [] [] t95683 = true := by
  dsimp only [t95683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134031_ok,t134032_ok,t134033_ok,t134034_ok]
  decide +kernel
def t95682 : CertTree := (.branch false t134027 [(2,t134028),(4,t134029),(8,t134030)])
theorem t95682_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,9,7,0,8,2] [] [] t95682 = true := by
  dsimp only [t95682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134027_ok,t134028_ok,t134029_ok,t134030_ok]
  decide +kernel
def t95681 : CertTree := (.branch false t134023 [(2,t134024),(6,t134025),(8,t134026)])
theorem t95681_ok : checkTreeNode 12 85 11 [1,3,0,6,9,5,0,7,0,8,2] [] [] t95681 = true := by
  dsimp only [t95681, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134023_ok,t134024_ok,t134025_ok,t134026_ok]
  decide +kernel
def t95680 : CertTree := (.conflictDup 6 8 8 10)
theorem t95680_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,10,7,8,9,2] [] [] t95680 = true := by
  decide +kernel
def t95679 : CertTree := (.conflictDup 4 6 7 9)
theorem t95679_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,0,7,8,9,2] [] [] t95679 = true := by
  decide +kernel
def t95678 : CertTree := (.conflictDup 1 4 8 11)
theorem t95678_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,0,7,8,9,2] [] [] t95678 = true := by
  decide +kernel
def t95677 : CertTree := (.dual 48 [(2,p 0x1724e622394834518828c2),(1,p 0x1320e61e31482c418820c2),(2,p 0x1120e61e314824418820c2),(3,p 0x111ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t95677_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,0,7,8,9,2] [10] [] t95677 = true := by
  decide +kernel
def t95676 : CertTree := (.branch false t134020 [(2,t134021),(4,t134022)])
theorem t95676_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,9,7,8,10,2] [] [] t95676 = true := by
  dsimp only [t95676, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134020_ok,t134021_ok,t134022_ok]
  decide +kernel
def t95675 : CertTree := (.conflictDup 4 6 7 9)
theorem t95675_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,9,7,8,0,2] [] [] t95675 = true := by
  decide +kernel
def t95674 : CertTree := (.conflictDup 2 4 6 8)
theorem t95674_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,9,7,8,0,2] [] [] t95674 = true := by
  decide +kernel
def t95673 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t95673_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,9,7,8,0,2] [10] [] t95673 = true := by
  decide +kernel
def t95672 : CertTree := (.advance 9 11 t134019)
theorem t95672_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,7,10,9,2] [] [] t95672 = true := by
  dsimp only [t95672, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134019_ok]
  decide +kernel
def t95671 : CertTree := (.conflictDup 4 6 6 8)
theorem t95671_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,8,7,0,9,2] [] [] t95671 = true := by
  decide +kernel
def t95670 : CertTree := (.conflictDup 0 4 5 8)
theorem t95670_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,8,7,0,9,2] [] [] t95670 = true := by
  decide +kernel
def t95669 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t95669_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,7,0,9,2] [10] [] t95669 = true := by
  decide +kernel
def t95668 : CertTree := (.branch false t134016 [(2,t134017),(4,t134018)])
theorem t95668_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,7,9,10,2] [] [] t95668 = true := by
  dsimp only [t95668, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134016_ok,t134017_ok,t134018_ok]
  decide +kernel
def t95667 : CertTree := (.conflictDup 3 5 7 9)
theorem t95667_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,8,7,9,0,2] [] [] t95667 = true := by
  decide +kernel
def t95666 : CertTree := (.conflictDup 2 4 7 9)
theorem t95666_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,8,7,9,0,2] [] [] t95666 = true := by
  decide +kernel
def t95665 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t95665_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,8,7,9,0,2] [10] [] t95665 = true := by
  decide +kernel
def t95664 : CertTree := (.conflictDup 3 6 8 10)
theorem t95664_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,7,10,9,2] [] [] t95664 = true := by
  decide +kernel
def t95663 : CertTree := (.advance 9 11 t134015)
theorem t95663_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,10,7,0,9,2] [] [] t95663 = true := by
  dsimp only [t95663, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134015_ok]
  decide +kernel
def t95662 : CertTree := (.conflictDup 1 3 4 6)
theorem t95662_ok : checkTreeNode 12 85 11 [1,3,10,6,8,5,0,7,0,9,2] [] [] t95662 = true := by
  decide +kernel
def t95661 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t95661_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,7,0,9,2] [10] [] t95661 = true := by
  decide +kernel
def t95660 : CertTree := (.conflictDup 3 6 8 10)
theorem t95660_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,7,9,10,2] [] [] t95660 = true := by
  decide +kernel
def t95659 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95659_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,10,7,9,0,2] [] [] t95659 = true := by
  decide +kernel
def t95658 : CertTree := (.conflictDup 2 4 7 9)
theorem t95658_ok : checkTreeNode 12 85 11 [1,3,10,6,8,5,0,7,9,0,2] [] [] t95658 = true := by
  decide +kernel
def t95657 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95657_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,0,7,9,0,2] [10] [] t95657 = true := by
  decide +kernel
def t95656 : CertTree := (.branch false t134011 [(2,t134012),(4,t134013),(7,t134014)])
theorem t95656_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,0,9,8,2] [] [] t95656 = true := by
  dsimp only [t95656, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134011_ok,t134012_ok,t134013_ok,t134014_ok]
  decide +kernel
def t95655 : CertTree := (.branch false t134007 [(2,t134008),(4,t134009),(8,t134010)])
theorem t95655_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,9,0,8,2] [] [] t95655 = true := by
  dsimp only [t95655, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134007_ok,t134008_ok,t134009_ok,t134010_ok]
  decide +kernel
def t95654 : CertTree := (.branch false t134003 [(2,t134004),(7,t134005),(8,t134006)])
theorem t95654_ok : checkTreeNode 12 85 11 [1,3,0,6,9,5,7,0,0,8,2] [] [] t95654 = true := by
  dsimp only [t95654, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134003_ok,t134004_ok,t134005_ok,t134006_ok]
  decide +kernel
def t95653 : CertTree := (.conflictDup 6 8 8 10)
theorem t95653_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,10,8,9,2] [] [] t95653 = true := by
  decide +kernel
def t95652 : CertTree := (.advance 9 11 t134002)
theorem t95652_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,7,0,8,9,2] [] [] t95652 = true := by
  dsimp only [t95652, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134002_ok]
  decide +kernel
def t95651 : CertTree := (.conflictDup 1 4 8 11)
theorem t95651_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,7,0,8,9,2] [] [] t95651 = true := by
  decide +kernel
def t95650 : CertTree := (.dual 48 [(2,p 0x2e5a0e250622394834518828c2),(1,p 0x2e4a0e21061e31482c418820c2),(2,p 0x2e420e21061e314824418820c2),(3,p 0x1121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t95650_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,0,8,9,2] [10] [] t95650 = true := by
  decide +kernel
def t95649 : CertTree := (.conflictDup 5 7 9 11)
theorem t95649_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,9,8,10,2] [] [] t95649 = true := by
  decide +kernel
def t95648 : CertTree := (.conflictDup 3 5 6 8)
theorem t95648_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,7,9,8,0,2] [] [] t95648 = true := by
  decide +kernel
def t95647 : CertTree := (.conflictDup 2 4 6 8)
theorem t95647_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,7,9,8,0,2] [] [] t95647 = true := by
  decide +kernel
def t95646 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t95646_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,9,8,0,2] [10] [] t95646 = true := by
  decide +kernel
def t95645 : CertTree := (.conflictDup 5 7 9 11)
theorem t95645_ok : checkTreeNode 12 85 11 [1,3,0,6,9,5,7,0,8,10,2] [] [] t95645 = true := by
  decide +kernel
def t95644 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95644_ok : checkTreeNode 12 85 11 [1,3,0,6,9,5,7,10,8,0,2] [] [] t95644 = true := by
  decide +kernel
def t95643 : CertTree := (.conflictDup 0 3 4 6)
theorem t95643_ok : checkTreeNode 12 85 11 [1,3,10,6,9,5,7,0,8,0,2] [] [] t95643 = true := by
  decide +kernel
def t95642 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95642_ok : checkTreeNode 12 85 11 [1,3,0,6,9,5,7,0,8,0,2] [10] [] t95642 = true := by
  decide +kernel
def t95641 : CertTree := (.advance 9 11 t134001)
theorem t95641_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,8,10,9,2] [] [] t95641 = true := by
  dsimp only [t95641, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134001_ok]
  decide +kernel
def t95640 : CertTree := (.conflictDup 4 6 6 8)
theorem t95640_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,7,8,0,9,2] [] [] t95640 = true := by
  decide +kernel
def t95639 : CertTree := (.conflictDup 0 4 5 8)
theorem t95639_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,7,8,0,9,2] [] [] t95639 = true := by
  decide +kernel
def t95638 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e252622394834518828c2),(1,p 0x2e5a5025271e31482c418820c2),(2,p 0x172d281e314824418820c2),(3,p 0x2d291a29481c318818c2),(1,p 0x294a)] [])
theorem t95638_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,8,0,9,2] [10] [] t95638 = true := by
  decide +kernel
def t95637 : CertTree := (.conflictDup 5 7 9 11)
theorem t95637_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,8,9,10,2] [] [] t95637 = true := by
  decide +kernel
def t95636 : CertTree := (.conflictDup 4 6 6 8)
theorem t95636_ok : checkTreeNode 12 85 11 [1,3,0,6,10,5,7,8,9,0,2] [] [] t95636 = true := by
  decide +kernel
def t95635 : CertTree := (.conflictDup 0 4 5 8)
theorem t95635_ok : checkTreeNode 12 85 11 [1,3,10,6,0,5,7,8,9,0,2] [] [] t95635 = true := by
  decide +kernel
def t95634 : CertTree := (.dual 48 [(2,p 0x5cb5245a902d4722394834518828c2),(1,p 0x2e5a922d481e31482c418820c2),(2,p 0x2e5a922d481e314824418820c2),(3,p 0x172d491a29481c318818c2),(1,p 0xb528294a)] [])
theorem t95634_ok : checkTreeNode 12 85 11 [1,3,0,6,0,5,7,8,9,0,2] [10] [] t95634 = true := by
  decide +kernel
def t95633 : CertTree := (.conflictDup 3 6 8 10)
theorem t95633_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,7,0,10,9,2] [] [] t95633 = true := by
  decide +kernel
def t95632 : CertTree := (.advance 9 11 t134000)
theorem t95632_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,7,10,0,9,2] [] [] t95632 = true := by
  dsimp only [t95632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t134000_ok]
  decide +kernel
def t95631 : CertTree := (.conflictDup 0 4 4 7)
theorem t95631_ok : checkTreeNode 12 85 11 [1,3,10,6,8,5,7,0,0,9,2] [] [] t95631 = true := by
  decide +kernel
def t95630 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t95630_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,7,0,0,9,2] [10] [] t95630 = true := by
  decide +kernel
def t95629 : CertTree := (.conflictDup 5 7 9 11)
theorem t95629_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,7,0,9,10,2] [] [] t95629 = true := by
  decide +kernel
def t95628 : CertTree := (.conflictDup 3 6 7 9)
theorem t95628_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,7,10,9,0,2] [] [] t95628 = true := by
  decide +kernel
def t95627 : CertTree := (.conflictDup 0 4 4 7)
theorem t95627_ok : checkTreeNode 12 85 11 [1,3,10,6,8,5,7,0,9,0,2] [] [] t95627 = true := by
  decide +kernel
def t95626 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95626_ok : checkTreeNode 12 85 11 [1,3,0,6,8,5,7,0,9,0,2] [10] [] t95626 = true := by
  decide +kernel
def t95625 : CertTree := (.branch false t133996 [(2,t133997),(6,t133998),(7,t133999)])
theorem t95625_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,0,9,8,2] [] [] t95625 = true := by
  dsimp only [t95625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133996_ok,t133997_ok,t133998_ok,t133999_ok]
  decide +kernel
def t95624 : CertTree := (.branch false t133992 [(2,t133993),(6,t133994),(8,t133995)])
theorem t95624_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,9,0,8,2] [] [] t95624 = true := by
  dsimp only [t95624, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133992_ok,t133993_ok,t133994_ok,t133995_ok]
  decide +kernel
def t95623 : CertTree := (.branch false t133988 [(2,t133989),(7,t133990),(8,t133991)])
theorem t95623_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,9,0,0,8,2] [] [] t95623 = true := by
  dsimp only [t95623, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133988_ok,t133989_ok,t133990_ok,t133991_ok]
  decide +kernel
def t95622 : CertTree := (.conflictDup 3 6 7 9)
theorem t95622_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,10,8,9,2] [] [] t95622 = true := by
  decide +kernel
def t95621 : CertTree := (.advance 9 11 t133987)
theorem t95621_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,10,0,8,9,2] [] [] t95621 = true := by
  dsimp only [t95621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133987_ok]
  decide +kernel
def t95620 : CertTree := (.conflictDup 1 4 8 11)
theorem t95620_ok : checkTreeNode 12 85 11 [1,3,10,6,7,5,0,0,8,9,2] [] [] t95620 = true := by
  decide +kernel
def t95619 : CertTree := (.dual 48 [(2,p 0x2eb92730839439c834518828c2),(1,p 0x174c839839ca2c418820c2),(2,p 0x1744839839ca24418820c2),(3,p 0x8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t95619_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,0,8,9,2] [10] [] t95619 = true := by
  decide +kernel
def t95618 : CertTree := (.conflictDup 4 6 9 11)
theorem t95618_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,9,8,10,2] [] [] t95618 = true := by
  decide +kernel
def t95617 : CertTree := (.dual 12 [(1,p 0x2e5a922d4816a38b518528a34618830c2)] [])
theorem t95617_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,10,9,8,0,2] [] [] t95617 = true := by
  decide +kernel
def t95616 : CertTree := (.conflictDup 1 3 3 5)
theorem t95616_ok : checkTreeNode 12 85 11 [1,3,10,6,7,5,0,9,8,0,2] [] [] t95616 = true := by
  decide +kernel
def t95615 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95615_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,9,8,0,2] [10] [] t95615 = true := by
  decide +kernel
def t95614 : CertTree := (.conflictDup 4 6 9 11)
theorem t95614_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,9,0,8,10,2] [] [] t95614 = true := by
  decide +kernel
def t95613 : CertTree := (.conflictDup 3 6 7 9)
theorem t95613_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,9,10,8,0,2] [] [] t95613 = true := by
  decide +kernel
def t95612 : CertTree := (.conflictDup 0 3 5 7)
theorem t95612_ok : checkTreeNode 12 85 11 [1,3,10,6,7,5,9,0,8,0,2] [] [] t95612 = true := by
  decide +kernel
def t95611 : CertTree := (.dual 48 [(2,p 0x5cb524b968389418420a34518828c2),(1,p 0x2e5a925c941c420c2c418820c2),(2,p 0x2e5a925c841c420c24418820c2),(3,p 0x172d4922420e1c318818c2),(1,p 0xb5284210)] [])
theorem t95611_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,9,0,8,0,2] [10] [] t95611 = true := by
  decide +kernel
def t95610 : CertTree := (.conflictDup 3 6 7 9)
theorem t95610_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,8,10,9,2] [] [] t95610 = true := by
  decide +kernel
def t95609 : CertTree := (.conflictDup 3 6 6 8)
theorem t95609_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,10,8,0,9,2] [] [] t95609 = true := by
  decide +kernel
def t95608 : CertTree := (.conflictDup 1 3 3 5)
theorem t95608_ok : checkTreeNode 12 85 11 [1,3,10,6,7,5,0,8,0,9,2] [] [] t95608 = true := by
  decide +kernel
def t95607 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t95607_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,8,0,9,2] [10] [] t95607 = true := by
  decide +kernel
def t95606 : CertTree := (.conflictDup 4 6 9 11)
theorem t95606_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,8,9,10,2] [] [] t95606 = true := by
  decide +kernel
def t95605 : CertTree := (.conflictDup 3 6 6 8)
theorem t95605_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,10,8,9,0,2] [] [] t95605 = true := by
  decide +kernel
def t95604 : CertTree := (.conflictDup 1 3 3 5)
theorem t95604_ok : checkTreeNode 12 85 11 [1,3,10,6,7,5,0,8,9,0,2] [] [] t95604 = true := by
  decide +kernel
def t95603 : CertTree := (.dual 48 [(2,p 0xb96a48b520b92730839439c834518828c2),(1,p 0x5cb5245a904c839839ca2c418820c2),(2,p 0x5cb5245a9044839839ca24418820c2),(3,p 0x172d492239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t95603_ok : checkTreeNode 12 85 11 [1,3,0,6,7,5,0,8,9,0,2] [10] [] t95603 = true := by
  decide +kernel
def t95598 : CertTree := (.branch false t133963 [(2,t133964),(3,t133965),(5,t133966)])
theorem t95598_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,10,9,7,6,2] [] [] t95598 = true := by
  dsimp only [t95598, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133963_ok,t133964_ok,t133965_ok,t133966_ok]
  decide +kernel
def t95597 : CertTree := (.conflictDup 4 6 8 11)
theorem t95597_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,0,9,7,6,2] [] [] t95597 = true := by
  decide +kernel
def t95596 : CertTree := (.conflictDup 3 5 8 11)
theorem t95596_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,0,9,7,6,2] [] [] t95596 = true := by
  decide +kernel
def t95595 : CertTree := (.conflictDup 1 3 8 10)
theorem t95595_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,0,9,7,6,2] [] [] t95595 = true := by
  decide +kernel
def t95594 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t95594_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,0,9,7,6,2] [10] [] t95594 = true := by
  decide +kernel
def t95593 : CertTree := (.branch false t133959 [(2,t133960),(3,t133961),(5,t133962)])
theorem t95593_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,9,10,7,6,2] [] [] t95593 = true := by
  dsimp only [t95593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133959_ok,t133960_ok,t133961_ok,t133962_ok]
  decide +kernel
def t95592 : CertTree := (.conflictDup 4 6 8 11)
theorem t95592_ok : checkTreeNode 12 85 11 [1,3,0,0,5,10,9,0,7,6,2] [] [] t95592 = true := by
  decide +kernel
def t95591 : CertTree := (.conflictDup 3 5 8 11)
theorem t95591_ok : checkTreeNode 12 85 11 [1,3,0,10,5,0,9,0,7,6,2] [] [] t95591 = true := by
  decide +kernel
def t95590 : CertTree := (.conflictDup 1 3 8 10)
theorem t95590_ok : checkTreeNode 12 85 11 [1,3,10,0,5,0,9,0,7,6,2] [] [] t95590 = true := by
  decide +kernel
def t95589 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t95589_ok : checkTreeNode 12 85 11 [1,3,0,0,5,0,9,0,7,6,2] [10] [] t95589 = true := by
  decide +kernel
def t95588 : CertTree := (.branch false t133955 [(2,t133956),(3,t133957),(6,t133958)])
theorem t95588_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,0,10,7,6,2] [] [] t95588 = true := by
  dsimp only [t95588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133955_ok,t133956_ok,t133957_ok,t133958_ok]
  decide +kernel
def t95587 : CertTree := (.branch false t133951 [(2,t133952),(3,t133953),(7,t133954)])
theorem t95587_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,10,0,7,6,2] [] [] t95587 = true := by
  dsimp only [t95587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133951_ok,t133952_ok,t133953_ok,t133954_ok]
  decide +kernel
def t95586 : CertTree := (.conflictDup 3 5 8 11)
theorem t95586_ok : checkTreeNode 12 85 11 [1,3,0,10,5,9,0,0,7,6,2] [] [] t95586 = true := by
  decide +kernel
def t95585 : CertTree := (.conflictDup 1 3 8 10)
theorem t95585_ok : checkTreeNode 12 85 11 [1,3,10,0,5,9,0,0,7,6,2] [] [] t95585 = true := by
  decide +kernel
def t95584 : CertTree := (.dual 48 [(2,p 0x5d724e610728f34518828c2),(1,p 0x5d320e60e728d2c418820c2),(2,p 0x5d120e60e728d24418820c2),(3,p 0x2288e730b1c318818c2),(1,p 0x44739c2108)] [])
theorem t95584_ok : checkTreeNode 12 85 11 [1,3,0,0,5,9,0,0,7,6,2] [10] [] t95584 = true := by
  decide +kernel
def t95583 : CertTree := (.branch false t133947 [(2,t133948),(5,t133949),(6,t133950)])
theorem t95583_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,0,10,7,6,2] [] [] t95583 = true := by
  dsimp only [t95583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133947_ok,t133948_ok,t133949_ok,t133950_ok]
  decide +kernel
def t95582 : CertTree := (.branch false t133943 [(2,t133944),(5,t133945),(7,t133946)])
theorem t95582_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,10,0,7,6,2] [] [] t95582 = true := by
  dsimp only [t95582, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t133943_ok,t133944_ok,t133945_ok,t133946_ok]
  decide +kernel
def t95581 : CertTree := (.conflictDup 4 6 8 11)
theorem t95581_ok : checkTreeNode 12 85 11 [1,3,0,9,5,10,0,0,7,6,2] [] [] t95581 = true := by
  decide +kernel
def t95580 : CertTree := (.conflictDup 1 3 8 10)
theorem t95580_ok : checkTreeNode 12 85 11 [1,3,10,9,5,0,0,0,7,6,2] [] [] t95580 = true := by
  decide +kernel
def t95579 : CertTree := (.dual 48 [(2,p 0x5d74c8314398834518828c2),(1,p 0x5d344731431882c418820c2),(2,p 0x5d1447314318824418820c2),(3,p 0x2289e318a1c318818c2),(1,p 0x89e318c)] [])
theorem t95579_ok : checkTreeNode 12 85 11 [1,3,0,9,5,0,0,0,7,6,2] [10] [] t95579 = true := by
  decide +kernel
def t58398 : CertTree := (.advance 9 11 t95683)
theorem t58398_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,7,9,8,2] [] [] t58398 = true := by
  dsimp only [t58398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95683_ok]
  decide +kernel
def t58397 : CertTree := (.advance 9 11 t95682)
theorem t58397_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,9,7,0,8,2] [] [] t58397 = true := by
  dsimp only [t58397, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95682_ok]
  decide +kernel
def t58396 : CertTree := (.advance 9 11 t95681)
theorem t58396_ok : checkTreeNode 12 85 10 [1,3,0,6,9,5,0,7,0,8,2] [] [] t58396 = true := by
  dsimp only [t58396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95681_ok]
  decide +kernel
def t58395 : CertTree := (.dual 10000 [(1429,p 0xb92941120e61a3148),(1428,p 0xa9294111ce61a2948)] [])
theorem t58395_ok : checkTreeNode 12 85 10 [1,3,9,6,0,5,0,7,0,8,2] [] [] t58395 = true := by
  decide +kernel
def t58394 : CertTree := (.dual 48 [(2,p 0xb96941724e622394834518828c2),(1,p 0xb96941320e61e31482c418820c2),(2,p 0xb96941120e61e314824418820c2),(3,p 0x1694911ce61a29481c318818c2),(1,p 0x739c294a)] [])
theorem t58394_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,7,0,8,2] [9] [] t58394 = true := by
  decide +kernel
def t58393 : CertTree := (.branch false t95677 [(2,t95678),(4,t95679),(6,t95680)])
theorem t58393_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,7,8,9,2] [] [] t58393 = true := by
  dsimp only [t58393, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95677_ok,t95678_ok,t95679_ok,t95680_ok]
  decide +kernel
def t58392 : CertTree := (.branch false t95673 [(2,t95674),(4,t95675),(9,t95676)])
theorem t58392_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,9,7,8,0,2] [] [] t58392 = true := by
  dsimp only [t58392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95673_ok,t95674_ok,t95675_ok,t95676_ok]
  decide +kernel
def t58391 : CertTree := (.conflictDup 3 5 7 9)
theorem t58391_ok : checkTreeNode 12 85 10 [1,3,0,6,9,5,0,7,8,0,2] [] [] t58391 = true := by
  decide +kernel
def t58390 : CertTree := (.conflictDup 2 4 7 9)
theorem t58390_ok : checkTreeNode 12 85 10 [1,3,9,6,0,5,0,7,8,0,2] [] [] t58390 = true := by
  decide +kernel
def t58389 : CertTree := (.dual 48 [(2,p 0x172d4916a41724e622394834518828c2),(1,p 0x172d4916a41320e61e31482c418820c2),(2,p 0x172d4916a41120e61e314824418820c2),(3,p 0xb96a4911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t58389_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,0,7,8,0,2] [9] [] t58389 = true := by
  decide +kernel
def t58388 : CertTree := (.branch false t95669 [(2,t95670),(4,t95671),(8,t95672)])
theorem t58388_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,8,7,0,9,2] [] [] t58388 = true := by
  dsimp only [t58388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95669_ok,t95670_ok,t95671_ok,t95672_ok]
  decide +kernel
def t58387 : CertTree := (.branch false t95665 [(2,t95666),(4,t95667),(9,t95668)])
theorem t58387_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,8,7,9,0,2] [] [] t58387 = true := by
  dsimp only [t58387, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95665_ok,t95666_ok,t95667_ok,t95668_ok]
  decide +kernel
def t58386 : CertTree := (.conflictDup 3 5 6 8)
theorem t58386_ok : checkTreeNode 12 85 10 [1,3,0,6,9,5,8,7,0,0,2] [] [] t58386 = true := by
  decide +kernel
def t58385 : CertTree := (.conflictDup 2 4 6 8)
theorem t58385_ok : checkTreeNode 12 85 10 [1,3,9,6,0,5,8,7,0,0,2] [] [] t58385 = true := by
  decide +kernel
def t58384 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58384_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,8,7,0,0,2] [9] [] t58384 = true := by
  decide +kernel
def t58383 : CertTree := (.branch false t95661 [(2,t95662),(6,t95663),(8,t95664)])
theorem t58383_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,0,7,0,9,2] [] [] t58383 = true := by
  dsimp only [t58383, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95661_ok,t95662_ok,t95663_ok,t95664_ok]
  decide +kernel
def t58382 : CertTree := (.branch false t95657 [(2,t95658),(6,t95659),(9,t95660)])
theorem t58382_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,0,7,9,0,2] [] [] t58382 = true := by
  dsimp only [t58382, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95657_ok,t95658_ok,t95659_ok,t95660_ok]
  decide +kernel
def t58381 : CertTree := (.conflictDup 3 5 5 7)
theorem t58381_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,9,7,0,0,2] [] [] t58381 = true := by
  decide +kernel
def t58380 : CertTree := (.conflictDup 0 3 4 6)
theorem t58380_ok : checkTreeNode 12 85 10 [1,3,9,6,8,5,0,7,0,0,2] [] [] t58380 = true := by
  decide +kernel
def t58379 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t58379_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,0,7,0,0,2] [9] [] t58379 = true := by
  decide +kernel
def t58378 : CertTree := (.advance 9 11 t95656)
theorem t58378_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,7,0,9,8,2] [] [] t58378 = true := by
  dsimp only [t58378, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95656_ok]
  decide +kernel
def t58377 : CertTree := (.advance 9 11 t95655)
theorem t58377_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,7,9,0,8,2] [] [] t58377 = true := by
  dsimp only [t58377, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95655_ok]
  decide +kernel
def t58376 : CertTree := (.advance 9 11 t95654)
theorem t58376_ok : checkTreeNode 12 85 10 [1,3,0,6,9,5,7,0,0,8,2] [] [] t58376 = true := by
  dsimp only [t58376, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95654_ok]
  decide +kernel
def t58375 : CertTree := (.conflictDup 1 3 5 7)
theorem t58375_ok : checkTreeNode 12 85 10 [1,3,9,6,0,5,7,0,0,8,2] [] [] t58375 = true := by
  decide +kernel
def t58374 : CertTree := (.dual 48 [(2,p 0xbae5a0e250622394834518828c2),(1,p 0xbae4a0e21061e31482c418820c2),(2,p 0xbae420e21061e314824418820c2),(3,p 0x5d121071a29481c318818c2),(1,p 0x8420294a)] [])
theorem t58374_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,7,0,0,8,2] [9] [] t58374 = true := by
  decide +kernel
def t58373 : CertTree := (.branch false t95650 [(2,t95651),(4,t95652),(7,t95653)])
theorem t58373_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,7,0,8,9,2] [] [] t58373 = true := by
  dsimp only [t58373, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95650_ok,t95651_ok,t95652_ok,t95653_ok]
  decide +kernel
def t58372 : CertTree := (.branch false t95646 [(2,t95647),(4,t95648),(9,t95649)])
theorem t58372_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,7,9,8,0,2] [] [] t58372 = true := by
  dsimp only [t58372, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95646_ok,t95647_ok,t95648_ok,t95649_ok]
  decide +kernel
def t58371 : CertTree := (.branch false t95642 [(2,t95643),(7,t95644),(9,t95645)])
theorem t58371_ok : checkTreeNode 12 85 10 [1,3,0,6,9,5,7,0,8,0,2] [] [] t58371 = true := by
  dsimp only [t58371, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95642_ok,t95643_ok,t95644_ok,t95645_ok]
  decide +kernel
def t58370 : CertTree := (.conflictDup 1 3 5 7)
theorem t58370_ok : checkTreeNode 12 85 10 [1,3,9,6,0,5,7,0,8,0,2] [] [] t58370 = true := by
  decide +kernel
def t58369 : CertTree := (.dual 48 [(2,p 0x172d492e5a0e250622394834518828c2),(1,p 0x172d492e4a0e21061e31482c418820c2),(2,p 0x172d492e420e21061e314824418820c2),(3,p 0xb96a49121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t58369_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,7,0,8,0,2] [9] [] t58369 = true := by
  decide +kernel
def t58368 : CertTree := (.branch false t95638 [(2,t95639),(4,t95640),(8,t95641)])
theorem t58368_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,7,8,0,9,2] [] [] t58368 = true := by
  dsimp only [t58368, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95638_ok,t95639_ok,t95640_ok,t95641_ok]
  decide +kernel
def t58367 : CertTree := (.branch false t95634 [(2,t95635),(4,t95636),(9,t95637)])
theorem t58367_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,7,8,9,0,2] [] [] t58367 = true := by
  dsimp only [t58367, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95634_ok,t95635_ok,t95636_ok,t95637_ok]
  decide +kernel
def t58366 : CertTree := (.conflictDup 3 5 6 8)
theorem t58366_ok : checkTreeNode 12 85 10 [1,3,0,6,9,5,7,8,0,0,2] [] [] t58366 = true := by
  decide +kernel
def t58365 : CertTree := (.conflictDup 2 4 6 8)
theorem t58365_ok : checkTreeNode 12 85 10 [1,3,9,6,0,5,7,8,0,0,2] [] [] t58365 = true := by
  decide +kernel
def t58364 : CertTree := (.dual 48 [(2,p 0x175cb4a05a4e252622394834518828c2),(1,p 0xbae5a5025271e31482c418820c2),(2,p 0x5d72d281e314824418820c2),(3,p 0x172d291a29481c318818c2),(1,p 0xb528294a)] [])
theorem t58364_ok : checkTreeNode 12 85 10 [1,3,0,6,0,5,7,8,0,0,2] [9] [] t58364 = true := by
  decide +kernel
def t58363 : CertTree := (.branch false t95630 [(2,t95631),(7,t95632),(8,t95633)])
theorem t58363_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,7,0,0,9,2] [] [] t58363 = true := by
  dsimp only [t58363, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95630_ok,t95631_ok,t95632_ok,t95633_ok]
  decide +kernel
def t58362 : CertTree := (.branch false t95626 [(2,t95627),(7,t95628),(9,t95629)])
theorem t58362_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,7,0,9,0,2] [] [] t58362 = true := by
  dsimp only [t58362, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95626_ok,t95627_ok,t95628_ok,t95629_ok]
  decide +kernel
def t58361 : CertTree := (.dual 10005 [(667,p 0xbae5a502d271693094944a483c718838c2),(666,p 0x2e4a52)] [])
theorem t58361_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,7,9,0,0,2] [] [] t58361 = true := by
  decide +kernel
def t58360 : CertTree := (.conflictDup 1 3 5 7)
theorem t58360_ok : checkTreeNode 12 85 10 [1,3,9,6,8,5,7,0,0,0,2] [] [] t58360 = true := by
  decide +kernel
def t58359 : CertTree := (.dual 48 [(2,p 0xbaeb968389418420a34518828c2),(1,p 0x5d75c941c420c2c418820c2),(2,p 0x5d75c841c420c24418820c2),(3,p 0x2eba2420e1c318818c2),(1,p 0xb5284210)] [])
theorem t58359_ok : checkTreeNode 12 85 10 [1,3,0,6,8,5,7,0,0,0,2] [9] [] t58359 = true := by
  decide +kernel
def t58358 : CertTree := (.advance 9 11 t95625)
theorem t58358_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,0,0,9,8,2] [] [] t58358 = true := by
  dsimp only [t58358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95625_ok]
  decide +kernel
def t58357 : CertTree := (.advance 9 11 t95624)
theorem t58357_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,0,9,0,8,2] [] [] t58357 = true := by
  dsimp only [t58357, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95624_ok]
  decide +kernel
def t58356 : CertTree := (.advance 9 11 t95623)
theorem t58356_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,9,0,0,8,2] [] [] t58356 = true := by
  dsimp only [t58356, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95623_ok]
  decide +kernel
def t58355 : CertTree := (.conflictDup 1 3 4 6)
theorem t58355_ok : checkTreeNode 12 85 10 [1,3,9,6,7,5,0,0,0,8,2] [] [] t58355 = true := by
  decide +kernel
def t58354 : CertTree := (.dual 48 [(2,p 0xbaeb92730839439c834518828c2),(1,p 0x5d74c839839ca2c418820c2),(2,p 0x5d744839839ca24418820c2),(3,p 0x2e8a239cc1c318818c2),(1,p 0x2239ce)] [])
theorem t58354_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,0,0,0,8,2] [9] [] t58354 = true := by
  decide +kernel
def t58353 : CertTree := (.branch false t95619 [(2,t95620),(6,t95621),(7,t95622)])
theorem t58353_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,0,0,8,9,2] [] [] t58353 = true := by
  dsimp only [t58353, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95619_ok,t95620_ok,t95621_ok,t95622_ok]
  decide +kernel
def t58352 : CertTree := (.branch false t95615 [(2,t95616),(6,t95617),(9,t95618)])
theorem t58352_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,0,9,8,0,2] [] [] t58352 = true := by
  dsimp only [t58352, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95615_ok,t95616_ok,t95617_ok,t95618_ok]
  decide +kernel
def t58351 : CertTree := (.branch false t95611 [(2,t95612),(7,t95613),(9,t95614)])
theorem t58351_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,9,0,8,0,2] [] [] t58351 = true := by
  dsimp only [t58351, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95611_ok,t95612_ok,t95613_ok,t95614_ok]
  decide +kernel
def t58350 : CertTree := (.conflictDup 1 3 4 6)
theorem t58350_ok : checkTreeNode 12 85 10 [1,3,9,6,7,5,0,0,8,0,2] [] [] t58350 = true := by
  decide +kernel
def t58349 : CertTree := (.dual 48 [(2,p 0x172d492eb92730839439c834518828c2),(1,p 0xb96a4974c839839ca2c418820c2),(2,p 0xb96a49744839839ca24418820c2),(3,p 0x5cb5248a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t58349_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,0,0,8,0,2] [9] [] t58349 = true := by
  decide +kernel
def t58348 : CertTree := (.branch false t95607 [(2,t95608),(6,t95609),(8,t95610)])
theorem t58348_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,0,8,0,9,2] [] [] t58348 = true := by
  dsimp only [t58348, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95607_ok,t95608_ok,t95609_ok,t95610_ok]
  decide +kernel
def t58347 : CertTree := (.branch false t95603 [(2,t95604),(6,t95605),(9,t95606)])
theorem t58347_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,0,8,9,0,2] [] [] t58347 = true := by
  dsimp only [t58347, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95603_ok,t95604_ok,t95605_ok,t95606_ok]
  decide +kernel
def t58346 : CertTree := (.dual 9997 [(833,p 0x5d72d281693894984a4a34618830c2),(834,p 0x2e4a52)] [])
theorem t58346_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,9,8,0,0,2] [] [] t58346 = true := by
  decide +kernel
def t58345 : CertTree := (.conflictDup 1 3 4 6)
theorem t58345_ok : checkTreeNode 12 85 10 [1,3,9,6,7,5,0,8,0,0,2] [] [] t58345 = true := by
  decide +kernel
def t58344 : CertTree := (.dual 48 [(2,p 0x175cb4a0b92730839439c834518828c2),(1,p 0xbae5a504c839839ca2c418820c2),(2,p 0xbae5a5044839839ca24418820c2),(3,p 0x172d292239cc1c318818c2),(1,p 0xb52839ce)] [])
theorem t58344_ok : checkTreeNode 12 85 10 [1,3,0,6,7,5,0,8,0,0,2] [9] [] t58344 = true := by
  decide +kernel
def t58339 : CertTree := (.branch false t95594 [(2,t95595),(3,t95596),(5,t95597),(6,t95598)])
theorem t58339_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,9,7,6,2] [] [] t58339 = true := by
  dsimp only [t58339, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95594_ok,t95595_ok,t95596_ok,t95597_ok,t95598_ok]
  decide +kernel
def t58338 : CertTree := (.branch false t95589 [(2,t95590),(3,t95591),(5,t95592),(7,t95593)])
theorem t58338_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,9,0,7,6,2] [] [] t58338 = true := by
  dsimp only [t58338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95589_ok,t95590_ok,t95591_ok,t95592_ok,t95593_ok]
  decide +kernel
def t58337 : CertTree := (.branch false t95584 [(2,t95585),(3,t95586),(6,t95587),(7,t95588)])
theorem t58337_ok : checkTreeNode 12 85 10 [1,3,0,0,5,9,0,0,7,6,2] [] [] t58337 = true := by
  dsimp only [t58337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95584_ok,t95585_ok,t95586_ok,t95587_ok,t95588_ok]
  decide +kernel
def t58336 : CertTree := (.branch false t95579 [(2,t95580),(5,t95581),(6,t95582),(7,t95583)])
theorem t58336_ok : checkTreeNode 12 85 10 [1,3,0,9,5,0,0,0,7,6,2] [] [] t58336 = true := by
  dsimp only [t58336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t95579_ok,t95580_ok,t95581_ok,t95582_ok,t95583_ok]
  decide +kernel
def t58335 : CertTree := (.conflictDup 0 3 8 10)
theorem t58335_ok : checkTreeNode 12 85 10 [1,3,9,0,5,0,0,0,7,6,2] [] [] t58335 = true := by
  decide +kernel
def t58334 : CertTree := (.dual 48 [(2,p 0xbae990628f34518828c2),(1,p 0xba688e628d2c418820c2),(2,p 0xba288e628d24418820c2),(3,p 0x8a278c628b1c318818c2),(1,p 0x113c63182108)] [])
theorem t58334_ok : checkTreeNode 12 85 10 [1,3,0,0,5,0,0,0,7,6,2] [9] [] t58334 = true := by
  decide +kernel
def t31022 : CertTree := (.branch false t58394 [(2,t58395),(4,t58396),(6,t58397),(8,t58398)])
theorem t31022_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,7,0,8,2] [] [] t31022 = true := by
  dsimp only [t31022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58394_ok,t58395_ok,t58396_ok,t58397_ok,t58398_ok]
  decide +kernel
def t31021 : CertTree := (.branch false t58389 [(2,t58390),(4,t58391),(6,t58392),(9,t58393)])
theorem t31021_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,7,8,0,2] [] [] t31021 = true := by
  dsimp only [t31021, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58389_ok,t58390_ok,t58391_ok,t58392_ok,t58393_ok]
  decide +kernel
def t31020 : CertTree := (.branch false t58384 [(2,t58385),(4,t58386),(8,t58387),(9,t58388)])
theorem t31020_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,8,7,0,0,2] [] [] t31020 = true := by
  dsimp only [t31020, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58384_ok,t58385_ok,t58386_ok,t58387_ok,t58388_ok]
  decide +kernel
def t31019 : CertTree := (.branch false t58379 [(2,t58380),(6,t58381),(8,t58382),(9,t58383)])
theorem t31019_ok : checkTreeNode 12 85 9 [1,3,0,6,8,5,0,7,0,0,2] [] [] t31019 = true := by
  dsimp only [t31019, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58379_ok,t58380_ok,t58381_ok,t58382_ok,t58383_ok]
  decide +kernel
def t31018 : CertTree := (.dual 10 [(1,p 0x2eb92941120e61a3148),(1,p 0x2eb9294111ce61a2948),(1,p 0xb9294911ce61a2948)] [])
theorem t31018_ok : checkTreeNode 12 85 9 [1,3,8,6,0,5,0,7,0,0,2] [] [] t31018 = true := by
  decide +kernel
def t31017 : CertTree := (.dual 48 [(2,p 0x2eb96941724e622394834518828c2),(1,p 0x2eb96941320e61e31482c418820c2),(2,p 0x2eb96941120e61e314824418820c2),(3,p 0xb9694911ce61a29481c318818c2),(1,p 0x16a50739c294a)] [])
theorem t31017_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,0,7,0,0,2] [8] [] t31017 = true := by
  decide +kernel
def t31016 : CertTree := (.branch false t58374 [(2,t58375),(4,t58376),(7,t58377),(8,t58378)])
theorem t31016_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,7,0,0,8,2] [] [] t31016 = true := by
  dsimp only [t31016, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58374_ok,t58375_ok,t58376_ok,t58377_ok,t58378_ok]
  decide +kernel
def t31015 : CertTree := (.branch false t58369 [(2,t58370),(4,t58371),(7,t58372),(9,t58373)])
theorem t31015_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,7,0,8,0,2] [] [] t31015 = true := by
  dsimp only [t31015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58369_ok,t58370_ok,t58371_ok,t58372_ok,t58373_ok]
  decide +kernel
def t31014 : CertTree := (.branch false t58364 [(2,t58365),(4,t58366),(8,t58367),(9,t58368)])
theorem t31014_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,7,8,0,0,2] [] [] t31014 = true := by
  dsimp only [t31014, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58364_ok,t58365_ok,t58366_ok,t58367_ok,t58368_ok]
  decide +kernel
def t31013 : CertTree := (.branch false t58359 [(2,t58360),(7,t58361),(8,t58362),(9,t58363)])
theorem t31013_ok : checkTreeNode 12 85 9 [1,3,0,6,8,5,7,0,0,0,2] [] [] t31013 = true := by
  dsimp only [t31013, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58359_ok,t58360_ok,t58361_ok,t58362_ok,t58363_ok]
  decide +kernel
def t31012 : CertTree := (.conflictDup 0 3 5 7)
theorem t31012_ok : checkTreeNode 12 85 9 [1,3,8,6,0,5,7,0,0,0,2] [] [] t31012 = true := by
  decide +kernel
def t31011 : CertTree := (.dual 48 [(2,p 0x2ebae5a0e250622394834518828c2),(1,p 0x2ebae4a0e21061e31482c418820c2),(2,p 0x2ebae420e21061e314824418820c2),(3,p 0x175d121071a29481c318818c2),(1,p 0x16a508420294a)] [])
theorem t31011_ok : checkTreeNode 12 85 9 [1,3,0,6,0,5,7,0,0,0,2] [8] [] t31011 = true := by
  decide +kernel
def t31010 : CertTree := (.branch false t58354 [(2,t58355),(6,t58356),(7,t58357),(8,t58358)])
theorem t31010_ok : checkTreeNode 12 85 9 [1,3,0,6,7,5,0,0,0,8,2] [] [] t31010 = true := by
  dsimp only [t31010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58354_ok,t58355_ok,t58356_ok,t58357_ok,t58358_ok]
  decide +kernel
def t31009 : CertTree := (.branch false t58349 [(2,t58350),(6,t58351),(7,t58352),(9,t58353)])
theorem t31009_ok : checkTreeNode 12 85 9 [1,3,0,6,7,5,0,0,8,0,2] [] [] t31009 = true := by
  dsimp only [t31009, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58349_ok,t58350_ok,t58351_ok,t58352_ok,t58353_ok]
  decide +kernel
def t31008 : CertTree := (.branch false t58344 [(2,t58345),(6,t58346),(8,t58347),(9,t58348)])
theorem t31008_ok : checkTreeNode 12 85 9 [1,3,0,6,7,5,0,8,0,0,2] [] [] t31008 = true := by
  dsimp only [t31008, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58344_ok,t58345_ok,t58346_ok,t58347_ok,t58348_ok]
  decide +kernel
def t31007 : CertTree := (.conflictDup 3 5 5 7)
theorem t31007_ok : checkTreeNode 12 85 9 [1,3,0,6,7,5,8,0,0,0,2] [] [] t31007 = true := by
  decide +kernel
def t31006 : CertTree := (.conflictDup 0 3 4 6)
theorem t31006_ok : checkTreeNode 12 85 9 [1,3,8,6,7,5,0,0,0,0,2] [] [] t31006 = true := by
  decide +kernel
def t31005 : CertTree := (.dual 48 [(2,p 0x2ebaeb92730839439c834518828c2),(1,p 0x175d74c839839ca2c418820c2),(2,p 0x175d744839839ca24418820c2),(3,p 0xbae8a239cc1c318818c2),(1,p 0x2d4a2239ce)] [])
theorem t31005_ok : checkTreeNode 12 85 9 [1,3,0,6,7,5,0,0,0,0,2] [8] [] t31005 = true := by
  decide +kernel
def t30992 : CertTree := (.branch false t58334 [(2,t58335),(3,t58336),(5,t58337),(6,t58338),(7,t58339)])
theorem t30992_ok : checkTreeNode 12 85 9 [1,3,0,0,5,0,0,0,7,6,2] [] [] t30992 = true := by
  dsimp only [t30992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t58334_ok,t58335_ok,t58336_ok,t58337_ok,t58338_ok,t58339_ok]
  decide +kernel
def t15537 : CertTree := (.branch false t31017 [(2,t31018),(4,t31019),(6,t31020),(8,t31021),(9,t31022)])
theorem t15537_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,0,7,0,0,2] [] [] t15537 = true := by
  dsimp only [t15537, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31017_ok,t31018_ok,t31019_ok,t31020_ok,t31021_ok,t31022_ok]
  decide +kernel
def t15536 : CertTree := (.branch false t31011 [(2,t31012),(4,t31013),(7,t31014),(8,t31015),(9,t31016)])
theorem t15536_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,7,0,0,0,2] [] [] t15536 = true := by
  dsimp only [t15536, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31011_ok,t31012_ok,t31013_ok,t31014_ok,t31015_ok,t31016_ok]
  decide +kernel
def t15535 : CertTree := (.branch false t31005 [(2,t31006),(6,t31007),(7,t31008),(8,t31009),(9,t31010)])
theorem t15535_ok : checkTreeNode 12 85 8 [1,3,0,6,7,5,0,0,0,0,2] [] [] t15535 = true := by
  dsimp only [t15535, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t31005_ok,t31006_ok,t31007_ok,t31008_ok,t31009_ok,t31010_ok]
  decide +kernel
def t15534 : CertTree := (.dual 8 [(1,p 0xbae9a641cc3462902946),(1,p 0x5d74511ce61a2948)] [])
theorem t15534_ok : checkTreeNode 12 85 8 [1,3,7,6,0,5,0,0,0,0,2] [] [] t15534 = true := by
  decide +kernel
def t15533 : CertTree := (.dual 48 [(2,p 0x5d75d724e622394834518828c2),(1,p 0x5d75d320e61e31482c418820c2),(2,p 0x5d75d120e61e314824418820c2),(3,p 0x5d74511ce61a29481c318818c2),(1,p 0x5a9444739c294a)] [])
theorem t15533_ok : checkTreeNode 12 85 8 [1,3,0,6,0,5,0,0,0,0,2] [7] [] t15533 = true := by
  decide +kernel
def t15525 : CertTree := (.advance 9 11 t30992)
theorem t15525_ok : checkTreeNode 12 85 8 [1,3,0,0,5,0,0,0,7,6,2] [] [] t15525 = true := by
  dsimp only [t15525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t30992_ok]
  decide +kernel
end Pure12L85
