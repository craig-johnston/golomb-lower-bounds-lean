import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t229291 : CertTree := (.conflictDup 1 3 7 10)
theorem t229291_ok : checkTreeNode 11 72 17 [1,13,11,10,5,4,3,16,6,2] [] [] t229291 = true := by
  decide +kernel
def t229290 : CertTree := (.dual 30 [(1,p 0xa94838a418420a),(2,p 0x54a41c420c),(2,p 0x5210)] [])
theorem t229290_ok : checkTreeNode 11 72 17 [1,13,11,10,5,4,3,0,6,2] [16] [] t229290 = true := by
  decide +kernel
def t227271 : CertTree := (.conflictDup 1 5 5 9)
theorem t227271_ok : checkTreeNode 11 72 16 [1,8,13,5,6,15,3,4,10,2] [] [] t227271 = true := by
  decide +kernel
def t227270 : CertTree := (.dual 30 [(1,p 0xa9062873103186),(2,p 0x4473143188),(2,p 0x1e318a),(1,p 0x318c)] [])
theorem t227270_ok : checkTreeNode 11 72 16 [1,8,13,5,6,0,3,4,10,2] [15] [] t227270 = true := by
  decide +kernel
def t227269 : CertTree := (.branch false t229290 [(7,t229291)])
theorem t227269_ok : checkTreeNode 11 72 16 [1,13,11,10,5,4,3,0,6,2] [] [] t227269 = true := by
  dsimp only [t227269, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t229290_ok,t229291_ok]
  decide +kernel
def t223446 : CertTree := (.branch false t227270 [(5,t227271)])
theorem t223446_ok : checkTreeNode 11 72 15 [1,8,13,5,6,0,3,4,10,2] [] [] t223446 = true := by
  dsimp only [t223446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227270_ok,t227271_ok]
  decide +kernel
def t223445 : CertTree := (.advance 3 5 t227269)
theorem t223445_ok : checkTreeNode 11 72 15 [1,13,11,10,5,4,3,0,6,2] [] [] t223445 = true := by
  dsimp only [t223445, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t227269_ok]
  decide +kernel
def t214459 : CertTree := (.conflictDup 5 7 7 10)
theorem t214459_ok : checkTreeNode 11 72 14 [1,8,0,5,6,13,3,4,10,2] [] [] t214459 = true := by
  decide +kernel
def t214458 : CertTree := (.advance 7 9 t223446)
theorem t214458_ok : checkTreeNode 11 72 14 [1,8,13,5,6,0,3,4,10,2] [] [] t214458 = true := by
  dsimp only [t214458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223446_ok]
  decide +kernel
def t214457 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t214457_ok : checkTreeNode 11 72 14 [1,8,0,5,6,0,3,4,10,2] [13] [] t214457 = true := by
  decide +kernel
def t214456 : CertTree := (.conflictDup 1 3 8 10)
theorem t214456_ok : checkTreeNode 11 72 14 [1,9,6,11,0,4,3,5,13,2] [] [] t214456 = true := by
  decide +kernel
def t214455 : CertTree := (.conflictDup 2 4 4 6)
theorem t214455_ok : checkTreeNode 11 72 14 [1,9,6,11,13,4,3,5,0,2] [] [] t214455 = true := by
  decide +kernel
def t214454 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t214454_ok : checkTreeNode 11 72 14 [1,9,6,11,0,4,3,5,0,2] [13] [] t214454 = true := by
  decide +kernel
def t214453 : CertTree := (.conflictDup 2 4 7 10)
theorem t214453_ok : checkTreeNode 11 72 14 [1,0,11,10,5,4,3,13,6,2] [] [] t214453 = true := by
  decide +kernel
def t214452 : CertTree := (.advance 0 2 t223445)
theorem t214452_ok : checkTreeNode 11 72 14 [1,13,11,10,5,4,3,0,6,2] [] [] t214452 = true := by
  dsimp only [t214452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t223445_ok]
  decide +kernel
def t214451 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t214451_ok : checkTreeNode 11 72 14 [1,0,11,10,5,4,3,0,6,2] [13] [] t214451 = true := by
  decide +kernel
def t214450 : CertTree := (.conflictDup 2 4 7 10)
theorem t214450_ok : checkTreeNode 11 72 14 [1,0,10,11,5,4,3,13,6,2] [] [] t214450 = true := by
  decide +kernel
def t214449 : CertTree := (.conflictDup 1 3 3 7)
theorem t214449_ok : checkTreeNode 11 72 14 [1,13,10,11,5,4,3,0,6,2] [] [] t214449 = true := by
  decide +kernel
def t214448 : CertTree := (.dual 30 [(1,p 0x54a41c520c2105162882),(2,p 0x2a520e2106122082),(2,p 0x29080e1882),(1,p 0xa1082)] [])
theorem t214448_ok : checkTreeNode 11 72 14 [1,0,10,11,5,4,3,0,6,2] [13] [] t214448 = true := by
  decide +kernel
def t196242 : CertTree := (.conflictDup 0 3 7 10)
theorem t196242_ok : checkTreeNode 11 72 13 [1,9,8,5,6,0,3,4,12,2] [] [] t196242 = true := by
  decide +kernel
def t196241 : CertTree := (.conflictDup 2 5 5 8)
theorem t196241_ok : checkTreeNode 11 72 13 [1,9,8,5,6,12,3,4,0,2] [] [] t196241 = true := by
  decide +kernel
def t196240 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196240_ok : checkTreeNode 11 72 13 [1,9,8,5,6,0,3,4,0,2] [12] [] t196240 = true := by
  decide +kernel
def t196239 : CertTree := (.branch false t214457 [(2,t214458),(5,t214459)])
theorem t196239_ok : checkTreeNode 11 72 13 [1,8,0,5,6,0,3,4,10,2] [] [] t196239 = true := by
  dsimp only [t196239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214457_ok,t214458_ok,t214459_ok]
  decide +kernel
def t196238 : CertTree := (.conflictDup 1 3 7 10)
theorem t196238_ok : checkTreeNode 11 72 13 [1,8,10,5,6,0,3,4,12,2] [] [] t196238 = true := by
  decide +kernel
def t196237 : CertTree := (.conflictDup 0 3 5 8)
theorem t196237_ok : checkTreeNode 11 72 13 [1,8,10,5,6,12,3,4,0,2] [] [] t196237 = true := by
  decide +kernel
def t196236 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196236_ok : checkTreeNode 11 72 13 [1,8,10,5,6,0,3,4,0,2] [12] [] t196236 = true := by
  decide +kernel
def t196235 : CertTree := (.conflictDup 1 3 8 10)
theorem t196235_ok : checkTreeNode 11 72 13 [1,8,6,5,0,10,3,4,12,2] [] [] t196235 = true := by
  decide +kernel
def t196234 : CertTree := (.conflictDup 3 5 5 8)
theorem t196234_ok : checkTreeNode 11 72 13 [1,8,6,5,12,10,3,4,0,2] [] [] t196234 = true := by
  decide +kernel
def t196233 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t196233_ok : checkTreeNode 11 72 13 [1,8,6,5,0,10,3,4,0,2] [12] [] t196233 = true := by
  decide +kernel
def t196232 : CertTree := (.conflictDup 4 6 8 10)
theorem t196232_ok : checkTreeNode 11 72 13 [1,10,5,0,8,6,3,4,12,2] [] [] t196232 = true := by
  decide +kernel
def t196231 : CertTree := (.conflictDup 2 4 4 7)
theorem t196231_ok : checkTreeNode 11 72 13 [1,10,5,12,8,6,3,4,0,2] [] [] t196231 = true := by
  decide +kernel
def t196230 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t196230_ok : checkTreeNode 11 72 13 [1,10,5,0,8,6,3,4,0,2] [12] [] t196230 = true := by
  decide +kernel
def t196229 : CertTree := (.conflictDup 0 3 8 10)
theorem t196229_ok : checkTreeNode 11 72 13 [1,8,5,6,10,0,3,4,12,2] [] [] t196229 = true := by
  decide +kernel
def t196228 : CertTree := (.conflictDup 1 4 5 8)
theorem t196228_ok : checkTreeNode 11 72 13 [1,8,5,6,10,12,3,4,0,2] [] [] t196228 = true := by
  decide +kernel
def t196227 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t196227_ok : checkTreeNode 11 72 13 [1,8,5,6,10,0,3,4,0,2] [12] [] t196227 = true := by
  decide +kernel
def t196226 : CertTree := (.conflictDup 3 5 6 9)
theorem t196226_ok : checkTreeNode 11 72 13 [1,5,0,10,9,8,3,4,12,2] [] [] t196226 = true := by
  decide +kernel
def t196225 : CertTree := (.conflictDup 1 3 4 6)
theorem t196225_ok : checkTreeNode 11 72 13 [1,5,12,10,9,8,3,4,0,2] [] [] t196225 = true := by
  decide +kernel
def t196224 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196224_ok : checkTreeNode 11 72 13 [1,5,0,10,9,8,3,4,0,2] [12] [] t196224 = true := by
  decide +kernel
def t196223 : CertTree := (.conflictDup 4 6 7 10)
theorem t196223_ok : checkTreeNode 11 72 13 [1,5,0,9,10,8,3,4,12,2] [] [] t196223 = true := by
  decide +kernel
def t196222 : CertTree := (.conflictDup 2 4 4 7)
theorem t196222_ok : checkTreeNode 11 72 13 [1,5,12,9,10,8,3,4,0,2] [] [] t196222 = true := by
  decide +kernel
def t196221 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t196221_ok : checkTreeNode 11 72 13 [1,5,0,9,10,8,3,4,0,2] [12] [] t196221 = true := by
  decide +kernel
def t196220 : CertTree := (.branch false t214454 [(4,t214455),(8,t214456)])
theorem t196220_ok : checkTreeNode 11 72 13 [1,9,6,11,0,4,3,5,0,2] [] [] t196220 = true := by
  dsimp only [t196220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214454_ok,t214455_ok,t214456_ok]
  decide +kernel
def t196219 : CertTree := (.branch false t214451 [(1,t214452),(7,t214453)])
theorem t196219_ok : checkTreeNode 11 72 13 [1,0,11,10,5,4,3,0,6,2] [] [] t196219 = true := by
  dsimp only [t196219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214451_ok,t214452_ok,t214453_ok]
  decide +kernel
def t196218 : CertTree := (.branch false t214448 [(1,t214449),(7,t214450)])
theorem t196218_ok : checkTreeNode 11 72 13 [1,0,10,11,5,4,3,0,6,2] [] [] t196218 = true := by
  dsimp only [t196218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t214448_ok,t214449_ok,t214450_ok]
  decide +kernel
def t167636 : CertTree := (.branch false t196240 [(5,t196241),(8,t196242)])
theorem t167636_ok : checkTreeNode 11 72 12 [1,9,8,5,6,0,3,4,0,2] [] [] t167636 = true := by
  dsimp only [t167636, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196240_ok,t196241_ok,t196242_ok]
  decide +kernel
def t167635 : CertTree := (.advance 8 10 t196239)
theorem t167635_ok : checkTreeNode 11 72 12 [1,8,0,5,6,0,3,4,10,2] [] [] t167635 = true := by
  dsimp only [t167635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196239_ok]
  decide +kernel
def t167634 : CertTree := (.branch false t196236 [(5,t196237),(8,t196238)])
theorem t167634_ok : checkTreeNode 11 72 12 [1,8,10,5,6,0,3,4,0,2] [] [] t167634 = true := by
  dsimp only [t167634, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196236_ok,t196237_ok,t196238_ok]
  decide +kernel
def t167633 : CertTree := (.branch false t196233 [(4,t196234),(8,t196235)])
theorem t167633_ok : checkTreeNode 11 72 12 [1,8,6,5,0,10,3,4,0,2] [] [] t167633 = true := by
  dsimp only [t167633, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196233_ok,t196234_ok,t196235_ok]
  decide +kernel
def t167632 : CertTree := (.branch false t196230 [(3,t196231),(8,t196232)])
theorem t167632_ok : checkTreeNode 11 72 12 [1,10,5,0,8,6,3,4,0,2] [] [] t167632 = true := by
  dsimp only [t167632, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196230_ok,t196231_ok,t196232_ok]
  decide +kernel
def t167631 : CertTree := (.conflictDup 1 3 8 10)
theorem t167631_ok : checkTreeNode 11 72 12 [1,8,5,10,6,0,3,4,11,2] [] [] t167631 = true := by
  decide +kernel
def t167630 : CertTree := (.conflictDup 0 3 5 7)
theorem t167630_ok : checkTreeNode 11 72 12 [1,8,5,10,6,11,3,4,0,2] [] [] t167630 = true := by
  decide +kernel
def t167629 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167629_ok : checkTreeNode 11 72 12 [1,8,5,10,6,0,3,4,0,2] [11] [] t167629 = true := by
  decide +kernel
def t167628 : CertTree := (.branch false t196227 [(5,t196228),(8,t196229)])
theorem t167628_ok : checkTreeNode 11 72 12 [1,8,5,6,10,0,3,4,0,2] [] [] t167628 = true := by
  dsimp only [t167628, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196227_ok,t196228_ok,t196229_ok]
  decide +kernel
def t167627 : CertTree := (.branch false t196224 [(2,t196225),(8,t196226)])
theorem t167627_ok : checkTreeNode 11 72 12 [1,5,0,10,9,8,3,4,0,2] [] [] t167627 = true := by
  dsimp only [t167627, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196224_ok,t196225_ok,t196226_ok]
  decide +kernel
def t167626 : CertTree := (.branch false t196221 [(2,t196222),(8,t196223)])
theorem t167626_ok : checkTreeNode 11 72 12 [1,5,0,9,10,8,3,4,0,2] [] [] t167626 = true := by
  dsimp only [t167626, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196221_ok,t196222_ok,t196223_ok]
  decide +kernel
def t167625 : CertTree := (.conflictDup 4 6 7 10)
theorem t167625_ok : checkTreeNode 11 72 12 [1,5,0,10,8,9,3,4,11,2] [] [] t167625 = true := by
  decide +kernel
def t167624 : CertTree := (.conflictDup 1 3 5 8)
theorem t167624_ok : checkTreeNode 11 72 12 [1,5,11,10,8,9,3,4,0,2] [] [] t167624 = true := by
  decide +kernel
def t167623 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167623_ok : checkTreeNode 11 72 12 [1,5,0,10,8,9,3,4,0,2] [11] [] t167623 = true := by
  decide +kernel
def t167622 : CertTree := (.conflictDup 3 5 7 10)
theorem t167622_ok : checkTreeNode 11 72 12 [1,5,10,9,8,0,3,4,11,2] [] [] t167622 = true := by
  decide +kernel
def t167621 : CertTree := (.conflictDup 2 4 4 6)
theorem t167621_ok : checkTreeNode 11 72 12 [1,5,10,9,8,11,3,4,0,2] [] [] t167621 = true := by
  decide +kernel
def t167620 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167620_ok : checkTreeNode 11 72 12 [1,5,10,9,8,0,3,4,0,2] [11] [] t167620 = true := by
  decide +kernel
def t167619 : CertTree := (.conflictDup 5 7 8 10)
theorem t167619_ok : checkTreeNode 11 72 12 [1,5,9,0,8,10,3,4,11,2] [] [] t167619 = true := by
  decide +kernel
def t167618 : CertTree := (.conflictDup 1 4 4 8)
theorem t167618_ok : checkTreeNode 11 72 12 [1,5,9,11,8,10,3,4,0,2] [] [] t167618 = true := by
  decide +kernel
def t167617 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t167617_ok : checkTreeNode 11 72 12 [1,5,9,0,8,10,3,4,0,2] [11] [] t167617 = true := by
  decide +kernel
def t167616 : CertTree := (.conflictDup 0 3 7 9)
theorem t167616_ok : checkTreeNode 11 72 12 [1,5,9,10,8,0,3,4,11,2] [] [] t167616 = true := by
  decide +kernel
def t167615 : CertTree := (.conflictDup 3 5 5 8)
theorem t167615_ok : checkTreeNode 11 72 12 [1,5,9,10,8,11,3,4,0,2] [] [] t167615 = true := by
  decide +kernel
def t167614 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167614_ok : checkTreeNode 11 72 12 [1,5,9,10,8,0,3,4,0,2] [11] [] t167614 = true := by
  decide +kernel
def t167613 : CertTree := (.conflictDup 3 5 6 9)
theorem t167613_ok : checkTreeNode 11 72 12 [1,5,0,8,10,9,3,4,11,2] [] [] t167613 = true := by
  decide +kernel
def t167612 : CertTree := (.conflictDup 1 3 5 8)
theorem t167612_ok : checkTreeNode 11 72 12 [1,5,11,8,10,9,3,4,0,2] [] [] t167612 = true := by
  decide +kernel
def t167611 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t167611_ok : checkTreeNode 11 72 12 [1,5,0,8,10,9,3,4,0,2] [11] [] t167611 = true := by
  decide +kernel
def t167610 : CertTree := (.conflictDup 3 5 7 10)
theorem t167610_ok : checkTreeNode 11 72 12 [1,5,10,8,9,0,3,4,11,2] [] [] t167610 = true := by
  decide +kernel
def t167609 : CertTree := (.conflictDup 2 4 5 8)
theorem t167609_ok : checkTreeNode 11 72 12 [1,5,10,8,9,11,3,4,0,2] [] [] t167609 = true := by
  decide +kernel
def t167608 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167608_ok : checkTreeNode 11 72 12 [1,5,10,8,9,0,3,4,0,2] [11] [] t167608 = true := by
  decide +kernel
def t167607 : CertTree := (.conflictDup 2 4 7 10)
theorem t167607_ok : checkTreeNode 11 72 12 [1,5,9,8,10,0,3,4,11,2] [] [] t167607 = true := by
  decide +kernel
def t167606 : CertTree := (.conflictDup 3 5 5 8)
theorem t167606_ok : checkTreeNode 11 72 12 [1,5,9,8,10,11,3,4,0,2] [] [] t167606 = true := by
  decide +kernel
def t167605 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167605_ok : checkTreeNode 11 72 12 [1,5,9,8,10,0,3,4,0,2] [11] [] t167605 = true := by
  decide +kernel
def t167604 : CertTree := (.conflictDup 1 3 8 10)
theorem t167604_ok : checkTreeNode 11 72 12 [1,5,8,0,10,9,3,4,11,2] [] [] t167604 = true := by
  decide +kernel
def t167603 : CertTree := (.conflictDup 2 4 4 6)
theorem t167603_ok : checkTreeNode 11 72 12 [1,5,8,11,10,9,3,4,0,2] [] [] t167603 = true := by
  decide +kernel
def t167602 : CertTree := (.dual 30 [(1,p 0x15292814938a49878c41852082902),(2,p 0xa94940a49c68a41842082102),(2,p 0x54a4a02908),(1,p 0xa4a42108)] [])
theorem t167602_ok : checkTreeNode 11 72 12 [1,5,8,0,10,9,3,4,0,2] [11] [] t167602 = true := by
  decide +kernel
def t167601 : CertTree := (.conflictDup 1 3 8 10)
theorem t167601_ok : checkTreeNode 11 72 12 [1,5,8,10,0,9,3,4,11,2] [] [] t167601 = true := by
  decide +kernel
def t167600 : CertTree := (.conflictDup 1 4 4 7)
theorem t167600_ok : checkTreeNode 11 72 12 [1,5,8,10,11,9,3,4,0,2] [] [] t167600 = true := by
  decide +kernel
def t167599 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t167599_ok : checkTreeNode 11 72 12 [1,5,8,10,0,9,3,4,0,2] [11] [] t167599 = true := by
  decide +kernel
def t167598 : CertTree := (.conflictDup 1 3 8 10)
theorem t167598_ok : checkTreeNode 11 72 12 [1,5,8,10,9,0,3,4,11,2] [] [] t167598 = true := by
  decide +kernel
def t167597 : CertTree := (.conflictDup 2 4 5 8)
theorem t167597_ok : checkTreeNode 11 72 12 [1,5,8,10,9,11,3,4,0,2] [] [] t167597 = true := by
  decide +kernel
def t167596 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167596_ok : checkTreeNode 11 72 12 [1,5,8,10,9,0,3,4,0,2] [11] [] t167596 = true := by
  decide +kernel
def t167595 : CertTree := (.conflictDup 1 3 8 10)
theorem t167595_ok : checkTreeNode 11 72 12 [1,5,8,9,10,0,3,4,11,2] [] [] t167595 = true := by
  decide +kernel
def t167594 : CertTree := (.conflictDup 0 3 5 7)
theorem t167594_ok : checkTreeNode 11 72 12 [1,5,8,9,10,11,3,4,0,2] [] [] t167594 = true := by
  decide +kernel
def t167593 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873103186),(2,p 0x54a4a0524e4473143188),(2,p 0x1529281e318a),(1,p 0xa4a4318c)] [])
theorem t167593_ok : checkTreeNode 11 72 12 [1,5,8,9,10,0,3,4,0,2] [11] [] t167593 = true := by
  decide +kernel
def t167592 : CertTree := (.conflictDup 0 3 7 9)
theorem t167592_ok : checkTreeNode 11 72 12 [1,9,6,0,0,4,3,5,11,2] [] [] t167592 = true := by
  decide +kernel
def t167591 : CertTree := (.conflictDup 1 3 4 6)
theorem t167591_ok : checkTreeNode 11 72 12 [1,9,6,0,11,4,3,5,0,2] [] [] t167591 = true := by
  decide +kernel
def t167590 : CertTree := (.advance 5 8 t196220)
theorem t167590_ok : checkTreeNode 11 72 12 [1,9,6,11,0,4,3,5,0,2] [] [] t167590 = true := by
  dsimp only [t167590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196220_ok]
  decide +kernel
def t167589 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t167589_ok : checkTreeNode 11 72 12 [1,9,6,0,0,4,3,5,0,2] [11] [] t167589 = true := by
  decide +kernel
def t167588 : CertTree := (.conflictDup 3 6 7 10)
theorem t167588_ok : checkTreeNode 11 72 12 [1,0,0,10,5,4,3,11,6,2] [] [] t167588 = true := by
  decide +kernel
def t167587 : CertTree := (.advance 4 7 t196219)
theorem t167587_ok : checkTreeNode 11 72 12 [1,0,11,10,5,4,3,0,6,2] [] [] t167587 = true := by
  dsimp only [t167587, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196219_ok]
  decide +kernel
def t167586 : CertTree := (.conflictDup 0 2 4 7)
theorem t167586_ok : checkTreeNode 11 72 12 [1,11,0,10,5,4,3,0,6,2] [] [] t167586 = true := by
  decide +kernel
def t167585 : CertTree := (.dual 30 [(1,p 0x1529071483084146962882),(2,p 0xa9483884185922082),(2,p 0xa42038e1882),(1,p 0xa1082)] [])
theorem t167585_ok : checkTreeNode 11 72 12 [1,0,0,10,5,4,3,0,6,2] [11] [] t167585 = true := by
  decide +kernel
def t167584 : CertTree := (.dual 30 [(1,p 0xf1883162882),(2,p 0xd1483122082),(2,p 0x14840e1882),(1,p 0x10840a1082)] [])
theorem t167584_ok : checkTreeNode 11 72 12 [1,0,10,0,5,4,3,11,6,2] [] [] t167584 = true := by
  decide +kernel
def t167583 : CertTree := (.advance 4 7 t196218)
theorem t167583_ok : checkTreeNode 11 72 12 [1,0,10,11,5,4,3,0,6,2] [] [] t167583 = true := by
  dsimp only [t167583, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t196218_ok]
  decide +kernel
def t167582 : CertTree := (.conflictDup 0 2 4 7)
theorem t167582_ok : checkTreeNode 11 72 12 [1,11,10,0,5,4,3,0,6,2] [] [] t167582 = true := by
  decide +kernel
def t167581 : CertTree := (.dual 10000 [(833,p 0x2a520e290614828f18830e1882),(3334,p 0x10840a1082)] [])
theorem t167581_ok : checkTreeNode 11 72 12 [1,0,10,0,5,4,3,0,6,2] [11] [] t167581 = true := by
  decide +kernel
def t167580 : CertTree := (.dual 10 [(2,p 0xd14830e1882),(1,p 0xa1082)] [])
theorem t167580_ok : checkTreeNode 11 72 12 [1,0,6,0,5,4,3,11,8,2] [] [] t167580 = true := by
  decide +kernel
def t167579 : CertTree := (.dual 9998 [(769,p 0xa94838a418520a21041e3882),(385,p 0xa1082)] [])
theorem t167579_ok : checkTreeNode 11 72 12 [1,0,6,11,5,4,3,0,8,2] [] [] t167579 = true := by
  decide +kernel
def t167578 : CertTree := (.conflictDup 0 2 4 7)
theorem t167578_ok : checkTreeNode 11 72 12 [1,11,6,0,5,4,3,0,8,2] [] [] t167578 = true := by
  decide +kernel
def t167577 : CertTree := (.dual 10000 [(833,p 0x2a520e290614828f18830e1882),(3334,p 0x10840a1082)] [])
theorem t167577_ok : checkTreeNode 11 72 12 [1,0,6,0,5,4,3,0,8,2] [11] [] t167577 = true := by
  decide +kernel
def t131065 : CertTree := (.advance 3 5 t167636)
theorem t131065_ok : checkTreeNode 11 72 11 [1,9,8,5,6,0,3,4,0,2] [] [] t131065 = true := by
  dsimp only [t131065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167636_ok]
  decide +kernel
def t131064 : CertTree := (.advance 3 5 t167635)
theorem t131064_ok : checkTreeNode 11 72 11 [1,8,0,5,6,0,3,4,10,2] [] [] t131064 = true := by
  dsimp only [t131064, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167635_ok]
  decide +kernel
def t131063 : CertTree := (.dual 10 [(1,p 0x15292814938a498524a34518828c2)] [])
theorem t131063_ok : checkTreeNode 11 72 11 [1,8,0,5,6,10,3,4,0,2] [] [] t131063 = true := by
  decide +kernel
def t131062 : CertTree := (.advance 3 5 t167634)
theorem t131062_ok : checkTreeNode 11 72 11 [1,8,10,5,6,0,3,4,0,2] [] [] t131062 = true := by
  dsimp only [t131062, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167634_ok]
  decide +kernel
def t131061 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398834518828c2),(2,p 0x54a4a0524e44731431882c418820c2),(2,p 0x1529281e318a1c318818c2),(1,p 0xa4a4318c)] [])
theorem t131061_ok : checkTreeNode 11 72 11 [1,8,0,5,6,0,3,4,0,2] [10] [] t131061 = true := by
  decide +kernel
def t131060 : CertTree := (.conflictDup 1 3 7 9)
theorem t131060_ok : checkTreeNode 11 72 11 [1,8,6,5,0,0,3,4,10,2] [] [] t131060 = true := by
  decide +kernel
def t131059 : CertTree := (.advance 2 4 t167633)
theorem t131059_ok : checkTreeNode 11 72 11 [1,8,6,5,0,10,3,4,0,2] [] [] t131059 = true := by
  dsimp only [t131059, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167633_ok]
  decide +kernel
def t131058 : CertTree := (.conflictDup 0 3 3 5)
theorem t131058_ok : checkTreeNode 11 72 11 [1,8,6,5,10,0,3,4,0,2] [] [] t131058 = true := by
  decide +kernel
def t131057 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131057_ok : checkTreeNode 11 72 11 [1,8,6,5,0,0,3,4,0,2] [10] [] t131057 = true := by
  decide +kernel
def t131056 : CertTree := (.conflictDup 4 6 7 9)
theorem t131056_ok : checkTreeNode 11 72 11 [1,0,5,0,8,6,3,4,10,2] [] [] t131056 = true := by
  decide +kernel
def t131055 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t131055_ok : checkTreeNode 11 72 11 [1,0,5,10,8,6,3,4,0,2] [] [] t131055 = true := by
  decide +kernel
def t131054 : CertTree := (.advance 0 2 t167632)
theorem t131054_ok : checkTreeNode 11 72 11 [1,10,5,0,8,6,3,4,0,2] [] [] t131054 = true := by
  dsimp only [t131054, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167632_ok]
  decide +kernel
def t131053 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t131053_ok : checkTreeNode 11 72 11 [1,0,5,0,8,6,3,4,0,2] [10] [] t131053 = true := by
  decide +kernel
def t131052 : CertTree := (.conflictDup 0 3 7 9)
theorem t131052_ok : checkTreeNode 11 72 11 [1,8,5,0,6,0,3,4,10,2] [] [] t131052 = true := by
  decide +kernel
def t131051 : CertTree := (.conflictDup 1 3 5 7)
theorem t131051_ok : checkTreeNode 11 72 11 [1,8,5,0,6,10,3,4,0,2] [] [] t131051 = true := by
  decide +kernel
def t131050 : CertTree := (.branch false t167629 [(5,t167630),(8,t167631)])
theorem t131050_ok : checkTreeNode 11 72 11 [1,8,5,10,6,0,3,4,0,2] [] [] t131050 = true := by
  dsimp only [t131050, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167629_ok,t167630_ok,t167631_ok]
  decide +kernel
def t131049 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131049_ok : checkTreeNode 11 72 11 [1,8,5,0,6,0,3,4,0,2] [10] [] t131049 = true := by
  decide +kernel
def t131048 : CertTree := (.conflictDup 0 3 7 9)
theorem t131048_ok : checkTreeNode 11 72 11 [1,8,5,6,0,0,3,4,10,2] [] [] t131048 = true := by
  decide +kernel
def t131047 : CertTree := (.conflictDup 1 3 5 7)
theorem t131047_ok : checkTreeNode 11 72 11 [1,8,5,6,0,10,3,4,0,2] [] [] t131047 = true := by
  decide +kernel
def t131046 : CertTree := (.advance 2 4 t167628)
theorem t131046_ok : checkTreeNode 11 72 11 [1,8,5,6,10,0,3,4,0,2] [] [] t131046 = true := by
  dsimp only [t131046, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167628_ok]
  decide +kernel
def t131045 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131045_ok : checkTreeNode 11 72 11 [1,8,5,6,0,0,3,4,0,2] [10] [] t131045 = true := by
  decide +kernel
def t131044 : CertTree := (.conflictDup 4 6 6 9)
theorem t131044_ok : checkTreeNode 11 72 11 [1,5,0,0,9,8,3,4,10,2] [] [] t131044 = true := by
  decide +kernel
def t131043 : CertTree := (.advance 5 7 t167627)
theorem t131043_ok : checkTreeNode 11 72 11 [1,5,0,10,9,8,3,4,0,2] [] [] t131043 = true := by
  dsimp only [t131043, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167627_ok]
  decide +kernel
def t131042 : CertTree := (.conflictDup 1 3 5 8)
theorem t131042_ok : checkTreeNode 11 72 11 [1,5,10,0,9,8,3,4,0,2] [] [] t131042 = true := by
  decide +kernel
def t131041 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t131041_ok : checkTreeNode 11 72 11 [1,5,0,0,9,8,3,4,0,2] [10] [] t131041 = true := by
  decide +kernel
def t131040 : CertTree := (.dual 3 [(1,p 0x1a29481c318818c2)] [])
theorem t131040_ok : checkTreeNode 11 72 11 [1,5,0,9,0,8,3,4,10,2] [] [] t131040 = true := by
  decide +kernel
def t131039 : CertTree := (.advance 5 7 t167626)
theorem t131039_ok : checkTreeNode 11 72 11 [1,5,0,9,10,8,3,4,0,2] [] [] t131039 = true := by
  dsimp only [t131039, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167626_ok]
  decide +kernel
def t131038 : CertTree := (.conflictDup 1 3 5 8)
theorem t131038_ok : checkTreeNode 11 72 11 [1,5,10,9,0,8,3,4,0,2] [] [] t131038 = true := by
  decide +kernel
def t131037 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t131037_ok : checkTreeNode 11 72 11 [1,5,0,9,0,8,3,4,0,2] [10] [] t131037 = true := by
  decide +kernel
def t131036 : CertTree := (.conflictDup 5 7 7 9)
theorem t131036_ok : checkTreeNode 11 72 11 [1,5,0,0,8,10,3,4,9,2] [] [] t131036 = true := by
  decide +kernel
def t131035 : CertTree := (.conflictDup 3 5 6 10)
theorem t131035_ok : checkTreeNode 11 72 11 [1,5,0,10,8,0,3,4,9,2] [] [] t131035 = true := by
  decide +kernel
def t131034 : CertTree := (.conflictDup 1 3 7 10)
theorem t131034_ok : checkTreeNode 11 72 11 [1,5,10,0,8,0,3,4,9,2] [] [] t131034 = true := by
  decide +kernel
def t131033 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t131033_ok : checkTreeNode 11 72 11 [1,5,0,0,8,0,3,4,9,2] [10] [] t131033 = true := by
  decide +kernel
def t131032 : CertTree := (.conflictDup 5 7 8 10)
theorem t131032_ok : checkTreeNode 11 72 11 [1,5,0,0,8,9,3,4,10,2] [] [] t131032 = true := by
  decide +kernel
def t131031 : CertTree := (.branch false t167623 [(2,t167624),(8,t167625)])
theorem t131031_ok : checkTreeNode 11 72 11 [1,5,0,10,8,9,3,4,0,2] [] [] t131031 = true := by
  dsimp only [t131031, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167623_ok,t167624_ok,t167625_ok]
  decide +kernel
def t131030 : CertTree := (.conflictDup 0 3 5 8)
theorem t131030_ok : checkTreeNode 11 72 11 [1,5,10,0,8,9,3,4,0,2] [] [] t131030 = true := by
  decide +kernel
def t131029 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f34518828c2),(2,p 0x15292814938d2c418820c2),(2,p 0xa94940b1c318818c2),(1,p 0xa4a42108)] [])
theorem t131029_ok : checkTreeNode 11 72 11 [1,5,0,0,8,9,3,4,0,2] [10] [] t131029 = true := by
  decide +kernel
def t131028 : CertTree := (.conflictDup 3 5 6 9)
theorem t131028_ok : checkTreeNode 11 72 11 [1,5,0,9,8,0,3,4,10,2] [] [] t131028 = true := by
  decide +kernel
def t131027 : CertTree := (.conflictDup 3 5 5 8)
theorem t131027_ok : checkTreeNode 11 72 11 [1,5,0,9,8,10,3,4,0,2] [] [] t131027 = true := by
  decide +kernel
def t131026 : CertTree := (.branch false t167620 [(5,t167621),(8,t167622)])
theorem t131026_ok : checkTreeNode 11 72 11 [1,5,10,9,8,0,3,4,0,2] [] [] t131026 = true := by
  dsimp only [t131026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167620_ok,t167621_ok,t167622_ok]
  decide +kernel
def t131025 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t131025_ok : checkTreeNode 11 72 11 [1,5,0,9,8,0,3,4,0,2] [10] [] t131025 = true := by
  decide +kernel
def t131024 : CertTree := (.conflictDup 1 3 7 9)
theorem t131024_ok : checkTreeNode 11 72 11 [1,5,9,0,8,0,3,4,10,2] [] [] t131024 = true := by
  decide +kernel
def t131023 : CertTree := (.branch false t167617 [(3,t167618),(8,t167619)])
theorem t131023_ok : checkTreeNode 11 72 11 [1,5,9,0,8,10,3,4,0,2] [] [] t131023 = true := by
  dsimp only [t131023, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167617_ok,t167618_ok,t167619_ok]
  decide +kernel
def t131022 : CertTree := (.branch false t167614 [(5,t167615),(8,t167616)])
theorem t131022_ok : checkTreeNode 11 72 11 [1,5,9,10,8,0,3,4,0,2] [] [] t131022 = true := by
  dsimp only [t131022, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167614_ok,t167615_ok,t167616_ok]
  decide +kernel
def t131021 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t131021_ok : checkTreeNode 11 72 11 [1,5,9,0,8,0,3,4,0,2] [10] [] t131021 = true := by
  decide +kernel
def t131020 : CertTree := (.conflictDup 5 7 7 9)
theorem t131020_ok : checkTreeNode 11 72 11 [1,5,0,8,0,10,3,4,9,2] [] [] t131020 = true := by
  decide +kernel
def t131019 : CertTree := (.conflictDup 3 5 6 10)
theorem t131019_ok : checkTreeNode 11 72 11 [1,5,0,8,10,0,3,4,9,2] [] [] t131019 = true := by
  decide +kernel
def t131018 : CertTree := (.conflictDup 1 3 7 10)
theorem t131018_ok : checkTreeNode 11 72 11 [1,5,10,8,0,0,3,4,9,2] [] [] t131018 = true := by
  decide +kernel
def t131017 : CertTree := (.dual 30 [(1,p 0xaa2394834518828c2),(2,p 0x89e31482c418820c2),(2,p 0x79a29481c318818c2),(1,p 0x1a294a)] [])
theorem t131017_ok : checkTreeNode 11 72 11 [1,5,0,8,0,0,3,4,9,2] [10] [] t131017 = true := by
  decide +kernel
def t131016 : CertTree := (.conflictDup 5 7 8 10)
theorem t131016_ok : checkTreeNode 11 72 11 [1,5,0,8,0,9,3,4,10,2] [] [] t131016 = true := by
  decide +kernel
def t131015 : CertTree := (.branch false t167611 [(2,t167612),(8,t167613)])
theorem t131015_ok : checkTreeNode 11 72 11 [1,5,0,8,10,9,3,4,0,2] [] [] t131015 = true := by
  dsimp only [t131015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167611_ok,t167612_ok,t167613_ok]
  decide +kernel
def t131014 : CertTree := (.conflictDup 0 3 5 8)
theorem t131014_ok : checkTreeNode 11 72 11 [1,5,10,8,0,9,3,4,0,2] [] [] t131014 = true := by
  decide +kernel
def t131013 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t131013_ok : checkTreeNode 11 72 11 [1,5,0,8,0,9,3,4,0,2] [10] [] t131013 = true := by
  decide +kernel
def t131012 : CertTree := (.conflictDup 3 5 6 9)
theorem t131012_ok : checkTreeNode 11 72 11 [1,5,0,8,9,0,3,4,10,2] [] [] t131012 = true := by
  decide +kernel
def t131011 : CertTree := (.conflictDup 3 5 5 8)
theorem t131011_ok : checkTreeNode 11 72 11 [1,5,0,8,9,10,3,4,0,2] [] [] t131011 = true := by
  decide +kernel
def t131010 : CertTree := (.branch false t167608 [(5,t167609),(8,t167610)])
theorem t131010_ok : checkTreeNode 11 72 11 [1,5,10,8,9,0,3,4,0,2] [] [] t131010 = true := by
  dsimp only [t131010, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167608_ok,t167609_ok,t167610_ok]
  decide +kernel
def t131009 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e44831431882c418820c2),(1000,p 0x54a4a0524e44731431882c418820c2),(334,p 0x1529281493911cc50e18c4)] [])
theorem t131009_ok : checkTreeNode 11 72 11 [1,5,0,8,9,0,3,4,0,2] [10] [] t131009 = true := by
  decide +kernel
def t131008 : CertTree := (.conflictDup 1 3 7 9)
theorem t131008_ok : checkTreeNode 11 72 11 [1,5,9,8,0,0,3,4,10,2] [] [] t131008 = true := by
  decide +kernel
def t131007 : CertTree := (.conflictDup 2 4 5 8)
theorem t131007_ok : checkTreeNode 11 72 11 [1,5,9,8,0,10,3,4,0,2] [] [] t131007 = true := by
  decide +kernel
def t131006 : CertTree := (.branch false t167605 [(5,t167606),(8,t167607)])
theorem t131006_ok : checkTreeNode 11 72 11 [1,5,9,8,10,0,3,4,0,2] [] [] t131006 = true := by
  dsimp only [t131006, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167605_ok,t167606_ok,t167607_ok]
  decide +kernel
def t131005 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t131005_ok : checkTreeNode 11 72 11 [1,5,9,8,0,0,3,4,0,2] [10] [] t131005 = true := by
  decide +kernel
def t131004 : CertTree := (.conflictDup 5 7 8 10)
theorem t131004_ok : checkTreeNode 11 72 11 [1,5,8,0,0,9,3,4,10,2] [] [] t131004 = true := by
  decide +kernel
def t131003 : CertTree := (.branch false t167602 [(3,t167603),(8,t167604)])
theorem t131003_ok : checkTreeNode 11 72 11 [1,5,8,0,10,9,3,4,0,2] [] [] t131003 = true := by
  dsimp only [t131003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167602_ok,t167603_ok,t167604_ok]
  decide +kernel
def t131002 : CertTree := (.branch false t167599 [(4,t167600),(8,t167601)])
theorem t131002_ok : checkTreeNode 11 72 11 [1,5,8,10,0,9,3,4,0,2] [] [] t131002 = true := by
  dsimp only [t131002, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167599_ok,t167600_ok,t167601_ok]
  decide +kernel
def t131001 : CertTree := (.dual 30 [(1,p 0x54a4a0524e29262278c41852082902),(2,p 0x2a525029271e68a41842082102),(2,p 0x1529281a2908),(1,p 0x2929162108)] [])
theorem t131001_ok : checkTreeNode 11 72 11 [1,5,8,0,0,9,3,4,0,2] [10] [] t131001 = true := by
  decide +kernel
def t131000 : CertTree := (.conflictDup 0 3 7 9)
theorem t131000_ok : checkTreeNode 11 72 11 [1,5,8,0,9,0,3,4,10,2] [] [] t131000 = true := by
  decide +kernel
def t130999 : CertTree := (.conflictDup 1 3 5 7)
theorem t130999_ok : checkTreeNode 11 72 11 [1,5,8,0,9,10,3,4,0,2] [] [] t130999 = true := by
  decide +kernel
def t130998 : CertTree := (.branch false t167596 [(5,t167597),(8,t167598)])
theorem t130998_ok : checkTreeNode 11 72 11 [1,5,8,10,9,0,3,4,0,2] [] [] t130998 = true := by
  dsimp only [t130998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167596_ok,t167597_ok,t167598_ok]
  decide +kernel
def t130997 : CertTree := (.dual 30 [(1,p 0x54a4a0524e54831478c41852082902),(2,p 0x54a4a0524e44731468a41842082102),(2,p 0x2a52503c63142908),(1,p 0x1494863182108)] [])
theorem t130997_ok : checkTreeNode 11 72 11 [1,5,8,0,9,0,3,4,0,2] [10] [] t130997 = true := by
  decide +kernel
def t130996 : CertTree := (.conflictDup 0 3 7 9)
theorem t130996_ok : checkTreeNode 11 72 11 [1,5,8,9,0,0,3,4,10,2] [] [] t130996 = true := by
  decide +kernel
def t130995 : CertTree := (.conflictDup 2 4 5 8)
theorem t130995_ok : checkTreeNode 11 72 11 [1,5,8,9,0,10,3,4,0,2] [] [] t130995 = true := by
  decide +kernel
def t130994 : CertTree := (.branch false t167593 [(5,t167594),(8,t167595)])
theorem t130994_ok : checkTreeNode 11 72 11 [1,5,8,9,10,0,3,4,0,2] [] [] t130994 = true := by
  dsimp only [t130994, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167593_ok,t167594_ok,t167595_ok]
  decide +kernel
def t130993 : CertTree := (.dual 30 [(1,p 0x54a4a0524e5511ca40c51852882942),(2,p 0x1529281493913c62902946),(2,p 0x54a4a079a2948),(1,p 0x29291a294a)] [])
theorem t130993_ok : checkTreeNode 11 72 11 [1,5,8,9,0,0,3,4,0,2] [10] [] t130993 = true := by
  decide +kernel
def t130992 : CertTree := (.branch false t167589 [(3,t167590),(4,t167591),(8,t167592)])
theorem t130992_ok : checkTreeNode 11 72 11 [1,9,6,0,0,4,3,5,0,2] [] [] t130992 = true := by
  dsimp only [t130992, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167589_ok,t167590_ok,t167591_ok,t167592_ok]
  decide +kernel
def t130991 : CertTree := (.dual 30 [(1,p 0x1e6962882),(2,p 0x1a5922082),(2,p 0x1638e1882),(1,p 0x10840a1082)] [])
theorem t130991_ok : checkTreeNode 11 72 11 [1,0,0,0,5,4,3,10,6,2] [] [] t130991 = true := by
  decide +kernel
def t130990 : CertTree := (.branch false t167585 [(1,t167586),(2,t167587),(7,t167588)])
theorem t130990_ok : checkTreeNode 11 72 11 [1,0,0,10,5,4,3,0,6,2] [] [] t130990 = true := by
  dsimp only [t130990, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167585_ok,t167586_ok,t167587_ok,t167588_ok]
  decide +kernel
def t130989 : CertTree := (.branch false t167581 [(1,t167582),(3,t167583),(7,t167584)])
theorem t130989_ok : checkTreeNode 11 72 11 [1,0,10,0,5,4,3,0,6,2] [] [] t130989 = true := by
  dsimp only [t130989, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167581_ok,t167582_ok,t167583_ok,t167584_ok]
  decide +kernel
def t130988 : CertTree := (.dual 2 [(1,p 0x1121071218c6),(1,p 0x1218c6)] [])
theorem t130988_ok : checkTreeNode 11 72 11 [1,10,0,0,5,4,3,0,6,2] [] [] t130988 = true := by
  decide +kernel
def t130987 : CertTree := (.dual 11 [(1,p 0x54a41c520c21051e6962882)] [])
theorem t130987_ok : checkTreeNode 11 72 11 [1,0,0,0,5,4,3,0,6,2] [10] [] t130987 = true := by
  decide +kernel
def t130986 : CertTree := (.branch false t167577 [(1,t167578),(3,t167579),(7,t167580)])
theorem t130986_ok : checkTreeNode 11 72 11 [1,0,6,0,5,4,3,0,8,2] [] [] t130986 = true := by
  dsimp only [t130986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t167577_ok,t167578_ok,t167579_ok,t167580_ok]
  decide +kernel
def t91346 : CertTree := (.conflictDup 3 5 8 10)
theorem t91346_ok : checkTreeNode 11 72 10 [1,0,8,5,6,0,3,4,9,2] [] [] t91346 = true := by
  decide +kernel
def t91345 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t91345_ok : checkTreeNode 11 72 10 [1,0,8,5,6,9,3,4,0,2] [] [] t91345 = true := by
  decide +kernel
def t91344 : CertTree := (.advance 0 2 t131065)
theorem t91344_ok : checkTreeNode 11 72 10 [1,9,8,5,6,0,3,4,0,2] [] [] t91344 = true := by
  dsimp only [t91344, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131065_ok]
  decide +kernel
def t91343 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91343_ok : checkTreeNode 11 72 10 [1,0,8,5,6,0,3,4,0,2] [9] [] t91343 = true := by
  decide +kernel
def t91342 : CertTree := (.branch false t131061 [(2,t131062),(5,t131063),(8,t131064)])
theorem t91342_ok : checkTreeNode 11 72 10 [1,8,0,5,6,0,3,4,0,2] [] [] t91342 = true := by
  dsimp only [t91342, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131061_ok,t131062_ok,t131063_ok,t131064_ok]
  decide +kernel
def t91341 : CertTree := (.conflictDup 2 4 8 10)
theorem t91341_ok : checkTreeNode 11 72 10 [1,0,6,5,8,0,3,4,9,2] [] [] t91341 = true := by
  decide +kernel
def t91340 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t91340_ok : checkTreeNode 11 72 10 [1,0,6,5,8,9,3,4,0,2] [] [] t91340 = true := by
  decide +kernel
def t91339 : CertTree := (.dual 10002 [(333,p 0x54a4a0524e4483143188),(1000,p 0x54a4a0524e4473143188),(334,p 0x2a5250292722398a)] [])
theorem t91339_ok : checkTreeNode 11 72 10 [1,9,6,5,8,0,3,4,0,2] [] [] t91339 = true := by
  decide +kernel
def t91338 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91338_ok : checkTreeNode 11 72 10 [1,0,6,5,8,0,3,4,0,2] [9] [] t91338 = true := by
  decide +kernel
def t91337 : CertTree := (.branch false t131057 [(4,t131058),(5,t131059),(8,t131060)])
theorem t91337_ok : checkTreeNode 11 72 10 [1,8,6,5,0,0,3,4,0,2] [] [] t91337 = true := by
  dsimp only [t91337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131057_ok,t131058_ok,t131059_ok,t131060_ok]
  decide +kernel
def t91336 : CertTree := (.branch false t131053 [(1,t131054),(3,t131055),(8,t131056)])
theorem t91336_ok : checkTreeNode 11 72 10 [1,0,5,0,8,6,3,4,0,2] [] [] t91336 = true := by
  dsimp only [t91336, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131053_ok,t131054_ok,t131055_ok,t131056_ok]
  decide +kernel
def t91335 : CertTree := (.conflictDup 5 7 8 10)
theorem t91335_ok : checkTreeNode 11 72 10 [1,0,5,0,6,8,3,4,9,2] [] [] t91335 = true := by
  decide +kernel
def t91334 : CertTree := (.conflictDup 3 5 5 8)
theorem t91334_ok : checkTreeNode 11 72 10 [1,0,5,9,6,8,3,4,0,2] [] [] t91334 = true := by
  decide +kernel
def t91333 : CertTree := (.conflictDup 0 3 5 8)
theorem t91333_ok : checkTreeNode 11 72 10 [1,9,5,0,6,8,3,4,0,2] [] [] t91333 = true := by
  decide +kernel
def t91332 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t91332_ok : checkTreeNode 11 72 10 [1,0,5,0,6,8,3,4,0,2] [9] [] t91332 = true := by
  decide +kernel
def t91331 : CertTree := (.conflictDup 2 4 7 9)
theorem t91331_ok : checkTreeNode 11 72 10 [1,0,5,8,6,0,3,4,9,2] [] [] t91331 = true := by
  decide +kernel
def t91330 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t91330_ok : checkTreeNode 11 72 10 [1,0,5,8,6,9,3,4,0,2] [] [] t91330 = true := by
  decide +kernel
def t91329 : CertTree := (.conflictDup 1 3 3 5)
theorem t91329_ok : checkTreeNode 11 72 10 [1,9,5,8,6,0,3,4,0,2] [] [] t91329 = true := by
  decide +kernel
def t91328 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91328_ok : checkTreeNode 11 72 10 [1,0,5,8,6,0,3,4,0,2] [9] [] t91328 = true := by
  decide +kernel
def t91327 : CertTree := (.branch false t131049 [(3,t131050),(5,t131051),(8,t131052)])
theorem t91327_ok : checkTreeNode 11 72 10 [1,8,5,0,6,0,3,4,0,2] [] [] t91327 = true := by
  dsimp only [t91327, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131049_ok,t131050_ok,t131051_ok,t131052_ok]
  decide +kernel
def t91326 : CertTree := (.conflictDup 2 4 8 10)
theorem t91326_ok : checkTreeNode 11 72 10 [1,0,5,6,8,0,3,4,9,2] [] [] t91326 = true := by
  decide +kernel
def t91325 : CertTree := (.dual 30 [(1,p 0x54a4a0524e2926162882),(2,p 0x2a52502927122082),(2,p 0x1529280e1882),(1,p 0x29290a1082)] [])
theorem t91325_ok : checkTreeNode 11 72 10 [1,0,5,6,8,9,3,4,0,2] [] [] t91325 = true := by
  decide +kernel
def t91324 : CertTree := (.conflictDup 1 3 3 5)
theorem t91324_ok : checkTreeNode 11 72 10 [1,9,5,6,8,0,3,4,0,2] [] [] t91324 = true := by
  decide +kernel
def t91323 : CertTree := (.dual 30 [(1,p 0x54a4a0524e548314398818c3162882),(2,p 0x2a5250292722398a18c4122082),(2,p 0xa94940f18c50e1882),(1,p 0x525218c60a1082)] [])
theorem t91323_ok : checkTreeNode 11 72 10 [1,0,5,6,8,0,3,4,0,2] [9] [] t91323 = true := by
  decide +kernel
def t91322 : CertTree := (.branch false t131045 [(4,t131046),(5,t131047),(8,t131048)])
theorem t91322_ok : checkTreeNode 11 72 10 [1,8,5,6,0,0,3,4,0,2] [] [] t91322 = true := by
  dsimp only [t91322, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131045_ok,t131046_ok,t131047_ok,t131048_ok]
  decide +kernel
def t91321 : CertTree := (.conflictDup 5 7 8 10)
theorem t91321_ok : checkTreeNode 11 72 10 [1,5,0,0,0,8,3,4,9,2] [] [] t91321 = true := by
  decide +kernel
def t91320 : CertTree := (.branch false t131041 [(2,t131042),(3,t131043),(8,t131044)])
theorem t91320_ok : checkTreeNode 11 72 10 [1,5,0,0,9,8,3,4,0,2] [] [] t91320 = true := by
  dsimp only [t91320, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131041_ok,t131042_ok,t131043_ok,t131044_ok]
  decide +kernel
def t91319 : CertTree := (.branch false t131037 [(2,t131038),(4,t131039),(8,t131040)])
theorem t91319_ok : checkTreeNode 11 72 10 [1,5,0,9,0,8,3,4,0,2] [] [] t91319 = true := by
  dsimp only [t91319, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131037_ok,t131038_ok,t131039_ok,t131040_ok]
  decide +kernel
def t91318 : CertTree := (.conflictDup 0 3 5 8)
theorem t91318_ok : checkTreeNode 11 72 10 [1,5,9,0,0,8,3,4,0,2] [] [] t91318 = true := by
  decide +kernel
def t91317 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t91317_ok : checkTreeNode 11 72 10 [1,5,0,0,0,8,3,4,0,2] [9] [] t91317 = true := by
  decide +kernel
def t91316 : CertTree := (.branch false t131033 [(2,t131034),(3,t131035),(5,t131036)])
theorem t91316_ok : checkTreeNode 11 72 10 [1,5,0,0,8,0,3,4,9,2] [] [] t91316 = true := by
  dsimp only [t91316, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131033_ok,t131034_ok,t131035_ok,t131036_ok]
  decide +kernel
def t91315 : CertTree := (.branch false t131029 [(2,t131030),(3,t131031),(8,t131032)])
theorem t91315_ok : checkTreeNode 11 72 10 [1,5,0,0,8,9,3,4,0,2] [] [] t91315 = true := by
  dsimp only [t91315, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131029_ok,t131030_ok,t131031_ok,t131032_ok]
  decide +kernel
def t91314 : CertTree := (.branch false t131025 [(2,t131026),(5,t131027),(8,t131028)])
theorem t91314_ok : checkTreeNode 11 72 10 [1,5,0,9,8,0,3,4,0,2] [] [] t91314 = true := by
  dsimp only [t91314, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131025_ok,t131026_ok,t131027_ok,t131028_ok]
  decide +kernel
def t91313 : CertTree := (.branch false t131021 [(3,t131022),(5,t131023),(8,t131024)])
theorem t91313_ok : checkTreeNode 11 72 10 [1,5,9,0,8,0,3,4,0,2] [] [] t91313 = true := by
  dsimp only [t91313, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131021_ok,t131022_ok,t131023_ok,t131024_ok]
  decide +kernel
def t91312 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f34518828c2),(2,p 0xa94940a49c88e628d2c418820c2),(2,p 0x54a4a078c628b1c318818c2),(1,p 0x1494863182108)] [])
theorem t91312_ok : checkTreeNode 11 72 10 [1,5,0,0,8,0,3,4,0,2] [9] [] t91312 = true := by
  decide +kernel
def t91311 : CertTree := (.branch false t131017 [(2,t131018),(4,t131019),(5,t131020)])
theorem t91311_ok : checkTreeNode 11 72 10 [1,5,0,8,0,0,3,4,9,2] [] [] t91311 = true := by
  dsimp only [t91311, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131017_ok,t131018_ok,t131019_ok,t131020_ok]
  decide +kernel
def t91310 : CertTree := (.branch false t131013 [(2,t131014),(4,t131015),(8,t131016)])
theorem t91310_ok : checkTreeNode 11 72 10 [1,5,0,8,0,9,3,4,0,2] [] [] t91310 = true := by
  dsimp only [t91310, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131013_ok,t131014_ok,t131015_ok,t131016_ok]
  decide +kernel
def t91309 : CertTree := (.branch false t131009 [(2,t131010),(5,t131011),(8,t131012)])
theorem t91309_ok : checkTreeNode 11 72 10 [1,5,0,8,9,0,3,4,0,2] [] [] t91309 = true := by
  dsimp only [t91309, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131009_ok,t131010_ok,t131011_ok,t131012_ok]
  decide +kernel
def t91308 : CertTree := (.branch false t131005 [(4,t131006),(5,t131007),(8,t131008)])
theorem t91308_ok : checkTreeNode 11 72 10 [1,5,9,8,0,0,3,4,0,2] [] [] t91308 = true := by
  dsimp only [t91308, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131005_ok,t131006_ok,t131007_ok,t131008_ok]
  decide +kernel
def t91307 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394834518828c2),(2,p 0xa94940a49c89e31482c418820c2),(2,p 0x54a4a079a29481c318818c2),(1,p 0x29291a294a)] [])
theorem t91307_ok : checkTreeNode 11 72 10 [1,5,0,8,0,0,3,4,0,2] [9] [] t91307 = true := by
  decide +kernel
def t91306 : CertTree := (.conflictDup 1 3 7 9)
theorem t91306_ok : checkTreeNode 11 72 10 [1,5,8,0,0,0,3,4,9,2] [] [] t91306 = true := by
  decide +kernel
def t91305 : CertTree := (.branch false t131001 [(3,t131002),(4,t131003),(8,t131004)])
theorem t91305_ok : checkTreeNode 11 72 10 [1,5,8,0,0,9,3,4,0,2] [] [] t91305 = true := by
  dsimp only [t91305, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t131001_ok,t131002_ok,t131003_ok,t131004_ok]
  decide +kernel
def t91304 : CertTree := (.branch false t130997 [(3,t130998),(5,t130999),(8,t131000)])
theorem t91304_ok : checkTreeNode 11 72 10 [1,5,8,0,9,0,3,4,0,2] [] [] t91304 = true := by
  dsimp only [t91304, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130997_ok,t130998_ok,t130999_ok,t131000_ok]
  decide +kernel
def t91303 : CertTree := (.branch false t130993 [(4,t130994),(5,t130995),(8,t130996)])
theorem t91303_ok : checkTreeNode 11 72 10 [1,5,8,9,0,0,3,4,0,2] [] [] t91303 = true := by
  dsimp only [t91303, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130993_ok,t130994_ok,t130995_ok,t130996_ok]
  decide +kernel
def t91302 : CertTree := (.dual 30 [(1,p 0xa94940a49caa278c41852082902),(2,p 0xa94940a49c89e68a41842082102),(2,p 0x54a4a079a2908),(1,p 0xa4a46962108)] [])
theorem t91302_ok : checkTreeNode 11 72 10 [1,5,8,0,0,0,3,4,0,2] [9] [] t91302 = true := by
  decide +kernel
def t91301 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t91301_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,3,5,9,2] [] [] t91301 = true := by
  decide +kernel
def t91300 : CertTree := (.dual 8 [(1,p 0x2a5250292714930f1483122082)] [])
theorem t91300_ok : checkTreeNode 11 72 10 [1,0,6,0,9,4,3,5,0,2] [] [] t91300 = true := by
  decide +kernel
def t91299 : CertTree := (.dual 8 [(1,p 0x54a4a0524e292622394814a3122082)] [])
theorem t91299_ok : checkTreeNode 11 72 10 [1,0,6,9,0,4,3,5,0,2] [] [] t91299 = true := by
  decide +kernel
def t91298 : CertTree := (.advance 0 2 t130992)
theorem t91298_ok : checkTreeNode 11 72 10 [1,9,6,0,0,4,3,5,0,2] [] [] t91298 = true := by
  dsimp only [t91298, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130992_ok]
  decide +kernel
def t91297 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t91297_ok : checkTreeNode 11 72 10 [1,0,6,0,0,4,3,5,0,2] [9] [] t91297 = true := by
  decide +kernel
def t91296 : CertTree := (.branch false t130987 [(1,t130988),(2,t130989),(3,t130990),(7,t130991)])
theorem t91296_ok : checkTreeNode 11 72 10 [1,0,0,0,5,4,3,0,6,2] [] [] t91296 = true := by
  dsimp only [t91296, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130987_ok,t130988_ok,t130989_ok,t130990_ok,t130991_ok]
  decide +kernel
def t91295 : CertTree := (.advance 8 10 t130986)
theorem t91295_ok : checkTreeNode 11 72 10 [1,0,6,0,5,4,3,0,8,2] [] [] t91295 = true := by
  dsimp only [t91295, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t130986_ok]
  decide +kernel
def t55172 : CertTree := (.dual 10001 [(1667,p 0x44631448a1082),(3333,p 0x631848a1082)] [])
theorem t55172_ok : checkTreeNode 11 72 9 [1,0,0,5,6,0,3,4,8,2] [] [] t55172 = true := by
  decide +kernel
def t55171 : CertTree := (.conflictDup 3 5 5 7)
theorem t55171_ok : checkTreeNode 11 72 9 [1,0,0,5,6,8,3,4,0,2] [] [] t55171 = true := by
  decide +kernel
def t55170 : CertTree := (.branch false t91343 [(1,t91344),(5,t91345),(8,t91346)])
theorem t55170_ok : checkTreeNode 11 72 9 [1,0,8,5,6,0,3,4,0,2] [] [] t55170 = true := by
  dsimp only [t55170, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91343_ok,t91344_ok,t91345_ok,t91346_ok]
  decide +kernel
def t55169 : CertTree := (.advance 0 2 t91342)
theorem t55169_ok : checkTreeNode 11 72 9 [1,8,0,5,6,0,3,4,0,2] [] [] t55169 = true := by
  dsimp only [t55169, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91342_ok]
  decide +kernel
def t55168 : CertTree := (.dual 30 [(1,p 0xa94940a49ca9062873106962882),(2,p 0xa94940a49c88e62863105922082),(2,p 0x2a52503c631438e1882),(1,p 0x525218c60a1082)] [])
theorem t55168_ok : checkTreeNode 11 72 9 [1,0,0,5,6,0,3,4,0,2] [8] [] t55168 = true := by
  decide +kernel
def t55167 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t55167_ok : checkTreeNode 11 72 9 [1,0,6,5,0,0,3,4,8,2] [] [] t55167 = true := by
  decide +kernel
def t55166 : CertTree := (.conflictDup 2 4 5 7)
theorem t55166_ok : checkTreeNode 11 72 9 [1,0,6,5,0,8,3,4,0,2] [] [] t55166 = true := by
  decide +kernel
def t55165 : CertTree := (.branch false t91338 [(1,t91339),(5,t91340),(8,t91341)])
theorem t55165_ok : checkTreeNode 11 72 9 [1,0,6,5,8,0,3,4,0,2] [] [] t55165 = true := by
  dsimp only [t55165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91338_ok,t91339_ok,t91340_ok,t91341_ok]
  decide +kernel
def t55164 : CertTree := (.advance 0 2 t91337)
theorem t55164_ok : checkTreeNode 11 72 9 [1,8,6,5,0,0,3,4,0,2] [] [] t55164 = true := by
  dsimp only [t55164, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91337_ok]
  decide +kernel
def t55163 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t55163_ok : checkTreeNode 11 72 9 [1,0,6,5,0,0,3,4,0,2] [8] [] t55163 = true := by
  decide +kernel
def t55162 : CertTree := (.dual 30 [(1,p 0x44f1883162882),(2,p 0x3cd1483122082),(2,p 0xd14840e1882),(1,p 0xb10840a1082)] [])
theorem t55162_ok : checkTreeNode 11 72 9 [1,0,5,0,0,6,3,4,8,2] [] [] t55162 = true := by
  decide +kernel
def t55161 : CertTree := (.advance 5 7 t91336)
theorem t55161_ok : checkTreeNode 11 72 9 [1,0,5,0,8,6,3,4,0,2] [] [] t55161 = true := by
  dsimp only [t55161, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91336_ok]
  decide +kernel
def t55160 : CertTree := (.conflictDup 2 4 5 8)
theorem t55160_ok : checkTreeNode 11 72 9 [1,0,5,8,0,6,3,4,0,2] [] [] t55160 = true := by
  decide +kernel
def t55159 : CertTree := (.conflictDup 1 3 5 8)
theorem t55159_ok : checkTreeNode 11 72 9 [1,8,5,0,0,6,3,4,0,2] [] [] t55159 = true := by
  decide +kernel
def t55158 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f1883162882),(2,p 0x54a4a0524e3cd1483122082),(2,p 0xa94940d14840e1882),(1,p 0x14948b10840a1082)] [])
theorem t55158_ok : checkTreeNode 11 72 9 [1,0,5,0,0,6,3,4,0,2] [8] [] t55158 = true := by
  decide +kernel
def t55157 : CertTree := (.dual 4 [(1,p 0x88c628b14830e1882)] [])
theorem t55157_ok : checkTreeNode 11 72 9 [1,0,5,0,6,0,3,4,8,2] [] [] t55157 = true := by
  decide +kernel
def t55156 : CertTree := (.branch false t91332 [(1,t91333),(3,t91334),(8,t91335)])
theorem t55156_ok : checkTreeNode 11 72 9 [1,0,5,0,6,8,3,4,0,2] [] [] t55156 = true := by
  dsimp only [t55156, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91332_ok,t91333_ok,t91334_ok,t91335_ok]
  decide +kernel
def t55155 : CertTree := (.branch false t91328 [(1,t91329),(5,t91330),(8,t91331)])
theorem t55155_ok : checkTreeNode 11 72 9 [1,0,5,8,6,0,3,4,0,2] [] [] t55155 = true := by
  dsimp only [t55155, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91328_ok,t91329_ok,t91330_ok,t91331_ok]
  decide +kernel
def t55154 : CertTree := (.advance 0 2 t91327)
theorem t55154_ok : checkTreeNode 11 72 9 [1,8,5,0,6,0,3,4,0,2] [] [] t55154 = true := by
  dsimp only [t55154, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91327_ok]
  decide +kernel
def t55153 : CertTree := (.dual 30 [(1,p 0xa94940a49ca90628f1883162882),(2,p 0xa94940a49c88e628d1483122082),(2,p 0x1529281e318a14840e1882),(1,p 0xa4a4318c10840a1082)] [])
theorem t55153_ok : checkTreeNode 11 72 9 [1,0,5,0,6,0,3,4,0,2] [8] [] t55153 = true := by
  decide +kernel
def t55152 : CertTree := (.dual 4 [(1,p 0x89a294814a30e1882)] [])
theorem t55152_ok : checkTreeNode 11 72 9 [1,0,5,6,0,0,3,4,8,2] [] [] t55152 = true := by
  decide +kernel
def t55151 : CertTree := (.conflictDup 2 4 5 7)
theorem t55151_ok : checkTreeNode 11 72 9 [1,0,5,6,0,8,3,4,0,2] [] [] t55151 = true := by
  decide +kernel
def t55150 : CertTree := (.branch false t91323 [(1,t91324),(5,t91325),(8,t91326)])
theorem t55150_ok : checkTreeNode 11 72 9 [1,0,5,6,8,0,3,4,0,2] [] [] t55150 = true := by
  dsimp only [t55150, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91323_ok,t91324_ok,t91325_ok,t91326_ok]
  decide +kernel
def t55149 : CertTree := (.advance 0 2 t91322)
theorem t55149_ok : checkTreeNode 11 72 9 [1,8,5,6,0,0,3,4,0,2] [] [] t55149 = true := by
  dsimp only [t55149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91322_ok]
  decide +kernel
def t55148 : CertTree := (.dual 30 [(1,p 0xa94940a49caa2394818a3162882),(2,p 0xa94940a49c89e314814a3122082),(2,p 0x2a52503cd14a40e1882),(1,p 0x14948d14a50a1082)] [])
theorem t55148_ok : checkTreeNode 11 72 9 [1,0,5,6,0,0,3,4,0,2] [8] [] t55148 = true := by
  decide +kernel
def t55147 : CertTree := (.dual 3 [(1,p 0x112cb1c318818c2)] [])
theorem t55147_ok : checkTreeNode 11 72 9 [1,5,0,0,0,0,3,4,8,2] [] [] t55147 = true := by
  decide +kernel
def t55146 : CertTree := (.branch false t91317 [(2,t91318),(3,t91319),(4,t91320),(8,t91321)])
theorem t55146_ok : checkTreeNode 11 72 9 [1,5,0,0,0,8,3,4,0,2] [] [] t55146 = true := by
  dsimp only [t55146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91317_ok,t91318_ok,t91319_ok,t91320_ok,t91321_ok]
  decide +kernel
def t55145 : CertTree := (.branch false t91312 [(2,t91313),(3,t91314),(5,t91315),(8,t91316)])
theorem t55145_ok : checkTreeNode 11 72 9 [1,5,0,0,8,0,3,4,0,2] [] [] t55145 = true := by
  dsimp only [t55145, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91312_ok,t91313_ok,t91314_ok,t91315_ok,t91316_ok]
  decide +kernel
def t55144 : CertTree := (.branch false t91307 [(2,t91308),(4,t91309),(5,t91310),(8,t91311)])
theorem t55144_ok : checkTreeNode 11 72 9 [1,5,0,8,0,0,3,4,0,2] [] [] t55144 = true := by
  dsimp only [t55144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91307_ok,t91308_ok,t91309_ok,t91310_ok,t91311_ok]
  decide +kernel
def t55143 : CertTree := (.branch false t91302 [(3,t91303),(4,t91304),(5,t91305),(8,t91306)])
theorem t55143_ok : checkTreeNode 11 72 9 [1,5,8,0,0,0,3,4,0,2] [] [] t55143 = true := by
  dsimp only [t55143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91302_ok,t91303_ok,t91304_ok,t91305_ok,t91306_ok]
  decide +kernel
def t55142 : CertTree := (.dual 30 [(1,p 0x15292814939544f34518828c2),(2,p 0x1529281493913cd2c418820c2),(2,p 0xa94940f34b1c318818c2),(1,p 0xa4a46962108)] [])
theorem t55142_ok : checkTreeNode 11 72 9 [1,5,0,0,0,0,3,4,0,2] [8] [] t55142 = true := by
  decide +kernel
def t55141 : CertTree := (.branch false t91297 [(1,t91298),(3,t91299),(4,t91300),(8,t91301)])
theorem t55141_ok : checkTreeNode 11 72 9 [1,0,6,0,0,4,3,5,0,2] [] [] t55141 = true := by
  dsimp only [t55141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91297_ok,t91298_ok,t91299_ok,t91300_ok,t91301_ok]
  decide +kernel
def t55140 : CertTree := (.advance 4 6 t91296)
theorem t55140_ok : checkTreeNode 11 72 9 [1,0,0,0,5,4,3,0,6,2] [] [] t55140 = true := by
  dsimp only [t55140, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91296_ok]
  decide +kernel
def t55139 : CertTree := (.advance 4 6 t91295)
theorem t55139_ok : checkTreeNode 11 72 9 [1,0,6,0,5,4,3,0,8,2] [] [] t55139 = true := by
  dsimp only [t55139, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91295_ok]
  decide +kernel
def t55138 : CertTree := (.dual 10000 [(167,p 0x54a4a0524e29261492911c83162882),(666,p 0x54a4a0524e292612928f1c83122082),(1167,p 0x525210840e1882)] [])
theorem t55138_ok : checkTreeNode 11 72 9 [1,0,6,0,5,4,3,8,0,2] [] [] t55138 = true := by
  decide +kernel
def t55137 : CertTree := (.dual 30 [(1,p 0x1554a41c520c2105162882),(2,p 0xaaa520e2106122082),(2,p 0x1529080e1882),(1,p 0x29290a1082)] [])
theorem t55137_ok : checkTreeNode 11 72 9 [1,0,6,8,5,4,3,0,0,2] [] [] t55137 = true := by
  decide +kernel
def t55136 : CertTree := (.conflictDup 0 2 4 6)
theorem t55136_ok : checkTreeNode 11 72 9 [1,8,6,0,5,4,3,0,0,2] [] [] t55136 = true := by
  decide +kernel
def t55135 : CertTree := (.dual 30 [(1,p 0xaaa520e290610828f1883162882),(2,p 0x555290710830d1483122082),(2,p 0x2a521014840e1882),(1,p 0x525210840a1082)] [])
theorem t55135_ok : checkTreeNode 11 72 9 [1,0,6,0,5,4,3,0,0,2] [8] [] t55135 = true := by
  decide +kernel
def t28454 : CertTree := (.branch false t55168 [(1,t55169),(2,t55170),(5,t55171),(8,t55172)])
theorem t28454_ok : checkTreeNode 11 72 8 [1,0,0,5,6,0,3,4,0,2] [] [] t28454 = true := by
  dsimp only [t28454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55168_ok,t55169_ok,t55170_ok,t55171_ok,t55172_ok]
  decide +kernel
def t28453 : CertTree := (.branch false t55163 [(1,t55164),(4,t55165),(5,t55166),(8,t55167)])
theorem t28453_ok : checkTreeNode 11 72 8 [1,0,6,5,0,0,3,4,0,2] [] [] t28453 = true := by
  dsimp only [t28453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55163_ok,t55164_ok,t55165_ok,t55166_ok,t55167_ok]
  decide +kernel
def t28452 : CertTree := (.branch false t55158 [(1,t55159),(3,t55160),(4,t55161),(8,t55162)])
theorem t28452_ok : checkTreeNode 11 72 8 [1,0,5,0,0,6,3,4,0,2] [] [] t28452 = true := by
  dsimp only [t28452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55158_ok,t55159_ok,t55160_ok,t55161_ok,t55162_ok]
  decide +kernel
def t28451 : CertTree := (.branch false t55153 [(1,t55154),(3,t55155),(5,t55156),(8,t55157)])
theorem t28451_ok : checkTreeNode 11 72 8 [1,0,5,0,6,0,3,4,0,2] [] [] t28451 = true := by
  dsimp only [t28451, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55153_ok,t55154_ok,t55155_ok,t55156_ok,t55157_ok]
  decide +kernel
def t28450 : CertTree := (.branch false t55148 [(1,t55149),(4,t55150),(5,t55151),(8,t55152)])
theorem t28450_ok : checkTreeNode 11 72 8 [1,0,5,6,0,0,3,4,0,2] [] [] t28450 = true := by
  dsimp only [t28450, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55148_ok,t55149_ok,t55150_ok,t55151_ok,t55152_ok]
  decide +kernel
def t28449 : CertTree := (.branch false t55142 [(2,t55143),(3,t55144),(4,t55145),(5,t55146),(8,t55147)])
theorem t28449_ok : checkTreeNode 11 72 8 [1,5,0,0,0,0,3,4,0,2] [] [] t28449 = true := by
  dsimp only [t28449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55142_ok,t55143_ok,t55144_ok,t55145_ok,t55146_ok,t55147_ok]
  decide +kernel
def t28448 : CertTree := (.advance 6 8 t55141)
theorem t28448_ok : checkTreeNode 11 72 8 [1,0,6,0,0,4,3,5,0,2] [] [] t28448 = true := by
  dsimp only [t28448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55141_ok]
  decide +kernel
def t28447 : CertTree := (.advance 8 10 t55140)
theorem t28447_ok : checkTreeNode 11 72 8 [1,0,0,0,5,4,3,0,6,2] [] [] t28447 = true := by
  dsimp only [t28447, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55140_ok]
  decide +kernel
def t28446 : CertTree := (.branch false t55135 [(1,t55136),(3,t55137),(7,t55138),(8,t55139)])
theorem t28446_ok : checkTreeNode 11 72 8 [1,0,6,0,5,4,3,0,0,2] [] [] t28446 = true := by
  dsimp only [t28446, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55135_ok,t55136_ok,t55137_ok,t55138_ok,t55139_ok]
  decide +kernel
def t11869 : CertTree := (.dual 10000 [(833,p 0x113c529058e1882),(834,p 0xf34529048e1882),(833,p 0xf2c529048a1082),(833,p 0xf2c529038a1082)] [])
theorem t11869_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,3,4,6,2] [] [] t11869 = true := by
  decide +kernel
def t11868 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t11868_ok : checkTreeNode 11 72 7 [1,0,0,5,0,6,3,4,0,2] [] [] t11868 = true := by
  decide +kernel
def t11867 : CertTree := (.advance 6 8 t28454)
theorem t11867_ok : checkTreeNode 11 72 7 [1,0,0,5,6,0,3,4,0,2] [] [] t11867 = true := by
  dsimp only [t11867, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28454_ok]
  decide +kernel
def t11866 : CertTree := (.advance 6 8 t28453)
theorem t11866_ok : checkTreeNode 11 72 7 [1,0,6,5,0,0,3,4,0,2] [] [] t11866 = true := by
  dsimp only [t11866, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28453_ok]
  decide +kernel
def t11865 : CertTree := (.conflictDup 0 2 6 8)
theorem t11865_ok : checkTreeNode 11 72 7 [1,6,0,5,0,0,3,4,0,2] [] [] t11865 = true := by
  decide +kernel
def t11864 : CertTree := (.dual 30 [(1,p 0x1529281493954472906962882),(2,p 0x1529281493913c62905922082),(2,p 0xa94940f34529038e1882),(1,p 0x14948d14a50a1082)] [])
theorem t11864_ok : checkTreeNode 11 72 7 [1,0,0,5,0,0,3,4,0,2] [6] [] t11864 = true := by
  decide +kernel
def t11863 : CertTree := (.dual 4 [(1,p 0x1134b14830e1882)] [])
theorem t11863_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,3,4,6,2] [] [] t11863 = true := by
  decide +kernel
def t11862 : CertTree := (.advance 6 8 t28452)
theorem t11862_ok : checkTreeNode 11 72 7 [1,0,5,0,0,6,3,4,0,2] [] [] t11862 = true := by
  dsimp only [t11862, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28452_ok]
  decide +kernel
def t11861 : CertTree := (.advance 6 8 t28451)
theorem t11861_ok : checkTreeNode 11 72 7 [1,0,5,0,6,0,3,4,0,2] [] [] t11861 = true := by
  dsimp only [t11861, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28451_ok]
  decide +kernel
def t11860 : CertTree := (.advance 6 8 t28450)
theorem t11860_ok : checkTreeNode 11 72 7 [1,0,5,6,0,0,3,4,0,2] [] [] t11860 = true := by
  dsimp only [t11860, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28450_ok]
  decide +kernel
def t11859 : CertTree := (.conflictDup 0 2 6 8)
theorem t11859_ok : checkTreeNode 11 72 7 [1,6,5,0,0,0,3,4,0,2] [] [] t11859 = true := by
  decide +kernel
def t11858 : CertTree := (.dual 30 [(1,p 0x15292814939544f1883162882),(2,p 0x1529281493913cd1483122082),(2,p 0x2a52503cd14840e1882),(1,p 0x525234b10840a1082)] [])
theorem t11858_ok : checkTreeNode 11 72 7 [1,0,5,0,0,0,3,4,0,2] [6] [] t11858 = true := by
  decide +kernel
def t11857 : CertTree := (.advance 6 8 t28449)
theorem t11857_ok : checkTreeNode 11 72 7 [1,5,0,0,0,0,3,4,0,2] [] [] t11857 = true := by
  dsimp only [t11857, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28449_ok]
  decide +kernel
def t11856 : CertTree := (.conflictDup 6 8 8 10)
theorem t11856_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,3,5,6,2] [] [] t11856 = true := by
  decide +kernel
def t11855 : CertTree := (.dual 9999 [(625,p 0xa94940a49c524c2925227962882),(937,p 0x1529281638e1882)] [])
theorem t11855_ok : checkTreeNode 11 72 7 [1,0,0,0,6,4,3,5,0,2] [] [] t11855 = true := by
  decide +kernel
def t11854 : CertTree := (.dual 8 [(1,p 0xa94940a49c524c4472905922082),(1,p 0x38a1082)] [])
theorem t11854_ok : checkTreeNode 11 72 7 [1,0,0,6,0,4,3,5,0,2] [] [] t11854 = true := by
  decide +kernel
def t11853 : CertTree := (.advance 5 7 t28448)
theorem t11853_ok : checkTreeNode 11 72 7 [1,0,6,0,0,4,3,5,0,2] [] [] t11853 = true := by
  dsimp only [t11853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28448_ok]
  decide +kernel
def t11852 : CertTree := (.conflictDup 0 2 5 7)
theorem t11852_ok : checkTreeNode 11 72 7 [1,6,0,0,0,4,3,5,0,2] [] [] t11852 = true := by
  decide +kernel
def t11851 : CertTree := (.dual 30 [(1,p 0x15292814938a49889e6962882),(2,p 0xa94940a49c79a5922082),(2,p 0x54a4a069638e1882),(1,p 0x14948b10840a1082)] [])
theorem t11851_ok : checkTreeNode 11 72 7 [1,0,0,0,0,4,3,5,0,2] [6] [] t11851 = true := by
  decide +kernel
def t11850 : CertTree := (.advance 5 7 t28447)
theorem t11850_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,3,0,6,2] [] [] t11850 = true := by
  dsimp only [t11850, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28447_ok]
  decide +kernel
def t11849 : CertTree := (.conflictDup 4 6 6 8)
theorem t11849_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,3,6,0,2] [] [] t11849 = true := by
  decide +kernel
def t11848 : CertTree := (.dual 9998 [(294,p 0xaaa520e290614828841079e3882),(294,p 0xaaa520e29061482884107962882),(1177,p 0x1544841c38a1082),(882,p 0xa4a438a1082)] [])
theorem t11848_ok : checkTreeNode 11 72 7 [1,0,0,6,5,4,3,0,0,2] [] [] t11848 = true := by
  decide +kernel
def t11847 : CertTree := (.advance 5 7 t28446)
theorem t11847_ok : checkTreeNode 11 72 7 [1,0,6,0,5,4,3,0,0,2] [] [] t11847 = true := by
  dsimp only [t11847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t28446_ok]
  decide +kernel
def t11846 : CertTree := (.conflictDup 0 2 5 7)
theorem t11846_ok : checkTreeNode 11 72 7 [1,6,0,0,5,4,3,0,0,2] [] [] t11846 = true := by
  decide +kernel
def t11845 : CertTree := (.dual 30 [(1,p 0x1554a41c520c21051e6962882),(2,p 0xaaa520e21061a5922082),(2,p 0x1529081638e1882),(1,p 0x525210840a1082)] [])
theorem t11845_ok : checkTreeNode 11 72 7 [1,0,0,0,5,4,3,0,0,2] [6] [] t11845 = true := by
  decide +kernel
def t3742 : CertTree := (.branch false t11864 [(1,t11865),(2,t11866),(4,t11867),(5,t11868),(8,t11869)])
theorem t3742_ok : checkTreeNode 11 72 6 [1,0,0,5,0,0,3,4,0,2] [] [] t3742 = true := by
  dsimp only [t3742, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11864_ok,t11865_ok,t11866_ok,t11867_ok,t11868_ok,t11869_ok]
  decide +kernel
def t3741 : CertTree := (.branch false t11858 [(1,t11859),(3,t11860),(4,t11861),(5,t11862),(8,t11863)])
theorem t3741_ok : checkTreeNode 11 72 6 [1,0,5,0,0,0,3,4,0,2] [] [] t3741 = true := by
  dsimp only [t3741, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11858_ok,t11859_ok,t11860_ok,t11861_ok,t11862_ok,t11863_ok]
  decide +kernel
def t3740 : CertTree := (.advance 0 2 t11857)
theorem t3740_ok : checkTreeNode 11 72 6 [1,5,0,0,0,0,3,4,0,2] [] [] t3740 = true := by
  dsimp only [t3740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11857_ok]
  decide +kernel
def t3739 : CertTree := (.dual 30 [(1,p 0x2a525029272a89e6962882),(2,p 0x2a525029272279a5922082),(2,p 0x1529281e69638e1882),(1,p 0x525234b10840a1082)] [])
theorem t3739_ok : checkTreeNode 11 72 6 [1,0,0,0,0,0,3,4,0,2] [5] [] t3739 = true := by
  decide +kernel
def t3738 : CertTree := (.conflictDup 5 7 8 10)
theorem t3738_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,3,0,5,2] [] [] t3738 = true := by
  decide +kernel
def t3737 : CertTree := (.branch false t11851 [(1,t11852),(2,t11853),(3,t11854),(4,t11855),(8,t11856)])
theorem t3737_ok : checkTreeNode 11 72 6 [1,0,0,0,0,4,3,5,0,2] [] [] t3737 = true := by
  dsimp only [t3737, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11851_ok,t11852_ok,t11853_ok,t11854_ok,t11855_ok,t11856_ok]
  decide +kernel
def t3736 : CertTree := (.branch false t11845 [(1,t11846),(2,t11847),(3,t11848),(7,t11849),(8,t11850)])
theorem t3736_ok : checkTreeNode 11 72 6 [1,0,0,0,5,4,3,0,0,2] [] [] t3736 = true := by
  dsimp only [t3736, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t11845_ok,t11846_ok,t11847_ok,t11848_ok,t11849_ok,t11850_ok]
  decide +kernel
end Pure11L72
