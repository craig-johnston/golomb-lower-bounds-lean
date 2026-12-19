import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t226193 : CertTree := (.conflictDup 1 3 7 10)
theorem t226193_ok : checkTreeNode 11 72 16 [1,6,15,3,8,2,14,12,5,4] [] [] t226193 = true := by
  decide +kernel
def t226192 : CertTree := (.dual 1 [(1,p 0x18c6)] [])
theorem t226192_ok : checkTreeNode 11 72 16 [1,6,0,3,8,2,14,12,5,4] [15] [] t226192 = true := by
  decide +kernel
def t221168 : CertTree := (.branch false t226192 [(2,t226193)])
theorem t221168_ok : checkTreeNode 11 72 15 [1,6,0,3,8,2,14,12,5,4] [] [] t221168 = true := by
  dsimp only [t221168, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t226192_ok,t226193_ok]
  decide +kernel
def t221167 : CertTree := (.conflictDup 0 3 7 10)
theorem t221167_ok : checkTreeNode 11 72 15 [1,6,14,3,8,2,0,12,5,4] [] [] t221167 = true := by
  decide +kernel
def t221166 : CertTree := (.dual 9997 [(833,p 0xa90730839439c834618830c2),(2500,p 0x39ce)] [])
theorem t221166_ok : checkTreeNode 11 72 15 [1,6,0,3,8,2,0,12,5,4] [14] [] t221166 = true := by
  decide +kernel
def t209660 : CertTree := (.conflictDup 0 3 8 10)
theorem t209660_ok : checkTreeNode 11 72 14 [1,5,11,8,0,2,7,3,13,4] [] [] t209660 = true := by
  decide +kernel
def t209659 : CertTree := (.conflictDup 0 4 4 8)
theorem t209659_ok : checkTreeNode 11 72 14 [1,5,11,8,13,2,7,3,0,4] [] [] t209659 = true := by
  decide +kernel
def t209658 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t209658_ok : checkTreeNode 11 72 14 [1,5,11,8,0,2,7,3,0,4] [13] [] t209658 = true := by
  decide +kernel
def t209657 : CertTree := (.conflictDup 5 7 7 10)
theorem t209657_ok : checkTreeNode 11 72 14 [1,5,0,10,7,2,13,3,8,4] [] [] t209657 = true := by
  decide +kernel
def t209656 : CertTree := (.conflictDup 0 3 3 6)
theorem t209656_ok : checkTreeNode 11 72 14 [1,5,13,10,7,2,0,3,8,4] [] [] t209656 = true := by
  decide +kernel
def t209655 : CertTree := (.dual 4 [(1,p 0x2241cc1c318818c2)] [])
theorem t209655_ok : checkTreeNode 11 72 14 [1,5,0,10,7,2,0,3,8,4] [13] [] t209655 = true := by
  decide +kernel
def t209587 : CertTree := (.conflictDup 4 6 7 10)
theorem t209587_ok : checkTreeNode 11 72 14 [1,7,0,3,13,2,10,6,5,4] [] [] t209587 = true := by
  decide +kernel
def t209586 : CertTree := (.conflictDup 0 3 6 9)
theorem t209586_ok : checkTreeNode 11 72 14 [1,7,13,3,0,2,10,6,5,4] [] [] t209586 = true := by
  decide +kernel
def t209585 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t209585_ok : checkTreeNode 11 72 14 [1,7,0,3,0,2,10,6,5,4] [13] [] t209585 = true := by
  decide +kernel
def t209584 : CertTree := (.conflictDup 0 4 7 10)
theorem t209584_ok : checkTreeNode 11 72 14 [1,11,7,3,0,2,6,13,5,4] [] [] t209584 = true := by
  decide +kernel
def t209583 : CertTree := (.conflictDup 1 4 4 7)
theorem t209583_ok : checkTreeNode 11 72 14 [1,11,7,3,13,2,6,0,5,4] [] [] t209583 = true := by
  decide +kernel
def t209582 : CertTree := (.dual 10 [(1,p 0x54a41c520c3c72903146),(1,p 0x8420314a)] [])
theorem t209582_ok : checkTreeNode 11 72 14 [1,11,7,3,0,2,6,0,5,4] [13] [] t209582 = true := by
  decide +kernel
def t209581 : CertTree := (.conflictDup 0 3 7 10)
theorem t209581_ok : checkTreeNode 11 72 14 [1,6,13,3,12,2,8,11,5,4] [] [] t209581 = true := by
  decide +kernel
def t209580 : CertTree := (.dual 30 [(1,p 0x34518828c2),(2,p 0x2c418820c2),(2,p 0x1c318818c2)] [])
theorem t209580_ok : checkTreeNode 11 72 14 [1,6,0,3,12,2,8,11,5,4] [13] [] t209580 = true := by
  decide +kernel
def t209579 : CertTree := (.branch false t221166 [(2,t221167),(6,t221168)])
theorem t209579_ok : checkTreeNode 11 72 14 [1,6,0,3,8,2,0,12,5,4] [] [] t209579 = true := by
  dsimp only [t209579, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t221166_ok,t221167_ok,t221168_ok]
  decide +kernel
def t209578 : CertTree := (.conflictDup 0 4 7 9)
theorem t209578_ok : checkTreeNode 11 72 14 [1,6,8,3,0,2,10,13,5,4] [] [] t209578 = true := by
  decide +kernel
def t209577 : CertTree := (.conflictDup 0 3 4 6)
theorem t209577_ok : checkTreeNode 11 72 14 [1,6,8,3,13,2,10,0,5,4] [] [] t209577 = true := by
  decide +kernel
def t209576 : CertTree := (.dual 30 [(1,p 0x1529071483111ca40c51852882942),(2,p 0x54a41c420c3c62902946),(2,p 0x29081a2948),(1,p 0x294a)] [])
theorem t209576_ok : checkTreeNode 11 72 14 [1,6,8,3,0,2,10,0,5,4] [13] [] t209576 = true := by
  decide +kernel
def t187365 : CertTree := (.conflictDup 1 4 5 9)
theorem t187365_ok : checkTreeNode 11 72 13 [1,7,11,5,0,2,12,3,6,4] [] [] t187365 = true := by
  decide +kernel
def t187364 : CertTree := (.conflictDup 0 3 3 6)
theorem t187364_ok : checkTreeNode 11 72 13 [1,7,11,5,12,2,0,3,6,4] [] [] t187364 = true := by
  decide +kernel
def t187363 : CertTree := (.dual 10001 [(833,p 0x2a49cc3462903146),(834,p 0x2641cc3462902946)] [])
theorem t187363_ok : checkTreeNode 11 72 13 [1,7,11,5,0,2,0,3,6,4] [12] [] t187363 = true := by
  decide +kernel
def t187362 : CertTree := (.conflictDup 0 3 8 10)
theorem t187362_ok : checkTreeNode 11 72 13 [1,6,9,5,0,2,8,3,12,4] [] [] t187362 = true := by
  decide +kernel
def t187361 : CertTree := (.conflictDup 2 4 4 6)
theorem t187361_ok : checkTreeNode 11 72 13 [1,6,9,5,12,2,8,3,0,4] [] [] t187361 = true := by
  decide +kernel
def t187360 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t187360_ok : checkTreeNode 11 72 13 [1,6,9,5,0,2,8,3,0,4] [12] [] t187360 = true := by
  decide +kernel
def t187359 : CertTree := (.branch false t209658 [(4,t209659),(8,t209660)])
theorem t187359_ok : checkTreeNode 11 72 13 [1,5,11,8,0,2,7,3,0,4] [] [] t187359 = true := by
  dsimp only [t187359, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209658_ok,t209659_ok,t209660_ok]
  decide +kernel
def t187358 : CertTree := (.branch false t209655 [(2,t209656),(6,t209657)])
theorem t187358_ok : checkTreeNode 11 72 13 [1,5,0,10,7,2,0,3,8,4] [] [] t187358 = true := by
  dsimp only [t187358, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209655_ok,t209656_ok,t209657_ok]
  decide +kernel
def t187357 : CertTree := (.conflictDup 2 4 8 10)
theorem t187357_ok : checkTreeNode 11 72 13 [1,5,9,7,0,2,8,3,12,4] [] [] t187357 = true := by
  decide +kernel
def t187356 : CertTree := (.conflictDup 0 4 4 7)
theorem t187356_ok : checkTreeNode 11 72 13 [1,5,9,7,12,2,8,3,0,4] [] [] t187356 = true := by
  decide +kernel
def t187355 : CertTree := (.dual 30 [(1,p 0x2a525029271493111ca40c51852882942),(2,p 0x54a4a0524e3c62902946),(2,p 0x1529281a2948),(1,p 0xa4a4294a)] [])
theorem t187355_ok : checkTreeNode 11 72 13 [1,5,9,7,0,2,8,3,0,4] [12] [] t187355 = true := by
  decide +kernel
def t187231 : CertTree := (.branch false t209585 [(2,t209586),(4,t209587)])
theorem t187231_ok : checkTreeNode 11 72 13 [1,7,0,3,0,2,10,6,5,4] [] [] t187231 = true := by
  dsimp only [t187231, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209585_ok,t209586_ok,t209587_ok]
  decide +kernel
def t187230 : CertTree := (.conflictDup 0 3 6 8)
theorem t187230_ok : checkTreeNode 11 72 13 [1,7,10,3,0,2,12,6,5,4] [] [] t187230 = true := by
  decide +kernel
def t187229 : CertTree := (.conflictDup 3 5 7 10)
theorem t187229_ok : checkTreeNode 11 72 13 [1,7,10,3,12,2,0,6,5,4] [] [] t187229 = true := by
  decide +kernel
def t187228 : CertTree := (.dual 30 [(1,p 0xa9473111ca40c51852882942),(2,p 0x2a41cc3c62902946),(2,p 0xf1ce61a2948),(1,p 0x739c294a)] [])
theorem t187228_ok : checkTreeNode 11 72 13 [1,7,10,3,0,2,0,6,5,4] [12] [] t187228 = true := by
  decide +kernel
def t187227 : CertTree := (.branch false t209582 [(4,t209583),(7,t209584)])
theorem t187227_ok : checkTreeNode 11 72 13 [1,11,7,3,0,2,6,0,5,4] [] [] t187227 = true := by
  dsimp only [t187227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209582_ok,t209583_ok,t209584_ok]
  decide +kernel
def t187226 : CertTree := (.branch false t209580 [(2,t209581)])
theorem t187226_ok : checkTreeNode 11 72 13 [1,6,0,3,12,2,8,11,5,4] [] [] t187226 = true := by
  dsimp only [t187226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209580_ok,t209581_ok]
  decide +kernel
def t187225 : CertTree := (.conflictDup 0 3 6 8)
theorem t187225_ok : checkTreeNode 11 72 13 [1,6,12,3,0,2,8,11,5,4] [] [] t187225 = true := by
  decide +kernel
def t187224 : CertTree := (.dual 10001 [(833,p 0x1e39482c418820c2),(834,p 0x1e314824418818c2)] [])
theorem t187224_ok : checkTreeNode 11 72 13 [1,6,0,3,0,2,8,11,5,4] [12] [] t187224 = true := by
  decide +kernel
def t187223 : CertTree := (.conflictDup 4 7 7 10)
theorem t187223_ok : checkTreeNode 11 72 13 [1,6,0,3,11,2,8,12,5,4] [] [] t187223 = true := by
  decide +kernel
def t187222 : CertTree := (.conflictDup 1 4 4 7)
theorem t187222_ok : checkTreeNode 11 72 13 [1,6,12,3,11,2,8,0,5,4] [] [] t187222 = true := by
  decide +kernel
def t187221 : CertTree := (.dual 9997 [(833,p 0x152907148308414420834618830c2),(834,p 0x4210)] [])
theorem t187221_ok : checkTreeNode 11 72 13 [1,6,0,3,11,2,8,0,5,4] [12] [] t187221 = true := by
  decide +kernel
def t187220 : CertTree := (.conflictDup 0 4 7 10)
theorem t187220_ok : checkTreeNode 11 72 13 [1,6,11,3,0,2,8,12,5,4] [] [] t187220 = true := by
  decide +kernel
def t187219 : CertTree := (.conflictDup 2 4 4 6)
theorem t187219_ok : checkTreeNode 11 72 13 [1,6,11,3,12,2,8,0,5,4] [] [] t187219 = true := by
  decide +kernel
def t187218 : CertTree := (.dual 9998 [(667,p 0xa94838941878e520528c2944),(666,p 0x54a41c420c3c72902946)] [])
theorem t187218_ok : checkTreeNode 11 72 13 [1,6,11,3,0,2,8,0,5,4] [12] [] t187218 = true := by
  decide +kernel
def t187217 : CertTree := (.advance 3 6 t209579)
theorem t187217_ok : checkTreeNode 11 72 13 [1,6,0,3,8,2,0,12,5,4] [] [] t187217 = true := by
  dsimp only [t187217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209579_ok]
  decide +kernel
def t187216 : CertTree := (.dual 1 [(1,p 0x842018c6)] [])
theorem t187216_ok : checkTreeNode 11 72 13 [1,6,0,3,8,2,12,0,5,4] [] [] t187216 = true := by
  decide +kernel
def t187215 : CertTree := (.dual 3 [(1,p 0x153c739839ca)] [])
theorem t187215_ok : checkTreeNode 11 72 13 [1,6,12,3,8,2,0,0,5,4] [] [] t187215 = true := by
  decide +kernel
def t187214 : CertTree := (.dual 10001 [(667,p 0xa9e39cc2c418820c2),(2666,p 0x153c739820c6)] [])
theorem t187214_ok : checkTreeNode 11 72 13 [1,6,0,3,8,2,0,0,5,4] [12] [] t187214 = true := by
  decide +kernel
def t187213 : CertTree := (.branch false t209576 [(4,t209577),(7,t209578)])
theorem t187213_ok : checkTreeNode 11 72 13 [1,6,8,3,0,2,10,0,5,4] [] [] t187213 = true := by
  dsimp only [t187213, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t209576_ok,t209577_ok,t209578_ok]
  decide +kernel
def t156440 : CertTree := (.conflictDup 5 7 7 10)
theorem t156440_ok : checkTreeNode 11 72 12 [1,7,0,5,0,2,11,3,6,4] [] [] t156440 = true := by
  decide +kernel
def t156439 : CertTree := (.conflictDup 4 6 7 10)
theorem t156439_ok : checkTreeNode 11 72 12 [1,7,0,5,11,2,0,3,6,4] [] [] t156439 = true := by
  decide +kernel
def t156438 : CertTree := (.branch false t187363 [(4,t187364),(6,t187365)])
theorem t156438_ok : checkTreeNode 11 72 12 [1,7,11,5,0,2,0,3,6,4] [] [] t156438 = true := by
  dsimp only [t156438, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187363_ok,t187364_ok,t187365_ok]
  decide +kernel
def t156437 : CertTree := (.dual 10000 [(1154,p 0x1520e61a314824418820c2),(769,p 0x2239cc34629020c6),(769,p 0x39ce34529020c6)] [])
theorem t156437_ok : checkTreeNode 11 72 12 [1,7,0,5,0,2,0,3,6,4] [11] [] t156437 = true := by
  decide +kernel
def t156436 : CertTree := (.branch false t187360 [(4,t187361),(8,t187362)])
theorem t156436_ok : checkTreeNode 11 72 12 [1,6,9,5,0,2,8,3,0,4] [] [] t156436 = true := by
  dsimp only [t156436, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187360_ok,t187361_ok,t187362_ok]
  decide +kernel
def t156435 : CertTree := (.dual 7 [(1,p 0x22394824418820c2)] [])
theorem t156435_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,7,3,11,4] [] [] t156435 = true := by
  decide +kernel
def t156434 : CertTree := (.dual 16 [(1,p 0xa94940a49c524c34518828c2),(1,p 0xa94940a49c524c24418820c2)] [])
theorem t156434_ok : checkTreeNode 11 72 12 [1,5,0,8,11,2,7,3,0,4] [] [] t156434 = true := by
  decide +kernel
def t156433 : CertTree := (.advance 5 8 t187359)
theorem t156433_ok : checkTreeNode 11 72 12 [1,5,11,8,0,2,7,3,0,4] [] [] t156433 = true := by
  dsimp only [t156433, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187359_ok]
  decide +kernel
def t156432 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t156432_ok : checkTreeNode 11 72 12 [1,5,0,8,0,2,7,3,0,4] [11] [] t156432 = true := by
  decide +kernel
def t156431 : CertTree := (.advance 8 10 t187358)
theorem t156431_ok : checkTreeNode 11 72 12 [1,5,0,10,7,2,0,3,8,4] [] [] t156431 = true := by
  dsimp only [t156431, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187358_ok]
  decide +kernel
def t156430 : CertTree := (.conflictDup 2 4 7 10)
theorem t156430_ok : checkTreeNode 11 72 12 [1,5,8,10,7,2,0,3,11,4] [] [] t156430 = true := by
  decide +kernel
def t156429 : CertTree := (.conflictDup 0 3 6 8)
theorem t156429_ok : checkTreeNode 11 72 12 [1,5,8,10,7,2,11,3,0,4] [] [] t156429 = true := by
  decide +kernel
def t156428 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c8),(2,p 0x2a525054839839ca),(2,p 0x1529281e39cc),(1,p 0xa4a439ce)] [])
theorem t156428_ok : checkTreeNode 11 72 12 [1,5,8,10,7,2,0,3,0,4] [11] [] t156428 = true := by
  decide +kernel
def t156427 : CertTree := (.branch false t187355 [(4,t187356),(8,t187357)])
theorem t156427_ok : checkTreeNode 11 72 12 [1,5,9,7,0,2,8,3,0,4] [] [] t156427 = true := by
  dsimp only [t156427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187355_ok,t187356_ok,t187357_ok]
  decide +kernel
def t156426 : CertTree := (.conflictDup 5 7 8 10)
theorem t156426_ok : checkTreeNode 11 72 12 [1,5,0,7,8,2,11,3,9,4] [] [] t156426 = true := by
  decide +kernel
def t156425 : CertTree := (.conflictDup 1 3 7 10)
theorem t156425_ok : checkTreeNode 11 72 12 [1,5,11,7,8,2,0,3,9,4] [] [] t156425 = true := by
  decide +kernel
def t156424 : CertTree := (.dual 13 [(1,p 0xa94730839439c834518828c2),(1,p 0x1e39cc1c318818c2)] [])
theorem t156424_ok : checkTreeNode 11 72 12 [1,5,0,7,8,2,0,3,9,4] [11] [] t156424 = true := by
  decide +kernel
def t156212 : CertTree := (.advance 5 7 t187231)
theorem t156212_ok : checkTreeNode 11 72 12 [1,7,0,3,0,2,10,6,5,4] [] [] t156212 = true := by
  dsimp only [t156212, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187231_ok]
  decide +kernel
def t156211 : CertTree := (.branch false t187228 [(4,t187229),(6,t187230)])
theorem t156211_ok : checkTreeNode 11 72 12 [1,7,10,3,0,2,0,6,5,4] [] [] t156211 = true := by
  dsimp only [t156211, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187228_ok,t187229_ok,t187230_ok]
  decide +kernel
def t156210 : CertTree := (.dual 8 [(1,p 0x1e394818a3122082),(2,p 0x1084)] [])
theorem t156210_ok : checkTreeNode 11 72 12 [1,0,7,3,0,2,6,11,5,4] [] [] t156210 = true := by
  decide +kernel
def t156209 : CertTree := (.dual 7 [(1,p 0x2a520e2106162082)] [])
theorem t156209_ok : checkTreeNode 11 72 12 [1,0,7,3,11,2,6,0,5,4] [] [] t156209 = true := by
  decide +kernel
def t156208 : CertTree := (.advance 0 2 t187227)
theorem t156208_ok : checkTreeNode 11 72 12 [1,11,7,3,0,2,6,0,5,4] [] [] t156208 = true := by
  dsimp only [t156208, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187227_ok]
  decide +kernel
def t156207 : CertTree := (.dual 30 [(1,p 0x2a520e290622394818a3162882),(2,p 0x2a520e21061e314814a3122082),(2,p 0x14840d14a40e1882),(1,p 0x14a50a1082)] [])
theorem t156207_ok : checkTreeNode 11 72 12 [1,0,7,3,0,2,6,0,5,4] [11] [] t156207 = true := by
  decide +kernel
def t156206 : CertTree := (.conflictDup 4 6 7 9)
theorem t156206_ok : checkTreeNode 11 72 12 [1,6,0,3,11,2,10,8,5,4] [] [] t156206 = true := by
  decide +kernel
def t156205 : CertTree := (.conflictDup 1 3 7 10)
theorem t156205_ok : checkTreeNode 11 72 12 [1,6,11,3,0,2,10,8,5,4] [] [] t156205 = true := by
  decide +kernel
def t156204 : CertTree := (.dual 30 [(1,p 0x22394834518828c2),(2,p 0x1e31482c418820c2),(2,p 0x1a29481c318818c2),(1,p 0x294a)] [])
theorem t156204_ok : checkTreeNode 11 72 12 [1,6,0,3,0,2,10,8,5,4] [11] [] t156204 = true := by
  decide +kernel
def t156203 : CertTree := (.branch false t187224 [(2,t187225),(4,t187226)])
theorem t156203_ok : checkTreeNode 11 72 12 [1,6,0,3,0,2,8,11,5,4] [] [] t156203 = true := by
  dsimp only [t156203, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187224_ok,t187225_ok,t187226_ok]
  decide +kernel
def t156202 : CertTree := (.branch false t187221 [(2,t187222),(7,t187223)])
theorem t156202_ok : checkTreeNode 11 72 12 [1,6,0,3,11,2,8,0,5,4] [] [] t156202 = true := by
  dsimp only [t156202, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187221_ok,t187222_ok,t187223_ok]
  decide +kernel
def t156201 : CertTree := (.branch false t187218 [(4,t187219),(7,t187220)])
theorem t156201_ok : checkTreeNode 11 72 12 [1,6,11,3,0,2,8,0,5,4] [] [] t156201 = true := by
  dsimp only [t156201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187218_ok,t187219_ok,t187220_ok]
  decide +kernel
def t156200 : CertTree := (.dual 9998 [(667,p 0x2a520e25061e39482c518820c2),(666,p 0x2a520e21061e39482c418820c2)] [])
theorem t156200_ok : checkTreeNode 11 72 12 [1,6,0,3,0,2,8,0,5,4] [11] [] t156200 = true := by
  decide +kernel
def t156199 : CertTree := (.branch false t187214 [(2,t187215),(6,t187216),(7,t187217)])
theorem t156199_ok : checkTreeNode 11 72 12 [1,6,0,3,8,2,0,0,5,4] [] [] t156199 = true := by
  dsimp only [t156199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187214_ok,t187215_ok,t187216_ok,t187217_ok]
  decide +kernel
def t156198 : CertTree := (.advance 5 7 t187213)
theorem t156198_ok : checkTreeNode 11 72 12 [1,6,8,3,0,2,10,0,5,4] [] [] t156198 = true := by
  dsimp only [t156198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t187213_ok]
  decide +kernel
def t119291 : CertTree := (.branch false t156437 [(2,t156438),(4,t156439),(6,t156440)])
theorem t119291_ok : checkTreeNode 11 72 11 [1,7,0,5,0,2,0,3,6,4] [] [] t119291 = true := by
  dsimp only [t119291, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156437_ok,t156438_ok,t156439_ok,t156440_ok]
  decide +kernel
def t119290 : CertTree := (.advance 6 8 t156436)
theorem t119290_ok : checkTreeNode 11 72 11 [1,6,9,5,0,2,8,3,0,4] [] [] t119290 = true := by
  dsimp only [t119290, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156436_ok]
  decide +kernel
def t119289 : CertTree := (.branch false t156432 [(2,t156433),(4,t156434),(8,t156435)])
theorem t119289_ok : checkTreeNode 11 72 11 [1,5,0,8,0,2,7,3,0,4] [] [] t119289 = true := by
  dsimp only [t119289, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156432_ok,t156433_ok,t156434_ok,t156435_ok]
  decide +kernel
def t119288 : CertTree := (.conflictDup 5 7 8 10)
theorem t119288_ok : checkTreeNode 11 72 11 [1,5,0,0,7,2,10,3,8,4] [] [] t119288 = true := by
  decide +kernel
def t119287 : CertTree := (.advance 7 9 t156431)
theorem t119287_ok : checkTreeNode 11 72 11 [1,5,0,10,7,2,0,3,8,4] [] [] t119287 = true := by
  dsimp only [t119287, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156431_ok]
  decide +kernel
def t119286 : CertTree := (.conflictDup 1 3 7 10)
theorem t119286_ok : checkTreeNode 11 72 11 [1,5,10,0,7,2,0,3,8,4] [] [] t119286 = true := by
  decide +kernel
def t119285 : CertTree := (.dual 10001 [(1429,p 0x111ce60e728d1c318818c2),(1428,p 0x78e730b1c318818c2),(1429,p 0x1ce71618c6)] [])
theorem t119285_ok : checkTreeNode 11 72 11 [1,5,0,0,7,2,0,3,8,4] [10] [] t119285 = true := by
  decide +kernel
def t119284 : CertTree := (.conflictDup 3 6 7 10)
theorem t119284_ok : checkTreeNode 11 72 11 [1,5,0,8,7,2,0,3,10,4] [] [] t119284 = true := by
  decide +kernel
def t119283 : CertTree := (.conflictDup 3 5 5 8)
theorem t119283_ok : checkTreeNode 11 72 11 [1,5,0,8,7,2,10,3,0,4] [] [] t119283 = true := by
  decide +kernel
def t119282 : CertTree := (.conflictDup 1 3 3 5)
theorem t119282_ok : checkTreeNode 11 72 11 [1,5,10,8,7,2,0,3,0,4] [] [] t119282 = true := by
  decide +kernel
def t119281 : CertTree := (.dual 10005 [(556,p 0x54a4a0a94730a39439c834618830c2),(555,p 0x2a52503c739839ca1c318818c2),(556,p 0x1529281e39cc1c318818c2)] [])
theorem t119281_ok : checkTreeNode 11 72 11 [1,5,0,8,7,2,0,3,0,4] [10] [] t119281 = true := by
  decide +kernel
def t119280 : CertTree := (.conflictDup 0 3 8 10)
theorem t119280_ok : checkTreeNode 11 72 11 [1,5,8,0,7,2,0,3,10,4] [] [] t119280 = true := by
  decide +kernel
def t119279 : CertTree := (.conflictDup 1 3 6 8)
theorem t119279_ok : checkTreeNode 11 72 11 [1,5,8,0,7,2,10,3,0,4] [] [] t119279 = true := by
  decide +kernel
def t119278 : CertTree := (.branch false t156428 [(6,t156429),(8,t156430)])
theorem t119278_ok : checkTreeNode 11 72 11 [1,5,8,10,7,2,0,3,0,4] [] [] t119278 = true := by
  dsimp only [t119278, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156428_ok,t156429_ok,t156430_ok]
  decide +kernel
def t119277 : CertTree := (.dual 10000 [(714,p 0x54a4a0a90730839468c41852082902),(1429,p 0x2a52504473982908)] [])
theorem t119277_ok : checkTreeNode 11 72 11 [1,5,8,0,7,2,0,3,0,4] [10] [] t119277 = true := by
  decide +kernel
def t119276 : CertTree := (.advance 6 8 t156427)
theorem t119276_ok : checkTreeNode 11 72 11 [1,5,9,7,0,2,8,3,0,4] [] [] t119276 = true := by
  dsimp only [t119276, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156427_ok]
  decide +kernel
def t119275 : CertTree := (.branch false t156424 [(2,t156425),(6,t156426)])
theorem t119275_ok : checkTreeNode 11 72 11 [1,5,0,7,8,2,0,3,9,4] [] [] t119275 = true := by
  dsimp only [t119275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156424_ok,t156425_ok,t156426_ok]
  decide +kernel
def t118988 : CertTree := (.advance 7 9 t156212)
theorem t118988_ok : checkTreeNode 11 72 11 [1,7,0,3,0,2,10,6,5,4] [] [] t118988 = true := by
  dsimp only [t118988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156212_ok]
  decide +kernel
def t118987 : CertTree := (.conflictDup 3 6 7 10)
theorem t118987_ok : checkTreeNode 11 72 11 [1,7,0,3,10,2,0,6,5,4] [] [] t118987 = true := by
  decide +kernel
def t118986 : CertTree := (.advance 7 9 t156211)
theorem t118986_ok : checkTreeNode 11 72 11 [1,7,10,3,0,2,0,6,5,4] [] [] t118986 = true := by
  dsimp only [t118986, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156211_ok]
  decide +kernel
def t118985 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t118985_ok : checkTreeNode 11 72 11 [1,7,0,3,0,2,0,6,5,4] [10] [] t118985 = true := by
  decide +kernel
def t118984 : CertTree := (.branch false t156207 [(1,t156208),(4,t156209),(7,t156210)])
theorem t118984_ok : checkTreeNode 11 72 11 [1,0,7,3,0,2,6,0,5,4] [] [] t118984 = true := by
  dsimp only [t118984, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156207_ok,t156208_ok,t156209_ok,t156210_ok]
  decide +kernel
def t118983 : CertTree := (.branch false t156204 [(2,t156205),(4,t156206)])
theorem t118983_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,10,8,5,4] [] [] t118983 = true := by
  dsimp only [t118983, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156204_ok,t156205_ok,t156206_ok]
  decide +kernel
def t118982 : CertTree := (.conflictDup 3 5 7 9)
theorem t118982_ok : checkTreeNode 11 72 11 [1,6,0,3,10,2,0,8,5,4] [] [] t118982 = true := by
  decide +kernel
def t118981 : CertTree := (.conflictDup 0 3 7 10)
theorem t118981_ok : checkTreeNode 11 72 11 [1,6,10,3,0,2,0,8,5,4] [] [] t118981 = true := by
  decide +kernel
def t118980 : CertTree := (.dual 10001 [(435,p 0x1524e61e39482c418820c2),(869,p 0x1320e61a314824418820c2),(870,p 0x1e39cc34629020c6)] [])
theorem t118980_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,0,8,5,4] [10] [] t118980 = true := by
  decide +kernel
def t118979 : CertTree := (.branch false t156200 [(2,t156201),(4,t156202),(7,t156203)])
theorem t118979_ok : checkTreeNode 11 72 11 [1,6,0,3,0,2,8,0,5,4] [] [] t118979 = true := by
  dsimp only [t118979, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156200_ok,t156201_ok,t156202_ok,t156203_ok]
  decide +kernel
def t118978 : CertTree := (.advance 3 5 t156199)
theorem t118978_ok : checkTreeNode 11 72 11 [1,6,0,3,8,2,0,0,5,4] [] [] t118978 = true := by
  dsimp only [t118978, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156199_ok]
  decide +kernel
def t118977 : CertTree := (.conflictDup 0 3 7 9)
theorem t118977_ok : checkTreeNode 11 72 11 [1,6,8,3,0,2,0,10,5,4] [] [] t118977 = true := by
  decide +kernel
def t118976 : CertTree := (.advance 2 4 t156198)
theorem t118976_ok : checkTreeNode 11 72 11 [1,6,8,3,0,2,10,0,5,4] [] [] t118976 = true := by
  dsimp only [t118976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156198_ok]
  decide +kernel
def t118975 : CertTree := (.conflictDup 0 3 3 6)
theorem t118975_ok : checkTreeNode 11 72 11 [1,6,8,3,10,2,0,0,5,4] [] [] t118975 = true := by
  decide +kernel
def t118974 : CertTree := (.dual 30 [(1,p 0x2aa9473111ca40c51852882942),(2,p 0xaaa41cc3c62902946),(2,p 0x54f1ce61a2948),(1,p 0x739c294a)] [])
theorem t118974_ok : checkTreeNode 11 72 11 [1,6,8,3,0,2,0,0,5,4] [10] [] t118974 = true := by
  decide +kernel
def t80881 : CertTree := (.advance 8 10 t119291)
theorem t80881_ok : checkTreeNode 11 72 10 [1,7,0,5,0,2,0,3,6,4] [] [] t80881 = true := by
  dsimp only [t80881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119291_ok]
  decide +kernel
def t80880 : CertTree := (.conflictDup 6 8 8 10)
theorem t80880_ok : checkTreeNode 11 72 10 [1,6,0,5,0,2,9,3,8,4] [] [] t80880 = true := by
  decide +kernel
def t80879 : CertTree := (.conflictDup 4 6 7 9)
theorem t80879_ok : checkTreeNode 11 72 10 [1,6,0,5,9,2,0,3,8,4] [] [] t80879 = true := by
  decide +kernel
def t80878 : CertTree := (.conflictDup 1 3 7 10)
theorem t80878_ok : checkTreeNode 11 72 10 [1,6,9,5,0,2,0,3,8,4] [] [] t80878 = true := by
  decide +kernel
def t80877 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80877_ok : checkTreeNode 11 72 10 [1,6,0,5,0,2,0,3,8,4] [9] [] t80877 = true := by
  decide +kernel
def t80876 : CertTree := (.conflictDup 5 8 8 10)
theorem t80876_ok : checkTreeNode 11 72 10 [1,6,0,5,0,2,8,3,9,4] [] [] t80876 = true := by
  decide +kernel
def t80875 : CertTree := (.conflictDup 4 6 6 8)
theorem t80875_ok : checkTreeNode 11 72 10 [1,6,0,5,9,2,8,3,0,4] [] [] t80875 = true := by
  decide +kernel
def t80874 : CertTree := (.advance 5 7 t119290)
theorem t80874_ok : checkTreeNode 11 72 10 [1,6,9,5,0,2,8,3,0,4] [] [] t80874 = true := by
  dsimp only [t80874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119290_ok]
  decide +kernel
def t80873 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t80873_ok : checkTreeNode 11 72 10 [1,6,0,5,0,2,8,3,0,4] [9] [] t80873 = true := by
  decide +kernel
def t80872 : CertTree := (.conflictDup 3 5 8 10)
theorem t80872_ok : checkTreeNode 11 72 10 [1,6,0,5,8,2,0,3,9,4] [] [] t80872 = true := by
  decide +kernel
def t80871 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c34518828c2),(2,p 0x54a4a0524e2c418820c2),(2,p 0x2a52501c318818c2),(1,p 0x5252)] [])
theorem t80871_ok : checkTreeNode 11 72 10 [1,6,0,5,8,2,9,3,0,4] [] [] t80871 = true := by
  decide +kernel
def t80870 : CertTree := (.conflictDup 1 3 3 6)
theorem t80870_ok : checkTreeNode 11 72 10 [1,6,9,5,8,2,0,3,0,4] [] [] t80870 = true := by
  decide +kernel
def t80869 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839439c834518828c2),(2,p 0x2a525054839839ca2c418820c2),(2,p 0x1529281e39cc1c318818c2),(1,p 0xa4a439ce)] [])
theorem t80869_ok : checkTreeNode 11 72 10 [1,6,0,5,8,2,0,3,0,4] [9] [] t80869 = true := by
  decide +kernel
def t80868 : CertTree := (.conflictDup 5 7 8 10)
theorem t80868_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,9,3,7,4] [] [] t80868 = true := by
  decide +kernel
def t80867 : CertTree := (.conflictDup 2 4 7 10)
theorem t80867_ok : checkTreeNode 11 72 10 [1,0,5,9,6,2,0,3,7,4] [] [] t80867 = true := by
  decide +kernel
def t80866 : CertTree := (.conflictDup 1 3 7 10)
theorem t80866_ok : checkTreeNode 11 72 10 [1,9,5,0,6,2,0,3,7,4] [] [] t80866 = true := by
  decide +kernel
def t80865 : CertTree := (.dual 30 [(1,p 0x1528e610728f1883162882),(2,p 0x1520e60e728d1483122082),(2,p 0x1e39cc14840e1882),(1,p 0x39ce10840a1082)] [])
theorem t80865_ok : checkTreeNode 11 72 10 [1,0,5,0,6,2,0,3,7,4] [9] [] t80865 = true := by
  decide +kernel
def t80864 : CertTree := (.conflictDup 0 3 7 9)
theorem t80864_ok : checkTreeNode 11 72 10 [1,6,5,0,8,2,0,3,9,4] [] [] t80864 = true := by
  decide +kernel
def t80863 : CertTree := (.conflictDup 0 3 6 8)
theorem t80863_ok : checkTreeNode 11 72 10 [1,6,5,0,8,2,9,3,0,4] [] [] t80863 = true := by
  decide +kernel
def t80862 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t80862_ok : checkTreeNode 11 72 10 [1,6,5,9,8,2,0,3,0,4] [] [] t80862 = true := by
  decide +kernel
def t80861 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t80861_ok : checkTreeNode 11 72 10 [1,6,5,0,8,2,0,3,0,4] [9] [] t80861 = true := by
  decide +kernel
def t80860 : CertTree := (.conflictDup 5 7 8 10)
theorem t80860_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,9,3,7,4] [] [] t80860 = true := by
  decide +kernel
def t80859 : CertTree := (.conflictDup 4 6 8 10)
theorem t80859_ok : checkTreeNode 11 72 10 [1,5,0,8,9,2,0,3,7,4] [] [] t80859 = true := by
  decide +kernel
def t80858 : CertTree := (.conflictDup 1 3 7 10)
theorem t80858_ok : checkTreeNode 11 72 10 [1,5,9,8,0,2,0,3,7,4] [] [] t80858 = true := by
  decide +kernel
def t80857 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80857_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,0,3,7,4] [9] [] t80857 = true := by
  decide +kernel
def t80856 : CertTree := (.advance 6 8 t119289)
theorem t80856_ok : checkTreeNode 11 72 10 [1,5,0,8,0,2,7,3,0,4] [] [] t80856 = true := by
  dsimp only [t80856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119289_ok]
  decide +kernel
def t80855 : CertTree := (.branch false t119285 [(2,t119286),(3,t119287),(6,t119288)])
theorem t80855_ok : checkTreeNode 11 72 10 [1,5,0,0,7,2,0,3,8,4] [] [] t80855 = true := by
  dsimp only [t80855, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119285_ok,t119286_ok,t119287_ok,t119288_ok]
  decide +kernel
def t80854 : CertTree := (.branch false t119281 [(2,t119282),(6,t119283),(8,t119284)])
theorem t80854_ok : checkTreeNode 11 72 10 [1,5,0,8,7,2,0,3,0,4] [] [] t80854 = true := by
  dsimp only [t80854, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119281_ok,t119282_ok,t119283_ok,t119284_ok]
  decide +kernel
def t80853 : CertTree := (.branch false t119277 [(3,t119278),(6,t119279),(8,t119280)])
theorem t80853_ok : checkTreeNode 11 72 10 [1,5,8,0,7,2,0,3,0,4] [] [] t80853 = true := by
  dsimp only [t80853, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119277_ok,t119278_ok,t119279_ok,t119280_ok]
  decide +kernel
def t80852 : CertTree := (.conflictDup 6 8 8 10)
theorem t80852_ok : checkTreeNode 11 72 10 [1,5,0,7,0,2,9,3,8,4] [] [] t80852 = true := by
  decide +kernel
def t80851 : CertTree := (.conflictDup 4 6 7 9)
theorem t80851_ok : checkTreeNode 11 72 10 [1,5,0,7,9,2,0,3,8,4] [] [] t80851 = true := by
  decide +kernel
def t80850 : CertTree := (.conflictDup 0 3 7 10)
theorem t80850_ok : checkTreeNode 11 72 10 [1,5,9,7,0,2,0,3,8,4] [] [] t80850 = true := by
  decide +kernel
def t80849 : CertTree := (.dual 10002 [(909,p 0x1320e61e314824418820c2),(455,p 0x1120e61a314824418820c2),(909,p 0x2239cc34629020c6)] [])
theorem t80849_ok : checkTreeNode 11 72 10 [1,5,0,7,0,2,0,3,8,4] [9] [] t80849 = true := by
  decide +kernel
def t80848 : CertTree := (.conflictDup 5 8 8 10)
theorem t80848_ok : checkTreeNode 11 72 10 [1,5,0,7,0,2,8,3,9,4] [] [] t80848 = true := by
  decide +kernel
def t80847 : CertTree := (.conflictDup 4 6 6 8)
theorem t80847_ok : checkTreeNode 11 72 10 [1,5,0,7,9,2,8,3,0,4] [] [] t80847 = true := by
  decide +kernel
def t80846 : CertTree := (.advance 5 7 t119276)
theorem t80846_ok : checkTreeNode 11 72 10 [1,5,9,7,0,2,8,3,0,4] [] [] t80846 = true := by
  dsimp only [t80846, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119276_ok]
  decide +kernel
def t80845 : CertTree := (.dual 30 [(1,p 0x54a4a0524e292622394834518828c2),(2,p 0x2a525029271e31482c418820c2),(2,p 0x1529281a29481c318818c2),(1,p 0xa4a4294a)] [])
theorem t80845_ok : checkTreeNode 11 72 10 [1,5,0,7,0,2,8,3,0,4] [9] [] t80845 = true := by
  decide +kernel
def t80844 : CertTree := (.advance 4 6 t119275)
theorem t80844_ok : checkTreeNode 11 72 10 [1,5,0,7,8,2,0,3,9,4] [] [] t80844 = true := by
  dsimp only [t80844, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t119275_ok]
  decide +kernel
def t80843 : CertTree := (.dual 7 [(1,p 0xa94940a49c4a4c2c418820c2)] [])
theorem t80843_ok : checkTreeNode 11 72 10 [1,5,0,7,8,2,9,3,0,4] [] [] t80843 = true := by
  decide +kernel
def t80842 : CertTree := (.conflictDup 0 3 3 5)
theorem t80842_ok : checkTreeNode 11 72 10 [1,5,9,7,8,2,0,3,0,4] [] [] t80842 = true := by
  decide +kernel
def t80841 : CertTree := (.dual 12 [(1,p 0x54a4a0a92730939441c834618830c2)] [])
theorem t80841_ok : checkTreeNode 11 72 10 [1,5,0,7,8,2,0,3,0,4] [9] [] t80841 = true := by
  decide +kernel
def t80840 : CertTree := (.conflictDup 1 3 8 10)
theorem t80840_ok : checkTreeNode 11 72 10 [1,5,8,7,0,2,0,3,9,4] [] [] t80840 = true := by
  decide +kernel
def t80839 : CertTree := (.conflictDup 0 3 5 8)
theorem t80839_ok : checkTreeNode 11 72 10 [1,5,8,7,0,2,9,3,0,4] [] [] t80839 = true := by
  decide +kernel
def t80838 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t80838_ok : checkTreeNode 11 72 10 [1,5,8,7,9,2,0,3,0,4] [] [] t80838 = true := by
  decide +kernel
def t80837 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t80837_ok : checkTreeNode 11 72 10 [1,5,8,7,0,2,0,3,0,4] [9] [] t80837 = true := by
  decide +kernel
def t80836 : CertTree := (.conflictDup 0 3 8 10)
theorem t80836_ok : checkTreeNode 11 72 10 [1,5,7,0,8,2,0,3,9,4] [] [] t80836 = true := by
  decide +kernel
def t80835 : CertTree := (.conflictDup 1 3 6 8)
theorem t80835_ok : checkTreeNode 11 72 10 [1,5,7,0,8,2,9,3,0,4] [] [] t80835 = true := by
  decide +kernel
def t80834 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t80834_ok : checkTreeNode 11 72 10 [1,5,7,9,8,2,0,3,0,4] [] [] t80834 = true := by
  decide +kernel
def t80833 : CertTree := (.dual 30 [(1,p 0x54a4a0a94730839478c41852082902),(2,p 0x54a4a0a90730739468a41842082102),(2,p 0x2a52503c73982908),(1,p 0x14948739c2108)] [])
theorem t80833_ok : checkTreeNode 11 72 10 [1,5,7,0,8,2,0,3,0,4] [9] [] t80833 = true := by
  decide +kernel
def t80832 : CertTree := (.conflictDup 0 3 8 10)
theorem t80832_ok : checkTreeNode 11 72 10 [1,5,7,8,0,2,0,3,9,4] [] [] t80832 = true := by
  decide +kernel
def t80831 : CertTree := (.conflictDup 1 3 6 8)
theorem t80831_ok : checkTreeNode 11 72 10 [1,5,7,8,0,2,9,3,0,4] [] [] t80831 = true := by
  decide +kernel
def t80830 : CertTree := (.dual 4 [(1,p 0x1529282241cc)] [])
theorem t80830_ok : checkTreeNode 11 72 10 [1,5,7,8,9,2,0,3,0,4] [] [] t80830 = true := by
  decide +kernel
def t80829 : CertTree := (.dual 30 [(1,p 0x54a4a0a9473111ca40c51852882942),(2,p 0x1529282a41cc3c62902946),(2,p 0xa94940f1ce61a2948),(1,p 0x14948739c294a)] [])
theorem t80829_ok : checkTreeNode 11 72 10 [1,5,7,8,0,2,0,3,0,4] [9] [] t80829 = true := by
  decide +kernel
def t80501 : CertTree := (.branch false t118985 [(2,t118986),(4,t118987),(6,t118988)])
theorem t80501_ok : checkTreeNode 11 72 10 [1,7,0,3,0,2,0,6,5,4] [] [] t80501 = true := by
  dsimp only [t80501, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118985_ok,t118986_ok,t118987_ok,t118988_ok]
  decide +kernel
def t80500 : CertTree := (.advance 2 4 t118984)
theorem t80500_ok : checkTreeNode 11 72 10 [1,0,7,3,0,2,6,0,5,4] [] [] t80500 = true := by
  dsimp only [t80500, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118984_ok]
  decide +kernel
def t80499 : CertTree := (.branch false t118980 [(2,t118981),(4,t118982),(6,t118983)])
theorem t80499_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,0,8,5,4] [] [] t80499 = true := by
  dsimp only [t80499, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118980_ok,t118981_ok,t118982_ok,t118983_ok]
  decide +kernel
def t80498 : CertTree := (.advance 5 7 t118979)
theorem t80498_ok : checkTreeNode 11 72 10 [1,6,0,3,0,2,8,0,5,4] [] [] t80498 = true := by
  dsimp only [t80498, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118979_ok]
  decide +kernel
def t80497 : CertTree := (.advance 4 6 t118978)
theorem t80497_ok : checkTreeNode 11 72 10 [1,6,0,3,8,2,0,0,5,4] [] [] t80497 = true := by
  dsimp only [t80497, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118978_ok]
  decide +kernel
def t80496 : CertTree := (.branch false t118974 [(4,t118975),(6,t118976),(7,t118977)])
theorem t80496_ok : checkTreeNode 11 72 10 [1,6,8,3,0,2,0,0,5,4] [] [] t80496 = true := by
  dsimp only [t80496, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t118974_ok,t118975_ok,t118976_ok,t118977_ok]
  decide +kernel
def t47179 : CertTree := (.conflictDup 5 7 8 10)
theorem t47179_ok : checkTreeNode 11 72 9 [1,0,7,5,0,2,8,3,6,4] [] [] t47179 = true := by
  decide +kernel
def t47178 : CertTree := (.conflictDup 4 6 8 10)
theorem t47178_ok : checkTreeNode 11 72 9 [1,0,7,5,8,2,0,3,6,4] [] [] t47178 = true := by
  decide +kernel
def t47177 : CertTree := (.conflictDup 0 2 7 9)
theorem t47177_ok : checkTreeNode 11 72 9 [1,8,7,5,0,2,0,3,6,4] [] [] t47177 = true := by
  decide +kernel
def t47176 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47176_ok : checkTreeNode 11 72 9 [1,0,7,5,0,2,0,3,6,4] [8] [] t47176 = true := by
  decide +kernel
def t47175 : CertTree := (.advance 7 9 t80881)
theorem t47175_ok : checkTreeNode 11 72 9 [1,7,0,5,0,2,0,3,6,4] [] [] t47175 = true := by
  dsimp only [t47175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80881_ok]
  decide +kernel
def t47174 : CertTree := (.branch false t80877 [(2,t80878),(4,t80879),(6,t80880)])
theorem t47174_ok : checkTreeNode 11 72 9 [1,6,0,5,0,2,0,3,8,4] [] [] t47174 = true := by
  dsimp only [t47174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80877_ok,t80878_ok,t80879_ok,t80880_ok]
  decide +kernel
def t47173 : CertTree := (.branch false t80873 [(2,t80874),(4,t80875),(8,t80876)])
theorem t47173_ok : checkTreeNode 11 72 9 [1,6,0,5,0,2,8,3,0,4] [] [] t47173 = true := by
  dsimp only [t47173, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80873_ok,t80874_ok,t80875_ok,t80876_ok]
  decide +kernel
def t47172 : CertTree := (.branch false t80869 [(2,t80870),(6,t80871),(8,t80872)])
theorem t47172_ok : checkTreeNode 11 72 9 [1,6,0,5,8,2,0,3,0,4] [] [] t47172 = true := by
  dsimp only [t47172, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80869_ok,t80870_ok,t80871_ok,t80872_ok]
  decide +kernel
def t47171 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t47171_ok : checkTreeNode 11 72 9 [1,6,8,5,0,2,0,3,0,4] [] [] t47171 = true := by
  decide +kernel
def t47170 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t47170_ok : checkTreeNode 11 72 9 [1,6,0,5,0,2,0,3,0,4] [8] [] t47170 = true := by
  decide +kernel
def t47169 : CertTree := (.conflictDup 5 7 8 10)
theorem t47169_ok : checkTreeNode 11 72 9 [1,0,5,7,0,2,8,3,6,4] [] [] t47169 = true := by
  decide +kernel
def t47168 : CertTree := (.conflictDup 4 6 8 10)
theorem t47168_ok : checkTreeNode 11 72 9 [1,0,5,7,8,2,0,3,6,4] [] [] t47168 = true := by
  decide +kernel
def t47167 : CertTree := (.conflictDup 1 3 7 10)
theorem t47167_ok : checkTreeNode 11 72 9 [1,8,5,7,0,2,0,3,6,4] [] [] t47167 = true := by
  decide +kernel
def t47166 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t47166_ok : checkTreeNode 11 72 9 [1,0,5,7,0,2,0,3,6,4] [8] [] t47166 = true := by
  decide +kernel
def t47165 : CertTree := (.branch false t80865 [(1,t80866),(3,t80867),(6,t80868)])
theorem t47165_ok : checkTreeNode 11 72 9 [1,0,5,0,6,2,0,3,7,4] [] [] t47165 = true := by
  dsimp only [t47165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80865_ok,t80866_ok,t80867_ok,t80868_ok]
  decide +kernel
def t47164 : CertTree := (.conflictDup 0 3 8 10)
theorem t47164_ok : checkTreeNode 11 72 9 [1,6,5,0,0,2,0,3,8,4] [] [] t47164 = true := by
  decide +kernel
def t47163 : CertTree := (.conflictDup 1 3 6 8)
theorem t47163_ok : checkTreeNode 11 72 9 [1,6,5,0,0,2,8,3,0,4] [] [] t47163 = true := by
  decide +kernel
def t47162 : CertTree := (.branch false t80861 [(3,t80862),(6,t80863),(8,t80864)])
theorem t47162_ok : checkTreeNode 11 72 9 [1,6,5,0,8,2,0,3,0,4] [] [] t47162 = true := by
  dsimp only [t47162, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80861_ok,t80862_ok,t80863_ok,t80864_ok]
  decide +kernel
def t47161 : CertTree := (.dual 10001 [(1667,p 0x1529282241cc3462902946),(833,p 0x2a5250448398314a)] [])
theorem t47161_ok : checkTreeNode 11 72 9 [1,6,5,8,0,2,0,3,0,4] [] [] t47161 = true := by
  decide +kernel
def t47160 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t47160_ok : checkTreeNode 11 72 9 [1,6,5,0,0,2,0,3,0,4] [8] [] t47160 = true := by
  decide +kernel
def t47159 : CertTree := (.conflictDup 6 8 8 10)
theorem t47159_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,8,3,7,4] [] [] t47159 = true := by
  decide +kernel
def t47158 : CertTree := (.conflictDup 4 6 7 9)
theorem t47158_ok : checkTreeNode 11 72 9 [1,5,0,0,8,2,0,3,7,4] [] [] t47158 = true := by
  decide +kernel
def t47157 : CertTree := (.branch false t80857 [(2,t80858),(4,t80859),(6,t80860)])
theorem t47157_ok : checkTreeNode 11 72 9 [1,5,0,8,0,2,0,3,7,4] [] [] t47157 = true := by
  dsimp only [t47157, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80857_ok,t80858_ok,t80859_ok,t80860_ok]
  decide +kernel
def t47156 : CertTree := (.conflictDup 0 3 7 10)
theorem t47156_ok : checkTreeNode 11 72 9 [1,5,8,0,0,2,0,3,7,4] [] [] t47156 = true := by
  decide +kernel
def t47155 : CertTree := (.dual 3 [(1,p 0x2239cc34b1c318818c2)] [])
theorem t47155_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,0,3,7,4] [8] [] t47155 = true := by
  decide +kernel
def t47154 : CertTree := (.conflictDup 5 8 8 10)
theorem t47154_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,7,3,8,4] [] [] t47154 = true := by
  decide +kernel
def t47153 : CertTree := (.conflictDup 4 6 6 8)
theorem t47153_ok : checkTreeNode 11 72 9 [1,5,0,0,8,2,7,3,0,4] [] [] t47153 = true := by
  decide +kernel
def t47152 : CertTree := (.advance 5 7 t80856)
theorem t47152_ok : checkTreeNode 11 72 9 [1,5,0,8,0,2,7,3,0,4] [] [] t47152 = true := by
  dsimp only [t47152, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80856_ok]
  decide +kernel
def t47151 : CertTree := (.dual 1 [(1,p 0x2529162108)] [])
theorem t47151_ok : checkTreeNode 11 72 9 [1,5,8,0,0,2,7,3,0,4] [] [] t47151 = true := by
  decide +kernel
def t47150 : CertTree := (.dual 30 [(1,p 0xa94940a49c524c44f34518828c2),(2,p 0x54a4a0524e3cd2c418820c2),(2,p 0x2a525034b1c318818c2),(1,p 0x2929162108)] [])
theorem t47150_ok : checkTreeNode 11 72 9 [1,5,0,0,0,2,7,3,0,4] [8] [] t47150 = true := by
  decide +kernel
def t47149 : CertTree := (.advance 4 6 t80855)
theorem t47149_ok : checkTreeNode 11 72 9 [1,5,0,0,7,2,0,3,8,4] [] [] t47149 = true := by
  dsimp only [t47149, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80855_ok]
  decide +kernel
def t47148 : CertTree := (.dual 16 [(1,p 0x54a4a0524e292614929134518828c2),(2,p 0xa92940b1c318818c2)] [])
theorem t47148_ok : checkTreeNode 11 72 9 [1,5,0,0,7,2,8,3,0,4] [] [] t47148 = true := by
  decide +kernel
def t47147 : CertTree := (.advance 4 6 t80854)
theorem t47147_ok : checkTreeNode 11 72 9 [1,5,0,8,7,2,0,3,0,4] [] [] t47147 = true := by
  dsimp only [t47147, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80854_ok]
  decide +kernel
def t47146 : CertTree := (.advance 4 6 t80853)
theorem t47146_ok : checkTreeNode 11 72 9 [1,5,8,0,7,2,0,3,0,4] [] [] t47146 = true := by
  dsimp only [t47146, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80853_ok]
  decide +kernel
def t47145 : CertTree := (.dual 9998 [(571,p 0xa94941528e614728f34618830c2),(858,p 0xa94940f1ce60e728d1c318818c2),(285,p 0x29290e18c4),(286,p 0x4a52)] [])
theorem t47145_ok : checkTreeNode 11 72 9 [1,5,0,0,7,2,0,3,0,4] [8] [] t47145 = true := by
  decide +kernel
def t47144 : CertTree := (.branch false t80849 [(2,t80850),(4,t80851),(6,t80852)])
theorem t47144_ok : checkTreeNode 11 72 9 [1,5,0,7,0,2,0,3,8,4] [] [] t47144 = true := by
  dsimp only [t47144, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80849_ok,t80850_ok,t80851_ok,t80852_ok]
  decide +kernel
def t47143 : CertTree := (.branch false t80845 [(2,t80846),(4,t80847),(8,t80848)])
theorem t47143_ok : checkTreeNode 11 72 9 [1,5,0,7,0,2,8,3,0,4] [] [] t47143 = true := by
  dsimp only [t47143, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80845_ok,t80846_ok,t80847_ok,t80848_ok]
  decide +kernel
def t47142 : CertTree := (.branch false t80841 [(2,t80842),(6,t80843),(8,t80844)])
theorem t47142_ok : checkTreeNode 11 72 9 [1,5,0,7,8,2,0,3,0,4] [] [] t47142 = true := by
  dsimp only [t47142, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80841_ok,t80842_ok,t80843_ok,t80844_ok]
  decide +kernel
def t47141 : CertTree := (.branch false t80837 [(4,t80838),(6,t80839),(8,t80840)])
theorem t47141_ok : checkTreeNode 11 72 9 [1,5,8,7,0,2,0,3,0,4] [] [] t47141 = true := by
  dsimp only [t47141, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80837_ok,t80838_ok,t80839_ok,t80840_ok]
  decide +kernel
def t47140 : CertTree := (.dual 10002 [(1667,p 0xa94941320e61e314824418820c2),(1666,p 0x94a4294a)] [])
theorem t47140_ok : checkTreeNode 11 72 9 [1,5,0,7,0,2,0,3,0,4] [8] [] t47140 = true := by
  decide +kernel
def t47139 : CertTree := (.conflictDup 1 3 8 10)
theorem t47139_ok : checkTreeNode 11 72 9 [1,5,7,0,0,2,0,3,8,4] [] [] t47139 = true := by
  decide +kernel
def t47138 : CertTree := (.conflictDup 0 3 5 8)
theorem t47138_ok : checkTreeNode 11 72 9 [1,5,7,0,0,2,8,3,0,4] [] [] t47138 = true := by
  decide +kernel
def t47137 : CertTree := (.branch false t80833 [(3,t80834),(6,t80835),(8,t80836)])
theorem t47137_ok : checkTreeNode 11 72 9 [1,5,7,0,8,2,0,3,0,4] [] [] t47137 = true := by
  dsimp only [t47137, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80833_ok,t80834_ok,t80835_ok,t80836_ok]
  decide +kernel
def t47136 : CertTree := (.branch false t80829 [(4,t80830),(6,t80831),(8,t80832)])
theorem t47136_ok : checkTreeNode 11 72 9 [1,5,7,8,0,2,0,3,0,4] [] [] t47136 = true := by
  dsimp only [t47136, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80829_ok,t80830_ok,t80831_ok,t80832_ok]
  decide +kernel
def t47135 : CertTree := (.dual 30 [(1,p 0xa94941528e62278c41852082902),(2,p 0xa94941520e61e68a41842082102),(2,p 0xa94940f1ce61a2908),(1,p 0x52521ce7162108)] [])
theorem t47135_ok : checkTreeNode 11 72 9 [1,5,7,0,0,2,0,3,0,4] [8] [] t47135 = true := by
  decide +kernel
def t46844 : CertTree := (.conflictDup 2 4 5 7)
theorem t46844_ok : checkTreeNode 11 72 9 [1,0,7,3,0,2,8,6,5,4] [] [] t46844 = true := by
  decide +kernel
def t46843 : CertTree := (.conflictDup 3 5 7 9)
theorem t46843_ok : checkTreeNode 11 72 9 [1,0,7,3,8,2,0,6,5,4] [] [] t46843 = true := by
  decide +kernel
def t46842 : CertTree := (.conflictDup 0 2 8 10)
theorem t46842_ok : checkTreeNode 11 72 9 [1,8,7,3,0,2,0,6,5,4] [] [] t46842 = true := by
  decide +kernel
def t46841 : CertTree := (.dual 30 [(1,p 0x1528e622394818a3162882),(2,p 0x1520e61e314814a3122082),(2,p 0x78e730d14a40e1882),(1,p 0x39ce14a50a1082)] [])
theorem t46841_ok : checkTreeNode 11 72 9 [1,0,7,3,0,2,0,6,5,4] [8] [] t46841 = true := by
  decide +kernel
def t46840 : CertTree := (.advance 8 10 t80501)
theorem t46840_ok : checkTreeNode 11 72 9 [1,7,0,3,0,2,0,6,5,4] [] [] t46840 = true := by
  dsimp only [t46840, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80501_ok]
  decide +kernel
def t46839 : CertTree := (.advance 8 10 t80500)
theorem t46839_ok : checkTreeNode 11 72 9 [1,0,7,3,0,2,6,0,5,4] [] [] t46839 = true := by
  dsimp only [t46839, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80500_ok]
  decide +kernel
def t46838 : CertTree := (.advance 8 10 t80499)
theorem t46838_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,8,5,4] [] [] t46838 = true := by
  dsimp only [t46838, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80499_ok]
  decide +kernel
def t46837 : CertTree := (.advance 8 10 t80498)
theorem t46837_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,8,0,5,4] [] [] t46837 = true := by
  dsimp only [t46837, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80498_ok]
  decide +kernel
def t46836 : CertTree := (.advance 8 10 t80497)
theorem t46836_ok : checkTreeNode 11 72 9 [1,6,0,3,8,2,0,0,5,4] [] [] t46836 = true := by
  dsimp only [t46836, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80497_ok]
  decide +kernel
def t46835 : CertTree := (.advance 8 10 t80496)
theorem t46835_ok : checkTreeNode 11 72 9 [1,6,8,3,0,2,0,0,5,4] [] [] t46835 = true := by
  dsimp only [t46835, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t80496_ok]
  decide +kernel
def t46834 : CertTree := (.dual 7 [(1,p 0x55320e61e39482c418820c2)] [])
theorem t46834_ok : checkTreeNode 11 72 9 [1,6,0,3,0,2,0,0,5,4] [8] [] t46834 = true := by
  decide +kernel
def t23624 : CertTree := (.conflictDup 6 8 8 10)
theorem t23624_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,7,3,6,4] [] [] t23624 = true := by
  decide +kernel
def t23623 : CertTree := (.conflictDup 4 6 7 9)
theorem t23623_ok : checkTreeNode 11 72 8 [1,0,0,5,7,2,0,3,6,4] [] [] t23623 = true := by
  decide +kernel
def t23622 : CertTree := (.branch false t47176 [(1,t47177),(4,t47178),(6,t47179)])
theorem t23622_ok : checkTreeNode 11 72 8 [1,0,7,5,0,2,0,3,6,4] [] [] t23622 = true := by
  dsimp only [t23622, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47176_ok,t47177_ok,t47178_ok,t47179_ok]
  decide +kernel
def t23621 : CertTree := (.advance 0 2 t47175)
theorem t23621_ok : checkTreeNode 11 72 8 [1,7,0,5,0,2,0,3,6,4] [] [] t23621 = true := by
  dsimp only [t23621, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47175_ok]
  decide +kernel
def t23620 : CertTree := (.dual 30 [(1,p 0x2a51cc4472906962882),(2,p 0x2a41cc3c62905922082),(2,p 0x1e39cc34529038e1882),(1,p 0x39ce14a50a1082)] [])
theorem t23620_ok : checkTreeNode 11 72 8 [1,0,0,5,0,2,0,3,6,4] [7] [] t23620 = true := by
  decide +kernel
def t23619 : CertTree := (.conflictDup 3 5 8 10)
theorem t23619_ok : checkTreeNode 11 72 8 [1,0,0,5,6,2,0,3,7,4] [] [] t23619 = true := by
  decide +kernel
def t23618 : CertTree := (.dual 30 [(1,p 0x15292814938a4986962882),(2,p 0xa94940a49c5922082),(2,p 0x54a4a038e1882),(1,p 0x29290a1082)] [])
theorem t23618_ok : checkTreeNode 11 72 8 [1,0,0,5,6,2,7,3,0,4] [] [] t23618 = true := by
  decide +kernel
def t23617 : CertTree := (.dual 10003 [(755,p 0x2a525054a39849ca20e41a3082),(188,p 0x2a4a501ce70a1082),(755,p 0x1525280a1082),(189,p 0x29290a1082)] [])
theorem t23617_ok : checkTreeNode 11 72 8 [1,0,7,5,6,2,0,3,0,4] [] [] t23617 = true := by
  decide +kernel
def t23616 : CertTree := (.conflictDup 0 2 4 6)
theorem t23616_ok : checkTreeNode 11 72 8 [1,7,0,5,6,2,0,3,0,4] [] [] t23616 = true := by
  decide +kernel
def t23615 : CertTree := (.dual 30 [(1,p 0xa94941528e61072873906962882),(2,p 0x54a4a0a9073073945922082),(2,p 0x2a52503c739838e1882),(1,p 0x52521ce70a1082)] [])
theorem t23615_ok : checkTreeNode 11 72 8 [1,0,0,5,6,2,0,3,0,4] [7] [] t23615 = true := by
  decide +kernel
def t23614 : CertTree := (.conflictDup 2 4 8 10)
theorem t23614_ok : checkTreeNode 11 72 8 [1,0,6,5,0,2,0,3,7,4] [] [] t23614 = true := by
  decide +kernel
def t23613 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29261e394818a3122082),(1,p 0xa1082)] [])
theorem t23613_ok : checkTreeNode 11 72 8 [1,0,6,5,0,2,7,3,0,4] [] [] t23613 = true := by
  decide +kernel
def t23612 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t23612_ok : checkTreeNode 11 72 8 [1,0,6,5,7,2,0,3,0,4] [] [] t23612 = true := by
  decide +kernel
def t23611 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23611_ok : checkTreeNode 11 72 8 [1,7,6,5,0,2,0,3,0,4] [] [] t23611 = true := by
  decide +kernel
def t23610 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23610_ok : checkTreeNode 11 72 8 [1,0,6,5,0,2,0,3,0,4] [7] [] t23610 = true := by
  decide +kernel
def t23609 : CertTree := (.branch false t47170 [(2,t47171),(4,t47172),(6,t47173),(8,t47174)])
theorem t23609_ok : checkTreeNode 11 72 8 [1,6,0,5,0,2,0,3,0,4] [] [] t23609 = true := by
  dsimp only [t23609, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47170_ok,t47171_ok,t47172_ok,t47173_ok,t47174_ok]
  decide +kernel
def t23608 : CertTree := (.conflictDup 6 8 8 10)
theorem t23608_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,7,3,6,4] [] [] t23608 = true := by
  decide +kernel
def t23607 : CertTree := (.conflictDup 4 6 7 9)
theorem t23607_ok : checkTreeNode 11 72 8 [1,0,5,0,7,2,0,3,6,4] [] [] t23607 = true := by
  decide +kernel
def t23606 : CertTree := (.branch false t47166 [(1,t47167),(4,t47168),(6,t47169)])
theorem t23606_ok : checkTreeNode 11 72 8 [1,0,5,7,0,2,0,3,6,4] [] [] t23606 = true := by
  dsimp only [t23606, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47166_ok,t47167_ok,t47168_ok,t47169_ok]
  decide +kernel
def t23605 : CertTree := (.conflictDup 0 3 7 10)
theorem t23605_ok : checkTreeNode 11 72 8 [1,7,5,0,0,2,0,3,6,4] [] [] t23605 = true := by
  decide +kernel
def t23604 : CertTree := (.dual 30 [(1,p 0x2a51cc44f1883162882),(2,p 0x2a41cc3cd1483122082),(2,p 0x78e730d14840e1882),(1,p 0xe738b10840a1082)] [])
theorem t23604_ok : checkTreeNode 11 72 8 [1,0,5,0,0,2,0,3,6,4] [7] [] t23604 = true := by
  decide +kernel
def t23603 : CertTree := (.advance 4 6 t47165)
theorem t23603_ok : checkTreeNode 11 72 8 [1,0,5,0,6,2,0,3,7,4] [] [] t23603 = true := by
  dsimp only [t23603, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47165_ok]
  decide +kernel
def t23602 : CertTree := (.dual 30 [(1,p 0x2a5250292714930f1883162882),(2,p 0x15292814938d1483122082),(2,p 0x2a525014840e1882),(1,p 0x525210840a1082)] [])
theorem t23602_ok : checkTreeNode 11 72 8 [1,0,5,0,6,2,7,3,0,4] [] [] t23602 = true := by
  decide +kernel
def t23601 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t23601_ok : checkTreeNode 11 72 8 [1,0,5,7,6,2,0,3,0,4] [] [] t23601 = true := by
  decide +kernel
def t23600 : CertTree := (.conflictDup 0 2 4 6)
theorem t23600_ok : checkTreeNode 11 72 8 [1,7,5,0,6,2,0,3,0,4] [] [] t23600 = true := by
  decide +kernel
def t23599 : CertTree := (.dual 30 [(1,p 0xa94941528e610728f1883162882),(2,p 0xa94941520e60e728d1483122082),(2,p 0x1529281e39cc14840e1882),(1,p 0xa4a439ce10840a1082)] [])
theorem t23599_ok : checkTreeNode 11 72 8 [1,0,5,0,6,2,0,3,0,4] [7] [] t23599 = true := by
  decide +kernel
def t23598 : CertTree := (.conflictDup 2 4 8 10)
theorem t23598_ok : checkTreeNode 11 72 8 [1,0,5,6,0,2,0,3,7,4] [] [] t23598 = true := by
  decide +kernel
def t23597 : CertTree := (.dual 8 [(1,p 0x54a4a0524e29261e394818a3122082),(1,p 0xa1082)] [])
theorem t23597_ok : checkTreeNode 11 72 8 [1,0,5,6,0,2,7,3,0,4] [] [] t23597 = true := by
  decide +kernel
def t23596 : CertTree := (.dual 9998 [(333,p 0x54a4a0a94730939441c820e31a3082),(1667,p 0xa9494111ce60e1882)] [])
theorem t23596_ok : checkTreeNode 11 72 8 [1,0,5,6,7,2,0,3,0,4] [] [] t23596 = true := by
  decide +kernel
def t23595 : CertTree := (.dual 4 [(1,p 0xa94941120e61a3148)] [])
theorem t23595_ok : checkTreeNode 11 72 8 [1,7,5,6,0,2,0,3,0,4] [] [] t23595 = true := by
  decide +kernel
def t23594 : CertTree := (.dual 30 [(1,p 0xa94941528e622394818a3162882),(2,p 0xa94941520e61e314814a3122082),(2,p 0x54a4a078e730d14a40e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t23594_ok : checkTreeNode 11 72 8 [1,0,5,6,0,2,0,3,0,4] [7] [] t23594 = true := by
  decide +kernel
def t23593 : CertTree := (.branch false t47160 [(3,t47161),(4,t47162),(6,t47163),(8,t47164)])
theorem t23593_ok : checkTreeNode 11 72 8 [1,6,5,0,0,2,0,3,0,4] [] [] t23593 = true := by
  dsimp only [t23593, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47160_ok,t47161_ok,t47162_ok,t47163_ok,t47164_ok]
  decide +kernel
def t23592 : CertTree := (.branch false t47155 [(2,t47156),(3,t47157),(4,t47158),(6,t47159)])
theorem t23592_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,0,3,7,4] [] [] t23592 = true := by
  dsimp only [t23592, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47155_ok,t47156_ok,t47157_ok,t47158_ok,t47159_ok]
  decide +kernel
def t23591 : CertTree := (.branch false t47150 [(2,t47151),(3,t47152),(4,t47153),(8,t47154)])
theorem t23591_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,7,3,0,4] [] [] t23591 = true := by
  dsimp only [t23591, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47150_ok,t47151_ok,t47152_ok,t47153_ok,t47154_ok]
  decide +kernel
def t23590 : CertTree := (.branch false t47145 [(2,t47146),(3,t47147),(6,t47148),(8,t47149)])
theorem t23590_ok : checkTreeNode 11 72 8 [1,5,0,0,7,2,0,3,0,4] [] [] t23590 = true := by
  dsimp only [t23590, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47145_ok,t47146_ok,t47147_ok,t47148_ok,t47149_ok]
  decide +kernel
def t23589 : CertTree := (.branch false t47140 [(2,t47141),(4,t47142),(6,t47143),(8,t47144)])
theorem t23589_ok : checkTreeNode 11 72 8 [1,5,0,7,0,2,0,3,0,4] [] [] t23589 = true := by
  dsimp only [t23589, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47140_ok,t47141_ok,t47142_ok,t47143_ok,t47144_ok]
  decide +kernel
def t23588 : CertTree := (.branch false t47135 [(3,t47136),(4,t47137),(6,t47138),(8,t47139)])
theorem t23588_ok : checkTreeNode 11 72 8 [1,5,7,0,0,2,0,3,0,4] [] [] t23588 = true := by
  dsimp only [t23588, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t47135_ok,t47136_ok,t47137_ok,t47138_ok,t47139_ok]
  decide +kernel
def t23587 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f34518828c2),(2,p 0x1529282a41cc3cd2c418820c2),(2,p 0x1529281e39cc34b1c318818c2),(1,p 0x52521ce7162108)] [])
theorem t23587_ok : checkTreeNode 11 72 8 [1,5,0,0,0,2,0,3,0,4] [7] [] t23587 = true := by
  decide +kernel
def t23398 : CertTree := (.conflictDup 5 7 8 10)
theorem t23398_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,7,6,5,4] [] [] t23398 = true := by
  decide +kernel
def t23397 : CertTree := (.conflictDup 4 6 8 10)
theorem t23397_ok : checkTreeNode 11 72 8 [1,0,0,3,7,2,0,6,5,4] [] [] t23397 = true := by
  decide +kernel
def t23396 : CertTree := (.branch false t46841 [(1,t46842),(4,t46843),(6,t46844)])
theorem t23396_ok : checkTreeNode 11 72 8 [1,0,7,3,0,2,0,6,5,4] [] [] t23396 = true := by
  dsimp only [t23396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46841_ok,t46842_ok,t46843_ok,t46844_ok]
  decide +kernel
def t23395 : CertTree := (.advance 0 2 t46840)
theorem t23395_ok : checkTreeNode 11 72 8 [1,7,0,3,0,2,0,6,5,4] [] [] t23395 = true := by
  dsimp only [t23395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46840_ok]
  decide +kernel
def t23394 : CertTree := (.dual 10004 [(78,p 0x2a51cc4c929069a2882),(310,p 0x2a49cc3c62905922082),(620,p 0x2a49cc3462905922082),(310,p 0x2a41cc3462905922082),(232,p 0x39ce34629048a1082),(698,p 0xb14a40a1082)] [])
theorem t23394_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,0,6,5,4] [7] [] t23394 = true := by
  decide +kernel
def t23393 : CertTree := (.dual 20 [(1,p 0x4482905922082),(1,p 0x3c62905922082),(1,p 0x3c62904922082),(1,p 0xa1082)] [])
theorem t23393_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,6,7,5,4] [] [] t23393 = true := by
  decide +kernel
def t23392 : CertTree := (.conflictDup 4 6 8 10)
theorem t23392_ok : checkTreeNode 11 72 8 [1,0,0,3,7,2,6,0,5,4] [] [] t23392 = true := by
  decide +kernel
def t23391 : CertTree := (.advance 5 7 t46839)
theorem t23391_ok : checkTreeNode 11 72 8 [1,0,7,3,0,2,6,0,5,4] [] [] t23391 = true := by
  dsimp only [t23391, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46839_ok]
  decide +kernel
def t23390 : CertTree := (.conflictDup 0 2 5 7)
theorem t23390_ok : checkTreeNode 11 72 8 [1,7,0,3,0,2,6,0,5,4] [] [] t23390 = true := by
  decide +kernel
def t23389 : CertTree := (.dual 9999 [(667,p 0x54a41c4a0c3c72905962082),(666,p 0x54a41c420c3c72905922082),(1334,p 0x1084)] [])
theorem t23389_ok : checkTreeNode 11 72 8 [1,0,0,3,0,2,6,0,5,4] [7] [] t23389 = true := by
  decide +kernel
def t23388 : CertTree := (.branch false t46834 [(2,t46835),(4,t46836),(6,t46837),(7,t46838)])
theorem t23388_ok : checkTreeNode 11 72 8 [1,6,0,3,0,2,0,0,5,4] [] [] t23388 = true := by
  dsimp only [t23388, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t46834_ok,t46835_ok,t46836_ok,t46837_ok,t46838_ok]
  decide +kernel
def t9230 : CertTree := (.branch false t23620 [(1,t23621),(2,t23622),(4,t23623),(6,t23624)])
theorem t9230_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,3,6,4] [] [] t9230 = true := by
  dsimp only [t9230, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23620_ok,t23621_ok,t23622_ok,t23623_ok,t23624_ok]
  decide +kernel
def t9229 : CertTree := (.dual 10002 [(588,p 0xa94940a49c524c4482905922082),(588,p 0x54a4a0524e3c62905922082),(295,p 0x54a4a0524e3462904922082),(588,p 0xa1082)] [])
theorem t9229_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,6,3,0,4] [] [] t9229 = true := by
  decide +kernel
def t9228 : CertTree := (.branch false t23615 [(1,t23616),(2,t23617),(6,t23618),(8,t23619)])
theorem t9228_ok : checkTreeNode 11 72 7 [1,0,0,5,6,2,0,3,0,4] [] [] t9228 = true := by
  dsimp only [t9228, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23615_ok,t23616_ok,t23617_ok,t23618_ok,t23619_ok]
  decide +kernel
def t9227 : CertTree := (.branch false t23610 [(1,t23611),(4,t23612),(6,t23613),(8,t23614)])
theorem t9227_ok : checkTreeNode 11 72 7 [1,0,6,5,0,2,0,3,0,4] [] [] t9227 = true := by
  dsimp only [t9227, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23610_ok,t23611_ok,t23612_ok,t23613_ok,t23614_ok]
  decide +kernel
def t9226 : CertTree := (.advance 0 2 t23609)
theorem t9226_ok : checkTreeNode 11 72 7 [1,6,0,5,0,2,0,3,0,4] [] [] t9226 = true := by
  dsimp only [t9226, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23609_ok]
  decide +kernel
def t9225 : CertTree := (.dual 30 [(1,p 0x1529282a51cc4472906962882),(2,p 0x1529282a41cc3c62905922082),(2,p 0x1529281e39cc34529038e1882),(1,p 0xa4a439ce14a50a1082)] [])
theorem t9225_ok : checkTreeNode 11 72 7 [1,0,0,5,0,2,0,3,0,4] [6] [] t9225 = true := by
  decide +kernel
def t9224 : CertTree := (.branch false t23604 [(1,t23605),(3,t23606),(4,t23607),(6,t23608)])
theorem t9224_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,3,6,4] [] [] t9224 = true := by
  dsimp only [t9224, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23604_ok,t23605_ok,t23606_ok,t23607_ok,t23608_ok]
  decide +kernel
def t9223 : CertTree := (.dual 10 [(1,p 0xa94940a49c4a4c44d1883122082),(1,p 0x2a4a5034910830e1882)] [])
theorem t9223_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,6,3,0,4] [] [] t9223 = true := by
  decide +kernel
def t9222 : CertTree := (.branch false t23599 [(1,t23600),(3,t23601),(6,t23602),(8,t23603)])
theorem t9222_ok : checkTreeNode 11 72 7 [1,0,5,0,6,2,0,3,0,4] [] [] t9222 = true := by
  dsimp only [t9222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23599_ok,t23600_ok,t23601_ok,t23602_ok,t23603_ok]
  decide +kernel
def t9221 : CertTree := (.branch false t23594 [(1,t23595),(4,t23596),(6,t23597),(8,t23598)])
theorem t9221_ok : checkTreeNode 11 72 7 [1,0,5,6,0,2,0,3,0,4] [] [] t9221 = true := by
  dsimp only [t9221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23594_ok,t23595_ok,t23596_ok,t23597_ok,t23598_ok]
  decide +kernel
def t9220 : CertTree := (.advance 0 2 t23593)
theorem t9220_ok : checkTreeNode 11 72 7 [1,6,5,0,0,2,0,3,0,4] [] [] t9220 = true := by
  dsimp only [t9220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23593_ok]
  decide +kernel
def t9219 : CertTree := (.dual 30 [(1,p 0x1529282a51cc44f1883162882),(2,p 0x1529282a41cc3cd1483122082),(2,p 0x54a4a078e730d14840e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t9219_ok : checkTreeNode 11 72 7 [1,0,5,0,0,2,0,3,0,4] [6] [] t9219 = true := by
  decide +kernel
def t9218 : CertTree := (.branch false t23587 [(2,t23588),(3,t23589),(4,t23590),(6,t23591),(8,t23592)])
theorem t9218_ok : checkTreeNode 11 72 7 [1,5,0,0,0,2,0,3,0,4] [] [] t9218 = true := by
  dsimp only [t9218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23587_ok,t23588_ok,t23589_ok,t23590_ok,t23591_ok,t23592_ok]
  decide +kernel
def t9107 : CertTree := (.branch false t23394 [(1,t23395),(2,t23396),(4,t23397),(6,t23398)])
theorem t9107_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,6,5,4] [] [] t9107 = true := by
  dsimp only [t9107, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23394_ok,t23395_ok,t23396_ok,t23397_ok,t23398_ok]
  decide +kernel
def t9106 : CertTree := (.branch false t23389 [(1,t23390),(2,t23391),(4,t23392),(7,t23393)])
theorem t9106_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,6,0,5,4] [] [] t9106 = true := by
  dsimp only [t9106, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23389_ok,t23390_ok,t23391_ok,t23392_ok,t23393_ok]
  decide +kernel
def t9105 : CertTree := (.conflictDup 3 5 8 10)
theorem t9105_ok : checkTreeNode 11 72 7 [1,0,0,3,6,2,0,0,5,4] [] [] t9105 = true := by
  decide +kernel
def t9104 : CertTree := (.conflictDup 2 4 8 10)
theorem t9104_ok : checkTreeNode 11 72 7 [1,0,6,3,0,2,0,0,5,4] [] [] t9104 = true := by
  decide +kernel
def t9103 : CertTree := (.advance 0 2 t23388)
theorem t9103_ok : checkTreeNode 11 72 7 [1,6,0,3,0,2,0,0,5,4] [] [] t9103 = true := by
  dsimp only [t9103, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t23388_ok]
  decide +kernel
def t9102 : CertTree := (.dual 10001 [(159,p 0xaaa49cc3c72906962882),(1111,p 0xaaa41cc3c62905922082),(317,p 0x2a39ce34629048a1082),(476,p 0x39ce14a50a1082)] [])
theorem t9102_ok : checkTreeNode 11 72 7 [1,0,0,3,0,2,0,0,5,4] [6] [] t9102 = true := by
  decide +kernel
def t2809 : CertTree := (.branch false t9225 [(1,t9226),(2,t9227),(4,t9228),(6,t9229),(8,t9230)])
theorem t2809_ok : checkTreeNode 11 72 6 [1,0,0,5,0,2,0,3,0,4] [] [] t2809 = true := by
  dsimp only [t2809, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9225_ok,t9226_ok,t9227_ok,t9228_ok,t9229_ok,t9230_ok]
  decide +kernel
def t2808 : CertTree := (.branch false t9219 [(1,t9220),(3,t9221),(4,t9222),(6,t9223),(8,t9224)])
theorem t2808_ok : checkTreeNode 11 72 6 [1,0,5,0,0,2,0,3,0,4] [] [] t2808 = true := by
  dsimp only [t2808, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9219_ok,t9220_ok,t9221_ok,t9222_ok,t9223_ok,t9224_ok]
  decide +kernel
def t2807 : CertTree := (.advance 0 2 t9218)
theorem t2807_ok : checkTreeNode 11 72 6 [1,5,0,0,0,2,0,3,0,4] [] [] t2807 = true := by
  dsimp only [t2807, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9218_ok]
  decide +kernel
def t2806 : CertTree := (.dual 30 [(1,p 0x2a525054a39889e6962882),(2,p 0x2a525054839879a5922082),(2,p 0x2a52503c739869638e1882),(1,p 0x29290e738b10840a1082)] [])
theorem t2806_ok : checkTreeNode 11 72 6 [1,0,0,0,0,2,0,3,0,4] [5] [] t2806 = true := by
  decide +kernel
def t2769 : CertTree := (.branch false t9102 [(1,t9103),(2,t9104),(4,t9105),(6,t9106),(7,t9107)])
theorem t2769_ok : checkTreeNode 11 72 6 [1,0,0,3,0,2,0,0,5,4] [] [] t2769 = true := by
  dsimp only [t2769, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9102_ok,t9103_ok,t9104_ok,t9105_ok,t9106_ok,t9107_ok]
  decide +kernel
end Pure11L72
