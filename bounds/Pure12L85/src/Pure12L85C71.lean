import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t189579 : CertTree := (.conflictDup 5 8 8 11)
theorem t189579_ok : checkTreeNode 12 85 14 [1,6,10,0,3,8,12,2,13,4,5] [] [] t189579 = true := by
  decide +kernel
def t189578 : CertTree := (.conflictDup 2 4 4 7)
theorem t189578_ok : checkTreeNode 12 85 14 [1,6,10,13,3,8,12,2,0,4,5] [] [] t189578 = true := by
  decide +kernel
def t189577 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t189577_ok : checkTreeNode 12 85 14 [1,6,10,0,3,8,12,2,0,4,5] [13] [] t189577 = true := by
  decide +kernel
def t163203 : CertTree := (.conflictDup 3 6 8 11)
theorem t163203_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,0,2,12,4,5] [] [] t163203 = true := by
  decide +kernel
def t163202 : CertTree := (.dual 11 [(1,p 0xb96940b49c524c34518828c2)] [])
theorem t163202_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,12,2,0,4,5] [] [] t163202 = true := by
  decide +kernel
def t163201 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t163201_ok : checkTreeNode 12 85 13 [1,6,12,10,3,8,0,2,0,4,5] [] [] t163201 = true := by
  decide +kernel
def t163200 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839439c834518828c2),(1,p 0x2e5a504c839839ca2c418820c2),(2,p 0x2e5a5044839839ca24418820c2),(3,p 0x2d292239cc1c318818c2),(1,p 0x39ce)] [])
theorem t163200_ok : checkTreeNode 12 85 13 [1,6,0,10,3,8,0,2,0,4,5] [12] [] t163200 = true := by
  decide +kernel
def t163199 : CertTree := (.conflictDup 1 3 8 10)
theorem t163199_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,0,2,12,4,5] [] [] t163199 = true := by
  decide +kernel
def t163198 : CertTree := (.branch false t189577 [(3,t189578),(8,t189579)])
theorem t163198_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,12,2,0,4,5] [] [] t163198 = true := by
  dsimp only [t163198, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t189577_ok,t189578_ok,t189579_ok]
  decide +kernel
def t163197 : CertTree := (.dual 8 [(1,p 0x5cb4a0990730839439c8)] [])
theorem t163197_ok : checkTreeNode 12 85 13 [1,6,10,12,3,8,0,2,0,4,5] [] [] t163197 = true := by
  decide +kernel
def t163196 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t163196_ok : checkTreeNode 12 85 13 [1,6,10,0,3,8,0,2,0,4,5] [12] [] t163196 = true := by
  decide +kernel
def t125275 : CertTree := (.branch false t163200 [(2,t163201),(6,t163202),(8,t163203)])
theorem t125275_ok : checkTreeNode 12 85 12 [1,6,0,10,3,8,0,2,0,4,5] [] [] t125275 = true := by
  dsimp only [t125275, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163200_ok,t163201_ok,t163202_ok,t163203_ok]
  decide +kernel
def t125274 : CertTree := (.branch false t163196 [(3,t163197),(6,t163198),(8,t163199)])
theorem t125274_ok : checkTreeNode 12 85 12 [1,6,10,0,3,8,0,2,0,4,5] [] [] t125274 = true := by
  dsimp only [t125274, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t163196_ok,t163197_ok,t163198_ok,t163199_ok]
  decide +kernel
def t125273 : CertTree := (.conflictDup 0 3 8 10)
theorem t125273_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,0,2,11,4,5] [] [] t125273 = true := by
  decide +kernel
def t125272 : CertTree := (.conflictDup 4 6 6 8)
theorem t125272_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,11,2,0,4,5] [] [] t125272 = true := by
  decide +kernel
def t125271 : CertTree := (.conflictDup 1 3 3 5)
theorem t125271_ok : checkTreeNode 12 85 12 [1,6,8,11,3,10,0,2,0,4,5] [] [] t125271 = true := by
  decide +kernel
def t125270 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t125270_ok : checkTreeNode 12 85 12 [1,6,8,0,3,10,0,2,0,4,5] [11] [] t125270 = true := by
  decide +kernel
def t88444 : CertTree := (.dual 3 [(1,p 0x88e730b1c318818c2)] [])
theorem t88444_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,0,2,10,4,5] [] [] t88444 = true := by
  decide +kernel
def t88443 : CertTree := (.dual 9997 [(833,p 0x5cb4a05a4e292612929134518828c2),(1667,p 0x18c6)] [])
theorem t88443_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,10,2,0,4,5] [] [] t88443 = true := by
  decide +kernel
def t88442 : CertTree := (.advance 4 6 t125275)
theorem t88442_ok : checkTreeNode 12 85 11 [1,6,0,10,3,8,0,2,0,4,5] [] [] t88442 = true := by
  dsimp only [t88442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125275_ok]
  decide +kernel
def t88441 : CertTree := (.advance 4 6 t125274)
theorem t88441_ok : checkTreeNode 12 85 11 [1,6,10,0,3,8,0,2,0,4,5] [] [] t88441 = true := by
  dsimp only [t88441, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125274_ok]
  decide +kernel
def t88440 : CertTree := (.dual 48 [(2,p 0xb96941724e610728f34518828c2),(1,p 0xb96941320e60e728d2c418820c2),(2,p 0xb96941120e60e728d24418820c2),(3,p 0xb4a488e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t88440_ok : checkTreeNode 12 85 11 [1,6,0,0,3,8,0,2,0,4,5] [10] [] t88440 = true := by
  decide +kernel
def t88439 : CertTree := (.conflictDup 1 3 8 10)
theorem t88439_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,0,2,10,4,5] [] [] t88439 = true := by
  decide +kernel
def t88438 : CertTree := (.dual 5000 [(484,p 0x5cb4a0524e44831468a41852082902),(161,p 0x172d2812939120c5162906)] [])
theorem t88438_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,10,2,0,4,5] [] [] t88438 = true := by
  decide +kernel
def t88437 : CertTree := (.branch false t125270 [(3,t125271),(6,t125272),(8,t125273)])
theorem t88437_ok : checkTreeNode 12 85 11 [1,6,8,0,3,10,0,2,0,4,5] [] [] t88437 = true := by
  dsimp only [t88437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t125270_ok,t125271_ok,t125272_ok,t125273_ok]
  decide +kernel
def t88436 : CertTree := (.dual 6 [(1,p 0xb9694114473143188)] [])
theorem t88436_ok : checkTreeNode 12 85 11 [1,6,8,10,3,0,0,2,0,4,5] [] [] t88436 = true := by
  decide +kernel
def t88435 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t88435_ok : checkTreeNode 12 85 11 [1,6,8,0,3,0,0,2,0,4,5] [10] [] t88435 = true := by
  decide +kernel
def t52526 : CertTree := (.branch false t88440 [(2,t88441),(3,t88442),(6,t88443),(8,t88444)])
theorem t52526_ok : checkTreeNode 12 85 10 [1,6,0,0,3,8,0,2,0,4,5] [] [] t52526 = true := by
  dsimp only [t52526, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88440_ok,t88441_ok,t88442_ok,t88443_ok,t88444_ok]
  decide +kernel
def t52525 : CertTree := (.branch false t88435 [(3,t88436),(5,t88437),(6,t88438),(8,t88439)])
theorem t52525_ok : checkTreeNode 12 85 10 [1,6,8,0,3,0,0,2,0,4,5] [] [] t52525 = true := by
  dsimp only [t52525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t88435_ok,t88436_ok,t88437_ok,t88438_ok,t88439_ok]
  decide +kernel
def t27706 : CertTree := (.dual 48 [(2,p 0x2e990628f34518828c2),(1,p 0x2688e628d2c418820c2),(2,p 0x2288e628d24418820c2),(3,p 0x2278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27706_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,0,2,8,4,5] [] [] t27706 = true := by
  decide +kernel
def t27705 : CertTree := (.dual 20 [(1,p 0xb96940b49c99062912c518828c2),(1,p 0xb96940b49c990628d2c518828c2),(2,p 0x631818c6)] [])
theorem t27705_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,8,2,0,4,5] [] [] t27705 = true := by
  decide +kernel
def t27704 : CertTree := (.advance 9 11 t52526)
theorem t27704_ok : checkTreeNode 12 85 9 [1,6,0,0,3,8,0,2,0,4,5] [] [] t27704 = true := by
  dsimp only [t27704, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52526_ok]
  decide +kernel
def t27703 : CertTree := (.dual 10001 [(667,p 0xb9694174c8314398834518828c2),(333,p 0xb969415448314318834518828c2),(333,p 0x1325281a318a)] [])
theorem t27703_ok : checkTreeNode 12 85 9 [1,6,0,8,3,0,0,2,0,4,5] [] [] t27703 = true := by
  decide +kernel
def t27702 : CertTree := (.advance 9 11 t52525)
theorem t27702_ok : checkTreeNode 12 85 9 [1,6,8,0,3,0,0,2,0,4,5] [] [] t27702 = true := by
  dsimp only [t27702, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t52525_ok]
  decide +kernel
def t27701 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t27701_ok : checkTreeNode 12 85 9 [1,6,0,0,3,0,0,2,0,4,5] [8] [] t27701 = true := by
  decide +kernel
def t13951 : CertTree := (.branch false t27701 [(2,t27702),(3,t27703),(5,t27704),(6,t27705),(8,t27706)])
theorem t13951_ok : checkTreeNode 12 85 8 [1,6,0,0,3,0,0,2,0,4,5] [] [] t13951 = true := by
  dsimp only [t13951, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t27701_ok,t27702_ok,t27703_ok,t27704_ok,t27705_ok,t27706_ok]
  decide +kernel
def t6343 : CertTree := (.dual 48 [(2,p 0x5d320c51e6962882),(1,p 0x4d11cc51a5922082),(2,p 0x4511cc51a4922082),(3,p 0x44f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6343_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,2,6,4,5] [] [] t6343 = true := by
  decide +kernel
def t6342 : CertTree := (.dual 10002 [(57,p 0x172d281693972cc52289e3882),(125,p 0x172d281693972cc5227962882),(727,p 0x172d2816939320c51e5962882),(80,p 0x18c61238a1082),(1091,p 0x38a1082),(79,p 0xa1082)] [])
theorem t6342_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,6,2,0,4,5] [] [] t6342 = true := by
  decide +kernel
def t6341 : CertTree := (.conflictDup 4 6 9 11)
theorem t6341_ok : checkTreeNode 12 85 7 [1,0,0,0,3,6,0,2,0,4,5] [] [] t6341 = true := by
  decide +kernel
def t6340 : CertTree := (.conflictDup 3 5 9 11)
theorem t6340_ok : checkTreeNode 12 85 7 [1,0,0,6,3,0,0,2,0,4,5] [] [] t6340 = true := by
  decide +kernel
def t6339 : CertTree := (.dual 10001 [(789,p 0x172d282a890628d1883162882),(527,p 0x172d2826890628b14830e1882),(526,p 0x18c60a1082)] [])
theorem t6339_ok : checkTreeNode 12 85 7 [1,0,6,0,3,0,0,2,0,4,5] [] [] t6339 = true := by
  decide +kernel
def t6338 : CertTree := (.advance 0 2 t13951)
theorem t6338_ok : checkTreeNode 12 85 7 [1,6,0,0,3,0,0,2,0,4,5] [] [] t6338 = true := by
  dsimp only [t6338, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t13951_ok]
  decide +kernel
def t6337 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t6337_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,0,2,0,4,5] [6] [] t6337 = true := by
  decide +kernel
def t2365 : CertTree := (.branch false t6337 [(1,t6338),(2,t6339),(3,t6340),(5,t6341),(6,t6342),(8,t6343)])
theorem t2365_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,2,0,4,5] [] [] t2365 = true := by
  dsimp only [t2365, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t6337_ok,t6338_ok,t6339_ok,t6340_ok,t6341_ok,t6342_ok,t6343_ok]
  decide +kernel
def t2364 : CertTree := (.dual 48 [(2,p 0xb96b50b5a45ad05d320c51e6962882),(1,p 0xb96b50b5a45ad04d11cc51a5922082),(2,p 0xb96b50b5a45ad04511cc51a4922082),(3,p 0x5cb5a85ad244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2364_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,2,5,4,0] [] [] t2364 = true := by
  decide +kernel
def t2363 : CertTree := (.dual 9999 [(165,p 0xb96b5172d2816939520c5226962882),(331,p 0xb96b5172d2816939120c51e5962882),(578,p 0xb96b5172d2816939120c51a5922082),(83,p 0x2e5ad41cc61238e1082),(579,p 0x2e5ad418c61238a1082),(578,p 0xb96b50631838a1082)] [])
theorem t2363_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,5,2,0,4,0] [] [] t2363 = true := by
  decide +kernel
def t2362 : CertTree := (.dual 8 [(1,p 0xb96b5172d282649cc20e51a6922082),(2,p 0xb5ac1084)] [])
theorem t2362_ok : checkTreeNode 12 85 6 [1,0,0,0,3,5,0,2,0,4,0] [] [] t2362 = true := by
  decide +kernel
def t2361 : CertTree := (.dual 10002 [(531,p 0xb96b5172d282e99062873106962882),(439,p 0xb96b5172d282688e62873106962882),(151,p 0xb96b51729281e68c628631048a1082),(19,p 0x2e5ad45c94a079a318a18c40a1082),(15,p 0x2e5ad45494a079a318a18c40a1082),(19,p 0xb96b50a4a479a318a18c40a1082),(351,p 0x172d6a14948f18c60a1082),(215,p 0xb96b50f18c60a1082),(317,p 0x2e5ad41ce70a1082),(34,p 0x172d6a0a1082)] [])
theorem t2361_ok : checkTreeNode 12 85 6 [1,0,0,5,3,0,0,2,0,4,0] [] [] t2361 = true := by
  decide +kernel
def t2360 : CertTree := (.dual 10000 [(1146,p 0xb96b5172d2826890628d1483122082),(104,p 0xb96b5172d2826890628b1483122082),(208,p 0xb96b5172d282288e628b1483122082),(105,p 0x172d6a22318c10840e1882),(208,p 0x2e5ad418c60e1882)] [])
theorem t2360_ok : checkTreeNode 12 85 6 [1,0,5,0,3,0,0,2,0,4,0] [] [] t2360 = true := by
  decide +kernel
def t2359 : CertTree := (.dual 9 [(1,p 0xb96b5172d282a990628d2c518828c2),(1,p 0xb5ac318c),(1,p 0x5ad6)] [])
theorem t2359_ok : checkTreeNode 12 85 6 [1,5,0,0,3,0,0,2,0,4,0] [] [] t2359 = true := by
  decide +kernel
def t2358 : CertTree := (.dual 48 [(2,p 0x172d6a2e5a505d320c51e6962882),(1,p 0x172d6a2e5a504d11cc51a5922082),(2,p 0x172d6a2e5a504511cc51a4922082),(3,p 0x5cb5a85a5244f18c51638e1882),(1,p 0x172d6a1e318c10840a1082),(15,p 0x5ad6)] [])
theorem t2358_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,0,2,0,4,0] [5] [] t2358 = true := by
  decide +kernel
def t708 : CertTree := (.branch false t2358 [(1,t2359),(2,t2360),(3,t2361),(5,t2362),(6,t2363),(8,t2364),(10,t2365)])
theorem t708_ok : checkTreeNode 12 85 5 [1,0,0,0,3,0,0,2,0,4,0] [] [] t708 = true := by
  dsimp only [t708, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t2358_ok,t2359_ok,t2360_ok,t2361_ok,t2362_ok,t2363_ok,t2364_ok,t2365_ok]
  decide +kernel
end Pure12L85
