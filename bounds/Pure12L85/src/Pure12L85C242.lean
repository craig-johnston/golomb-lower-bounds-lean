import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t203357 : CertTree := (.conflictDup 2 5 7 10)
theorem t203357_ok : checkTreeNode 12 85 15 [1,10,8,12,3,0,5,14,7,2,4] [] [] t203357 = true := by
  decide +kernel
def t203356 : CertTree := (.conflictDup 0 3 5 7)
theorem t203356_ok : checkTreeNode 12 85 15 [1,10,8,12,3,14,5,0,7,2,4] [] [] t203356 = true := by
  decide +kernel
def t203355 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203355_ok : checkTreeNode 12 85 15 [1,10,8,12,3,0,5,0,7,2,4] [14] [] t203355 = true := by
  decide +kernel
def t203354 : CertTree := (.conflictDup 0 3 8 11)
theorem t203354_ok : checkTreeNode 12 85 15 [1,8,11,0,3,10,5,7,14,2,4] [] [] t203354 = true := by
  decide +kernel
def t203353 : CertTree := (.conflictDup 2 4 4 8)
theorem t203353_ok : checkTreeNode 12 85 15 [1,8,11,14,3,10,5,7,0,2,4] [] [] t203353 = true := by
  decide +kernel
def t203352 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t203352_ok : checkTreeNode 12 85 15 [1,8,11,0,3,10,5,7,0,2,4] [14] [] t203352 = true := by
  decide +kernel
def t203351 : CertTree := (.conflictDup 3 6 7 11)
theorem t203351_ok : checkTreeNode 12 85 15 [1,7,0,10,3,14,5,12,9,2,4] [] [] t203351 = true := by
  decide +kernel
def t203350 : CertTree := (.conflictDup 2 5 7 11)
theorem t203350_ok : checkTreeNode 12 85 15 [1,7,14,10,3,0,5,12,9,2,4] [] [] t203350 = true := by
  decide +kernel
def t203349 : CertTree := (.dual 48 [(2,p 0x4c8314398834518828c2),(1,p 0x44731431882c418820c2),(2,p 0x447314318824418820c2),(3,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t203349_ok : checkTreeNode 12 85 15 [1,7,0,10,3,0,5,12,9,2,4] [14] [] t203349 = true := by
  decide +kernel
def t203348 : CertTree := (.conflictDup 1 4 7 11)
theorem t203348_ok : checkTreeNode 12 85 15 [1,7,12,10,3,0,5,14,9,2,4] [] [] t203348 = true := by
  decide +kernel
def t203347 : CertTree := (.conflictDup 1 3 5 7)
theorem t203347_ok : checkTreeNode 12 85 15 [1,7,12,10,3,14,5,0,9,2,4] [] [] t203347 = true := by
  decide +kernel
def t203346 : CertTree := (.dual 48 [(2,p 0x5cb41c99062873103186),(1,p 0x2e4a0e4473143188),(2,p 0x2e420e4473143188),(3,p 0x1121071e318a),(1,p 0x8420318c)] [])
theorem t203346_ok : checkTreeNode 12 85 15 [1,7,12,10,3,0,5,0,9,2,4] [14] [] t203346 = true := by
  decide +kernel
def t203345 : CertTree := (.conflictDup 6 8 8 10)
theorem t203345_ok : checkTreeNode 12 85 15 [1,7,0,9,3,10,5,11,14,2,4] [] [] t203345 = true := by
  decide +kernel
def t203344 : CertTree := (.conflictDup 2 5 5 8)
theorem t203344_ok : checkTreeNode 12 85 15 [1,7,14,9,3,10,5,11,0,2,4] [] [] t203344 = true := by
  decide +kernel
def t203343 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t203343_ok : checkTreeNode 12 85 15 [1,7,0,9,3,10,5,11,0,2,4] [14] [] t203343 = true := by
  decide +kernel
def t190635 : CertTree := (.branch false t203355 [(5,t203356),(7,t203357)])
theorem t190635_ok : checkTreeNode 12 85 14 [1,10,8,12,3,0,5,0,7,2,4] [] [] t190635 = true := by
  dsimp only [t190635, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203355_ok,t203356_ok,t203357_ok]
  decide +kernel
def t190634 : CertTree := (.conflictDup 4 7 8 11)
theorem t190634_ok : checkTreeNode 12 85 14 [1,9,8,0,3,11,5,7,13,2,4] [] [] t190634 = true := by
  decide +kernel
def t190633 : CertTree := (.conflictDup 3 5 5 7)
theorem t190633_ok : checkTreeNode 12 85 14 [1,9,8,13,3,11,5,7,0,2,4] [] [] t190633 = true := by
  decide +kernel
def t190632 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t190632_ok : checkTreeNode 12 85 14 [1,9,8,0,3,11,5,7,0,2,4] [13] [] t190632 = true := by
  decide +kernel
def t190631 : CertTree := (.branch false t203352 [(3,t203353),(8,t203354)])
theorem t190631_ok : checkTreeNode 12 85 14 [1,8,11,0,3,10,5,7,0,2,4] [] [] t190631 = true := by
  dsimp only [t190631, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203352_ok,t203353_ok,t203354_ok]
  decide +kernel
def t190630 : CertTree := (.branch false t203349 [(2,t203350),(5,t203351)])
theorem t190630_ok : checkTreeNode 12 85 14 [1,7,0,10,3,0,5,12,9,2,4] [] [] t190630 = true := by
  dsimp only [t190630, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203349_ok,t203350_ok,t203351_ok]
  decide +kernel
def t190629 : CertTree := (.branch false t203346 [(5,t203347),(7,t203348)])
theorem t190629_ok : checkTreeNode 12 85 14 [1,7,12,10,3,0,5,0,9,2,4] [] [] t190629 = true := by
  dsimp only [t190629, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203346_ok,t203347_ok,t203348_ok]
  decide +kernel
def t190628 : CertTree := (.conflictDup 4 7 8 11)
theorem t190628_ok : checkTreeNode 12 85 14 [1,7,0,9,3,11,5,10,13,2,4] [] [] t190628 = true := by
  decide +kernel
def t190627 : CertTree := (.conflictDup 1 4 4 8)
theorem t190627_ok : checkTreeNode 12 85 14 [1,7,13,9,3,11,5,10,0,2,4] [] [] t190627 = true := by
  decide +kernel
def t190626 : CertTree := (.dual 48 [(2,p 0xb96940b49c4a4c34518828c2),(1,p 0x5cb4a04a4e2c418820c2),(2,p 0x2e5a5024418820c2),(3,p 0x5a521c318818c2)] [])
theorem t190626_ok : checkTreeNode 12 85 14 [1,7,0,9,3,11,5,10,0,2,4] [13] [] t190626 = true := by
  decide +kernel
def t190625 : CertTree := (.branch false t203343 [(2,t203344),(8,t203345)])
theorem t190625_ok : checkTreeNode 12 85 14 [1,7,0,9,3,10,5,11,0,2,4] [] [] t190625 = true := by
  dsimp only [t190625, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t203343_ok,t203344_ok,t203345_ok]
  decide +kernel
def t165431 : CertTree := (.conflictDup 0 3 7 9)
theorem t165431_ok : checkTreeNode 12 85 13 [1,10,8,0,3,0,5,12,7,2,4] [] [] t165431 = true := by
  decide +kernel
def t165430 : CertTree := (.dual 2 [(1,p 0x44841c2908)] [])
theorem t165430_ok : checkTreeNode 12 85 13 [1,10,8,0,3,12,5,0,7,2,4] [] [] t165430 = true := by
  decide +kernel
def t165429 : CertTree := (.advance 8 11 t190635)
theorem t165429_ok : checkTreeNode 12 85 13 [1,10,8,12,3,0,5,0,7,2,4] [] [] t165429 = true := by
  dsimp only [t165429, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190635_ok]
  decide +kernel
def t165428 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t165428_ok : checkTreeNode 12 85 13 [1,10,8,0,3,0,5,0,7,2,4] [12] [] t165428 = true := by
  decide +kernel
def t165427 : CertTree := (.branch false t190632 [(3,t190633),(8,t190634)])
theorem t165427_ok : checkTreeNode 12 85 13 [1,9,8,0,3,11,5,7,0,2,4] [] [] t165427 = true := by
  dsimp only [t165427, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190632_ok,t190633_ok,t190634_ok]
  decide +kernel
def t165426 : CertTree := (.advance 4 6 t190631)
theorem t165426_ok : checkTreeNode 12 85 13 [1,8,11,0,3,10,5,7,0,2,4] [] [] t165426 = true := by
  dsimp only [t165426, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190631_ok]
  decide +kernel
def t165425 : CertTree := (.conflictDup 6 8 8 11)
theorem t165425_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,5,12,11,2,4] [] [] t165425 = true := by
  decide +kernel
def t165424 : CertTree := (.conflictDup 5 7 8 11)
theorem t165424_ok : checkTreeNode 12 85 13 [1,8,0,7,3,12,5,0,11,2,4] [] [] t165424 = true := by
  decide +kernel
def t165423 : CertTree := (.dual 8 [(1,p 0x5ca41c88e62873103186)] [])
theorem t165423_ok : checkTreeNode 12 85 13 [1,8,12,7,3,0,5,0,11,2,4] [] [] t165423 = true := by
  decide +kernel
def t165422 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165422_ok : checkTreeNode 12 85 13 [1,8,0,7,3,0,5,0,11,2,4] [12] [] t165422 = true := by
  decide +kernel
def t165421 : CertTree := (.conflictDup 4 6 8 10)
theorem t165421_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,5,0,12,2,4] [] [] t165421 = true := by
  decide +kernel
def t165420 : CertTree := (.dual 10 [(1,p 0xb96940b49c4a4c34518828c2)] [])
theorem t165420_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,5,12,0,2,4] [] [] t165420 = true := by
  decide +kernel
def t165419 : CertTree := (.conflictDup 2 4 4 7)
theorem t165419_ok : checkTreeNode 12 85 13 [1,8,12,7,3,11,5,0,0,2,4] [] [] t165419 = true := by
  decide +kernel
def t165418 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t165418_ok : checkTreeNode 12 85 13 [1,8,0,7,3,11,5,0,0,2,4] [12] [] t165418 = true := by
  decide +kernel
def t165417 : CertTree := (.advance 3 5 t190630)
theorem t165417_ok : checkTreeNode 12 85 13 [1,7,0,10,3,0,5,12,9,2,4] [] [] t165417 = true := by
  dsimp only [t165417, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190630_ok]
  decide +kernel
def t165416 : CertTree := (.conflictDup 4 6 8 11)
theorem t165416_ok : checkTreeNode 12 85 13 [1,7,0,10,3,12,5,0,9,2,4] [] [] t165416 = true := by
  decide +kernel
def t165415 : CertTree := (.advance 3 5 t190629)
theorem t165415_ok : checkTreeNode 12 85 13 [1,7,12,10,3,0,5,0,9,2,4] [] [] t165415 = true := by
  dsimp only [t165415, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190629_ok]
  decide +kernel
def t165414 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c8314398834518828c2),(1,p 0x2e4a0e44731431882c418820c2),(2,p 0x2e420e447314318824418820c2),(3,p 0x1121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t165414_ok : checkTreeNode 12 85 13 [1,7,0,10,3,0,5,0,9,2,4] [12] [] t165414 = true := by
  decide +kernel
def t165413 : CertTree := (.conflictDup 1 3 6 8)
theorem t165413_ok : checkTreeNode 12 85 13 [1,7,10,0,3,0,5,12,9,2,4] [] [] t165413 = true := by
  decide +kernel
def t165412 : CertTree := (.conflictDup 4 6 8 11)
theorem t165412_ok : checkTreeNode 12 85 13 [1,7,10,0,3,12,5,0,9,2,4] [] [] t165412 = true := by
  decide +kernel
def t165411 : CertTree := (.conflictDup 3 5 8 11)
theorem t165411_ok : checkTreeNode 12 85 13 [1,7,10,12,3,0,5,0,9,2,4] [] [] t165411 = true := by
  decide +kernel
def t165410 : CertTree := (.dual 48 [(2,p 0x2e5a0e4c831478c41852082902),(1,p 0x2e4a0e44731468a41842082102),(2,p 0x2e420e44731468841842082102),(3,p 0x22420e3c63142908),(1,p 0x1084063182108)] [])
theorem t165410_ok : checkTreeNode 12 85 13 [1,7,10,0,3,0,5,0,9,2,4] [12] [] t165410 = true := by
  decide +kernel
def t165409 : CertTree := (.branch false t190626 [(2,t190627),(8,t190628)])
theorem t165409_ok : checkTreeNode 12 85 13 [1,7,0,9,3,11,5,10,0,2,4] [] [] t165409 = true := by
  dsimp only [t165409, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190626_ok,t190627_ok,t190628_ok]
  decide +kernel
def t165408 : CertTree := (.advance 4 6 t190625)
theorem t165408_ok : checkTreeNode 12 85 13 [1,7,0,9,3,10,5,11,0,2,4] [] [] t165408 = true := by
  dsimp only [t165408, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t190625_ok]
  decide +kernel
def t128896 : CertTree := (.branch false t165428 [(3,t165429),(5,t165430),(7,t165431)])
theorem t128896_ok : checkTreeNode 12 85 12 [1,10,8,0,3,0,5,0,7,2,4] [] [] t128896 = true := by
  dsimp only [t128896, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165428_ok,t165429_ok,t165430_ok,t165431_ok]
  decide +kernel
def t128895 : CertTree := (.conflictDup 1 3 8 11)
theorem t128895_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,5,7,11,2,4] [] [] t128895 = true := by
  decide +kernel
def t128894 : CertTree := (.advance 6 8 t165427)
theorem t128894_ok : checkTreeNode 12 85 12 [1,9,8,0,3,11,5,7,0,2,4] [] [] t128894 = true := by
  dsimp only [t128894, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165427_ok]
  decide +kernel
def t128893 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128893_ok : checkTreeNode 12 85 12 [1,9,8,11,3,0,5,7,0,2,4] [] [] t128893 = true := by
  decide +kernel
def t128892 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128892_ok : checkTreeNode 12 85 12 [1,9,8,0,3,0,5,7,0,2,4] [11] [] t128892 = true := by
  decide +kernel
def t128891 : CertTree := (.conflictDup 4 6 8 10)
theorem t128891_ok : checkTreeNode 12 85 12 [1,8,0,0,3,10,5,7,11,2,4] [] [] t128891 = true := by
  decide +kernel
def t128890 : CertTree := (.dual 23 [(1,p 0xb96940b49c5a4c3c618830c2),(1,p 0xb96940b49c524c34518828c2)] [])
theorem t128890_ok : checkTreeNode 12 85 12 [1,8,0,11,3,10,5,7,0,2,4] [] [] t128890 = true := by
  decide +kernel
def t128889 : CertTree := (.advance 6 8 t165426)
theorem t128889_ok : checkTreeNode 12 85 12 [1,8,11,0,3,10,5,7,0,2,4] [] [] t128889 = true := by
  dsimp only [t128889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165426_ok]
  decide +kernel
def t128888 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128888_ok : checkTreeNode 12 85 12 [1,8,0,0,3,10,5,7,0,2,4] [11] [] t128888 = true := by
  decide +kernel
def t128887 : CertTree := (.conflictDup 1 3 7 9)
theorem t128887_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,5,7,11,2,4] [] [] t128887 = true := by
  decide +kernel
def t128886 : CertTree := (.conflictDup 0 3 4 7)
theorem t128886_ok : checkTreeNode 12 85 12 [1,8,10,0,3,11,5,7,0,2,4] [] [] t128886 = true := by
  decide +kernel
def t128885 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128885_ok : checkTreeNode 12 85 12 [1,8,10,11,3,0,5,7,0,2,4] [] [] t128885 = true := by
  decide +kernel
def t128884 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128884_ok : checkTreeNode 12 85 12 [1,8,10,0,3,0,5,7,0,2,4] [11] [] t128884 = true := by
  decide +kernel
def t128883 : CertTree := (.branch false t165422 [(2,t165423),(5,t165424),(7,t165425)])
theorem t128883_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,5,0,11,2,4] [] [] t128883 = true := by
  dsimp only [t128883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165422_ok,t165423_ok,t165424_ok,t165425_ok]
  decide +kernel
def t128882 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t128882_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,5,11,0,2,4] [] [] t128882 = true := by
  decide +kernel
def t128881 : CertTree := (.branch false t165418 [(2,t165419),(7,t165420),(8,t165421)])
theorem t128881_ok : checkTreeNode 12 85 12 [1,8,0,7,3,11,5,0,0,2,4] [] [] t128881 = true := by
  dsimp only [t128881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165418_ok,t165419_ok,t165420_ok,t165421_ok]
  decide +kernel
def t128880 : CertTree := (.dual 8 [(1,p 0x175ca41c88e62873103186)] [])
theorem t128880_ok : checkTreeNode 12 85 12 [1,8,11,7,3,0,5,0,0,2,4] [] [] t128880 = true := by
  decide +kernel
def t128879 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t128879_ok : checkTreeNode 12 85 12 [1,8,0,7,3,0,5,0,0,2,4] [11] [] t128879 = true := by
  decide +kernel
def t128878 : CertTree := (.conflictDup 0 3 8 11)
theorem t128878_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,5,8,11,2,4] [] [] t128878 = true := by
  decide +kernel
def t128877 : CertTree := (.conflictDup 1 3 5 7)
theorem t128877_ok : checkTreeNode 12 85 12 [1,9,7,0,3,11,5,8,0,2,4] [] [] t128877 = true := by
  decide +kernel
def t128876 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128876_ok : checkTreeNode 12 85 12 [1,9,7,11,3,0,5,8,0,2,4] [] [] t128876 = true := by
  decide +kernel
def t128875 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128875_ok : checkTreeNode 12 85 12 [1,9,7,0,3,0,5,8,0,2,4] [11] [] t128875 = true := by
  decide +kernel
def t128874 : CertTree := (.branch false t165414 [(2,t165415),(5,t165416),(7,t165417)])
theorem t128874_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,5,0,9,2,4] [] [] t128874 = true := by
  dsimp only [t128874, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165414_ok,t165415_ok,t165416_ok,t165417_ok]
  decide +kernel
def t128873 : CertTree := (.branch false t165410 [(3,t165411),(5,t165412),(7,t165413)])
theorem t128873_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,5,0,9,2,4] [] [] t128873 = true := by
  dsimp only [t128873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165410_ok,t165411_ok,t165412_ok,t165413_ok]
  decide +kernel
def t128872 : CertTree := (.conflictDup 4 6 8 10)
theorem t128872_ok : checkTreeNode 12 85 12 [1,7,0,0,3,10,5,9,11,2,4] [] [] t128872 = true := by
  decide +kernel
def t128871 : CertTree := (.conflictDup 3 5 6 8)
theorem t128871_ok : checkTreeNode 12 85 12 [1,7,0,11,3,10,5,9,0,2,4] [] [] t128871 = true := by
  decide +kernel
def t128870 : CertTree := (.conflictDup 1 3 4 7)
theorem t128870_ok : checkTreeNode 12 85 12 [1,7,11,0,3,10,5,9,0,2,4] [] [] t128870 = true := by
  decide +kernel
def t128869 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128869_ok : checkTreeNode 12 85 12 [1,7,0,0,3,10,5,9,0,2,4] [11] [] t128869 = true := by
  decide +kernel
def t128868 : CertTree := (.conflictDup 3 5 8 10)
theorem t128868_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,5,9,11,2,4] [] [] t128868 = true := by
  decide +kernel
def t128867 : CertTree := (.conflictDup 4 6 6 8)
theorem t128867_ok : checkTreeNode 12 85 12 [1,7,0,10,3,11,5,9,0,2,4] [] [] t128867 = true := by
  decide +kernel
def t128866 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128866_ok : checkTreeNode 12 85 12 [1,7,11,10,3,0,5,9,0,2,4] [] [] t128866 = true := by
  decide +kernel
def t128865 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128865_ok : checkTreeNode 12 85 12 [1,7,0,10,3,0,5,9,0,2,4] [11] [] t128865 = true := by
  decide +kernel
def t128864 : CertTree := (.conflictDup 1 3 8 11)
theorem t128864_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,5,9,11,2,4] [] [] t128864 = true := by
  decide +kernel
def t128863 : CertTree := (.conflictDup 4 6 6 8)
theorem t128863_ok : checkTreeNode 12 85 12 [1,7,10,0,3,11,5,9,0,2,4] [] [] t128863 = true := by
  decide +kernel
def t128862 : CertTree := (.conflictDup 3 5 6 8)
theorem t128862_ok : checkTreeNode 12 85 12 [1,7,10,11,3,0,5,9,0,2,4] [] [] t128862 = true := by
  decide +kernel
def t128861 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128861_ok : checkTreeNode 12 85 12 [1,7,10,0,3,0,5,9,0,2,4] [11] [] t128861 = true := by
  decide +kernel
def t128860 : CertTree := (.conflictDup 4 7 8 11)
theorem t128860_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,5,10,11,2,4] [] [] t128860 = true := by
  decide +kernel
def t128859 : CertTree := (.conflictDup 3 5 5 7)
theorem t128859_ok : checkTreeNode 12 85 12 [1,7,0,11,3,9,5,10,0,2,4] [] [] t128859 = true := by
  decide +kernel
def t128858 : CertTree := (.dual 2 [(1,p 0xa4a42908)] [])
theorem t128858_ok : checkTreeNode 12 85 12 [1,7,11,0,3,9,5,10,0,2,4] [] [] t128858 = true := by
  decide +kernel
def t128857 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f34518828c2),(1,p 0x172d2812938d2c418820c2),(2,p 0xb96940d24418820c2),(3,p 0x16948b1c318818c2),(1,p 0x2108)] [])
theorem t128857_ok : checkTreeNode 12 85 12 [1,7,0,0,3,9,5,10,0,2,4] [11] [] t128857 = true := by
  decide +kernel
def t128856 : CertTree := (.conflictDup 4 7 8 11)
theorem t128856_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,5,0,11,2,4] [] [] t128856 = true := by
  decide +kernel
def t128855 : CertTree := (.dual 2 [(1,p 0xa4a418c6),(1,p 0x18c6)] [])
theorem t128855_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,5,11,0,2,4] [] [] t128855 = true := by
  decide +kernel
def t128854 : CertTree := (.dual 3 [(1,p 0xba2420e)] [])
theorem t128854_ok : checkTreeNode 12 85 12 [1,7,11,10,3,9,5,0,0,2,4] [] [] t128854 = true := by
  decide +kernel
def t128853 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128853_ok : checkTreeNode 12 85 12 [1,7,0,10,3,9,5,0,0,2,4] [11] [] t128853 = true := by
  decide +kernel
def t128852 : CertTree := (.dual 9 [(1,p 0x44831439882c518828c2),(1,p 0x318c)] [])
theorem t128852_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,5,10,11,2,4] [] [] t128852 = true := by
  decide +kernel
def t128851 : CertTree := (.advance 3 5 t165409)
theorem t128851_ok : checkTreeNode 12 85 12 [1,7,0,9,3,11,5,10,0,2,4] [] [] t128851 = true := by
  dsimp only [t128851, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165409_ok]
  decide +kernel
def t128850 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128850_ok : checkTreeNode 12 85 12 [1,7,11,9,3,0,5,10,0,2,4] [] [] t128850 = true := by
  decide +kernel
def t128849 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c8314398834518828c2),(1,p 0x5cb4a04a4e44731431882c418820c2),(2,p 0x2e5a50447314318824418820c2),(3,p 0x2d291e318a1c318818c2),(1,p 0x318c)] [])
theorem t128849_ok : checkTreeNode 12 85 12 [1,7,0,9,3,0,5,10,0,2,4] [11] [] t128849 = true := by
  decide +kernel
def t128848 : CertTree := (.conflictDup 4 6 8 10)
theorem t128848_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,5,0,11,2,4] [] [] t128848 = true := by
  decide +kernel
def t128847 : CertTree := (.advance 3 5 t165408)
theorem t128847_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,5,11,0,2,4] [] [] t128847 = true := by
  dsimp only [t128847, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t165408_ok]
  decide +kernel
def t128846 : CertTree := (.conflictDup 1 3 4 7)
theorem t128846_ok : checkTreeNode 12 85 12 [1,7,11,9,3,10,5,0,0,2,4] [] [] t128846 = true := by
  decide +kernel
def t128845 : CertTree := (.dual 48 [(2,p 0x2eb968389418420a34518828c2),(1,p 0x175c941c420c2c418820c2),(2,p 0x175c841c420c24418820c2),(3,p 0xba2420e1c318818c2),(1,p 0x4210)] [])
theorem t128845_ok : checkTreeNode 12 85 12 [1,7,0,9,3,10,5,0,0,2,4] [11] [] t128845 = true := by
  decide +kernel
def t128844 : CertTree := (.conflictDup 1 3 8 11)
theorem t128844_ok : checkTreeNode 12 85 12 [1,7,10,9,3,0,5,0,11,2,4] [] [] t128844 = true := by
  decide +kernel
def t128843 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128843_ok : checkTreeNode 12 85 12 [1,7,10,9,3,0,5,11,0,2,4] [] [] t128843 = true := by
  decide +kernel
def t128842 : CertTree := (.conflictDup 2 4 4 7)
theorem t128842_ok : checkTreeNode 12 85 12 [1,7,10,9,3,11,5,0,0,2,4] [] [] t128842 = true := by
  decide +kernel
def t128841 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t128841_ok : checkTreeNode 12 85 12 [1,7,10,9,3,0,5,0,0,2,4] [11] [] t128841 = true := by
  decide +kernel
def t128840 : CertTree := (.conflictDup 0 3 8 11)
theorem t128840_ok : checkTreeNode 12 85 12 [1,7,9,0,3,0,5,10,11,2,4] [] [] t128840 = true := by
  decide +kernel
def t128839 : CertTree := (.conflictDup 1 3 5 7)
theorem t128839_ok : checkTreeNode 12 85 12 [1,7,9,0,3,11,5,10,0,2,4] [] [] t128839 = true := by
  decide +kernel
def t128838 : CertTree := (.dual 9 [(1,p 0xb96940b49c89062873103186)] [])
theorem t128838_ok : checkTreeNode 12 85 12 [1,7,9,11,3,0,5,10,0,2,4] [] [] t128838 = true := by
  decide +kernel
def t128837 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t128837_ok : checkTreeNode 12 85 12 [1,7,9,0,3,0,5,10,0,2,4] [11] [] t128837 = true := by
  decide +kernel
def t128836 : CertTree := (.conflictDup 0 3 8 11)
theorem t128836_ok : checkTreeNode 12 85 12 [1,7,9,10,3,0,5,0,11,2,4] [] [] t128836 = true := by
  decide +kernel
def t128835 : CertTree := (.conflictDup 1 3 6 8)
theorem t128835_ok : checkTreeNode 12 85 12 [1,7,9,10,3,0,5,11,0,2,4] [] [] t128835 = true := by
  decide +kernel
def t128834 : CertTree := (.conflictDup 1 3 5 7)
theorem t128834_ok : checkTreeNode 12 85 12 [1,7,9,10,3,11,5,0,0,2,4] [] [] t128834 = true := by
  decide +kernel
def t128833 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873103186),(1,p 0xbae4a0e4473143188),(2,p 0xbae420e4473143188),(3,p 0x5d121071e318a),(1,p 0x8420318c)] [])
theorem t128833_ok : checkTreeNode 12 85 12 [1,7,9,10,3,0,5,0,0,2,4] [11] [] t128833 = true := by
  decide +kernel
def t91482 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t91482_ok : checkTreeNode 12 85 11 [1,0,8,0,3,0,5,10,7,2,4] [] [] t91482 = true := by
  decide +kernel
def t91481 : CertTree := (.conflictDup 4 6 8 11)
theorem t91481_ok : checkTreeNode 12 85 11 [1,0,8,0,3,10,5,0,7,2,4] [] [] t91481 = true := by
  decide +kernel
def t91480 : CertTree := (.conflictDup 3 5 8 11)
theorem t91480_ok : checkTreeNode 12 85 11 [1,0,8,10,3,0,5,0,7,2,4] [] [] t91480 = true := by
  decide +kernel
def t91479 : CertTree := (.advance 0 2 t128896)
theorem t91479_ok : checkTreeNode 12 85 11 [1,10,8,0,3,0,5,0,7,2,4] [] [] t91479 = true := by
  dsimp only [t91479, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128896_ok]
  decide +kernel
def t91478 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t91478_ok : checkTreeNode 12 85 11 [1,0,8,0,3,0,5,0,7,2,4] [10] [] t91478 = true := by
  decide +kernel
def t91477 : CertTree := (.branch false t128892 [(3,t128893),(5,t128894),(8,t128895)])
theorem t91477_ok : checkTreeNode 12 85 11 [1,9,8,0,3,0,5,7,0,2,4] [] [] t91477 = true := by
  dsimp only [t91477, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128892_ok,t128893_ok,t128894_ok,t128895_ok]
  decide +kernel
def t91476 : CertTree := (.conflictDup 6 8 8 10)
theorem t91476_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,5,7,10,2,4] [] [] t91476 = true := by
  decide +kernel
def t91475 : CertTree := (.branch false t128888 [(2,t128889),(3,t128890),(8,t128891)])
theorem t91475_ok : checkTreeNode 12 85 11 [1,8,0,0,3,10,5,7,0,2,4] [] [] t91475 = true := by
  dsimp only [t91475, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128888_ok,t128889_ok,t128890_ok,t128891_ok]
  decide +kernel
def t91474 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e44831439882c518828c2)] [])
theorem t91474_ok : checkTreeNode 12 85 11 [1,8,0,10,3,0,5,7,0,2,4] [] [] t91474 = true := by
  decide +kernel
def t91473 : CertTree := (.branch false t128884 [(3,t128885),(5,t128886),(8,t128887)])
theorem t91473_ok : checkTreeNode 12 85 11 [1,8,10,0,3,0,5,7,0,2,4] [] [] t91473 = true := by
  dsimp only [t91473, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128884_ok,t128885_ok,t128886_ok,t128887_ok]
  decide +kernel
def t91472 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91472_ok : checkTreeNode 12 85 11 [1,8,0,0,3,0,5,7,0,2,4] [10] [] t91472 = true := by
  decide +kernel
def t91471 : CertTree := (.branch false t128879 [(2,t128880),(5,t128881),(7,t128882),(8,t128883)])
theorem t91471_ok : checkTreeNode 12 85 11 [1,8,0,7,3,0,5,0,0,2,4] [] [] t91471 = true := by
  dsimp only [t91471, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128879_ok,t128880_ok,t128881_ok,t128882_ok,t128883_ok]
  decide +kernel
def t91470 : CertTree := (.conflictDup 4 6 8 10)
theorem t91470_ok : checkTreeNode 12 85 11 [1,0,7,0,3,9,5,8,10,2,4] [] [] t91470 = true := by
  decide +kernel
def t91469 : CertTree := (.conflictDup 3 5 6 8)
theorem t91469_ok : checkTreeNode 12 85 11 [1,0,7,10,3,9,5,8,0,2,4] [] [] t91469 = true := by
  decide +kernel
def t91468 : CertTree := (.conflictDup 1 3 4 7)
theorem t91468_ok : checkTreeNode 12 85 11 [1,10,7,0,3,9,5,8,0,2,4] [] [] t91468 = true := by
  decide +kernel
def t91467 : CertTree := (.dual 48 [(2,p 0x2e5a502d2712930f1883162882),(1,p 0x172d2812938d1483122082),(2,p 0xb96940d1083122082),(3,p 0x5a5214840e1882),(1,p 0x10840a1082)] [])
theorem t91467_ok : checkTreeNode 12 85 11 [1,0,7,0,3,9,5,8,0,2,4] [10] [] t91467 = true := by
  decide +kernel
def t91466 : CertTree := (.branch false t128875 [(3,t128876),(5,t128877),(8,t128878)])
theorem t91466_ok : checkTreeNode 12 85 11 [1,9,7,0,3,0,5,8,0,2,4] [] [] t91466 = true := by
  dsimp only [t91466, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128875_ok,t128876_ok,t128877_ok,t128878_ok]
  decide +kernel
def t91465 : CertTree := (.conflictDup 0 3 8 11)
theorem t91465_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,5,0,10,2,4] [] [] t91465 = true := by
  decide +kernel
def t91464 : CertTree := (.conflictDup 1 3 6 8)
theorem t91464_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,5,10,0,2,4] [] [] t91464 = true := by
  decide +kernel
def t91463 : CertTree := (.conflictDup 1 3 5 7)
theorem t91463_ok : checkTreeNode 12 85 11 [1,8,7,0,3,10,5,0,0,2,4] [] [] t91463 = true := by
  decide +kernel
def t91462 : CertTree := (.dual 10002 [(556,p 0x175ca41c89062873103186),(555,p 0xbae4a0e4473143188),(556,p 0x5d121071e318a)] [])
theorem t91462_ok : checkTreeNode 12 85 11 [1,8,7,10,3,0,5,0,0,2,4] [] [] t91462 = true := by
  decide +kernel
def t91461 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91461_ok : checkTreeNode 12 85 11 [1,8,7,0,3,0,5,0,0,2,4] [10] [] t91461 = true := by
  decide +kernel
def t91460 : CertTree := (.conflictDup 6 8 8 11)
theorem t91460_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,5,10,9,2,4] [] [] t91460 = true := by
  decide +kernel
def t91459 : CertTree := (.conflictDup 5 7 8 11)
theorem t91459_ok : checkTreeNode 12 85 11 [1,7,0,0,3,10,5,0,9,2,4] [] [] t91459 = true := by
  decide +kernel
def t91458 : CertTree := (.advance 8 10 t128874)
theorem t91458_ok : checkTreeNode 12 85 11 [1,7,0,10,3,0,5,0,9,2,4] [] [] t91458 = true := by
  dsimp only [t91458, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128874_ok]
  decide +kernel
def t91457 : CertTree := (.advance 8 10 t128873)
theorem t91457_ok : checkTreeNode 12 85 11 [1,7,10,0,3,0,5,0,9,2,4] [] [] t91457 = true := by
  dsimp only [t91457, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128873_ok]
  decide +kernel
def t91456 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f34518828c2),(1,p 0x5c941c88e628d2c418820c2),(2,p 0x5c841c88e628d24418820c2),(3,p 0x44841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t91456_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,5,0,9,2,4] [10] [] t91456 = true := by
  decide +kernel
def t91455 : CertTree := (.dual 7 [(1,p 0x890628d2c418820c2)] [])
theorem t91455_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,5,9,10,2,4] [] [] t91455 = true := by
  decide +kernel
def t91454 : CertTree := (.branch false t128869 [(2,t128870),(3,t128871),(8,t128872)])
theorem t91454_ok : checkTreeNode 12 85 11 [1,7,0,0,3,10,5,9,0,2,4] [] [] t91454 = true := by
  dsimp only [t91454, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128869_ok,t128870_ok,t128871_ok,t128872_ok]
  decide +kernel
def t91453 : CertTree := (.branch false t128865 [(2,t128866),(5,t128867),(8,t128868)])
theorem t91453_ok : checkTreeNode 12 85 11 [1,7,0,10,3,0,5,9,0,2,4] [] [] t91453 = true := by
  dsimp only [t91453, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128865_ok,t128866_ok,t128867_ok,t128868_ok]
  decide +kernel
def t91452 : CertTree := (.branch false t128861 [(3,t128862),(5,t128863),(8,t128864)])
theorem t91452_ok : checkTreeNode 12 85 11 [1,7,10,0,3,0,5,9,0,2,4] [] [] t91452 = true := by
  dsimp only [t91452, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128861_ok,t128862_ok,t128863_ok,t128864_ok]
  decide +kernel
def t91451 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t91451_ok : checkTreeNode 12 85 11 [1,7,0,0,3,0,5,9,0,2,4] [10] [] t91451 = true := by
  decide +kernel
def t91450 : CertTree := (.conflictDup 4 6 8 10)
theorem t91450_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,5,0,10,2,4] [] [] t91450 = true := by
  decide +kernel
def t91449 : CertTree := (.branch false t128857 [(2,t128858),(3,t128859),(8,t128860)])
theorem t91449_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,5,10,0,2,4] [] [] t91449 = true := by
  dsimp only [t91449, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128857_ok,t128858_ok,t128859_ok,t128860_ok]
  decide +kernel
def t91448 : CertTree := (.branch false t128853 [(2,t128854),(7,t128855),(8,t128856)])
theorem t91448_ok : checkTreeNode 12 85 11 [1,7,0,10,3,9,5,0,0,2,4] [] [] t91448 = true := by
  dsimp only [t91448, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128853_ok,t128854_ok,t128855_ok,t128856_ok]
  decide +kernel
def t91447 : CertTree := (.conflictDup 1 3 4 7)
theorem t91447_ok : checkTreeNode 12 85 11 [1,7,10,0,3,9,5,0,0,2,4] [] [] t91447 = true := by
  decide +kernel
def t91446 : CertTree := (.dual 48 [(2,p 0xbae5a0e250610828f34518828c2),(1,p 0x5d7250710830d2c418820c2),(2,p 0x5d7210710830d24418820c2),(3,p 0x2e890838b1c318818c2),(1,p 0x84202108)] [])
theorem t91446_ok : checkTreeNode 12 85 11 [1,7,0,0,3,9,5,0,0,2,4] [10] [] t91446 = true := by
  decide +kernel
def t91445 : CertTree := (.conflictDup 3 5 8 10)
theorem t91445_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,5,0,10,2,4] [] [] t91445 = true := by
  decide +kernel
def t91444 : CertTree := (.branch false t128849 [(2,t128850),(5,t128851),(8,t128852)])
theorem t91444_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,5,10,0,2,4] [] [] t91444 = true := by
  dsimp only [t91444, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128849_ok,t128850_ok,t128851_ok,t128852_ok]
  decide +kernel
def t91443 : CertTree := (.branch false t128845 [(2,t128846),(7,t128847),(8,t128848)])
theorem t91443_ok : checkTreeNode 12 85 11 [1,7,0,9,3,10,5,0,0,2,4] [] [] t91443 = true := by
  dsimp only [t91443, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128845_ok,t128846_ok,t128847_ok,t128848_ok]
  decide +kernel
def t91442 : CertTree := (.branch false t128841 [(5,t128842),(7,t128843),(8,t128844)])
theorem t91442_ok : checkTreeNode 12 85 11 [1,7,10,9,3,0,5,0,0,2,4] [] [] t91442 = true := by
  dsimp only [t91442, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128841_ok,t128842_ok,t128843_ok,t128844_ok]
  decide +kernel
def t91441 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c8314398834518828c2),(1,p 0xbae4a0e44731431882c418820c2),(2,p 0xbae420e447314318824418820c2),(3,p 0x5d121071e318a1c318818c2),(1,p 0x8420318c)] [])
theorem t91441_ok : checkTreeNode 12 85 11 [1,7,0,9,3,0,5,0,0,2,4] [10] [] t91441 = true := by
  decide +kernel
def t91440 : CertTree := (.conflictDup 1 3 8 11)
theorem t91440_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,5,0,10,2,4] [] [] t91440 = true := by
  decide +kernel
def t91439 : CertTree := (.branch false t128837 [(3,t128838),(5,t128839),(8,t128840)])
theorem t91439_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,5,10,0,2,4] [] [] t91439 = true := by
  dsimp only [t91439, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128837_ok,t128838_ok,t128839_ok,t128840_ok]
  decide +kernel
def t91438 : CertTree := (.dual 2 [(1,p 0x1544841c2908)] [])
theorem t91438_ok : checkTreeNode 12 85 11 [1,7,9,0,3,10,5,0,0,2,4] [] [] t91438 = true := by
  decide +kernel
def t91437 : CertTree := (.branch false t128833 [(5,t128834),(7,t128835),(8,t128836)])
theorem t91437_ok : checkTreeNode 12 85 11 [1,7,9,10,3,0,5,0,0,2,4] [] [] t91437 = true := by
  dsimp only [t91437, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t128833_ok,t128834_ok,t128835_ok,t128836_ok]
  decide +kernel
def t91436 : CertTree := (.dual 48 [(2,p 0xbae5a0e4c831478c41852082902),(1,p 0xbae4a0e44731468a41842082102),(2,p 0xbae420e44731468841842082102),(3,p 0xba2420e3c63142908),(1,p 0x1084063182108)] [])
theorem t91436_ok : checkTreeNode 12 85 11 [1,7,9,0,3,0,5,0,0,2,4] [10] [] t91436 = true := by
  decide +kernel
def t55088 : CertTree := (.branch false t91478 [(1,t91479),(3,t91480),(5,t91481),(7,t91482)])
theorem t55088_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,5,0,7,2,4] [] [] t55088 = true := by
  dsimp only [t55088, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91478_ok,t91479_ok,t91480_ok,t91481_ok,t91482_ok]
  decide +kernel
def t55087 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55087_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,5,7,9,2,4] [] [] t55087 = true := by
  decide +kernel
def t55086 : CertTree := (.conflictDup 4 6 6 8)
theorem t55086_ok : checkTreeNode 12 85 10 [1,0,8,0,3,9,5,7,0,2,4] [] [] t55086 = true := by
  decide +kernel
def t55085 : CertTree := (.conflictDup 3 5 6 8)
theorem t55085_ok : checkTreeNode 12 85 10 [1,0,8,9,3,0,5,7,0,2,4] [] [] t55085 = true := by
  decide +kernel
def t55084 : CertTree := (.advance 0 2 t91477)
theorem t55084_ok : checkTreeNode 12 85 10 [1,9,8,0,3,0,5,7,0,2,4] [] [] t55084 = true := by
  dsimp only [t55084, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91477_ok]
  decide +kernel
def t55083 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55083_ok : checkTreeNode 12 85 10 [1,0,8,0,3,0,5,7,0,2,4] [9] [] t55083 = true := by
  decide +kernel
def t55082 : CertTree := (.branch false t91472 [(2,t91473),(3,t91474),(5,t91475),(8,t91476)])
theorem t55082_ok : checkTreeNode 12 85 10 [1,8,0,0,3,0,5,7,0,2,4] [] [] t55082 = true := by
  dsimp only [t55082, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91472_ok,t91473_ok,t91474_ok,t91475_ok,t91476_ok]
  decide +kernel
def t55081 : CertTree := (.advance 3 5 t91471)
theorem t55081_ok : checkTreeNode 12 85 10 [1,8,0,7,3,0,5,0,0,2,4] [] [] t55081 = true := by
  dsimp only [t55081, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91471_ok]
  decide +kernel
def t55080 : CertTree := (.conflictDup 6 8 8 11)
theorem t55080_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,9,8,2,4] [] [] t55080 = true := by
  decide +kernel
def t55079 : CertTree := (.conflictDup 5 7 8 11)
theorem t55079_ok : checkTreeNode 12 85 10 [1,0,7,0,3,9,5,0,8,2,4] [] [] t55079 = true := by
  decide +kernel
def t55078 : CertTree := (.dual 20 [(2,p 0x2e5a0e447314398818c3162882),(1,p 0x890838f1cc50e1882)] [])
theorem t55078_ok : checkTreeNode 12 85 10 [1,0,7,9,3,0,5,0,8,2,4] [] [] t55078 = true := by
  decide +kernel
def t55077 : CertTree := (.conflictDup 0 2 8 10)
theorem t55077_ok : checkTreeNode 12 85 10 [1,9,7,0,3,0,5,0,8,2,4] [] [] t55077 = true := by
  decide +kernel
def t55076 : CertTree := (.dual 48 [(2,p 0x5cb41c990628f1883162882),(1,p 0x5c941c88e628d1483122082),(2,p 0x5c841c88e628d1083122082),(3,p 0x1121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t55076_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,0,8,2,4] [9] [] t55076 = true := by
  decide +kernel
def t55075 : CertTree := (.dual 48 [(2,p 0x990628f1883162882),(1,p 0x88e628d1483122082),(2,p 0x88e628d1083122082),(3,p 0x1e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55075_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,8,9,2,4] [] [] t55075 = true := by
  decide +kernel
def t55074 : CertTree := (.branch false t91467 [(1,t91468),(3,t91469),(8,t91470)])
theorem t55074_ok : checkTreeNode 12 85 10 [1,0,7,0,3,9,5,8,0,2,4] [] [] t55074 = true := by
  dsimp only [t55074, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91467_ok,t91468_ok,t91469_ok,t91470_ok]
  decide +kernel
def t55073 : CertTree := (.dual 10001 [(1042,p 0x5cb4a05a4e448314398818c3162882),(69,p 0x172d281693911cc5162882),(278,p 0x18c60e1882)] [])
theorem t55073_ok : checkTreeNode 12 85 10 [1,0,7,9,3,0,5,8,0,2,4] [] [] t55073 = true := by
  decide +kernel
def t55072 : CertTree := (.advance 0 2 t91466)
theorem t55072_ok : checkTreeNode 12 85 10 [1,9,7,0,3,0,5,8,0,2,4] [] [] t55072 = true := by
  dsimp only [t55072, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91466_ok]
  decide +kernel
def t55071 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f1883162882),(1,p 0xb96940949c88e628d1483122082),(2,p 0x5cb4a088e628d1083122082),(3,p 0x2d291e318a14840e1882),(1,p 0x318c10840a1082)] [])
theorem t55071_ok : checkTreeNode 12 85 10 [1,0,7,0,3,0,5,8,0,2,4] [9] [] t55071 = true := by
  decide +kernel
def t55070 : CertTree := (.branch false t91461 [(3,t91462),(5,t91463),(7,t91464),(8,t91465)])
theorem t55070_ok : checkTreeNode 12 85 10 [1,8,7,0,3,0,5,0,0,2,4] [] [] t55070 = true := by
  dsimp only [t55070, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91461_ok,t91462_ok,t91463_ok,t91464_ok,t91465_ok]
  decide +kernel
def t55069 : CertTree := (.branch false t91456 [(2,t91457),(3,t91458),(5,t91459),(7,t91460)])
theorem t55069_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,5,0,9,2,4] [] [] t55069 = true := by
  dsimp only [t55069, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91456_ok,t91457_ok,t91458_ok,t91459_ok,t91460_ok]
  decide +kernel
def t55068 : CertTree := (.branch false t91451 [(2,t91452),(3,t91453),(5,t91454),(8,t91455)])
theorem t55068_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,5,9,0,2,4] [] [] t55068 = true := by
  dsimp only [t55068, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91451_ok,t91452_ok,t91453_ok,t91454_ok,t91455_ok]
  decide +kernel
def t55067 : CertTree := (.branch false t91446 [(2,t91447),(3,t91448),(7,t91449),(8,t91450)])
theorem t55067_ok : checkTreeNode 12 85 10 [1,7,0,0,3,9,5,0,0,2,4] [] [] t55067 = true := by
  dsimp only [t55067, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91446_ok,t91447_ok,t91448_ok,t91449_ok,t91450_ok]
  decide +kernel
def t55066 : CertTree := (.branch false t91441 [(2,t91442),(5,t91443),(7,t91444),(8,t91445)])
theorem t55066_ok : checkTreeNode 12 85 10 [1,7,0,9,3,0,5,0,0,2,4] [] [] t55066 = true := by
  dsimp only [t55066, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91441_ok,t91442_ok,t91443_ok,t91444_ok,t91445_ok]
  decide +kernel
def t55065 : CertTree := (.branch false t91436 [(3,t91437),(5,t91438),(7,t91439),(8,t91440)])
theorem t55065_ok : checkTreeNode 12 85 10 [1,7,9,0,3,0,5,0,0,2,4] [] [] t55065 = true := by
  dsimp only [t55065, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t91436_ok,t91437_ok,t91438_ok,t91439_ok,t91440_ok]
  decide +kernel
def t55064 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f34518828c2),(1,p 0x175c941c88e628d2c418820c2),(2,p 0x175c841c88e628d24418820c2),(3,p 0x1744841c78c628b1c318818c2),(1,p 0x1084063182108)] [])
theorem t55064_ok : checkTreeNode 12 85 10 [1,7,0,0,3,0,5,0,0,2,4] [9] [] t55064 = true := by
  decide +kernel
def t29414 : CertTree := (.conflictDup 6 8 8 11)
theorem t29414_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,5,8,7,2,4] [] [] t29414 = true := by
  decide +kernel
def t29413 : CertTree := (.conflictDup 5 7 8 11)
theorem t29413_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,5,0,7,2,4] [] [] t29413 = true := by
  decide +kernel
def t29412 : CertTree := (.dual 9998 [(833,p 0x5cb41c99062873106962882),(834,p 0x10840631838a1082),(833,p 0x631838a1082)] [])
theorem t29412_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,5,0,7,2,4] [] [] t29412 = true := by
  decide +kernel
def t29411 : CertTree := (.advance 8 10 t55088)
theorem t29411_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,5,0,7,2,4] [] [] t29411 = true := by
  dsimp only [t29411, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55088_ok]
  decide +kernel
def t29410 : CertTree := (.conflictDup 0 2 8 10)
theorem t29410_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,5,0,7,2,4] [] [] t29410 = true := by
  decide +kernel
def t29409 : CertTree := (.dual 48 [(2,p 0xb96839320c51e6962882),(1,p 0xb9283911cc51a5922082),(2,p 0xb9083911cc51a4922082),(3,p 0x890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29409_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,5,0,7,2,4] [8] [] t29409 = true := by
  decide +kernel
def t29408 : CertTree := (.dual 48 [(2,p 0x1320c51e6962882),(1,p 0x111cc51a5922082),(2,p 0x111cc51a4922082),(3,p 0xf18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t29408_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,5,7,8,2,4] [] [] t29408 = true := by
  decide +kernel
def t29407 : CertTree := (.dual 10005 [(429,p 0xb96940b49c5a4c2d252289a3082),(238,p 0xb96940b49c5a4c2d25226962882),(285,p 0x1238a1082),(1334,p 0x38a1082),(285,p 0xa1082)] [])
theorem t29407_ok : checkTreeNode 12 85 9 [1,0,0,0,3,8,5,7,0,2,4] [] [] t29407 = true := by
  decide +kernel
def t29406 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29406_ok : checkTreeNode 12 85 9 [1,0,0,8,3,0,5,7,0,2,4] [] [] t29406 = true := by
  decide +kernel
def t29405 : CertTree := (.branch false t55083 [(1,t55084),(3,t55085),(5,t55086),(8,t55087)])
theorem t29405_ok : checkTreeNode 12 85 9 [1,0,8,0,3,0,5,7,0,2,4] [] [] t29405 = true := by
  dsimp only [t29405, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55083_ok,t55084_ok,t55085_ok,t55086_ok,t55087_ok]
  decide +kernel
def t29404 : CertTree := (.advance 0 2 t55082)
theorem t29404_ok : checkTreeNode 12 85 9 [1,8,0,0,3,0,5,7,0,2,4] [] [] t29404 = true := by
  dsimp only [t29404, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55082_ok]
  decide +kernel
def t29403 : CertTree := (.dual 48 [(2,p 0x172d2816939320c51e6962882),(1,p 0x172d281293911cc51a5922082),(2,p 0xb9694111cc51a4922082),(3,p 0x16948f18c51638e1882),(1,p 0x318c10840a1082)] [])
theorem t29403_ok : checkTreeNode 12 85 9 [1,0,0,0,3,0,5,7,0,2,4] [8] [] t29403 = true := by
  decide +kernel
def t29402 : CertTree := (.conflictDup 3 5 8 10)
theorem t29402_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,5,0,8,2,4] [] [] t29402 = true := by
  decide +kernel
def t29401 : CertTree := (.dual 10 [(1,p 0xb96940b49c99062873106962882)] [])
theorem t29401_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,5,8,0,2,4] [] [] t29401 = true := by
  decide +kernel
def t29400 : CertTree := (.dual 10003 [(244,p 0xbae5a0e290610828841079a3082),(244,p 0xbae5a0e29061082884107962882),(244,p 0xbae5a0e25061082884107962882),(731,p 0x5c842048a1082),(1098,p 0xa1082)] [])
theorem t29400_ok : checkTreeNode 12 85 9 [1,0,0,7,3,8,5,0,0,2,4] [] [] t29400 = true := by
  decide +kernel
def t29399 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29399_ok : checkTreeNode 12 85 9 [1,0,8,7,3,0,5,0,0,2,4] [] [] t29399 = true := by
  decide +kernel
def t29398 : CertTree := (.advance 0 2 t55081)
theorem t29398_ok : checkTreeNode 12 85 9 [1,8,0,7,3,0,5,0,0,2,4] [] [] t29398 = true := by
  dsimp only [t29398, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55081_ok]
  decide +kernel
def t29397 : CertTree := (.dual 48 [(2,p 0x175cb41c99062873106962882),(1,p 0x175c941c88e62863105922082),(2,p 0x175c841c88e62863104922082),(3,p 0xba2420e3c631438e1882),(1,p 0x421018c60a1082)] [])
theorem t29397_ok : checkTreeNode 12 85 9 [1,0,0,7,3,0,5,0,0,2,4] [8] [] t29397 = true := by
  decide +kernel
def t29396 : CertTree := (.branch false t55076 [(1,t55077),(3,t55078),(5,t55079),(7,t55080)])
theorem t29396_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,5,0,8,2,4] [] [] t29396 = true := by
  dsimp only [t29396, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55076_ok,t55077_ok,t55078_ok,t55079_ok,t55080_ok]
  decide +kernel
def t29395 : CertTree := (.branch false t55071 [(1,t55072),(3,t55073),(5,t55074),(8,t55075)])
theorem t29395_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,5,8,0,2,4] [] [] t29395 = true := by
  dsimp only [t29395, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55071_ok,t55072_ok,t55073_ok,t55074_ok,t55075_ok]
  decide +kernel
def t29394 : CertTree := (.dual 10006 [(417,p 0xbae5a0e2d0616829120831e3882),(1250,p 0xba2420e14840e1882)] [])
theorem t29394_ok : checkTreeNode 12 85 9 [1,0,7,0,3,8,5,0,0,2,4] [] [] t29394 = true := by
  decide +kernel
def t29393 : CertTree := (.dual 5001 [(469,p 0xbae520e44731439881cc3162882),(156,p 0x5d729071e398a18c4162882)] [])
theorem t29393_ok : checkTreeNode 12 85 9 [1,0,7,8,3,0,5,0,0,2,4] [] [] t29393 = true := by
  decide +kernel
def t29392 : CertTree := (.advance 0 2 t55070)
theorem t29392_ok : checkTreeNode 12 85 9 [1,8,7,0,3,0,5,0,0,2,4] [] [] t29392 = true := by
  dsimp only [t29392, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55070_ok]
  decide +kernel
def t29391 : CertTree := (.dual 48 [(2,p 0x175cb41c990628f1883162882),(1,p 0x175c941c88e628d1483122082),(2,p 0x175c841c88e628d1083122082),(3,p 0x5d121071e318a14840e1882),(1,p 0x8420318c10840a1082)] [])
theorem t29391_ok : checkTreeNode 12 85 9 [1,0,7,0,3,0,5,0,0,2,4] [8] [] t29391 = true := by
  decide +kernel
def t29390 : CertTree := (.branch false t55064 [(2,t55065),(3,t55066),(5,t55067),(7,t55068),(8,t55069)])
theorem t29390_ok : checkTreeNode 12 85 9 [1,7,0,0,3,0,5,0,0,2,4] [] [] t29390 = true := by
  dsimp only [t29390, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t55064_ok,t55065_ok,t55066_ok,t55067_ok,t55068_ok,t55069_ok]
  decide +kernel
def t14959 : CertTree := (.branch false t29409 [(1,t29410),(2,t29411),(3,t29412),(5,t29413),(7,t29414)])
theorem t14959_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,0,7,2,4] [] [] t14959 = true := by
  dsimp only [t14959, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29409_ok,t29410_ok,t29411_ok,t29412_ok,t29413_ok,t29414_ok]
  decide +kernel
def t14958 : CertTree := (.branch false t29403 [(1,t29404),(2,t29405),(3,t29406),(5,t29407),(8,t29408)])
theorem t14958_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,7,0,2,4] [] [] t14958 = true := by
  dsimp only [t14958, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29403_ok,t29404_ok,t29405_ok,t29406_ok,t29407_ok,t29408_ok]
  decide +kernel
def t14957 : CertTree := (.dual 10000 [(51,p 0x175cb41c5a0c2d052a89e3882),(306,p 0x175cb41c5a0c2d052289e3882),(51,p 0x175cb41c5a0c2d052279a3082),(51,p 0x5d121071a38e1882),(1157,p 0x5d121071638e1882),(51,p 0x2e421014840a1082),(136,p 0x421010840a1082)] [])
theorem t14957_ok : checkTreeNode 12 85 8 [1,0,0,0,3,7,5,0,0,2,4] [] [] t14957 = true := by
  decide +kernel
def t14956 : CertTree := (.branch false t29397 [(1,t29398),(2,t29399),(5,t29400),(7,t29401),(8,t29402)])
theorem t14956_ok : checkTreeNode 12 85 8 [1,0,0,7,3,0,5,0,0,2,4] [] [] t14956 = true := by
  dsimp only [t14956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29397_ok,t29398_ok,t29399_ok,t29400_ok,t29401_ok,t29402_ok]
  decide +kernel
def t14955 : CertTree := (.branch false t29391 [(1,t29392),(3,t29393),(5,t29394),(7,t29395),(8,t29396)])
theorem t14955_ok : checkTreeNode 12 85 8 [1,0,7,0,3,0,5,0,0,2,4] [] [] t14955 = true := by
  dsimp only [t14955, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29391_ok,t29392_ok,t29393_ok,t29394_ok,t29395_ok,t29396_ok]
  decide +kernel
def t14954 : CertTree := (.advance 0 2 t29390)
theorem t14954_ok : checkTreeNode 12 85 8 [1,7,0,0,3,0,5,0,0,2,4] [] [] t14954 = true := by
  dsimp only [t14954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t29390_ok]
  decide +kernel
def t14953 : CertTree := (.dual 48 [(2,p 0x2eb96839320c51e6962882),(1,p 0x2eb9283911cc51a5922082),(2,p 0x2eb9083911cc51a4922082),(3,p 0x2e890838f18c51638e1882),(1,p 0x8420318c10840a1082)] [])
theorem t14953_ok : checkTreeNode 12 85 8 [1,0,0,0,3,0,5,0,0,2,4] [7] [] t14953 = true := by
  decide +kernel
def t7015 : CertTree := (.branch false t14953 [(1,t14954),(2,t14955),(3,t14956),(5,t14957),(7,t14958),(8,t14959)])
theorem t7015_ok : checkTreeNode 12 85 7 [1,0,0,0,3,0,5,0,0,2,4] [] [] t7015 = true := by
  dsimp only [t7015, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t14953_ok,t14954_ok,t14955_ok,t14956_ok,t14957_ok,t14958_ok,t14959_ok]
  decide +kernel
def t2691 : CertTree := (.advance 9 11 t7015)
theorem t2691_ok : checkTreeNode 12 85 6 [1,0,0,0,3,0,5,0,0,2,4] [] [] t2691 = true := by
  dsimp only [t2691, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t7015_ok]
  decide +kernel
end Pure12L85
