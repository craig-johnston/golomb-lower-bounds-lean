import Pure11L72C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure11L72
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t225322 : CertTree := (.dual 9 [(1,p 0x2c518828c2)] [])
theorem t225322_ok : checkTreeNode 11 72 15 [2,3,0,9,1,14,6,7,4,8] [] [] t225322 = true := by
  decide +kernel
def t225321 : CertTree := (.conflictDup 0 3 7 10)
theorem t225321_ok : checkTreeNode 11 72 15 [2,3,14,9,1,0,6,7,4,8] [] [] t225321 = true := by
  decide +kernel
def t225320 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t225320_ok : checkTreeNode 11 72 15 [2,3,0,9,1,0,6,7,4,8] [14] [] t225320 = true := by
  decide +kernel
def t219206 : CertTree := (.conflictDup 3 6 6 9)
theorem t219206_ok : checkTreeNode 11 72 14 [2,3,0,13,1,8,12,6,4,7] [] [] t219206 = true := by
  decide +kernel
def t219205 : CertTree := (.conflictDup 0 3 6 8)
theorem t219205_ok : checkTreeNode 11 72 14 [2,3,13,0,1,8,12,6,4,7] [] [] t219205 = true := by
  decide +kernel
def t219204 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t219204_ok : checkTreeNode 11 72 14 [2,3,0,0,1,8,12,6,4,7] [13] [] t219204 = true := by
  decide +kernel
def t219203 : CertTree := (.conflictDup 3 6 6 9)
theorem t219203_ok : checkTreeNode 11 72 14 [2,3,0,8,1,13,12,6,4,7] [] [] t219203 = true := by
  decide +kernel
def t219202 : CertTree := (.conflictDup 2 5 6 9)
theorem t219202_ok : checkTreeNode 11 72 14 [2,3,13,8,1,0,12,6,4,7] [] [] t219202 = true := by
  decide +kernel
def t219201 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219201_ok : checkTreeNode 11 72 14 [2,3,0,8,1,0,12,6,4,7] [13] [] t219201 = true := by
  decide +kernel
def t219200 : CertTree := (.conflictDup 5 7 7 10)
theorem t219200_ok : checkTreeNode 11 72 14 [2,3,0,9,1,13,6,8,4,7] [] [] t219200 = true := by
  decide +kernel
def t219199 : CertTree := (.conflictDup 1 4 6 10)
theorem t219199_ok : checkTreeNode 11 72 14 [2,3,13,9,1,0,6,8,4,7] [] [] t219199 = true := by
  decide +kernel
def t219198 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t219198_ok : checkTreeNode 11 72 14 [2,3,0,9,1,0,6,8,4,7] [13] [] t219198 = true := by
  decide +kernel
def t219197 : CertTree := (.branch false t225320 [(2,t225321),(5,t225322)])
theorem t219197_ok : checkTreeNode 11 72 14 [2,3,0,9,1,0,6,7,4,8] [] [] t219197 = true := by
  dsimp only [t219197, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t225320_ok,t225321_ok,t225322_ok]
  decide +kernel
def t205755 : CertTree := (.branch false t219204 [(2,t219205),(3,t219206)])
theorem t205755_ok : checkTreeNode 11 72 13 [2,3,0,0,1,8,12,6,4,7] [] [] t205755 = true := by
  dsimp only [t205755, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219204_ok,t219205_ok,t219206_ok]
  decide +kernel
def t205754 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t205754_ok : checkTreeNode 11 72 13 [2,3,0,12,1,8,0,6,4,7] [] [] t205754 = true := by
  decide +kernel
def t205753 : CertTree := (.conflictDup 0 3 7 10)
theorem t205753_ok : checkTreeNode 11 72 13 [2,3,12,0,1,8,0,6,4,7] [] [] t205753 = true := by
  decide +kernel
def t205752 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t205752_ok : checkTreeNode 11 72 13 [2,3,0,0,1,8,0,6,4,7] [12] [] t205752 = true := by
  decide +kernel
def t205751 : CertTree := (.branch false t219201 [(2,t219202),(5,t219203)])
theorem t205751_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,12,6,4,7] [] [] t205751 = true := by
  dsimp only [t205751, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219201_ok,t219202_ok,t219203_ok]
  decide +kernel
def t205750 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t205750_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,0,6,4,7] [] [] t205750 = true := by
  decide +kernel
def t205749 : CertTree := (.conflictDup 0 3 7 10)
theorem t205749_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,0,6,4,7] [] [] t205749 = true := by
  decide +kernel
def t205748 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t205748_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,0,6,4,7] [12] [] t205748 = true := by
  decide +kernel
def t205747 : CertTree := (.conflictDup 5 7 7 10)
theorem t205747_ok : checkTreeNode 11 72 13 [2,3,11,0,1,7,12,6,4,9] [] [] t205747 = true := by
  decide +kernel
def t205746 : CertTree := (.conflictDup 3 5 8 10)
theorem t205746_ok : checkTreeNode 11 72 13 [2,3,11,12,1,7,0,6,4,9] [] [] t205746 = true := by
  decide +kernel
def t205745 : CertTree := (.dual 30 [(1,p 0xa94730839478c41852082902),(2,p 0xa90730739468a41842082102),(2,p 0x3c73982908),(1,p 0x739c2108)] [])
theorem t205745_ok : checkTreeNode 11 72 13 [2,3,11,0,1,7,0,6,4,9] [12] [] t205745 = true := by
  decide +kernel
def t205744 : CertTree := (.branch false t219198 [(2,t219199),(5,t219200)])
theorem t205744_ok : checkTreeNode 11 72 13 [2,3,0,9,1,0,6,8,4,7] [] [] t205744 = true := by
  dsimp only [t205744, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219198_ok,t219199_ok,t219200_ok]
  decide +kernel
def t205743 : CertTree := (.conflictDup 3 6 7 10)
theorem t205743_ok : checkTreeNode 11 72 13 [2,3,0,8,1,12,6,10,4,7] [] [] t205743 = true := by
  decide +kernel
def t205742 : CertTree := (.conflictDup 2 5 7 10)
theorem t205742_ok : checkTreeNode 11 72 13 [2,3,12,8,1,0,6,10,4,7] [] [] t205742 = true := by
  decide +kernel
def t205741 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t205741_ok : checkTreeNode 11 72 13 [2,3,0,8,1,0,6,10,4,7] [12] [] t205741 = true := by
  decide +kernel
def t205740 : CertTree := (.advance 6 8 t219197)
theorem t205740_ok : checkTreeNode 11 72 13 [2,3,0,9,1,0,6,7,4,8] [] [] t205740 = true := by
  dsimp only [t205740, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t219197_ok]
  decide +kernel
def t180884 : CertTree := (.branch false t205752 [(2,t205753),(3,t205754),(6,t205755)])
theorem t180884_ok : checkTreeNode 11 72 12 [2,3,0,0,1,8,0,6,4,7] [] [] t180884 = true := by
  dsimp only [t180884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205752_ok,t205753_ok,t205754_ok,t205755_ok]
  decide +kernel
def t180883 : CertTree := (.branch false t205748 [(2,t205749),(5,t205750),(6,t205751)])
theorem t180883_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,0,6,4,7] [] [] t180883 = true := by
  dsimp only [t180883, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205748_ok,t205749_ok,t205750_ok,t205751_ok]
  decide +kernel
def t180882 : CertTree := (.conflictDup 4 7 7 10)
theorem t180882_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,11,6,4,9] [] [] t180882 = true := by
  decide +kernel
def t180881 : CertTree := (.conflictDup 3 6 7 10)
theorem t180881_ok : checkTreeNode 11 72 12 [2,3,0,11,1,7,0,6,4,9] [] [] t180881 = true := by
  decide +kernel
def t180880 : CertTree := (.branch false t205745 [(3,t205746),(6,t205747)])
theorem t180880_ok : checkTreeNode 11 72 12 [2,3,11,0,1,7,0,6,4,9] [] [] t180880 = true := by
  dsimp only [t180880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205745_ok,t205746_ok,t205747_ok]
  decide +kernel
def t180879 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t180879_ok : checkTreeNode 11 72 12 [2,3,0,0,1,7,0,6,4,9] [11] [] t180879 = true := by
  decide +kernel
def t180878 : CertTree := (.advance 7 9 t205744)
theorem t180878_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,6,8,4,7] [] [] t180878 = true := by
  dsimp only [t180878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205744_ok]
  decide +kernel
def t180877 : CertTree := (.branch false t205741 [(2,t205742),(5,t205743)])
theorem t180877_ok : checkTreeNode 11 72 12 [2,3,0,8,1,0,6,10,4,7] [] [] t180877 = true := by
  dsimp only [t180877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205741_ok,t205742_ok,t205743_ok]
  decide +kernel
def t180876 : CertTree := (.advance 8 10 t205740)
theorem t180876_ok : checkTreeNode 11 72 12 [2,3,0,9,1,0,6,7,4,8] [] [] t180876 = true := by
  dsimp only [t180876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t205740_ok]
  decide +kernel
def t180875 : CertTree := (.conflictDup 3 5 8 10)
theorem t180875_ok : checkTreeNode 11 72 12 [2,3,0,11,1,6,10,9,4,8] [] [] t180875 = true := by
  decide +kernel
def t180874 : CertTree := (.conflictDup 0 3 5 7)
theorem t180874_ok : checkTreeNode 11 72 12 [2,3,11,0,1,6,10,9,4,8] [] [] t180874 = true := by
  decide +kernel
def t180873 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t180873_ok : checkTreeNode 11 72 12 [2,3,0,0,1,6,10,9,4,8] [11] [] t180873 = true := by
  decide +kernel
def t180872 : CertTree := (.conflictDup 3 5 8 10)
theorem t180872_ok : checkTreeNode 11 72 12 [2,3,0,11,1,6,9,10,4,8] [] [] t180872 = true := by
  decide +kernel
def t180871 : CertTree := (.conflictDup 1 3 7 9)
theorem t180871_ok : checkTreeNode 11 72 12 [2,3,11,0,1,6,9,10,4,8] [] [] t180871 = true := by
  decide +kernel
def t180870 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t180870_ok : checkTreeNode 11 72 12 [2,3,0,0,1,6,9,10,4,8] [11] [] t180870 = true := by
  decide +kernel
def t180869 : CertTree := (.conflictDup 4 6 8 10)
theorem t180869_ok : checkTreeNode 11 72 12 [2,3,0,6,1,11,10,9,4,8] [] [] t180869 = true := by
  decide +kernel
def t180868 : CertTree := (.conflictDup 1 5 7 10)
theorem t180868_ok : checkTreeNode 11 72 12 [2,3,11,6,1,0,10,9,4,8] [] [] t180868 = true := by
  decide +kernel
def t180867 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180867_ok : checkTreeNode 11 72 12 [2,3,0,6,1,0,10,9,4,8] [11] [] t180867 = true := by
  decide +kernel
def t180866 : CertTree := (.conflictDup 4 6 8 10)
theorem t180866_ok : checkTreeNode 11 72 12 [2,3,0,6,1,11,9,10,4,8] [] [] t180866 = true := by
  decide +kernel
def t180865 : CertTree := (.conflictDup 0 4 7 10)
theorem t180865_ok : checkTreeNode 11 72 12 [2,3,11,6,1,0,9,10,4,8] [] [] t180865 = true := by
  decide +kernel
def t180864 : CertTree := (.dual 30 [(1,p 0x548314398834518828c2),(2,p 0x44731431882c418820c2),(2,p 0x1e318a1c318818c2),(1,p 0x318c)] [])
theorem t180864_ok : checkTreeNode 11 72 12 [2,3,0,6,1,0,9,10,4,8] [11] [] t180864 = true := by
  decide +kernel
def t147264 : CertTree := (.advance 8 10 t180884)
theorem t147264_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,0,6,4,7] [] [] t147264 = true := by
  dsimp only [t147264, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180884_ok]
  decide +kernel
def t147263 : CertTree := (.advance 8 10 t180883)
theorem t147263_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,0,6,4,7] [] [] t147263 = true := by
  dsimp only [t147263, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180883_ok]
  decide +kernel
def t147262 : CertTree := (.branch false t180879 [(2,t180880),(3,t180881),(6,t180882)])
theorem t147262_ok : checkTreeNode 11 72 11 [2,3,0,0,1,7,0,6,4,9] [] [] t147262 = true := by
  dsimp only [t147262, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180879_ok,t180880_ok,t180881_ok,t180882_ok]
  decide +kernel
def t147261 : CertTree := (.advance 8 10 t180878)
theorem t147261_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,6,8,4,7] [] [] t147261 = true := by
  dsimp only [t147261, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180878_ok]
  decide +kernel
def t147260 : CertTree := (.conflictDup 5 7 7 9)
theorem t147260_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,6,10,4,7] [] [] t147260 = true := by
  decide +kernel
def t147259 : CertTree := (.conflictDup 3 5 8 10)
theorem t147259_ok : checkTreeNode 11 72 11 [2,3,0,10,1,8,6,0,4,7] [] [] t147259 = true := by
  decide +kernel
def t147258 : CertTree := (.conflictDup 0 3 4 7)
theorem t147258_ok : checkTreeNode 11 72 11 [2,3,10,0,1,8,6,0,4,7] [] [] t147258 = true := by
  decide +kernel
def t147257 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t147257_ok : checkTreeNode 11 72 11 [2,3,0,0,1,8,6,0,4,7] [10] [] t147257 = true := by
  decide +kernel
def t147256 : CertTree := (.advance 8 10 t180877)
theorem t147256_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,6,10,4,7] [] [] t147256 = true := by
  dsimp only [t147256, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180877_ok]
  decide +kernel
def t147255 : CertTree := (.conflictDup 4 6 8 10)
theorem t147255_ok : checkTreeNode 11 72 11 [2,3,0,8,1,10,6,0,4,7] [] [] t147255 = true := by
  decide +kernel
def t147254 : CertTree := (.dual 7 [(1,p 0x54a41c78e62873103186)] [])
theorem t147254_ok : checkTreeNode 11 72 11 [2,3,10,8,1,0,6,0,4,7] [] [] t147254 = true := by
  decide +kernel
def t147253 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t147253_ok : checkTreeNode 11 72 11 [2,3,0,8,1,0,6,0,4,7] [10] [] t147253 = true := by
  decide +kernel
def t147252 : CertTree := (.advance 7 9 t180876)
theorem t147252_ok : checkTreeNode 11 72 11 [2,3,0,9,1,0,6,7,4,8] [] [] t147252 = true := by
  dsimp only [t147252, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180876_ok]
  decide +kernel
def t147251 : CertTree := (.branch false t180873 [(2,t180874),(3,t180875)])
theorem t147251_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,10,9,4,8] [] [] t147251 = true := by
  dsimp only [t147251, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180873_ok,t180874_ok,t180875_ok]
  decide +kernel
def t147250 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t147250_ok : checkTreeNode 11 72 11 [2,3,0,10,1,6,0,9,4,8] [] [] t147250 = true := by
  decide +kernel
def t147249 : CertTree := (.conflictDup 1 3 7 9)
theorem t147249_ok : checkTreeNode 11 72 11 [2,3,10,0,1,6,0,9,4,8] [] [] t147249 = true := by
  decide +kernel
def t147248 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147248_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,0,9,4,8] [10] [] t147248 = true := by
  decide +kernel
def t147247 : CertTree := (.branch false t180870 [(2,t180871),(3,t180872)])
theorem t147247_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,9,10,4,8] [] [] t147247 = true := by
  dsimp only [t147247, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180870_ok,t180871_ok,t180872_ok]
  decide +kernel
def t147246 : CertTree := (.dual 14 [(1,p 0x15290714830a4144a083c718830c2)] [])
theorem t147246_ok : checkTreeNode 11 72 11 [2,3,0,10,1,6,9,0,4,8] [] [] t147246 = true := by
  decide +kernel
def t147245 : CertTree := (.conflictDup 0 3 5 7)
theorem t147245_ok : checkTreeNode 11 72 11 [2,3,10,0,1,6,9,0,4,8] [] [] t147245 = true := by
  decide +kernel
def t147244 : CertTree := (.dual 30 [(1,p 0x2a520e290610828f34518828c2),(2,p 0x15290710830d2c418820c2),(2,p 0x14840b1c318818c2),(1,p 0x2108)] [])
theorem t147244_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,9,0,4,8] [10] [] t147244 = true := by
  decide +kernel
def t147243 : CertTree := (.dual 9997 [(571,p 0xf34618830c2),(858,p 0xd1c318818c2),(285,p 0xe18c4)] [])
theorem t147243_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,10,8,4,9] [] [] t147243 = true := by
  decide +kernel
def t147242 : CertTree := (.dual 1 [(1,p 0x739c18c6)] [])
theorem t147242_ok : checkTreeNode 11 72 11 [2,3,0,10,1,6,0,8,4,9] [] [] t147242 = true := by
  decide +kernel
def t147241 : CertTree := (.conflictDup 1 3 8 10)
theorem t147241_ok : checkTreeNode 11 72 11 [2,3,10,0,1,6,0,8,4,9] [] [] t147241 = true := by
  decide +kernel
def t147240 : CertTree := (.dual 30 [(1,p 0x1528e610728f34518828c2),(2,p 0x1520e60e728d2c418820c2),(2,p 0x78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t147240_ok : checkTreeNode 11 72 11 [2,3,0,0,1,6,0,8,4,9] [10] [] t147240 = true := by
  decide +kernel
def t147239 : CertTree := (.branch false t180867 [(2,t180868),(5,t180869)])
theorem t147239_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,10,9,4,8] [] [] t147239 = true := by
  dsimp only [t147239, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180867_ok,t180868_ok,t180869_ok]
  decide +kernel
def t147238 : CertTree := (.dual 10 [(1,p 0x4c739839ca34518828c2),(5,p 0x39ce)] [])
theorem t147238_ok : checkTreeNode 11 72 11 [2,3,0,6,1,10,0,9,4,8] [] [] t147238 = true := by
  decide +kernel
def t147237 : CertTree := (.conflictDup 0 4 7 10)
theorem t147237_ok : checkTreeNode 11 72 11 [2,3,10,6,1,0,0,9,4,8] [] [] t147237 = true := by
  decide +kernel
def t147236 : CertTree := (.dual 30 [(1,p 0x15548314398834518828c2),(2,p 0x1544731431882c418820c2),(2,p 0x79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t147236_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,0,9,4,8] [10] [] t147236 = true := by
  decide +kernel
def t147235 : CertTree := (.branch false t180864 [(2,t180865),(5,t180866)])
theorem t147235_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,9,10,4,8] [] [] t147235 = true := by
  dsimp only [t147235, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t180864_ok,t180865_ok,t180866_ok]
  decide +kernel
def t147234 : CertTree := (.dual 9997 [(833,p 0xa9483894184a0a34618830c2),(1667,p 0x4210)] [])
theorem t147234_ok : checkTreeNode 11 72 11 [2,3,0,6,1,10,9,0,4,8] [] [] t147234 = true := by
  decide +kernel
def t147233 : CertTree := (.dual 30 [(1,p 0x54a41ca9062873103186),(2,p 0x2a520e4473143188),(2,p 0x29081e318a),(1,p 0x318c)] [])
theorem t147233_ok : checkTreeNode 11 72 11 [2,3,10,6,1,0,9,0,4,8] [] [] t147233 = true := by
  decide +kernel
def t147232 : CertTree := (.dual 30 [(1,p 0x2a520e548314398834518828c2),(2,p 0x2a520e44731431882c418820c2),(2,p 0x29081e318a1c318818c2),(1,p 0x318c)] [])
theorem t147232_ok : checkTreeNode 11 72 11 [2,3,0,6,1,0,9,0,4,8] [10] [] t147232 = true := by
  decide +kernel
def t107992 : CertTree := (.conflictDup 5 7 7 10)
theorem t107992_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,8,6,4,7] [] [] t107992 = true := by
  decide +kernel
def t107991 : CertTree := (.conflictDup 3 5 7 9)
theorem t107991_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,8,6,4,7] [] [] t107991 = true := by
  decide +kernel
def t107990 : CertTree := (.conflictDup 0 3 6 8)
theorem t107990_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,8,6,4,7] [] [] t107990 = true := by
  decide +kernel
def t107989 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107989_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,8,6,4,7] [9] [] t107989 = true := by
  decide +kernel
def t107988 : CertTree := (.advance 7 9 t147264)
theorem t107988_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,0,6,4,7] [] [] t107988 = true := by
  dsimp only [t107988, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147264_ok]
  decide +kernel
def t107987 : CertTree := (.advance 7 9 t147263)
theorem t107987_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,0,6,4,7] [] [] t107987 = true := by
  dsimp only [t107987, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147263_ok]
  decide +kernel
def t107986 : CertTree := (.conflictDup 4 6 7 9)
theorem t107986_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,7,6,4,8] [] [] t107986 = true := by
  decide +kernel
def t107985 : CertTree := (.conflictDup 3 5 7 9)
theorem t107985_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,7,6,4,8] [] [] t107985 = true := by
  decide +kernel
def t107984 : CertTree := (.conflictDup 1 3 8 10)
theorem t107984_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,7,6,4,8] [] [] t107984 = true := by
  decide +kernel
def t107983 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107983_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,7,6,4,8] [9] [] t107983 = true := by
  decide +kernel
def t107982 : CertTree := (.advance 7 9 t147262)
theorem t107982_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,6,4,9] [] [] t107982 = true := by
  dsimp only [t107982, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147262_ok]
  decide +kernel
def t107981 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t107981_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,9,6,4,0] [] [] t107981 = true := by
  decide +kernel
def t107980 : CertTree := (.conflictDup 3 5 7 9)
theorem t107980_ok : checkTreeNode 11 72 10 [2,3,0,9,1,7,0,6,4,0] [] [] t107980 = true := by
  decide +kernel
def t107979 : CertTree := (.dual 9996 [(714,p 0xa94a48a520a94730a39478e41862083102),(715,p 0x2a5292),(3571,p 0x5294)] [])
theorem t107979_ok : checkTreeNode 11 72 10 [2,3,9,0,1,7,0,6,4,0] [] [] t107979 = true := by
  decide +kernel
def t107978 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t107978_ok : checkTreeNode 11 72 10 [2,3,0,0,1,7,0,6,4,0] [9] [] t107978 = true := by
  decide +kernel
def t107977 : CertTree := (.dual 2 [(1,p 0x58e18c4)] [])
theorem t107977_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,6,8,4,7] [] [] t107977 = true := by
  decide +kernel
def t107976 : CertTree := (.advance 3 5 t147261)
theorem t107976_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,6,8,4,7] [] [] t107976 = true := by
  dsimp only [t107976, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147261_ok]
  decide +kernel
def t107975 : CertTree := (.conflictDup 1 3 7 9)
theorem t107975_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,6,8,4,7] [] [] t107975 = true := by
  decide +kernel
def t107974 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107974_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,6,8,4,7] [9] [] t107974 = true := by
  decide +kernel
def t107973 : CertTree := (.branch false t147257 [(2,t147258),(3,t147259),(7,t147260)])
theorem t107973_ok : checkTreeNode 11 72 10 [2,3,0,0,1,8,6,0,4,7] [] [] t107973 = true := by
  dsimp only [t107973, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147257_ok,t147258_ok,t147259_ok,t147260_ok]
  decide +kernel
def t107972 : CertTree := (.branch false t147253 [(2,t147254),(5,t147255),(7,t147256)])
theorem t107972_ok : checkTreeNode 11 72 10 [2,3,0,8,1,0,6,0,4,7] [] [] t107972 = true := by
  dsimp only [t107972, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147253_ok,t147254_ok,t147255_ok,t147256_ok]
  decide +kernel
def t107971 : CertTree := (.dual 30 [(1,p 0xf34518828c2),(2,p 0xd2c418820c2),(2,p 0xb1c318818c2),(1,p 0x2108)] [])
theorem t107971_ok : checkTreeNode 11 72 10 [2,3,0,0,1,9,6,7,4,8] [] [] t107971 = true := by
  decide +kernel
def t107970 : CertTree := (.advance 3 5 t147252)
theorem t107970_ok : checkTreeNode 11 72 10 [2,3,0,9,1,0,6,7,4,8] [] [] t107970 = true := by
  dsimp only [t107970, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147252_ok]
  decide +kernel
def t107969 : CertTree := (.conflictDup 1 3 8 10)
theorem t107969_ok : checkTreeNode 11 72 10 [2,3,9,0,1,0,6,7,4,8] [] [] t107969 = true := by
  decide +kernel
def t107968 : CertTree := (.dual 30 [(1,p 0xa90628f34518828c2),(2,p 0x88e628d2c418820c2),(2,p 0x78c628b1c318818c2),(1,p 0x63182108)] [])
theorem t107968_ok : checkTreeNode 11 72 10 [2,3,0,0,1,0,6,7,4,8] [9] [] t107968 = true := by
  decide +kernel
def t107967 : CertTree := (.branch false t147248 [(2,t147249),(3,t147250),(6,t147251)])
theorem t107967_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,0,9,4,8] [] [] t107967 = true := by
  dsimp only [t107967, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147248_ok,t147249_ok,t147250_ok,t147251_ok]
  decide +kernel
def t107966 : CertTree := (.branch false t147244 [(2,t147245),(3,t147246),(7,t147247)])
theorem t107966_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,9,0,4,8] [] [] t107966 = true := by
  dsimp only [t107966, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147244_ok,t147245_ok,t147246_ok,t147247_ok]
  decide +kernel
def t107965 : CertTree := (.dual 12 [(1,p 0x2aa92730939441c834618830c2)] [])
theorem t107965_ok : checkTreeNode 11 72 10 [2,3,0,9,1,6,0,0,4,8] [] [] t107965 = true := by
  decide +kernel
def t107964 : CertTree := (.conflictDup 1 3 8 10)
theorem t107964_ok : checkTreeNode 11 72 10 [2,3,9,0,1,6,0,0,4,8] [] [] t107964 = true := by
  decide +kernel
def t107963 : CertTree := (.dual 30 [(1,p 0x55528e610728f34518828c2),(2,p 0x55520e60e728d2c418820c2),(2,p 0x2a78e730b1c318818c2),(1,p 0x739c2108)] [])
theorem t107963_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,0,0,4,8] [9] [] t107963 = true := by
  decide +kernel
def t107962 : CertTree := (.branch false t147240 [(2,t147241),(3,t147242),(6,t147243)])
theorem t107962_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,0,8,4,9] [] [] t107962 = true := by
  dsimp only [t107962, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147240_ok,t147241_ok,t147242_ok,t147243_ok]
  decide +kernel
def t107961 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t107961_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,9,8,4,0] [] [] t107961 = true := by
  decide +kernel
def t107960 : CertTree := (.dual 9997 [(571,p 0xa94a48a520a94730a39439c834618830c2),(858,p 0x54a52452903c739839ca1c318818c2),(285,p 0x1529490e18c4),(3143,p 0x5294)] [])
theorem t107960_ok : checkTreeNode 11 72 10 [2,3,0,9,1,6,0,8,4,0] [] [] t107960 = true := by
  decide +kernel
def t107959 : CertTree := (.conflictDup 1 3 7 9)
theorem t107959_ok : checkTreeNode 11 72 10 [2,3,9,0,1,6,0,8,4,0] [] [] t107959 = true := by
  decide +kernel
def t107958 : CertTree := (.dual 30 [(1,p 0x15294914a41528e610728f34518828c2),(2,p 0x15294914a41520e60e728d2c418820c2),(2,p 0xa94a48a52078e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t107958_ok : checkTreeNode 11 72 10 [2,3,0,0,1,6,0,8,4,0] [9] [] t107958 = true := by
  decide +kernel
def t107957 : CertTree := (.branch false t147236 [(2,t147237),(5,t147238),(6,t147239)])
theorem t107957_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,0,9,4,8] [] [] t107957 = true := by
  dsimp only [t107957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147236_ok,t147237_ok,t147238_ok,t147239_ok]
  decide +kernel
def t107956 : CertTree := (.branch false t147232 [(2,t147233),(5,t147234),(7,t147235)])
theorem t107956_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,9,0,4,8] [] [] t107956 = true := by
  dsimp only [t107956, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t147232_ok,t147233_ok,t147234_ok,t147235_ok]
  decide +kernel
def t107955 : CertTree := (.dual 11 [(1,p 0x2aa90730739439c834618828c2),(3,p 0x2239ce),(1,p 0x4210)] [])
theorem t107955_ok : checkTreeNode 11 72 10 [2,3,0,6,1,9,0,0,4,8] [] [] t107955 = true := by
  decide +kernel
def t107954 : CertTree := (.conflictDup 1 3 8 10)
theorem t107954_ok : checkTreeNode 11 72 10 [2,3,9,6,1,0,0,0,4,8] [] [] t107954 = true := by
  decide +kernel
def t107953 : CertTree := (.dual 30 [(1,p 0x555548314398834518828c2),(2,p 0x55544731431882c418820c2),(2,p 0x2a79e318a1c318818c2),(1,p 0x1e318c)] [])
theorem t107953_ok : checkTreeNode 11 72 10 [2,3,0,6,1,0,0,0,4,8] [9] [] t107953 = true := by
  decide +kernel
def t68557 : CertTree := (.branch false t107989 [(2,t107990),(3,t107991),(5,t107992)])
theorem t68557_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,8,6,4,7] [] [] t68557 = true := by
  dsimp only [t68557, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107989_ok,t107990_ok,t107991_ok,t107992_ok]
  decide +kernel
def t68556 : CertTree := (.advance 4 6 t107988)
theorem t68556_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,0,6,4,7] [] [] t68556 = true := by
  dsimp only [t68556, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107988_ok]
  decide +kernel
def t68555 : CertTree := (.advance 3 5 t107987)
theorem t68555_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,0,6,4,7] [] [] t68555 = true := by
  dsimp only [t68555, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107987_ok]
  decide +kernel
def t68554 : CertTree := (.conflictDup 1 3 8 10)
theorem t68554_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,0,6,4,7] [] [] t68554 = true := by
  decide +kernel
def t68553 : CertTree := (.dual 30 [(1,p 0x2aa90628f34518828c2),(2,p 0x2a88e628d2c418820c2),(2,p 0x1e78c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t68553_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,0,6,4,7] [8] [] t68553 = true := by
  decide +kernel
def t68552 : CertTree := (.branch false t107983 [(2,t107984),(3,t107985),(5,t107986)])
theorem t68552_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,6,4,8] [] [] t68552 = true := by
  dsimp only [t68552, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107983_ok,t107984_ok,t107985_ok,t107986_ok]
  decide +kernel
def t68551 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t68551_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,7,6,4,0] [] [] t68551 = true := by
  decide +kernel
def t68550 : CertTree := (.dual 10 [(1,p 0xa94a48a520528e4c931439882c518828c2),(6,p 0x5294)] [])
theorem t68550_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,7,6,4,0] [] [] t68550 = true := by
  decide +kernel
def t68549 : CertTree := (.conflictDup 0 3 6 8)
theorem t68549_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,7,6,4,0] [] [] t68549 = true := by
  decide +kernel
def t68548 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68548_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,7,6,4,0] [8] [] t68548 = true := by
  decide +kernel
def t68547 : CertTree := (.branch false t107978 [(2,t107979),(3,t107980),(6,t107981),(9,t107982)])
theorem t68547_ok : checkTreeNode 11 72 9 [2,3,0,0,1,7,0,6,4,0] [] [] t68547 = true := by
  dsimp only [t68547, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107978_ok,t107979_ok,t107980_ok,t107981_ok,t107982_ok]
  decide +kernel
def t68546 : CertTree := (.branch false t107974 [(2,t107975),(3,t107976),(5,t107977)])
theorem t68546_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,8,4,7] [] [] t68546 = true := by
  dsimp only [t68546, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107974_ok,t107975_ok,t107976_ok,t107977_ok]
  decide +kernel
def t68545 : CertTree := (.advance 4 6 t107973)
theorem t68545_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,6,0,4,7] [] [] t68545 = true := by
  dsimp only [t68545, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107973_ok]
  decide +kernel
def t68544 : CertTree := (.advance 3 5 t107972)
theorem t68544_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,6,0,4,7] [] [] t68544 = true := by
  dsimp only [t68544, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107972_ok]
  decide +kernel
def t68543 : CertTree := (.conflictDup 1 3 8 10)
theorem t68543_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,6,0,4,7] [] [] t68543 = true := by
  decide +kernel
def t68542 : CertTree := (.dual 30 [(1,p 0x54a41ca90628f34518828c2),(2,p 0x54a41c88e628d2c418820c2),(2,p 0xa42078c628b1c318818c2),(1,p 0x63182108)] [])
theorem t68542_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,0,4,7] [8] [] t68542 = true := by
  decide +kernel
def t68541 : CertTree := (.branch false t107968 [(2,t107969),(3,t107970),(5,t107971)])
theorem t68541_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,7,4,8] [] [] t68541 = true := by
  dsimp only [t68541, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107968_ok,t107969_ok,t107970_ok,t107971_ok]
  decide +kernel
def t68540 : CertTree := (.dual 30 [(1,p 0x54a5245290294714a30f34518828c2),(2,p 0x2a5292294814a38d2c418820c2),(2,p 0x15294914a40b1c318818c2),(1,p 0x54a5242108),(9,p 0x5294)] [])
theorem t68540_ok : checkTreeNode 11 72 9 [2,3,0,0,1,8,6,7,4,0] [] [] t68540 = true := by
  decide +kernel
def t68539 : CertTree := (.dual 10 [(1,p 0xa94a48a520528e4c931439882c518828c2),(6,p 0x5294)] [])
theorem t68539_ok : checkTreeNode 11 72 9 [2,3,0,8,1,0,6,7,4,0] [] [] t68539 = true := by
  decide +kernel
def t68538 : CertTree := (.conflictDup 1 3 7 9)
theorem t68538_ok : checkTreeNode 11 72 9 [2,3,8,0,1,0,6,7,4,0] [] [] t68538 = true := by
  decide +kernel
def t68537 : CertTree := (.dual 30 [(1,p 0x15294914a40a51ca90628f34518828c2),(2,p 0x15294914a40a51c88e628d2c418820c2),(2,p 0xa94a48a52078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68537_ok : checkTreeNode 11 72 9 [2,3,0,0,1,0,6,7,4,0] [8] [] t68537 = true := by
  decide +kernel
def t68536 : CertTree := (.conflictDup 0 3 8 10)
theorem t68536_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,6,0,4,8] [] [] t68536 = true := by
  decide +kernel
def t68535 : CertTree := (.conflictDup 0 3 7 9)
theorem t68535_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,6,8,4,0] [] [] t68535 = true := by
  decide +kernel
def t68534 : CertTree := (.dual 10006 [(556,p 0xa94a495290714830a41488c41862083102),(555,p 0x2a52924c841c2908),(556,p 0xa94a4894202908)] [])
theorem t68534_ok : checkTreeNode 11 72 9 [2,3,7,0,1,8,6,0,4,0] [] [] t68534 = true := by
  decide +kernel
def t68533 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca9062873103186),(2,p 0x1529492a520e4473143188),(2,p 0x2a529229081e318a),(1,p 0x54a524318c),(9,p 0x5294)] [])
theorem t68533_ok : checkTreeNode 11 72 9 [2,3,7,8,1,0,6,0,4,0] [] [] t68533 = true := by
  decide +kernel
def t68532 : CertTree := (.dual 30 [(1,p 0x1529492a520e54831478c41852082902),(2,p 0x1529492a520e44731468a41842082102),(2,p 0x54a52452103c63142908),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t68532_ok : checkTreeNode 11 72 9 [2,3,7,0,1,0,6,0,4,0] [8] [] t68532 = true := by
  decide +kernel
def t68531 : CertTree := (.branch false t107963 [(2,t107964),(3,t107965),(6,t107966),(7,t107967)])
theorem t68531_ok : checkTreeNode 11 72 9 [2,3,0,0,1,6,0,0,4,8] [] [] t68531 = true := by
  dsimp only [t68531, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107963_ok,t107964_ok,t107965_ok,t107966_ok,t107967_ok]
  decide +kernel
def t68530 : CertTree := (.branch false t107958 [(2,t107959),(3,t107960),(6,t107961),(9,t107962)])
theorem t68530_ok : checkTreeNode 11 72 9 [2,3,0,0,1,6,0,8,4,0] [] [] t68530 = true := by
  dsimp only [t68530, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107958_ok,t107959_ok,t107960_ok,t107961_ok,t107962_ok]
  decide +kernel
def t68529 : CertTree := (.dual 10006 [(556,p 0x1529492a520e290614829134618830c2),(555,p 0x54a524990838b1c318818c2),(556,p 0x15294912840b1c318818c2)] [])
theorem t68529_ok : checkTreeNode 11 72 9 [2,3,0,0,1,6,8,0,4,0] [] [] t68529 = true := by
  decide +kernel
def t68528 : CertTree := (.dual 9997 [(571,p 0x1529492aa94730a39439c834618830c2),(858,p 0xa94a4953c739839ca1c318818c2),(285,p 0x2a529221080e18c4),(286,p 0xa5284210),(2857,p 0x5294)] [])
theorem t68528_ok : checkTreeNode 11 72 9 [2,3,0,8,1,6,0,0,4,0] [] [] t68528 = true := by
  decide +kernel
def t68527 : CertTree := (.dual 9997 [(370,p 0x1529492aa92730939478c41862083102),(1111,p 0x1529492688e73073942908),(1482,p 0x2a52924c739c2908)] [])
theorem t68527_ok : checkTreeNode 11 72 9 [2,3,8,0,1,6,0,0,4,0] [] [] t68527 = true := by
  decide +kernel
def t68526 : CertTree := (.dual 30 [(1,p 0x2a529255528e610728f34518828c2),(2,p 0x2a529255520e60e728d2c418820c2),(2,p 0x1529492a78e730b1c318818c2),(1,p 0xa94a48739c2108),(9,p 0x5294)] [])
theorem t68526_ok : checkTreeNode 11 72 9 [2,3,0,0,1,6,0,0,4,0] [8] [] t68526 = true := by
  decide +kernel
def t68525 : CertTree := (.branch false t107953 [(2,t107954),(5,t107955),(6,t107956),(7,t107957)])
theorem t68525_ok : checkTreeNode 11 72 9 [2,3,0,6,1,0,0,0,4,8] [] [] t68525 = true := by
  dsimp only [t68525, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t107953_ok,t107954_ok,t107955_ok,t107956_ok,t107957_ok]
  decide +kernel
def t68524 : CertTree := (.dual 10002 [(645,p 0x15294914a4154c9314418834618828c2),(323,p 0x15294914a4133c731431882c518828c2),(645,p 0xa52839ce)] [])
theorem t68524_ok : checkTreeNode 11 72 9 [2,3,0,6,1,0,0,8,4,0] [] [] t68524 = true := by
  decide +kernel
def t68523 : CertTree := (.dual 5000 [(345,p 0x1529492a520e4c9314418834518828c2),(172,p 0x1529492a4a0e3c731431882c518828c2),(345,p 0xa5284210)] [])
theorem t68523_ok : checkTreeNode 11 72 9 [2,3,0,6,1,0,8,0,4,0] [] [] t68523 = true := by
  decide +kernel
def t68522 : CertTree := (.dual 10002 [(370,p 0x1529492aa92730839441c834618830c2),(618,p 0x1529492aa90730739439c82c518828c2),(308,p 0x1529492639ce),(679,p 0x1529492239ce),(62,p 0x54a5244210),(617,p 0xa5284210),(679,p 0x5294)] [])
theorem t68522_ok : checkTreeNode 11 72 9 [2,3,0,6,1,8,0,0,4,0] [] [] t68522 = true := by
  decide +kernel
def t68521 : CertTree := (.dual 30 [(1,p 0x54a524aaaa9062873103186),(2,p 0x2a52925554473143188),(2,p 0x1529492a79e318a),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t68521_ok : checkTreeNode 11 72 9 [2,3,8,6,1,0,0,0,4,0] [] [] t68521 = true := by
  decide +kernel
def t68520 : CertTree := (.dual 30 [(1,p 0x2a5292555548314398834518828c2),(2,p 0x2a529255544731431882c418820c2),(2,p 0x1529492a79e318a1c318818c2),(1,p 0x1529491e318c),(9,p 0x5294)] [])
theorem t68520_ok : checkTreeNode 11 72 9 [2,3,0,6,1,0,0,0,4,0] [8] [] t68520 = true := by
  decide +kernel
def t36891 : CertTree := (.branch false t68553 [(2,t68554),(3,t68555),(5,t68556),(6,t68557)])
theorem t36891_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,6,4,7] [] [] t36891 = true := by
  dsimp only [t36891, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68553_ok,t68554_ok,t68555_ok,t68556_ok,t68557_ok]
  decide +kernel
def t36890 : CertTree := (.branch false t68548 [(2,t68549),(3,t68550),(5,t68551),(9,t68552)])
theorem t36890_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,7,6,4,0] [] [] t36890 = true := by
  dsimp only [t36890, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68548_ok,t68549_ok,t68550_ok,t68551_ok,t68552_ok]
  decide +kernel
def t36889 : CertTree := (.advance 4 6 t68547)
theorem t36889_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,0,6,4,0] [] [] t36889 = true := by
  dsimp only [t36889, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68547_ok]
  decide +kernel
def t36888 : CertTree := (.dual 3333 [(272,p 0x15294914a4154c9314398834518828c2),(68,p 0x15294914a4133c731431882c518828c2),(2041,p 0x5294)] [])
theorem t36888_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,0,6,4,0] [] [] t36888 = true := by
  decide +kernel
def t36887 : CertTree := (.conflictDup 1 3 7 9)
theorem t36887_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,0,6,4,0] [] [] t36887 = true := by
  decide +kernel
def t36886 : CertTree := (.dual 30 [(1,p 0x2a529229482aa90628f34518828c2),(2,p 0x2a529229482a88e628d2c418820c2),(2,p 0x2a529229481e78c628b1c318818c2),(1,p 0x2a52923c63182108),(9,p 0x5294)] [])
theorem t36886_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,0,6,4,0] [7] [] t36886 = true := by
  decide +kernel
def t36885 : CertTree := (.branch false t68542 [(2,t68543),(3,t68544),(5,t68545),(7,t68546)])
theorem t36885_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,6,0,4,7] [] [] t36885 = true := by
  dsimp only [t36885, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68542_ok,t68543_ok,t68544_ok,t68545_ok,t68546_ok]
  decide +kernel
def t36884 : CertTree := (.branch false t68537 [(2,t68538),(3,t68539),(5,t68540),(9,t68541)])
theorem t36884_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,6,7,4,0] [] [] t36884 = true := by
  dsimp only [t36884, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68537_ok,t68538_ok,t68539_ok,t68540_ok,t68541_ok]
  decide +kernel
def t36883 : CertTree := (.dual 10000 [(909,p 0x1529492a520e250612828f34518828c2),(303,p 0x15294926420e1c318818c2),(5758,p 0x5294)] [])
theorem t36883_ok : checkTreeNode 11 72 8 [2,3,0,0,1,7,6,0,4,0] [] [] t36883 = true := by
  decide +kernel
def t36882 : CertTree := (.dual 10000 [(889,p 0x1529492a520e4c931439882c518828c2),(222,p 0x1529492a4a0e3c731431882c518828c2),(5778,p 0x5294)] [])
theorem t36882_ok : checkTreeNode 11 72 8 [2,3,0,7,1,0,6,0,4,0] [] [] t36882 = true := by
  decide +kernel
def t36881 : CertTree := (.branch false t68532 [(3,t68533),(5,t68534),(7,t68535),(9,t68536)])
theorem t36881_ok : checkTreeNode 11 72 8 [2,3,7,0,1,0,6,0,4,0] [] [] t36881 = true := by
  dsimp only [t36881, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68532_ok,t68533_ok,t68534_ok,t68535_ok,t68536_ok]
  decide +kernel
def t36880 : CertTree := (.dual 30 [(1,p 0x2a529254a41ca90628f34518828c2),(2,p 0x2a529254a41c88e628d2c418820c2),(2,p 0xa94a48a42078c628b1c318818c2),(1,p 0xa94a4863182108),(9,p 0x5294)] [])
theorem t36880_ok : checkTreeNode 11 72 8 [2,3,0,0,1,0,6,0,4,0] [7] [] t36880 = true := by
  decide +kernel
def t36879 : CertTree := (.branch false t68526 [(2,t68527),(3,t68528),(6,t68529),(7,t68530),(9,t68531)])
theorem t36879_ok : checkTreeNode 11 72 8 [2,3,0,0,1,6,0,0,4,0] [] [] t36879 = true := by
  dsimp only [t36879, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68526_ok,t68527_ok,t68528_ok,t68529_ok,t68530_ok,t68531_ok]
  decide +kernel
def t36878 : CertTree := (.branch false t68520 [(2,t68521),(5,t68522),(6,t68523),(7,t68524),(9,t68525)])
theorem t36878_ok : checkTreeNode 11 72 8 [2,3,0,6,1,0,0,0,4,0] [] [] t36878 = true := by
  dsimp only [t36878, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t68520_ok,t68521_ok,t68522_ok,t68523_ok,t68524_ok,t68525_ok]
  decide +kernel
def t17177 : CertTree := (.branch false t36886 [(2,t36887),(3,t36888),(5,t36889),(6,t36890),(9,t36891)])
theorem t17177_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,0,6,4,0] [] [] t17177 = true := by
  dsimp only [t17177, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36886_ok,t36887_ok,t36888_ok,t36889_ok,t36890_ok,t36891_ok]
  decide +kernel
def t17176 : CertTree := (.branch false t36880 [(2,t36881),(3,t36882),(5,t36883),(7,t36884),(9,t36885)])
theorem t17176_ok : checkTreeNode 11 72 7 [2,3,0,0,1,0,6,0,4,0] [] [] t17176 = true := by
  dsimp only [t17176, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36880_ok,t36881_ok,t36882_ok,t36883_ok,t36884_ok,t36885_ok]
  decide +kernel
def t17175 : CertTree := (.advance 4 6 t36879)
theorem t17175_ok : checkTreeNode 11 72 7 [2,3,0,0,1,6,0,0,4,0] [] [] t17175 = true := by
  dsimp only [t17175, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36879_ok]
  decide +kernel
def t17174 : CertTree := (.advance 3 5 t36878)
theorem t17174_ok : checkTreeNode 11 72 7 [2,3,0,6,1,0,0,0,4,0] [] [] t17174 = true := by
  dsimp only [t17174, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t36878_ok]
  decide +kernel
end Pure11L72
