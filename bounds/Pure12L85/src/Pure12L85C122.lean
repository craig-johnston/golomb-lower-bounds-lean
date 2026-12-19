import Pure12L85C0

set_option maxRecDepth 120000
set_option maxHeartbeats 16000000

namespace Pure12L85
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Core
open LeapsInBounds.Proofs.GolombShiftedPolymatroid.Bridge
open LeapsInBounds.Golomb
def t210908 : CertTree := (.conflictDup 5 7 8 10)
theorem t210908_ok : checkTreeNode 12 85 17 [2,7,6,0,1,11,10,4,16,5,3] [] [] t210908 = true := by
  decide +kernel
def t210907 : CertTree := (.conflictDup 2 4 4 7)
theorem t210907_ok : checkTreeNode 12 85 17 [2,7,6,16,1,11,10,4,0,5,3] [] [] t210907 = true := by
  decide +kernel
def t210906 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210906_ok : checkTreeNode 12 85 17 [2,7,6,0,1,11,10,4,0,5,3] [16] [] t210906 = true := by
  decide +kernel
def t210905 : CertTree := (.conflictDup 5 8 8 11)
theorem t210905_ok : checkTreeNode 12 85 17 [2,5,8,0,1,11,10,4,16,6,3] [] [] t210905 = true := by
  decide +kernel
def t210904 : CertTree := (.conflictDup 2 5 5 8)
theorem t210904_ok : checkTreeNode 12 85 17 [2,5,8,16,1,11,10,4,0,6,3] [] [] t210904 = true := by
  decide +kernel
def t210903 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t210903_ok : checkTreeNode 12 85 17 [2,5,8,0,1,11,10,4,0,6,3] [16] [] t210903 = true := by
  decide +kernel
def t210166 : CertTree := (.branch false t210906 [(3,t210907),(8,t210908)])
theorem t210166_ok : checkTreeNode 12 85 16 [2,7,6,0,1,11,10,4,0,5,3] [] [] t210166 = true := by
  dsimp only [t210166, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210906_ok,t210907_ok,t210908_ok]
  decide +kernel
def t210165 : CertTree := (.branch false t210903 [(3,t210904),(8,t210905)])
theorem t210165_ok : checkTreeNode 12 85 16 [2,5,8,0,1,11,10,4,0,6,3] [] [] t210165 = true := by
  dsimp only [t210165, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210903_ok,t210904_ok,t210905_ok]
  decide +kernel
def t207880 : CertTree := (.advance 0 3 t210166)
theorem t207880_ok : checkTreeNode 12 85 15 [2,7,6,0,1,11,10,4,0,5,3] [] [] t207880 = true := by
  dsimp only [t207880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210166_ok]
  decide +kernel
def t207879 : CertTree := (.conflictDup 5 7 7 11)
theorem t207879_ok : checkTreeNode 12 85 15 [2,7,6,0,1,10,14,4,12,5,3] [] [] t207879 = true := by
  decide +kernel
def t207878 : CertTree := (.conflictDup 2 4 8 11)
theorem t207878_ok : checkTreeNode 12 85 15 [2,7,6,14,1,10,0,4,12,5,3] [] [] t207878 = true := by
  decide +kernel
def t207877 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207877_ok : checkTreeNode 12 85 15 [2,7,6,0,1,10,0,4,12,5,3] [14] [] t207877 = true := by
  decide +kernel
def t207876 : CertTree := (.conflictDup 5 7 8 11)
theorem t207876_ok : checkTreeNode 12 85 15 [2,7,6,0,1,10,12,4,14,5,3] [] [] t207876 = true := by
  decide +kernel
def t207875 : CertTree := (.conflictDup 1 4 4 8)
theorem t207875_ok : checkTreeNode 12 85 15 [2,7,6,14,1,10,12,4,0,5,3] [] [] t207875 = true := by
  decide +kernel
def t207874 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207874_ok : checkTreeNode 12 85 15 [2,7,6,0,1,10,12,4,0,5,3] [14] [] t207874 = true := by
  decide +kernel
def t207873 : CertTree := (.advance 0 3 t210165)
theorem t207873_ok : checkTreeNode 12 85 15 [2,5,8,0,1,11,10,4,0,6,3] [] [] t207873 = true := by
  dsimp only [t207873, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t210165_ok]
  decide +kernel
def t207872 : CertTree := (.conflictDup 6 8 8 10)
theorem t207872_ok : checkTreeNode 12 85 15 [2,5,8,0,1,10,14,4,12,6,3] [] [] t207872 = true := by
  decide +kernel
def t207871 : CertTree := (.conflictDup 3 6 7 11)
theorem t207871_ok : checkTreeNode 12 85 15 [2,5,8,14,1,10,0,4,12,6,3] [] [] t207871 = true := by
  decide +kernel
def t207870 : CertTree := (.dual 48 [(2,p 0xb92730839478c41852082902),(1,p 0x990730739468a41842082102),(2,p 0x890730739468841842082102),(3,p 0x4473982908),(1,p 0x739c2108)] [])
theorem t207870_ok : checkTreeNode 12 85 15 [2,5,8,0,1,10,0,4,12,6,3] [14] [] t207870 = true := by
  decide +kernel
def t207869 : CertTree := (.conflictDup 4 7 8 11)
theorem t207869_ok : checkTreeNode 12 85 15 [2,5,8,0,1,10,12,4,14,6,3] [] [] t207869 = true := by
  decide +kernel
def t207868 : CertTree := (.conflictDup 2 4 5 7)
theorem t207868_ok : checkTreeNode 12 85 15 [2,5,8,14,1,10,12,4,0,6,3] [] [] t207868 = true := by
  decide +kernel
def t207867 : CertTree := (.dual 48 [(2,p 0x172d2816938949878c41852082902),(1,p 0xb96940949c68a41842082102),(2,p 0x5cb4a068841842082102),(3,p 0xb4a42908),(1,p 0x2108)] [])
theorem t207867_ok : checkTreeNode 12 85 15 [2,5,8,0,1,10,12,4,0,6,3] [14] [] t207867 = true := by
  decide +kernel
def t201222 : CertTree := (.advance 6 8 t207880)
theorem t201222_ok : checkTreeNode 12 85 14 [2,7,6,0,1,11,10,4,0,5,3] [] [] t201222 = true := by
  dsimp only [t201222, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207880_ok]
  decide +kernel
def t201221 : CertTree := (.branch false t207877 [(3,t207878),(6,t207879)])
theorem t201221_ok : checkTreeNode 12 85 14 [2,7,6,0,1,10,0,4,12,5,3] [] [] t201221 = true := by
  dsimp only [t201221, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207877_ok,t207878_ok,t207879_ok]
  decide +kernel
def t201220 : CertTree := (.branch false t207874 [(3,t207875),(8,t207876)])
theorem t201220_ok : checkTreeNode 12 85 14 [2,7,6,0,1,10,12,4,0,5,3] [] [] t201220 = true := by
  dsimp only [t201220, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207874_ok,t207875_ok,t207876_ok]
  decide +kernel
def t201219 : CertTree := (.advance 6 8 t207873)
theorem t201219_ok : checkTreeNode 12 85 14 [2,5,8,0,1,11,10,4,0,6,3] [] [] t201219 = true := by
  dsimp only [t201219, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207873_ok]
  decide +kernel
def t201218 : CertTree := (.branch false t207870 [(3,t207871),(6,t207872)])
theorem t201218_ok : checkTreeNode 12 85 14 [2,5,8,0,1,10,0,4,12,6,3] [] [] t201218 = true := by
  dsimp only [t201218, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207870_ok,t207871_ok,t207872_ok]
  decide +kernel
def t201217 : CertTree := (.branch false t207867 [(3,t207868),(8,t207869)])
theorem t201217_ok : checkTreeNode 12 85 14 [2,5,8,0,1,10,12,4,0,6,3] [] [] t201217 = true := by
  dsimp only [t201217, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t207867_ok,t207868_ok,t207869_ok]
  decide +kernel
def t185684 : CertTree := (.advance 1 3 t201222)
theorem t185684_ok : checkTreeNode 12 85 13 [2,7,6,0,1,11,10,4,0,5,3] [] [] t185684 = true := by
  dsimp only [t185684, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201222_ok]
  decide +kernel
def t185683 : CertTree := (.advance 1 3 t201221)
theorem t185683_ok : checkTreeNode 12 85 13 [2,7,6,0,1,10,0,4,12,5,3] [] [] t185683 = true := by
  dsimp only [t185683, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201221_ok]
  decide +kernel
def t185682 : CertTree := (.advance 1 3 t201220)
theorem t185682_ok : checkTreeNode 12 85 13 [2,7,6,0,1,10,12,4,0,5,3] [] [] t185682 = true := by
  dsimp only [t185682, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201220_ok]
  decide +kernel
def t185681 : CertTree := (.conflictDup 1 3 3 5)
theorem t185681_ok : checkTreeNode 12 85 13 [2,7,6,12,1,10,0,4,0,5,3] [] [] t185681 = true := by
  decide +kernel
def t185680 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185680_ok : checkTreeNode 12 85 13 [2,7,6,0,1,10,0,4,0,5,3] [12] [] t185680 = true := by
  decide +kernel
def t185679 : CertTree := (.advance 1 3 t201219)
theorem t185679_ok : checkTreeNode 12 85 13 [2,5,8,0,1,11,10,4,0,6,3] [] [] t185679 = true := by
  dsimp only [t185679, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201219_ok]
  decide +kernel
def t185678 : CertTree := (.advance 1 3 t201218)
theorem t185678_ok : checkTreeNode 12 85 13 [2,5,8,0,1,10,0,4,12,6,3] [] [] t185678 = true := by
  dsimp only [t185678, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201218_ok]
  decide +kernel
def t185677 : CertTree := (.advance 1 3 t201217)
theorem t185677_ok : checkTreeNode 12 85 13 [2,5,8,0,1,10,12,4,0,6,3] [] [] t185677 = true := by
  dsimp only [t185677, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t201217_ok]
  decide +kernel
def t185676 : CertTree := (.conflictDup 1 3 3 5)
theorem t185676_ok : checkTreeNode 12 85 13 [2,5,8,12,1,10,0,4,0,6,3] [] [] t185676 = true := by
  decide +kernel
def t185675 : CertTree := (.dual 48 [(2,p 0x5cb4a0b92730839478c41852082902),(1,p 0x5cb4a0990730739468a41842082102),(2,p 0x5cb4a0890730739468841842082102),(3,p 0x5a524473982908),(1,p 0x739c2108)] [])
theorem t185675_ok : checkTreeNode 12 85 13 [2,5,8,0,1,10,0,4,0,6,3] [12] [] t185675 = true := by
  decide +kernel
def t156869 : CertTree := (.conflictDup 0 3 7 9)
theorem t156869_ok : checkTreeNode 12 85 12 [2,7,6,0,1,0,10,4,11,5,3] [] [] t156869 = true := by
  decide +kernel
def t156868 : CertTree := (.advance 4 6 t185684)
theorem t156868_ok : checkTreeNode 12 85 12 [2,7,6,0,1,11,10,4,0,5,3] [] [] t156868 = true := by
  dsimp only [t156868, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185684_ok]
  decide +kernel
def t156867 : CertTree := (.dual 48 [(2,p 0xb96940b49c99062873103186),(1,p 0x5cb4a04a4e4473143188),(2,p 0x2e5a504473143188),(3,p 0x2d291e318a),(1,p 0x318c)] [])
theorem t156867_ok : checkTreeNode 12 85 12 [2,7,6,11,1,0,10,4,0,5,3] [] [] t156867 = true := by
  decide +kernel
def t156866 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156866_ok : checkTreeNode 12 85 12 [2,7,6,0,1,0,10,4,0,5,3] [11] [] t156866 = true := by
  decide +kernel
def t156865 : CertTree := (.branch false t185680 [(3,t185681),(6,t185682),(8,t185683)])
theorem t156865_ok : checkTreeNode 12 85 12 [2,7,6,0,1,10,0,4,0,5,3] [] [] t156865 = true := by
  dsimp only [t156865, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185680_ok,t185681_ok,t185682_ok,t185683_ok]
  decide +kernel
def t156864 : CertTree := (.conflictDup 0 3 8 10)
theorem t156864_ok : checkTreeNode 12 85 12 [2,5,10,0,1,0,8,4,11,6,3] [] [] t156864 = true := by
  decide +kernel
def t156863 : CertTree := (.conflictDup 4 6 6 8)
theorem t156863_ok : checkTreeNode 12 85 12 [2,5,10,0,1,11,8,4,0,6,3] [] [] t156863 = true := by
  decide +kernel
def t156862 : CertTree := (.conflictDup 3 5 6 8)
theorem t156862_ok : checkTreeNode 12 85 12 [2,5,10,11,1,0,8,4,0,6,3] [] [] t156862 = true := by
  decide +kernel
def t156861 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156861_ok : checkTreeNode 12 85 12 [2,5,10,0,1,0,8,4,0,6,3] [11] [] t156861 = true := by
  decide +kernel
def t156860 : CertTree := (.conflictDup 0 3 7 9)
theorem t156860_ok : checkTreeNode 12 85 12 [2,5,8,0,1,0,10,4,11,6,3] [] [] t156860 = true := by
  decide +kernel
def t156859 : CertTree := (.advance 4 6 t185679)
theorem t156859_ok : checkTreeNode 12 85 12 [2,5,8,0,1,11,10,4,0,6,3] [] [] t156859 = true := by
  dsimp only [t156859, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185679_ok]
  decide +kernel
def t156858 : CertTree := (.dual 9 [(1,p 0x5cb4a05a4e4483143988),(1,p 0x318c)] [])
theorem t156858_ok : checkTreeNode 12 85 12 [2,5,8,11,1,0,10,4,0,6,3] [] [] t156858 = true := by
  decide +kernel
def t156857 : CertTree := (.dual 48 [(2,p 0x5cb4a05a4e4c831478c41852082902),(1,p 0x5cb4a04a4e44731468a41842082102),(2,p 0x2e5a5044731468841842082102),(3,p 0x5a523c63142908),(1,p 0x63182108)] [])
theorem t156857_ok : checkTreeNode 12 85 12 [2,5,8,0,1,0,10,4,0,6,3] [11] [] t156857 = true := by
  decide +kernel
def t156856 : CertTree := (.branch false t185675 [(3,t185676),(6,t185677),(8,t185678)])
theorem t156856_ok : checkTreeNode 12 85 12 [2,5,8,0,1,10,0,4,0,6,3] [] [] t156856 = true := by
  dsimp only [t156856, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t185675_ok,t185676_ok,t185677_ok,t185678_ok]
  decide +kernel
def t116888 : CertTree := (.conflictDup 0 3 8 10)
theorem t116888_ok : checkTreeNode 12 85 11 [2,7,6,0,1,0,0,4,10,5,3] [] [] t116888 = true := by
  decide +kernel
def t116887 : CertTree := (.branch false t156866 [(3,t156867),(5,t156868),(8,t156869)])
theorem t116887_ok : checkTreeNode 12 85 11 [2,7,6,0,1,0,10,4,0,5,3] [] [] t116887 = true := by
  dsimp only [t116887, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156866_ok,t156867_ok,t156868_ok,t156869_ok]
  decide +kernel
def t116886 : CertTree := (.advance 4 6 t156865)
theorem t116886_ok : checkTreeNode 12 85 11 [2,7,6,0,1,10,0,4,0,5,3] [] [] t116886 = true := by
  dsimp only [t116886, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156865_ok]
  decide +kernel
def t116885 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t116885_ok : checkTreeNode 12 85 11 [2,7,6,10,1,0,0,4,0,5,3] [] [] t116885 = true := by
  decide +kernel
def t116884 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116884_ok : checkTreeNode 12 85 11 [2,7,6,0,1,0,0,4,0,5,3] [10] [] t116884 = true := by
  decide +kernel
def t116883 : CertTree := (.dual 11 [(1,p 0x890628f2c518820c2),(1,p 0x78c628b1c318818c2)] [])
theorem t116883_ok : checkTreeNode 12 85 11 [2,5,0,0,1,0,8,4,10,6,3] [] [] t116883 = true := by
  decide +kernel
def t116882 : CertTree := (.dual 5000 [(345,p 0x5cb4a05a4e252612929134518828c2),(172,p 0x172d2812938d2c318818c2),(690,p 0x18c6)] [])
theorem t116882_ok : checkTreeNode 12 85 11 [2,5,0,0,1,10,8,4,0,6,3] [] [] t116882 = true := by
  decide +kernel
def t116881 : CertTree := (.dual 10000 [(741,p 0x5cb4a05a4e448314418834518828c2),(370,p 0x5cb4a05a4e44731439882c418820c2)] [])
theorem t116881_ok : checkTreeNode 12 85 11 [2,5,0,10,1,0,8,4,0,6,3] [] [] t116881 = true := by
  decide +kernel
def t116880 : CertTree := (.branch false t156861 [(3,t156862),(5,t156863),(8,t156864)])
theorem t116880_ok : checkTreeNode 12 85 11 [2,5,10,0,1,0,8,4,0,6,3] [] [] t116880 = true := by
  dsimp only [t116880, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156861_ok,t156862_ok,t156863_ok,t156864_ok]
  decide +kernel
def t116879 : CertTree := (.dual 48 [(2,p 0xb96940b49c990628f34518828c2),(1,p 0xb96940949c88e628d2c418820c2),(2,p 0x5cb4a088e628d24418820c2),(3,p 0xb4a478c628b1c318818c2),(1,p 0x63182108)] [])
theorem t116879_ok : checkTreeNode 12 85 11 [2,5,0,0,1,0,8,4,0,6,3] [10] [] t116879 = true := by
  decide +kernel
def t116878 : CertTree := (.dual 8 [(1,p 0x44f18c5162906),(1,p 0x113c63142908),(1,p 0x113463142908)] [])
theorem t116878_ok : checkTreeNode 12 85 11 [2,5,8,0,1,0,0,4,10,6,3] [] [] t116878 = true := by
  decide +kernel
def t116877 : CertTree := (.branch false t156857 [(3,t156858),(5,t156859),(8,t156860)])
theorem t116877_ok : checkTreeNode 12 85 11 [2,5,8,0,1,0,10,4,0,6,3] [] [] t116877 = true := by
  dsimp only [t116877, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156857_ok,t156858_ok,t156859_ok,t156860_ok]
  decide +kernel
def t116876 : CertTree := (.advance 4 6 t156856)
theorem t116876_ok : checkTreeNode 12 85 11 [2,5,8,0,1,10,0,4,0,6,3] [] [] t116876 = true := by
  dsimp only [t116876, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t156856_ok]
  decide +kernel
def t116875 : CertTree := (.dual 48 [(2,p 0x172d282e99062873103186),(1,p 0xb9694134473143188),(2,p 0xb9694114473143188),(3,p 0xb4a489e318a),(1,p 0x1e318c)] [])
theorem t116875_ok : checkTreeNode 12 85 11 [2,5,8,10,1,0,0,4,0,6,3] [] [] t116875 = true := by
  decide +kernel
def t116874 : CertTree := (.dual 48 [(2,p 0xb9694174c831478c41852082902),(1,p 0xb96941344731468a41842082102),(2,p 0xb96941144731468841842082102),(3,p 0x1694913c63142908),(1,p 0x3c63182108)] [])
theorem t116874_ok : checkTreeNode 12 85 11 [2,5,8,0,1,0,0,4,0,6,3] [10] [] t116874 = true := by
  decide +kernel
def t77826 : CertTree := (.branch false t116884 [(3,t116885),(5,t116886),(6,t116887),(8,t116888)])
theorem t77826_ok : checkTreeNode 12 85 10 [2,7,6,0,1,0,0,4,0,5,3] [] [] t77826 = true := by
  dsimp only [t77826, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116884_ok,t116885_ok,t116886_ok,t116887_ok,t116888_ok]
  decide +kernel
def t77825 : CertTree := (.branch false t116879 [(2,t116880),(3,t116881),(5,t116882),(8,t116883)])
theorem t77825_ok : checkTreeNode 12 85 10 [2,5,0,0,1,0,8,4,0,6,3] [] [] t77825 = true := by
  dsimp only [t77825, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116879_ok,t116880_ok,t116881_ok,t116882_ok,t116883_ok]
  decide +kernel
def t77824 : CertTree := (.branch false t116874 [(3,t116875),(5,t116876),(6,t116877),(8,t116878)])
theorem t77824_ok : checkTreeNode 12 85 10 [2,5,8,0,1,0,0,4,0,6,3] [] [] t77824 = true := by
  dsimp only [t77824, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t116874_ok,t116875_ok,t116876_ok,t116877_ok,t116878_ok]
  decide +kernel
def t42201 : CertTree := (.advance 0 2 t77826)
theorem t42201_ok : checkTreeNode 12 85 9 [2,7,6,0,1,0,0,4,0,5,3] [] [] t42201 = true := by
  dsimp only [t42201, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77826_ok]
  decide +kernel
def t42200 : CertTree := (.dual 20 [(1,p 0x2e992628f2c518828c2),(3,p 0x2268c628b1c318818c2),(2,p 0x3cd18c51618c6)] [])
theorem t42200_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,0,4,8,6,3] [] [] t42200 = true := by
  decide +kernel
def t42199 : CertTree := (.advance 9 11 t77825)
theorem t42199_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,8,4,0,6,3] [] [] t42199 = true := by
  dsimp only [t42199, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77825_ok]
  decide +kernel
def t42198 : CertTree := (.conflictDup 4 6 9 11)
theorem t42198_ok : checkTreeNode 12 85 9 [2,5,0,0,1,8,0,4,0,6,3] [] [] t42198 = true := by
  decide +kernel
def t42197 : CertTree := (.conflictDup 3 5 9 11)
theorem t42197_ok : checkTreeNode 12 85 9 [2,5,0,8,1,0,0,4,0,6,3] [] [] t42197 = true := by
  decide +kernel
def t42196 : CertTree := (.advance 9 11 t77824)
theorem t42196_ok : checkTreeNode 12 85 9 [2,5,8,0,1,0,0,4,0,6,3] [] [] t42196 = true := by
  dsimp only [t42196, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t77824_ok]
  decide +kernel
def t42195 : CertTree := (.dual 48 [(2,p 0x172d282e990628f34518828c2),(1,p 0x172d282688e628d2c418820c2),(2,p 0x172d282288e628d24418820c2),(3,p 0x2d292278c628b1c318818c2),(1,p 0x3c63182108)] [])
theorem t42195_ok : checkTreeNode 12 85 9 [2,5,0,0,1,0,0,4,0,6,3] [8] [] t42195 = true := by
  decide +kernel
def t21038 : CertTree := (.dual 16 [(3,p 0x2278e628b14830e1882),(1,p 0x1e78e628b14830e1882)] [])
theorem t21038_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,0,4,7,5,3] [] [] t21038 = true := by
  decide +kernel
def t21037 : CertTree := (.dual 9998 [(72,p 0xb96940b49cb96629120831e3082),(719,p 0xb96940b49c990628f1883162882),(216,p 0xb96940a49c890628b14830e1882),(2590,p 0x1084)] [])
theorem t21037_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,7,4,0,5,3] [] [] t21037 = true := by
  decide +kernel
def t21036 : CertTree := (.conflictDup 4 6 9 11)
theorem t21036_ok : checkTreeNode 12 85 8 [2,0,6,0,1,7,0,4,0,5,3] [] [] t21036 = true := by
  decide +kernel
def t21035 : CertTree := (.conflictDup 3 5 9 11)
theorem t21035_ok : checkTreeNode 12 85 8 [2,0,6,7,1,0,0,4,0,5,3] [] [] t21035 = true := by
  decide +kernel
def t21034 : CertTree := (.advance 9 11 t42201)
theorem t21034_ok : checkTreeNode 12 85 8 [2,7,6,0,1,0,0,4,0,5,3] [] [] t21034 = true := by
  dsimp only [t21034, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42201_ok]
  decide +kernel
def t21033 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t21033_ok : checkTreeNode 12 85 8 [2,0,6,0,1,0,0,4,0,5,3] [7] [] t21033 = true := by
  decide +kernel
def t21032 : CertTree := (.dual 16 [(3,p 0x2278e628b14830e1882),(1,p 0x1e78e628b14830e1882)] [])
theorem t21032_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,0,4,7,6,3] [] [] t21032 = true := by
  decide +kernel
def t21031 : CertTree := (.dual 9998 [(72,p 0xb96940b49cb96629120831e3082),(719,p 0xb96940b49c990628f1883162882),(216,p 0xb96940a49c890628b14830e1882),(2590,p 0x1084)] [])
theorem t21031_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,7,4,0,6,3] [] [] t21031 = true := by
  decide +kernel
def t21030 : CertTree := (.dual 10000 [(345,p 0xb96941720e610728d1883162882),(345,p 0xb96941520e610728d1483162882),(689,p 0xb96941120e610728d14830e1882),(1724,p 0x1084)] [])
theorem t21030_ok : checkTreeNode 12 85 8 [2,0,5,0,1,7,0,4,0,6,3] [] [] t21030 = true := by
  decide +kernel
def t21029 : CertTree := (.dual 48 [(2,p 0xb9694174c8314398818c3162882),(1,p 0x5cb4a09a2398a18c4122082),(2,p 0x5cb4a08a2398a18c4122082),(3,p 0x5a5244f18c50e1882),(1,p 0xf18c60a1082)] [])
theorem t21029_ok : checkTreeNode 12 85 8 [2,0,5,7,1,0,0,4,0,6,3] [] [] t21029 = true := by
  decide +kernel
def t21028 : CertTree := (.conflictDup 0 2 9 11)
theorem t21028_ok : checkTreeNode 12 85 8 [2,7,5,0,1,0,0,4,0,6,3] [] [] t21028 = true := by
  decide +kernel
def t21027 : CertTree := (.dual 48 [(2,p 0x172d282e990628f1883162882),(1,p 0x172d282688e628d1483122082),(2,p 0x172d282288e628d1083122082),(3,p 0xb4a489e318a14840e1882),(1,p 0x1e318c10840a1082)] [])
theorem t21027_ok : checkTreeNode 12 85 8 [2,0,5,0,1,0,0,4,0,6,3] [7] [] t21027 = true := by
  decide +kernel
def t21026 : CertTree := (.branch false t42195 [(2,t42196),(3,t42197),(5,t42198),(6,t42199),(8,t42200)])
theorem t21026_ok : checkTreeNode 12 85 8 [2,5,0,0,1,0,0,4,0,6,3] [] [] t21026 = true := by
  dsimp only [t21026, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t42195_ok,t42196_ok,t42197_ok,t42198_ok,t42199_ok,t42200_ok]
  decide +kernel
def t9961 : CertTree := (.dual 10003 [(93,p 0x5d324c51e6962882),(561,p 0x5d320c51e6962882),(94,p 0x5d320c51e5962882),(327,p 0x3cf1cc51638e1882),(514,p 0x3cd18c51638e1882),(93,p 0x3cd18c51638a1082),(94,p 0x1ce70a1082),(280,p 0x1084)] [])
theorem t9961_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,4,6,5,3] [] [] t9961 = true := by
  decide +kernel
def t9960 : CertTree := (.dual 10003 [(163,p 0x172d281693972cc52289e3882),(598,p 0x172d2816939120c51e5962882),(272,p 0x172d2814939120c51658e1882),(652,p 0x38a1082)] [])
theorem t9960_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,6,4,0,5,3] [] [] t9960 = true := by
  decide +kernel
def t9959 : CertTree := (.dual 10002 [(1667,p 0x172d282241cc20e51a58e1882),(833,p 0x1638a1082),(833,p 0x38a1082)] [])
theorem t9959_ok : checkTreeNode 12 85 7 [2,0,0,0,1,6,0,4,0,5,3] [] [] t9959 = true := by
  decide +kernel
def t9958 : CertTree := (.dual 200 [(14,p 0x172d282e99062873106962882),(5,p 0x172d282689062873106962882),(1,p 0x172d282688e62863105922082),(3,p 0x5cb4a068c628631038a1082)] [])
theorem t9958_ok : checkTreeNode 12 85 7 [2,0,0,6,1,0,0,4,0,5,3] [] [] t9958 = true := by
  decide +kernel
def t9957 : CertTree := (.branch false t21033 [(1,t21034),(3,t21035),(5,t21036),(6,t21037),(8,t21038)])
theorem t9957_ok : checkTreeNode 12 85 7 [2,0,6,0,1,0,0,4,0,5,3] [] [] t9957 = true := by
  dsimp only [t9957, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21033_ok,t21034_ok,t21035_ok,t21036_ok,t21037_ok,t21038_ok]
  decide +kernel
def t9956 : CertTree := (.conflictDup 0 2 9 11)
theorem t9956_ok : checkTreeNode 12 85 7 [2,6,0,0,1,0,0,4,0,5,3] [] [] t9956 = true := by
  decide +kernel
def t9955 : CertTree := (.dual 48 [(2,p 0x2e5a505d320c51e6962882),(1,p 0x2e5a504d11cc51a5922082),(2,p 0x2e5a504511cc51a4922082),(3,p 0x5a5244f18c51638e1882),(1,p 0x1e318c10840a1082)] [])
theorem t9955_ok : checkTreeNode 12 85 7 [2,0,0,0,1,0,0,4,0,5,3] [6] [] t9955 = true := by
  decide +kernel
def t9954 : CertTree := (.branch false t21027 [(1,t21028),(3,t21029),(5,t21030),(6,t21031),(8,t21032)])
theorem t9954_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,4,0,6,3] [] [] t9954 = true := by
  dsimp only [t9954, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21027_ok,t21028_ok,t21029_ok,t21030_ok,t21031_ok,t21032_ok]
  decide +kernel
def t9953 : CertTree := (.dual 10000 [(472,p 0x2e5a922d482e992628d1883162882),(754,p 0x2e5a922d482688e628d1483122082),(283,p 0x5cb52452903cd18c50e1882),(95,p 0xb94a48d18c50e1082)] [])
theorem t9953_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,4,6,0,3] [] [] t9953 = true := by
  decide +kernel
def t9952 : CertTree := (.dual 9999 [(323,p 0x2eb96940b49c990628f1883162882),(483,p 0x2eb96940b49c990628d1883162882),(323,p 0x2eb94940949c890628b1483121882),(484,p 0x5a9418c60e1882)] [])
theorem t9952_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,6,4,0,0,3] [] [] t9952 = true := by
  decide +kernel
def t9951 : CertTree := (.dual 9999 [(222,p 0x2eb96941320e610728d1883162882),(1111,p 0x2eb96941320e610728d1883121882),(667,p 0x2e4a521ce70e1882)] [])
theorem t9951_ok : checkTreeNode 12 85 7 [2,0,5,0,1,6,0,4,0,0,3] [] [] t9951 = true := by
  decide +kernel
def t9950 : CertTree := (.dual 48 [(2,p 0x2eb9694174c8314398818c3162882),(1,p 0x175cb4a09a2398a18c4122082),(2,p 0x175cb4a08a2398a18c4122082),(3,p 0x2e5a5244f18c50e1882),(1,p 0x16a50f18c60a1082)] [])
theorem t9950_ok : checkTreeNode 12 85 7 [2,0,5,6,1,0,0,4,0,0,3] [] [] t9950 = true := by
  decide +kernel
def t9949 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t9949_ok : checkTreeNode 12 85 7 [2,6,5,0,1,0,0,4,0,0,3] [] [] t9949 = true := by
  decide +kernel
def t9948 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f1883162882),(1,p 0x5d72d282688e628d1483122082),(2,p 0x5d72d282288e628d1083122082),(3,p 0x5cb4a489e318a14840e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t9948_ok : checkTreeNode 12 85 7 [2,0,5,0,1,0,0,4,0,0,3] [6] [] t9948 = true := by
  decide +kernel
def t9947 : CertTree := (.advance 0 2 t21026)
theorem t9947_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,4,0,6,3] [] [] t9947 = true := by
  dsimp only [t9947, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t21026_ok]
  decide +kernel
def t9946 : CertTree := (.dual 10002 [(714,p 0x2e5a922d482e992628d34518828c2),(179,p 0x2e5a922d482688e628d2c418820c2),(536,p 0x2e5a922d482268c628d1c318818c2)] [])
theorem t9946_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,4,6,0,3] [] [] t9946 = true := by
  decide +kernel
def t9945 : CertTree := (.dual 10002 [(76,p 0x2eb96940b49cb96629144718838c2),(303,p 0x2eb96940b49c992628f34518828c2),(227,p 0x2eb96940b49c992628f2c518828c2),(303,p 0x2eb96940b49c990628f2c518828c2),(985,p 0xb52818c6)] [])
theorem t9945_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,6,4,0,0,3] [] [] t9945 = true := by
  decide +kernel
def t9944 : CertTree := (.conflictDup 0 2 4 6)
theorem t9944_ok : checkTreeNode 12 85 7 [2,5,0,0,1,6,0,4,0,0,3] [] [] t9944 = true := by
  decide +kernel
def t9943 : CertTree := (.conflictDup 0 2 3 5)
theorem t9943_ok : checkTreeNode 12 85 7 [2,5,0,6,1,0,0,4,0,0,3] [] [] t9943 = true := by
  decide +kernel
def t9942 : CertTree := (.dual 9 [(1,p 0x2eb96941544831468a41852082902),(1,p 0x5c94a479a318a)] [])
theorem t9942_ok : checkTreeNode 12 85 7 [2,5,6,0,1,0,0,4,0,0,3] [] [] t9942 = true := by
  decide +kernel
def t9941 : CertTree := (.dual 48 [(2,p 0x5d72d282e990628f34518828c2),(1,p 0x5d72d282688e628d2c418820c2),(2,p 0x5d72d282288e628d24418820c2),(3,p 0x172d292278c628b1c318818c2),(1,p 0x5a943c63182108)] [])
theorem t9941_ok : checkTreeNode 12 85 7 [2,5,0,0,1,0,0,4,0,0,3] [6] [] t9941 = true := by
  decide +kernel
def t4003 : CertTree := (.branch false t9955 [(1,t9956),(2,t9957),(3,t9958),(5,t9959),(6,t9960),(8,t9961)])
theorem t4003_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,4,0,5,3] [] [] t4003 = true := by
  dsimp only [t4003, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9955_ok,t9956_ok,t9957_ok,t9958_ok,t9959_ok,t9960_ok,t9961_ok]
  decide +kernel
def t4002 : CertTree := (.dual 10003 [(435,p 0x5cb5245a905d324c51a6962882),(435,p 0x5cb5245a904d11cc51a5922082),(652,p 0x5cb5245a904cf18c51a48e1882),(435,p 0x18c60a1082),(217,p 0xa1082)] [])
theorem t4002_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,4,5,0,3] [] [] t4002 = true := by
  decide +kernel
def t4001 : CertTree := (.dual 10000 [(60,p 0x5d72d281693972cc5228a23882),(718,p 0x5d72d2816939320c51e6962882),(240,p 0x5d72d2814939120c51658e1882),(599,p 0xb52838a1082)] [])
theorem t4001_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,5,4,0,0,3] [] [] t4001 = true := by
  decide +kernel
def t4000 : CertTree := (.dual 25 [(1,p 0x5d72d282641cc20e51a6962882),(3,p 0x5d72d282241cc20e51a58e1882)] [])
theorem t4000_ok : checkTreeNode 12 85 6 [2,0,0,0,1,5,0,4,0,0,3] [] [] t4000 = true := by
  decide +kernel
def t3999 : CertTree := (.dual 10 [(1,p 0x5d72d282e89062873106962882),(1,p 0x2e4a5218c60a1082)] [])
theorem t3999_ok : checkTreeNode 12 85 6 [2,0,0,5,1,0,0,4,0,0,3] [] [] t3999 = true := by
  decide +kernel
def t3998 : CertTree := (.branch false t9948 [(1,t9949),(3,t9950),(5,t9951),(6,t9952),(8,t9953),(9,t9954)])
theorem t3998_ok : checkTreeNode 12 85 6 [2,0,5,0,1,0,0,4,0,0,3] [] [] t3998 = true := by
  dsimp only [t3998, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9948_ok,t9949_ok,t9950_ok,t9951_ok,t9952_ok,t9953_ok,t9954_ok]
  decide +kernel
def t3997 : CertTree := (.branch false t9941 [(2,t9942),(3,t9943),(5,t9944),(6,t9945),(8,t9946),(9,t9947)])
theorem t3997_ok : checkTreeNode 12 85 6 [2,5,0,0,1,0,0,4,0,0,3] [] [] t3997 = true := by
  dsimp only [t3997, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t9941_ok,t9942_ok,t9943_ok,t9944_ok,t9945_ok,t9946_ok,t9947_ok]
  decide +kernel
def t3996 : CertTree := (.dual 48 [(2,p 0xbae5a505d320c51e6962882),(1,p 0xbae5a504d11cc51a5922082),(2,p 0xbae5a504511cc51a4922082),(3,p 0x2e5a5244f18c51638e1882),(1,p 0x2d4a1e318c10840a1082)] [])
theorem t3996_ok : checkTreeNode 12 85 6 [2,0,0,0,1,0,0,4,0,0,3] [5] [] t3996 = true := by
  decide +kernel
def t1337 : CertTree := (.branch false t3996 [(1,t3997),(2,t3998),(3,t3999),(5,t4000),(6,t4001),(8,t4002),(9,t4003)])
theorem t1337_ok : checkTreeNode 12 85 5 [2,0,0,0,1,0,0,4,0,0,3] [] [] t1337 = true := by
  dsimp only [t1337, checkTreeNode, checkTreeNode.checkGapChildren, fgSet]
  rw [t3996_ok,t3997_ok,t3998_ok,t3999_ok,t4000_ok,t4001_ok,t4002_ok,t4003_ok]
  decide +kernel
end Pure12L85
